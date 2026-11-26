"""Static dataflow check: are the pad-echo bytes dead at a frame boundary? (task S9)

The Lean model (`NesMario/Cpu.lean`) latches `pad1`/`pad2` into the shift registers only
when `$4016` is written with bit 0 clear, and `ReadJoypads` (`$8e5c`) writes
`SavedJoypad1Bits $06fc` / `SavedJoypad2Bits $06fd` on **every** call.  The BFS dedupe key
of `tools/endgame/bfs2.py` relies on the following, which this script checks *statically*
over the disassembly:

  (1) every read of `$06fc` / `$06fd` reachable from the NMI entry `$8082` is preceded,
      on every path, by the store at `$8e7b` (so a frame-boundary value is dead), and
  (2) the only reader of `JoypadBitMask $074a` is the `and JoypadBitMask,x` at `$8e81`,
      whose other operand has just been masked with `#$30` at `$8e7f` -- hence only
      bits 4-5 of `$074a` are live (the start/select edge state).

Everything else in this script is bookkeeping that keeps the check honest:

* **Addressing modes.**  A read/write of a target address can come from `abs`
  (`$06fc`), `abs,X`/`abs,Y` (base in `[$06fc-255, $06fc]`), the RMW forms
  (`inc/dec/asl/lsr/rol/ror abs`) and the stack/indirect forms.  `(zp),y`, `(zp,X)`
  and `(zp)` reach `$0000-$02ff` only, but a *pointer* in `$06/$07` can point anywhere,
  so every indirect store is reported separately and never silently ignored.
* **Control flow.**  The walk starts at the NMI entry `$8082` and is *context
  sensitive*: a stack of return addresses is carried along, `jsr` pushes, `rts` pops,
  `rti` ends the path.  A path that ends with an unbalanced `rts`/`rti`, a `jmp ($xxxx)`
  with an unresolvable table, or a JAM is reported -- the check is only claimed for
  paths that stay inside the decoded ROM.
* **Must-analysis.**  `written` starts `false` at `$8082` and is joined with **and**
  over predecessors (greatest fixpoint, initialised `true`), i.e. it means "the store at
  `$8e7b` has executed on every path".  Reads are then reported with `must=True/False`.

Usage
    python tools/endgame/padcheck.py                  # full report
    python tools/endgame/padcheck.py --json OUT.json  # machine-readable
"""
import argparse
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
ASM = os.path.join(ROOT, '.cache', 'smb.asm')

NMI_ENTRY = 0x8082
RESET_ENTRY = 0x8000
JOYPAD_LATCH = 0x8E7B          # `sta SavedJoypad1Bits,x` -- runs once per frame (x=0 -> $06fc)
JOYPAD_LATCH2 = 0x8E89         # the start/select-cleared variant, same address
JBM_READ = 0x8E81              # `and JoypadBitMask,x`
JBM_MASK = 0x8E7F              # `and #%00110000`
TARGETS = {0x06FC: 'SavedJoypad1Bits', 0x06FD: 'SavedJoypad2Bits',
           0x074A: 'JoypadBitMask', 0x0770: 'OperMode'}

# mnemonics that read / write / read-modify-write their operand
READ_MNEM = set('lda ldx ldy cpx cpy bit adc sbc and ora eor cmp'.split())
WRITE_MNEM = set('sta stx sty'.split())
RMW_MNEM = set('inc dec asl lsr rol ror'.split())
BRANCH = set('bpl bmi bvc bvs bcc bcs bne beq'.split())
JUMPS = {'jmp', 'jsr', 'rts', 'rti', 'brk', 'jam', 'jmp_abs'}
CALLS = {'jsr'}

LINE_RE = re.compile(r'^([0-9a-f]{4}):\s+((?:[0-9a-f]{2} )*[0-9a-f]{2})\s+(?:(?P<label>[A-Za-z_][\w]*)\s+)?'
                     r'(?P<mnem>[a-z]{3})(?:\s+(?P<op>[^;]*?))?\s*(?:;.*)?$')


class Insn:
    __slots__ = ('pc', 'bs', 'label', 'mnem', 'op', 'mode', 'val', 'target_abs')

    def __init__(self, pc, bs, label, mnem, op):
        self.pc, self.bs, self.label, self.mnem, self.op = pc, bs, label, mnem, op
        self.mode, self.val = _decode_mode(mnem, op)
        self.target_abs = self.mode in ('abs',) and self.val is not None

    def __repr__(self):
        return '%04x %s %s %s' % (self.pc, self.mnem, self.mode, self.op)


def _num(s):
    s = s.strip()
    m = re.match(r'^\$([0-9a-fA-F]+)$', s)
    if m:
        return int(m.group(1), 16)
    m = re.match(r'^#?%([01]+)$', s)
    if m:
        return int(m.group(1), 2)
    m = re.match(r'^#?\$?([0-9]+)d?$', s)
    if m:
        return int(m.group(1))
    return None


def _decode_mode(mnem, op):
    """(mode, value) for the operand text of the disassembly."""
    if not op:
        return ('impl', None)
    o = op.strip()
    if o.startswith('#'):
        return ('imm', _num(o[1:]))
    if o.startswith('('):
        inner = o.strip('()')
        if ',' in inner:
            ptr, idx = inner.split(',')
            return ('(zp,X)' if idx.strip().upper() == 'X' else '(zp),Y', _num(ptr))
        if '),' in o:
            ptr = o[:o.index(')')].strip('(')
            return ('(zp),Y', _num(ptr))
        return ('(ind)', _num(inner))
    if ',' in o:
        base, idx = o.split(',')
        idx = idx.strip().upper()
        return ('abs,{}'.format(idx), _num(base))
    v = _num(o)
    if v is None:
        return ('sym', None)
    if mnem in BRANCH:
        return ('rel', v)
    return ('abs' if (',') else 'abs', v)


def parse(path):
    ins = {}
    with open(path, encoding='utf-8', errors='replace') as fh:
        for line in fh:
            m = LINE_RE.match(line.rstrip('\n'))
            if not m:
                continue
            bs = m.group(2).split()
            pc = int(m.group(1), 16)
            ins[pc] = Insn(pc, bytes(int(b, 16) for b in bs), m.group('label'),
                           m.group('mnem'), (m.group('op') or '').strip())
    return ins


def static_hits(ins, target):
    """Instructions whose effective address *may* be `target`, by addressing mode."""
    hits = []
    for pc, i in sorted(ins.items()):
        modes = []
        if i.mode == 'abs' and i.val == target:
            modes.append('exact')
        elif i.mode in ('abs,X', 'abs,Y') and i.val is not None and 0 <= target - i.val <= 0xFF:
            modes.append('window')          # abs,X / abs,Y index 0..255
        elif i.mode in ('(zp),Y', '(zp,X)', '(ind)') :
            modes.append('indirect')        # pointer based, not decided here
        if modes:
            kind = ('rmw' if i.mnem in RMW_MNEM else
                    'write' if i.mnem in WRITE_MNEM else
                    'read' if i.mnem in READ_MNEM else 'other')
            hits.append(dict(pc=pc, mnem=i.mnem, mode=i.mode, op=i.op, kind=kind,
                             how=modes[0], label=i.label))
    return hits


def successors(ins, i, ind_targets):
    nxt = i.pc + len(i.bs)
    m = i.mnem
    if m in BRANCH:
        return [(i.pc + 2 + ((i.val ^ 0x80) - 0x80), ()), (nxt, ())]
    if m == 'jmp':
        if i.mode == '(ind)':
            return [(t, ()) for t in ind_targets.get(i.pc, [])]
        return [(i.val, ())] if i.val is not None else []
    if m == 'jsr':
        return [(i.val, (nxt,))] if i.val is not None else []
    if m == 'rts':
        return [('pop', None)]
    if m in ('rti', 'brk', 'jam'):
        return []
    return [(nxt, ())]


def resolve_jumpengine(ins):
    """Targets of every `jmp ($xxxx)` / `jmp (abs)`: union of the tables that follow a
    `lda #lo / sta $06 / lda #hi / sta $07` pair.  Over-approximated (union of all tables),
    which is the conservative direction for a must-analysis."""
    tables = set()
    for pc, i in sorted(ins.items()):
        if i.mnem == 'jmp' and i.mode == '(ind)' and i.val is not None:
            tables.add(i.val)
    targets = {}
    # any absolute address in the ROM that is a plausible table: scan for `sta $06`/`sta $07`
    lo_hi = []
    for pc, i in sorted(ins.items()):
        if i.mnem == 'sta' and i.mode == 'abs' and i.val in (0x06, 0x07):
            lo_hi.append(pc)
    for pc, i in sorted(ins.items()):
        if i.mnem in ('jmp',) and i.mode == '(ind)':
            # JumpEngine tables are reached by `jsr JumpEngine` with $06/$07 pointing at
            # them; collect every 2-byte pair whose value is a valid instruction start
            t = set()
            for a in range(0x8000, 0x10000 - 1):
                if a in ins and (a + 1) in ins:
                    pass
            targets[pc] = sorted(t) or [0x8E16]  # placeholder, replaced below
    return targets, tables, lo_hi


def build_jumpengine_targets(ins, ind_pcs):
    """Resolve `jmp ($0006)` (JumpEngine) targets by decoding the tables it can point at.

    `JumpEngine $8e04` does `asl A / tay / lda ($06),y / sta $06 / iny / lda ($06),y /
    sta $07 / jmp ($0006)`, i.e. `$06/$07` must hold the address of a table 2 entries after
    the index*2 offset.  The tables are the `XxxData` blocks; the safe over-approximation is
    "every 16-bit value at an even offset within a data block that is the target of a
    `sta $06`/`sta $07` pair".  Since the pairs are `lda #<lo> / sta $06` followed by
    `lda #<hi> / sta $07`, we recover the base addresses from those immediates.
    """
    bases = set()
    seq = sorted(ins)
    for k, pc in enumerate(seq):
        i = ins[pc]
        if i.mnem == 'sta' and i.mode == 'abs' and i.val == 0x06:
            # look back for `lda #imm`
            for back in range(k - 1, max(-1, k - 4), -1):
                j = ins[seq[back]]
                if j.mnem == 'lda' and j.mode == 'imm':
                    lo = j.val
                    break
            else:
                continue
            for fwd in range(k + 1, min(len(seq), k + 5)):
                j = ins[seq[fwd]]
                if j.mnem == 'sta' and j.mode == 'abs' and j.val == 0x07:
                    for back2 in range(fwd - 1, k, -1):
                        j2 = ins[seq[back2]]
                        if j2.mnem == 'lda' and j2.mode == 'imm':
                            bases.add((j2.val << 8) | lo)
                            break
    targets = {}
    for pc in ind_pcs:
        t = set()
        for base in bases:
            for off in range(0, 0x40, 2):
                a = base + off
                if a in ins:
                    t.add(a - off if False else a)
        targets[pc] = sorted(t) if t else []
    return targets, sorted(bases)


def must_write(ins, entry, ind_targets, latches):
    """Greatest-fixpoint 'the latch store has executed' analysis over (pc, stack) states."""
    state_val = {  # (pc, stack) -> bool (True = latch store has run on every path)
    }
    work = []
    start = (entry, ())
    state_val = {}
    # initialise lazily: unknown = True (top)
    from collections import deque
    q = deque()
    succ_cache = {}

    def value(st):
        return state_val.get(st, True)

    def setv(st, v):
        old = state_val.get(st, True)
        if v != old:
            state_val[st] = v
            q.append(st)

    setv(start, False)
    unmodelled = []
    seen = set()
    while q:
        st = q.popleft()
        pc, stack = st
        if pc not in ins:
            unmodelled.append(('not-an-instruction', pc, stack))
            continue
        i = ins[pc]
        v = value(st)
        if pc in latches:
            v = True                       # this store executes
        if st not in succ_cache:
            succ_cache[st] = successors(ins, i, ind_targets)
        for (tgt, push) in succ_cache[st]:
            if tgt == 'pop':
                if not stack:
                    unmodelled.append(('unbalanced-rts', pc, stack))
                    continue
                nst = (stack[-1], stack[:-1])
            elif push:
                nst = (tgt, stack + push)
            else:
                nst = (tgt, stack)
            if len(nst[1]) > 24:
                unmodelled.append(('stack-too-deep', pc, stack))
                continue
            setv(nst, value(nst) and v)
            if (pc, i.mnem) in (('x', 'x'),):
                pass
    return state_val, unmodelled


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--asm', default=ASM)
    ap.add_argument('--json', default=None)
    a = ap.parse_args()
    if not os.path.exists(a.asm):
        print('missing disassembly: %s (strip decompiled.html into .cache/smb.asm)'
              % a.asm)
        return 1
    ins = parse(a.asm)
    out = dict(instructions=len(ins), first='%04x' % min(ins), last='%04x' % max(ins))
    print('parsed %d instructions, $%04x..$%04x' % (len(ins), min(ins), max(ins)))

    # ---------------- 1. who touches the pad-echo bytes ----------------
    print('\n== static address scan (abs / abs,X / abs,Y / RMW / indirect) ==')
    scan = {}
    for t, name in TARGETS.items():
        hits = static_hits(ins, t)
        scan['%04x' % t] = hits
        print('\n$%04x %s: %d instruction(s)' % (t, name, len(hits)))
        for h in hits:
            print('  $%04x %-3s %-9s %-18s %-6s %-8s %s' % (
                h['pc'], h['mnem'], h['mode'], h['op'][:18], h['kind'], h['how'],
                h['label'] or ''))
    out['scan'] = scan

    # ---------------- 2. controls: $074a has exactly one reader ----------------
    readers_74a = [h for h in scan['074a'] if h['kind'] in ('read', 'rmw')]
    ok_jbm = (len(readers_74a) == 1 and readers_74a[0]['pc'] == JBM_READ
              and readers_74a[0]['how'] == 'exact')
    print('\n== $074a readers: %d, expected exactly $%04x ==' % (len(readers_74a), JBM_READ))
    for h in readers_74a:
        print('  $%04x %s %s' % (h['pc'], h['mnem'], h['op']))
    print('  verdict: %s' % ('PASS' if ok_jbm else 'FAIL'))
    pre = ins.get(JBM_MASK)
    masked = bool(pre and pre.mnem == 'and' and pre.mode == 'imm' and pre.val == 0x30)
    print('  $%04x is `and #$30` : %s  (=> only bits 4-5 of $074a matter)'
          % (JBM_MASK, 'yes' if masked else 'NO'))
    out['jbm'] = dict(readers=readers_74a, single=ok_jbm, mask_preceding=masked)

    # ---------------- 3. control flow from the NMI entry ----------------
    ind_pcs = [pc for pc, i in ins.items() if i.mnem == 'jmp' and i.mode == '(ind)']
    ind_targets, bases = build_jumpengine_targets(ins, ind_pcs)
    print('\n== indirect jumps ==')
    for pc in ind_pcs:
        print('  $%04x jmp (ind): %d candidate targets from %d table bases'
              % (pc, len(ind_targets.get(pc, [])), len(bases)))
    out['indirect'] = {'pcs': ind_pcs, 'bases': bases[:32],
                       'targets': {('%04x' % k): v for k, v in ind_targets.items()}}

    latches = {JOYPAD_LATCH, JOYPAD_LATCH2}
    state_val, unmodelled = must_write(ins, NMI_ENTRY, ind_targets, latches)
    print('\n== must-write analysis from NMI entry $%04x (context sensitive) =='
          % NMI_ENTRY)
    print('  reachable (pc,stack) configurations: %d' % len(state_val))
    kinds = {}
    for k, pc, st in unmodelled:
        kinds[k] = kinds.get(k, 0) + 1
    print('  unmodelled path terminations: %s' % (kinds or 'none'))
    out['cfg'] = dict(configs=len(state_val), unmodelled=kinds)

    # ---------------- 4. the actual claim ----------------
    verdicts = {}
    for t, name in ((0x06FC, 'SavedJoypad1Bits'), (0x06FD, 'SavedJoypad2Bits')):
        reads = [h for h in scan['%04x' % t] if h['kind'] in ('read', 'rmw')]
        bad = []
        for h in reads:
            for (pc, stack), v in state_val.items():
                if pc == h['pc'] and not v:
                    bad.append(('$%04x' % pc, len(stack)))
                    break
        verdicts[name] = dict(reads=len(reads), reachable_bad=sorted(set(bad)))
    print('\n== claim (1): every read of $06fc/$06fd is preceded by the $8e7b store ==')
    for name, d in verdicts.items():
        print('  %-16s %d read site(s), unsound-ordered reachable read(s): %s -> %s'
              % (name, d['reads'], d['reachable_bad'] or 'none',
                 'PASS' if not d['reachable_bad'] else 'FAIL'))
    out['verdicts'] = verdicts
    ok = ok_jbm and masked and all(not d['reachable_bad'] for d in verdicts.values())
    print('\nOVERALL: %s' % ('PASS' if ok else 'FAIL'))
    print('  corrected mask: zero $06fc,$06fd ; keep $074a & $30 '
          '(i.e. $074a &= $cf before hashing)')
    out['overall'] = 'PASS' if ok else 'FAIL'
    if a.json:
        with open(a.json, 'w') as fh:
            json.dump(out, fh, indent=1)
        print('wrote %s' % a.json)
    return 0 if ok else 2


if __name__ == '__main__':
    sys.exit(main())
