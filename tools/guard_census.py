#!/usr/bin/env python3
"""Guard census for the 18 `jsr JumpEngine` sites.

For each site this extracts, from the disassembly listing, the *index source* (the last
instruction before the `jsr` that writes A) and any upper-bound guard (`cmp #imm` followed by a
conditional branch that skips the dispatch).  A guard bounds the dispatch value A:

    cmp #imm ; bcs <skip>      ->  A <= imm-1      (dispatch taken for A < imm)
    cmp #imm ; bcc <skip>      ->  A >= imm        (lower bound only, no upper bound)
    cmp #imm ; beq/bne <skip>  ->  no numeric bound (equality test)

Everything else is classified as:
    data      index comes from a game variable (no code bound; a bound would need a type/liveness
              argument about that variable),
    computed  index is `adc`/`sbc`-derived (wraps mod 256, so any A is possible),
    none      index is a constant.

The census is *deliberately conservative*: a site without a `bcs` guard keeps `maxA = 127`, so the
reachable RAM set stays an over-approximation.

Usage: python tools/guard_census.py [--json]
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..')
LISTING = os.path.join(ROOT, '.cache', 'smb.txt')

MNEM = ('adc|and|asl|bcc|bcs|beq|bit|bmi|bne|bpl|brk|bvc|bvs|clc|cld|cli|clv|cmp|cpx|cpy|dec|dex|'
        'dey|eor|inc|inx|iny|jmp|jsr|lda|ldx|ldy|lsr|nop|ora|pha|php|pla|plp|rol|ror|rti|rts|sbc|'
        'sec|sed|sei|sta|stx|sty|tax|tay|tsx|txa|txs|tya')
INSN = re.compile(r'\b(' + MNEM + r')\b\s*(.*)$', re.I)
LABEL = re.compile(r'^[0-9a-f]{4}:\s+((?:[0-9a-f]{2} )+)\s*(.*)$', re.I)

# instructions that write A
WRITES_A = {'lda', 'tya', 'pla', 'adc', 'sbc', 'and', 'ora', 'eor', 'asl', 'lsr', 'rol', 'ror',
            'txa'}

# Sites where the bound is not a plain `cmp/bcs` pair directly before the jsr.  Each entry names
# the instructions that justify it, and `census()` re-finds them in the listing, so a listing edit
# breaks the census instead of silently changing the number.
OVERRIDES = {
    0xC27F: dict(maxA=0x7F,
                 evidence='CHECKPOINTENEMYID: cmp #$15 @ C26E ; bcs InitEnemyRoutines @ C270 - but'
                          ' the label InitEnemyRoutines is the jsr @ C27F itself, so the branch skips'
                          ' the `tay` @ C272 and the dispatch value is the stale Y, not Enemy_ID.'
                          ' Measured on 4:54.032: A in {0,2,3,5,6,7,12,14,17,18,20,21,24,27,29,38,'
                          '39,40,45,47,52}; no static bound.',
                 verify=[(0xC26E, 'cmp', '#$15'), (0xC270, 'bcs', 'InitEnemyRoutines'),
                         (0xC27E, 'tya', '')],
                 note='no bound: the guard does not gate the dispatch (its label is the jsr)'),
    0x92C8: dict(maxA=0x07, evidence='ldy #$08 @ 92B5 ; dey @ 92BA ; jsr AreaParserTasks @ 92BC',
                 verify=[(0x92B5, 'ldy', '#$08'), (0x92BA, 'dey', '')],
                 note='index is Y, set to 8 by the only caller and decremented before the jsr'),
    0xBDBD: dict(maxA=127, evidence='cmp #$09 @ BDB7 ; bcc BlockCode @ BDB9 (no upper bound)',
                 verify=[(0xBDB7, 'cmp', '#$09'), (0xBDB9, 'bcc', 'BlockCode')],
                 note='A<=8 or A=block-5: data-bounded only, so 127'),
}


def instructions():
    out = []
    for line in open(LISTING, encoding='utf-8', errors='replace'):
        m = LABEL.match(line.rstrip())
        if not m:
            continue
        addr = int(line.split(':')[0], 16)
        body = m.group(2).split(';')[0]
        im = INSN.search(body)
        if not im:
            continue
        out.append((addr, im.group(1).lower(), im.group(2).strip()))
    return out


def sites(ins):
    return [a for a, mn, op in ins if mn == 'jsr' and op.lower().startswith('jumpengine')]


def census():
    ins = instructions()
    by_addr = {a: i for i, (a, _, _) in enumerate(ins)}
    rows = []
    for site in sites(ins):
        i = by_addr[site]
        # index source: last A-writing instruction before the jsr
        src = None
        for a, mn, op in reversed(ins[max(0, i - 6):i]):
            if mn in WRITES_A:
                src = (a, mn, op)
                break
        # guard: `cmp #imm` followed by a conditional branch, with no A write in between
        guard = None
        for j in range(max(0, i - 12), i - 1):
            a, mn, op = ins[j]
            if mn != 'cmp' or not op.startswith('#'):
                continue
            nxt = ins[j + 1] if j + 1 < i else None
            if nxt is None or nxt[1] not in ('bcs', 'bcc', 'beq', 'bne'):
                continue
            if any(ins[k][1] in WRITES_A for k in range(j + 2, i)):
                continue
            imm = int(op.replace('#', '').replace('$', ''), 16) if '$' in op else int(op[1:])
            guard = dict(cmp_addr=a, imm=imm, branch=nxt[1], branch_addr=nxt[0],
                         branch_target=nxt[2])
            break

        if site in OVERRIDES:
            o = OVERRIDES[site]
            maxa = o['maxA']
            kind = 'code' if maxa < 127 else 'data'
            ev = o['evidence']
            for addr, mn, operand in o['verify']:
                j = by_addr.get(addr)
                assert j is not None, f'census: ${addr:04X} no longer in the listing'
                got_mn, got_op = ins[j][1], ins[j][2]
                assert got_mn == mn and operand in got_op, (
                    f'census: ${addr:04X} is {got_mn} {got_op!r}, expected {mn} {operand!r}')
        elif guard and guard['branch'] == 'bcs':
            maxa = guard['imm'] - 1
            kind = 'code'
            ev = f"cmp #${guard['imm']:02X} @ {guard['cmp_addr']:04X} ; bcs @ {guard['branch_addr']:04X}"
        elif guard and guard['branch'] == 'bcc':
            maxa = 127
            kind = 'data'
            ev = f"cmp #${guard['imm']:02X} @ {guard['cmp_addr']:04X} ; bcc (lower bound only)"
        elif src and src[1] in ('adc', 'sbc'):
            maxa = 127
            kind = 'computed'
            ev = f"{src[1]} {src[2]} @ {src[0]:04X} (wraps mod 256)"
        else:
            maxa = 127
            kind = 'data'
            ev = (f"{src[1]} {src[2]} @ {src[0]:04X}" if src else 'no index source found')

        rows.append(dict(site=site, maxa=maxa, kind=kind, evidence=ev,
                         src=None if src is None else f'{src[1]} {src[2]}'))
    return rows


def main():
    rows = census()
    if '--json' in sys.argv:
        print(json.dumps(rows, indent=1))
        return
    print(f"{'site':>6} {'class':>9} {'maxA':>5}  evidence")
    for r in rows:
        print(f"${r['site']:04X} {r['kind']:>9} {r['maxa']:>5}  {r['evidence']}")
    bounded = [(r['site'], r['maxa']) for r in rows if r['maxa'] < 127]
    print(f"\ncode-bounded sites: {len(bounded)}/{len(rows)} ("
          + ', '.join(f'${s:04X} <= {m}' for s, m in bounded) + ')')
    print(f"sites without a code bound: {len(rows) - len(bounded)}")


if __name__ == '__main__':
    main()
