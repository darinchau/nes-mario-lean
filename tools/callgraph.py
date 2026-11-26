#!/usr/bin/env python3
"""Call graph over the SMB listing at *block* granularity.

Reuses `pc_map.LINE` / `pc_map.mnemonic_of` (the parser validated to 10,701 instruction starts).

Block structure comes from the listing's own layout: this listing prints labels in the column
between the hex bytes and the mnemonic, and a block ends at a control-flow terminator
(`rts` / `rti` / `jmp`).  A labelled address that follows a terminator (or precedes the first
instruction) therefore *opens* a block; any other label is a loop label inside the current block
and is recorded as an alias of it.  This is what distinguishes a routine from its internal labels
(e.g. `ChkRow14` at `$95B3` is an alias of the routine that contains it, not a routine).

Edges: `jsr` / `jmp` instructions whose operand is a label.  `jmp ($0006)` is the ROM's only
indirect transfer, so the direct-call relation is complete apart from the 18 `JumpEngine`
dispatch sites, which are modelled separately (notes/64).

Usage: python tools/callgraph.py [--stores 06,07] [--lean-out PATH]
"""
import argparse
import bisect
from collections import defaultdict

import pc_map

LABEL = __import__('re').compile(r'^[A-Za-z_]\w*$')
MARK = chr(0x25BC)
TERMINATORS = ('rts', 'rti', 'jmp')


def parse(path=pc_map.LISTING):
    """Return (blocks, aliases, instr).

    blocks  : list of (start, end, name) covering the instruction stream, in address order
    aliases : label -> block name (for labels that are not block starts)
    instr   : list of (addr, mnemonic, operand)
    """
    instr = []
    labels_at = {}
    pending = []
    for raw in open(path, encoding='utf-8', errors='replace'):
        line = raw.strip()
        m = pc_map.LINE.match(line)
        if not m:
            # this listing prints routine labels on their own (indented, colon-less) line
            if LABEL.match(line) and line.lower() not in pc_map.MNEMONICS:
                pending.append(line)
            continue
        addr = int(m.group(1), 16)
        mn = pc_map.mnemonic_of(line)
        # bind pending labels to the next addressed line, instruction *or* data directive
        for lb in pending:
            labels_at.setdefault(addr, lb)
        pending = []
        if mn is None:
            continue
        tail = line[m.end(2):].split(';')[0].replace(MARK, ' ').split()
        mn_pos = next((i for i, t in enumerate(tail) if t.lower() == mn), len(tail))
        for tok in tail[:mn_pos]:
            if LABEL.match(tok):
                labels_at.setdefault(addr, tok)
                break
        op = tail[mn_pos + 1] if mn_pos + 1 < len(tail) else ''
        if mn in ('jsr', 'jmp') or mn.startswith('b'):
            # operand is the token right after the mnemonic; only a label if one is known
            cand = tail[mn_pos + 1] if mn_pos + 1 < len(tail) else ''
            op = cand
        instr.append((addr, mn, op))

    blocks, aliases = [], {}
    cur = None
    prev_mn = None
    for i, (addr, mn, _op) in enumerate(instr):
        lab = labels_at.get(addr)
        opens = lab is not None and (cur is None or prev_mn in TERMINATORS)
        if cur is None:
            cur = {'start': addr, 'end': addr, 'name': lab or f'loc_{addr:04X}'}
            blocks.append(cur)
        elif opens:
            cur = {'start': addr, 'end': addr, 'name': lab}
            blocks.append(cur)
        elif lab is not None:
            aliases[lab] = cur['name']
        cur['end'] = addr
        prev_mn = mn
    # labels on an address that opens a block are the block name itself
    starts = [b['start'] for b in blocks]
    return blocks, aliases, instr, starts, labels_at


def block_of(blocks, starts, addr):
    i = bisect.bisect_right(starts, addr) - 1
    return blocks[i]['name'] if i >= 0 else None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--stores', default='06,07')
    ap.add_argument('--lean-out', default=None)
    ap.add_argument('--tables', action='store_true', help='add jsr JumpEngine dispatch edges')
    a = ap.parse_args()

    blocks, aliases, instr, starts, labels_at = parse()
    # Nodes are *labelled addresses*: an entry point is exactly where control can be transferred.
    node_of_addr = dict(labels_at)
    # keep only addresses the validated decoder says are instruction starts, so data labels
    # (graphics, tables) never enter the transfer relation
    import os
    starts_bin = os.path.join(os.path.dirname(pc_map.LISTING), 'allstarts_full.bin')
    if os.path.exists(starts_bin):
        w = open(starts_bin, 'rb').read()
        before = len(node_of_addr)
        node_of_addr = {a: n for a, n in node_of_addr.items() if a < len(w) and w[a]}
        print(f'node filter: {before} labels -> {len(node_of_addr)} code nodes')
    lab_addr = {}
    for addr, nm in labels_at.items():
        lab_addr.setdefault(nm, addr)
    for b in blocks:                      # unique, address-qualified node names
        b['name'] = f"{b['name']}@{b['start']:04X}"
    keys = [b['name'] for b in blocks]
    print(f'instructions {len(instr)}  blocks {len(keys)}  labelled addrs {len(labels_at)}')

    def node_for(addr):
        # nodes are blocks: a table may target an unlabelled block start, e.g. `$9806`
        return block_of(blocks, starts, addr)

    cg = defaultdict(set)
    for addr, mn, op in instr:
        if not (mn in ('jsr', 'jmp') or (mn.startswith('b') and len(mn) == 3)):
            continue
        tgt = alias_addr.get(op) if False else None
    for addr, mn, op in instr:
        if not (mn in ('jsr', 'jmp') or (mn.startswith('b') and len(mn) == 3)):
            continue
        t = lab_addr.get(op)
        if t is None:
            continue
        src, dst = node_for(addr), node_for(t)
        if src and dst:
            cg[src].add(dst)

    dispatch = defaultdict(set)
    if a.tables:
        import jumpengine_tables as je
        prg, _ = je.load_rom()
        jstarts = je.label_starts()
        for site in je.sites():
            src = node_for(site)
            for i in range(je.table_length(prg, site, jstarts)):
                dst = node_for(je.target_at(prg, site, i))
                if src and dst:
                    dispatch[src].add(dst)

    callers = defaultdict(set)
    for src, dsts in cg.items():
        for d in dsts:
            callers[d].add(src)

    if a.tables:
        import jumpengine_tables as je
        prg, _ = je.load_rom()
        jstarts = je.label_starts()
        for site in je.sites():
            src = node_for(site)
            le = je.table_length(prg, site, jstarts)
            for k in range(le):
                dst = node_for(je.target_at(prg, site, k))
                if src and dst:
                    dispatch[src].add(dst)
        print(f'dispatch edges: {sum(len(v) for v in dispatch.values())} over {len(dispatch)} sites')
    disp_of = defaultdict(set)
    for src, dsts in dispatch.items():
        for d in dsts:
            disp_of[d].add(src)

    want = {int(s, 16) for s in a.stores.split(',')}

    def is_store(op):
        if not op.startswith('$'):
            return False
        try:
            return int(op[1:].split(',')[0], 16) in want
        except ValueError:
            return False

    groups = defaultdict(list)
    for addr, mn, op in instr:
        if mn in ('sta', 'stx', 'sty') and is_store(op):
            groups[node_for(addr)].append(addr)

    print(); print(f'{"stores":17s} {"node":22s} {"callers":8s} {"disp":5s} names')
    for node, sites in sorted(groups.items()):
        cs = sorted(callers.get(node, ()))
        ds = sorted(disp_of.get(node, ()))
        print(f'{",".join(f"${x:04X}" for x in sites):17s} {node[:22]:22s} '
              f'{len(cs):<8d} {len(ds):<5d} {", ".join(cs[:3])}')

    HOOKS = (0x8000, 0x8082, 0xFFF0)
    roots = sorted({node_for(h) for h in HOOKS} - {None})
    allcall = {k: set(v) for k, v in callers.items()}
    for k, v in disp_of.items():          # entry edges: inverse of the dispatch relation
        allcall.setdefault(k, set()).update(v)
    names = keys
    noentry = [n for n in names if not allcall.get(n) and n not in roots]
    print(); print(f'hardware roots: {", ".join(roots)}')
    print(f'nodes with no caller and no dispatch entry and not a root: {len(noentry)}')
    print('  ' + ', '.join(noentry[:24]))

    if a.lean_out:

        L = ['import NesMario.Bounds.ZeroPage', '', 'namespace NesMario.CallGraph', '',
             '-- Generated by tools/callgraph.py -- do not edit.', '',
             'set_option maxRecDepth 8192', 'set_option maxHeartbeats 4000000', '',
             '/-- Direct callers (`jsr`/`jmp`/branch) of every labelled address. -/',
             'def callers : List (String × List String) :=', '  [']
        for name in keys:
            inner = ', '.join('"' + c + '"' for c in sorted(callers.get(name, ())))
            L.append(f'   ("{name}", [{inner}]),')
        L += ['  ]', '', 'def names : List String := callers.map (fun e => e.1)', '',
              '/-- Every callee named in `callers` is itself a node: the relation is closed. -/',
              'theorem callers_closed :',
              '    callers.all (fun e => e.2.all (fun c => names.contains c)) = true := by',
              '  decide', '',
              'theorem callers_len : callers.length = %d := by decide' % len(keys), '',
              '/-- Targets of the 18 `jsr JumpEngine` sites, per site node. -/',
              'def dispatch : List (String × List String) :=', '  [']
        for name in keys:
            inner = ', '.join('"' + c + '"' for c in sorted(dispatch.get(name, ())))
            L.append(f'   ("{name}", [{inner}]),')
        L += ['  ]', '',
              'def dispatch_targets : List String := (dispatch.map (fun e => e.2)).flatten', '',
              '/-- Hardware entry nodes: Reset, NMI, and the BRK vector target. -/',
              'def roots : List String := [' + ', '.join('"' + r + '"' for r in roots) + ']', '',
              'def noEntry : List String :=', '  [']
        for nm in noentry:
            L.append(f'   "{nm}",')
        L += ['  ]', '',
              'theorem noEntry_len : noEntry.length = %d := by decide' % len(noentry), '',
              '/-- Machine-checked characterisation over all %d nodes. -/' % len(keys),
              'theorem noEntry_iff_fin :',
              '    ∀ b ∈ names, (noEntry.contains b = true) ↔',
              '      ((callers.all (fun e => e.1 != b || e.2.isEmpty) = true) ∧',
              '       (dispatch.all (fun e => !e.2.contains b) = true) ∧',
              '       (!roots.contains b = true)) := by',
              '  decide', '',
              '/-- Blocks owning a `$06`/`$07` store site. -/',
              'def writerNodes : List String :=', '  [']
        for blk in sorted(groups):
            L.append(f'   "{blk}",')
        L += ['  ]', '',
              'theorem writerNodes_len : writerNodes.length = %d := by decide' % len(groups), '',
              '', 'end NesMario.CallGraph', '']
        with open(a.lean_out, 'w', encoding='utf-8', newline='') as f:
            f.write(chr(10).join(L))
        print(); print(f'wrote {a.lean_out} ({len(keys)} nodes)')


if __name__ == '__main__':
    main()
