#!/usr/bin/env python3
"""Check the executed *transitions* against the block-level call graph.

`pc_audit` records every non-fall-through control transfer (`AUDIT_NEXT` + `AUDIT_XFERS`, one
uint32 `from << 16 | to` per distinct transition).  This script classifies each record against
`tools/callgraph.py`'s relation:

  intra      from and to in the same block          (branches; block-level relation is coarser)
  edge       (block from -> block to) is in the relation  (jsr/jmp/branch/dispatch)
  return     the transferring instruction is rts/rti/brk  (returns go to call site + 3, i.e. into
             the middle of the caller block, so they are never block-start edges)
  interrupt  transfer into an interrupt/reset vector block
  UNKNOWN    anything else -- a transfer the relation cannot explain

Usage: python tools/xfer_check.py [--xfers .cache/xfers.bin]
"""
import argparse
import bisect
import struct
import sys

import callgraph
import jumpengine_tables as je

RETURN = ('rts', 'rti', 'brk')
BRANCH = ('jsr', 'jmp', 'beq', 'bne', 'bcc', 'bcs', 'bpl', 'bmi', 'bvc', 'bvs')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--xfers', default='.cache/xfers.bin')
    a = ap.parse_args()

    blocks, _alias, instr, _starts, labels_at = callgraph.parse()
    l2a = {v: k for k, v in labels_at.items()}
    mn = {addr: m for addr, m, _o in instr}
    bstart = [b['start'] for b in blocks]

    def blk(addr):
        i = bisect.bisect_right(bstart, addr) - 1
        return i if i >= 0 else None

    def resolve(op):
        if not op:
            return None
        head = op.split(',')[0].strip().split('+')[0].strip()
        if head.startswith('$') and len(head) == 5:
            try:
                return int(head[1:], 16)
            except ValueError:
                return None
        return l2a.get(head)

    edges = set()
    for addr, m, op in instr:
        if m in BRANCH:
            t = resolve(op)
            i, j = blk(addr), blk(t) if t is not None else None
            if i is not None and j is not None:
                edges.add((i, j))
    prg, _ = je.load_rom()
    ls = je.label_starts()
    for site in je.sites():
        i = blk(site)
        for k in range(je.table_length(prg, site, ls)):
            j = blk(je.target_at(prg, site, k))
            if i is not None and j is not None:
                edges.add((i, j))

    raw = open(a.xfers, 'rb').read()
    recs = [(r >> 16, r & 0xFFFF) for r in
            (struct.unpack('<I', raw[i:i + 4])[0] for i in range(0, len(raw), 4))]

    indirect = {addr for addr, m, op in instr if m == 'jmp' and op.startswith('(')}
    disp_targets = set()
    for site in je.sites():
        for k in range(je.table_length(prg, site, ls)):
            j = blk(je.target_at(prg, site, k))
            if j is not None:
                disp_targets.add(j)

    counts = {'intra': 0, 'edge': 0, 'return': 0, 'dispatch': 0, 'interrupt': 0}
    unknown = []
    for f, t in recs:
        bf, bt = blk(f), blk(t)
        if bt is None:
            unknown.append((f, t, 'no block'))
        elif bf == bt:
            counts['intra'] += 1
        elif (bf, bt) in edges:
            counts['edge'] += 1
        elif mn.get(f) in RETURN:
            counts['return'] += 1
        elif f in indirect:
            if bt in disp_targets:
                counts['dispatch'] += 1
            else:
                unknown.append((f, t, 'dispatch target not enumerated'))
        elif t in (0x8082, 0x8000, 0xFFF0):
            counts['interrupt'] += 1
        else:
            unknown.append((f, t, 'missing edge'))

    print(f"transfers={len(recs)} " + ' '.join(f'{k}={v}' for k, v in counts.items())
          + f' unknown={len(unknown)}')
    for f, t, why in unknown[:20]:
        print(f'  {f:04X} -> {t:04X}  {why}  '
              f'({blocks[blk(f)]["name"]} -> '
              f'{blocks[blk(t)]["name"] if blk(t) is not None else "?"})')
    return 0 if not unknown else 4


if __name__ == '__main__':
    sys.exit(main())
