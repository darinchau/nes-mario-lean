#!/usr/bin/env python3
"""Validate the block-level call graph against a real run.

Reads the coverage bitmap written by `pc_audit` (`AUDIT_COVER=path`), marks which blocks in
`tools/callgraph.py`'s partition actually executed, and compares that with the blocks the call
graph predicts reachable from the three hardware roots.  Any executed-but-unpredicted block is an
edge the extractor missed; a predicted-but-unexecuted block is merely a route the movie skips.

Usage: python tools/cover_check.py [--cover .cache/cover.bin]
"""
import argparse
import bisect

import callgraph


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cover', default='.cache/cover.bin')
    a = ap.parse_args()

    blocks, _alias, instr, starts, labels_at = callgraph.parse()
    l2a = {v: k for k, v in labels_at.items()}
    import jumpengine_tables as je
    prg, _ = je.load_rom()
    sites = je.sites()
    ls = je.label_starts()
    lens = {s: je.table_length(prg, s, ls) for s in sites}

    cover = open(a.cover, 'rb').read()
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

    edges = {}
    for addr, mn, op in instr:
        if mn not in ('jsr', 'jmp', 'beq', 'bne', 'bcc', 'bcs', 'bpl', 'bmi', 'bvc', 'bvs'):
            continue
        t = resolve(op)
        if t is None:
            continue
        i, j = blk(addr), blk(t)
        if i is not None and j is not None:
            edges.setdefault(i, set()).add(j)
    for s in sites:
        src = blk(s)
        for k in range(lens[s]):
            dst = blk(je.target_at(prg, s, k))
            if src is not None and dst is not None:
                edges.setdefault(src, set()).add(dst)

    roots = {blk(0x8000), blk(0x8082), blk(0xFFF0)} - {None}
    pred, stack = set(roots), list(roots)
    while stack:
        n = stack.pop()
        for m in edges.get(n, ()):
            if m not in pred:
                pred.add(m)
                stack.append(m)

    executed = {i for i, b in enumerate(blocks)
                if any(cover[x] for x in range(b['start'], b['end'] + 1))}
    missing = sorted(executed - pred)
    print(f'blocks={len(blocks)} executed={len(executed)} predicted={len(pred)} '
          f'executed_not_predicted={len(missing)}')
    for i in missing[:25]:
        b = blocks[i]
        print(f"  MISS {b['name']}@${b['start']:04X}-${b['end']:04X}")

    writers = {i for i, b in enumerate(blocks)
               if any(mn in ('sta', 'stx', 'sty') and op and op[:3] in ('$06', '$07')
                      for addr, mn, op in instr if b['start'] <= addr <= b['end'])}
    print(f'writers={len(writers)} executed={len(writers & executed)}')


if __name__ == '__main__':
    main()
