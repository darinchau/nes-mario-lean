"""Exhaustive (Pareto) search over the room's full state space, with backpointers.

State: (speed, facing, movingdir, x24, y, y-speed, y-moveforce, y-dummy, jump-index).
Frames come from the TAS trace so that `GameEngineSubroutine`/`AreaType` are the real ones;
the pad stream is free.

Dominance: inside a bucket that fixes everything the future can see except the two horizontal
coordinates, a state with `speed >= V'` and `x24 >= x'` dominates.  That is sound because every
horizontal transition is monotone in both, and nothing else reads them.

`CAP` bounds the states per frame.  The run reports whether the cap ever bound; if it never does,
the frontier is complete and the crossing time is a search over *all* pad sequences, not a beam.
"""

import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import accel_abs as A
import ramp_y as R
import vertical as V

CAP = 400000
BAND = (96, 111)
XSTOP = 18 * 65536 + 192 * 256       # page 18, x = 192


def step(st, pad, r, segs):
    (v, fa, md, x, y, vy, ymf, dum, k) = st
    grounded = R.floor_at(segs, x) == y
    jump = bool(grounded and (pad & 0x80))
    mode = R.ramp.AIR if (jump or not grounded) else R.ramp.GROUND
    v2, f2, m2, spd2 = R.ramp.step_map((v, fa, md), mode, pad, r['ges'], r['area'])
    x2 = x + 16 * spd2
    if jump:
        k2 = V.jump_index(abs(V.s8(v2 >> 8)))
        y2, _, vy2, ymf2, dum2 = V.vstep(y, 0, V.JUMP_SPEED[k2], V.INIT_MFORCE[k2],
                                         dum, V.JUMP_FORCE[k2])
    elif grounded:
        y2, vy2, ymf2, dum2, k2 = y, 0, 0, dum, k
    else:
        y2, vy2, ymf2, dum2, g = R.vy_after(y, vy, ymf, dum, V.FALL_FORCE[k], x2, segs)
        k2 = V.jump_index(abs(V.s8(v2 >> 8))) if g else k
    return (v2, f2, m2, x2, y2, vy2, ymf2, dum2, k2)


def run(rows, alpha=R.ALPHA, verbose=True):
    segs = R.floors(rows)
    st0 = (0, rows[0]['facing'], rows[0]['movingdir'], A.ENTRY_X24, 144, 0, 0, 0,
           V.jump_index(0))
    cur = {st0: (None, None)}
    parents, capped = [], False
    maxes = []
    for i, r in enumerate(rows):
        al = [r['pad']] if i == 0 else alpha
        nxt = {}
        for st in cur:
            for pad in al:
                ns = step(st, pad, r, segs)
                if ns not in nxt:
                    nxt[ns] = (st, pad)
        buckets = {}
        for st in nxt:
            buckets.setdefault(st[1:3] + st[4:9], []).append(st)
        keep = []
        for lst in buckets.values():
            lst.sort(key=lambda s: (-s[0], -s[3]))
            bestx = -1
            for st in lst:
                if st[3] > bestx:
                    bestx = st[3]
                    keep.append(st)
        left = len(rows) - i
        need = XSTOP - 640 * left
        keep = [st for st in keep if st[3] >= need]
        if len(keep) > CAP:
            capped = True
            keep.sort(key=lambda s: -s[3])
            keep = keep[:CAP]
        parents.append(nxt)
        cur = {st: nxt[st] for st in keep}
        maxes.append(max(s2[3] for s2 in cur))
        if verbose and (i % 20 == 0 or i > len(rows) - 6):
            print(f'  t={i + 1:3d} states={len(cur):6d} best_x24={max(s[3] for s in cur):8d}')
    return cur, parents, capped, maxes


def crossing(cur):
    best = None
    for st in cur:
        if st[3] >= XSTOP and BAND[0] <= st[4] <= BAND[1]:
            if best is None or st[3] > best[3]:
                best = st
    return best


def trail(parents, st):
    pads = []
    for i in range(len(parents) - 1, -1, -1):
        pr = parents[i].get(st)
        if pr is None:
            break
        st, pad = pr
        pads.append(pad)
    return list(reversed(pads))


def main():
    rows = A.load_csv()
    cur, parents, capped, maxes = run(rows)
    json.dump(maxes, open(os.path.join('.cache','endgame','frontier_max.json'),'w'))
    print(f'cap bound: {capped}   final states: {len(cur)}')
    best = crossing(cur)
    print('best crossing state:', best)
    if best:
        pads = trail(parents, best)
        out = os.path.join('.cache', 'endgame', 'exhaust_pads.json')
        json.dump(pads, open(out, 'w'))
        print(f'pad sequence length {len(pads)}, wrote {out}')


if __name__ == '__main__':
    main()
