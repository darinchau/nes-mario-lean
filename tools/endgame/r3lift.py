"""8-4 room 3: shift the braking-jump landing onto the LEFT half of the exit lip.

The lip is two metatiles: `$10` in page-13 column 4 (abs x 3392-3407) and `$11` in column
5 (3408-3423).  `ChkPBtm` reads the cell at `x+$03` first, so a landing with
`(x+3)>>4 == 4` (x 3380-3391) exits through `$10` (canonical: `AreaPointer` = $02, water)
while x >= 3392 exits through `$11` (observed: $65, `PlayerEntranceCtrl` = $24).

Family, from the canonical state at frame L:
    [L, L+h2)        0x82  (A+Left)   sustained jump, braking
    [L+h2, L+h2+t)   0x02  (Left)     drop A near the apex -> shorter, further-left descent
    [L+h2+t, ...)    0x04  (Down)
Reports, per (L, h2, t): the first frame with GES = 3, the landing x, and the
`AreaPointer` 80 frames after the trigger (the emerge start; $02 = water = good).

Usage
    python tools/endgame/r3lift.py --l 16452:16459 --h2 23:30 --t 0,2,4,6,8,10,12
"""
import argparse
import os
import sys
from multiprocessing import Pool

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path[:0] = [ROOT, _HERE, os.path.dirname(_HERE)]

from endgame import common as C  # noqa: E402
from search.nes import Emu       # noqa: E402

START, TAS_TRIG, LIMIT = 16354, 16549, 16600


def worker(task):
    L, h2, t, g, st = task
    e = Emu()
    e.load(st)
    trig = x_at = None
    for f in range(L, LIMIT):
        ges = int(e.nes[0x0E])
        if ges == 3:
            trig = f
            x_at = (int(e.nes[0x6D]) << 16) | (int(e.nes[0x86]) << 8)
            break
        if ges == 11:
            break
        e.step(0x82 if f < L + h2 else (0x02 if f < L + h2 + t + g else 0x04))
    if trig is None:
        return L, h2, (t, g), None, None, None
    ap = ent = None
    for f in range(trig, trig + 81):
        ap, ent = int(e.nes[0x750]), int(e.nes[0x6EE])
        e.step(0x04)
    return L, h2, (t, g), trig, x_at, (ap, ent)


def main():
    ap_ = argparse.ArgumentParser()
    ap_.add_argument('--l', default='16452:16459')
    ap_.add_argument('--h2', default='23:30')
    ap_.add_argument('--t', default='0,2,4,6,8,10,12')
    ap_.add_argument('--ground', default='0:1', help='frames of 0x02 after the drop before Down')
    ap_.add_argument('--jobs', type=int, default=os.cpu_count() or 4)
    args = ap_.parse_args()
    a, b = (int(v) for v in args.l.split(':'))
    c, d = (int(v) for v in args.h2.split(':'))
    ts = [int(v) for v in args.t.split(',')]
    ga, gb = (int(v) for v in args.ground.split(':'))
    gs = list(range(ga, gb))
    win = C.window(a, LIMIT)
    tasks = [(L, h2, t, g, win[L]) for L in range(a, b) for h2 in range(c, d) for t in ts for g in gs]
    out = []
    with Pool(args.jobs) as pool:
        for r in pool.imap_unordered(worker, tasks, chunksize=2):
            out.append(r)
    hits = [r for r in out if r[3] is not None]
    hits.sort(key=lambda r: (r[3], r[4]))
    print(f"{len(hits)}/{len(out)} triggered; x at trigger, AreaPointer 80 frames later")
    for L, h2, (t, g), trig, x_at, (apv, ent) in hits[:16]:
        col = ((x_at & 0xFF) + 3) >> 4
        print(f"  L={L} h2={h2} t={t:2d} gr={g} trigger {trig} (play {trig - START}, "
              f"{trig - TAS_TRIG:+d}) x={x_at >> 8 & 0xFF} col{col} "
              f"areaptr{apv:02x}{' WATER' if apv == 2 else ''} ent{ent}")


if __name__ == "__main__":
    main()
