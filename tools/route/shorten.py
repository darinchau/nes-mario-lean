"""R3: how sensitive is the objective (axe frame) to a genuine 1-frame speedup?

`margin.py` inserts IDLE frames (a slowdown) at a segment boundary.  This tool does
the opposite and does it *safely*: it DELETES k input frames at indices t with
pads[t] == pads[t+1] (the same input twice in a row).  Deleting one of two
identical inputs leaves the input sequence unchanged, so the whole game state is
shifted exactly 1 frame earlier - a genuine 1-frame speedup of the run, with no
risk of breaking the route.  Replaying from power-on then shows what that frame is
worth at the objective:

    objective  = first frame with OperMode == 2            (the axe, TAS = 17866)
    loads      = frames at which (WorldNumber,LevelNumber,AreaNumber) changes

    python tools/route/shorten.py --level 1-1 --ks 1-8
    python tools/route/shorten.py --level 8-4 --ks 1-6 --jobs 6
"""
import argparse
import json
import os
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

from search import movie as M            # noqa: E402
from search import nes as N              # noqa: E402
from search.nes import RAM               # noqa: E402

CACHE = os.path.join(N.ROOT, '.cache')
_W, _L, _A = RAM['WorldNumber'], RAM['LevelNumber'], RAM['AreaNumber']
_OM = RAM['OperMode']
_NL = RAM['NumberOfLives']
_PL = RAM['Player_PageLoc']
_PX = RAM['Player_X_Position']

# gameplay windows (ctrl .. lever) per level, from .cache/route_margin_ctrl.json
WINDOWS = {
    '1-1': (195, 1287),
    '1-2warp': (2485, 3765),
    '4-1': (3980, 5423),
    '4-2warp': (6583, 7722),
    '8-1': (7932, 10343),
    '8-2': (10978, 12474),
    '8-3': (13121, 14549),
    '8-4': (15222, 17866),
}


def candidates(pads, lo, hi, spacing=16):
    """indices t in [lo,hi) with pads[t]==pads[t+1]!=0, spaced >= spacing apart"""
    out = []
    last = -10 ** 9
    for t in range(lo, hi):
        if pads[t] == pads[t + 1] and pads[t] != 0 and t - last >= spacing:
            out.append(t)
            last = t
    return out


def _worker(job):
    k, drop, pads, cap = job
    pads2 = np.delete(pads, drop)
    emu = N.Emu()
    n = emu.nes
    key0 = (int(n[_W]), int(n[_L]), int(n[_A]))
    loads = []
    axe = None
    lives0 = int(n[_NL])
    deaths = 0
    maxpos = 0
    for i in range(min(len(pads2), cap)):
        emu.step(int(pads2[i]))
        key = (int(n[_W]), int(n[_L]), int(n[_A]))
        if key != key0:
            loads.append(i)
            key0 = key
        lv = int(n[_NL])
        if lv < lives0:
            deaths += 1
        lives0 = lv
        p = int(n[_PL]) * 256 + int(n[_PX])
        if p > maxpos:
            maxpos = p
        if int(n[_OM]) == 2:
            axe = i
            break
    return dict(k=k, drop=drop, loads=loads, axe=axe, frames=len(pads2),
                deaths=deaths, maxpos=maxpos, lives=lives0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--level', default='all')
    ap.add_argument('--ks', default='1-6')
    ap.add_argument('--spacing', type=int, default=16)
    ap.add_argument('--at', default='',
                    help='comma list of exact frames to delete (snapped forward to a '
                         'frame t with pads[t]==pads[t+1]); overrides --ks')
    ap.add_argument('--cap', type=int, default=18000)
    ap.add_argument('--jobs', type=int, default=6)
    args = ap.parse_args()
    if '-' in args.ks:
        a, b = args.ks.split('-')
        ks = list(range(int(a), int(b) + 1))
    else:
        ks = [int(x) for x in args.ks.split(',')]

    pads = M.tas_pads()
    levels = list(WINDOWS) if args.level == 'all' else [args.level]
    jobs = []
    meta = []
    if args.at:
        for lv in levels:
            lo, hi = WINDOWS[lv]
            cand = candidates(pads, lo, hi, 1)
            for spec in [s for s in args.at.split(',') if s]:
                t = int(spec)
                t = next((c for c in cand if c >= t), None)
                if t is None:
                    continue
                jobs.append((1, [t], pads, args.cap))
                meta.append(lv)
    for lv in ([] if args.at else levels):
        lo, hi = WINDOWS[lv]
        cand = candidates(pads, lo, hi, args.spacing)
        for k in ks:
            drop = cand[:k]
            if len(drop) < k:
                continue
            jobs.append((k, drop, pads, args.cap))
            meta.append(lv)
    import multiprocessing as mp
    with mp.Pool(args.jobs) as pool:
        res = pool.map(_worker, jobs, chunksize=1)

    base_loads = None
    out = []
    print('%-8s %2s %-14s %-30s %8s %-6s %s' % ('level', 'k', 'deleted', 'loads', 'axe', 'deaths', 'maxpos'))
    for lv, r in zip(meta, res):
        if base_loads is None:
            base_loads = r['loads']
        dl = '' if r['loads'] == base_loads else '  d=%s' % (
            [a - b for a, b in zip(r['loads'], base_loads)]
            if len(r['loads']) == len(base_loads) else r['loads'])
        print('%-8s %2d %-14s %-30s %8s %-6d %d%s' % (
            lv, r['k'], r['drop'][:4], r['loads'], r['axe'], r['deaths'],
            r['maxpos'], dl))
        out.append(dict(level=lv, **r))
    p = os.path.join(CACHE, 'route_shorten_%s.json' % args.level)
    with open(p, 'w') as f:
        json.dump(out, f, indent=1)
    print('wrote', p)


if __name__ == '__main__':
    main()
