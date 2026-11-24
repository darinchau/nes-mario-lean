"""R3: generic "insert k idle frames here, when does the hand-off happen?" probe.

margin.py does this for whole-level hand-offs (insert at the flagpole grab / pipe
entry).  This tool does the same for *any* frame, which is what is needed for the
hand-offs margin.py skips (sub-level pipe exits, the warp-zone corridor, ...).

    python tools/route/probe.py --insert 563 --objective ctrl --ks 0-168
    python tools/route/probe.py --insert 7246 --objective ctrl --ks 0-168 --event 7722

`--event F` additionally reports the first frame >= the objective at which
OperMode==2 (axe), which is handy for 8-4.
"""
import argparse
import json
import os
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

from search import harness as H          # noqa: E402
from search import movie as M            # noqa: E402
from search import nes as N              # noqa: E402
from search.nes import Emu, RAM          # noqa: E402

CACHE = os.path.join(N.ROOT, '.cache')
_W, _L, _A = RAM['WorldNumber'], RAM['LevelNumber'], RAM['AreaNumber']


def _key(n):
    return (int(n[_W]), int(n[_L]), int(n[_A]))


def _ctrl(n):
    return (int(n[RAM['OperMode']]) == 1 and int(n[RAM['OperMode_Task']]) == 3
            and int(n[RAM['GameEngineSubroutine']]) == 8)


def _worker(job):
    state, insert, k, pads, objective, cap = job
    emu = Emu(N.ROM)
    emu.load(state)
    n = emu.nes
    key0 = _key(n)
    idx = insert
    for _ in range(k):
        emu.step(0)
    # replay TAS inputs from `insert` (the route plays out k frames later)
    out = dict(k=k, area=None, ctrl=None, axe=None)
    t = insert
    for i in range(cap):
        if t + i < len(pads):
            emu.step(pads[t + i])
        else:
            emu.step(0)
        f = insert + k + i
        if out['area'] is None and _key(n) != key0:
            out['area'] = f
        if out['ctrl'] is None and _ctrl(n):
            out['ctrl'] = f
        if objective == 'axe' and int(n[RAM['OperMode']]) == 2:
            out['axe'] = f
            break
        if out['ctrl'] is not None and objective == 'ctrl':
            break
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--insert', type=int, required=True)
    ap.add_argument('--objective', default='ctrl', choices=['ctrl', 'area', 'axe'])
    ap.add_argument('--ks', default='0-168', help='e.g. 0-168 or 0,1,2')
    ap.add_argument('--cap', type=int, default=1200)
    ap.add_argument('--jobs', type=int, default=6)
    ap.add_argument('--label', default='')
    args = ap.parse_args()

    if '-' in args.ks:
        a, b = args.ks.split('-')
        ks = list(range(int(a), int(b) + 1))
    else:
        ks = [int(x) for x in args.ks.split(',')]

    pads = M.tas_pads()
    h = H.TasHarness(pads)
    st = h.state_at(args.insert)
    jobs = [(st, args.insert, k, pads, args.objective, args.cap) for k in ks]

    import multiprocessing as mp
    with mp.Pool(args.jobs) as pool:
        res = pool.map(_worker, jobs, chunksize=1)
    res.sort(key=lambda r: r['k'])
    key = dict(ctrl='ctrl', area='area', axe='axe')[args.objective]
    base = res[0][key]
    print('insert@%d objective=%s base=%s' % (args.insert, args.objective, base))
    dd = {}
    for r in res:
        v = r[key]
        dd[r['k']] = None if v is None else v - base
    print('k -> delta:', dd)
    flat = [k for k, d in dd.items() if d == 0]
    step = min([k for k, d in dd.items() if d not in (None, 0)], default=None)
    print('forward flat run: %d (max k with delta 0); first step at k=%s -> %s'
          % (max(flat) if flat else -1, step, dd.get(step)))
    out = os.path.join(CACHE, 'route_probe_%d_%s.json' % (args.insert, args.objective))
    with open(out, 'w') as f:
        json.dump(dict(insert=args.insert, objective=args.objective, base=base,
                       label=args.label, res=res, delta=dd), f, indent=1)
    print('wrote', out)


if __name__ == '__main__':
    main()
