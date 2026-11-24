"""R3: decompose the level-end pipeline from RAM.

For a level-end hand-off, prints, per inserted-k, the frame of every stage of the
end sequence (see `PlayerEndLevel` / `RunStarFlagObj` in decompiled.html):

    grab   first frame with GameEngineSubroutine in {4,5}  (FlagpoleSlide)
    sfc    first frame with StarFlagTaskControl != 0       (PlayerEndLevel starts)
    t2..t5 frame at which StarFlagTaskControl reaches 2..5  (RunStarFlagObj tasks:
           1 = GameTimerFireworks, 2 = AwardGameTimerPoints, 3 = RaiseFlag,
           4 = DelayToAreaEnd, 5 = hand-off to the next area)
    load   area change (LoadAreaPointer)
    ctrl   next level's controlStart

    python tools/route/ends.py --insert 1287 --ks 0-40
"""
import argparse
import json
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

from search import harness as H          # noqa: E402
from search import movie as M            # noqa: E402
from search import nes as N              # noqa: E402
from search.nes import Emu, RAM          # noqa: E402

CACHE = os.path.join(N.ROOT, '.cache')
_W, _L, _A = RAM['WorldNumber'], RAM['LevelNumber'], RAM['AreaNumber']
_GES = RAM['GameEngineSubroutine']
# not in the tools/search symbol table: StarFlagTaskControl $0746, GameTimerDisplay $07F8
_SFC = 0x0746
_TD = [0x07F8, 0x07F9, 0x07FA]


def _key(n):
    return (int(n[_W]), int(n[_L]), int(n[_A]))


def _timer(n):
    return 100 * int(n[_TD[0]]) + 10 * int(n[_TD[1]]) + int(n[_TD[2]])


def _worker(job):
    state, insert, k, pads, cap = job
    emu = Emu(N.ROM)
    emu.load(state)
    n = emu.nes
    key0 = _key(n)
    for _ in range(k):
        emu.step(0)
    out = dict(k=k, grab=None, grab_y=None, grab_timer=None, sfc=None,
               t2=None, t3=None, t4=None, t5=None, load=None, ctrl=None)
    sfc = int(n[_SFC])
    t = insert
    for i in range(cap):
        f = insert + k + i
        emu.step(pads[t + i] if t + i < len(pads) else 0)
        if out['grab'] is None and int(n[_GES]) in (4, 5):
            out['grab'] = f
            out['grab_y'] = int(n[RAM['Player_Y_Position']])
            out['grab_timer'] = _timer(n)
        v = int(n[_SFC])
        if v != sfc:
            if out['sfc'] is None and v != 0:
                out['sfc'] = f
            for tv in (2, 3, 4, 5):
                if out['t%d' % tv] is None and v >= tv:
                    out['t%d' % tv] = f
            sfc = v
        if out['load'] is None and _key(n) != key0:
            out['load'] = f
        if out['load'] is not None and (int(n[RAM['OperMode']]) == 1
                                        and int(n[RAM['OperMode_Task']]) == 3
                                        and int(n[_GES]) == 8):
            out['ctrl'] = f
            break
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--insert', type=int, required=True)
    ap.add_argument('--ks', default='0-40')
    ap.add_argument('--cap', type=int, default=1400)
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
    jobs = [(st, args.insert, k, pads, args.cap) for k in ks]
    import multiprocessing as mp
    with mp.Pool(args.jobs) as pool:
        res = pool.map(_worker, jobs, chunksize=1)
    res.sort(key=lambda r: r['k'])
    base = res[0]
    print('insert@%d (%s)' % (args.insert, args.label))
    print('  k  grab  d_grab  sfc   t2    t3    t4    t5   load  d_load  ctrl d_ctrl  timer')
    show = (len(res) <= 45)
    prev = None
    for r in res:
        def d(v, b):
            return '' if v is None or b is None else '%+d' % (v - b)
        sig = (r['load'], r['ctrl'], r['grab_timer'])
        if show or sig != prev:
            print('  %3d %6s %6s %5s %5s %5s %5s %5s %6s %6s %5s %6s  %s' % (
                r['k'], r['grab'], d(r['grab'], base['grab']), r['sfc'], r['t2'],
                r['t3'], r['t4'], r['t5'], r['load'], d(r['load'], base['load']),
                r['ctrl'], d(r['ctrl'], base['ctrl']), r['grab_timer']))
        prev = sig
    out = os.path.join(CACHE, 'route_ends_%d.json' % args.insert)
    with open(out, 'w') as f:
        json.dump(dict(insert=args.insert, label=args.label, res=res), f, indent=1)
    print('wrote', out)


if __name__ == '__main__':
    main()
