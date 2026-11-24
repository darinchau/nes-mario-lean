"""Exhaustive 1-mutation sweep of the final 8-4 room (task B1 experiment 60).

Frame convention as in `tools/endgame/common.py`: `state_at(f)` is the state in which movie
frame `f` is played; the TAS first reaches `OperMode = 2` in `state_at(17867)`.

For every movie frame `f` in the room (`17588 <= f < 17866`) and every one of the 256 pad
bytes `p != tas[f]`, play `p` at `f` and then the TAS pads, and record the first state index
`t` at which `OperMode = 2`.  `t < 17867` would be a **faster finish**.

The suffix search is pruned with a *sound* bound: a touch during frame `u` needs
`x24 <= x24(state_at(u)) + 640` (one frame of `MoveObjectHorizontally`, `Player_X_Speed = 40`)
to reach the axe's `x24 >= 1228032` (notes 47 §54), so a run at `state_at(t)` with
`x24(t) + 640*(17866 - t) < 1228032` can no longer be faster and is abandoned.

Usage:  python tools/endgame/mutate84.py [--jobs N] [--lo 17588] [--hi 17866]
"""
import argparse
import os
import sys
import time

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)

import numpy as np                     # noqa: E402

from tools.endgame import common as C  # noqa: E402
from search import nes as N            # noqa: E402

LO_DEF, HI_DEF = 17588, 17866          # mutation frames (inclusive lo, exclusive hi)
END = 17867                            # first `OperMode = 2` state index of the TAS
STOP = 17900                           # never search past this state index
AXE_X24 = 1228032

_W = {}


def _window(lo, hi):
    key = (lo, hi)
    if key not in _W:
        _W[key] = C.window(lo, hi)
    return _W[key]


def worker(args):
    """"(f0, f1) -> (n_runs, n_goal_le, faster list, alive counts)."""
    f0, f1, lo, hi = args
    ps = C.pads()
    stop = min(STOP, len(ps))
    states = _window(lo, hi + 1)
    emu = C.Emu()
    runs = 0
    same = 0
    slower = 0
    faster = []
    for f in range(f0, f1):
        for p in range(256):
            if p == ps[f]:
                continue
            runs += 1
            emu.load(states[f])
            emu.step(p)
            t = f + 1
            hit = None
            # the pad we just played is frame f; the suffix is tas[f+1..]
            if C.is_axe_end(emu.save()):
                hit = t
            else:
                while t < stop:
                    x24 = C.trace(emu.save())['x24']
                    if x24 + 640 * (17866 - t) < AXE_X24:
                        break
                    emu.step(ps[t])
                    t += 1
                    if C.is_axe_end(emu.save()):
                        hit = t
                        break
            if hit is None:
                continue
            if hit < END:
                faster.append((f, p, hit))
            elif hit == END:
                same += 1
            else:
                slower += 1
    return runs, same, slower, faster


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument('--jobs', type=int, default=12)
    ap.add_argument('--lo', type=int, default=LO_DEF)
    ap.add_argument('--hi', type=int, default=HI_DEF)
    ap.add_argument('--tag', default='sweep84')
    a = ap.parse_args(argv)

    t0 = time.time()
    tasks = [(f, f + 1, a.lo, a.hi) for f in range(a.lo, a.hi)]
    runs = same = slower = 0
    faster = []
    if a.jobs <= 1:
        outs = []
        for k, t in enumerate(tasks):
            outs.append(worker(t))
            if k % 20 == 0:
                print('  %d/%d frames  [%.0fs]' % (k, len(tasks), time.time() - t0), flush=True)
    else:
        import multiprocessing as mp
        with mp.Pool(a.jobs) as pool:
            outs = []
            for k, o in enumerate(pool.imap_unordered(worker, tasks)):
                outs.append(o)
                if k % 20 == 0:
                    print('  %d/%d frames  [%.0fs]' % (k, len(tasks), time.time() - t0), flush=True)
    for r, s, sl, fa in outs:
        runs += r
        same += s
        slower += sl
        faster.extend(fa)
    print('%s: %d single-pad mutations over frames [%d, %d)' % (a.tag, runs, a.lo, a.hi))
    print('  faster finishes (< %d): %d' % (END, len(faster)))
    for f, p, hit in sorted(faster, key=lambda z: z[2])[:20]:
        print('    frame %d pad 0x%02X -> OperMode=2 at state %d (TAS %d, -%d)'
              % (f, p, hit, END, END - hit))
    print('  same-frame finishes: %d, slower: %d' % (same, slower))
    print('  [%.0fs]' % (time.time() - t0))
    return 0 if not faster else 3


if __name__ == '__main__':
    sys.exit(main())
