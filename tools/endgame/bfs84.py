#!/usr/bin/env python3
"""L4: exhaustive 30-frame reachability over room 4 (8-pad alphabet, dedup on the speed state).

Instead of modelling the friction rules, expand the *emulator* and dedup on the bytes that matter
for horizontal motion: the speed pair `($57,$0705)`, `Player_MovingDir ($45)`, `PlayerFacingDir
($33)` and the friction adder leftovers `($0701,$0702)`.  With 8 pads per state the tree collapses
to a few hundred states per frame, so 30 frames is a few hundred thousand emulator steps.

    python tools/endgame/bfs84.py --frames 30
"""
import argparse
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__)))), 'tools'))

import endgame.common as C  # noqa: E402

R = C.N.RAM_OFF
WIN = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__)))), '.cache', 'endgame', 'window_16700_17867.npz')
PADS = [0x00, 0x01, 0x02, 0x03, 0x80, 0x81, 0x82, 0x83]
START = 16719


def sgn(b):
    b = int(b)
    return b - 256 if b > 127 else b


def key(st):
    return (int(st[R + 0x57]), int(st[R + 0x705]), int(st[R + 0x45]),
            int(st[R + 0x33]), int(st[R + 0x701]), int(st[R + 0x702]),
            int(st[R + 0x10]))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--frames', type=int, default=30)
    ap.add_argument('--cap', type=int, default=4000)
    ap.add_argument('--pads', default='dirs', choices=['dirs', 'all'])
    a = ap.parse_args()
    pads = list(range(256)) if a.pads == 'all' else PADS
    w = np.load(WIN)
    emu, _ = C.replay_to(START)
    st0 = w[str(START)]
    # state -> (best sum $57, savestate, pad sequence)
    frontier = {key(st0): (0, st0, ())}
    best_hist = []
    for f in range(a.frames):
        nxt = {}
        for k, (tot, st, seq) in frontier.items():
            for pad in pads:
                emu.load(st)
                emu.step(pad)
                n = emu.save()
                if int(n[R + 0x0E]) != 8 or int(n[R + 0x770]) != 1:
                    continue                      # left room 4
                s = sgn(n[R + 0x57])
                if s < 0:
                    continue                      # only the rightward problem matters here
                tot2 = tot + s
                k2 = key(n)
                if k2 not in nxt or nxt[k2][0] < tot2:
                    nxt[k2] = (tot2, n, seq + (pad,))
        frontier = nxt
        best = max(v[0] for v in frontier.values())
        arg = max(frontier.values(), key=lambda v: v[0])
        best_hist.append(best)
        print('frame %2d: %4d states, best sum $57 = %3d (pads %s)'
              % (f + 1, len(frontier), best, ''.join('%02x' % p for p in arg[2])))
        if len(frontier) > a.cap:
            print('cap exceeded')
            break
    print('\n30-frame max: %d' % best_hist[-1] if best_hist else '')


if __name__ == '__main__':
    main()
