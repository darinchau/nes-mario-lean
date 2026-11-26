#!/usr/bin/env python3
"""Room-4 optimality by frontier: is any state ahead of the TAS at the top of the ramp?

Reduction (this is why the search is only 30 frames deep):

  * dx24 <= 384 per frame, proved (notes/56 §3): |Player_X_Speed| <= 24 in this room.
  * the TAS runs at exactly s = 24 from frame 16748 all the way to the pipe collision 17415
    (measured: 666 consecutive frames at 24).
  * therefore, after 16748 no state can gain on the TAS: both are capped at 384 units/frame, so
    whatever lead a state has at 16748 it keeps, and whatever deficit it has it keeps.

  Hence: the TAS's 696 is optimal  <=>  no reachable state at frame 16748 has x24 greater than the
  TAS's.  Everything after 16748 is cap-limited travel.

The frontier below is an exact BFS over the ramp window with a state cap; the alphabet is the pads
that can matter in a water room (L, R, A; B/up/down are checked by the `--wide` flag).

    python tools/endgame/frontier84.py --frames 30 --cap 1500
    python tools/endgame/frontier84.py --frames 30 --cap 1500 --wide
"""
import argparse
import hashlib
import os
import sys
import time

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.dirname(_HERE))

import endgame.common as C  # noqa: E402

NARROW = [0x00, 0x01, 0x02, 0x03, 0x80, 0x81, 0x82, 0x83]
WIDE = NARROW + [0x04, 0x08, 0x05, 0x09, 0x84, 0x88, 0x0C, 0x40, 0xC0]
RAM = C.N.RAM_OFF


def x24(st):
    b = bytes(st[RAM:RAM + 0x800])
    return (b[0x6D] << 16) | (b[0x86] << 8) | b[0x400]


def sgn(b):
    b = int(b)
    return b - 256 if b > 127 else b


def info(st):
    b = bytes(st[RAM:RAM + 0x800])
    return dict(x24=x24(st), s=sgn(b[0x57]), y=b[0xCE], st=b[0x1D], ges=b[0x0E],
                area=b[0x74E], op=b[0x770])


def key(st):
    return hashlib.blake2b(bytes(st[RAM:RAM + 0x800]), digest_size=12).digest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--start', type=int, default=16719)
    ap.add_argument('--frames', type=int, default=30)
    ap.add_argument('--cap', type=int, default=1500, help='max states kept per depth')
    ap.add_argument('--wide', action='store_true')
    args = ap.parse_args()
    alphabet = WIDE if args.wide else NARROW
    ps = C.pads()
    emu, st0 = C.replay_to(args.start)
    # the TAS's own x24 at every frame of the window (from the cached TAS window)
    import numpy as np
    w = np.load(os.path.join(ROOT, '.cache', 'endgame', 'window_16700_17867.npz'))
    tas = {fr: x24(w[str(fr)]) for fr in range(args.start, args.start + args.frames + 1)}
    cur = w[str(args.start + args.frames)]
    print('TAS x24 at %d: %d (%.1f px);  s=%d' % (
        args.start + args.frames, tas[args.start + args.frames],
        tas[args.start + args.frames] / 256.0, info(cur)['s']))

    frontier = {key(st0): st0}
    t0 = time.time()
    for d in range(args.frames):
        fr = args.start + d
        nxt, seen = [], set()
        for st in frontier.values():
            for pad in alphabet:
                emu.load(st)
                emu.step(pad)
                ns = emu.save()
                i = info(ns)
                if i['op'] != 1 or i['area'] != 0 or i['ges'] != 8:
                    continue          # room over / died / not controllable
                k = key(ns)
                if k in seen:
                    continue
                seen.add(k)
                nxt.append(ns)
        if not nxt:
            print('frontier empty at depth %d' % (d + 1))
            break
        nxt.sort(key=lambda s: -x24(s))
        frontier = {key(s): s for s in nxt[:args.cap]}
        best = x24(nxt[0])
        tasx = tas.get(fr + 1)
        if d == 0:
            pass
        flag = ''
        if tasx is not None:
            flag = 'lead %+d' % (best - tasx)
        if d < 3 or d % 5 == 4 or d == args.frames - 1:
            print('depth %2d (frame %d): %5d states, max x24 %7d (%6.1f px)  TAS %7d  %s  %.0fs'
                  % (d + 1, fr + 1, len(nxt), best, best / 256.0, tasx or -1, flag, time.time() - t0))
    end = args.start + args.frames
    best = max(frontier.values(), key=x24)
    i = info(best)
    print('\nfrontier max x24 at frame %d: %d (%.3f px), s=%d y=%d st=%d'
          % (end, i['x24'], i['x24'] / 256.0, i['s'], i['y'], i['st']))
    print('TAS                      x24: %d (%.3f px)' % (tas[end], tas[end] / 256.0))
    d = i['x24'] - tas[end]
    print('=> %s (%+d units = %+.0f frames at cap)' % (
        'TAS is on the frontier' if d <= 0 else 'FRONTIER IS AHEAD', d, d / 384.0))


if __name__ == '__main__':
    main()
