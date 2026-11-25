#!/usr/bin/env python3
"""Certified travel floor for 8-4 room 4 (the water section), and its sensitivity.

The claim this script certifies:

  H1  dx24 = 16 * Player_X_Speed            (MovePlayerHorizontally, $bf09: s<<4 into $0400)
  H2  Player_X_Speed in [-24, 24] in water  (X_Physics $b51c rows + ImposeFriction $b5cc clamps)
  H3  s_{k+1} <= s_k + 1.1875               (largest friction ImposeFriction can add: row index 1,
                                             FrictionData[1] = $98 = 152/256, doubled by the 16-bit
                                             ASL at $b584/$b586 when facing != moving dir)

H1-H3 are *relaxations*: they drop the grounded row cap (16), the fact that s only grows on frames
that call ImposeFriction, and every vertical/geometry constraint.  They therefore give a sound
lower bound on the frames needed to cover D units of x24 -- anything faster than the result would
violate the physics, not just the level.

  python tools/endgame/bound84.py            # floor vs. per-frame acceleration F
  python tools/endgame/bound84.py --tas      # the TAS's own numbers for comparison
"""
import argparse
import sys

CAP = 24                     # sixteenths of a px per frame
D_UNITS = 261200             # x24 from 14336 (TAS state at 16719) to 275536 (TAS pipe collision)
F_MAX = 1.1875               # $98 doubled: 304/256


def floor(f, cap=CAP, need=D_UNITS, s0=0, start=16719):
    """Earliest frame index at which sum(s) >= need is possible, under H1-H3."""
    total, k, s = 0, 0, s0
    while total < need:
        k += 1
        s = min(cap, s + f)
        total += s * 16      # dx24 this frame
    return k


def tas_numbers():
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.dirname(os.path.dirname(here)))
    sys.path.insert(0, os.path.dirname(here))
    import numpy as np
    import endgame.common as C
    ps = C.pads()
    root = os.path.dirname(os.path.dirname(here))
    w = np.load(os.path.join(root, '.cache', 'endgame', 'window_16700_17867.npz'))
    w0 = w[str(16719)]
    emu = C.N.Emu()
    emu.load(w0)
    tot, frames, hist = 0, 0, {}
    for fr in range(16719, 17416):
        emu.step(ps[fr])
        st = emu.save()
        b = bytes(st[C.N.RAM_OFF:C.N.RAM_OFF + 0x800])
        s = b[0x57] if b[0x57] < 128 else b[0x57] - 256
        hist[b[0x1D]] = hist.get(b[0x1D], 0) + 1
        tot += s
        frames += 1
        if b[0x0E] == 2:
            break
    print('TAS: %d frames, sum(s) = %d s-frames = %d x24 units (%.1f px)'
          % (frames, tot, tot * 16, tot * 0.0625))
    print('  mean s = %.3f  (%.4f px/frame);  player state histogram %s'
          % (tot / frames, tot * 0.0625 / frames, hist))
    print('  floor at F=%.4f: %d frames  -> %s' % (
        F_MAX, floor(F_MAX), 'TAS is at the floor' if frames <= floor(F_MAX) else
        'TAS has %d frame(s) of slack over the certified floor' % (frames - floor(F_MAX))))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--tas', action='store_true')
    ap.add_argument('--cap', type=int, default=CAP)
    args = ap.parse_args()
    if args.tas:
        tas_numbers()
        return
    print('certified floor for D = %d x24 units (%.1f px), cap %d, s0 = 0, from frame 0 of the room'
          % (D_UNITS, D_UNITS / 256.0, args.cap))
    for f in (0.5, 0.594, 0.727, 0.8125, 1.0, F_MAX, 1.5, 1.625, 2.0):
        print('  F = %.4f px/frame -> %4d frames%s' % (
            f, floor(f, args.cap), '   <-- code-proven maximum' if f == F_MAX else ''))
    print('\nTAS = 696 frames.  Any F at or below %.4f puts the floor above 696; the code allows'
          ' %.4f, so the horizontal rules alone stop 6 frames short.' % (0.727, F_MAX))


if __name__ == '__main__':
    main()
