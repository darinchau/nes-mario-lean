#!/usr/bin/env python3
"""L4: the gain-gated ramp bound for 8-4 room 4.

The 690-frame floor (notes/68) lets `s` use the doubled friction `F = 1.1875` from the first
frame.  It cannot: doubling needs `PlayerFacingDir != Player_MovingDir`, and in water
`LRWater` ($b3aa) copies the pressed direction into `PlayerFacingDir` every frame, so the only
way to double is a *skid* (pad 0x03 / opposite direction).  A skid with `|$0700| < $0b` hits
`GetPlayerAnimSpeed` ($b5b3-$b5c5) and zeroes `$57` first.  Hence, between "moving" and
`|v| = 11`, the best pad is a single direction at `F = $98/256 = 0.59375`.

`--table` measures the realised one-frame gain for all 256 pads at every TAS-reachable ramp
state; `--bound` propagates the measured gate as an upper bound.

    python tools/endgame/l4.py --both
"""
import argparse
import os
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.dirname(_HERE))

import endgame.common as C  # noqa: E402

R = C.N.RAM_OFF
WIN = os.path.join(ROOT, '.cache', 'endgame', 'window_16700_17867.npz')
F1, F2 = 152, 304                 # $98 and 2*$98 per frame, in 1/256 px/frame
V0, V_MOVE, V_GATE = 0, 304, 11 * 256   # slow zone: 2.375 <= v < 11 -> F1
CAP_AIR, CAP_GND = 24 * 256, 16 * 256
NEED = 16325 * 256                # units to cover, in 1/256 px (TAS sum s = 16325)


def sgn(b):
    b = int(b)
    return b - 256 if b > 127 else b


def vv(st):
    return sgn(st[R + 0x57]) * 256 + int(st[R + 0x705])


def gain(v):
    """Upper bound on the one-frame speed increment at effective speed v (measured gate)."""
    return F2 if (v <= 2 * F2 or v >= V_GATE) else F1


def floor(gate=True, cap=CAP_AIR):
    v, tot, k = 0, 0, 0
    while tot < NEED:
        k += 1
        v = min(cap, v + (gain(v) if gate else F2))
        tot += v
    return k


def table(frames=range(16719, 16750)):
    w = np.load(WIN)
    emu, _ = C.replay_to(16714)
    worst = 0
    bad = []
    for f0 in frames:
        emu.load(w[str(f0)])
        st = emu.save()
        v0 = vv(st)
        best, bpad = -1 << 30, None
        for pad in range(256):
            emu.load(w[str(f0)])
            emu.step(pad)
            s = emu.save()
            if int(s[R + 0x0E]) != 8 or int(s[R + 0x770]) != 1:
                continue
            dv = vv(s) - v0
            if dv > best:
                best, bpad = dv, pad
        gate_ok = best <= gain(v0)
        if not gate_ok:
            bad.append((f0, v0 / 256.0, best / 256.0, bpad))
        worst = max(worst, best - gain(v0))
        if f0 < 16724 or f0 % 4 == 0 or f0 > 16746:
            print('f=%d v=%7.3f  max dv=%+.4f (gate %+.4f) pad=%02x' % (
                f0, v0 / 256.0, best / 256.0, gain(v0) / 256.0, bpad))
    print('\ngate violated at %d frame(s): %s' % (len(bad), bad[:5]))
    print('worst excess over the gate: %+d/256 px per frame' % worst)
    return not bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--table', action='store_true')
    ap.add_argument('--bound', action='store_true')
    ap.add_argument('--both', action='store_true')
    a = ap.parse_args()
    if a.table or a.both:
        ok = table()
        print('gain gate holds on every reachable ramp frame:', ok)
    if a.bound or a.both:
        print('\nrecurrence (1/256 px units, distance %d = %d frames at cap):'
              % (NEED, NEED // CAP_AIR))
        print('  ungated (F=1.1875 from frame 0, cap 24): %d' % floor(gate=False))
        print('  ungated, grounded cap 16 entire ramp:    %d' % floor(gate=False, cap=CAP_GND))
        print('  gain-gated (this note), cap 24:          %d' % floor(gate=True))
        print('  TAS:                                     696')


if __name__ == '__main__':
    main()
