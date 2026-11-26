#!/usr/bin/env python3
"""Per-frame table across the 8-4 room-4 *entry* (frames 16560-16660 in the TAS).

The water cap argument needs the horizontal speed at the moment the area becomes the
water section:  X_Physics only allows the 40 px/frame row while |Player_XSpeedAbsolute|
>= 25, and every clamp in the water rows is <= 24, so "<= 24 forever" needs the entry to
start at <= 24.  This prints what the entry actually does (`$57` in 1/16 px/frame).

    python tools/endgame/entry84.py                 # TAS tail
    python tools/endgame/entry84.py --lo 16560 --hi 16660
"""
import argparse
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.dirname(_HERE))

import endgame.common as C  # noqa: E402

AREATYPE = 0x074E          # Entrance_GameTimerSetup ($dd4b): lda AreaType
SWIMFLAG = 0x0704          # set from AreaType (notes/scratch/prop84.md section 6)
COLS = [('area', 0x074E), ('op', 0x0770), ('task', 0x0772), ('ges', 0x000E),
        ('x', 0x0086), ('x24', None), ('y', 0x00CE), ('y24', None),
        ('s', 0x0057), ('abs', 0x0700), ('st', 0x001D), ('t', 0x06DE),
        ('swim', 0x0704)]


def byte(st, addr):
    """One RAM byte out of a cynes savestate."""
    return int(st[C.N.RAM_OFF + addr])


def row(st):
    x24 = (byte(st, 0x006D) << 16) | (byte(st, 0x0086) << 8) | byte(st, 0x0400)
    y24 = (byte(st, 0x00B5) << 16) | (byte(st, 0x00CE) << 8) | byte(st, 0x0433)
    out = []
    for name, addr in COLS:
        if name == 'x24':
            out.append('%7d' % x24)
        elif name == 'y24':
            out.append('%7d' % y24)
        else:
            out.append('%4d' % byte(st, addr))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lo', type=int, default=16600)
    ap.add_argument('--hi', type=int, default=16660)
    args = ap.parse_args()
    ps = C.pads()
    emu, _ = C.replay_to(args.lo)
    print('frame ' + ' '.join('%4s' % n for n, _ in COLS) + '  note')
    prev = None
    for fr in range(args.lo, args.hi):
        st = emu.save()
        cells = row(st)
        note = ''
        if prev is not None:
            if byte(st, AREATYPE) != byte(prev, AREATYPE):
                note += ' AREA %d->%d' % (byte(prev, AREATYPE), byte(st, AREATYPE))
            for nm, a in (('OPERMODE', 0x0770), ('GES', 0x000E), ('s', 0x0057)):
                if byte(st, a) != byte(prev, a):
                    note += ' %s %d->%d' % (nm, byte(prev, a), byte(st, a))
        print('%5d %s %s' % (fr, ' '.join(cells), note))
        prev = st
        emu.step(ps[fr])


if __name__ == '__main__':
    main()
