"""Attested floors (what the 279 bound uses) vs the room's real standable surfaces.

* `ramp_y.floors()` builds its floor map from the TAS's own ground frames -- that is what
  `ramp_y.main()` feeds the y-aware DP.
* the room's real surfaces come from the live block buffers: a solid cell whose two cells above
  are empty is standable (big Mario is 32 px tall), height `32 + 16*row` in foot coordinates,
  which is `Player_Y_Position` (the sprite *top*) + 32.

Heights are printed in both conventions because `Player_Y_Position` is the sprite top: standing
on a surface of height f means `Player_Y_Position = f - 32`.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools', 'endgame'))
sys.path.insert(0, os.path.join(ROOT, 'tools'))

import accel_abs as A          # noqa: E402
import ramp_y                  # noqa: E402
import terrain2 as T           # noqa: E402
import floor_lab as FL         # noqa: E402
from common import Emu, pads   # noqa: E402

ROWS, COLS = T.ROWS, T.COLS


def attested():
    segs = ramp_y.floors(FL.rows_cached())
    entry = A.ENTRY_X24
    print('attested floors (from TAS ground frames): (d0, d1, Player_Y)', len(segs), 'segments')
    for x0, x1, y in segs:
        print(f'   d {(x0 - entry) / 256:8.1f} .. {(x1 - entry) / 256:8.1f}   y {y:3d}'
              f'   (foot {y + 32})')
    return segs


def real():
    ps = pads()
    emu = Emu()
    surf = {}
    for f in range(A.ROOM_HI):
        if f >= A.ROOM_LO:
            n = emu.nes
            page, x = int(n[0x6D]), int(n[0x86])
            base = page * 256 + x
            buf = [int(n[(T.BUF1 if (page & 1) == 0 else T.BUF2) + i])
                   for i in range(ROWS * COLS)]
            myc = ((x + T.X_ADDER) >> 4) & 15
            for r in range(2, ROWS):
                for c in range(COLS):
                    if buf[r * COLS + c] == 0:
                        continue
                    if buf[(r - 1) * COLS + c] or buf[(r - 2) * COLS + c]:
                        continue
                    d = c - myc          # no wrap: a buffer column is a screen column
                    surf.setdefault(32 + 16 * r, set()).add(base + 16 * d)
        emu.step(ps[f])

    entrypx = A.ENTRY_X24 // 256
    print('\nreal standable surfaces (2 empty cells above), d = px past entry:')
    for yy in sorted(surf, reverse=True):
        xs = sorted(v - entrypx for v in surf[yy])
        segs = []
        for v in xs:
            if segs and 0 <= v - segs[-1][1] <= 16:
                segs[-1][1] = v
            else:
                segs.append([v, v])
        txt = '  '.join(f'{a}..{b}' for a, b in segs)
        print(f'   foot {yy:3d} (Player_Y {yy - 32:3d}):  {txt}')


if __name__ == '__main__':
    attested()
    real()
