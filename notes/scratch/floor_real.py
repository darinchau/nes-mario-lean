"""Build the room's *real* standable-surface map from the live block buffers.

Surface rule: a cell is standable when it is solid and the two cells above it are empty (big
Mario is 32 px tall), giving foot height `32 + 16*row`.  `Player_Y_Position` is the sprite top,
so `Player_Y = foot - 32` -- the convention `ramp_y.floors()` and `vertical.py` use.

Only cells within +-8 columns of the player are kept: the buffer is 16 columns wide, so a wider
offset is ambiguous modulo the page, and the player covers every column of the room anyway.

Writes `.cache/endgame/floor_real.json`: list of `[d0, d1, Player_Y]` with `d` in pixels past
`accel_abs.ENTRY_X24`, merged into maximal runs.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools', 'endgame'))
sys.path.insert(0, os.path.join(ROOT, 'tools'))

import accel_abs as A          # noqa: E402
import terrain2 as T           # noqa: E402
from common import Emu, pads   # noqa: E402

ROWS, COLS = T.ROWS, T.COLS
OUT = os.path.join(ROOT, '.cache', 'endgame', 'floor_real.json')


def map_surfaces():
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
                    off = c - myc
                    if off < -8 or off > 7 or buf[r * COLS + c] == 0:
                        continue
                    if buf[(r - 1) * COLS + c] or buf[(r - 2) * COLS + c]:
                        continue
                    surf.setdefault(32 + 16 * r, set()).add(base + 16 * off)
        emu.step(ps[f])
    entrypx = A.ENTRY_X24 // 256
    out = []
    for foot in sorted(surf):
        xs = sorted(v - entrypx for v in surf[foot])
        runs = []
        for v in xs:
            if runs and 0 <= v - runs[-1][1] <= 16:
                runs[-1][1] = v
            else:
                runs.append([v, v])
        for a, b in runs:
            out.append([a * 256, b * 256, foot - 32])
    return out


def main():
    segs = map_surfaces()
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(segs, open(OUT, 'w'), indent=1)
    print('surfaces (d px past entry, Player_Y):')
    for a, b, y in segs:
        print(f'   d {a // 256:5d}..{b // 256:5d}   Player_Y {y:3d} (foot {y + 32})')
    print('wrote', OUT)


if __name__ == '__main__':
    main()
