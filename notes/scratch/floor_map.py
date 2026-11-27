"""The axe room's *surface map*, read from the live block buffers.

`terrain2.cell` gives the ROM's own indexing:

    col = ((x + X_Adder[$03]) >> 4) & 15
    row = (((y + Y_Adder[$0d]) & $f0) - $20) >> 4

so a solid cell at (row, col) is a surface whose standing `y` is `32 + 16*row`.  Its world pixel
column follows from the player's own (page, x, col) on the same frame:

    world_px(c) = page*256 + x + 16 * d,   d = ((c - c_player + 8) % 16) - 8

`d` is exact for `|d| <= 8` (the whole visible room), so this is safe.  Walking the room and
emitting every solid cell with an empty cell above it yields the room's standable surfaces,
independent of where the TAS went.  Distances are printed in pixels past the room entry.
"""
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


def main():
    ps = pads()
    emu = Emu()
    surf = {}          # y -> set of world px
    for f in range(A.ROOM_HI):
        if f >= A.ROOM_LO:
            n = emu.nes
            page, x = int(n[0x6D]), int(n[0x86])
            base = page * 256 + x
            buf = [int(n[(T.BUF1 if (page & 1) == 0 else T.BUF2) + i]) for i in range(ROWS * COLS)]
            myc = ((x + T.X_ADDER) >> 4) & 15
            for r in range(ROWS):
                for c in range(COLS):
                    if buf[r * COLS + c] == 0:
                        continue
                    if r > 0 and buf[(r - 1) * COLS + c] != 0:
                        continue            # not a surface: something sits on it
                    d = ((c - myc + 8) % 16) - 8
                    surf.setdefault(32 + 16 * r, set()).add(base + 16 * d)
        emu.step(ps[f])

    entrypx = A.ENTRY_X24 // 256
    axepx = 1229568 // 256
    print(f'room entry px {entrypx}, axe cell px {axepx} (d = px past entry)')
    print('   y     d-range            px-range        cells')
    for yy in sorted(surf, reverse=True):
        xs = sorted(v - entrypx for v in surf[yy])
        segs = []
        for v in xs:
            if segs and 0 <= v - segs[-1][1] <= 16:
                segs[-1][1] = v
            else:
                segs.append([v, v])
        for a, b in segs:
            cells = len([v for v in xs if a <= v <= b])
            print(f'{yy:5d}  {a:5d}..{b:5d}  {entrypx + a:6d}..{entrypx + b:6d}  {cells:4d}')

    print()
    for yy, name in ((128, 'axe ledge'), (144, 'entry ledge'), (176, 'main floor')):
        xs = sorted(v - entrypx for v in surf.get(yy, []))
        if xs:
            print(f'y={yy:3d} ({name:11s}): d {xs[0]:5d}..{xs[-1]:5d}  '
                  f'({len(xs)} cells)')
        else:
            print(f'y={yy:3d} ({name:11s}): none')


if __name__ == '__main__':
    main()
