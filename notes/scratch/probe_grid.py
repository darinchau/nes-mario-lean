"""Print the 8-4 axe-room block buffer as a grid, with the player's cell marked.

Rows are 13 (0..12), standing height for row r is `32 + 16*r` (terrain2 docstring).  The player
cell is `@`; the cell the axe test reads is `A` (row 6, col 13) when it is on the active buffer.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools', 'endgame'))
sys.path.insert(0, os.path.join(ROOT, 'tools'))

import terrain2 as T           # noqa: E402
from common import Emu, pads   # noqa: E402

ROWS, COLS = T.ROWS, T.COLS
SOLID_HINT = T  # noqa: F841


def main(frames):
    ps = pads()
    emu = Emu()
    want = sorted(set(frames))
    for f in range(max(want) + 1):
        if f in want:
            n = emu.nes
            page, x, y = int(n[0x6D]), int(n[0x86]), int(n[0xCE])
            st = int(n[0x1D])
            buf = [int(n[(T.BUF1 if (page & 1) == 0 else T.BUF2) + i])
                   for i in range(ROWS * COLS)]
            _, pr, pc = T.cell(buf, x, y)
            print(f'--- frame {f}: page {page} x {x} y {y} state {st} '
                  f'player cell row {pr} col {pc} metatile {buf[pr * COLS + pc]:#04x}')
            print('     ' + ''.join(f'{c:4d}' for c in range(COLS)))
            for r in range(ROWS):
                row = ''
                for c in range(COLS):
                    v = buf[r * COLS + c]
                    if (r, c) == (pr, pc):
                        tag = '  @'
                    elif v == 0:
                        tag = '  .'
                    else:
                        tag = f'{v:02x}'
                    row += f' {tag:>3s}'
                print(f'  r{r:<2d}{row}   stand y={32 + 16 * r}')
            print()
        emu.step(ps[f])


if __name__ == '__main__':
    main([int(a) for a in sys.argv[1:]] or [17600, 17750, 17840, 17866])
