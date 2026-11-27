"""Stitch the 8-4.5 block buffers into one world-column floor table.

Buffer 1 (`$0500`) holds the even page's 16 columns, buffer 2 (`$05d0`) the odd page's, so
world column = 16 * page + col with the page fixed by which buffer the cell lives in.  The room is
~40 columns (pages 16-18), so the whole floor is covered by the run.

Outputs: per-world-column floor profile, conflicts (same cell, two values -> mapping is wrong),
coverage, and the Lean table text.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.getcwd(), 'tools/endgame'))
from common import Emu, pads  # noqa: E402

A_STATE, A_Y, A_PAGE = 0x001D, 0x00CE, 0x006D
LO, HI = 17493, 17866


def main():
    emu, ps = Emu(), pads()
    cells, conflicts = {}, []
    for i in range(HI + 1):
        if i >= LO:
            page = emu.nes[A_PAGE]
            for base, par in ((0x0500, 0), (0x05D0, 1)):
                pg = page if page % 2 == par else page + (1 if par == 1 else -1)
                for col in range(16):
                    for row in range(13):
                        v = emu.nes[base + col + 16 * row]
                        key = (16 * pg + col, row)
                        if key in cells and cells[key] != v and not (cells[key] in (0,) and v):
                            conflicts.append((key, cells[key], v, i))
                        if key not in cells or cells[key] == 0:
                            cells[key] = v
        if i < HI:
            emu.step(ps[i])

    cols = sorted({k[0] for k in cells})
    print('world columns covered:', len(cols), 'range', cols[0], '..', cols[-1])
    print('conflicts:', len(conflicts))
    for c in conflicts[:8]:
        print('  ', c)
    # floor profile: topmost solid row per column, and the row of terra
    print('\nworld-col profile (topmost non-empty row / its metatile):')
    prof = {}
    for wc in cols:
        col = [cells.get((wc, r), 0) for r in range(13)]
        nz = [r for r in range(13) if col[r]]
        prof[wc] = (nz[0] if nz else None, col[nz[0]] if nz else 0)
    line = []
    for wc in cols:
        t, v = prof[wc]
        line.append(f'{wc}:{t if t is not None else "-"}/{v:02x}')
    for j in range(0, len(line), 10):
        print('  ' + '  '.join(line[j:j + 10]))
    print('\nrow 8 :', ' '.join('%02x' % cells.get((wc, 8), 0) for wc in cols))
    print('row 9 :', ' '.join('%02x' % cells.get((wc, 9), 0) for wc in cols))
    print('row 10:', ' '.join('%02x' % cells.get((wc, 10), 0) for wc in cols))
    print('row 11:', ' '.join('%02x' % cells.get((wc, 11), 0) for wc in cols))
    print('row 12:', ' '.join('%02x' % cells.get((wc, 12), 0) for wc in cols))


if __name__ == '__main__':
    main()
