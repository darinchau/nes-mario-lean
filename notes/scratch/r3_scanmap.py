"""Accumulate the block buffer across frames into an absolute-x terrain map.

Cell (page,col,row) -> metatile.  Absolute x of column col in page p is 256*p+16*col.
usage: python notes/scratch/r3_scanmap.py 16353 16597
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)

from tools.endgame import common as C  # noqa: E402
from tools.search import nes as N  # noqa: E402

BUF1, BUF2 = 0x0500, 0x05D0
ROWS, COLS = 13, 16


def main(lo, hi):
    ps = C.pads()
    emu = N.Emu()
    for _ in range(lo):
        emu.step(ps[_])
    grid = {}
    seen = set()
    for f in range(lo, hi):
        nes = emu.nes
        page = int(nes[0x6D])
        buf = BUF1 if (page & 1) == 0 else BUF2
        rows = [int(nes[buf + r * COLS + c]) for r in range(ROWS) for c in range(COLS)]
        for r in range(ROWS):
            for c in range(COLS):
                v = rows[r * COLS + c]
                if v:
                    grid[(page * 16 + c, r)] = v
        seen.add(page)
        emu.step(ps[f])
    pages = sorted(seen)
    print("pages seen:", pages)
    c0, c1 = pages[0] * 16, (pages[-1] + 1) * 16 - 1
    print("abs x (px) per col:", [256 * p + 16 * c for p in pages for c in range(16)][:1], "...")
    hdr = "     " + "".join(f"{16 * c % 256 // 16 % 10:3d}" for c in range(c0, c1 + 1))
    print("col  " + "".join(f"{(c):3d}" for c in range(c0, c1 + 1)))
    for r in range(ROWS):
        line = "".join(("  ." if (c, r) not in grid else "%3x" % grid[(c, r)]) for c in range(c0, c1 + 1))
        print(f"r{r:<2d} y{32 + 16 * r:<4d}{line}")


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
