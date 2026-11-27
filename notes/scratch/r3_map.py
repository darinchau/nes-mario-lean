"""Dump the active block/meta buffer for 8-4 rooms 3+4 at given frames, with Mario marked.

usage: python notes/scratch/r3_map.py 16400 16540 16660
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)

from tools.endgame import common as C  # noqa: E402
from tools.search import nes as N  # noqa: E402

ROWS, COLS = 13, 16
BUF1, BUF2, META = 0x0500, 0x05D0, 0x06A1


def rd(emu, addr, n):
    return [int(emu.nes[addr + i]) for i in range(n)]


def main(frames):
    ps = C.pads()
    emu = N.Emu()
    want = sorted(set(frames))
    hi = max(want)
    for f in range(hi + 1):
        if f in want:
            page = int(emu.nes[0x6D])
            x = int(emu.nes[0x86])
            y = int(emu.nes[0xCE])
            buf = rd(emu, BUF1 if (page & 1) == 0 else BUF2, 208)
            meta = rd(emu, META, 208)
            scol = ((x + 3) >> 4) & 15
            srow = ((((y + 13) & 0xF0) - 0x20) >> 4) & 15
            print(f"--- frame {f}  page={page} x={x} y={y} area={int(emu.nes[0x760])} "
                  f"areaptr=0x{int(emu.nes[0x750]):02x} | mario cell r{scol and srow}"
                  f" row={srow} col={scol}")
            print("      " + " ".join(f"{c:2d}" for c in range(COLS)))
            for r in range(ROWS):
                row = buf[r * COLS:(r + 1) * COLS]
                cells = " ".join(("%2x" % v) for v in row)
                print(f"  r{r:<2d} {cells}")
            print("  meta(eq=%s)" % (buf == meta))
        emu.step(ps[f])


if __name__ == "__main__":
    main([int(a) for a in sys.argv[1:]])
