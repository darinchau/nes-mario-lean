"""Compact room-3 trace: pad, y, state, vspd, hspd, x24, foot metatiles, ges.

usage: python notes/scratch/r3_trace.py [lo] [hi]
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)

from tools.endgame import common as C  # noqa: E402
from tools.search import nes as N  # noqa: E402

BUF1, BUF2 = 0x0500, 0x05D0


def foot(ram, x, y, adder):
    page = int(ram[0x6D])
    buf = BUF1 if (page & 1) == 0 else BUF2
    col = ((x + adder) & 0xF0) >> 4
    row = (((y + 0x20) & 0xF0) - 0x20) >> 4
    return col, int(ram[buf + row * 16 + col])


def main(lo, hi):
    ps = C.pads()
    emu = N.Emu()
    for i in range(lo):
        emu.step(ps[i])
    print("f      pad  y  st vy  s  x24    colL mtL colR mtR ges itc sl")
    for f in range(lo, hi + 1):
        ram = C.ram_of(emu.save())
        x = int(ram[0x86]); y = int(ram[0xCE])
        x24 = (int(ram[0x6D]) << 16) | (x << 8) | int(ram[0x400])
        vy = int(ram[0x9F]);  vy = vy - 256 if vy > 127 else vy
        s = int(ram[0x57]);   s = s - 256 if s > 127 else s
        cl, ml = foot(ram, x, y, 0x03)
        cr, mr = foot(ram, x, y, 0x0C)
        print(f"{f:6d} {ps[f]:02x} {y:4d} {int(ram[0x1D]):2d} {vy:3d} {s:3d} {x24:7d} "
              f"{cl:4d} {ml:3x} {cr:4d} {mr:3x} {int(ram[0x0E]):3d} {int(ram[0x06]):3d} "
              f"{int(ram[0x0733]):2d}")
        emu.step(ps[f])


if __name__ == "__main__":
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 16345
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 16560
    main(lo, hi)
