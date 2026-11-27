"""Ad-hoc: jump earlier (or later) from the floor and land on the exit pipe lip.

usage: python notes/scratch/r3_jump.py L hold [post]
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


def run(L, hold, post, limit=16500, trace=True):
    ps = C.pads()
    p = list(ps)
    for f in range(L, limit):
        p[f] = 0x85 if f < L + hold else post
    emu = N.Emu()
    trig = None
    for f in range(limit):
        if f >= L - 3 and trace:
            ram = C.ram_of(emu.save())
            x = int(ram[0x86]); y = int(ram[0xCE])
            x24 = (int(ram[0x6D]) << 16) | (x << 8) | int(ram[0x400])
            cl, ml = foot(ram, x, y, 0x03)
            cr, mr = foot(ram, x, y, 0x0C)
            print(f"{f:6d} {p[f]:02x} y{y:4d} st{int(ram[0x1D])} s{int(ram[0x57]) if ram[0x57]<128 else int(ram[0x57])-256:4d} "
                  f"x24 {x24:7d} [{cl}/{ml:x} {cr}/{mr:x}] ges{int(ram[0x0E])}")
        if f >= 16354 and int(emu.nes[0x0E]) == 3 and trig is None:
            trig = f
            print(f"*** GES=3 first at frame {f}  (play = {f - 16354} frames)")
            break
        emu.step(p[f])
    if trig is None:
        print(f"no trigger (L={L} hold={hold} post={post:02x})")
    return trig


if __name__ == "__main__":
    L = int(sys.argv[1]); hold = int(sys.argv[2])
    post = int(sys.argv[3], 16) if len(sys.argv) > 3 else 0x05
    run(L, hold, post)
