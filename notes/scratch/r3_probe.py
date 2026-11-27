"""Ad-hoc per-frame probe of 8-4 room 3 (frames CTRL_16353..CTRL_16718)."""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)

from tools.endgame import common as C  # noqa: E402
from tools.search import nes as N  # noqa: E402

P = C.PROBE

FIELDS = ["area", "page", "x", "xsub", "xspeed", "xspdabs", "y", "yhigh", "yspeed",
          "state", "facing", "movingdir", "ges", "itc", "oper", "task", "scrolllock",
          "screenright", "relx", "changeareatimer", "collide"]


def main(lo, hi):
    ps = C.pads()
    emu = N.Emu()
    for i in range(lo):
        emu.step(ps[i])
    hdr = "f      pad  " + " ".join(f"{k[:9]:>9s}" for k in FIELDS) + "  x24"
    print(hdr)
    for f in range(lo, hi + 1):
        ram = C.ram_of(emu.save())
        x24 = (int(ram[P["page"]]) << 16) | (int(ram[P["x"]]) << 8) | int(ram[P["xsub"]])
        vals = []
        for k in FIELDS:
            v = int(ram[P[k]])
            if k == "xspeed" and v > 127:
                v -= 256
            vals.append(v)
        print(f"{f:6d} {ps[f]:02x}  " + " ".join(f"{v:9d}" for v in vals) + f" {x24:9d}")
        emu.step(ps[f])


if __name__ == "__main__":
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else C.CTRL_16353 - 5
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else C.CTRL_16718 + 5
    main(lo, hi)
