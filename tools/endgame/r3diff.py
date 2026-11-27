"""8-4 room 3: what makes the exit pipe send you to the water room ($02) or not ($65)?

Compares, at the first GES = 3 frame and 80 frames later, two runs through the same
pipe at the same lip:
  canonical : the TAS route, trigger 16549 (x = 3404, X_Speed = -40)  -> AreaPointer $02
  braking   : `tools/endgame/r3two.py` family, trigger 16494 (x = 3396-3402, +18) -> $65
Prints the fields that LoadAreaPointer $9c03 / ChkPBtm $b1a6 can depend on.

Usage: python tools/endgame/r3diff.py
"""
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path[:0] = [ROOT, _HERE, os.path.dirname(_HERE)]

from endgame import common as C  # noqa: E402
from search.nes import Emu       # noqa: E402

BUF1, BUF2 = 0x0500, 0x05D0
BYTES = [0x000E, 0x001D, 0x0033, 0x0034, 0x0057, 0x06EE, 0x0700, 0x0701, 0x0730,
         0x0731, 0x0732, 0x0733, 0x0734, 0x0735, 0x0736, 0x0750, 0x0751, 0x0752,
         0x0753, 0x0754, 0x0760, 0x077F]


def dump(emu, tag):
    page = int(emu.nes[0x6D])
    buf = BUF1 if (page & 1) == 0 else BUF2
    x, y = int(emu.nes[0x86]), int(emu.nes[0xCE])
    row = (((y + 0x20) & 0xF0) - 0x20) >> 4
    s = int(emu.nes[0x57])
    fields = " ".join(f"{a:03x}={int(emu.nes[a]):02x}" for a in BYTES)
    feet = " ".join(f"c{(x + a) >> 4 & 15}={int(emu.nes[buf + row * 16 + (((x + a) & 0xF0) >> 4)]):02x}"
                    for a in (0x03, 0x0C))
    print(f"{tag} page{page} x{x} y{y} row{row} s{s - 256 if s > 127 else s:4d} {feet}\n    {fields}")


def run(tag, pads, patch=None):
    emu = Emu()
    trig = None
    for f in range(16700):
        if f == trig + 80 if trig else False:
            dump(emu, f"{tag} +80")
        if trig is not None and f >= trig + 81:
            return
        if f >= 16354 and int(emu.nes[0x0E]) == 3 and trig is None:
            trig = f
            dump(emu, f"{tag} TRIGGER {f} (play {f - 16354})")
        p = pads[f]
        if patch:
            p = patch(f, p)
        emu.step(p)
    print(f"{tag}: no trigger")


def main():
    base = C.pads()
    run("canonical", base)
    print()
    def patch(f, p):
        if f < 16455:
            return p
        return 0x82 if f < 16480 else (0x02 if f < 16482 else 0x04)
    run("braking  ", base, patch)


if __name__ == "__main__":
    main()
