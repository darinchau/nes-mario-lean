"""L1 -- why is the entrance jump at frame 17590 forced?

Removing A from frame 17590 makes the TAS final room unreachable (the flipA
sweep never touches the axe).  This probes what happens instead: it delays the
entrance jump by k frames and reports whether the axe is still reached, plus the
player's trajectory (so we can tell a pit from a wall from Bowser).

If no delay survives, the jump frame is forced and the room's vertical schedule
is not free -- which is what makes the DP's 279-frame optimum binding.
"""
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.dirname(_HERE))

from common import AXE_FRAME, OPER_MODE, pads  # noqa: E402
from ramp_search import Room, ROOM  # noqa: E402

# RAM used for the death / block diagnosis
GES, Y, YSUB, STATE, SPEED, XABS, DYNAMIC = 0x0E, 0xCE, 0x433, 0x1D, 0x57, 0x700, 0x0F


def probe(room, delay, span=90, verbose=True):
    ps = room.pads
    extra = {}
    f0 = ROOM[0] + 2                      # 17590: the TAS's entrance jump
    base = ps[f0] & ~0x80                 # 0x01, no A
    extra[f0] = base
    extra[f0 + delay] = base | 0x80       # the same jump, `delay` frames later
    emu = room.emu
    emu.load(room.states[0])
    rows, axe = [], None
    for f in range(ROOM[0], AXE_FRAME + 30):
        ram = emu.nes
        if int(ram[OPER_MODE]) == 2:
            axe = f
            break
        if f in extra:
            pad = extra[f]
        elif f < len(ps):
            pad = ps[f]
        else:
            pad = 0
        if f < f0 + span:
            rows.append((f, pad, int(ram[GES]), int(ram[STATE]), int(ram[SPEED]),
                         int(ram[Y]), int(ram[YSUB]), int(ram[XABS]),
                         int(ram[0x6D]) * 65536 + int(ram[0x86]) * 256 + int(ram[0x400]),
                         int(ram[0x45]), int(ram[0x33])))
        emu.step(pad)
    if verbose:
        print(f'--- delay {delay}: axe={axe}')
        for r in rows[:span]:
            f, pad, ges, st, sp, y, ys, xa, x24, md, fac = r
            print(f'{f} pad={pad:02x} ges={ges:2d} st={st} sp={sp:3d} '
                  f'y={y:3d}.{ys:3d} xabs={xa:2d} x24={x24} md={md} fac={fac}')
    return axe


def main():
    room = Room()
    print(f'control axe={probe(room, 0, span=0, verbose=False)}', flush=True)
    for k in range(0, 13):
        print(f'delay {k}: axe={probe(room, k, span=0, verbose=False)}', flush=True)
    print('\n=== detail for delay 0 (no jump at all) ===')
    probe(room, 200, span=90)      # 200 = never (well past the room)


if __name__ == '__main__':
    main()
