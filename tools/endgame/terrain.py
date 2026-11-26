"""Static terrain oracle for the 8-4 axe room, from the game's own block buffer.

`BlockBufferCollision` ($e3f0) is the only terrain access the player has:

    addr = buffer[(page & 1)] + (x + X_Adder[eb]) >> 4 & 15
    row  = ((y + Y_Adder[eb]) & $f0) - $20          ; status bar occupies y < $20
    metatile = buffer[row + col]

`GetBlockBufferAddr` ($9be1) picks `Block_Buffer_1` ($0500) or `Block_Buffer_2` ($05d0)
from the low bit of `Player_PageLoc`.  This room fits one screen, so the buffer is
static; it is dumped once and used as a lookup table.

Landing rule (`DoFootCheck`, $dcf6): a solid foot metatile with `Player_Y_Speed >= 0`
and the returned low nybble `< 5` lands the player (`LandPlyr`, y &= $f0).  Because the
fall speed is clamped to 4 px/frame the low nybble can never reach 5 on a fall from
above, so a falling player always lands instead of being impeded.
"""

import json
import os

BUF1, BUF2 = 0x0500, 0x05D0
Y_ADDER = 0x0D          # foot offset; see `BlockBuffer_Y_Adder` ($e3cc)
X_ADDER = 0x03
CACHE = os.path.join(os.path.dirname(__file__), '..', '..', '.cache', 'endgame')
TERRAIN = os.path.join(CACHE, 'terrain.json')


def build():
    """Replay the room and accumulate every buffered cell into an absolute map.

    Buffer `b` (0 = Block_Buffer_1 at $0500, 1 = Block_Buffer_2 at $05d0) covers the
    even/odd page `p & ~1` / `(p & ~1) + 1`; a buffer column `c` is absolute cell
    `page*16 + c`, and row `r` is pixels `$20 + 16r`.
    """
    from common import Emu, pads, AXE_FRAME, CTRL_17588
    import accel_abs
    ps = pads()
    emu = Emu()
    world = {}
    for f in range(AXE_FRAME + 1):
        if f >= CTRL_17588:
            r = accel_abs.read(emu)
            p0 = r['page'] & ~1
            for b, base in enumerate((BUF1, BUF2)):
                for i in range(208):
                    m = emu.nes[base + i]
                    if m:
                        world[(p0 + b) * 16 + (i % 16), i // 16] = m
        emu.step(ps[f])
    os.makedirs(CACHE, exist_ok=True)
    json.dump({f"{k[0]},{k[1]}": v for k, v in world.items()}, open(TERRAIN, 'w'))
    return world


def load():
    return {tuple(int(t) for t in k.split(',')): v for k, v in json.load(open(TERRAIN)).items()}


def solid_at(world, x24, y):
    """The game's own test: metatile at the foot cell, 16 px grid, y offset by the status bar."""
    cell = (x24 >> 4) & 0xFF
    row = ((((y + Y_ADDER) & 0xF0) - 0x20) >> 4) & 0xFF
    return world.get((cell, row), 0)


def dump(frame=17600, extra=(17700,)):
    from common import Emu, pads
    ps = pads()
    emu = Emu()
    out = {}
    want = {frame} | set(extra)
    for f in range(max(want) + 1):
        for t in want:
            if f == t:
                out[t] = [[emu.nes[a + i] for i in range(208)] for a in (BUF1, BUF2)]
        emu.step(ps[f])
    os.makedirs(CACHE, exist_ok=True)
    json.dump(out, open(TERRAIN, 'w'))
    return out


def grid(buf):
    """Render a 208-byte block buffer as 16 rows of 13 columns."""
    return [[buf[r * 16 + c] for c in range(13)] for r in range(13)]


def cell(buf, x, y, xa=X_ADDER, ya=Y_ADDER):
    col = ((x + xa) >> 4) & 15
    row = ((((y + ya) & 0xF0) - 0x20) >> 4) & 15
    return buf[row * 16 + col], row, col


def solid(m):
    return m != 0


if __name__ == '__main__':
    d = dump()
    for f, bufs in sorted(d.items(), key=lambda kv: int(kv[0])):
        print(f"--- frame {f}: buffer1 C5 at ", end='')
        b = bufs[0]
        hits = [(i // 16, i % 16) for i, v in enumerate(b) if v == 0xC5]
        print(hits, " nonzero:", sum(1 for v in b if v))
        for r, row in enumerate(grid(b)):
            print(f"{r:2d} " + ' '.join(f"{v:02x}" for v in row))
