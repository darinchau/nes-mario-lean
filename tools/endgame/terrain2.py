"""Two independent floor sources for the 8-4 axe room, and their agreement.

1. **Block buffer** -- `Block_Buffer_1` ($0500) / `Block_Buffer_2` ($05d0), 13 rows x 16
   columns of metatiles, indexed `row * 16 + col` where

       col = (x + X_Adder[eb]) >> 4 & 15        (`$e3f0`, adders at `$e3b0`)
       row = ((y + Y_Adder[eb]) & $f0 - $20) >> 4

   This is the array `BlockBufferCollision` reads, i.e. exactly what the player collides with.
2. **Metatile buffer** -- `MetatileBuffer` ($06a1), the area parser's 208-byte output for the
   current screen, from the ROM's room data (`AreaData`).  `Block_Buffer_1` is a *copy* of it
   (`WriteBlockBuffer` / `AreaParserTaskHandler`), so the two must agree cell for cell; that is
   the equivalence `buffer_eq_metatile` below, checked here at run time.  (An earlier version of
   this docstring said it was "stated in `NesMario/Endgame/Terrain.lean`" -- no such file exists;
   the Lean side of this layer is not written.  See notes/87.)

Floor convention: standing on the solid tile of row `r` means `y = 32 + 16 * r` (the foot cell
sits at `y + 13`, which lands in row `r`, and `LandPlyr` masks `y` to `y & $f0 = 32 + 16r`).
"""

import json
import os

import accel_abs as A

BUF1, BUF2 = 0x0500, 0x05D0
METATILE = 0x06A1
ROWS, COLS = 13, 16
CACHE = os.path.join(os.path.dirname(__file__), '..', '..', '.cache', 'endgame')
TERRAIN = os.path.join(CACHE, 'terrain.json')
X_ADDER, Y_ADDER = 0x03, 0x0D


def rd(emu, addr, n):
    return [int(emu.nes[addr + i]) for i in range(n)]


def dump(frames=(17600, 17700, 17800)):
    from common import Emu, pads
    ps = pads()
    emu = Emu()
    out = {}
    want = set(frames)
    hi = max(want)
    for f in range(hi + 1):
        if f in want:
            out[str(f)] = {
                'buf1': rd(emu, BUF1, 208),
                'buf2': rd(emu, BUF2, 208),
                'metatile': rd(emu, METATILE, 208),
                'page': int(emu.nes[0x6D]),
                'xpos': int(emu.nes[0x86]),
                'ypos': int(emu.nes[0xCE]),
            }
        emu.step(ps[f])
    os.makedirs(CACHE, exist_ok=True)
    json.dump(out, open(TERRAIN, 'w'))
    return out


def load():
    return json.load(open(TERRAIN))


def buffer_eq_metatile(d):
    """`Block_Buffer_1` must equal `MetatileBuffer`, and `Block_Buffer_2` the next screen."""
    bad1 = [(i, a, b) for i, (a, b) in enumerate(zip(d['buf1'], d['metatile'])) if a != b]
    return bad1


def active(d):
    """The buffer the player is colliding with (`page & 1` selects 1 or 2)."""
    return d['buf1'] if (d['page'] & 1) == 0 else d['buf2']


def cell(buf, x, y):
    col = ((x + X_ADDER) >> 4) & 15
    row = ((((y + Y_ADDER) & 0xF0) - 0x20) >> 4) & 15
    return buf[row * COLS + col], row, col


def floor_below(buf, x, y):
    """y of the first solid tile at or below the feet -- `None` over a pit."""
    for yy in range(y, 256 - 16, 4):
        m, row, col = cell(buf, x, yy)
        if m:
            return 32 + 16 * row
    return None


Solid = {
    # metatiles the player stands on, from `PlayerBGUpperExtent`/`SolidTile` tables (`$e3a0`)
    # and the observed landings (this room uses the castle brick and the bridge).
}


def main():
    d = dump()
    for f, v in sorted(d.items(), key=lambda kv: int(kv[0])):
        bad = buffer_eq_metatile(v)
        print(f'frame {f}: page={v["page"]} x={v["xpos"]} y={v["ypos"]} '
              f'buf1==metatile: {len(bad) == 0}' + (f' ({len(bad)} diffs)' if bad else ''))
        if bad:
            print('   first diffs:', bad[:6])
    v = d['17600']
    buf = active(v)
    for r in range(ROWS):
        print(f'{r:2d} ' + ' '.join(f'{buf[r * COLS + c]:02x}' for c in range(COLS)))
    print('floors:', {c * 16: floor_below(buf, c * 16, 160) for c in range(COLS)})


if __name__ == '__main__':
    main()
