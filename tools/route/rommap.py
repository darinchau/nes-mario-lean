"""Authoritative terrain + special objects for a level area, decoded from ROM.

Two layers, and they are both needed (see notes/57):

* the **object stream** (`decode_area`, `--specials`) — bricks, coins, pipes, lifts.  It cannot see
  the terrain *template*, so "no object here" does not mean "no tile here".
* the **terrain template** (`--terrain`) — `TerrainControl $0727` (initialised from the level header
  and changed by `Row14_AlterAreaAttributes $96c5`) indexes `TerrainRenderBits $93dc`; each set bit
  `r` fills buffer row `r` with `TerrainMetatiles[AreaType]` (row 11 of an underground area is
  overridden to `$54`, `$9464`).  This is what produces the 4-2 rock band at `x 480..767`.

The RAM block buffers (`$0500` / `$05d0`) *are* the collision grid (`RendBBuf $94d3` writes the same
addresses that `BlockBufferCollision $e3f0` reads), so they can corroborate this decode; what they
cannot do is explain *why* a cell is solid.

Usage:
  python tools/route/rommap.py --world 4 --area 2            # 4-2 underground
  python tools/route/rommap.py --ptr 0x41 --x0 288 --x1 592  # one x window
  python tools/route/rommap.py --ptr 0x41 --specials         # specials only (kind >= 0x10)
  python tools/route/rommap.py --ptr 0x41 --terrain          # TerrainControl runs + filled rows
"""
import argparse
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

import bounds_level as BL  # noqa: E402

# TerrainRenderBits $93dc: 16 entries of (byte0, byte1); value = byte0 + 256*byte1 and buffer row r
# is filled iff bit r is set (measured against the emulator's buffers, notes/57).
TERRAIN_RENDER_BITS = [0x0000, 0x1800, 0x1801, 0x1807, 0x180F, 0x18FF, 0x1F01, 0x1F07,
                       0x1F0F, 0x1F81, 0x0001, 0x1F8F, 0x1F1F, 0x18F9, 0x18F1, 0x1FFF]
TERRAIN_METATILES = [0x69, 0x54, 0x52, 0x62]   # $93d8, indexed by AreaType $074e
ROW11_UNDERGROUND = 0x54                        # $9464 override for AreaType == 2


def terrain_column(tc, area_type):
    """Metatiles for buffer rows 0..12 at `TerrainControl` = tc (None for an empty row).

    Row 11 of an underground area is overridden to `$54` ($9464), and because the store metatile is
    reloaded only per byte pass, row 12 inherits `$54` as well when row 11 is filled.
    """
    bits = TERRAIN_RENDER_BITS[tc & 0x0F]
    out = []
    for r in range(13):
        if not (bits >> r) & 1:
            out.append(None)
        elif area_type == 2 and r in (11, 12) and (bits >> 11) & 1:
            out.append(ROW11_UNDERGROUND)
        else:
            out.append(TERRAIN_METATILES[area_type])
    return out


def terrain_runs(ptr):
    """(area_type, [(x0, x1, tc), ...]) -- `TerrainControl` per 16-px column, from ROM only.

    The initial value is the level header's low nibble; `Row14_AlterAreaAttributes $96c5` changes it.
    The change takes effect one column *after* the object's own x (verified frame by frame against
    the emulator: the object at x = 464 first shows up in column 480, notes/57 §2).
    """
    base = BL.area_data_addr(ptr)
    at = BL.area_type(ptr)
    tc = BL.b(base + 1) & 0x0F
    objs = sorted((o for o in BL.decode_area(base) if o.kind != 5), key=lambda o: (o.x, o.off))
    runs = []
    cur = 0
    for o in objs:
        if o.name == 'Row14_AlterAreaAttributes' and not (o.raw1 & 0x40):
            start = o.x + 16
            if start > cur:
                runs.append((cur, start, tc))
            cur = start
            tc = o.raw1 & 0x0F
    runs.append((cur, cur + 16, tc))
    return at, runs


def print_terrain(ptr):
    at, runs = terrain_runs(ptr)
    print(f'ptr=0x{ptr:02x} area_data_addr=0x{BL.area_data_addr(ptr):04x} area_type={at} '
          f'terrain control runs (x0..x1 exclusive, tc): {len(runs)}')
    print(f'{"x0":>5} {"x1":>5} {"tc":>3}  rows filled (r:metatile)   free rows')
    for x0, x1, tc in runs:
        col = terrain_column(tc, at)
        filled = ' '.join(f'r{r:02d}:{m:02x}' for r, m in enumerate(col) if m is not None)
        free = ','.join(f'r{r:02d}' for r, m in enumerate(col) if m is None) or '-'
        print(f'{x0:>5} {x1:>5} {tc:>3x}  {filled:<58} {free}')
    print(f'\nTerrainRenderBits: {["%02x" % v for v in TERRAIN_RENDER_BITS]}')
    print(f'TerrainMetatiles (by area type): {["%02x" % v for v in TERRAIN_METATILES]}')
    return 0



def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--ptr', type=lambda s: int(s, 0), default=None)
    ap.add_argument('--world', type=int, default=None)
    ap.add_argument('--area', type=int, default=None)
    ap.add_argument('--x0', type=int, default=None)
    ap.add_argument('--x1', type=int, default=None)
    ap.add_argument('--specials', action='store_true')
    ap.add_argument('--terrain', action='store_true')
    a = ap.parse_args()

    if a.ptr is not None:
        ptr = a.ptr
    elif a.world is not None and a.area is not None:
        ptr = BL.find_area_pointer(a.world, a.area)
    else:
        ap.error('need --ptr or --world/--area')

    base = BL.area_data_addr(ptr)
    if a.terrain:
        return print_terrain(ptr)
    objs = BL.decode_area(base)
    print(f'ptr=0x{ptr:02x} area_data_addr=0x{base:04x} '
          f'area_type={BL.area_type(ptr)} objects={len(objs)} '
          f'enemy_data=0x{BL.enemy_data_addr(ptr):04x}')

    sel = [o for o in objs if o.kind != 5]          # drop page-control markers
    if a.specials:
        sel = [o for o in sel if o.kind >= 0x10]
    if a.x0 is not None:
        sel = [o for o in sel if o.x >= a.x0]
    if a.x1 is not None:
        sel = [o for o in sel if o.x <= a.x1]

    print(f'{"off":>5} {"x":>6} {"row":>4} {"y":>5} {"kind":>4} {'idx':>4}  name')
    for o in sel:
        print(f'{o.off:>5} {o.x:>6} {o.row:>4} {o.row * 16:>5} {o.kind:>4} {o.idx:>4}  {o.name}')

    sp = [o for o in objs if o.kind != 5 and o.kind >= 0x10]
    print(f'\nspecial objects (kind >= 0x10, i.e. anything that is not plain terrain): {len(sp)}')
    for o in sp:
        print(f'  x={o.x:>4} row={o.row:>2} kind={o.kind:>2} idx={o.idx:>2} {o.name}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
