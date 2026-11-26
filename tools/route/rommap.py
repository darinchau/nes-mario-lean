"""Terrain + special objects for a level area, decoded from the ROM's object stream.

What this decodes: `ProcessAreaData`/`DecodeAreaData` ($9508/$9595) -> the (kind, id, x, row)
records of an area, i.e. the *object* layer the parser later expands into `MetatileBuffer $06a1`
and the block buffers.

What it does NOT decode: the metatile grid itself.  Turning an object record into solid cells is
`AreaParserCore` ($8f2a), which is not modelled here or in Lean (see notes/87).

Correction to the original header: it claimed the RAM block buffers are a *prefetch* window that
disagrees with the player's cells.  notes/73 SS4 overturns that -- `$0500`/`$05d0` is the array
`BlockBufferCollision $e3f0` reads; what was wrong was the *page* mapping (`CurrentPageLoc` leads the
player, and buffer column `c` of page `p` is absolute `x = 256p + 16c`).  The area-0x41 decode below
is still flagged as buggy in notes/73 SS4, so treat a "no solid object at x" result as a decoder
question, not as terrain evidence.

Usage:
  python tools/route/rommap.py --world 4 --area 2            # 4-2 underground
  python tools/route/rommap.py --ptr 0x41 --x0 288 --x1 592  # one x window
  python tools/route/rommap.py --ptr 0x41 --specials         # specials only (kind >= 0x10)
"""
import argparse
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

import bounds_level as BL  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--ptr', type=lambda s: int(s, 0), default=None)
    ap.add_argument('--world', type=int, default=None)
    ap.add_argument('--area', type=int, default=None)
    ap.add_argument('--x0', type=int, default=None)
    ap.add_argument('--x1', type=int, default=None)
    ap.add_argument('--specials', action='store_true')
    a = ap.parse_args()

    if a.ptr is not None:
        ptr = a.ptr
    elif a.world is not None and a.area is not None:
        ptr = BL.find_area_pointer(a.world, a.area)
    else:
        ap.error('need --ptr or --world/--area')

    base = BL.area_data_addr(ptr)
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
