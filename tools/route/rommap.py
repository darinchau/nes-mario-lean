"""Authoritative terrain + special objects for a level area, decoded from ROM.

The RAM block buffers (`$0500` / `$05d0`) are a *prefetch* window and disagree with the player's own
cells when the camera leads the player (see notes/56), so geometry used as a *proof premise* must come
from the decoded object stream, not from RAM.  This tool dumps `decode_area` output for one area.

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
