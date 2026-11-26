"""Dump and render 4-2's area objects (needed for the 4-2 lower bound: geometry per page).

`decode_area` from tools/bounds_level.py walks the object stream; this script prints, per page,
an ASCII grid of object bounding boxes plus the raw object list.  Warp-room exit pipe and the
`$06d6` usage-control pipe are decoded as VerticalPipe by bounds_level.kind_id ($9520/$9541).

Usage: python tools/route/map42.py [--ptr W4-2] [--obj 1|2|3]
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
import bounds_level as BL  # noqa: E402

# object -> (tiles wide, tiles tall) for the render only
GLYPH = {
    'PageControl': (0, 0),
}


def render(objs, pages=None):
    pages = pages or sorted({o.page for o in objs})
    for pg in pages:
        print(f'--- page {pg} (x {pg * 256}..{pg * 256 + 255}) ---')
        grid = [['.'] * 16 for _ in range(16)]
        for o in objs:
            if o.page != pg or o.kind == 5:
                continue
            if 0 <= o.col < 16 and 0 <= o.row < 16:
                grid[o.row][o.col] = '#'
                # large objects are 2x2 meta-tiles
                if o.kind == 1:
                    for d in ((0, 1), (1, 0), (1, 1)):
                        r, c = o.row + d[1], o.col + d[0]
                        if r < 16 and c < 16:
                            grid[r][c] = '#'
        for r in range(16):
            print(f'  r{r:02d} y{r * 16:3d} ' + ''.join(grid[r]))
        print()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--ptr', default='W4-2')
    ap.add_argument('--obj', type=str, default='')
    args = ap.parse_args()
    if args.ptr == 'W4-2':
        ptr = BL.find_area_pointer(4, 2, 0)
    else:
        ptr = int(args.ptr, 16)
    base = BL.area_data_addr(ptr)
    objs = BL.decode_area(base)
    print(f'area header ptr {ptr:02x} data @ {base:04x}  ({len(objs)} objects)')
    for o in objs:
        print(o)
    print()
    render(objs)


if __name__ == '__main__':
    main()
