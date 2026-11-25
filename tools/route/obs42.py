"""Obstruction evidence for the 4-2 underground stall (notes/57).

Prints, in one pass over the movie:
  1. every change of `TerrainControl $0727` in the window, with frame / player x / renderer page+col
  2. per-frame player collision state around the stall, with the exact probe cells (ROM arithmetic)
  3. the 13x16 block buffers at chosen frames
  4. any frame in the window with a non-zero `PlatformCollisionFlag` ($03a2..$03a7)
  5. the stall start/end frames (SideCollisionTimer reloaded to $10, X_Speed 0, x creeping +1)
  6. enemy slots 0..5 (ID/state/page/x/y) at chosen frames

Usage: python tools/route/obs42.py [--grid 6785,6860] [--lo 6600 --hi 7000]
"""
import argparse
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

from replay import boot, ROM  # noqa: E402
from fm2 import parse_fm2  # noqa: E402

XADDER = [0x08, 0x03, 0x0c, 0x02, 0x02, 0x0d, 0x0d, 0x08, 0x03, 0x0c, 0x02, 0x02,
          0x0d, 0x0d, 0x08, 0x03, 0x0c, 0x02, 0x02, 0x0d, 0x0d, 0x08, 0x00, 0x10,
          0x04, 0x14, 0x04, 0x04]
YADDER = [0x04, 0x20, 0x20, 0x08, 0x18, 0x08, 0x18, 0x02, 0x20, 0x20, 0x08, 0x18,
          0x08, 0x18, 0x12, 0x20, 0x20, 0x18, 0x18, 0x18, 0x18, 0x18, 0x14, 0x14,
          0x06, 0x06, 0x08, 0x10]
ADDERDATA = [0x00, 0x07, 0x0e]
NAMES = ['head', 'feet', 'sideA', 'sideB', 'sideC', 'sideD']


def s8(v):
    return v - 256 if v >= 128 else v


def eb_of(nes):
    if nes[0x0754] == 0 or nes[0x0714] != 0:
        return ADDERDATA[2]
    if nes[0x0704] != 0:
        return ADDERDATA[1]
    return ADDERDATA[0]


def probe(nes, idx, x, page, y):
    xa = (x + XADDER[idx]) & 0xff
    pg = page + (1 if x + XADDER[idx] > 0xff else 0)
    col = xa >> 4
    base = 0x0500 if (pg & 1) == 0 else 0x05d0
    row = (((y + YADDER[idx]) & 0xf0) - 0x20) & 0xff
    return base + row + col, base, row, col, nes[base + row + col]


def dump_grid(nes, f, tag):
    x, page, y = nes[0x0086], nes[0x006d], nes[0x00ce]
    print(f'--- grid {tag} f={f} x={page * 256 + x} y={y} terrain={nes[0x0727]:02x} '
          f'area={nes[0x074e]} GES={nes[0x000e]} curpage={nes[0x0725]} curcol={nes[0x0726]}')
    for name, base in (('buf1(even pages)', 0x0500), ('buf2(odd pages)', 0x05d0)):
        print(f'  {name}: rows r00..r12; abs y = 32 + 16*r')
        for r in range(13):
            print(f'    r{r:02d} ' + ' '.join(f'{nes[base + r * 16 + c]:02x}' for c in range(16)))
    print('  probes: ' + '  '.join(
        f'{NAMES[k]}${probe(nes, eb_of(nes) + k, x, page, y)[0]:04x}'
        f'={probe(nes, eb_of(nes) + k, x, page, y)[4]:02x}' for k in range(6)))
    print('  enemies: ' + '  '.join(
        f'slot{s}:id={nes[0x0016 + s]:02x} st={nes[0x001e + s]} '
        f'pg={nes[0x006e + s]} x={nes[0x0087 + s]} y={nes[0x00cf + s]}'
        for s in range(6)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--movie', default=os.path.join(ROM, '..', 'happylee_4m54_032_official.fm2'))
    ap.add_argument('--lo', type=int, default=6600)
    ap.add_argument('--hi', type=int, default=7000)
    ap.add_argument('--grid', default='')
    args = ap.parse_args()
    grids = {int(v) for v in args.grid.split(',') if v.strip()}

    fr = parse_fm2(args.movie)
    nes = boot()
    prev_tc = None
    prev_x = None
    pcf_hits = []
    stall = []
    for i, (_, m) in enumerate(fr):
        nes.controller = m
        nes.step()
        f = i + 1
        if f < args.lo:
            continue
        if f > args.hi:
            break
        tc = nes[0x0727]
        xa = nes[0x006d] * 256 + nes[0x0086]
        if prev_tc is not None and tc != prev_tc:
            print(f'TERRAIN {prev_tc:02x}->{tc:02x} at f={f} x={xa} page={nes[0x006d]} '
                  f'render page={nes[0x0725]} col={nes[0x0726]} screenleft={nes[0x071a]} '
                  f'objoff={nes[0x072c]} GES={nes[0x000e]}')
        prev_tc = tc
        for s in range(6):
            if nes[0x03a2 + s]:
                pcf_hits.append((f, s, nes[0x03a2 + s]))
        if nes[0x0785] == 0x10 and nes[0x0057] == 0 and prev_x is not None and xa == prev_x + 1:
            stall.append(f)
        prev_x = xa
        if f in grids:
            dump_grid(nes, f, '')
    print(f'PlatformCollisionFlag non-zero frames in window: {pcf_hits or "none"}')
    if stall:
        print(f'stall frames ($0785=$10, X_Speed=0, x+1): {stall[0]}..{stall[-1]} '
              f'({len(stall)} frames, contiguous={stall == list(range(stall[0], stall[-1] + 1))})')
    else:
        print('stall frames: none matched')


if __name__ == '__main__':
    main()
