"""Which collision grid is Mario standing in, and what does it say around him?

`BlockBufferCollision $e3f0` selects the buffer by `(X_PageLoc & 1)`: buffer $0500 for even
pages, $05d0 for odd pages.  Mario's x in 4-2's underground leg is in page 1 for most of the
leggy part, so the interesting grid is $05d0 -- dumping $0500 (page 0) says nothing about him.
This tool prints, for the player's own page: the 13x16 filtered-metatile grid, the player's box,
the side-collision probe cells, the sprite slots, and the side-collision state.

Usage: python tools/trace/grid42.py --frames 6784 6786 6790 6795 6800
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from replay import boot, ROM  # noqa: E402
from fm2 import parse_fm2  # noqa: E402

BUF = {0: 0x0500, 1: 0x05D0}
XPAGE, XPOS, XMF = 0x006d, 0x0086, 0x0400
YHIGH, YPOS, YMF = 0x00b5, 0x00ce, 0x0433
STATE, XSPD, YSPD = 0x001d, 0x0057, 0x009f
SIDE, BITS = 0x0785, 0x0490
FLAG, ID, ESTATE, EPAGE, EX, EY, EYSPD = 0x0f, 0x16, 0x1e, 0x6e, 0x87, 0xcf, 0x9f
PLATFLAG = 0x03a2


def s8(v):
    return v - 256 if v >= 128 else v


def cells(nes, page, x, y):
    """Buffer cells under a 16x16 box at (x,y) on `page`: the two rows the box spans, cols x>>4.."""
    base = BUF[page & 1]
    out = []
    for yy in (y, min(y + 15, 255)):
        row = ((yy & 0xF0) - 0x20) & 0xFF
        out.append((row, x, [(base + row + c, nes[base + row + c]) for c in range((x >> 4), 16)]))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--movie', default=os.path.join(ROM, '..', 'happylee_4m54_032_official.fm2'))
    ap.add_argument('--frames', type=int, nargs='+', default=[6784, 6786, 6790, 6795, 6800])
    args = ap.parse_args()
    want = set(args.frames)
    fr = parse_fm2(args.movie)
    nes = boot()
    for i, (_, m) in enumerate(fr):
        f = i + 1
        nes.controller = m
        nes.step()
        if f not in want:
            continue
        pg, x, y = nes[XPAGE], nes[XPOS], nes[YPOS]
        print(f'=== frame {f} pad=0x{m:02x} page={pg} x={pg * 256 + (x << 8 | nes[XMF]) / 256:.2f} '
              f'y={y} state={nes[STATE]} v={s8(nes[XSPD])} vy={s8(nes[YSPD])} '
              f'sidetimer={nes[SIDE]} collbits=0x{nes[BITS]:02x} buf=${BUF[pg & 1]:04x}')
        base = BUF[pg & 1]
        print('     ' + ''.join(f'{(x >> 4) + c:>2}' for c in range(0, 16 - (x >> 4))))
        for r in range(0, 13):
            row = r * 16
            vals = [nes[base + row + c] for c in range(16)]
            s = ''.join('#' if v else '.' for v in vals)
            mark = '<<' if r * 16 == ((y & 0xF0) - 0x20) else ''
            print(f'  r{r:02d} {s}  {mark}')
        for row, xx, cc in cells(nes, pg, x, y):
            line = []
            for addr, v in cc[:6]:
                line.append(f'{addr:04x}:{v:02x}')
            print(f'  box row 0x{row:02x} cols>={xx >> 4}: ' + ' '.join(line))
        for s in range(6):
            if nes[FLAG + s] == 0:
                continue
            print(f'  sprite {s}: id=0x{nes[ID + s]:02x} state={nes[ESTATE + s]} '
                  f'x={nes[EPAGE + s] * 256 + nes[EX + s]}.{nes[0x0400 + s]:03d} '
                  f'y={nes[YHIGH + s] * 256 + nes[EY + s]} vy={s8(nes[EYSPD + s])} '
                  f'platflag={nes[PLATFLAG + s]}')
        if f >= max(want):
            break


if __name__ == '__main__':
    main()
