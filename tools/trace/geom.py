"""Render the live SMB *collision* grid (Block_Buffer_1/2) with the player box, for one frame.

Facts established from the disassembly (see notes/54 handoff + this note):
  * Block buffer layout: 13 rows x 16 columns, row stride 16, one buffer per screen page:
    `Block_Buffer_1 = $0500` (even page), `Block_Buffer_2 = $05d0` (odd page, NOT $0600 -- see
    `BlockBufferAddr` at $9bdd); the buffers hold the *filtered metatiles*.  The row for a sprite
    foot at Y_Position y is `(y & $f0) - $20`, i.e. rows live at $0500 + 16*r + col.
  * The buffer is written by `AreaParserCore` ($94d9..) filtered by `BlockBuffLowBounds`
    ($10,$51,$88,$c0): a metatile is stored as-is iff >= bound[(m & $c0) >> 6], else as 0.
  * Collision solidity is `CheckForSolidMTiles` ($df8f): solid iff m >= SolidMTileUpperExt[(m & $c0) >> 6]
    with SolidMTileUpperExt = $10,$61,$88,$c4.  Combined with the render filter this means:
    a nonzero buffer cell is solid unless it is a coin ($c2/$c3) or $c0/$c1-$c3 class.
  * Coin metatiles: $c2 (regular), $c3 (underwater) -- CheckForCoinMTiles ($dfa1).

Usage: python tools/trace/geom.py FRAME [--movie ...]
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from replay import boot, ROM  # noqa: E402
from fm2 import parse_fm2  # noqa: E402

BUFS = (0x0500, 0x05D0)   # Block_Buffer_1 / Block_Buffer_2 (.cache/smb.asm:329-330)
ROWS, COLS = 13, 16
XPG, XPOS, YHIGH, YPOS, YMF, XMF = 0x006D, 0x0086, 0x00B5, 0x00CE, 0x0433, 0x0400
XPAGE, YSCREEN = 0x006D, 0x00B5
SCREENLEFT, VSCROLL = 0x071A, 0x0740
PXSPD, PYSPD, PSTATE = 0x0057, 0x009F, 0x001D
GES, AMODE = 0x000e, 0x0770
ENTRYPAGE = 0x0706


def solid(m):
    if m == 0:
        return False
    if 0xC0 <= m < 0xC4:
        return False
    return True


def glyph(m):
    if m == 0:
        return '.'
    if m in (0xC2, 0xC3):
        return '$'
    return '#' if solid(m) else '~'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('frame', type=int)
    ap.add_argument('--movie', default=os.path.join(ROM, '..', 'happylee_4m54_032_official.fm2'))
    args = ap.parse_args()
    fr = parse_fm2(args.movie)
    nes = boot()
    for i, (_, m) in enumerate(fr):
        nes.controller = m
        nes.step()
        if i + 1 == args.frame:
            break

    def rd(a):
        return nes[a]

    x = (rd(XPG) << 8) | rd(XPOS)
    ypos = rd(YPOS)                      # screen y, 0..239 (Y_High selects the vertical screen)
    y = rd(YHIGH) * 240 + ypos
    left, vs = rd(SCREENLEFT), rd(VSCROLL)
    print(f"frame {args.frame} pad={m:02x} ges={rd(GES)} mode={rd(AMODE)} "
          f"state={rd(PSTATE)} vx={rd(PXSPD) - (256 if rd(PXSPD) > 127 else 0)} "
          f"vy={rd(PYSPD) - (256 if rd(PYSPD) > 127 else 0)}")
    print(f"player: x={x} y={y} (xmf={rd(XMF):02x} ymf={rd(YMF):02x}) box x{x}..{x + 15} "
          f"y{y}..{y + 15}; screenLeft={left} vscroll={vs} entrypage={rd(ENTRYPAGE)}")
    # Buffer k covers the page with the same parity as k ($9be1: A = (page & 1):(x >> 4)).
    # World x range of buffer k with ScreenLeft = `left`: pages left (parity of `left`) and
    # left+1.  Screen-space x of the player is x - 256*left.
    sx0 = x - 256 * left
    for bi, base in enumerate(BUFS):
        pg = left + bi
        par = pg & 1
        print(f'buffer {bi + 1} (page {pg}, parity {par}, world x {pg * 256}..{pg * 256 + 255})')
        for r in range(ROWS):
            vals = [rd(base + r * COLS + c) for c in range(COLS)]
            cells = ''.join(glyph(v) for v in vals)
            mark = [' '] * COLS
            if par == bi % 2 or True:
                pass
            # player box in screen space, then into buffer coords (page col = screen col - 16*bi)
            for ox in (0, 15):
                for oy in (0, 15):
                    col = ((sx0 + ox) >> 4) - bi * 16
                    row = (((ypos + oy) & 0xF0) - 0x20) >> 4
                    if row == r and 0 <= col < COLS and sx0 + ox >= 0:
                        mark[col] = 'P'
            print(f'  r{r:02d} y{32 + 16 * r:3d} |{cells}| ' + ''.join(mark))


if __name__ == '__main__':
    main()
