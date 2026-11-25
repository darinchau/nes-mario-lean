"""Render the live SMB tile/metatile buffers around a given frame of a movie.

Geometry ground truth for the 4-2 lower bound: `Block_Buffer_1` ($0500, 13 rows x 32 cols of
tiles) is what `BlockBufferColli_Feet` ($e3e8) tests against, and `MetatileBuffer` ($06a1,
13 rows x 16 cols) is the meta level used for enemy/object collision.  Printing both, with the
player AABB overlaid, shows exactly which cells are solid and where the reachable free space is.

Usage: python tools/trace/buf.py 7300 [--movie ...] [--rows 13] [--tiles]
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from replay import boot, ROM  # noqa: E402
from fm2 import parse_fm2  # noqa: E402

BLOCK = 0x0500            # Block_Buffer_1, 13 rows x 16 cols of filtered metatiles
BLOCK2 = 0x05D0           # Block_Buffer_2 (odd screen page), NOT $0600
META = 0x06A1             # MetatileBuffer, 13*16 metatiles
XPG, XPOS = 0x006D, 0x0086
YHIGH, YPOS = 0x00B5, 0x00CE
SCREENLEFT, VSCROLL = 0x071A, 0x0740
PLAYER_YPOS_L = 0x00CE
COLLISION = 0x0490

# Nothing in the buffer is 0 for "air" -- SMB uses 0x00 for empty and non-zero for tiles.  Solid
# background tiles are those with metatile ids <= 0x3F that are not coins/text; we do not try to
# decode that here, we just show the numbers and let the caller read the structure.
SOLID_KNOWN = {0x01, 0x02, 0x03, 0x04, 0x05}     # ground/solid metatile ids


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('frame', type=int)
    ap.add_argument('--movie', default=os.path.join(ROM, '..', 'happylee_4m54_032_official.fm2'))
    ap.add_argument('--from', dest='f0', type=int, default=0)
    args = ap.parse_args()
    fr = parse_fm2(args.movie)
    nes = boot()
    for i, (_, m) in enumerate(fr):
        nes.controller = m
        nes.step()
        if i + 1 == args.frame:
            break
    xpg, xpos = nes[XPG], nes[XPOS]
    yh, yp = nes[YHIGH], nes[YPOS]
    left, vscr = nes[SCREENLEFT], nes[VSCROLL]
    print(f"frame {args.frame}: x={xpg * 256 + xpos} y={yh * 240 + yp} "
          f"screenLeft={left} vscroll={vscr} colli={nes[COLLISION]:02x} pad={nes.controller}")
    print(f"player box in screen coords: x {xpos - left}..{xpos - left + 15}, "
          f"y {yp}..{yp + 15} (vscroll {vscr})")
    def rd(base, n):
        return [nes[base + k] for k in range(n)]
    cols = 32
    print('      ' + ''.join(str(c % 10) for c in range(cols)))
    for r in range(13):
        row = rd(BLOCK + r * cols, cols)
        print(f'r{r:02d} | ' + ''.join('%x' % (v & 0xf) for v in row))
    print('metatiles (16 wide):')
    for r in range(13):
        row = rd(META + r * 16, 16)
        print(f'r{r:02d} | ' + ' '.join('%02x' % v for v in row))


if __name__ == '__main__':
    main()
