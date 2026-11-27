"""Scan the 8-4.5 block buffers frame by frame.

For every frame of the run it evaluates the foot probe exactly as `BlockBufferCollision` ($e3f0)
does -- col byte `((x+adder)>>4) + 16*((page+carry)&1)`, buffer `$0500`/`$05d0` by bit 4, row byte
`((y+$20)&$f0)-$20` -- and reports, for grounded frames, the metatile under each foot.  This is the
`hcheck` pattern applied to the terrain read: if the addressing is right, a grounded player must be
standing on a non-empty metatile.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.getcwd(), 'tools/endgame'))
from common import Emu, pads  # noqa: E402

A_GES, A_STATE, A_Y, A_PAGE, A_X, A_XMF = 0x000E, 0x001D, 0x00CE, 0x006D, 0x0086, 0x0400


def probe(nes, adder_x, adder_y):
    page, px, y = nes[A_PAGE], nes[A_X], nes[A_Y]
    t = px + adder_x
    carry = 1 if t > 0xFF else 0
    colb = (t >> 4) + 16 * ((page + carry) & 1)
    base = 0x0500 if colb < 16 else 0x05D0
    rowb = ((y + adder_y) & 0xF0) - 0x20
    return nes[base + (colb & 15) + rowb], colb, rowb


def main():
    lo, hi = 17588, 17866
    emu, ps = Emu(), pads()
    grounded = miss = solid = axe = 0
    misses = []
    for i in range(hi + 1):
        if i >= lo:
            l, cl, rb = probe(emu.nes, 0x03, 0x20)
            r, _, _ = probe(emu.nes, 0x0C, 0x20)
            cell = l if l else r
            if emu.nes[A_STATE] == 0:
                grounded += 1
                if cell == 0xC5:
                    axe += 1
                elif cell == 0:
                    miss += 1
                    if len(misses) < 12:
                        misses.append((i, emu.nes[A_PAGE], emu.nes[A_X], emu.nes[A_Y], cl, rb))
                else:
                    solid += 1
        if i < hi:
            emu.step(ps[i])
    print(f'grounded frames {grounded}: solid {solid}, axe {axe}, empty {miss}')
    for m in misses:
        print('  MISS frame %d page %d px %d y %d colbyte %d rowbyte %d' % m)


if __name__ == '__main__':
    main()
