"""Two counterfactual probes for the 4-2 stall at frames 6785-6842.

Run A: baseline replay of `happylee_4m54_032_official.fm2`.
Run B: identical replay, but the slot-5 sprite (Enemy_ID $2e, the power-up that pops out
       of the brick at x=448 on frame 6779) is despawned every frame from 6779 on
       (Enemy_Flag+5 = $14 cleared).  Everything else is untouched.

If the stall were caused by that sprite, run B would not stall.  The tool prints the
player's position/speed/side-collision state for both runs side by side plus the
largest deviation, and (in run A, at frame 6785) the block-buffer metatile column that
Mario's right hand side is pressed against, decoded with the ROM's own solidity test
(`CheckForSolidMTiles $df8f` + `SolidMTileUpperExt $df8b`).

Usage:  python tools/trace/stall_counterfactual.py [--f0 6770] [--f1 6860]
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from replay import boot, ROM  # noqa: E402
from fm2 import parse_fm2  # noqa: E402

SOLID_EXT = (0x10, 0x61, 0x88, 0xc4)   # SolidMTileUpperExt $df8b


def is_solid(mt):
    """CheckForSolidMTiles: class = ((mt & $c0) >> 6 * 2 rolled); solid iff mt >= EXT[class]."""
    cls = {0x00: 0, 0x40: 1, 0x80: 2, 0xc0: 3}[mt & 0xc0]
    return mt >= SOLID_EXT[cls]


def run(movie, f0, f1, kill_slot5):
    fr = parse_fm2(movie)
    nes = boot()
    out = {}
    for i, (_, m) in enumerate(fr):
        f = i + 1
        nes.controller = m
        nes.step()
        if kill_slot5 and f >= 6779:
            nes[0x14] = 0          # Enemy_Flag + 5
        if f < f0:
            continue
        if f > f1:
            break
        out[f] = dict(
            px=(nes[0x6d] << 16) | (nes[0x86] << 8) | nes[0x0400],
            xs=nes[0x57] - (256 if nes[0x57] > 127 else 0),
            sct=nes[0x0785], cb=nes[0x0490], gs=nes[0x0e],
            flag=nes[0x14], id=nes[0x1b], st=nes[0x23],
            mx=(nes[0x73] << 16) | (nes[0x8c] << 8) | nes[0x0406],
            my=(nes[0xb6 + 5] << 16) | (nes[0xcf + 5] << 8) | nes[0x0434 + 5],
        )
    return nes, out


def px_of(v):
    return v / 256.0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--movie',
                    default=os.path.join(ROM, '..', 'happylee_4m54_032_official.fm2'))
    ap.add_argument('--f0', type=int, default=6770)
    ap.add_argument('--f1', type=int, default=6900)
    a = ap.parse_args()

    nes, base = run(a.movie, a.f0, a.f1, False)
    _, nokill = run(a.movie, a.f0, a.f1, True)

    print('frame |  A: player x     xs sct  cb  gs |  B: player x     xs sct  cb  gs |'
          '  A slot5 id st      x       y   | B flag')
    worst = (0, 0)
    for f in sorted(base):
        A, B = base[f], nokill[f]
        d = abs(A['px'] - B['px'])
        if d > worst[1]:
            worst = (f, d)
        print('%5d | %10.4f %4d %3d %#04x %2d | %10.4f %4d %3d %#04x %2d |'
              '  %2d %#04x %3d %8.2f %7.2f | %d' %
              (f, px_of(A['px']), A['xs'], A['sct'], A['cb'], A['gs'],
               px_of(B['px']), B['xs'], B['sct'], B['cb'], B['gs'],
               A['flag'], A['id'], A['st'], A['mx'] / 256.0,
               ((A['my'] >> 8) & 0xff) + (A['my'] & 0xff) / 256.0,
               B['flag']))
    print('\nlargest player-x deviation between runs: frame %d, %.4f px (%.0f subpx)' %
          (worst[0], worst[1] / 256.0, worst[1]))

    # block buffer at 6785 (run A state after frame 6785): metatile column at Mario's right
    sb = run(a.movie, 6785, 6785, False)[0]
    scrl = (sb[0x071a] << 8) | sb[0x071c]
    mx_abs = (sb[0x6d] << 8) | sb[0x86]
    col = ((mx_abs + 16) - scrl) >> 4
    print('\nframe 6785: screen left = %d, player x = %d (right edge %d) -> buffer col %d' %
          (scrl, mx_abs, mx_abs + 16, col))
    print('Block_Buffer_1 $0500..$05cf, 13 rows x 16 metatiles, col %d (S = solid by '
          'CheckForSolidMTiles):' % col)
    for r in range(13):
        row = [sb[0x0500 + r * 16 + c] for c in range(16)]
        row2 = [sb[0x05d0 + r * 16 + c] for c in range(16)]
        print('  row %2d | %s  || %s' % (
            r, ' '.join(('%02x%s' % (m, '*' if is_solid(m) else ' ')) for m in row),
            ' '.join(('%02x%s' % (m, '*' if is_solid(m) else ' ')) for m in row2)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
