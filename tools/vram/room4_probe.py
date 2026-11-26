"""Room-4 (8-4 water room) displacement + VRAM ledger probe.

Question (notes/90): can *anything* in room 4 move the player's x24 other than the
`MoveObjectHorizontally $bf0f` accumulator integration (delta = 16*$57)?  If yes, the
`L4DP` 696-frame bound loses its "no other displacement" premise.

This tool records, per frame, everything the argument needs:

  * x24 = ($6d << 16) | ($86 << 8) | $0400   (level position, 1/256 px)
  * $57 (speed), $0705 (speed fraction), $0400 (position fraction)
  * the VRAM buffer state: $0300 (buffer-1 offset), $0340 (buffer-2 offset),
    $0773 (VRAM_Buffer_AddrCtrl)
  * the other candidate displacement mechanisms' inputs: AreaType $074e,
    Whirlpool data $046b-$047d, Player_State $001d, collision bits $0490,
    Player_X_Position writers' guard bytes

and checks the identity  x24(f+1) - x24(f) == 16*$57(f)  on every frame.

Usage (repo root):
    PYTHONUTF8=1 python tools/vram/room4_probe.py            # report
    PYTHONUTF8=1 python tools/vram/room4_probe.py --csv .cache/r4.csv
"""
import argparse
import os
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools'))

from search.nes import Emu                      # noqa: E402
from endgame import common as C                 # noqa: E402

CACHE = os.path.join(ROOT, '.cache')
os.makedirs(CACHE, exist_ok=True)
ENTRY_STATE = os.path.join(CACHE, 'r4_entry.npy')

# room 4 = the water room; entry state_at(16719), pipe trigger during 17414 (notes/85)
R4_ENTRY = 16719
R4_END = 17590

A = dict(
    page=0x6D, x=0x86, xsub=0x0400, speed=0x57, xspd=0x0705,
    b1off=0x0300, b2off=0x0340, ctrl=0x0773,
    ges=0x000E, state=0x001D, areatype=0x074E, swim=0x0704,
    collide=0x0490, yhigh=0x00B5, y=0x00CE, face=0x33, mdir=0x45,
    scrleft=0x071C, scrright=0x071D, scrolllock=0x0723,
    timer=0x07F8, timerctl=0x0787,
)


def x24(ram):
    return (int(ram[A['page']]) << 16) | (int(ram[A['x']]) << 8) | int(ram[A['xsub']])


def entry_emu(verbose=False):
    """Emulator parked at state_at(R4_ENTRY) (cached savestate)."""
    emu = Emu()
    if os.path.exists(ENTRY_STATE):
        emu.load(np.load(ENTRY_STATE))
        return emu
    ps = C.pads()
    for i in range(R4_ENTRY):
        emu.step(ps[i])
    np.save(ENTRY_STATE, emu.save())
    if verbose:
        print('cached entry state ->', ENTRY_STATE, file=sys.stderr)
    return emu


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--csv', default=None)
    ap.add_argument('--entry', type=int, default=R4_ENTRY)
    ap.add_argument('--end', type=int, default=R4_END)
    args = ap.parse_args()

    ps = C.pads()
    emu = entry_emu()
    # rewind the cached state if a different entry frame was asked for
    if args.entry != R4_ENTRY:
        emu = Emu()
        for i in range(args.entry):
            emu.step(ps[i])

    rows = []
    prev = None
    for f in range(args.entry, args.end):
        ram = emu.ram()
        row = dict(f=f, x24=x24(ram), b1off=ram[A['b1off']], b2off=ram[A['b2off']],
                   ctrl=ram[A['ctrl']], speed=ram[A['speed']], xspd=ram[A['xspd']],
                   xsub=ram[A['xsub']], ges=ram[A['ges']], state=ram[A['state']],
                   areatype=ram[A['areatype']], swim=ram[A['swim']],
                   collide=ram[A['collide']], face=ram[A['face']], mdir=ram[A['mdir']],
                   w0=ram[0x046B], w1=ram[0x0471], w2=ram[0x0477], w3=ram[0x047D],
                   timerctl=ram[A['timerctl']])
        rows.append(row)
        emu.step(ps[f])

    # --- identity check ---------------------------------------------------
    bad = []
    for a, b in zip(rows, rows[1:]):
        d = b['x24'] - a['x24']
        # the move for frame f runs once, after friction, so the delta shows up in
        # the *next* frame-start state's speed byte
        sp = b['speed']
        exp = 16 * sp if sp < 0x80 else 16 * (sp - 256)
        if d != exp:
            bad.append((a['f'], a['x24'], b['x24'], d, exp, a['speed'], a['ges'],
                        a['state'], a['collide']))

    print('== room 4 ledger: frames %d..%d ==' % (args.entry, args.end))
    print('x24 entry %d -> exit %d  (travel %d units = %.2f px)'
          % (rows[0]['x24'], rows[-1]['x24'], rows[-1]['x24'] - rows[0]['x24'],
             (rows[-1]['x24'] - rows[0]['x24']) / 256.0))
    print('max $0300 (buffer-1 offset) in window: %d at frame %d'
          % (max(r['b1off'] for r in rows),
             max(rows, key=lambda r: r['b1off'])['f']))
    print('max $0340 (buffer-2 offset) in window: %d' % max(r['b2off'] for r in rows))
    print('$0773 values seen: %s' % sorted({r['ctrl'] for r in rows}))
    print('AreaType %s  SwimmingFlag %s  whirlpool data $046b/$0471/$0477/$047d = %s'
          % (sorted({r['areatype'] for r in rows}), sorted({r['swim'] for r in rows}),
             sorted({(r['w0'], r['w1'], r['w2'], r['w3']) for r in rows})))
    print('Player_State values: %s   GES values: %s'
          % (sorted({r['state'] for r in rows}), sorted({r['ges'] for r in rows})))
    print()
    if bad:
        print('!! %d frames where dx24 != 16*$57 (non-integration displacement):' % len(bad))
        for t in bad[:40]:
            print('   f=%d x24 %d->%d  d=%d exp=%d  $57=%d ges=%d state=%d collide=%#04x' % t)
    else:
        print('OK: x24 advances by exactly 16*$57 on every frame of the window.')
    # $0400 continuity: a buffer write would show up as a jump in the fraction that
    # is not a carry of the integration; the identity check above already covers it.

    if args.csv:
        keys = list(rows[0].keys())
        with open(args.csv, 'w', encoding='utf-8') as fh:
            fh.write(','.join(keys) + '\n')
            for r in rows:
                fh.write(','.join(str(r[k]) for k in keys) + '\n')
        print('wrote', args.csv)


if __name__ == '__main__':
    main()
