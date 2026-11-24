"""8-4 endgame: the exact goal state, the geometry of the axe touch, and the
speed-cap lower bound on the remaining frames.

All statements here are *definitions* + measurements; the proved pieces live in
`NesMario/Endgame/*.lean`.  RAM symbol names are those of `decompiled.html`
(a text copy is produced by `tools/endgame/asm.py`); frame indices follow
`tools/endgame/common.py` (dump index F = state in which frame F is played).

The chain of facts this file pins down
--------------------------------------
1. `OperMode = 2` is written at exactly one place, `$DE15` (HandleAxeMetatile,
   reached from `$DD26: cmp #$c5` in DoFootCheck), verified statically in
   `NesMario/Endgame/Rom.lean` by scanning all 32768 PRG bytes.
2. `HandleAxeMetatile` is entered only when the *foot metatile* (block buffer
   entry at horizontal adder +3, `BlockBufferColli_Feet`) equals $C5, the player
   is not moving upwards (`Player_Y_Speed >= 0`, `$DD22-$DD24`) and
   `Player_Y_Position < $CF` (`$DCFA`).
3. The foot metatile is fetched from the block buffer at column
   `(Player_PageLoc*256 + Player_X_Position + 3) >> 4`, so a touch at frame i
   implies `Player_PageLoc*256 + Player_X_Position >= P` where `P` is the pixel
   column of the axe minus 3.  `P` is measured here from the block buffer.
4. `MoveObjectHorizontally` ($BF0F) advances
   `X24 := Player_PageLoc*65536 + Player_X_Position*256 + SprObject_X_MoveForce`
   by exactly `16 * Player_X_Speed` per frame, and `|Player_X_Speed| <= $28`
   (`MaximumRightSpeed`/`MaximumLeftSpeed`, enforced in ImposeFriction $B5EF,
   $B60D).  Hence `X24(k) <= X24(0) + 640*k` for every k-frame input sequence,
   *unconditionally* (no carry slack: the fraction byte is part of X24).

Combining 3 and 4 gives the lower bound on the number of frames still needed::

    frames(needed) >= ceil((256*P - X24) / 640)

which is what `main` prints for the tail of the TAS, together with the largest
N such that the bound alone proves "TAS-optimal for the last N frames".
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import numpy as np                    # noqa: E402

from endgame import common as C       # noqa: E402
from search.nes import Emu, RAM_OFF   # noqa: E402

PAGE, XPOS, XMOVE = 0x006D, 0x0086, 0x0400
YPOS, YSPD = 0x00CE, 0x009F
OPER, GES, YADDER = 0x0770, 0x000E, 0x00EB
BLOCK1 = 0x0500
MAX_SPEED = 0x28          # 40 units of 1/16 px per frame
MAX_DX24 = 16 * MAX_SPEED  # 640 units of 1/256 px per frame


def ram(st):
    return st[RAM_OFF:RAM_OFF + 2048]


def x24(st):
    r = ram(st)
    return int(r[PAGE]) * 65536 + int(r[XPOS]) * 256 + int(r[XMOVE])


def foot_metatile(st):
    """Metatile under the player's feet as DoFootCheck sees it ($DD07 call).

    Horizontal adder 3 (BlockBuffer_X_Adder[1] for a small player, $E3E8 →
    `BlockBufferColli_Feet`), vertical adder $20; the buffer index is the low
    nybble of (x + 3).  We read Block_Buffer_1 only; for the tail of 8-4 that is
    the live buffer (Block_Buffer_2 is the one being built).
    """
    r = ram(st)
    col = ((int(r[XPOS]) + 3) >> 4) & 0x0F
    row = (((int(r[YPOS]) + 0x20) & 0xF0) - 0x20) >> 4
    if int(r[YPOS]) >= 0xCF:           # $DCF6: DoFootCheck is skipped entirely
        return -1
    return int(r[BLOCK1 + 16 * row + col])


def axe_column(st):
    """Buffer indices of the $C5 metatile in Block_Buffer_1, if present."""
    r = ram(st)
    return [i for i in range(256) if int(r[BLOCK1 + i]) == 0xC5]


def trace(frames, pads_=None):
    """[(frame, pad, {..})] for the TAS over `frames` (inclusive range)."""
    ps = pads_ or C.pads()
    lo, hi = min(frames), max(frames)
    emu = Emu()
    for i in range(lo):
        emu.step(ps[i])
    out = []
    for f in range(lo, hi + 1):
        st = emu.save()
        r = ram(st)
        d = dict(page=int(r[PAGE]), x=int(r[XPOS]), xmf=int(r[XMOVE]),
                 x24=x24(st), y=int(r[YPOS]), yspd=int(r[YSPD]),
                 oper=int(r[OPER]), ges=int(r[GES]),
                 mt=foot_metatile(st), axe=axe_column(st))
        out.append((f, ps[f] if f < len(ps) else None, d))
        if f < hi:
            emu.step(ps[f])
    return out


def bound_table(rows, P, maxdx=MAX_DX24):
    """frames_needed(f) from the speed-cap bound, and the optimality certificate."""
    res = []
    for f, pad, d in rows:
        need = 256 * P - d['x24']          # >0: still short of the touch column
        k = -((-need) // maxdx) if need > 0 else 0     # ceil division
        res.append((f, d['x24'], d['x'], need, k))
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lo', type=int, default=17600)
    ap.add_argument('--hi', type=int, default=C.AXE_FRAME)
    ap.add_argument('--quiet', action='store_true')
    a = ap.parse_args()
    rows = trace(range(a.lo, a.hi + 1))

    # 1. where is the axe in the block buffer at the touch frame?
    last = rows[-1][2]
    print('frame %d: oper=%d page=%d x=%d xmf=%d x24=%d y=%d yspd=%d mt=%02x axe idx=%s'
          % (rows[-1][0], last['oper'], last['page'], last['x'], last['xmf'],
             last['x24'], last['y'], last['yspd'], last['mt'], last['axe']))
    if len(last['axe']) != 1:
        print('!! expected exactly one $C5 in the live block buffer, got', last['axe'])
    idx = last['axe'][0]
    # column of the axe = column of (page*256 + x + 3) with low nybble idx
    col = (last['page'] * 256 + last['x'] + 3 - idx) // 16
    P = 16 * col - 3
    print('axe buffer index %d -> column %d -> touch threshold P = %d px (page 0*256)' % (idx, col, P))
    print('threshold in 1/256 px: 256*P = %d ; x24 at touch = %d (slack %d)'
          % (256 * P, last['x24'], last['x24'] - 256 * P))

    # 2. speed cap check on the observed trajectory
    dxs = [rows[i + 1][2]['x24'] - rows[i][2]['x24'] for i in range(len(rows) - 1)]
    print('observed dx24: max=%d min=%d  (cap %d), frames at cap: %d/%d'
          % (max(dxs), min(dxs), MAX_DX24, sum(1 for d in dxs if d == MAX_DX24), len(dxs)))

    # 3. bound table
    tbl = bound_table(rows, P)
    best = 0
    for f, u, xp, need, k in tbl:
        N = C.AXE_FRAME - f
        ok = k >= N
        if ok and N > best:
            best = N
    print('\n  frame   x24      x    need    k=N?   (N = 17866 - frame)')
    for f, u, xp, need, k in tbl:
        N = C.AXE_FRAME - f
        if not a.quiet or N % 20 == 0 or N < 8:
            print('%7d %8d %4d %7d  k=%3d  N=%3d %s' % (f, u, xp, need, k, N, 'PROVED' if k >= N else ''))
    print('\nlargest N with the speed-cap bound alone proving TAS-optimality: N = %d (frame %d)'
          % (best, C.AXE_FRAME - best))


if __name__ == '__main__':
    main()
