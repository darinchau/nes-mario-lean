"""Room-4 exit threshold: at which `x24` does the sideways pipe actually fire?

notes/85 ยง4 leaves this as a measurement ("T in 275152 < T <= 275536"), which is the
only remaining premise of the room-4 optimality claim that is not derived from the
ROM.  The side-pipe trigger itself is `ChkBtm`-family code at $ddbb:

    ChkPBtm     ldy Player_State       ;$1d
                cpy #$00               ;must be standing
                bne StopPlayerMove
                ldy PlayerFacingDir    ;$33
                dey
                bne StopPlayerMove     ;must face right
                cmp #$6c               ;metatile of a sideways pipe (bottom) ...
                beq PipeDwnS
                cmp #$1f               ;... or a water pipe (bottom)
                bne StopPlayerMove
    PipeDwnS    ...
    ChkGERtn    lda GameEngineSubroutine
                cmp #$07 / cmp #$08    ;during entrance or normal control
                ... sta GameEngineSubroutine = $02

so the trigger is *block-collision driven*, not a position compare: what has to hold is
that `PlayerBGCollision` reports a $6c metatile under the right foot.  This tool maps
that predicate empirically as a function of (x24, y, Player_State, facing) by freezing
the speed to zero at the frame before the TAS's entry and stepping one frame.

    NOT AUTHORITATIVE for the threshold: `set_x24` teleports the player and leaves the other
    hitbox halves / cached collision state stale, so different poke modes give different
    "first trigger" values (274944 / 275184 / none).  The ROM-derived threshold is
    `x24 >= 275200` (`BlockBuffer_X_Adder[$e3b0]` index 5/6 = 13, slot = ($86+13)>>4);
    see notes/92 ง1, ง6 and `tools/vram/room4_scan.py` (cell predicate, kill-poke, buffer dump).

    PYTHONUTF8=1 python tools/vram/room4_exit.py --scan-x
    PYTHONUTF8=1 python tools/vram/room4_exit.py --scan-y --at 275152
    PYTHONUTF8=1 python tools/vram/room4_exit.py --check
"""
import argparse
import os
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools'))

from search.nes import Emu, RAM_OFF            # noqa: E402
from endgame import common as C                # noqa: E402

CACHE = os.path.join(ROOT, '.cache')
ENTRY_STATE = os.path.join(CACHE, 'r4_entry.npy')

PAGE, XPOS, XSUB, SPEED, XFRAC = 0x6D, 0x86, 0x0400, 0x57, 0x0705
GES, STATE, FACE, YHIGH, YPOS = 0x0E, 0x1D, 0x33, 0x00B5, 0x00CE

# notes/85: GES becomes 2 during frame 17414; the frame-start state at 17414 has
# x24 = 275152 (just short), at 17415 the player has moved to 275536 and GES = 2.
ENTRY = 16719
R4_LAST = 17414


def x24(ram):
    return (int(ram[PAGE]) << 16) | (int(ram[XPOS]) << 8) | int(ram[XSUB])


def state_at(emu, frame):
    """TAS state at the start of `frame` (cached).  Uses the room-4 entry savestate."""
    if frame < ENTRY:
        emu2 = Emu()
        ps = C.pads()
        for i in range(frame):
            emu2.step(ps[i])
        return emu2.save()
    if not os.path.exists(ENTRY_STATE):
        ps = C.pads()
        for i in range(ENTRY):
            emu.step(ps[i])
        np.save(ENTRY_STATE, emu.save())
    emu.load(np.load(ENTRY_STATE))
    ps = C.pads()
    for i in range(ENTRY, frame):
        emu.step(ps[i])
    return emu.save()


def poke(st, addr, val):
    st = st.copy()
    st[RAM_OFF + addr] = val & 0xFF
    return st


def set_x24(st, x):
    st = poke(st, XSUB, x & 0xFF)
    st = poke(st, XPOS, (x >> 8) & 0xFF)
    return poke(st, PAGE, (x >> 16) & 0xFF)


def trial(emu, base, x=None, y=None, speed=0, frac=0, state=None, face=None,
          frames=1, pad=0):
    st = base
    if x is not None:
        st = set_x24(st, x)
    st = poke(st, SPEED, speed)
    st = poke(st, XFRAC, frac)
    if y is not None:
        st = poke(st, YPOS, y & 0xFF)
        st = poke(st, YHIGH, (y >> 8) & 0xFF)
    if state is not None:
        st = poke(st, STATE, state)
    if face is not None:
        st = poke(st, FACE, face)
    emu.load(st)
    for _ in range(frames):
        emu.step(pad)
    ram = emu.ram()
    return dict(ges=ram[GES], x24=x24(ram), y=(ram[YHIGH] << 8) | ram[YPOS],
                state=ram[STATE], face=ram[FACE], speed=ram[SPEED],
                collide=ram[0x0490], metatile=ram[0x00], metatile2=ram[0x01])


def check(emu):
    base = state_at(emu, R4_LAST)
    emu.load(base)
    ram = emu.ram()
    print('state at start of frame %d: x24=%d y=%d GES=%d state=%d face=%d $57=%d'
          % (R4_LAST, x24(ram), (ram[YHIGH] << 8) | ram[YPOS], ram[GES], ram[STATE],
             ram[FACE], ram[SPEED]))
    base_prev = state_at(emu, R4_LAST - 1)
    emu.load(base_prev)
    ps = C.pads()
    ram = emu.ram()
    print('state at start of frame %d: x24=%d y=%d GES=%d $57=%d'
          % (R4_LAST - 1, x24(ram), (ram[YHIGH] << 8) | ram[YPOS], ram[GES], ram[SPEED]))
    # replay the TAS frame, then a frozen (speed 0) frame at the same x24
    emu.load(base_prev)
    emu.step(ps[R4_LAST - 1])
    ram = emu.ram()
    print('TAS frame %d pad %02x -> x24=%d GES=%d'
          % (R4_LAST, int(ps[R4_LAST - 1]), x24(ram), ram[GES]))
    for x in (275152, 275536):
        d = trial(emu, base, x=x, pad=0x01, state=0, face=1)
        print('frozen-frame trial x24=%d (pad 01, state 0, face 1): GES=%d x24_out=%d y=%d '
              'state=%d metatiles %02x/%02x'
              % (x, d['ges'], d['x24'], d['y'], d['state'], d['metatile'], d['metatile2']))


def scan_x(emu, xlo, xhi, step, speed=0, state=None, face=None, y=None, pad=0x01):
    base = state_at(emu, R4_LAST)
    hits = []
    x = xlo
    while x <= xhi:
        d = trial(emu, base, x=x, speed=speed, state=state, face=face, y=y, pad=pad)
        if d['ges'] == 2:
            hits.append(x)
        x += step
    if not hits:
        print('scan-x %d..%d step %d (speed=%d state=%s face=%s y=%s pad=%02x): NO trigger'
              % (xlo, xhi, step, speed, state, face, y, pad))
        return None
    lo = max(hits[0] - step + 1, xlo)
    # refine to 1-unit resolution
    first = None
    for x in range(lo, hits[0] + 1):
        d = trial(emu, base, x=x, speed=speed, state=state, face=face, y=y, pad=pad)
        if d['ges'] == 2:
            first = x
            break
    print('scan-x %d..%d step %d (speed=%d state=%s face=%s y=%s pad=%02x): first trigger '
          'x24 = %s' % (xlo, xhi, step, speed, state, face, y, pad, first))
    print('   units past block column 67 (274432): %s  (= %s px)'
          % (None if first is None else first - 274432,
             None if first is None else (first - 274432) / 256.0))
    return first


def scan_y(emu, at, ylo=0, yhi=480, step=16, state=0, face=1, pad=0x01):
    base = state_at(emu, R4_LAST)
    print('scan-y at x24=%d (state=%s face=%s pad=%02x):' % (at, state, face, pad))
    for y in range(ylo, yhi + 1, step):
        d = trial(emu, base, x=at, y=y, state=state, face=face, pad=pad)
        print('   y=%3d -> GES=%d y_out=%3d state=%d metatiles %02x/%02x'
              % (y, d['ges'], d['y'], d['state'], d['metatile'], d['metatile2']))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--scan-x', action='store_true')
    ap.add_argument('--scan-y', action='store_true')
    ap.add_argument('--at', type=int, default=275152)
    ap.add_argument('--xlo', type=int, default=274432)
    ap.add_argument('--xhi', type=int, default=276224)
    ap.add_argument('--step', type=int, default=8)
    ap.add_argument('--speed', type=int, default=0)
    ap.add_argument('--state', type=int, default=None)
    ap.add_argument('--face', type=int, default=None)
    ap.add_argument('--y', type=int, default=None)
    ap.add_argument('--pad', type=int, default=0x01)
    a = ap.parse_args()
    emu = Emu()
    if a.check:
        check(emu)
    if a.scan_x:
        scan_x(emu, a.xlo, a.xhi, a.step, a.speed, a.state, a.face, a.y, a.pad)
    if a.scan_y:
        scan_y(emu, a.at, state=0 if a.state is None else a.state,
               face=1 if a.face is None else a.face, pad=a.pad)


if __name__ == '__main__':
    main()
