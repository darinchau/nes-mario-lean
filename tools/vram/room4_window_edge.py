"""Window-edge test for the room-4 entry position (notes/98).

`Room4EntryState.needFrom` says the room demands

    U(X0) = ceil((275200 - X0) / 16)   units of `$57`

and that 695 frames can carry at most `341 + 665*24 = 16301` units.  So the window edges are
*arithmetic* predictions about the machine:

  X0 = 14384  ->  U = 16301  ->  the movie's own pads should fire on frame 695 (the bound is tight)
  X0 = 14383  ->  U = 16302  ->  the same pads must NOT fire on 695 (one subpixel short)

This replays the 4:54 movie's pads from the room-4 entry state with `x24` poked to `X0` (the
fraction byte `$0400` carries the offset) and reports the first frame on which
`GameEngineSubroutine` leaves 8 for 7/2 (pipe).

MEASURED CAVEAT (notes/98): the movie's pads do **not** transfer to a shifted entry.  With
`X0 = 14384` the run tracks the movie exactly (same `$57` every frame, `x24` offset by 48) until
frame 16805, where the horizontal collision freezes `x24 = 41472` and `$57` drops to 0: the entry
shift moves the whole trajectory three block columns right in screen-relative coordinates, so the
route wall-stops.  The window edges of `Room4EntryState` are therefore statements about the *upper
bound*, not replay properties; only the frozen single-frame kill-poke (`room4_exit.py`) tests the
threshold itself.

    PYTHONUTF8=1 python tools/vram/room4_window_edge.py
    PYTHONUTF8=1 python tools/vram/room4_window_edge.py --x0 14383 --x0 14384 14336 --frames 695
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
GES, STATE, FACE = 0x0E, 0x1D, 0x33

ENTRY = 16719
THRESHOLD = 275200


def x24(ram):
    return (int(ram[PAGE]) << 16) | (int(ram[XPOS]) << 8) | int(ram[XSUB])


def poke(st, addr, val):
    st = st.copy()
    st[RAM_OFF + addr] = val & 0xFF
    return st


def set_x24(st, x):
    st = poke(st, XSUB, x & 0xFF)
    st = poke(st, XPOS, (x >> 8) & 0xFF)
    return poke(st, PAGE, (x >> 16) & 0xFF)


def entry_state():
    if not os.path.exists(ENTRY_STATE):
        emu = Emu()
        ps = C.pads()
        for i in range(ENTRY):
            emu.step(ps[i])
        np.save(ENTRY_STATE, emu.save())
    return np.load(ENTRY_STATE)


def run(x0, frames):
    """Replay the movie's pads for `frames` frames from the entry with x24 = x0."""
    base = entry_state()
    emu = Emu()
    emu.load(set_x24(base, x0))
    ps = C.pads()
    fired_at, xs = None, []
    for k in range(frames):
        emu.step(ps[ENTRY + k])
        ram = emu.ram()
        xs.append(x24(ram))
        if fired_at is None and int(ram[GES]) in (7, 2):
            fired_at = k + 1        # elapsed frames of room 4, 1-based
    return fired_at, xs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--x0', type=int, nargs='+', default=[14385, 14384, 14383, 14336])
    ap.add_argument('--frames', type=int, default=700)
    args = ap.parse_args()

    print(f"{'X0':>7} {'U(X0)':>6}  {'elapsed':>8} {'final x24':>10}  verdict")
    for x0 in args.x0:
        fired, xs = run(x0, args.frames)
        u = (THRESHOLD - x0 + 15) // 16
        elapsed = '' if fired is None else fired
        v = 'FIRES at/after 696' if fired and elapsed >= 696 else (
            'fires at ' + str(elapsed) if fired else 'no fire')
        print(f'{x0:>7} {u:>6}  {str(elapsed):>8} {xs[-1]:>10}  {v}')


if __name__ == '__main__':
    main()
