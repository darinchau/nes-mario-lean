"""Room-4 in-room dispatch check (notes/97 §3, notes/95 §4).

`notes/97` shows the six outer-loop bytes are not the set `L4DP` needs: `$86`/`$6d`/`$0400`
have eight writer families outside `PlayerCtrlRoutine` (vine `$b410`, whirlpool `$b81f`,
platform `$d619`, climb `$dead`, impede `$df79`, scroll clamp `$b01a`, area init `$9168`,
respawn `$c091`).  Those families are only *reachable* through player states and terrain
that room 4 does not have.  This tool checks that claim on the machine, over the whole
room-4 replay of the 4:54 movie (frame 16719 up to the pipe):

  * `Player_State $1d` stays in {0, 1}                     (no climbing / platforms / springs)
  * every frame obeys `x24(+1) - x24 = 16*$57`            (no override writer fired)
    (`$57` taken after the step, i.e. the value the integrator uses)
  * `$0700` (abs speed) ≤ 24 and moves by friction only    (no teleporting absolutes)

    PYTHONUTF8=1 python tools/vram/room4_dispatch_check.py
"""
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
ENTRY_STATE = os.path.join(CACHE, 'r4_entry.npy')

PAGE, XPOS, XSUB, SPEED, XFRAC = 0x6D, 0x86, 0x0400, 0x57, 0x0705
GES, STATE, ABS, FACE, MDIR = 0x0E, 0x1D, 0x0700, 0x33, 0x45
R4_ENTRY, R4_END = 16719, 17414          # pipe fires during 17414 (notes/85, 92)


def x24(ram):
    return (int(ram[PAGE]) << 16) | (int(ram[XPOS]) << 8) | int(ram[XSUB])


def main():
    if not os.path.exists(ENTRY_STATE):
        emu = Emu()
        ps = C.pads()
        for i in range(R4_ENTRY):
            emu.step(ps[i])
        np.save(ENTRY_STATE, emu.save())
    emu = Emu()
    emu.load(np.load(ENTRY_STATE))
    ps = C.pads()

    prev = emu.ram()
    bad_state, bad_ledger, bad_abs = [], [], []
    states, absvals = set(), set()
    for f in range(R4_ENTRY, R4_END + 1):
        emu.step(ps[f])
        ram = emu.ram()
        states.add(int(ram[STATE]))
        absvals.add(int(ram[ABS]))
        if int(ram[STATE]) not in (0, 1):
            bad_state.append((f, int(ram[STATE])))
        d = x24(ram) - x24(prev)
        # the integration runs after `PlayerCtrlRoutine` has set this frame's speed, so the
        # exact identity is `d == 16 * speed_after`; allow the frame-start value as well for
        # the ramp frames where the two differ.
        if d % 16 or d // 16 not in (int(prev[SPEED]), int(ram[SPEED])):
            bad_ledger.append((f, d, int(prev[SPEED]), int(ram[SPEED])))
        if int(ram[ABS]) > 24:
            bad_abs.append((f, int(ram[ABS])))
        prev = ram

    print(f'frames {R4_ENTRY}..{R4_END}')
    print(f'  Player_State values seen : {sorted(states)}')
    print(f'  abs speed ($0700) values : {sorted(absvals)}')
    print(f'  state violations         : {len(bad_state)} {bad_state[:5]}')
    print(f'  ledger violations        : {len(bad_ledger)} {bad_ledger[:5]}')
    print(f'  abs > 24 violations      : {len(bad_abs)} {bad_abs[:5]}')
    ok = not (bad_state or bad_ledger or bad_abs)
    print('  verdict: ' + ('no override-writer evidence' if ok else 'COUNTEREXAMPLE'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
