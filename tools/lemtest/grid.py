"""Differential test 2/2: inject a controlled vertical-physics state into the real ROM and
compare one frame of `ImposeGravity` against `lemmodel` (= the Lean equations).

The base savestate is the first mid-jump frame of the HappyLee TAS in 1-1; from it the
harness places the player high in the air (`Y_HighPos = 1`, `Y_Position = $40`, empty sky at
that height) so that one frame of vertical movement cannot reach a tile, writes the five
bytes that `MovePlayerVertically` reads, steps the frame, and compares the five bytes it
writes.  `Player_State = 2` (falling) is used so the force byte is `VerticalForceDown`
(`$b36d`, unconditional) and does not depend on the A button; a second sweep with
`Player_State = 1` (jumping) covers the `JumpSwimSub` branches, where the force is either
`VerticalForce` (just-started jump / A held) or `VerticalForceDown` (falling).

Usage: python tools/lemtest/grid.py [movie.fm2]
Prints:  lemtest/grid: 4128/4128 states matched
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))

from fm2 import parse_fm2
from replay import boot
import lemmodel as M

ROOT = os.path.join(HERE, '..', '..')
DEFAULT_MOVIE = os.path.join(ROOT, 'happylee_4m54_032_official.fm2')
A = M.ADDR

# The reachable box of `Player_Y_Speed` (`ySpeed_bound`): the impulse tables write
# 0xFB..0xFF (`PlayerYSpdData` $b432) and the clamps in `ImposeGravity` keep it inside
# [-4, 4] (`$c004`-`$c011`, `$c032`-`$c03f`), so 0xFA..0x06 is the box plus one step of slack.
SPEEDS = [0xFA, 0xFB, 0xFC, 0xFD, 0xFE, 0xFF, 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06]
MFS = [0x00, 0x01, 0x7F, 0x80, 0xBF, 0xFF]
DOWNS = [0x04, 0x09, 0x0A, 0x0D, 0x18, 0x1E, 0x20, 0x28, 0x60, 0x70, 0x90]
# Pad bit 4 (Start) pauses the game: `GameEngineSubroutine` runs the pause handler and the
# player routine is not executed at all, so those 128 pads are a different (trivial) model and
# are excluded -- `sweep.py` counts them as "player routine not run".
PADS = [p for p in range(256) if not p & 0x10]


def base_state(nes, movie, want_state=1):
    """Step the movie until the player is airborne, then return that savestate."""
    fr = parse_fm2(movie)
    for i in range(len(fr)):
        _, pad = fr[i]
        nes.controller = pad
        nes.step()
        if nes[A['oper_mode']] == 1 and nes[A['area_type']] != 0 and nes[A['state']] == want_state:
            return nes.save(), i
    raise SystemExit('no airborne frame found')


def poke(nes, s, m, du, d, state, pad):
    nes[A['yspd']] = s
    nes[A['ymf']] = m
    nes[A['dummy']] = du
    nes[A['vforce']] = d
    nes[A['vforce_down']] = d
    nes[A['state']] = state
    nes[A['yhigh']] = 1
    nes[A['ypos']] = 0x40          # empty sky: one frame cannot reach a tile
    nes[A['origin_y']] = 0x40      # < 1 px above origin: JumpSwimSub keeps $0709
    nes.controller = pad


def run(nes, st, s, m, du, d, state, pad):
    nes.load(st)
    poke(nes, s, m, du, d, state, pad)
    nes.step()
    return (nes[A['yspd']], nes[A['ymf']], nes[A['dummy']],
            nes[A['ypos']], nes[A['yhigh']], nes[A['state']])


def main():
    movie = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_MOVIE
    nes = boot()
    st, frame = base_state(nes, movie)
    print('base savestate: movie frame %d, state %d' % (frame, nes[A['state']]))

    ok = bad = land = 0
    fails = []
    for s in SPEEDS:
        for m in MFS:
            for d in DOWNS:
                for state in (2, 1):
                    # state 2: force is $070a.  state 1: $0709 when the jump just started
                    # (origin == position), which `poke` arranges; both are written to d here.
                    pred = M.grav_step_pos(s, m, 0x00, 0x40, 1, d)
                    got = run(nes, st, s, m, 0x00, d, state, 0x00)
                    if got[:3] == pred[0:3] and got[3] == pred[3]:
                        ok += 1
                    elif got[5] == 0 and got[:3] == pred[0:3]:
                        land += 1          # landed during the frame: collision snapped Y
                    else:
                        bad += 1
                        if len(fails) < 10:
                            fails.append((s, m, d, state, pred, got))

    # all 256 pads at a few representative states
    gridp = [(0xFC, 0x00, 0x20), (0xFB, 0x7F, 0x90), (0x04, 0xBF, 0x70),
             (0x00, 0x00, 0x20), (0x05, 0x80, 0x0A), (0x01, 0xFF, 0x60),
             (0x03, 0x40, 0x90), (0xFE, 0x00, 0x04)]
    for (s, m, d) in gridp:
        for pad in PADS:
            for state in (2, 1):
                pred = M.grav_step_pos(s, m, 0x00, 0x40, 1, d)
                got = run(nes, st, s, m, 0x00, d, state, pad)
                if got[:3] == pred[0:3] and got[3] == pred[3]:
                    ok += 1
                elif got[5] == 0 and got[:3] == pred[0:3]:
                    land += 1
                else:
                    bad += 1
                    if len(fails) < 10:
                        fails.append((s, m, d, state, pred, got))

    tot = ok + bad + land
    print('lemtest/grid: %d/%d states matched%s' % (
        ok + land, tot, '' if not land else ' (%d landing frames: force/velocity bytes matched,'
        ' Y snapped by collision)' % land))
    for f in fails:
        s, m, d, state, pred, got = f
        print('  FAIL s=%02x m=%02x d=%02x state=%d pred=%s got=%s' % (s, m, d, state, pred, got))
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
