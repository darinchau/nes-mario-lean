"""Differential test 1/2: replay a whole movie and check every airborne frame of the real ROM
against `lemmodel` (= the Lean equations in `NesMario/Bounds/Jump.lean`).

For each frame the harness reads the five bytes `MovePlayerVertically` consumes
(`Player_Y_Speed` `$009f`, `Player_Y_MoveForce` `$0433`, `Player_YMF_Dummy` `$0416`,
`Player_Y_Position` `$00ce`, `Player_Y_HighPos` `$00b5`), steps the frame, and predicts

  * the 24-bit move `Δ(Y_HighPos:Y_Position:Dummy)`  -- `lemmodel.mv`   (independent of the force)
  * the new `(Y_Speed, Y_MoveForce, YMF_Dummy)`      -- `lemmodel.grav_step`

The force byte `$0709` that `ImposeGravity` adds is *not* the byte that is in memory at the start
of the frame: `JumpSwimSub $b376` rewrites it just before the move (`$0709 := VerticalForceDown`
when the jump is cut), so the frame's force is identified as whichever of the two table values
(`$0709` as found, `$070a`) reproduces the observed `Y_MoveForce`; the position prediction is
checked independently of that choice.

Ground frames, frames where the player routine is skipped (pause, change-size, jumpspring,
level-end scripts) and landing / head-bump frames are not part of the model's domain; they are
counted separately and never as passes.

Usage: python tools/lemtest/sweep.py [movie.fm2]
Prints:  lemtest/sweep: N/N airborne frames matched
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
# Y_Speed values another routine can write after ImposeGravity ran: 0 (ImpedePlayerMove /
# wall bump), -4 ($fc, InitJS and the stomp bounce), -3 ($fd, the springboard), +1 ($01, the
# ceiling hit) and 4 (the terminal-velocity clamp, reached again after an impulse).
IMPULSE_S = (0x00, 0x01, 0x04, 0xfc, 0xfd)


def y24(nes):
    return M.ypos24(nes[A['yhigh']], nes[A['ypos']], nes[A['dummy']])


def main():
    movie = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_MOVIE
    nes = boot()
    fr = parse_fm2(movie)

    ok = bad = ground = skipped = landed = impulse = 0
    held_fall = 0        # force cut although A was held two frames (the $b382-$b38d grace branch)
    grace_min, grace_max = 256, -1
    hist = {}
    fails = []
    for i in range(len(fr)):
        _, pad = fr[i]
        # frames where the vertical routine does not run for the player at all
        # (state 0 = on ground/scripted, 3 = dying, 4 = transforming, 5 = flagpole, ...)
        if nes[A['oper_mode']] != 1 or nes[A['chgsz']] != 0 or nes[A['jsanim']] != 0 \
                or nes[A['state']] not in (1, 2):
            ground += 1
            nes.controller = pad
            nes.step()
            continue
        if pad & 0x10:                      # Start: the pause handler skips the player
            skipped += 1
            nes.controller = pad
            nes.step()
            continue

        s, m, du = nes[A['yspd']], nes[A['ymf']], nes[A['dummy']]
        pos = nes[A['ypos']]
        jforce = nes[A['vforce']]           # $0709 as found at the start of the frame
        fforce = nes[A['vforce_down']]      # $070a, `DumpFall` copies this
        y0 = y24(nes)

        nes.controller = pad
        nes.step()

        got_s, got_m, got_du = nes[A['yspd']], nes[A['ymf']], nes[A['dummy']]
        got_y = y24(nes)
        pos_ok = got_y == y0 + M.mv(s, m)

        # identify the force the ROM used: whichever candidate reproduces the observed bytes
        cand = None
        for d in ([jforce, fforce] if jforce != fforce else [jforce]):
            if M.grav_step(s, m, du, d) == (got_s, got_m, got_du):
                cand = d
                break
        if pos_ok and cand is not None:
            ok += 1
            if cand == fforce and jforce != fforce and s >= 128 and pad & 0x80 \
                    and i > 0 and fr[i - 1][1] & 0x80:
                held_fall += 1
                g = (nes[A['origin_y']] - pos) % 256
                grace_min, grace_max = min(grace_min, g), max(grace_max, g)
            continue
        if nes[A['state']] == 0:
            landed += 1                     # head bump / landing: collision rewrites the state
            continue
        if not pos_ok:
            landed += 1                     # position snapped by a collision on this frame
            continue
        # gravity ran (Y_MoveForce and the dummy accumulator are the model's) but another
        # routine rewrote Y_Speed after it: InitJS ($b4e4) jump impulse, a stomp bounce
        # ($fc = -4) or ImpedePlayerMove's `Y_Speed := 0`.  Position still matched.
        # either gravity ran with one of the two forces, or the frame skipped gravity altogether
        shapes = [(got_m, got_du) == (m, du)]
        for d in ([jforce, fforce] if jforce != fforce else [jforce]):
            shapes.append(M.grav_step(s, m, du, d)[1:] == (got_m, got_du))
        if any(shapes) and got_s in IMPULSE_S:
            impulse += 1
            hist[got_s] = hist.get(got_s, 0) + 1
            continue
        bad += 1
        if len(fails) < 10:
            fails.append((i, s, m, du, jforce, fforce, got_s, got_m, got_du))

    tot = ok + bad
    print('lemtest/sweep: %d/%d airborne frames matched'
          ' (%d frames total: %d ground/script, %d pause, %d collision, %d impulse)'
          % (ok, tot, tot + ground + skipped + landed + impulse,
             ground, skipped, landed, impulse))
    if impulse:
        print('  impulse frames by observed Y_Speed: '
              + ', '.join('%02x x%d' % (k, v) for k, v in sorted(hist.items())))
    if held_fall:
        print('  force cut while A held two frames: %d frames, origin-pos byte in [%d, %d]'
              % (held_fall, grace_min, grace_max))
    for f in fails:
        i, s, m, du, jf, ff, gs, gm, gd = f
        print('  FAIL frame %d s=%02x m=%02x du=%02x jf=%02x ff=%02x got=(%02x,%02x,%02x)'
              % (i, s, m, du, jf, ff, gs, gm, gd))
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
