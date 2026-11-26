"""Vertical (y) physics of the player, transcribed from the SMB disassembly.

Every site that can change `Player_Y_Position` ($0CE), from the ROM:

  * `$bfd7 ImposeGravity` (reached only through `$bf4d MovePlayerVertically`, which is
    tail-entered by `JumpSwimSub`/`FallingSub`/`LRAir`): the continuous mover.  Ground
    frames never reach it, because `OnGroundStateSub` ends in `rts`.
  * `$dd44 LandPlyr`: `lda #$f0; and Player_Y_Position; sta Player_Y_Position` -- snaps
    the low nybble to zero, then zeroes `Player_Y_Speed`/`Player_Y_MoveForce` and sets
    `Player_State = 0`.  This is the "land a few pixels short" snap.
  * `$b200 MovePlayerYAxis`: pipe entry only (`adc Player_Y_Position`), no pipes in the
    axe room.
  * `$b3e4 ClimbingSub`, `$b8ce/$b8d0/$b8d5/$b8d7` jumpspring animation,
    `$dc32 PositionPlayerOnVPlat` (moving platform), `$916d` level load: not reachable
    in the final room.

`ImposeGravity` as executed for the player (`x = 0`, `$00 = VerticalForce`,
`$02 = 4` max speed, `A = 0` so the upward-force branch is skipped):

    dummy += mf                     ; carry out feeds the position add
    y     = y + speed + carry
    mf    = mf + force              ; carry feeds the speed add
    speed = speed + carry
    if speed >= 4 and mf >= $80: speed = 4; mf = 0

so `mf` is the fractional part of the velocity and `dummy` the fractional part of the
position: a 16.8 pair, exactly parallel to `MoveObjectHorizontally` on the x axis.
"""

MAXV = 4

# `$b424` JumpMForceData, `$b42b` FallMForceData, `$b432` PlayerYSpdData,
# `$b439` InitMForceData; index chosen from `Player_XSpeedAbsolute` at `$b4bb`
# with thresholds 9, 16, 25, 28 (0-4), 5-6 for swimming.
JUMP_FORCE = [0x20, 0x20, 0x1E, 0x28, 0x28, 0x0D, 0x04]
FALL_FORCE = [0x70, 0x70, 0x60, 0x90, 0x90, 0x0A, 0x09]
JUMP_SPEED = [0xFC, 0xFC, 0xFC, 0xFB, 0xFB, 0xFE, 0xFF]
INIT_MFORCE = [0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x00]


def jump_index(xabs):
    """`$b4bb-$b4d1`: horizontal speed selects the jump arc."""
    i = 0
    for t in (0x09, 0x10, 0x19, 0x1C):
        if xabs >= t:
            i += 1
    return i


def s8(b):
    return b - 256 if b >= 128 else b


def vstep(y, yhi, speed, mf, dummy, force, maxv=MAXV):
    """One `ImposeGravity` frame for the player.  All registers are 8-bit."""
    t = dummy + mf
    carry = t >> 8
    dummy = t & 0xFF
    adv = s8(speed) + carry
    total = y + adv
    y2 = total & 0xFF
    yhi2 = (yhi + (total >> 8)) & 0xFF
    t2 = mf + force
    mf2 = t2 & 0xFF
    c2 = t2 >> 8
    sp2 = (speed + c2) & 0xFF
    if s8(sp2) >= maxv and mf2 >= 0x80:
        sp2, mf2 = maxv, 0
    return y2, yhi2, sp2, mf2, dummy


def land(y):
    """`LandPlyr`: snap the low nybble, the game's own floor alignment."""
    return y & 0xF0


def check(rows, verbose=True):
    """Validate `vstep`/`land` against a room trace (rows from `accel_abs.load_csv`)."""
    bad, n = [], 0
    for i, r in enumerate(rows[:-1]):
        nxt = rows[i + 1]
        y, yhi, sp, mf, dum, force = (r['ypos'], r['yhi'], r['vy'], r['ymf'],
                                      r['ydummy'], r['vf'])
        st = r['state']
        if st == 0:
            if nxt['state'] == 1:                        # jump frame: impulse + one move
                k = jump_index(r['xabs'])
                y2, _, sp2, mf2, dum2 = vstep(y, yhi, JUMP_SPEED[k], INIT_MFORCE[k],
                                              dum, JUMP_FORCE[k])
                pred = y2
                jk = k
            else:
                pred = land(y)                           # ground: only the snap
                jk = None
        else:
            y2, _, sp2, mf2, dum2 = vstep(y, yhi, sp, mf, dum, force)
            pred = land(y2) if nxt['state'] == 0 else y2
        n += 1
        if pred != nxt['ypos']:
            bad.append((r['frame'], st, nxt['state'], y, sp, mf, dum, force,
                        pred, nxt['ypos']))
    if verbose:
        print(f"vertical: {n - len(bad)}/{n} frames exact")
        if bad:
            print("frame  st->st  y   vy  mf  dum  vf  pred  actual")
            for b in bad[:40]:
                print("%6d %d->%d  %4d %3d %3d %3d %3d %5d %6d" % b)
    return bad


if __name__ == '__main__':
    from accel_abs import load_csv
    rows = load_csv()
    check(rows)
