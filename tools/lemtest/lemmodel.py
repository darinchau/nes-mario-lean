"""Python reimplementation of the Lean equations in `NesMario/Bounds/Jump.lean`.

Every function here is a byte-for-byte transcription of an extracted ROM routine; the
differential harness (`sweep.py`, `grid.py`) checks them against cynes running the real ROM.

Addresses (`.cache/smb.asm`, `decompiled.html`):

    Player_State          $001d   A_B_Buttons        $000a   Left_Right_Buttons $000c
    Player_Y_Speed        $009f   Player_Y_MoveForce $0433   Player_YMF_Dummy   $0416
    Player_Y_Position     $00ce   Player_Y_HighPos   $00b5
    VerticalForce         $0709   VerticalForceDown  $070a
"""

ADDR = {
    'state': 0x001d,
    'a_b': 0x000a,
    'l_r': 0x000c,
    'prev_a_b': 0x000d,
    'yspd': 0x009f,
    'ymf': 0x0433,
    'dummy': 0x0416,
    'ypos': 0x00ce,
    'yhigh': 0x00b5,
    'vforce': 0x0709,
    'vforce_down': 0x070a,
    'xspd_abs': 0x0700,
    'swim': 0x0704,
    'origin_y': 0x0708,
    'origin_yhigh': 0x0707,
    'diff_halt': 0x0706,
    'jump_timer': 0x0782,
    'oper_mode': 0x0770,
    'area_type': 0x074e,
    'x_speed': 0x0057,
    'x_mf': 0x0705,
    'xpos': 0x0086,
    'page': 0x006d,
    'collision': 0x0490,
    'max_left': 0x0450,
    'max_right': 0x0456,
    'frict_low': 0x0702,
    'frict_high': 0x0701,
    'chgsz': 0x070b,        # PlayerChangeSizeFlag: player movement is skipped
    'jsanim': 0x070e,       # JumpspringAnimCtrl: also skips MovePlayerVertically
}

# `$b424` JumpMForceData, `$b42b` FallMForceData, `$b432` PlayerYSpdData,
# `$b439` InitMForceData, `$b440` MaxLeftXSpdData, `$b443` MaxRightXSpdData,
# `$b447` FrictionData.  Index 5/6 are the swimming/whirlpool entries.
JUMP_M_FORCE = [0x20, 0x20, 0x1E, 0x28, 0x28, 0x0D, 0x04]
FALL_M_FORCE = [0x70, 0x70, 0x60, 0x90, 0x90, 0x0A, 0x09]
PLAYER_Y_SPD = [0xFC, 0xFC, 0xFC, 0xFB, 0xFB, 0xFE, 0xFF]
INIT_M_FORCE = [0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x00]
MAX_LEFT = [0xD8, 0xE8, 0xF0]
MAX_RIGHT = [0x28, 0x18, 0x10]
FRICTION = [0xE4, 0x98, 0xD0]


def sgn(b):
    """Signed value of a byte, as `Int` in the Lean file (`signed` in Physics.lean)."""
    return b - 256 if b >= 128 else b


def mv(s, m):
    """Vertical displacement of one frame, in 1/256 px: `256 * signed s + m`.

    This is the quantity `ymove` in the Lean file; the game stores it as
    `Y_Position += signed s + carry` with `carry` the carry out of `YMF_Dummy += M`
    (`$bfd8`-`$bff3`), so over the two bytes it is exactly `256*s + m - 256*[s >= 128]`.
    """
    return 256 * sgn(s) + m


def grav_step(s, m, du, d):
    """`ImposeGravity` for the player (`$bfd7`-`$c02b`), with the `$02` maximum = 4.

    Returns `(s', m', du')`: `Player_Y_Speed`, `Player_Y_MoveForce`, `Player_YMF_Dummy`.
    """
    du2 = (du + m) % 256                       # $bfd8-$bfdf
    m2 = (m + d) % 256                         # $bff5-$bffb
    c2 = (m + d) // 256                        # carry into the speed byte
    s2 = (s + c2) % 256                        # $bffe-$c002
    if 4 <= s2 <= 0x83 and m2 >= 0x80:         # $c004-$c015: cmp $02 (bmi on s2-4) / cmp #$80
        s2, m2 = 4, 0
    return s2, m2, du2


def grav_step_pos(s, m, du, pos, high, d):
    """Full byte-level result including the pixel/page bytes (`$bfeb`-`$bff3`)."""
    c1 = (du + m) // 256
    t = s + pos + c1
    pos2 = t % 256
    c2 = t // 256
    bump = 0 if s < 128 else 0xFF              # `$07` = $ff when rising
    high2 = (high + bump + c2) % 256
    s2, m2, du2 = grav_step(s, m, du, d)
    return s2, m2, du2, pos2, high2


def ypos24(high, pos, du):
    """`Y_HighPos : Y_Position : Dummy` as one 24-bit subpixel coordinate."""
    return high * 65536 + pos * 256 + du


def jump_table_index(xabs):
    """`$b4bb`-`$b4d1`: the index into the jump tables from `Player_XSpeedAbsolute`."""
    y = 0
    if xabs >= 0x09:
        y += 1
    if xabs >= 0x10:
        y += 1
    if xabs >= 0x19:
        y += 1
    if xabs >= 0x1C:
        y += 1
    return y


def impulse(y):
    """The `InitJS` state written at jump initiation (`$b4e4`-`$b4f9`)."""
    return PLAYER_Y_SPD[y], INIT_M_FORCE[y], JUMP_M_FORCE[y], FALL_M_FORCE[y]
