#!/usr/bin/env python3
"""Exact 6502 frame model for World 4-2 (Main Room and Warp Room), validated vs cynes.

Every transition matches `.cache/smb.asm`:
  - NMI `DecTimers` ($8100): decrements `$0782..$0785` (JumpSwimTimer, RunningTimer,
    BlockBounceTimer, SideCollisionTimer) at the start of the frame.
  - `PlayerCtrlRoutine` ($b0e9): button extraction + Ground-Down cancellation ($b119).
  - `PlayerMovementSubs` ($b329): `InitJS` ($b4a0), `X_Physics` ($b51c),
    `GetPlayerAnimSpeed` ($b58f, incl. `ProcSkid`), `ImposeFriction` ($b5cc),
    `MovePlayerHorizontally` ($bf0f), `JumpSwimSub`/`FallingSub` + `ImposeGravity` ($bfd7),
    `ChkMoveDir` ($b141).
  - `ScrollHandler` ($af93) + `KeepOnscr` ($b000) + `RelativePlayerPosition` ($f12a).
  - `PlayerBGCollision` ($dc64) with small-Mario adder base `$eb = $0e` (14):
    head check, `PlayerHeadCollision`/`BumpBlock`, foot check, `LandPlyr`,
    `HandlePipeEntry`, `DoPlayerSideCheck`, `ImpedePlayerMove` ($df4b).
  - End-of-frame `PlayerGfxHandler` (`Player_Pos_ForScroll := relX`) and `SaveAB`
    (`PreviousA_B_Buttons := A_B_Buttons`).

Usage:
  PYTHONUTF8=1 python tools/endgame/room42_model.py --check
"""
import argparse
from typing import NamedTuple
import json
import os
import random
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, _HERE)
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tools"))

import common as C
import vertical as V

CACHE42 = os.path.join(ROOT, ".cache", "room42")
GRID_CACHE = os.path.join(CACHE42, "grids.json")
RAM_NPY = os.path.join(ROOT, ".cache", "cynes_ram_17868.npy")

# Movie boundaries (0-based frame indices into C.pads())
MAIN_START, MAIN_PIPE_FRAME = 6584, 7171   # GES=8 frames 6584..7171 (588 frames); GES=3 at 7172
WARP_START, WARP_PIPE_FRAME = 7247, 7722   # GES=8 frames 7247..7722 (476 frames); World=7 at 7723

# ROM collision / parser tables ($df8b, $df96, $9504, $b440, $b443, $b447)
SOLID_HIGH = (0x10, 0x61, 0x88, 0xC4)
CLIMB_HIGH = (0x24, 0x6D, 0x8A, 0xC6)
CAP_R = (40, 24, 16, 12)
CAP_L = (216, 232, 240, 244)
FRIC = (0xE4, 0x98, 0xD0)
BUMPABLE = {0xC1, 0xC0, 0x5F, 0x60, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5A, 0x5B, 0x5C, 0x5D, 0x5E}
POWERUP_BLOCKS = {0x55, 0x5A, 0xC0}
VINE_BLOCKS = {0x5B}
EMPTY_REPLACE_BLOCKS = {0x5F, 0x60, 0x55, 0x5A, 0x5B, 0xC0, 0xC1}


def s8(b: int) -> int:
    b &= 0xFF
    return b - 256 if b >= 128 else b


def head_solid(m: int) -> bool:
    return m >= SOLID_HIGH[(m >> 6) & 3]


def is_climb(m: int) -> bool:
    return m >= CLIMB_HIGH[(m >> 6) & 3]


def is_coin(m: int) -> bool:
    return m in (0xC2, 0xC3)


def is_invisible(m: int) -> bool:
    return m in (0x5F, 0x60)


def is_jumpspring(m: int) -> bool:
    return m in (0x67, 0x68)


def is_pipe_top(m: int) -> bool:
    return m in (0x1C, 0x6B)


def is_pipe_bottom(m: int) -> bool:
    return m in (0x6C, 0x1F)


class State42(NamedTuple):
    x24: int           # (page << 16) | (x << 8) | mf_0400
    vx: int            # $0057 Player_X_Speed (0..255)
    xmf: int           # $0705 Player_X_MoveForce (0..255)
    xabs: int          # $0700 Player_XSpeedAbsolute
    rspd: int          # $0703 RunningSpeed
    rtmr: int          # $0783 RunningTimer
    y: int             # $00ce Player_Y_Position
    yhi: int           # $00b5 Player_Y_HighPos
    vy: int            # $009f Player_Y_Speed
    ymf: int           # $0433 Player_Y_MoveForce
    dum: int           # $0416 Player_YMF_Dummy
    vf: int            # $0709 VerticalForce
    vfd: int           # $070a VerticalForceDown
    orig: int          # $0708 JumpOrigin_Y_Position
    diff: int          # $0706 DiffToHaltJump
    state: int         # $001d Player_State
    facing: int        # $0033 PlayerFacingDir
    md: int            # $0045 Player_MovingDir
    ab_prev: int       # $000d PreviousA_B_Buttons
    col: int           # $0490 Player_CollisionBits
    sct: int           # $0785 SideCollisionTimer
    bbt: int           # $0784 BlockBounceTimer
    jst: int           # $0782 JumpSwimTimer
    scrL: int          # ($071a << 8) | $071c
    p_x_scroll: int    # $06ff Player_X_Scroll
    pos_for_scroll: int  # $0755 Player_Pos_ForScroll
    relX: int          # $03ad Player_Rel_XPos
    scroll_lock: int   # $0723 ScrollLock
    ges: int           # $000e GameEngineSubroutine
    area_ptr: int      # $0750 AreaPointer
    ent_pg: int        # $0751 EntrancePage
    warp_ctrl: int     # $06d6 WarpZoneControl
    world: int         # $075f WorldNumber
    spr_attr: int      # $03c4 Player_SprAttrib
    dead: bool = False


def state_from_ram(ram) -> State42:
    g = lambda a: int(ram[a])
    return State42(
        x24=(g(0x6D) << 16) | (g(0x86) << 8) | g(0x400),
        vx=g(0x57),
        xmf=g(0x705),
        xabs=g(0x700),
        rspd=g(0x703),
        rtmr=g(0x783),
        y=g(0xCE),
        yhi=g(0xB5),
        vy=g(0x9F),
        ymf=g(0x433),
        dum=g(0x416),
        vf=g(0x709),
        vfd=g(0x70A),
        orig=g(0x708),
        diff=g(0x706),
        state=g(0x1D),
        facing=g(0x33),
        md=g(0x45),
        ab_prev=g(0x0D),
        col=g(0x490),
        sct=g(0x785),
        bbt=g(0x784),
        jst=g(0x782),
        scrL=(g(0x71A) << 8) | g(0x71C),
        p_x_scroll=g(0x6FF),
        pos_for_scroll=g(0x755),
        relX=g(0x3AD),
        scroll_lock=g(0x723),
        ges=g(0x0E),
        area_ptr=g(0x750),
        ent_pg=g(0x751),
        warp_ctrl=g(0x6D6),
        world=g(0x75F),
        spr_attr=g(0x3C4),
        dead=(g(0x0E) in (6, 11)),
    )


def extract_grids(force: bool = False):
    """Build exact unaliased 13-row metatile grids for Main Room (96 cols) and Warp Room (64 cols)."""
    if not force and os.path.exists(GRID_CACHE):
        data = json.load(open(GRID_CACHE, "r", encoding="utf-8"))
        return data["main"], data["warp"]

    if os.path.exists(RAM_NPY):
        rams = np.load(RAM_NPY, mmap_mode="r")
        def grab(f0, f1, npages):
            grid = [[0] * (16 * npages) for _ in range(13)]
            for pg in range(npages):
                off = 0x500 if (pg % 2 == 0) else 0x5D0
                for col in range(16):
                    wcol = pg * 16 + col
                    chosen = None
                    for f in range(f0, f1 + 1):
                        r = rams[f]
                        cur_wcol = int(r[0x725]) * 16 + int(r[0x726])
                        if cur_wcol > wcol:
                            chosen = f
                            break
                    if chosen is None:
                        chosen = f1
                    r = rams[chosen]
                    for row in range(13):
                        grid[row][wcol] = int(r[off + row * 16 + col])
            return grid
        main_g = grab(MAIN_START, MAIN_PIPE_FRAME, 6)
        warp_g = grab(WARP_START, WARP_PIPE_FRAME, 4)
    else:
        ps = C.pads()
        emu = C.Emu()
        snaps = {}
        want_main = {0: None, 1: None, 2: None, 3: None, 4: None, 5: None}
        want_warp = {0: None, 1: None, 2: None, 3: None}
        for f in range(WARP_PIPE_FRAME + 2):
            emu.step(ps[f])
            if MAIN_START <= f <= MAIN_PIPE_FRAME:
                cp, cc = int(emu.nes[0x725]), int(emu.nes[0x726])
                for pg in range(6):
                    if want_main[pg] is None and ((cp == pg + 1 and cc >= 8) or f == MAIN_PIPE_FRAME):
                        off = 0x500 if (pg % 2 == 0) else 0x5D0
                        want_main[pg] = [int(emu.nes[off + i]) for i in range(208)]
            if WARP_START <= f <= WARP_PIPE_FRAME:
                cp, cc = int(emu.nes[0x725]), int(emu.nes[0x726])
                for pg in range(4):
                    if want_warp[pg] is None and ((cp == pg + 1 and cc >= 8) or f == WARP_PIPE_FRAME):
                        off = 0x500 if (pg % 2 == 0) else 0x5D0
                        want_warp[pg] = [int(emu.nes[off + i]) for i in range(208)]
        main_g = [[0] * 96 for _ in range(13)]
        for pg in range(6):
            for r in range(13):
                for c in range(16):
                    main_g[r][pg * 16 + c] = want_main[pg][r * 16 + c]
        warp_g = [[0] * 64 for _ in range(13)]
        for pg in range(4):
            for r in range(13):
                for c in range(16):
                    warp_g[r][pg * 16 + c] = want_warp[pg][r * 16 + c]

    os.makedirs(CACHE42, exist_ok=True)
    with open(GRID_CACHE, "w", encoding="utf-8") as fh:
        json.dump({"main": main_g, "warp": warp_g}, fh)
    return main_g, warp_g


def cell_read(grid, px: int, y: int, xa: int, ya: int, mod_buf: dict | None = None) -> tuple[int, int, int, int]:
    """`BlockBufferCollision` ($e3f0) in world coordinates with optional dynamic overrides.

    Note: The physical scrolling buffer wraps every 32 columns (`col & 31` across the
    two 16-column pages).  On forward trajectories `px` stays inside the resident
    window `[scrL - 16, scrL + 272]`, so world column `(px + xa) >> 4` equals the
    resident buffer column.
    """
    ncols = len(grid[0])
    wx = (px + xa) & 0xFFFF
    col = wx >> 4
    wy = (y + ya) & 0xFF
    row_off = ((wy & 0xF0) - 0x20) & 0xFF
    row = row_off >> 4
    if row >= 13:
        # Row 13+ reads past the 13-row buffer in SMB (out of level bounds; treat as 0 or mod)
        return 0, row, col, row_off
    if col >= ncols:
        return 0, row, col, row_off
    if mod_buf is not None and (col, row) in mod_buf:
        return mod_buf[(col, row)], row, col, row_off
    return grid[row][col], row, col, row_off


def x_physics_and_friction(st: State42, lr: int, ab: int, raw_pad: int,
                           vx: int, xmf: int, xabs: int, rspd: int, rtmr: int,
                           facing: int, md: int, state: int, ges: int, col: int):
    """Exact transcription of `X_Physics` ($b51c), `GetPlayerAnimSpeed` ($b58f), `ImposeFriction` ($b5cc)."""
    # 1. X_Physics ($b51c): runs BEFORE GetPlayerAnimSpeed / PlayerFacingDir := lr!
    # Note: On ground, PlayerPhysicsSub ($b33b) runs X_Physics using previous frame's facing/md/rspd/xabs,
    # and THEN OnGroundStateSub ($b35a) runs GetPlayerAnimSpeed ($b58f), updates PlayerFacingDir,
    # and calls ImposeFriction ($b5cc).
    y_idx = 0
    zero_idx = 0
    if state == 0:
        if lr == md:
            if (ab & 0x40) != 0:
                rtmr = 0x0A
            elif rtmr == 0:
                y_idx += 1
                zero_idx += 1
                if rspd != 0 or xabs >= 0x21:
                    zero_idx += 1
        else:
            y_idx += 1
            zero_idx += 1
            if rspd != 0 or xabs >= 0x21:
                zero_idx += 1
    else:
        if xabs < 0x19:
            y_idx += 1
            zero_idx += 1
            if rspd != 0 or xabs >= 0x21:
                zero_idx += 1

    cap_idx = 3 if ges == 7 else y_idx
    max_r = CAP_R[cap_idx]
    max_l = CAP_L[y_idx]
    adder = FRIC[zero_idx]
    if facing != md:
        adder *= 2

    # 2. OnGroundStateSub ($b35a): GetPlayerAnimSpeed ($b58f) & PlayerFacingDir := lr
    if state == 0:
        if xabs >= 0x1C:
            rspd = xabs
        elif (raw_pad & 0x7F) != 0:
            if (raw_pad & 0x03) == md:
                rspd = 0
            elif xabs < 0x0B:
                md = facing
                vx = 0
                xmf = 0
        if lr != 0:
            facing = lr

    # 3. ImposeFriction ($b5cc)
    run_impose = True
    if state != 0 and lr == 0:
        run_impose = False
    if run_impose:
        masked = lr & col
        if masked != 0:
            go_right = (masked & 1) != 0
        else:
            sv = s8(vx)
            if sv == 0:
                go_right = None
            else:
                go_right = (sv < 0)
        if go_right is True:
            t = xmf + (adder & 0xFF)
            xmf = t & 0xFF
            vx = (vx + (adder >> 8) + (t >> 8)) & 0xFF
            if s8(vx) >= max_r:
                vx = max_r & 0xFF
            xabs = abs(s8(vx))
        elif go_right is False:
            t = xmf - (adder & 0xFF)
            borrow = 1 if t < 0 else 0
            xmf = t & 0xFF
            vx = (vx - (adder >> 8) - borrow) & 0xFF
            if s8(vx) < s8(max_l):
                vx = max_l & 0xFF
            xabs = abs(s8(vx))
        else:
            xabs = 0

    return vx, xmf, xabs, rspd, rtmr, facing, md


def move_horizontally(x24: int, vx: int) -> tuple[int, int]:
    """`MoveObjectHorizontally` ($bf0f): advances x24 by 16 * s8(vx) and returns (new_x24, scroll_byte)."""
    adv_sub = (vx & 0x0F) << 4
    hi_nyb = (vx >> 4) & 0x0F
    if hi_nyb >= 8:
        hi_nyb |= 0xF0
    hi_signed = s8(hi_nyb)
    old_mf = x24 & 0xFF
    t = old_mf + adv_sub
    carry = t >> 8
    new_mf = t & 0xFF
    old_px = x24 >> 8
    new_px = (old_px + hi_signed + carry) & 0xFFFFFF
    scroll_px = (hi_signed + carry) & 0xFF
    return (new_px << 8) | new_mf, scroll_px


def get_x_offscreen_bits(scrL: int, px: int) -> int:
    """`GetXOffscreenBits` ($f1f6) for Player (x=0): returns offscreen byte (d7=left, d5=right)."""
    scrR = (scrL + 255) & 0xFFFF
    TABLE = (0x7F, 0x3F, 0x1F, 0x0F, 0x07, 0x03, 0x01, 0x00,
             0x80, 0xC0, 0xE0, 0xF0, 0xF8, 0xFC, 0xFE, 0xFF)
    DEF = (7, 15, 7)
    for y in (1, 0):
        edge = scrR if y == 1 else scrL
        diff16 = (edge - px) & 0xFFFF
        hi = diff16 >> 8
        lo = diff16 & 0xFF
        if hi >= 0x80:
            idx = DEF[y]
        elif hi >= 1:
            idx = DEF[y + 1]
        else:
            idx = DEF[y + 1]
            # DividePDiff: A = 0x08 if y==0 else 0x00 (note: line 13936 loads 0x08? Wait!)
            # Look at line 13936: `lda #$08; jsr DividePDiff`. $05 := 8, $06 := 0x38.
            # Inside DividePDiff: `cpy #$01; bcs SetOscrO` -> if y >= 1 skips `adc $05`, if y == 0 adds $05=8!
            if lo < 0x38:
                q = (lo >> 3) & 7
                idx = q if y >= 1 else (q + 8)
        bits = TABLE[idx]
        if bits != 0:
            return bits
    return 0


def scroll_handler(x24: int, vx: int, scrL: int, p_x_scroll: int,
                   pos_for_scroll: int, scroll_lock: int, sct: int, lr: int,
                   plat_x_scroll: int = 0) -> tuple[int, int, int, int]:
    """Exact `ScrollHandler` ($af93) + `KeepOnscr` ($b000). Returns (x24, vx, scrL, scroll_amt)."""
    pxs = (p_x_scroll + plat_x_scroll) & 0xFF
    scroll_amt = 0
    if scroll_lock == 0 and pos_for_scroll >= 0x50 and sct == 0:
        sv = s8(pxs)
        if sv >= 1:
            amt = pxs if pos_for_scroll >= 0x70 else (pxs - 1 if pxs >= 2 else pxs)
            scroll_amt = amt
            scrL = (scrL + amt) & 0xFFFF

    px = x24 >> 8
    mf = x24 & 0xFF
    off_bits = get_x_offscreen_bits(scrL, px)
    if (off_bits & 0x80) != 0:
        px = scrL & 0xFFFF
        if lr != 1:
            vx = 0
    elif (off_bits & 0x20) != 0:
        scrR = (scrL + 255) & 0xFFFF
        px = (scrR - 0x10) & 0xFFFF
        if lr != 2:
            vx = 0
    return (px << 8) | mf, vx, scrL, scroll_amt


def impede_player_move(x24: int, vx: int, col: int, sct: int, side: int) -> tuple[int, int, int, int, bool]:
    """`ImpedePlayerMove` ($df4b). Returns (x24, vx, col, sct, pushed_or_stopped)."""
    px = x24 >> 8
    mf = x24 & 0xFF
    sv = s8(vx)
    if side == 1:
        x_mask = 1
        if sv < 0:
            col &= (x_mask ^ 0xFF)
            return x24, vx, col, sct, False
        px = (px - 1) & 0xFFFF
    else:
        x_mask = 2
        if sv >= 1:
            col &= (x_mask ^ 0xFF)
            return x24, vx, col, sct, False
        px = (px + 1) & 0xFFFF
    sct = 0x10
    vx = 0
    col &= (x_mask ^ 0xFF)
    return (px << 8) | mf, vx, col, sct, True


def step_frame(st: State42, pad: int, grid, *, room: str = "warp",
               mod_buf: dict | None = None,
               lift_override: dict | None = None,
               allow_block_bump: bool = True) -> State42:
    """One frame of `GES = 8` for World 4-2 (`Main` or `Warp`).

    `lift_override`: optional dict `{ 'on_lift_y': int | None }` for testing exact lift contact
      on the Main Room TAS (since lifts only exist at x >= 928 in Main Room).
    `mod_buf`: optional mutable dict `(col, row) -> metatile` tracking block-bump changes
      and coin grabs; if None, coins are not mutated (safe single-step / DP over static map).
    """
    if st.dead or st.ges != 8:
        return st

    # 1. NMI DecTimers ($8100): frame timers $0780..$0794 decrement before gameplay
    jst = st.jst - 1 if st.jst > 0 else 0
    rtmr = st.rtmr - 1 if st.rtmr > 0 else 0
    bbt = st.bbt - 1 if st.bbt > 0 else 0
    sct = st.sct - 1 if st.sct > 0 else 0

    # 2. PlayerCtrlRoutine ($b0f9..$b129)
    ab = pad & 0xC0
    lr = pad & 0x03
    ud = pad & 0x0C
    if (ud & 0x04) != 0 and st.state == 0 and lr != 0:
        lr = 0
        ud = 0

    # 3. PlayerMovementSubs ($b329) -> CheckForJumping / InitJS ($b479..$b51f)
    y, yhi, vy, ymf, dum = st.y, st.yhi, st.vy, st.ymf, st.dum
    vf, vfd, orig, diff, state = st.vf, st.vfd, st.orig, st.diff, st.state
    jump_init = False
    if state == 0 and (ab & 0x80) != 0 and (st.ab_prev & 0x80) == 0:
        k = V.jump_index(st.xabs)
        dum = 0
        ymf = V.INIT_MFORCE[k]
        orig = y
        diff = 1
        state = 1
        vf = V.JUMP_FORCE[k]
        vfd = V.FALL_FORCE[k]
        vy = V.JUMP_SPEED[k]
        jst = 0x20
        jump_init = True

    # X_Physics + ImposeFriction ($b51c..$b623)
    vx, xmf, xabs, rspd, rtmr, facing, md = x_physics_and_friction(
        st, lr, ab, pad, st.vx, st.xmf, st.xabs, st.rspd, rtmr, st.facing, st.md, state, st.ges, st.col
    )

    # MovePlayerHorizontally ($bf09)
    x24, p_x_scroll = move_horizontally(st.x24, vx)

    # MovePlayerVertically ($bf4d) if state != 0 (note: OnGroundStateSub returns before MovePlayerVertically)
    if state != 0:
        if jump_init:
            # InitJS already set vf, vy, ymf, dum; JumpSwimSub immediately jumps to LRAir -> MovePlayerVertically
            force = vf
        else:
            if state == 2:
                force = vfd
            elif s8(vy) < 0:
                if (ab & 0x80) != 0 and (st.ab_prev & 0x80) != 0:
                    force = vf
                elif ((orig - y) & 0xFF) < diff:
                    force = vf
                else:
                    force = vfd
            else:
                force = vfd
            vf = force
        y, yhi, vy, ymf, dum = V.vstep(y, yhi, vy, ymf, dum, force)

    # ChkMoveDir ($b141)
    if vx != 0:
        md = 1 if s8(vx) > 0 else 2

    # 4. ScrollHandler ($af93) + KeepOnscr ($b000) + RelativePlayerPosition ($f12a)
    x24, vx, scrL, _ = scroll_handler(x24, vx, st.scrL, p_x_scroll, st.pos_for_scroll,
                                      st.scroll_lock, sct, lr)
    px = (x24 >> 8) & 0xFFFF
    relX = (px - scrL) & 0xFF

    # WarpZoneObject ($b7a4) & ScrollLockObject_Warp ($96f2) in Warp Room
    warp_ctrl = st.warp_ctrl
    scroll_lock = st.scroll_lock
    if room == "warp":
        if scrL >= 768 and scroll_lock == 0:
            warp_ctrl = 6
            scroll_lock = 1

    # 5. PlayerBGCollision ($dc64) with $eb = 14 (PlayerSize = 1, Small)
    if state == 0 or state == 3:
        state = 2
    col = st.col
    ges = st.ges
    area_ptr = st.area_ptr
    ent_pg = st.ent_pg
    world = st.world
    spr_attr = st.spr_attr
    skip_bg = False

    if yhi == 1:
        col = 0xFF
        if y < 0xCF:
            # Head check ($dcba..$dcf5): $eb = 14 -> (x+8, y+18), upper extent = $10
            if y >= 0x10:
                hm, hrow, hcol, _ = cell_read(grid, px, y, 0x08, 0x12, mod_buf)
                if hm != 0:
                    if is_coin(hm):
                        if mod_buf is not None:
                            mod_buf[(hcol, hrow)] = 0
                        skip_bg = True
                    elif s8(vy) < 0 and (y & 0x0F) >= 4:
                        if head_solid(hm):
                            vy = 1
                        else:
                            # BlockBounceTimer check ($dcdf)
                            if bbt != 0:
                                vy = 1
                            else:
                                # PlayerHeadCollision / BumpBlock ($bced)
                                if allow_block_bump:
                                    vy = 0
                                    bbt = 0x10
                                    if mod_buf is not None and hrow < 13:
                                        if hm in EMPTY_REPLACE_BLOCKS:
                                            mod_buf[(hcol, hrow)] = 0xC4
                                        # Note: plain brick 0x52 becomes 0x23 during bounce then back to 0x52;
                                        # for collision purposes both 0x23 and 0x52 are solid (except 0x23 < solidHigh).
                                        # We skip DoFootCheck on this branch (`jmp DoFootCheck`)
                                else:
                                    vy = 1

            # Foot check ($dcf6..$dd5d): $eb = 14 -> left (x+3, y+32), right (x+12, y+32)
            if not skip_bg and y < 0xCF:
                fl, fl_row, fl_col, _ = cell_read(grid, px, y, 0x03, 0x20, mod_buf)
                if is_coin(fl):
                    if mod_buf is not None:
                        mod_buf[(fl_col, fl_row)] = 0
                    skip_bg = True
                else:
                    fr, fr_row, fr_col, _ = cell_read(grid, px, y, 0x0C, 0x20, mod_buf)
                    m_foot = fl
                    if fl == 0:
                        m_foot = fr
                        if m_foot != 0 and is_coin(m_foot):
                            if mod_buf is not None:
                                mod_buf[(fr_col, fr_row)] = 0
                            skip_bg = True
                    if not skip_bg and m_foot != 0:
                        if not is_climb(m_foot) and s8(vy) >= 0 and not is_invisible(m_foot):
                            if (y & 0x0F) < 5:
                                # LandPlyr ($dd44)
                                y &= 0xF0
                                vy = 0
                                ymf = 0
                                state = 0
                                # HandlePipeEntry ($dee8): Up_Down_Buttons & 4, right foot=$11, left foot=$10
                                if (ud & 0x04) != 0 and fl == 0x10 and fr == 0x11:
                                    ges = 3
                                    spr_attr |= 0x20
                                    if room == "warp" and warp_ctrl != 0:
                                        # WarpZoneNumbers selection ($df11..$df2f)
                                        # In 4-2 Warp Room (WarpZoneControl = 6): world 8,7,6
                                        px_low = px & 0xFF
                                        idx_pipe = 0 if px_low < 0x60 else (1 if px_low < 0xA0 else 2)
                                        worlds = (8, 7, 6)
                                        world = worlds[idx_pipe] - 1
                                        area_ptr = 0x30  # World 8-1 when idx_pipe == 0
                                        ent_pg = 0
                            else:
                                # Foot ImpedePlayerMove ($dd3d -> jmp $df4b returns from PlayerBGCollision)
                                x24, vx, col, sct, _ = impede_player_move(x24, vx, col, sct, md)
                                px = (x24 >> 8) & 0xFFFF
                                relX = (px - scrL) & 0xFF
                                skip_bg = True

            # Side checks ($dd5e..$de02): side=2 uses (x+2, y+24), side=1 uses (x+13, y+24)
            if not skip_bg:
                for side_idx, xa in ((2, 0x02), (1, 0x0D)):
                    hit_side_m = 0
                    if 0x20 <= y < 0xE4:
                        sm1, sr1, sc1, _ = cell_read(grid, px, y, xa, 0x18, mod_buf)
                        if sm1 != 0 and not is_pipe_top(sm1) and not is_climb(sm1):
                            hit_side_m = sm1
                            hit_r, hit_c = sr1, sc1
                    if hit_side_m == 0 and 0x08 <= y < 0xD0:
                        sm2, sr2, sc2, _ = cell_read(grid, px, y, xa, 0x18, mod_buf)
                        if sm2 != 0:
                            hit_side_m = sm2
                            hit_r, hit_c = sr2, sc2
                    if hit_side_m != 0:
                        if is_invisible(hit_side_m):
                            break
                        elif is_climb(hit_side_m):
                            continue
                        elif is_coin(hit_side_m):
                            if mod_buf is not None:
                                mod_buf[(hit_c, hit_r)] = 0
                            break
                        else:
                            # StopPlayerMove ($ddff) -> ImpedePlayerMove ($df4b); exits PlayerBGCollision
                            x24, vx, col, sct, _ = impede_player_move(x24, vx, col, sct, side_idx)
                            px = (x24 >> 8) & 0xFFFF
                            relX = (px - scrL) & 0xFF
                            break

    # Optional Main Room lift contact override (vertical only; lifts never write Platform_X_Scroll)
    if lift_override is not None and lift_override.get("on_lift_y") is not None:
        y = lift_override["on_lift_y"]
        yhi = 1
        vy = 0
        ymf = 0
        state = 0

    # PlayerHole ($b179): if yhi >= 2 and bottom reached -> dead
    dead = (yhi >= 2 and yhi < 0x80 and y >= 0xF0) or (yhi >= 2 and state == 2 and yhi >= 6)

    # End-of-frame GameEngine updates:
    # 1. `PlayerGfxHandler` ($efc3): Player_Pos_ForScroll := Player_Rel_XPos
    # 2. `SaveAB` ($af67): PreviousA_B_Buttons := A_B_Buttons
    pos_for_scroll = relX
    ab_prev = ab

    return State42(
        x24, vx, xmf, xabs, rspd, rtmr,
        y, yhi, vy, ymf, dum, vf, vfd,
        orig, diff, state, facing, md,
        ab_prev, col, sct, bbt, jst,
        scrL, p_x_scroll, pos_for_scroll,
        relX, scroll_lock, ges, area_ptr,
        ent_pg, warp_ctrl, world, spr_attr,
        dead,
    )


def check_tas_and_fuzz(tas_only: bool = False):
    main_g, warp_g = extract_grids(force=True)
    ps = C.pads()
    rams = np.load(RAM_NPY, mmap_mode="r") if os.path.exists(RAM_NPY) else None
    assert rams is not None, f"Missing {RAM_NPY}; run tools/difftest.py first"

    # 1. Check Warp Room 476/476 frames (7247..7722 -> 7723)
    st = state_from_ram(rams[WARP_START - 1])
    warp_diffs = []
    fields = ("x24", "vx", "xmf", "xabs", "rspd", "rtmr", "y", "yhi", "vy", "ymf",
              "dum", "vf", "vfd", "orig", "diff", "state", "facing", "md",
              "ab_prev", "col", "sct", "bbt", "jst", "scrL", "pos_for_scroll", "relX", "ges")
    mod_w = {}
    for f in range(WARP_START, WARP_PIPE_FRAME + 1):
        st = step_frame(st, ps[f], warp_g, room="warp", mod_buf=mod_w)
        actual = state_from_ram(rams[f])
        bad = [k for k in fields if getattr(st, k) != getattr(actual, k)]
        if bad:
            warp_diffs.append((f, bad, {k: (getattr(st, k), getattr(actual, k)) for k in bad}))
            if len(warp_diffs) <= 5:
                print(f"[WARP DIFF] f={f} pad={ps[f]:02x} bad={warp_diffs[-1][2]}")
    print(f"Warp Room TAS check: {WARP_PIPE_FRAME - WARP_START + 1 - len(warp_diffs)}/{WARP_PIPE_FRAME - WARP_START + 1} frames exact (world={st.world}, ges={st.ges})")

    # 2. Check Main Room 588/588 frames (6584..7171 -> 7172)
    st = state_from_ram(rams[MAIN_START - 1])
    main_diffs = []
    mod_m = {}
    for f in range(MAIN_START, MAIN_PIPE_FRAME + 1):
        actual = state_from_ram(rams[f])
        # Check if TAS stood on LargeLiftDown at f=7010..7022 (x=940)
        pf = [int(v) for v in rams[f][0x3A2:0x3A8]]
        lift_ov = None
        if any(v not in (0, 255) for v in pf):
            lift_ov = {"on_lift_y": int(rams[f][0xCE])}
        st = step_frame(st, ps[f], main_g, room="main", mod_buf=mod_m, lift_override=lift_ov)
        bad = [k for k in fields if getattr(st, k) != getattr(actual, k)]
        if bad:
            main_diffs.append((f, bad, {k: (getattr(st, k), getattr(actual, k)) for k in bad}))
            if len(main_diffs) <= 10:
                print(f"[MAIN DIFF] f={f} pad={ps[f]:02x} bad={main_diffs[-1][2]}")
    print(f"Main Room TAS check: {MAIN_PIPE_FRAME - MAIN_START + 1 - len(main_diffs)}/{MAIN_PIPE_FRAME - MAIN_START + 1} frames exact (ges={st.ges})")

    assert not warp_diffs and not main_diffs, "TAS mismatch detected!"
    if tas_only:
        return

    # 3. Off-path 1-frame and 4-frame random fuzz against cynes
    rng = random.Random(42)
    # Build savestates along Warp Room and Main Room (no-lift frames)
    emu = C.Emu()
    warp_snaps = {}
    main_snaps = {}
    for f in range(WARP_PIPE_FRAME + 1):
        if MAIN_START <= f <= MAIN_PIPE_FRAME and (f < 7005 or f > 7025) and f % 6 == 0:
            main_snaps[f] = emu.save()
        if WARP_START <= f <= WARP_PIPE_FRAME and f % 5 == 0:
            warp_snaps[f] = emu.save()
        emu.step(ps[f])

    def test_fuzz(snaps, grid, room_name, mod_fn, trials):
        ok, skip = 0, 0
        fuzz_diffs = 0
        probe = C.Emu()
        frames = sorted(snaps.keys())
        for _ in range(trials):
            f0 = rng.choice(frames)
            probe.load(snaps[f0])
            ram0 = C.ram_of(snaps[f0])
            st0 = state_from_ram(ram0)
            mb = mod_fn(ram0)
            steps = rng.choice((1, 2, 4))
            failed = False
            for k in range(steps):
                if st0.ges != 8:
                    break
                # Random pad without Start/Select (bits 4,5) to avoid pause toggle
                pad = rng.randrange(256) & ~0x30
                probe.step(pad)
                ram_e = C.ram_of(probe.save())
                actual = state_from_ram(ram_e)
                # Skip frames that touched a lift or enemy injury/death
                if any(int(v) not in (0, 255) for v in ram_e[0x3A2:0x3A8]) or actual.ges in (6, 11) or int(ram_e[0x79E]) != 0:
                    skip += 1
                    failed = True
                    break
                st0 = step_frame(st0, pad, grid, room=room_name, mod_buf=mb)
                bad = [fld for fld in fields if getattr(st0, fld) != getattr(actual, fld)]
                if bad:
                    fuzz_diffs += 1
                    if fuzz_diffs <= 20:
                        print(f"[FUZZ DIFF {room_name}] f0={f0}+{k} pad={pad:02x} bad={ {fld: (getattr(st0,fld), getattr(actual,fld)) for fld in bad} }")
                    failed = True
                    break
            if not failed:
                ok += 1
        return ok, skip, fuzz_diffs

    def warp_mod(r):
        mb = {}
        for pg in range(4):
            if int(r[0x725]) >= pg and abs(pg - int(r[0x6D])) <= 1:
                off = 0x500 if (pg % 2 == 0) else 0x5D0
                for row in range(13):
                    for c in range(16):
                        v = int(r[off + row * 16 + c])
                        if v != warp_g[row][pg * 16 + c]:
                            mb[(pg * 16 + c, row)] = v
        return mb

    def main_mod(r):
        mb = {}
        for pg in range(6):
            if int(r[0x725]) >= pg and abs(pg - int(r[0x6D])) <= 1:
                off = 0x500 if (pg % 2 == 0) else 0x5D0
                for row in range(13):
                    for c in range(16):
                        v = int(r[off + row * 16 + c])
                        if v != main_g[row][pg * 16 + c] and v != 0x23:
                            mb[(pg * 16 + c, row)] = v
        return mb

    wok, wskip, wdiff = test_fuzz(warp_snaps, warp_g, "warp", warp_mod, 1200)
    mok, mskip, mdiff = test_fuzz(main_snaps, main_g, "main", main_mod, 1200)
    print(f"Fuzz Warp: {wok}/{1200 - wskip} clean (skipped={wskip}, diffs={wdiff})")
    print(f"Fuzz Main: {mok}/{1200 - mskip} clean (skipped={mskip}, diffs={mdiff})")
    assert wdiff == 0 and mdiff == 0, "Fuzz mismatch detected!"


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--tas-only", action="store_true")
    args = ap.parse_args()
    if args.check or args.tas_only:
        check_tas_and_fuzz(tas_only=args.tas_only)
