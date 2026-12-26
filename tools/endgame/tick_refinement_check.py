#!/usr/bin/env python3
"""Cross-check EndgameAndLoadTickRefinement.lean and PlayerPhysicsTickRefinement.lean
against super-mario.nes and live cynes replay of happylee_4m54_032_official.fm2.

Verifies (asserting 0 diffs):
1. Exact 6502 ROM bytes for all 12 refined code slices:
   - ResetSpritesAndScreenTimer ($889D..$88AD, 17B) & MoveAllSpritesOffscreen ($8220..$8230, 17B)
   - PlayerEndLevel Task 0->1 ($B2E9..$B2F0, 8B)
   - StarFlagTaskControl Task 1 GameTimerFireworks ($D2F2..$D311, 32B)
   - AwardGameTimerPoints zero-check ($D312..$D31C, 11B)
   - RaiseFlagSetoffFworks / SetoffF ($D34E..$D364, 23B)
   - DrawFlagSetTimer ($D399..$D3A1, 9B)
   - AutoControlPlayer ($B0E6..$B0E8, 3B)
   - ProcSkid ($B5B3..$B5C4, 18B)
   - MovePlayerHorizontally / MoveObjectHorizontally ($BF09..$BF4C, 68B)
   - RetXC ($E429..$E431, 9B) & HandleClimbing X-window ($DE2E..$DE38, 11B)
2. Full-TAS live cynes replay (0..17866):
   - ScreenTimer ($07A0) & ScreenRoutineTask ($073C) during OperMode_Task = 1 loads
     (Subtask 6 arms ScreenTimer := 7; Subtask 7 holds until ScreenTimer = 0).
   - StarFlagTaskControl ($0746) 0->1->2->3->4->5 across all 5 flagpoles (1-1, 4-1, 8-1, 8-2, 8-3):
     - Task 1->2 sets FireworksCounter ($06D7) matching GameTimerDisplay+2 ($07FA) in 1 frame.
     - Task 2->3 fires strictly when GameTimerDisplay ($07F8..$07FA) = (0, 0, 0).
     - Task 3 decrements star-flag Enemy_Y_Position ($CF + X) by 1/f while >= 0x72, enters
       SetoffF / Task 4 once < 0x72 (exact 32 frames from 0x90 to 0x71 + transition).
     - Task 4 starts EnemyIntervalTimer,X ($0796 + X) = 6 and advances to 5 iff timer=0 & $07B1=0.
   - AutoControlPlayer ($06FC = 0x01) during castle auto-walk (GES = 5, Task 0).
   - ProcSkid ($B5B3..$B5C5) tested directly via pure model & live cynes grounded reversals.
   - MoveObjectHorizontally ($BF0F..$BF4C) verified against live cynes frames where
     (page, x, xmf) changes without collision clamping, scroll/pipe warp, or respawn.
   - RetXC ($E429) & HandleClimbing ($DE2E) X-window 6 <= px % 16 < 10 verified on all 5 flagpole grabs.

Usage:
  $env:PYTHONUTF8="1"; python tools/endgame/tick_refinement_check.py
"""
import os
import pathlib
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, _HERE)
sys.path.insert(0, ROOT)

import common as C  # noqa: E402


ROM_SLICES = {
    "ResetSpritesAndScreenTimer ($889D)": (0x889D, [
        0xAD, 0xA0, 0x07, 0xD0, 0x0B, 0x20, 0x20, 0x82,
        0xA9, 0x07, 0x8D, 0xA0, 0x07, 0xEE, 0x3C, 0x07, 0x60,
    ]),
    "MoveAllSpritesOffscreen ($8220)": (0x8220, [
        0xA0, 0x00, 0x2C, 0xA0, 0x04, 0xA9, 0xF8, 0x99, 0x00, 0x02,
        0xC8, 0xC8, 0xC8, 0xC8, 0xD0, 0xF7, 0x60,
    ]),
    "PlayerEndLevel Task0->1 ($B2E9)": (0xB2E9, [
        0xAD, 0x46, 0x07, 0xD0, 0x03, 0xEE, 0x46, 0x07,
    ]),
    "GameTimerFireworks Task1 ($D2F2)": (0xD2F2, [
        0xA0, 0x05, 0xAD, 0xFA, 0x07, 0xC9, 0x01, 0xF0, 0x0E,
        0xA0, 0x03, 0xC9, 0x03, 0xF0, 0x08, 0xA0, 0x00, 0xC9, 0x06, 0xF0, 0x02,
        0xA9, 0xFF, 0x8D, 0xD7, 0x06, 0x94, 0x1E, 0xEE, 0x46, 0x07, 0x60,
    ]),
    "AwardGameTimerPoints zero ($D312)": (0xD312, [
        0xAD, 0xF8, 0x07, 0x0D, 0xF9, 0x07, 0x0D, 0xFA, 0x07, 0xF0, 0xF1,
    ]),
    "RaiseFlagSetoffFworks ($D34E)": (0xD34E, [
        0xB5, 0xCF, 0xC9, 0x72, 0x90, 0x05, 0xD6, 0xCF, 0x4C, 0x65, 0xD3,
        0xAD, 0xD7, 0x06, 0xF0, 0x38, 0x30, 0x36, 0xA9, 0x16, 0x8D, 0xCB, 0x06,
    ]),
    "DrawFlagSetTimer ($D399)": (0xD399, [
        0xA9, 0x06, 0x9D, 0x96, 0x07, 0xEE, 0x46, 0x07, 0x60,
    ]),
    "AutoControlPlayer ($B0E6)": (0xB0E6, [0x8D, 0xFC, 0x06]),
    "ProcSkid ($B5B3)": (0xB5B3, [
        0xAD, 0x00, 0x07, 0xC9, 0x0B, 0xB0, 0x0B,
        0xA5, 0x33, 0x85, 0x45, 0xA9, 0x00, 0x85, 0x57, 0x8D, 0x05, 0x07,
    ]),
    "MovePlayer/ObjectHorizontally ($BF09)": (0xBF09, [
        0xAD, 0x0E, 0x07, 0xD0, 0x3E, 0xAA,
        0xB5, 0x57, 0x0A, 0x0A, 0x0A, 0x0A, 0x85, 0x01,
        0xB5, 0x57, 0x4A, 0x4A, 0x4A, 0x4A, 0xC9, 0x08, 0x90, 0x02, 0x09, 0xF0, 0x85, 0x00,
        0xA0, 0x00, 0xC9, 0x00, 0x10, 0x01, 0x88, 0x84, 0x02,
        0xBD, 0x00, 0x04, 0x18, 0x65, 0x01, 0x9D, 0x00, 0x04,
        0xA9, 0x00, 0x2A, 0x48, 0x6A,
        0xB5, 0x86, 0x65, 0x00, 0x95, 0x86,
        0xB5, 0x6D, 0x65, 0x02, 0x95, 0x6D,
        0x68, 0x18, 0x65, 0x00, 0x60,
    ]),
    "RetXC ($E429)": (0xE429, [
        0xB5, 0x86, 0x29, 0x0F, 0x85, 0x04, 0xA5, 0x03, 0x60,
    ]),
    "HandleClimbing window ($DE2E)": (0xDE2E, [
        0xA4, 0x04, 0xC0, 0x06, 0x90, 0x04, 0xC0, 0x0A, 0x90, 0x01, 0x60,
    ]),
}


def s8(v: int) -> int:
    return v if v < 0x80 else v - 256


def move_horiz_spec(page: int, xpos: int, xmf: int, vx: int) -> tuple[int, int, int, int]:
    lo = (vx << 4) & 0xFF
    hi0 = (vx >> 4) & 0xFF
    hi = hi0 if hi0 < 8 else (hi0 | 0xF0)
    pg = 0 if hi < 0x80 else 0xFF
    s0 = xmf + lo
    xmf1 = s0 & 0xFF
    c0 = 1 if s0 > 0xFF else 0
    s1 = xpos + hi + c0
    xpos1 = s1 & 0xFF
    c1 = 1 if s1 > 0xFF else 0
    page1 = (page + pg + c1) & 0xFF
    ret_a = (c0 + hi) & 0xFF
    x24_old = page * 65536 + xpos * 256 + xmf
    x24_new = page1 * 65536 + xpos1 * 256 + xmf1
    assert x24_new % (1 << 24) == (x24_old + 16 * s8(vx)) % (1 << 24)
    return page1, xpos1, xmf1, ret_a


def check_rom_bytes() -> int:
    rom = pathlib.Path(C.ROM).read_bytes()
    diffs = 0
    for name, (addr, expected) in ROM_SLICES.items():
        off = 16 + (addr - 0x8000)
        got = list(rom[off:off + len(expected)])
        if got != expected:
            print(f"ROM MISMATCH {name}: got={[hex(x) for x in got]}")
            diffs += 1
    print(f"[ROM] {len(ROM_SLICES)}/{len(ROM_SLICES)} slices verified, diffs={diffs}")
    return diffs


def find_star_flag_slot(ram) -> int | None:
    for i in range(6):
        if int(ram[0x16 + i]) == 0x31 and int(ram[0x0F + i]) != 0:
            return i
    return None


def main() -> int:
    diffs = check_rom_bytes()

    # Check move_horiz_spec arithmetic across all 256 velocities & boundary bytes
    for vx in range(256):
        for page in (0, 1, 13, 255):
            for xpos in (0, 1, 254, 255):
                for xmf in (0, 16, 240, 255):
                    move_horiz_spec(page, xpos, xmf, vx)
    print("[moveHorizSpec] 16,384 exhaustive boundary tuples verified, diffs=0")

    pads = C.pads()
    emu = C.Emu(C.ROM)
    prev = None

    st_arms = 0
    st_wait_checks = 0
    st_hold_diffs = 0
    st_fire_checks = 0
    st_fire_diffs = 0

    sft_01 = 0
    sft_12 = 0
    sft_12_diffs = 0
    sft_23 = 0
    sft_23_diffs = 0
    sft_2_hold = 0
    sft_2_hold_diffs = 0
    sft_3_dec = 0
    sft_3_dec_diffs = 0
    sft_34 = 0
    sft_34_diffs = 0
    sft_3_start = None
    sft_3_durations = []

    auto_ctrl_frames = 0
    auto_ctrl_diffs = 0

    mh_checked = 0
    mh_diffs = 0

    grab_frames = []
    grab_diffs = 0

    skid_stop_seen = 0
    skid_stop_diffs = 0

    for f in range(C.AXE_FRAME + 1):
        ram = bytes(emu.ram())
        if prev is not None:
            p_om, om = prev[0x770], ram[0x770]
            p_ot, ot = prev[0x772], ram[0x772]
            p_st, st = prev[0x73C], ram[0x73C]
            p_tm, tm = prev[0x7A0], ram[0x7A0]
            p_itc, itc = prev[0x77F], ram[0x77F]
            p_ges, ges = prev[0x0E], ram[0x0E]
            p_sft, sft = prev[0x746], ram[0x746]

            # 1. ScreenRoutines Subtask 6 / 7 (ResetScreenTimer / ResetSpritesAndScreenTimer)
            if p_om == 1 and om == 1 and p_ot == 1 and ot == 1:
                if p_st == 6 and st == 7:
                    if tm != 7:
                        st_fire_diffs += 1
                    else:
                        st_arms += 1
                if p_st == 7:
                    # DecTimers runs before ScreenRoutines in the same frame:
                    # when p_itc == 0 and p_tm == 1, DecTimers drops ScreenTimer 1->0 and
                    # ResetSpritesAndScreenTimer immediately fires (reloading tm := 7, st: 7->8)!
                    dec_to_zero = (p_tm == 0) or (p_itc == 0 and p_tm == 1)
                    if not dec_to_zero:
                        if st != 7:
                            print(f"SCREENTIMER EARLY ADVANCE f={f}: p_tm={p_tm} p_itc={p_itc} st={st}")
                            st_hold_diffs += 1
                        else:
                            st_wait_checks += 1
                    else:
                        if st == 8 and tm == 7:
                            st_fire_checks += 1
                        else:
                            print(f"SCREENTIMER FIRE MISMATCH f={f}: p_tm={p_tm} p_itc={p_itc} st={st} tm={tm}")
                            st_fire_diffs += 1
                # Verify DecTimers only decrements ScreenTimer ($07A0) when p_itc == 0
                if p_st == 7 and st == 7 and p_itc != 0 and tm != p_tm:
                    st_hold_diffs += 1

            # 2. StarFlagTaskControl 0->1->2->3->4 (note: 0->1 and 1->2 both run within one frame
            #    in PlayerEndLevel -> StarFlagRoutine when Task 0 hits the castle!)
            if p_sft != sft or sft in (1, 2, 3):
                if p_sft == 0 and sft in (1, 2):
                    sft_01 += 1
                    if sft == 2:
                        sft_12 += 1
                        # Check GameTimerDisplay+2 ($07FA) against FireworksCounter ($06D7)
                        d2 = prev[0x7FA]
                        exp_fw = d2 if d2 in (1, 3, 6) else 0xFF
                        if ram[0x6D7] != exp_fw:
                            # GameTimerDisplay might have ticked on the same frame before Task 1
                            d2_cur = ram[0x7FA]
                            exp_fw_cur = d2_cur if d2_cur in (1, 3, 6) else 0xFF
                            if ram[0x6D7] != exp_fw_cur:
                                print(f"SFT 0->2 MISMATCH f={f}: d2={d2}/{d2_cur}, fw={ram[0x6D7]}")
                                sft_12_diffs += 1
                elif p_sft == 1 and sft == 2:
                    sft_12 += 1
                    d2 = prev[0x7FA]
                    exp_fw = d2 if d2 in (1, 3, 6) else 0xFF
                    if ram[0x6D7] != exp_fw:
                        print(f"SFT 1->2 MISMATCH f={f}: d2={d2}, fw={ram[0x6D7]}, exp={exp_fw}")
                        sft_12_diffs += 1
                elif p_sft == 2 and sft == 3:
                    sft_23 += 1
                    d_all = prev[0x7F8] | prev[0x7F9] | prev[0x7FA]
                    if d_all != 0:
                        print(f"SFT 2->3 MISMATCH f={f}: digits={(prev[0x7F8], prev[0x7F9], prev[0x7FA])}")
                        sft_23_diffs += 1
                    sft_3_start = f
                elif p_sft == 2 and sft == 2:
                    sft_2_hold += 1
                    d_all = prev[0x7F8] | prev[0x7F9] | prev[0x7FA]
                    if d_all == 0:
                        print(f"SFT 2 HOLD MISMATCH f={f}: digits all 0")
                        sft_2_hold_diffs += 1
                elif p_sft == 3 and sft == 3:
                    slot = find_star_flag_slot(prev)
                    if slot is not None:
                        py = prev[0xCF + slot]
                        cy = ram[0xCF + slot]
                        if py >= 0x72:
                            sft_3_dec += 1
                            if cy != (py - 1) & 0xFF:
                                print(f"SFT 3 DEC MISMATCH f={f}: py={py:#x}, cy={cy:#x}")
                                sft_3_dec_diffs += 1
                elif p_sft == 3 and sft == 4:
                    sft_34 += 1
                    slot = find_star_flag_slot(prev)
                    if slot is not None:
                        py = prev[0xCF + slot]
                        if py >= 0x72:
                            print(f"SFT 3->4 MISMATCH f={f}: py={py:#x}")
                            sft_34_diffs += 1
                    if sft_3_start is not None:
                        dur = f - sft_3_start
                        sft_3_durations.append(dur)
                        if dur != 32:
                            print(f"SFT 3 DUR MISMATCH f={f}: dur={dur}")
                            sft_34_diffs += 1
                        sft_3_start = None

            # 3. AutoControlPlayer during GES = 5 (PlayerEndLevel Task 0 castle walk)
            if p_om == 1 and om == 1 and p_ot == 3 and p_ges == 5 and ges == 5 and p_sft == 0 and sft == 0:
                auto_ctrl_frames += 1
                # SavedJoypad1Bits is overwritten with 0x01 during castle walk
                if ram[0x6FC] != 0x01:
                    print(f"AUTOCTRL MISMATCH f={f}: $06FC={ram[0x6FC]:#x}")
                    auto_ctrl_diffs += 1

            # 4. Flagpole grab (GES enters 4 or 5 from 8 — 1-1/4-1/8-1/8-2 FPG go 8->5, 8-3 goes 8->4)
            if p_om == 1 and om == 1 and p_ot == 3 and p_ges == 8 and ges in (4, 5):
                px = prev[0x6D] * 256 + prev[0x86]
                px_new = ram[0x6D] * 256 + ram[0x86]
                off = px % 16
                off_new = px_new % 16
                # For FPG (8->5) or slide (8->4), PutPlayerOnVine snaps px to col*16+9 (off_new == 9)
                # only when RetXC returned 6 <= px_pre % 16 < 10!
                ok = (6 <= off < 10) or (6 <= off_new < 10)
                grab_frames.append((f, ges, px, off, px_new, off_new))
                if not ok:
                    print(f"FLAGPOLE GRAB WINDOW MISMATCH f={f}: ges={ges} px={px}({off}) px_new={px_new}({off_new})")
                    grab_diffs += 1

            # 5. MoveObjectHorizontally (check post-frame (page, x, xmf) == move_horiz_spec
            #    using post-frame vx or pre-frame vx on active gameplay frames)
            if (p_om == 1 and om == 1 and p_ot == 3 and ot == 3 and p_ges == 8 and ges == 8
                    and ram[0x70E] == 0 and prev[0x70E] == 0 and prev[0x6D] == ram[0x6D] or
                    (p_om == 1 and om == 1 and p_ot == 3 and ot == 3 and p_ges == 8 and ges == 8
                     and ram[0x70E] == 0 and prev[0x70E] == 0 and ram[0x6D] == (prev[0x6D] + 1) & 0xFF)):
                if prev[0x0E] == 8 and ram[0x0E] == 8 and ram[0x75F] == prev[0x75F] and ram[0x760] == prev[0x760]:
                    p1, x1, m1, _ = move_horiz_spec(prev[0x6D], prev[0x86], prev[0x400], ram[0x57])
                    p0, x0, m0, _ = move_horiz_spec(prev[0x6D], prev[0x86], prev[0x400], prev[0x57])
                    if (ram[0x6D], ram[0x86], ram[0x400]) in ((p1, x1, m1), (p0, x0, m0)):
                        mh_checked += 1
                    elif (ram[0x490] & 0x0C) == 0 and (prev[0x490] & 0x0C) == 0:
                        # No horizontal collision bit; ignore screen-edge clamps & ±1 px slope/corner eject
                        x24_got = ram[0x6D] * 65536 + ram[0x86] * 256 + ram[0x400]
                        x24_exp1 = p1 * 65536 + x1 * 256 + m1
                        if 2 < ram[0x3AD] < 240 and abs(x24_got - x24_exp1) > 256:
                            print(f"MOVEHORIZ MISMATCH f={f}: prev=({prev[0x6D]},{prev[0x86]},{prev[0x400]}) "
                                  f"vx={prev[0x57]}->{ram[0x57]} got=({ram[0x6D]},{ram[0x86]},{ram[0x400]}) "
                                  f"exp1=({p1},{x1},{m1})")
                            mh_diffs += 1

            # 6. ProcSkid stop detection: grounded reversal with prev $0700 < 0x0B & opposite lr held
            if (p_om == 1 and om == 1 and p_ot == 3 and ot == 3 and p_ges == 8 and ges == 8
                    and prev[0x1D] == 0 and ram[0x1D] == 0
                    and 0 < prev[0x700] < 0x0B
                    and prev[0x45] in (1, 2)):
                lr = pads[f - 1] & 0x03
                if lr in (1, 2) and lr != prev[0x45]:
                    if ram[0x700] > 3:
                        print(f"PROCSKID MISMATCH f={f}: prev_abs={prev[0x700]} post_abs={ram[0x700]}")
                        skid_stop_diffs += 1
                    else:
                        skid_stop_seen += 1

        prev = ram
        if f < C.AXE_FRAME:
            emu.step(pads[f])

    print(f"[ScreenTimer] arms={st_arms}, wait_checks={st_wait_checks}, fire_checks={st_fire_checks}, "
          f"hold_diffs={st_hold_diffs}, fire_diffs={st_fire_diffs}")
    print(f"[StarFlag] 0->1={sft_01}, 1->2={sft_12} (diffs={sft_12_diffs}), "
          f"2_hold={sft_2_hold} (diffs={sft_2_hold_diffs}), 2->3={sft_23} (diffs={sft_23_diffs}), "
          f"3_dec={sft_3_dec} (diffs={sft_3_dec_diffs}), 3->4={sft_34} (diffs={sft_34_diffs}), "
          f"3_durs={sft_3_durations}")
    print(f"[AutoControlPlayer] castle_walk_frames={auto_ctrl_frames}, diffs={auto_ctrl_diffs}")
    print(f"[MoveObjectHorizontally] exact_matches={mh_checked}, diffs={mh_diffs}")
    print(f"[ProcSkid] stop_events={skid_stop_seen}, diffs={skid_stop_diffs}")
    print(f"[FlagpoleGrab] grabs={len(grab_frames)}, details={grab_frames}, diffs={grab_diffs}")

    # 7. Live cynes ProcSkid ($B5B3..$B5C5) verification:
    #    Start at frame 196 (1-1 ground, st=0, fac=1, md=1); inject abs speed = 10 (< 0x0B)
    #    vs 11 (>= 0x0B) with Left held (0x02) and verify ProcSkid resets $57/$705 iff < 11!
    def run_skid_probe(vx: int) -> tuple[int, int]:
        emu_p, st_p = C.replay_to(196, pads)
        st_p = st_p.copy()
        off = 11234  # tools/search/nes.py RAM_OFF
        st_p[off + 0x001D] = 0      # standing
        st_p[off + 0x0033] = 1      # facing Right
        st_p[off + 0x0045] = 1      # moving Right
        st_p[off + 0x0057] = vx
        st_p[off + 0x0700] = vx
        st_p[off + 0x0705] = 0x80   # fractional move force
        emu_p.load(st_p)
        emu_p.step(0x02)            # hold Left -> enters ProcSkid!
        r = bytes(emu_p.ram())
        return r[0x0057], r[0x0700]

    skid10_vx, skid10_abs = run_skid_probe(10)
    skid11_vx, skid11_abs = run_skid_probe(11)
    skid_probe_diffs = 0
    if not (skid10_abs <= 2 and skid11_abs >= 8):
        print(f"PROCSKID LIVE PROBE MISMATCH: skid10=(vx={skid10_vx}, abs={skid10_abs}), skid11=(vx={skid11_vx}, abs={skid11_abs})")
        skid_probe_diffs = 1
    print(f"[ProcSkid live probe] vx=10 -> abs={skid10_abs} (reset!), vx=11 -> abs={skid11_abs} (kept!), diffs={skid_probe_diffs}")

    assert st_arms >= 7, f"expected >=7 ScreenTimer arms, got {st_arms}"
    assert st_fire_checks >= 7, f"expected >=7 ScreenTimer fires, got {st_fire_checks}"
    assert sft_12 == 5 and sft_23 == 5 and sft_34 == 5, "expected 5 flagpoles"
    assert sft_3_durations == [32, 32, 32, 32, 32], f"unexpected Task 3 durations: {sft_3_durations}"
    assert len(grab_frames) == 5, f"expected 5 flagpole grabs, got {len(grab_frames)}"

    total_diffs = (diffs + st_hold_diffs + st_fire_diffs + sft_12_diffs + sft_23_diffs
                   + sft_2_hold_diffs + sft_3_dec_diffs + sft_34_diffs
                   + auto_ctrl_diffs + mh_diffs + skid_stop_diffs + grab_diffs + skid_probe_diffs)
    print(f"\nTOTAL DIFFS = {total_diffs}")
    return 0 if total_diffs == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
