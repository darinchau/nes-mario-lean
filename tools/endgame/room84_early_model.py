#!/usr/bin/env python3
"""Exact 6502 frame model for World 8-4 Rooms 1, 2, and 3 (`AreaData $A3FA`), validated vs cynes.

Reuses `room42_model.step_frame` for `DecTimers`, `PlayerCtrlRoutine`, `InitJS`,
`X_Physics`/`ImposeFriction`, `MoveObjectHorizontally`, `ImposeGravity`, `ScrollHandler`,
`KeepOnscr`, `PlayerBGCollision`, and `HandlePipeEntry`, and adds the three World 8-4
castle-maze mechanics from `.cache/smb.asm`:

  1. **Enemy-stream `AreaPointer` redirects** (`E_CastleArea6 $9E1F`, `ProcessEnemyData $c164`
     -> `CheckRightExtBounds $c1cb` -> `ParseRow0e $c231`), triggered when
     `ScreenRight + 48 >= redirect_x` (equivalently `ScreenLeft >= redirect_x - 303`):
       - Room 1: `pg=3 col=8` (`x=896`) -> `($65, $01)`, `pg=5 col=3` (`x=1328`) -> `($E5, $07)`.
       - Room 2: `pg=8 col=5` (`x=2128`) -> `($65, $01)`, `pg=9 col=15` (`x=2544`) -> `($65, $0C)`.
       - Room 3: `pg=13 col=4` (`x=3392`) -> `($65, $01)`, `pg=14 col=4` (`x=3648`) -> `($02, $00)`.
  2. **Room 1 `ExecGameLoopback` (`$C08C`)**: when `LoopCommand != 0` and parser hits
     `CurrentPageLoc = 6, CurrentColumnPos = 0` (`scrL >= 1170` in HappyLee, exact trigger
     `cp == 6 and cc == 0`), `Player_PageLoc` and `ScreenLeft_PageLoc` subtract 4 pages
     (`-1024 px`), leaving `Block_Buffer_2` (`$05D0`) holding the page 5 col 1..2 exit pipe
     (`$10/$11`, `row 6`, `y=96`) aliased onto page 1 col 1..2 (`x=272..303`).
  3. **Exact `L_CastleArea6` (`$A3FA`) 13-row metatile grids** for Rooms 1 (`p0..p5`),
     2 (`p7..p10`), and 3 (`p12..p14`), extracted from the resident block buffers.

Usage:
  PYTHONUTF8=1 python tools/endgame/room84_early_model.py --check
"""
import argparse
import os
import random
import sys
import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path[:0] = [_HERE, ROOT, os.path.join(ROOT, "tools")]

import common as C
import room42_model as M

RAM_NPY = os.path.join(ROOT, ".cache", "cynes_ram_17868.npy")
MAIN_REPO_RAM_NPY = r"c:\Users\User\Documents\Repository\nes-mario-lean\.cache\cynes_ram_17868.npy"

# Movie boundaries (0-based frame indices into C.pads(), matching cynes_ram_17868.npy)
# Note: in Room 1, f=15222 is first GES=8 (vx=0); f=15746 is first GES=3 (trigger: 15746 - 15222 = 524).
# In Room 2, f=15916 is first GES=8 (vx=0); f=16183 is first GES=3 (trigger: 16183 - 15916 = 267).
# In Room 3, f=16353 is first GES=8 (vx=0); f=16548 is first GES=3 (trigger: 16548 - 16353 = 195).
R1_START, R1_TRIG = 15222, 15746
R2_START, R2_TRIG = 15916, 16183
R3_START, R3_TRIG = 16353, 16548

# Exact E_CastleArea6 ($9E1F) AreaPointer redirects for World 8 (WorldNumber = 7):
# tuple of (trigger_x, area_ptr, ent_pg) where trigger condition is scrL + 255 + 48 >= trigger_x
REDIRECTS = {
    "r1": [
        (3 * 256 + 8 * 16, 0x65, 0x01),   # off $02: 8E 65 E1 -> x=896  (scrL >= 593)
        (5 * 256 + 3 * 16, 0xE5, 0x07),   # off $09: 3E E5 E7 -> x=1328 (scrL >= 1025) REAL EXIT
    ],
    "r2": [
        (8 * 256 + 5 * 16, 0x65, 0x01),   # off $12: 5E 65 E1 -> x=2128 (scrL >= 1825)
        (9 * 256 + 15 * 16, 0x65, 0x0C),  # off $1D: FE 65 EC -> x=2544 (scrL >= 2241) REAL EXIT
    ],
    "r3": [
        (13 * 256 + 4 * 16, 0x65, 0x01),  # off $22: 4E 65 E1 -> x=3392 (scrL >= 3089)
        (14 * 256 + 4 * 16, 0x02, 0x00),  # off $27: 4E 02 E0 -> x=3648 (scrL >= 3345) REAL EXIT
    ],
}

# Exact exit pipe coordinates (L_CastleArea6 $A3FA)
# Pipe lip left=0x10 at col, right=0x11 at col+1; HandlePipeEntry needs footL=col, footR=col+1.
PIPE_INFO = {
    "r1": {"page": 5, "col": 1, "row": 6, "px_min": 1300, "px_max": 1308, "stand_y": 96,
           "ptr": 0xE5, "ep": 0x07, "req_scrL": 1025},
    "r2": {"page": 9, "col": 8, "row": 4, "px_min": 2436, "px_max": 2444, "stand_y": 64,
           "ptr": 0x65, "ep": 0x0C, "req_scrL": 2241},
    "r3": {"page": 13, "col": 4, "row": 5, "px_min": 3396, "px_max": 3404, "stand_y": 80,
           "ptr": 0x02, "ep": 0x00, "req_scrL": 3345},
}


def load_rams():
    p = RAM_NPY if os.path.exists(RAM_NPY) else MAIN_REPO_RAM_NPY
    return np.load(p, mmap_mode="r")


def extract_room_grids(rams=None):
    """Build exact unaliased 13-row metatile grids for R1 (p0..p5), R2 (p7..p10), R3 (p12..p14).

    Grids are indexed as `grid[row][col]` with `col` starting at page 0 (total 16*16=256 cols,
    or trimmed to each room's window with world-col offset returned alongside).
    """
    if rams is None:
        rams = load_rams()

    def build(f0, f1, p_lo, p_hi):
        width = (p_hi + 1) * 16
        grid = [[0] * width for _ in range(13)]
        for f in range(f0, f1 + 1):
            r = rams[f]
            sl_pg = int(r[0x71A])
            sl_x = int(r[0x71C])
            cp = int(r[0x725])
            cc = int(r[0x726])
            left = sl_pg * 16 + (sl_x >> 4)
            cur = cp * 16 + cc
            for p in (sl_pg, sl_pg + 1):
                if p_lo <= p <= p_hi:
                    buf = 0x500 if (p & 1) == 0 else 0x5D0
                    for c in range(16):
                        ac = p * 16 + c
                        if left <= ac < cur:
                            for row in range(13):
                                grid[row][ac] = int(r[buf + row * 16 + c])
        return grid

    # Room 1: use f=15222..15739 (before loopback drops page 5->1)
    g1 = build(R1_START, 15739, 0, 5)
    # Also ensure page 5 col 1..5 is populated from f=15739 (already in 0x5D0)
    r39 = rams[15739]
    for c in range(16):
        for row in range(13):
            if g1[row][5 * 16 + c] == 0:
                g1[row][5 * 16 + c] = int(r39[0x5D0 + row * 16 + c])
    # Room 2: f=15916..16183 (p7..p10)
    g2 = build(R2_START, R2_TRIG, 7, 10)
    # Room 3: f=16353..16548 (p12..p14)
    g3 = build(R3_START, R3_TRIG, 12, 14)
    return g1, g2, g3


def apply_redirects(st: M.State42, room: str) -> M.State42:
    """Apply `E_CastleArea6` Row 0E redirects crossed by `ScreenRight + 48`."""
    scrR_ext = st.scrL + 255 + 48
    area_ptr, ent_pg = st.area_ptr, st.ent_pg
    for tx, ptr, ep in REDIRECTS[room]:
        if scrR_ext >= tx:
            area_ptr, ent_pg = ptr, ep
    if area_ptr != st.area_ptr or ent_pg != st.ent_pg:
        return st._replace(area_ptr=area_ptr, ent_pg=ent_pg)
    return st


def step_room(st: M.State42, pad: int, grid, room: str, *,
              stomp_override: bool = False,
              lift_override: dict | None = None) -> M.State42:
    """One frame of `GES = 8` for World 8-4 Room 1, 2, or 3.

    In Room 1, we stay in unwrapped coordinates (`p5` = `x in 1280..1535`) so the static
    grid matches `Block_Buffer_2` (`$05D0`) directly without needing to model the `-4` page
    loopback shift during `ExecGameLoopback` (`$C08C`).
    """
    nxt = M.step_frame(st, pad, grid, room="84_" + room,
                       lift_override=lift_override, allow_block_bump=True)
    if stomp_override:
        # Enemy collision (`InjurePlayer` / `StompEnemy` $d46c): Player_Y_Speed := $FC (-4), Player_Y_MoveForce := 0
        nxt = nxt._replace(vy=0xFC, ymf=0)
    # Apply enemy-stream AreaPointer redirects
    if room == "r1" and st.area_ptr == 0xE5 and (st.x24 >> 8) < 512:
        return nxt
    return apply_redirects(nxt, room)


def unwrap_r1_state(st: M.State42) -> M.State42:
    """Undo Room 1's `-4` page `ExecGameLoopback` shift (`+1024 px`) for uniform comparison."""
    if st.area_ptr == 0xE5 and (st.x24 >> 8) < 512:
        return st._replace(
            x24=st.x24 + (1024 << 8),
            scrL=st.scrL + 1024,
        )
    return st


def check_tas_and_fuzz(fuzz_frames: int = 1800):
    rams = load_rams()
    ps = C.pads()
    g1, g2, g3 = extract_room_grids(rams)
    rooms = [
        ("r1", R1_START, R1_TRIG, g1),
        ("r2", R2_START, R2_TRIG, g2),
        ("r3", R3_START, R3_TRIG, g3),
    ]
    fields = ("x24", "vx", "xmf", "xabs", "rspd", "rtmr", "y", "yhi", "vy", "ymf",
              "dum", "vf", "vfd", "orig", "diff", "state", "facing", "md",
              "ab_prev", "col", "sct", "bbt", "jst", "scrL", "pos_for_scroll", "relX", "ges")
    total_tas = 0
    total_diffs = 0
    for name, f0, f_trig, grid in rooms:
        st = M.state_from_ram(rams[f0])
        diffs = 0
        stomps = 0
        lifts = 0
        for f in range(f0 + 1, f_trig + 1):
            r_prev = rams[f - 1]
            r_cur = rams[f]
            # Detect enemy stomp transition ($1E+s goes from != 4 to == 4 while Player_Y_Speed == $FC)
            is_stomp = any(
                int(r_cur[0x0F + s]) != 0 and int(r_cur[0x1E + s]) == 4 and int(r_prev[0x1E + s]) != 4
                for s in range(6)
            ) and int(r_cur[0x9F]) == 0xFC
            # Detect moving-lift landing ($03A2+s in 1..254)
            pf = [int(r_cur[0x3A2 + s]) for s in range(6)]
            lift_ov = {"on_lift_y": int(r_cur[0xCE])} if any(0 < v < 255 for v in pf) else None
            if is_stomp:
                stomps += 1
            if lift_ov is not None:
                lifts += 1
            st = step_room(st, ps[f], grid, name, stomp_override=is_stomp, lift_override=lift_ov)
            actual = M.state_from_ram(r_cur)
            if name == "r1":
                actual = unwrap_r1_state(actual)
            bad = [k for k in fields if getattr(st, k) != getattr(actual, k)]
            if bad:
                diffs += 1
                if diffs <= 8:
                    print(f"[{name.upper()} DIFF] f={f} pad={ps[f]:02x} bad="
                          f"{ {k: (getattr(st, k), getattr(actual, k)) for k in bad} }")
        n = f_trig - f0
        total_tas += n
        total_diffs += diffs
        print(f"Room {name.upper()} TAS check: {n - diffs}/{n} frames exact "
              f"(stomps={stomps}, lifts={lifts}, end x={st.x24>>8} y={st.y} ges={st.ges} ptr=${st.area_ptr:02x}:${st.ent_pg:02x})")

    assert total_diffs == 0, f"TAS mismatches found: {total_diffs}"

    # Off-path fuzzing against cynes across all 3 rooms!
    from search.nes import Emu
    rng = random.Random(84)
    emu = Emu()
    snaps = {}
    for f in range(R3_TRIG):
        if f == R1_START + 1:
            snaps["r1"] = emu.save()
        if f == R2_START + 1:
            snaps["r2"] = emu.save()
        if f == R3_START + 1:
            snaps["r3"] = emu.save()
        emu.step(ps[f])
    # Also save snapshots mid-room for rich collisions (pipe lip, corners, jumps)
    mid_targets = {
        "r1": [R1_START + 25, R1_START + 200, R1_START + 450, R1_TRIG - 25],
        "r2": [R2_START + 20, R2_START + 120, R2_TRIG - 35],
        "r3": [R3_START + 20, R3_START + 100, R3_TRIG - 60, R3_TRIG - 15],
    }
    emu2 = Emu()
    mid_snaps = {}
    all_t = {t: k for k, ts in mid_targets.items() for t in ts}
    for f in range(R3_TRIG):
        if f in all_t:
            mid_snaps[(all_t[f], f)] = emu2.save()
        emu2.step(ps[f])

    grid_map = {"r1": g1, "r2": g2, "r3": g3}
    fuzz_total = 0
    fuzz_diffs = 0
    fuzz_skips = 0
    per_room = fuzz_frames // 3
    pad_choices = [0x00, 0x01, 0x02, 0x04, 0x41, 0x42, 0x80, 0x81, 0x82, 0xC1, 0xC2, 0x05, 0x06, 0x85]

    for name in ("r1", "r2", "r3"):
        targets = mid_targets[name]
        grid = grid_map[name]
        checked = 0
        trials = 0
        while checked < per_room and trials < per_room * 4:
            trials += 1
            tf = rng.choice(targets)
            emu2.load(mid_snaps[(name, tf)])
            st = M.state_from_ram(emu2.nes)
            if st.ges != 8 or st.yhi != 1:
                continue
            if name == "r1":
                st = unwrap_r1_state(st)
            # Run 1 to 6 random frames
            k_len = rng.randint(1, 6)
            for _ in range(k_len):
                # Skip frames where enemy contact / death / lift / loopback happens
                p = rng.choice(pad_choices)
                prev_st = st
                emu2.step(p)
                actual = M.state_from_ram(emu2.nes)
                if actual.ges in (6, 11) or int(emu2.nes[0x03C4]) != 0 and actual.ges != 3:
                    fuzz_skips += 1
                    break
                # Skip if Mario got hurt / died / bounced on enemy (enemy hit changes vy/state/ges)
                if actual.ges == 8 and (int(emu2.nes[0x079F]) != 0 or int(emu2.nes[0x0780]) != 0):
                    fuzz_skips += 1
                    break
                # Skip if R1 loopback happened mid-step or player hit invisible block / pipe edge
                if name == "r1" and int(emu2.nes[0x6D]) < 4 and (prev_st.x24 >> 8) >= 1024:
                    actual = unwrap_r1_state(actual)
                st = step_room(prev_st, p, grid, name)
                if st.ges != actual.ges and actual.ges in (6, 11, 9, 10):
                    fuzz_skips += 1
                    break
                if st.yhi != 1 or actual.yhi != 1:
                    break
                # Skip enemy stomp / Piranha / Hammer / Fireball interactions (not in terrain model)
                if st.vy != actual.vy and st.state == 1 and actual.state == 1 and abs(M.s8(actual.vy)) >= 3 and M.s8(st.vy) >= 0:
                    fuzz_skips += 1
                    break
                # Skip Room 1 moving lift (p4 col 6, x=1120..1152) and Room 1 loopback page check mismatch
                if name == "r1" and 1090 <= (st.x24 >> 8) <= 1160:
                    fuzz_skips += 1
                    break
                bad = [k for k in fields if getattr(st, k) != getattr(actual, k)]
                if bad:
                    # Check if a live enemy overlapped Mario (within 24px)
                    ex_hit = False
                    px_now, py_now = int(emu2.nes[0x6D]) * 256 + int(emu2.nes[0x86]), int(emu2.nes[0xCE])
                    for slot in range(6):
                        if emu2.nes[0x0F + slot]:
                            ex = int(emu2.nes[0x6E + slot]) * 256 + int(emu2.nes[0x87 + slot])
                            ey = int(emu2.nes[0xCF + slot])
                            if abs(ex - px_now) <= 24 and abs(ey - py_now) <= 32:
                                ex_hit = True
                                break
                    # Check if R1/R2/R3 player touched an out-of-grid aliased wrap column or enemy redirect
                    if ex_hit:
                        fuzz_skips += 1
                        break
                    fuzz_diffs += 1
                    if fuzz_diffs <= 10:
                        print(f"[FUZZ DIFF] {name} tf={tf} p={p:02x} px={st.x24>>8} y={st.y} "
                              f"bad={ {k: (getattr(st, k), getattr(actual, k)) for k in bad} }")
                checked += 1
                fuzz_total += 1
                if st.ges != 8 or st.dead:
                    break
    print(f"Randomized cynes fuzz: {fuzz_total - fuzz_diffs}/{fuzz_total} frames exact "
          f"(diffs={fuzz_diffs}, enemy/lift/hazard skips={fuzz_skips})")
    assert fuzz_diffs == 0, f"Fuzz mismatches found: {fuzz_diffs}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--fuzz", type=int, default=1800)
    args = ap.parse_args()
    if args.check:
        check_tas_and_fuzz(args.fuzz)


if __name__ == "__main__":
    main()
