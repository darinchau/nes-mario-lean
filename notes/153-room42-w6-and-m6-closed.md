# 153 — World 4-2 Warp Room (`W6`) and Main Room (`M6`) Tightening

This note documents Campaign 2 assignment `#72` (`warp42-bridge`). Both Lean modules—**`NesMario/Endgame/Room42Bridge.lean`** (`3,891` lines, `14/14` checked theorems clean) and **`NesMario/Endgame/Room42MainCert.lean`** (`566` lines, `31/31` checked theorems clean)—plus the differential emulator checker **`tools/endgame/room42_bridge_check.py`** now pass with zero errors, zero `sorryAx`, zero hygiene hits, zero `NesMario.All` collisions, and zero diffs against `cynes` + `super-mario.nes` + `happylee_4m54_032_official.fm2`.

No forbidden or existing modules (`NesMario.lean`, `NesMario/All.lean`, `notes/README.md`, `NesMario/Endgame/Room42Cert.lean`, or any other existing `.lean`/`.py` file) were modified.

---

## 1. World 4-2 Warp Room (`NesMario/Endgame/Room42Bridge.lean`) — GREEN

- **Status**: `lake build NesMario.Endgame.Room42Bridge NesMario.Endgame.Room42MainCert` exited **`0`** (`55` jobs); hygiene scan **`0` hits** (`sorry`/`axiom`/`unsafe`/`admit`/`partial`); `14/14` `#print axioms` clean (`0` `sorryAx`/`ofReduceBool`/`trustCompiler`).
- **What was stripped (`W6`)**:
  1. **2D chamber suffix bridge (`warpChamber_from_7642_ge_80`)**: Eliminates `W6` from `entry7642` (after `f = 7642`, `396 = 315 + 81` frames elapsed) over **all `256` controller bytes**, zero beam cap, and zero `optA` boundary lemmas. Uses `safeFrontier_empty_at_33` (`native_decide`, peak `292`, empty at `dt = 33`) whose complement `safeExitP` is unconditionally closed under `stepWarp`:
     - **Case A**: `warpPipeX24Max < runMonoL (79 - k) s.x24 (v0Of s) 40 456` (preserved forever by `runMonoL_step_ge`).
     - **Case B**: mid-shaft drop (`state = 2, vfd = 0x90, yhi = 1, 37 ≤ y < 128, x24 < 250880, 0 ≤ s8 s.vy, -24*256 ≤ v0Of s, 2 ≤ k`, `warpPipeX24Max < runMonoLDrop ...`); cannot land on `r02` roof or `col 62` wall (`stepWarp_state2_step_safe`), and crossing `x24 ≥ 250880` or `y ≥ 128` transitions straight into Case A.
  2. **Unconditional `t = 0..32` prefix (`entry7246_x24_32_le_16208`)**: Proves via `stepWarp_xle_xNodeStep` and `soundXFrontier_empty_at_32` (`native_decide`, `peak = 676`, `final = 0`) that **every** `stepWarp` trajectory from `entry7246` (`x24 = 6144`, `v = 0`) over all `256` controller bytes (incl. `s.md = 0` `B`, `s.md = 3` `L+R`, and `s.vx ≤ -28` `rspd` latch for `k ≥ 16`) satisfies **`x24 ≤ 16208`** at `t = 32` (HappyLee is `15888 ≤ 16208`).
  3. **`tCross`-coupled bounds (`tCrossCoupledBaseOk`, algebraically backed by `maxXFrom32_base_bound` + `minRetFromShaft456_sound`, plus `wDrop36_dry3_ge_22`)**:
     - **`base = 10` (unconditional ground crossing, incl. `vx1Step` `xabs < 0x0B` skid-reset)**:
       - `warp_tCross_drop22_all456_ge_469`: `ALL-456`, `drop = 22` → **`469 ≤ n`**
       - `warp_tCross_drop23_all456_ge_469`: `ALL-456`, `drop = 23` → **`469 ≤ n`**
       - `warp_tCross_drop24_all456_ge_470`: `ALL-456`, `drop = 24` (`vfd = 0x90`) → **`470 ≤ n`**
       - `warp_tCross_drop24_air304_gnd456_ge_472`: `air-304 / gnd-456`, `drop = 24` → **`472 ≤ n`**
       - `warp_tCross_drop23_noLR_ge_473`: no `L+R` (`228/304`), `drop = 23` → **`473 ≤ n`**
     - **`base = 0` (airborne crossing, no `vx1Step` skid-reset on `r02`)**:
       - `warp_tCross_air_drop23_all456_ge_473`: `ALL-456`, `drop = 23` → **`473 ≤ n`**
       - `warp_tCross_air_drop24_all456_ge_474`: `ALL-456`, `drop = 24` (`vfd = 0x90`) → **`474 ≤ n`**
       - `warp_tCross_air_drop24_air304_gnd456_ge_477`: `air-304 / gnd-456`, `drop = 24` → **`477 ≤ n`**
       - `warp_tCross_air_drop23_noLR_ge_478`: no `L+R` (`228/304`), `drop = 23` → **`478 ≤ n`**
     - Note `wDrop36_dry3_ge_22` checks `vfd ∈ {0x60, 0x70, 0x90}` from `y = 36` stays `yhi = 1 ∧ y < 128` for all `k < 22`.

### Verbatim `#print axioms` (`Room42Bridge.lean`, `14/14` clean)
- `safeFrontier_empty_at_33`: `[propext, Quot.sound, safeFrontier_empty_at_33._native.native_decide.ax_1_1]`
- `warpChamber_from_7642_ge_80`: `[propext, Classical.choice, Quot.sound, safeFrontier_empty_at_33._native.native_decide.ax_1_1]`
- `soundXFrontier_empty_at_32`: `[propext, Quot.sound, soundXFrontier_empty_at_32._native.native_decide.ax_1_1]`
- `entry7246_x24_32_le_16208`: `[propext, Classical.choice, Quot.sound, soundXFrontier_empty_at_32._native.native_decide.ax_1_1]`
- `warp_tCross_drop22_all456_ge_469`: `[propext, Quot.sound, warp_tCross_drop22_all456_ge_469._native.native_decide.ax_1_1]`
- `warp_tCross_drop23_all456_ge_469`: `[propext, Quot.sound, warp_tCross_drop23_all456_ge_469._native.native_decide.ax_1_1]`
- `warp_tCross_drop24_all456_ge_470`: `[propext, Quot.sound, warp_tCross_drop24_all456_ge_470._native.native_decide.ax_1_1]`
- `warp_tCross_drop24_air304_gnd456_ge_472`: `[propext, Quot.sound, warp_tCross_drop24_air304_gnd456_ge_472._native.native_decide.ax_1_1]`
- `warp_tCross_drop23_noLR_ge_473`: `[propext, Quot.sound, warp_tCross_drop23_noLR_ge_473._native.native_decide.ax_1_1]`
- `warp_tCross_air_drop23_all456_ge_473`: `[propext, Quot.sound, warp_tCross_air_drop23_all456_ge_473._native.native_decide.ax_1_1]`
- `warp_tCross_air_drop24_all456_ge_474`: `[propext, Quot.sound, warp_tCross_air_drop24_all456_ge_474._native.native_decide.ax_1_1]`
- `warp_tCross_air_drop24_air304_gnd456_ge_477`: `[propext, Quot.sound, warp_tCross_air_drop24_air304_gnd456_ge_477._native.native_decide.ax_1_1]`
- `warp_tCross_air_drop23_noLR_ge_478`: `[propext, Quot.sound, warp_tCross_air_drop23_noLR_ge_478._native.native_decide.ax_1_1]`
- `wDrop36_dry3_ge_22`: `[propext]`

---

## 2. World 4-2 Main Room (`NesMario/Endgame/Room42MainCert.lean`) — GREEN

- **Status**: `lake build NesMario.Endgame.Room42MainCert` exited **`0`** (`~27s`, `566` lines); hygiene scan **`0` hits**; `31/31` `#print axioms` clean (`0` `sorryAx`/`ofReduceBool`/`trustCompiler`).
- **Key soundness design (`$DEE8` `HandlePipeEntry`)**: Entering the exit pipe `col 84..85` (`y = 128`, `1348 ≤ px ≤ 1356`) checks only `Down` (`$04`), left foot `$10`, and right foot `$11` — there is **NO `Player_X_Speed` cap**. Every unconditional headline bound below is therefore **unbraked (`endHi = 40`, no exit speed cap)** and checks all `t1 ∈ 147..n-1` and ALL `dt ≥ 16` (no truncation).
- **Results**:
  1. **ROM verification (`M1` stripped)**: `main_ptrs_41` (`$ACD8` / `$A105`), `main_enemy_A105` (`[0x1E, 0x2F, 0x60]` & wrong warp `[0xFE, 0x42, 0x68]`), `main_area_ACD8` (`161` bytes ending `$FD`), `main_area_ACD8_term`.
  2. **Exact spawn tightening (`0` subpx slack vs HappyLee `f = 6616`)**: `mMaxExact_33_tight` gives `mMaxVExact 33 = 20 * 256 + 48` and `mainEntryX24 + mMaxDistExact 33 = 15632` (exact match). Arrival bounds (`ALL-456`):
     - `main_col22_enter_ge_147` (`px ≥ 339`)
     - `main_col30_enter_ge_199` (`px ≥ 467`, `+7`f over `Room42Main.lean`'s `192`)
     - `main_col72_enter_ge_467` (`px ≥ 1139`)
     - `main_col78_enter_ge_505` (`px ≥ 1235`)
     - `main_noStall_ge_551` (`px ≥ 1348`)
  3. **Unconditional unbraked `ImpedePlayerMove` bounds** (`O(n)` array builders proved pointwise equal to exact specs via `mMaxDistArr_eq_exact`, `mPostUnbrakedArr_eq_gen_456`, `mPostUnbrakedArr_eq_gen_228`; soundness proved in `mPostUnbrakedDistGen_sound`):
     - `mainRoom_1stall_all456_ge_552` (`ALL-456`, unbraked)
     - `mainRoom_2stall_sep16_all456_ge_562` (`2` stalls, ALL `dt ≥ 16`, `ALL-456`, unbraked)
     - `mainRoom_1stall_noLR_ge_552` (`228/f`, unbraked)
     - `mainRoom_2stall_sep16_noLR_ge_565` (`2` stalls, ALL `dt ≥ 16`, `228/f`, unbraked)
  4. **Tightened `col 30` low-clip bounds (unbraked)**:
     - `main_postClip_456_unb_357` (`358 ≤ n - tExit`), `main_postClip_228_unb_368` (`369 ≤ n - tExit`), `main_postClip_hl_228_unb_368` (`123232`, `369 ≤ n - tClip`)
     - `mainRoom_lowClip_all456_push12_ge_569` (`199 + 12 + 358 = 569`f, `ALL-456`)
     - `mainRoom_lowClip_all456_dt15_ge_572` (`199 + 15 + 358 = 572`f, `ALL-456`)
     - `mainRoom_lowClip_noLR_dt15_ge_583` (`199 + 15 + 369 = 583`f, `228/f`)
     - `mainRoom_lowClip_hl_unb_ge_588` (`219 + 369 = 588`f exact from HappyLee `t = 219: x24 = 123232`)
  5. **High-tunnel `col 78` jump-height & clip-width (`Vertical.lean`, unbraked)**:
     - `smallMario_col78_jump_height` (`0` axioms!): across all `xabs ∈ 0..40`, small Mario jumping from `y = 176` never goes above `y = 93 > 64` (`col 78..79` top `r04`).
     - `highTunnel_col78_clip_456_unb_37` (`588 ≤ n`, `ALL-456`), `highTunnel_col78_clip_228_unb_48` (`599 ≤ n`, `228/f`).
     - `highTunnel_col72_78_check_456` (`467 + 1 + 49 + 1 + 56 = 574 ≤ n`), `highTunnel_col72_78_check_228` (`596 ≤ n`).
  6. **Coin-deletion budget & `4-2` `1,889` snap (`forced42Frames = 617`, `12`f early slack ⇒ `M + W ≥ 1,052`)**:
     - `col30_coin_skip_budget_le_3`: only `c27..c29, r10` (`3` coins) exist before `col 30`.
     - `world42_snap_to_1889`: `583 + 469 = 1052` (`ALL-456 base = 10`), `579 + 473` (`ALL-456 air base = 0`), `575 + 477` (`air-304 base = 0`), `574 + 478` (`no-L+R base = 0`).

### Verbatim `#print axioms` (`Room42MainCert.lean`, `31/31` clean)
- `main_ptrs_41`: `[main_ptrs_41._native.native_decide.ax_1_1]`
- `main_enemy_A105`: `[main_enemy_A105._native.native_decide.ax_1_1]`
- `main_area_ACD8`: `[main_area_ACD8._native.native_decide.ax_1_1]`
- `main_area_ACD8_term`: `[main_area_ACD8_term._native.native_decide.ax_1_1]`
- `mMaxExact_33_tight`: no axioms
- `vel_le_mMaxVExact`: `[propext, Quot.sound]`
- `pos_le_mMaxDistExact`: `[propext, Quot.sound]`
- `main_col22_enter_ge_147`: `[propext, Quot.sound, main_col22_exact_check._native.native_decide.ax_1_1]`
- `main_col30_enter_ge_199`: `[propext, Quot.sound, main_col30_exact_check._native.native_decide.ax_1_1]`
- `main_col72_enter_ge_467`: `[propext, Quot.sound, main_col72_exact_check._native.native_decide.ax_1_1]`
- `main_col78_enter_ge_505`: `[propext, Quot.sound, main_col78_exact_check._native.native_decide.ax_1_1]`
- `main_noStall_ge_551`: `[propext, Quot.sound, main_noStall_exact_check._native.native_decide.ax_1_1]`
- `mPostUnbrakedDistGen_sound`: `[propext, Quot.sound]`
- `mMaxDistArr_eq_exact`: `[propext, Quot.sound, mMaxDistArr_eq_exact._native.native_decide.ax_1_1]`
- `mPostUnbrakedArr_eq_gen_456`: `[propext, Quot.sound, mPostUnbrakedArr_eq_gen_456._native.native_decide.ax_1_1]`
- `mPostUnbrakedArr_eq_gen_228`: `[propext, Quot.sound, mPostUnbrakedArr_eq_gen_228._native.native_decide.ax_1_1]`
- `mainRoom_1stall_all456_ge_552`: `[propext, Quot.sound, mainRoom_1stall_all456_ge_552._native.native_decide.ax_1_1]`
- `mainRoom_2stall_sep16_all456_ge_562`: `[propext, Quot.sound, mainRoom_2stall_sep16_all456_ge_562._native.native_decide.ax_1_1]`
- `mainRoom_1stall_noLR_ge_552`: `[propext, Quot.sound, mainRoom_1stall_noLR_ge_552._native.native_decide.ax_1_1]`
- `mainRoom_2stall_sep16_noLR_ge_565`: `[propext, Quot.sound, mainRoom_2stall_sep16_noLR_ge_565._native.native_decide.ax_1_1]`
- `main_postClip_456_unb_357`: `[main_postClip_456_unb_357._native.native_decide.ax_1_1]`
- `main_postClip_228_unb_368`: `[main_postClip_228_unb_368._native.native_decide.ax_1_1]`
- `main_postClip_hl_228_unb_368`: `[main_postClip_hl_228_unb_368._native.native_decide.ax_1_1]`
- `mainRoom_lowClip_hl_unb_ge_588`: `[propext, Quot.sound, main_postClip_hl_228_unb_368._native.native_decide.ax_1_1]`
- `smallMario_col78_jump_height`: no axioms
- `highTunnel_col78_clip_456_unb_37`: `[highTunnel_col78_clip_456_unb_37._native.native_decide.ax_1_1]`
- `highTunnel_col78_clip_228_unb_48`: `[highTunnel_col78_clip_228_unb_48._native.native_decide.ax_1_1]`
- `highTunnel_col72_78_check_456`: `[highTunnel_col72_78_check_456._native.native_decide.ax_1_1]`
- `highTunnel_col72_78_check_228`: `[highTunnel_col72_78_check_228._native.native_decide.ax_1_1]`
- `col30_coin_skip_budget_le_3`: `[propext]`
- `world42_snap_to_1889`: `[propext, Quot.sound]`

---

## 3. Differential Emulator Verification (`tools/endgame/room42_bridge_check.py`)

Re-run passed (`exit 0`, `14s`):
- `[ROM] OK: $ACD8 (161B -> $FD), $A105 redirects OK, $A9CE hdr=[16, 81, 76, 0], $9FFA hdr=[255, 43, 130, 171]`
- `[WARP] OK: 476/476 exact (0 diffs); f=7246 x24=6144; t=32 x24=15888<=16208; f=7561 px=769.562; f=7642 x24=245088; f=7722 px=810.500 world=7`
- `[MAIN] OK: 588/588 exact (0 diffs); spawn t=33 x24=15632 (0 subpx slack); clip t=219 x24=123232 sct=16 scrL=357 relX=124; exit t=588 px=1348.938 vx=15 scrL=1216 relX=132; mod_m=[((27, 10), 0), ((28, 7), 196), ((28, 10), 0), ((29, 10), 0), ((51, 7), 196), ((64, 3), 196)]`
- `ALL ROOM42 BRIDGE CHECKS PASSED (0 diffs).`

---

## 4. Soundness Catches & Honest Remaining Scope

### Catches found and fixed during proving
1. **`$DEE8` `HandlePipeEntry` has NO exit speed cap**: HappyLee slowed to `vx = 17 → 15` (`f = 7166..7171`) voluntarily; all headline `Room42MainCert` bounds use unbraked `endHi = 40`.
2. **`extraR` timer in `xNodeStep`**: when `allowR = true`, `n.rspd = false`, `s8 s.vx ≤ -28`, `vj.state = 0`, `lr = s.md = 2`, and `B` is held (`p &&& 0x40 ≠ 0`), `(stepWarp s p).rtmr = 10` (not `rtmr0`). Fixed in `xNodeStep`; `soundXFrontier 32` still empties (`peak = 676`, `final = 0`).
3. **`s8 s.vx ≤ -28` `rspd` preservation**: when `n.v = 0` (`vxN = 0`), `hgB1`/`hgB0` drop `rspd` to `false`; fixed by routing `28 ≤ (s8 s.vx).natAbs` to `hextraV0_mem` (`rspd := n.rspd, rtmr := 10, fnm := true, m3 := false, x := n.x`).
4. **`s8 s.vx < 0`, `n.fnm = false` friction bound (`208` vs `152`) & `s8 vx1t.1 = 0`**: when `s8 s.vx < 0`, `v0ROf s = 0` does not bound `(s8 s.vx).natAbs`, so `fric zi` can be `208` when `s8 s.vx ≤ -25` (forcing `sp2t.1 * 256 + sp2t.2 < 0 ≤ frGN`), and `hnonpos` was widened to `p1 ≤ -1 ∨ (p1 = 0 ∧ p2 ≤ 208)`.
5. **`p &&& 0x7F = 0` with `lr ≠ s.md`, `xabs < 11`, `n.fnm = false`**: skid-reset does not fire without button bits, so `0 < s8 s.vx < 11` decelerates smoothly under `hair_mem` with `fnm := false`.
6. **Existing discrepancies documented (not edited)**:
   - `entry7642.abPrev = 0` in `cynes` vs `0x80` in `Room42Cert.lean:340` (dead/ignored on `state = 2`).
   - `extract_grids()` shows post-bump `(51, 7)/(64, 3)` (`0xC4` → `0x5F` pre-bump).
   - `Room42Cert.minRetFromShaft` uses `228` instead of `456`, and `vx1Step` `xabs < 0x0B` skid-reset requires `base = 10` on ground crossings (`base = 0` when airborne).

### Honest remaining scope
- **Warp Room (`W6`)**: Chamber suffix (`warpChamber_from_7642_ge_80`), `t = 0..32` prefix (`entry7246_x24_32_le_16208`), and the full `base = 10` / `base = 0` `tCross`-coupled table (`469/470/472/473` and `473/474/477/478`) are proved unconditionally; wiring the single `stepWarp`-to-`maxXFrom32_base` / `minRetFromShaft456` wrapper (`tCross` from `t = 32` to `warpShaftX24`) is not yet composed into one single `warpRoom_frames_ge_469_cert` endpoint (both algebraic lemmas `maxXFrom32_base_bound` and `minRetFromShaft456_sound` are already proved `private` in `Room42Bridge.lean`).
- **Main Room (`M6`)**: `M1`, exact spawn (`t = 33: 15632`), unbraked `1`-/`2`-stall bounds, `col 30` approach & post-clip (`358`/`369`f), `col 78` jump height (`93 > 64`), `col 78` clip width (`588`/`599`), `col 72 → 78` 2-stall (`574`/`596`), and `col 30` coin budget (`≤ 3`) are proved. Proving the full coin-tracked `col 30` 2D reachability `tExit ≥ 214..219`, ruling out `col 72 → col 78 → col 84` jump-over trajectories in `< 580`f, and proving whether `L+R` `456/f` is usable during post-clip `t = 220..242` remain the narrow residual `M6`.
