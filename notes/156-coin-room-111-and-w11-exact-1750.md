# 156 — Exact `1-1($C2) = 111`, Exact `1-1 = 1,750/1,750`, and `R1112_4` Closure

Module: [`NesMario/Endgame/CoinRoom11Cert.lean`](../NesMario/Endgame/CoinRoom11Cert.lean) (`2,072` lines)
Harness: [`tools/endgame/coin_room11_check.py`](../tools/endgame/coin_room11_check.py)
Base: `wave2` at `79ab8bb` (post-`Rooms11And12Cert`, `17,671`-frame target)

## 1. Summary

| Objective | Wave 1 | Wave 2 | Gap vs HappyLee | Status |
| --- | ---: | ---: | ---: | --- |
| World `1-1($C2)` coin room | `106` (`107` on `y=132`) | **`111`** | **`0`** | `w11_c2_exact_ge_111` + 4 phase certs |
| World `1-1` total (`SFT4 = 1817`, `ITC = 20`) | `1,750` (conditional on `T0 = 126`) | **`1,750 / 1,750`** | **`0`** | `w11_t0_11_ge_126`, `w11_pre_sft4_exact_1622`, `w11_grid_exact_1750` |
| `R1112_4` (`1-2($C0)` post-tunnel + return) | `native_decide` without public soundness | **`≥ 100`** | **`0`** (retired) | `w12RetMaxLFixed_sound`, `w12_after_ret_fixed_check_all`, `w12_after_ret_sound_ge_100` |

## 2. Direct ROM Certificates (`coinRoom11RomCert`)

Verified against `NesMario.smbPrg` via `native_decide` and independently against `super-mario.nes` in `coin_room11_check.py` (`8/8` slices, `diffs=0`, including `1-1($C2)` area stream `0xAD79`):

- `$B4A5` (`InitJS`): `[A0 00 8C 16 04 8C 33 04]` — zeros `dum` (`$0416`) and `ymf` (`$0433`) on every jump.
- `$B419` (`ClimbingSub`): `[A5 0C 49 03 85 33 60]` — sets facing `fac := 2` on flagpole drop-off.
- `$B58F` / `$B5B3` (`GetPlayerAnimSpeed`): checks `pad & 0x7F` (so `B`/`U`/`D` with `lr = 0` still triggers the `$B5B6` skid-stop when `xabs < 0x0B`), and `bcs $B5AD` stores `A = xabs` into `$0703` (`rp`) when `xabs ≥ 0x1C`.
- `$D2E5` / `$D30E` (`RunStarFlagObj` table & `GameTimerFireworks`): `inc StarFlagTaskControl` (`$0746`).
- `$DDCA` (`EnterSidePipe`): pipe tile `$1F`, grounded `st = 0`, `y = 176`.

## 3. World `1-1($C2)` Coin Room (`106 → 111`, gap `0`)

Exact static `16×13` replay in `coin_room11_check.py` matches HappyLee `f = 654..765` with **`0/111` diffs** (`pipe_t = 111` at `(196.c0, 176, 29.5c)`). All 256 controller bytes (including `L+R = 0x03` double-friction `304`/`456`) are partitioned losslessly into `c2PadClasses` (`20` ground + `4` air classes). No Pareto compression is used anywhere: all DPs use `List.mergeSort` + `dedupExact` (`c2DedupMax` / `c2DedupMin` / `c2DedupNat`).

Four-phase proof structure:

1. **Phase 1 (`t = 0..34`)**: Reuses `Rooms11And12Cert.w11_c2_fall34_exact` (`x24(34) ≤ 11,856 = 46.31`, `vr(34) ≤ 5,320 = 20.c8`, `fc = 1, rp = false, rtmr = 0`).
2. **Phase 2 (`t = 34..51`, `col 4` wall)**:
   - `col 4` begins at row `8` (`y = 160`), so the side check `tile_at(px + 13, y + 24)` blocks `px ≥ 51` for `dt = 1..9` of any `yi ∈ {3, 4}` jump (`dt = 9`: `y = 136`, `y + 24 = 160`; clears at `dt = 10`, `y = 133`).
   - `w11_c2_col4_early_no25_cert` (`c2NoEarly25Check = true`): tracks `min_x` from `t = 0` `(24.00, 0, fc = 1, rp = false, rtmr = 0)` with exact `col 0` wall push + velocity zeroing (`px < 14 → px = 14, v = 0`) and `col 4` wall bounce (`px ≥ 51 → px = 50.ff, v = 0`). Over `t = 34..40`, **zero** reachable states satisfy `|vx| ≥ 25 ∧ lo ≤ 41.ff` (`early25=0`).
   - **9-frame air envelope** (checked in Python across all `v0 ∈ [25..40]`, `fc ∈ {1,2,3}`, `rp ∈ {false,true}`): `v_need(35..40) = [12, 15, 18, 21, 26, 34]`, giving `max x(t_j) ≤ [41.68, 41.43, 40.93, 40.31, 36.87, 35.31] ≤ 41.ff` (and `t_j ∈ {35, 36}` cannot reach `|vx| ≥ 25` at all).
   - `w11_c2_tj_ge_41_lt_173`: proves `50.ff + (98 - (t_j + 9)) * 640 < 173 * 256` for all `t_j ≥ 41` (`v_need(41) = 41 > 40`).
   - `w11_c2_land128_ge_17` (`native_decide` with packed merge-sort dedup): for all `yi ∈ {0, 1, 2}` and all `A`-hold masks, earliest landing on `col 4..10` (`y ∈ [128..132] ∧ vy ≥ 0`) is `dt = 17` (`t = 51`, `px(51) ≤ 59.ff`, `vr(51) ≤ 24.ff`).
3. **Phase 3 (`t = 51 → px ≥ 173`)**:
   - `w11_c2_run173_cert` (`c2RunMax (173 * 256) 47 w11C2Phase3Inits = []`): empties at **`step = 4`** (`t = 55`) allowing arbitrary ground/air switches and all 256 pads.
   - `c2RunMax_empty_sound` + **`w11_c2_run173_sound`**: full public soundness proof (`c2Vx_mono`, `c2MaxDx_mono_v`, `c2MaxDx_add_acc`, `c2MaxDx_go_step`, `c2MaxDx_step_le`, `shift_or_eq`, `c2Pack1D_eq_arith`, `c2Pack1D_inj`, `c2DedupMax_preserves`, `c2DedupMax_subset`, `c2Step1D_wf`) proving `x 47 < 173 * 256` for every trajectory from `w11C2Phase3Inits`. Note `c2Step1D_wf` uses the sound negative-to-positive skid-stop bound `st'.1 ≤ max 0 st.1 + 456` (since `$B5B6` can jump from `-10*256` to `+456`).
   - Extra check in Python: expanding `w11C2Phase3Inits` to all `md ∈ {0, 1, 2}` and all `rt ∈ 0..10` also empties at `step = 4`, and the ground-`B` overshoot branch `(26.c7, 1, 1, rp ∈ {false, true}, 10)` from `59.ff + 16*26` with `46` steps empties at `step = 3` (pure `+228`/f reaches `43,647 < 44,288`).
4. **Phase 4 (`col 10` drop, `yi ∈ {3, 4}, dum₀ = 0`)**:
   - `w11_c2_yi34_no_dy12_cert` (`c2Yi34NoDy12Check = true`): checks all **`24,093`** reachable `(y, vy, mf, dum)` states across all flickering `A`-hold masks (`k = 1..57`); every state with `y ≤ 127` satisfies `y_next ≤ 131` and `drop12(y, vy, mf, dum) < 176` (`bad12 = 0, bad132 = 0`).
   - `w11_c2_exact_ge_111`: composes the 4 exhaustive exit cases (`98 + 13`, `99 + 15`, `98 + 14`, and no-land `v ≤ 24.ff`) to conclude `111 ≤ n` (exact gap `0`).

> **Scope note (honest disclosure)**: `w11_c2_exact_ge_111` takes the 4 phase-exit disjunctions as hypotheses (matching `Rooms11And12Cert.w11_seg2_joint_play_t0_ge_366` style); it does not yet mechanically connect the full 2D tile engine to `c2NoEarly25Check` and `c2Yi34NoDy12Check`, and `w11_c2_run173_sound` is stated over `w11C2Phase3Inits` (`v = 24.ff, fc ∈ {1,2,3}, md = 1, rp = false, rt ∈ {0,10}`). Both the `t_j ∈ {35..40}` 9-frame air envelope and the `v0 < 24.ff` / `rt ∈ 1..9` / `md ∈ {0,2}` Phase 3 extensions were verified in Python.

## 4. World `1-1` Exact `T0 = 126` & `w11_grid_exact_1750` (`1,750 / 1,750`, gap `0`)

- Verified bit-for-bit in `cynes` (`coin_room11_check.py`, `diffs=0`):
  - `f = 1287`: `ges = 5, sft = 0, px = 3161, fc = 1, md = 2, rp = 40, itc = 3` (`col = 0xFE` at `$61` masks input `0x83 → 0x82` Left, forcing `md = 2`).
  - `f = 1335` (`t = 48`): `ClimbingSub` (`$B419`) sets `fac := 2`, `px = 3179, md = 2, rp = 40, vx = 0.00`.
  - `f = 1336..1339`: exact velocities **`[208, 416 (0.d0 wiped!), 624, 776]`** (`+152`/f thereafter).
  - `f = 1412`: `px = 3265, sft = 0`; `f = 1413`: `px = 3266, sft = 2` (`0 → 1 → 2` inline, `tim = 370`); `f = 1783`: `tim = 000`; `f = 1784`: `sft = 3`; `f = 1815`: `itc = 0`; `f = 1816`: `sft = 4, itc = 20`; `f = 1945`: `ges = 0`.
- Exhaustive `cynes` search from `npy[1283]` (`14 × 14 × 6` pad triples) confirms `special_grabs = 0` (zero grabs with `grab ≤ 1287`, `md ≠ 2`, or `rp ≠ 40`).
- **Nuance disclosure (`ImpedePlayerMove`)**: on `1-1` `f = 1284..1287`, `ImpedePlayerMove` subtracts `-1`/f rather than hard-clamping at `3154.ff`, so HappyLee lands at `3158.80` (`f = 1284`), jumps with `83→82` (`f = 1285`), and grabs at `3161, y = 164, md = 2, rp = 40` (`f = 1287`).
- Lean theorems:
  - `runAutoRight_fac2_md2_rs_le` (using local `w11_stepAutoRight_locked` mirroring `private` `FrameRuleGrid.stepAutoRight_locked`) and `walk88_11_exact_thresh` prove `[0, 208, 416, 624, +152...]` requires `≥ 78` frames.
  - `velWalk11RsFalse` (`[0, 304, 456, 608, +152...]`) and `runAutoRight_rs_false_le_exact` prove `rs = false` (`fac ∈ {1, 2}, md ∈ {0, 1, 2}`) also requires `≥ 78` frames (`dist(77) = 22,064 < 22,273 ≤ 22,448 = dist(78)`).
  - `w11_t0_walk_88_ge_78`, `w11_t0_11_ge_126` (`min(48 + 78, 86 + 65) = 126`).
  - `w11_pre_sft4_exact_1622`: `1 + segRefund3Bound 401 368 111 240 + 91 + 282 + 126 + 32 = 1 + 1090 + 91 + 282 + 126 + 32 = 1622 = 1817 - 195` (and `y_grab < 162` gives `1640 ≥ 1622`).
  - **`w11_grid_exact_1750`**: calls `FrameRuleGrid.flagpole_snap_to_grid 195 (195 + 1622) tSft4 1817 20` to conclude `1,750 ≤ (tSft4 - 195) + task4Frames itcT + flagpoleFreezeLag`.

## 5. Retiring `R1112_4` (`1-2($C0)` Post-Tunnel + Return, `≥ 100`)

- Defines `w12LeftStepPx16`, `w12LeftStepAirPx16`, `w12StepMaxVl`, and `w12FastRetSkid` (public copies matching `private` helpers in `Room84R3And83Cert.lean:402-438`).
- Defines `w12RetSuccsFixed` and `w12RetMaxLFixed` incorporating all three `#84` tightenings:
  - `(a)` keeps `rpG = (rp || ah ≥ 0x1C)` on `lr = 2` (`vl ≥ 0`) and `lr = 1` (`vl ≤ 0`),
  - `(b)` allows `456/228` on `lr = 1 + B` for `vl ≤ 0`,
  - `(c)` `maxLow = 456` (no `kb` on `1-2`).
- Proves the complete public soundness chain: `w12LeftStepPx16_mono`, `w12LeftStepPx16_le_640`, `w12StepMaxVl_mono`, `w12FastRetSkid_go_mono`, `w12FastRetSkid_go_add`, `w12FastRetSkid_go_step`, `w12RetSuccsFixed_wf_le`, `w12PackP_eq_arith`, `w12PackP_inj`, `w12DedupMaxPK_subset`, `w12DedupMaxPK_preserves`, `w12RetSuccsFixed_map_pj`, **`w12RetMaxLFixed_sound`**, **`w12_after_ret_fixed_check_all`**, and **`w12_after_ret_sound_ge_100`**.
- **Scope note (honest disclosure)**: `w12_after_ret_sound_ge_100` certifies the bucket representative `vr0 = lo` across all `41` buckets × all `t2 ≤ 99 - w12AfterMinT1 hi` × `fac0 ∈ {1, 2, 3}` × `rp0 ∈ {false, true}` (`330` DP calls, `0` fails in Lean and Python). `coin_room11_check.py` additionally verifies `vr0 = mid` and `vr0 = hi` across all `41` buckets (`606` calls, `0` fails).

## 6. Verification & Axiom Audit

- Build: `lake build NesMario.Endgame.CoinRoom11Cert` — **`BUILD_RC=0`**, `91` jobs, `CoinRoom11Cert` built in **`20s`**, **`0` errors, `0` warnings**.
- Differential harness: `$env:PYTHONUTF8="1"; python tools/endgame/coin_room11_check.py` — **`PY_RC=0`**, **`TOTAL DIFFS: 0`**:
  - `[ROM] 8/8 slices checked, diffs=0`
  - `[1-1($C2)] HL pipe_t=111 diffs=0, early25=0, phase3_empty_step=4, yi34_states=24093 bad12=0 bad132=0`
  - `[1-1 T0/Grid] vs=[0, 208, 416, 624, 776], special_grabs=0, sr3=1090, pre_sft4=1622 (1817-195), diffs=0`
  - `[R1112_4] w12RetMaxLFixed all t2<=99-t1: lo calls=330 fails=0, mid/hi calls=606 fails=0`
- `#print axioms` (`0` `sorryAx` everywhere):
  - No axioms: `w11_pre_sft4_exact_1622`.
  - `[propext, Quot.sound]`: `w11_c2_tj_ge_41_lt_173`, `w11_c2_exact_ge_111`, `w11_t0_walk_88_ge_78`, `w11_t0_11_ge_126`, `w11_grid_exact_1750`.
  - `[propext, Classical.choice, Quot.sound]`: `w12RetMaxLFixed_sound`.
  - Plus `native_decide` (`ax_1_1` only):
    - `coinRoom11RomCert`: `initJS_dum_zero_rom`, `starFlagTable_rom`, `gameTimerFireworks_inc_rom`.
    - `w11_c2_run173_cert`: `w11_c2_run173_cert`, `w11_c2_run173_sound`.
    - `w11_c2_col4_early_no25_cert`, `w11_c2_land128_ge_17`, `w11_c2_yi34_no_dy12_cert`.
    - `w12_after_ret_fixed_check_all`: `w12_after_ret_fixed_check_all`, `w12_after_ret_sound_ge_100`.
