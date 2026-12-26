# 147 — Exact `AutoControlPlayer` Task-0 Walk, World 8-2 Impossibility, and Headline Ladder V3

Status: **complete**. Delivers:

- [NesMario/Endgame/Task0CastleWalk.lean](../NesMario/Endgame/Task0CastleWalk.lean) — ROM-certified formalization of `PlayerMovementSubs` (`$b343`), `ClimbingSub` (`$b3cf`), `FlagpoleSlide` (`$b2a4`), `FlagpoleRoutine` (`$b855`), `PlayerEndLevel` (`$b2ca`), and `CastleObject` (`$9869`), tightening every flagpole castle-walk bound (`T0`) and proving **no 21-frame-rule save in World 8-2**.
- [NesMario/Bounds/HeadlineV3.lean](../NesMario/Bounds/HeadlineV3.lean) — zero-`native_decide` unified headline theorem ladder composing `HeadlineV2`, `Task0CastleWalk`, `Room42Main`, and `Room84EarlyCert` (`R84_6` stripped, conservative `R5 = 276`) across the exact disjoint `17,671`-frame partition (`f = 195..17865`).
- [tools/endgame/task0_check.py](../tools/endgame/task0_check.py) — independent verification against `super-mario.nes` and `cynes` (all 17 ROM byte slices, exact `5/5` flagpole traces, `1-1` `y = 161 → 162` cliff, arithmetic, and `17,671` partition).

## 1. Headline Progression (`11,735 → 17,265 / 17,301 / 17,359 / 17,387`)

| Rung / Theorem | Bound | Gap vs `17,671` | Delta vs `V2` | Extra Assumptions |
|---|---:|---:|---:|---|
| `EightFour.routeBoundRamp84Proven` | 11,735 | 5,936 | — | baseline |
| `EndLevel` + `Load` | 13,322 | 4,349 | — | Task 4 + 7 loads |
| `EndLevelCoupling` (Task 3 + A2 + `F-7`) | 15,007 | 2,664 | — | ROM + timer coupling |
| `FrameRuleRooms.headline_vpot_a2_task3` | 15,054 | 2,617 | — | `vPot` cold start |
| `HeadlineV2.headlineT1ABase` | 16,674 | 997 | — | `H0..H1` (no `T0`/clips/DP) |
| `HeadlineV2.headline_tier1A_ge_17080` | 17,080 | 591 | 0 | `H0..H2` (`T0 = 77/98`, `8-2 = 1801`) |
| `HeadlineV2.headlineT1B` | 17,138 | 533 | 0 | `H0..H3` (`1-2` + `4-2` clips) |
| `HeadlineV2.headline_tier2_ge_17174` | 17,174 | 497 | 0 | `H0..H4` (`4-2` + `8-4` `R84_6` DP) |
| **`HeadlineV3.headline_v3_cons_ge_17265`** | **17,265** | **406** | **+185** | `T0 = 113/134` (**zero `st = 0`**, `R84_6` stripped) |
| **`HeadlineV3.headline_v3_tier1A_ge_17301`** | **17,301** | **370** | **+221** | `+ T0_3` (`T0 = 122/143`, `R84_6` stripped) |
| **`HeadlineV3.headline_v3_tier1B_ge_17359`** | **17,359** | **312** | **+221** | `+ 1-2 col 168` + `4-2` low-clip |
| **`HeadlineV3.headline_v3_tier2_ge_17387`** | **17,387** | **284** | **+213** | `+ 4-2` Corridor DP + `8-4` cert `R3 = 193` |

`17,387 / 17,671` closes **`98.4%`** of HappyLee's 4:54.032 TAS (`5,652 / 5,936 = 95.2%` of the gap above `11,735`).

### Per-World Disjoint Partition (`f = 195..17865`, Zero Double-Counting)

| World | `f` range | TAS | V2 T1A | V3 Cons (`113/134`) | V3 T1A (`122/143`) | V3 T1B | V3 T2 | Gap (T2) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| **1-1** | `195..1943` | 1,749 | 1,637 | 1,673 | 1,682 | 1,682 | 1,682 | 67 |
| **1-2** | `1944..3813` | 1,870 | 1,791 | 1,791 | 1,791 | 1,823 | 1,823 | 47 |
| **4-1** | `3814..6041` | 2,228 | 2,145 | 2,181 | 2,190 | 2,190 | 2,190 | 38 |
| **4-2** | `6042..7770` | 1,729 | 1,677 | 1,677 | 1,677 | 1,703 | 1,727 | **2** |
| **8-1** | `7771..10812` | 3,042 | 2,971 | 3,007 | 3,016 | 3,016 | 3,016 | **26** |
| **8-2** | `10813..12955` | 2,143 | 2,090 | 2,114 | 2,114 | 2,114 | 2,114 | **29** |
| **8-3** | `12956..15056` | 2,101 | 1,999 | 2,035 | 2,044 | 2,044 | 2,044 | 57 |
| **8-4** | `15057..17865` | 2,809 | 2,770 | 2,787 | 2,787 | 2,787 | 2,791 | **18** |
| **TOTAL** | **`195..17865`** | **17,671** | **17,080** | **17,265** | **17,301** | **17,359** | **17,387** | **284** |

Double-counting safeguards inherited verbatim from `HeadlineV2`:
1. **4-2 load**: `Room42Main.forced42Frames = 617` already includes World 4-2's load (`f = 6043..6205`); `levelLoadFrames = 151` is counted only on the other **6** loads (`1-2, 4-1, 8-1, 8-2, 8-3, 8-4`).
2. **4-2 → 8-1 pipe**: `forced42Frames = 617` already includes `f = 7723`; only **`47`** frames added.
3. **8-4 Room 5**: Uses conservative `R5 = 276` (since `f = 15057..17865` ends at `17865`, not `17866`).
4. **A2 coupling**: Each flagpole world couples `n_play + n_T2` jointly via `segRefund3Bound` / `segRefundBound`; `T0` is disjoint from `play`, `T2`, `T3`, and `T4`.

## 2. Exact Task-0 Mechanics (`ClimbSlideTimer` 48f vs `FlagpoleSlide` 86f Trap)

Why Task 0 takes **`126` frames** on `1-1, 4-1, 8-1` (instead of `77`) and **`173` frames** on `8-3` (instead of `98`):

1. **`ClimbSlideTimer` (`$0789`) initialization (`$b343..$b34d`)**: `PlayerMovementSubs` resets `ClimbSlideTimer := #$18` (`24`) on every frame where `Player_State ≠ 3`.
2. **Exact grab X (`$de47`, `$de25`, `$deaa`)**: `FlagpoleCollision` forces `PlayerFacingDir := 1`, and `PutPlayerOnVine` snaps `px_grab = F - 7` whenever `px - scrL ≥ 16` (`115` on all 5 HappyLee poles).
3. **Branch 1 (`y_grab ≥ 162`, flagpole glitch, skips `ges = 4`)**:
   - `FlagpoleRoutine` (`$b871..$b875`) switches immediately to `ges = 5` (`PlayerEndLevel`), so `InitCSTimer` (`$b420`) never zeroes `ClimbSlideTimer`.
   - `ClimbingSub` (`$b3f3..$b41f`) waits `24` frames to step `ClimbAdderLow[0] = +14 px` (flipping `fac := 2`), reloads `24`, and waits `24` frames to step `ClimbAdderLow[1] = +4 px`, dropping at `px_drop = (F - 7) + 18 = F + 11` after **exactly `48` frames** (verified on `1-1`, `4-1`, `8-1`).
4. **Branch 2 (`y_grab < 162`, enters `ges = 4` `FlagpoleSlide`)**:
   - `FlagpoleSlide` (`$b2b4..$b2bc`) sets `A = 4` (Down, max `+2 px/fr`) for `y < 158` (`$9e`) and `A = 0` (`vy = 0, mf = 0`, **frozen**) for `158 ≤ y ≤ 161`.
   - Since `157 + 2 = 159 < 162`, `y < 162` is an inductive invariant (`flagpoleSlide_trapped_iter`). Verified directly in `cynes` on `1-1`: `y_enter = 161 → ges = 4, pre = 87`; `y_enter = 162 → ges = 5, pre = 48`.
   - Hence `FlagpoleRoutine` must wait for `Enemy_Y_Position[5]` to fall from `48` (`$30`, `$99c0`) to `≥ 170` (`$aa`) at `≤ 2 px/fr`: **`≥ 61` frames** (`flagpoleSlide_frames_ge_61`).
   - `InitCSTimer` zeroes `ClimbSlideTimer` during `ges = 4`, so `ges = 5` adds `+14` on frame `1` and `+4` after `24` frames: **`≥ 61 + 25 = 86` frames** (exact match on `8-3`: `f = 14489 → 14575 = 86`).
5. **Exact Castle Stop Distance (`CastleObject` `$9869`)**:
   - Solid metatile `$52` is written at `row 10`, column `castle_x + 48`. With `BlockBuffer_X_Adder ≤ 13`, Mario stops at `px ≥ castle_x + 35` (`3267, 3699, 6115, 3555, 3555`, pushed back `-1` to `3266, 3698, 6114, 3554` by `ImpedePlayerMove`).
   - From `px_drop = F + 11`:
     - **`1-1, 4-1, 8-1, 8-2`**: `D = 88 px` (`256 * 88 - 255 = 22,273` subpx).
     - **`8-3`**: `castle 3520` sits `96 px` past pole `3424` (2 extra tiles!), so **`D = 120 px`** (`256 * 120 - 255 = 30,465` subpx).

| Pole Group | `D` (px) | `all456` Walk | Cons `T0` (zero `st=0`) | `3x456` Walk | Grounded `T0` | Slide `T0` (`y<162`) | HappyLee TAS |
|---|---:|---:|---:|---:|---:|---:|---:|
| **1-1, 4-1, 8-1** | 88 | 65 | **113** | 74 | **122** | 151 | **126** (gap `4`) |
| **8-2 (Branch A)** | 88 | 65 | **113** | 74 | **122** | 151 | BBG (1f) |
| **8-3** | 120 | 86 | **134** | 95 | **143** | **172** | **173** (gap `30` / **`1`**) |

*(Note on `8-3`)*: `8-3`'s block buffer has no stairs or walls blocking `y_grab = 162`, and `cynes` confirms the flagpole glitch works on `8-3` (`pre = 48, st = 0, y = 160`). Therefore the sound unconditional bound is `143` (not `172`).

## 3. World 8-2 Upgrade & Frame-Rule Impossibility (`w82_no_21frame_rule_save`)

Even using the **conservative `T0 ≥ 113`** (zero `st = 0` assumption):
- **Branch A (no BBG)**: `play + T0 ≥ 1,380 + 113 = 1,493 > 1,485`, and `play + T0 + T2 ≥ 1,724 + 113 = 1,837 > 1,836 > 1,825` (strictly slower than HappyLee's entire World 8-2 `1,836`!).
- **Branch B (BBG from cannon `3056`)**: `play + T0 ≥ 1,485`, `play + T0 + T2 ≥ 1,825`.
- **Unified `min(Branch A, Branch B)` = Branch B**: **`1,485` (`+ A2 = 1,825`)**, raising World 8-2's bound by **`+24`** (`2,090 → 2,114`, gap `29`).
- **Impossibility**: `1,497 - 1,485 = 12 < 21` and `1,836 - 1,825 = 11 < 21` → **no 21-frame-rule save is possible in World 8-2** under `RR4` + `T0_1/T0_2`.

## 4. `1-1` Coin Room & Frame-Rule Check

- Full `1-1` coin-room + `T0` + `A2`: `1,422 + 122 = 1,544` vs HappyLee `1,463 + 126 = 1,589` (gap **`45`**, still `> 2` frame rules because coin room `$C2` is `84 vs 111`, gap `27`). We therefore do **not** claim full `1-1` frame-rule impossibility (only `1-1 (2)` alone retains `6 < 21` from `FrameRuleRooms`).

## 5. Assumption Ledger

- **T0_1**: 17 ROM byte slices certified from `NesMario.smbPrg` in `task0RomCert`.
- **T0_2**: Non-climbing approach (`Player_State ≠ 3` before grab) and `px - scrL ≥ 16` (`115` on all 5 HappyLee poles).
- **T0_3 (`17,301 / 17,359 / 17,387` only; NOT used by `17,265` or `8-2`)**: On `y_grab ≥ 162` over the row-10 base block (`$61`, `y = 160`) or ground (`$54`, `y = 176`), Mario drops into `st = 0`, where `RunningTimer = 0` (`48 ≥ 10`), `fac = md = 1` by `k = 1`, and `rs = 0` by `k = 2`, locking `FrictionData[1] = 152` for `k ≥ 3`.
- **T0_4**: Inherits `RemainingRooms` `RR4/RR5` (zero cannons in `1-1/4-1/8-1`; `8-3` rightmost cannon `2,048 px` left of pole; `8-2` Branch B cannon `3056` Bullet Bill).
- **`Room84EarlyCert` bridge note**: Replaces `Room84Early.R84_6` completely; `room1/2/3_cert` retain `(bnbSpawnRun ...).isEmpty = true → ...` hypotheses discharged via `native_decide` inside `Room84EarlyCert`.
- **`HeadlineV3.lean`**: zero `native_decide`, zero `sorry`.

## 6. Verification Ledger

- `$env:PYTHONUTF8="1"; python tools/endgame/task0_check.py`: **`ALL CHECKS PASSED (0 diffs)`** (`17/17` ROM slices, arithmetic `17265 / 17301 / 17359 / 17387`, `5/5` flagpole `cynes` traces, `8-3 ey5 = 170 @ f = 14550`, `1-1 y = 161/162` cliff exact).
- `lake build NesMario.Endgame.Task0CastleWalk NesMario.Bounds.HeadlineV3`: **`BUILD_EXIT=0`** (`81 jobs`, zero errors, zero warnings in new files, zero `sorry`).
- `lake env lean scratch\collision_check.lean` (importing `NesMario.All`, `Task0CastleWalk`, `HeadlineV3`): **`COLL_EXIT=0`** (zero declaration name collisions).
- Hygiene scan (`sorry`/`axiom`/`unsafe`/`admit`/`partial`/`native_decide`): **0** hits in `HeadlineV3.lean` (pure standard axioms `[propext, Quot.sound]` / none); in `Task0CastleWalk.lean`, `native_decide` is confined solely to `task0RomCert`.
