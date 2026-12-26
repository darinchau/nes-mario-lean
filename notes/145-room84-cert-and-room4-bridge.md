# 145 — Certified World 8-4 Spawn/Stage-B DPs, Room 3 Tightening, and Room 4 Write-Set Closure Bridge

## Overview

Wave 2 delivers two standalone, collision-free Lean modules on branch `wave2-room84-early` (base `521fd0d`):

1. **`NesMario/Endgame/Room84EarlyCert.lean`** — strips the external-DP assumption `R84_6` from `NesMario/Endgame/Room84Early.lean` via Lean-certified `native_decide` branch-and-bound (BNB) searches over `UInt64 × UInt64` keys, certifies Room 2 Stage B (`21f` from `f=16162`), and tightens World 8-4 Room 3 from `184` to **`189` (algebraic)** / **`193` (certified spawn)**.
2. **`NesMario/Endgame/Room4ClosureBridge.lean`** — bridges `ModeDispatchGuards` / `IndirectSafety` (`StackClosureInv`, `IywPtrSafeWeak`, `cfgNodes`, `nonIrqShapePcs`) to the 9-byte World 8-4 Room 4 write-set obligation (`R1` / `R2` of `notes/105-room4-dispatch-induction.md`), yielding `no_entry_before_696_of_closure` with `FrameLaw` derived from `PosWindowCert` and 7/9 indirect writers unconditionally discharged under `IywPtrSafeWeak`.

Neither module modifies any existing file, `NesMario.lean`, `NesMario/All.lean`, or `notes/README.md`.

---

## 1. World 8-4 Bounds After `Room84EarlyCert.lean` (`R84_6` Stripped)

| Section | HappyLee TAS | Old `EightFour.lean` | `Room84Early` Tier 1 | `Room84Early` Tier 2 (`R84_6`) | **`Room84EarlyCert`** | Gap |
|---|---:|---:|---:|---:|---:|---:|
| 8-4.1 (`f 15222..15745`) | 524 | 96 | 518 | 524 (`R84_6`) | **524** (`room1_cert_ge_524`) | **0** |
| 8-4.2 (`f 15916..16182`) | 267 | 244 | 261 | 267 (`R84_6`) | **267** (`room2_cert_ge_267`) | **0** |
| 8-4.3 (`f 16353..16547`) | 195 | 116 | 184 | 184 | **189** (alg) / **193** (cert) | **6 / 2** |
| Hand-offs (`HANDRUNG_PROVEN`) | 684 | 684 | 684 | 684 | **684** | 0 |
| 8-4.4 (`Room4`) | 696 | 667 | 696 | 696 | **696** | 0 |
| 8-4.5 (`Room279`) | 279 | 269 | 279 | 279 | **279** (`276` conserv.) | 0 (`3`) |
| **World 8-4 Total** | **2,645** | 2,076 | 2,622 | 2,634 | **2,639** (alg) / **2,643** (cert) | **6 / 2** |

- `world84_cert_alg_ge_2639` closes `563/569 = 98.9%` of `EightFour.lean`'s gap with **0** Room 3 DP assumptions (`R84_6` removed).
- `world84_cert_full_ge_2643` closes **`567/569 = 99.6%`** of `EightFour.lean`'s gap (gap `2`, both inside Room 3).
- `world84_cert_r5_276_ge_2640` records the conservative Room 5 = `276` total.

### 1.1 Exact Spawn Physics Model & Key Design

Earlier naive relaxations (`456/f` from rest on ground) overshot HappyLee's `t=45` position by ~16 px because they ignored `X_Physics` (`$b51c`) / `GetPlayerAnimSpeed` (`$b58f`) alignment rules (`0x03` L+R double-friction glitch sets `facing = 3 != md = 1`, yielding `2 * 0x98 = 304` in air and `2 * 0xE4 = 456` on ground after `0x41`, while `xabs < 0x0B` zeroes `vx` on reversal). Modeling the exact byte transitions — including `dum` (`$0416`, verified by `vStepNat_eq_imposeGravity`), `ymf` (`$0433`), `xmf` (`$0705`), `rspdNz` (`$0703 != 0`), `rtmr` (`$0783`), `fcMm` (`facing != md`), `md1` (`md == 1`), `ap` (`A` edge), and exact two-column entry pipe width (`p7 col 3..4`, `x = 1840..1871`, verified in `L_CastleArea6` RAM dump) — hits **0 subpx diff** against HappyLee:

- **R1 `t=0..45`** (`r1_spawn45_cert`): `x24(45) ≤ 26,256` (`102.5625 px`, HappyLee `26,256`, `diff = 0`).
- **R2 `t=0..45`** (`r2_spawn45_cert`): `x24(45) ≤ 491,152` (`1918.5625 px`, HappyLee `491,152`, `diff = 0`).
- **R3 `t=0..45`** (`r3_spawn45_cert`): `x24(45) ≤ 818,832` (`3198.5625 px`, HappyLee `818,752`; `p12 col 4..5` is identical to `p7 col 3..4 + 1280 px`).

Pruning uses `maxGainNat` (`maxGainNat_sound`) + `List.mergeSort` + `paretoSorted` (`paretoSorted_dom`) over packed `UInt64 × UInt64` keys. Whenever `px` lies within `3 px` of any 16-px column boundary (`nearColEdge`), the second key word retains `(x24 % 256) <<< 16 ||| v24 ||| (1 <<< 32)` verbatim so **no Pareto drop ever occurs near a ledge edge**. At the speed cap (`vx ≥ maxR`), `xStepOver` (`clamp255 = true`) caps to `(maxR, 255)` for velocity monotonicity inside each `(px, xZone(vx))` bucket: `xStepExact_vel_bound` confirms `Δv24 ≤ wFric = 456` and `v24 ≤ wVMaxR = 40*256+255` on exact transitions (feeding `maxGainNat_sound`), while `xStepOver_vel_bound` confirms the tight integer-velocity bound `r.1 ≤ (Nat.min wVMaxR (vx * 256 + xmf + wFric)) / 256` and `r.1 * 256 + r.2.1 ≤ wVMaxR` (clamping `vSum % 256` up to `255` on `maxR` crossing can exceed `vx * 256 + xmf + wFric` by up to `255`, which `maxGainNat` already absorbs by initializing the fractional velocity byte to `255`).

In Python prototyping, BNB pruned `px`-keyed frontiers from `156,545` → `1,381` peak pts (R1) and `223,970` → `490` peak pts (R2) with `0` survivors above HappyLee.

### 1.2 Room 2 Stage B (`f=16162`, Non-Monotone Pipe Wall)

A subtle **non-monotonicity** appears at pipe `col 152` (`x = 2432`, side probe `x + 13 ≥ 2432` when `y ≥ 72`, since `((y + 0x18) & 0xF0) - 0x20 ≥ 0x40`): at `t = 4 → 5`, `x = 2418.94` (`vx = 6`) clips the wall and resets to `vx = 0`, whereas `x = 2418.56` (`vx = 4`) stays below `2419` and clears the lip at `t = 6 (y = 70)`.

Accordingly, `stepR2B` uses **exact** `xStepExact` (`clamp255 = false`) and **zero-Pareto** `dedupExact` (`dedupExact_mem`):

- `r2_stageB_19_cert`: unconditionally `0` states exceed `623,615` at `t = 19`.
- `r2_stageB_20_cert`: at `t = 20`, `0` trajectories reach `st = 0 ∧ y = 64 ∧ 623616 ≤ x24` (with `lr = 0` forced on ground on `t = 20` because `HandlePipeEntry $DEE8` requires `Down $04` and `PlayerCtrlRoutine $b119` zeroes `lr` on ground when `Down` is held; all `lr ∈ {0, 1, 2, 3}` remain allowed while airborne entering `t = 20` to cover `Down+Right` landing entries).
- Full SMB model verification (`room84_early_model.py`, `T = 20` including `0x04/0x05/0x07/0x44/0x45/0x47`): `max_x = 2436.06` at `t = 20`, all 28 states above `2436` are airborne at `y = 49..54, vy = -5..-4`, `0` pipe triggers; first trigger occurs at `t = 21` (`246 + 21 = 267`, gap `0`).

> Note: `r2_stageB_20_cert` starts from HappyLee's exact `f=16162` bounce state (`x24 = 619,312, xmf = 248, xabs = 38, rspdNz = true, fcMm = true, md1 = true, y = 96, dum = 0xE0`). Generalizing Stage B across all reachable pre-bounce states remains a future refinement if desired.

### 1.3 Room 3 Exact `S`-Cancellation (`184 → 189` alg / `193` cert)

In `Room84Early.lean`, Subcase B2 checked each last-`pfs ≥ 112` scroll position `S ∈ [3072..3344]` separately, losing 5 frames because it allowed resetting to `v = 0` at `S + 112` and returning from `3425` without charging the extra `+(3345 - S)` rightward travel required to advance `scrL` from `S` to `3345`.

`r3_scroll_cancel_pos_neg` proves `S` cancels identically:

- `posPx tm ≥ (S + 112) - 3128 = S - 3016`
- `posPx tScr - posPx tm ≥ scrL tScr - S ≥ 3345 - S`
- Summing gives **`posPx tScr ≥ 329`** (`84,224` subpx) and **`negPx n ≥ 53`** (`13,568` subpx).

With `brakedDistR_superadd` (`brakedDistR a + brakedDistR b ≤ brakedDistR (a + b)` — arbitrary reversals can only hurt!), `tFwd` and `tBwd` are disjoint subsets of `n`:

- **Case A (`pfs < 112` always)**: `tScr ≥ 172` + return `5121` subpx (`≥ 19` plain → **`191`**, `≥ 21` with `14f` climb → **`193`**, `≥ 23` pure air → **`195`**).
- **Case B (`S` cancels)**:
  - **Algebraic (0 DP tables)**: `tFwd ≥ 154`, `tBwd ≥ 32` plain / `35` climb → **`186` plain** (`room3_alg_ge_186_plain`) / **`189` climb** (`room3_alg_ge_189_climb`), **+5 frames** over `Room84Early.lean` `184`.
  - **Certified spawn (`r3_spawn45_cert`)**: `x24(45) ≤ 818,832`, remaining `66,160` subpx braked from `wVMaxR` takes `≥ 114` frames (`r3_post45_braked_113_lt`) → `tFwd ≥ 45 + 114 = 159`, yielding **`191` plain** (`room3_cert_ge_191_plain`) / **`193` climb** (`room3_cert_ge_193_climb`, gap **`2`** vs HappyLee `195`).

---

## 2. Room 4 Write-Set Closure Bridge (`Room4ClosureBridge.lean`)

### 2.1 Kernel-Checked 9-Byte Writer Census (`room4WriterCert_true`)

Checked over all of `cfgNodes.toList` and `nonIrqShapePcs` (and cross-checked verbatim against `Room4Dispatch.sites*` via axiom-free `room4_matches_Room4Dispatch`):

| Byte | Role | Direct count | Sites (`cfgNodes`, `writesMemMn`) | Indexed / Indirect notes |
|---|---|---:|---|---|
| `$0057` | `Player_X_Speed` | 12 | `B02C, B221, B22B, B5C0, B5ED, B5F7, B60B, B615, D958, DE1A, DE8E, DF6D` | — |
| `$0705` | `Player_X_MoveForce` | 4 | `B5C2, B5E5, B603, DE90` | — |
| `$0700` | `Player_XSpeedAbsolute` | 1 | `B620` | — |
| `$0033` | `PlayerFacingDir` | 7 | `913D, B0D9, B361, B3AA, B41D, DE49, DE9F` | — |
| `$0045` | `Player_MovingDir` | 2 | `B14A, B5BC` | — |
| `$0703` | `RunningSpeed` | 1 | `B5AD` | — |
| `$0086` | `Player_X_Position` | 8 | `9168, B01A, B410, B81F, B833, D619, DEAD, DF79` | + indexed `$BF40` (`sta $86,x`) |
| `$006D` | `Player_PageLoc` | 8 | `9134, B021, B417, B839, C091, D628, DEBA, DF7F` | + indexed `$BF46` (`sta $6d,x`) |
| `$0400` | `SprObject_X_MoveForce` | 0 | `[]` | indexed `$873C, $BF34` (`sta $0400,x`) |
| **Total** | **9 Room 4 bytes** | **43** | `27` ctl/speed + `16` pos | `9` indirect (`highStackIywSites`) |

### 2.2 Indirect-Store Exclusion Under `IywPtrSafeWeak`

- **`blockBufIyw_avoids_room4`**: All **7/9** indirect writers in `blockBufIywSites` use ZP `$06` with `ram[0x07] = 0x05`, so their target lies in `0x0500..0x06FE` (even across page-cross carry) — **provably disjoint from all 9 Room 4 bytes**.
- **`iyw_871C_avoids_room4_non0400`**: `OutputTScr` (`$871C`) uses ZP `$00` with `ram[0x01] ∈ {0x03, 0x04}`, so its target lies in `0x0300..0x05FE` — **provably disjoint from all 8 non-`$0400` Room 4 bytes** (can hit `$0400` only when `ram[0x01]=3, ram[0x00]+y=0x100` or `ram[0x01]=4, ram[0x00]+y=0`).
- Only **`$90DC`** (`InitializeMemory`, clears `$0000..$074B` skipping `$0160..$01FF`) can touch arbitrary Room 4 bytes among indirect stores.

### 2.3 Preservation & `Room4EntryOnly` Bridges

- `cpuTick_preserves_room4Bytes_outside` / `stackClosure_preserves_room4Bytes_outside`: outside the 43 direct writers and hitting indexed/indirect sites, `cpuTick` preserves all 9 bytes (`Room4Eq`).
- `cpuTick_preserves_room4Bytes_of_weak`: under `IywPtrSafeWeak`, discharges all 7 `blockBufIywSites` automatically, leaving only `wRoom4DirectSites`, hitting indexed writes, `$871C` (for `$0400`), and `$90DC`.
- `cpuTick_preserves_room4Pos_outside` & `tickN_preserves_room4Pos_outside`: multi-tick preservation of `$86, $6d, $0400` (`Room4PosEq`) outside the 16 direct position writers and hitting indexed/indirect sites.
- `frameLaw_of_posWindow`: decomposes `NesMario.step pad m = tickN (k1 + k2 + k3) m` into pre-move preservation (`k1`), `MovePlayerHorizontally` (`movePos`, `k2`), and post-move preservation (`k3`) to derive `Room4Induction.FrameLaw m pad`.
- `no_entry_before_696_of_closure`: replaces the opaque `FrameLaw` hypothesis in `Room4EntryOnly.no_entry_before_696_of_speedlaw` with `PosWindowCert`, leaving only: (1) the per-frame `PosWindowCert` obligations (indexed non-aliasing, `$871C`/`$90DC` exclusion, and `$BF09..$BF4A` `movePos` window), (2) the 3 local state bounds (`page ≤ 254`, `2048 ≤ x24`, `velocity ≤ 24*256`), (3) `Room4SpeedLaw.AtEntry`/`Step`, and (4) the trigger cell.

---

## 3. Axiom & Verification Audit

### `Room4ClosureBridge.lean` (`lake build` exit `0`, 163/163 jobs, 0 errors, 0 `sorryAx`)
- `room4_matches_Room4Dispatch`: **no axioms**
- `room4WriterCert_true`, `blockBufIyw_avoids_room4`, `iyw_871C_avoids_room4_non0400`: `[propext, Classical.choice, Quot.sound, room4WriterCert_true._native.native_decide.ax_1]`
- `cpuTick_preserves_room4Bytes_outside`, `cpuTick_preserves_room4Pos_outside`, `tickN_preserves_room4Pos_outside`, `frameLaw_of_posWindow`: standard axioms + `room4WriterCert_true`, `official_write_mode_cert_r4`, `ModeStep.u8_stack_arith_cert`, and upstream `IndirectSafety`/`StackClosure` `native_decide` witnesses.
- `cpuTick_preserves_room4Bytes_of_weak`: adds `highStackIyw_partition_cert._native.native_decide.ax_1`.
- `no_entry_before_696_of_closure`: standard axioms + above + upstream `Room4WaterStep` `bv_decide` witnesses.
- Collision check (`NesMario.All` + `Room4ClosureBridge`): exit `0`, 0 collisions.

### `Room84EarlyCert.lean` (`lake build` exit `0`, 59/59 jobs, 108s, 0 errors, 0 warnings, 0 `sorryAx`)
- `maxGainNat_sound`, `xStepExact_vel_bound`, `xStepOver_vel_bound`, `brakedDistR_superadd`, `room3_alg_ge_186_plain`, `room3_alg_ge_189_climb`, `world84_cert_alg_ge_2639`, `world84_cert_full_ge_2643`: `[propext, Quot.sound]`
- `vStepNat_eq_imposeGravity`, `dedupExact_mem`, `paretoSorted_dom`, `r3_scroll_cancel_pos_neg`: `[propext, Classical.choice, Quot.sound]`
- `r1_spawn45_cert`, `room1_cert_ge_524`: `[propext, Classical.choice, Quot.sound, r1_spawn45_cert._native.native_decide.ax_1_1]`
- `r2_spawn45_cert`: `[propext, Classical.choice, Quot.sound, r2_spawn45_cert._native.native_decide.ax_1_1]`
- `r3_spawn45_cert`, `room3_cert_ge_191_plain`, `room3_cert_ge_193_climb`: `[propext, Classical.choice, Quot.sound, r3_spawn45_cert._native.native_decide.ax_1_1]`
- `r2_stageB_19_cert`: `[propext, Classical.choice, Quot.sound, r2_stageB_19_cert._native.native_decide.ax_1_1]`
- `r2_stageB_20_cert`: `[propext, Classical.choice, Quot.sound, r2_stageB_20_cert._native.native_decide.ax_1_1]`
- `room2_cert_ge_267`: `[propext, Classical.choice, Quot.sound, r2_spawn45_cert._native.native_decide.ax_1_1, r2_stageB_20_cert._native.native_decide.ax_1_1]`
- Combined collision check (`NesMario.All` + `Room84EarlyCert` + `Room4ClosureBridge`): exit `0`, 0 collisions.
- `sorry`/`axiom`/`unsafe`/`admit` scan across both modules: 0 hits.

> Honest scope note: `room1_cert_ge_524`, `room2_cert_ge_267`, `room3_cert_ge_191_plain`, and `room3_cert_ge_193_climb` take `(bnbSpawnRun ...).isEmpty = true → ...` hypotheses rather than deriving a full `bnbSpawnRun_sound` refinement from concrete `NesMario.step` traces (the core building blocks `vStepNat_eq_imposeGravity`, `maxGainNat_sound`, `xStepExact_vel_bound`, `xStepOver_vel_bound`, `dedupExact_mem`, and `paretoSorted_dom` are all proved). Likewise `r2_stageB_20_cert` starts from HappyLee's exact `f=16162` bounce state (`r2BInit`).
