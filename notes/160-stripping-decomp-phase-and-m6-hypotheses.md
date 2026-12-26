# 160 — Stripping Room-Model, Phase-Split, and `M6` Hypotheses (`Exact17671SoundDecompV2`)

Campaign 3 Priority `(a)` Part 2 (`decomp-strip-a2`, base `main` at `abe7de0`, `516/516` jobs green).

Owned files added (zero edits to existing `.lean`/`.py` files, `NesMario.lean`, `NesMario/All.lean`, `notes/README.md`, or `scratch/`):
- [`NesMario/Endgame/DecompStripCert.lean`](../NesMario/Endgame/DecompStripCert.lean)
- [`tools/endgame/decomp_strip_check.py`](../tools/endgame/decomp_strip_check.py)
- [`notes/160-stripping-decomp-phase-and-m6-hypotheses.md`](../notes/160-stripping-decomp-phase-and-m6-hypotheses.md) (this note)

Zero imports of `Room84EarlyCert` unsound Pareto bridge theorems (`xZone` / `paretoSorted`).

---

## 1. Exact Hypotheses Stripped (`Exact17671SoundDecomp` → `Exact17671SoundDecompV2`)

| Component | `HeadlineExact17671.Exact17671SoundDecomp` (`notes/158` §4) | `DecompStripCert.Exact17671SoundDecompV2` | Theorems Closing It |
| --- | --- | --- | --- |
| **World `1-1($C2)` Coin Room** (`notes/158` L84) | 4 phase-exit disjunctions + `w11C2Phase3Inits` subset (`v = 24.ff, fc ∈ {1,2,3}, md = 1, rp = false, rt ∈ {0,10}`) | Full 2D tile engine `stepC2` / `runC2` + ROM pinning (`c2_area_ptr_rom`, `c2_area_bytes_rom`) + `8` standalone `native_decide` sub-certificates (`c2_p3_all512_cert`, `c2_col4_early_no25_col_cert`, `c2_land_clear_cert`, `c2_extra_v_cert`, `c2_early_land_cert`, `c2_interval_pre34_cert`, `c2_vert_all_cert`, `c2_early_aux_cert`) verified over all `256` controller bytes and all `4` `col` masks `[0xFF, 0xFD, 0xFE, 0xFC]`; `Exact17671SoundDecompV2` still routes `$C2` through `CoinRoom11Cert.w11_c2_exact_ge_111` (end-to-end induction glue deferred — see §4) | `c2_area_ptr_rom`, `c2_area_bytes_rom`, `c2_p3_all512_cert`, `c2_col4_early_no25_col_cert`, `c2_land_clear_cert`, `c2_extra_v_cert`, `c2_early_land_cert`, `c2_interval_pre34_cert`, `c2_vert_all_cert`, `c2_early_aux_cert`, `CoinRoom11Cert.w11_c2_exact_ge_111` |
| **World `1-2($C0)` Return** (`notes/158` L83) | Bucket representative `vr0 = lo12` only (`mid`/`hi` only checked in Python) | Arbitrary `vp12 ≤ wVMaxR` (`0..10,495`) across all 41 buckets `[lo, hi]` | `w12RetMaxLMultiHM_sound`, `w12_after_ret_full_bucket_cert`, `w12_after_ret_full_bucket_ge_100`, `w12_after_ret_all_vp_ge_100` |
| **World `4-2` Snap & `col 30` / `col 72→78`** (`notes/158` L85) | Obsolete `h42_main : 587 ≤ n42_main`; `col 30` BFS and `col 72→78` climb outside Lean | `w42_grid_exact_1889_of_1052` (`617 - 164 + 1052 + 47 = 1552`, slack `12 ≤ 12 = 20 - itcAfter 14 6`), eliminating `587`; `h42_main_cases` covering `col 30` coin-tracked BFS (`≥ 218`) + `m3` post-clip (`≥ 365`, total `584`), `col 72→78` climb (`588`, companion `m3` air `581`), or `1052 ≤ n42_main + n42_warp` | `w42_grid_exact_1889_of_1052`, `w42_col30_coin_bfs_ge_218`, `w42_col30_exits218_empty_365`, `w42_col30_t219_empty_364`, `w42_col30_postclip_ge_584`, `w42_col72_78_climb_ge_588`, `w42_col72_78_m3_air_ge_581` |
| **World `8-4` Room 4 (`696`)** (`notes/158` L86) | Bare `h84_4 : 696 ≤ n84_4` | `GameplayPosWindowCert` + `Room4SpeedLaw` + `WaterRoom.pipeBottoms` wired directly (0/9 indirect sites left) | `Room4IndirectElim.no_entry_before_696_no_indirect` |
| **Non-empty `Coverage` Floor** (`notes/158` L87) | `Coverage.routeFloor` returns `0` for every list (`Coverage.lean:43-46`) | Explicit non-empty head `c` with base case `c.bound` | `routeFloor1`, `routeFloor1_le_case`, `routeFloor1_le_duration`, `axeEndOptimal_of_routeFloor1` |

Capstone theorem:
- **`headline_exact_17671_v2 : Exact17671SoundDecompV2 dur → 17671 ≤ dur`**

---

## 2. Key 6502 Physics & Goal Details Caught During Formalization

Four real NES SMB1 disassembly behaviors were caught via differential fuzzing against `cynes` and `decompiled.html`, then encoded identically in both `DecompStripCert.lean` and `decomp_strip_check.py`:

1. **`ImposeFriction` (`$B5CC`)**: runs in midair when `lr ≠ 0 ∧ lr & col == 0`; checks `s8(vx)`; does not clamp `v` to `0`; `GetPlayerAnimSpeed` observes un-cancelled `rawLr`.
2. **`ImpedePlayerMove` (`$DF4B`) preserves `$0705` (`xmf = v % 256`)**: wall/floor ejection retains the sub-pixel horizontal velocity byte rather than zeroing `v`.
3. **`ImpedePlayerMove` (`$DF4B`) preserves `$0700` (`xabs`)**: saved horizontal speed magnitude is not cleared on pushback.
4. **Vertical speed cap (`decompiled.html` `$C004..$C015`)**: exact 6502 condition is `if 4 ≤ nvy0 < 128 && nmf0 ≥ 0x80 then (4, 0)` (not `nvy0 > 4 ∨ ...`). Consequently `yi ∈ {3, 4}` reach **`vy = 5`** (`ymf < 0x10`, `vfd ≥ 0x80`), matching `vStepNat`. The inductive invariant in `c2_step_wf_inv` and all vertical certificates is:
   `-5 ≤ vy ≤ 5 ∧ ymf < 256 ∧ dum < 256 ∧ vf ≤ 0x90 ∧ vfd ≤ 0x90 ∧ (vy = 4 → ymf < 0x80) ∧ (vy = 5 → ymf < 0x10 ∧ 0x80 ≤ vfd)`.

Additional exactness findings:
- **`c2SidePipeGoal` (`$DDBB..$DDCC`, live `cynes` at `f = 765`)**: `R` does **not** need to be held once `fac = 1` (`ges={'0x0': 2, '0x2': 2, '0x1': 2, '0x80': 2}`). The formal goal is therefore the strictly stronger (easier to trigger) predicate `195 * 256 ≤ s.x24 ∧ s.y = 176 ∧ s.state = 0 ∧ s.fac = 1`.
- **Verified `1-1($C2)` sub-certificates kept in `DecompStripCert.lean` (end-to-end induction glue deferred per coordinator `#152`)**:
  - `c2_area_ptr_rom` / `c2_area_bytes_rom`: pins `$C2` area pointer (`$AD79`) and first `20` bytes directly from `NesMario.smbPrg`.
  - `c2_interval_pre34_cert`: exact interval DP over `t = 0..34` (`3504 ≤ lo ∧ hi ≤ 11856`, `xabs < 25`, `fac = 1`, `rp = false`, `rt = 0`, `col ∈ {0xFF, 0xFD}`).
  - `c2_p3_all512_cert`: upgraded to all `4` `col` masks `c2ColMasks4 := [0xFF, 0xFD, 0xFE, 0xFC]` (`16,896` inits × `19` pad classes, emptied at step `3`).
  - `c2_col4_early_no25_col_cert`: `c2NoEarly25ColCheck` + `c2Hi25Air9Check` (all intermediate steps `0..8`, step `8` `hi ≤ 51.ff ∧ v ≤ 4.ff`, step `9` `hi ≤ 51.ff ∧ v ≤ 5.ff`).
  - `c2_land_clear_cert`: `c2Clear135Check`, `c2YiFrom128Check`, `c2YiFrom176Check`, `c2StepOff15Check`.
  - `c2_extra_v_cert`: updated with exact `c2Land128Check 0/1/2 16` (replacing failing `17/17/18`), plus `c2Yi34Air9Check` and `c2VyNegCheck`.
  - `c2_early_land_cert`: `c2JumpMinYCheck`, `c2P3PushCheck`, `c2EarlyLandCertBool`.
  - `c2_vert_all_cert`: `c2YiFrom128AllCheck`, `c2YiFrom176Max180Check`, `c2FallFromYMax180Check`, `c2DropBelowCheck`, `c2JumpBelowCheck`, `c2YiFrom176Step40Check`, `c2EarlyTLastCheck`, `c2JumpNoLand19Check`.
  - `c2_early_aux_cert`: `c2EarlyRelandCheck`, `c2JumpStep64Check`, `c2EarlyAir48Check`, `c2FallAllMax180Check`, `c2EarlyCol0Check`, `c2Yi176Step45Check`, `c2ExtraArithCheck`.

---

## 3. Differential Check (`tools/endgame/decomp_strip_check.py`)

```text
[1a] $C2 ROM ptr: hA=27 areaAddr=$AD79 stream20=OK (0 diffs)
[1b] c2Step1DCol 50,000-trial fuzz vs room42_model: 0 diffs
[1c] stepC2 vs cynes f=654..764: 0 diffs; f=765 ges={'0x0': 2, '0x2': 2, '0x1': 2, '0x80': 2}; col0/col4 bounces: 0 diffs
[1d] c2_p3_all512_cert (16,896 inits, 19 pad classes): emptied at step 3
[2] 4-2 snap 1052->1552->slack 12<=12; stepC30 vs cynes f=6784..6803: 0 diffs; BFS(4,7): 0 exits dt<=17, 16 exits dt=18
[3] 1-2($C0) bucket scan: 41 buckets (0..10495), 19 active buckets (j=0..18) checked by Lean native_decide
ALL DECOMP_STRIP_CHECK VERIFICATIONS PASSED (0 DIFFS).
```

*(Note: `w42_col72_78_m3_air_checks` uses `maxSteps = 24` for `air=20, L=59`, since Python verified `EMPTY at step 24`, up from `22`.)*

---

## 4. Honest Residual Disclosure

Remaining explicit hypotheses outside `DecompStripCert.lean`:
- **`1-1($C2)` end-to-end 2D glue**: per coordinator `#152` option 2, the ~9,000-line induction glue connecting the `8` verified `c2_*_cert` sub-certificates (`c2_p3_all512_cert`, `c2_col4_early_no25_col_cert`, `c2_land_clear_cert`, `c2_extra_v_cert`, `c2_early_land_cert`, `c2_interval_pre34_cert`, `c2_vert_all_cert`, `c2_early_aux_cert`) to `∀ ps n, c2SidePipeGoal (runC2 ps n) = true → 111 ≤ n + 1` was trimmed to land `DecompStripCert.lean` cleanly; `Exact17671SoundDecompV2` retains `CoinRoom11Cert.w11_c2_exact_ge_111` (`tc11`, `h11_c_cases`) until a follow-up campaign closes the glue.
- **`4-2` `col 30` BFS entry**: `w42_col30_coin_bfs_ge_218` starts from HappyLee's `f = 6783` (`t = 200`) state (`c30InitAllCoins` checks all `7` coin-bit combinations from `f = 6783`). Pre-`col 30` play (`t = 0..200`) and `col 22` / `col 80` routes remain in the 3rd disjunct `1052 ≤ n42_main + n42_warp` of `h42_main_cases`.
- **`4-2` `col 30` post-clip (`w42_col30_postclip_ge_584`)**: still takes explicit `stepWarp` / `WarpInv` / `col = 0xFF` / `warpNoSideHit` / `640 ≤ x24` / `ps k < 256` / `hair` trajectory hypotheses on `[218, n42_main]`.
- **`4-2` `col 72→78`**: `w42_col72_78_climb_ge_588` proves the climb timing (`588`f; companion `w42_col72_78_m3_air_ge_581`), taking `t72 / tClr72 / t78 / tClr78` milestones as hypotheses.
- **`4-2` warp room (`warpRoom_frames_ge_468_cert`)**, **`8-3`**, and **`8-4` Rooms 1–3 / 5**: unchanged trajectory hypotheses from `HeadlineExact17671.lean` (`Room4` upgraded via `Room4IndirectElim.no_entry_before_696_no_indirect`).
- **`Coverage.routeFloor`**: pre-existing bug in `NesMario/Bounds/Coverage.lean:43-46` is left untouched (outside owned scope) and bypassed cleanly via `routeFloor1` / `routeFloor1_le_duration` / `axeEndOptimal_of_routeFloor1`.

---

## 5. Verification Gates & `#print axioms`

All 4 pre-handoff gates passed (`0` errors, `0` warnings in `DecompStripCert.lean`, `0` `sorryAx` / `ofReduceBool` / `trustCompiler`):

1. **`lake build NesMario.Endgame.DecompStripCert`**: `BUILD_EXIT=0` — `Build completed successfully (277 jobs).` (`220s`, `0` errors, `0` warnings in `NesMario/Endgame/DecompStripCert.lean`).
2. **Code-only hygiene scan** (comments and strings stripped): `0` hits for `sorry`, `sorry_skip`, `axiom `, `unsafe `, `admit`, `partial `, `xZone`, `paretoSorted`, `Room84EarlyCert.bridge`.
3. **UTF-8 no-BOM collision check** (`import NesMario.All` + `import NesMario.Endgame.DecompStripCert`): `COLL_EXIT=0` (silent exit, 0 collisions).
4. **`python tools/endgame/decomp_strip_check.py`**: `CHECK_EXIT=0` (`0` diffs vs `cynes`).

### `#print axioms` (19 theorems, `0` `sorryAx` / `ofReduceBool` / `trustCompiler`)

| Theorem | Axioms |
| --- | --- |
| `c2_area_ptr_rom` | `[c2_area_ptr_rom._native.native_decide.ax_1_1]` |
| `c2_area_bytes_rom` | `[c2_area_bytes_rom._native.native_decide.ax_1_1]` |
| `c2_p3_all512_cert` | `[propext, Classical.choice, Quot.sound, c2_p3_all512_cert._native.native_decide.ax_1_1]` |
| `c2_col4_early_no25_col_cert` | `[propext, Classical.choice, Quot.sound, c2_col4_early_no25_col_cert._native.native_decide.ax_1_1]` |
| `c2_land_clear_cert` | `[propext, Quot.sound, c2_land_clear_cert._native.native_decide.ax_1_1]` |
| `c2_extra_v_cert` | `[propext, Quot.sound, c2_extra_v_cert._native.native_decide.ax_1_1]` |
| `c2_early_land_cert` | `[propext, Classical.choice, Quot.sound, c2_early_land_cert._native.native_decide.ax_1_1]` |
| `c2_interval_pre34_cert` | `[propext, Classical.choice, Quot.sound, c2_interval_pre34_cert._native.native_decide.ax_1_1]` |
| `c2_vert_all_cert` | `[propext, Quot.sound, c2_vert_all_cert._native.native_decide.ax_1_1]` |
| `c2_early_aux_cert` | `[propext, Classical.choice, Quot.sound, c2_early_aux_cert._native.native_decide.ax_1_1]` |
| `w42_grid_exact_1889_of_1052` | `[propext, Quot.sound]` |
| `w42_col30_coin_bfs_ge_218` | `[propext, Quot.sound, w42_col30_coin_bfs_ge_218._native.native_decide.ax_1_1]` |
| `w42_col30_postclip_ge_584` | `[propext, Classical.choice, Quot.sound, w42_col30_exits218_empty_365._native.native_decide.ax_1_1]` |
| `w42_col72_78_climb_ge_588` | `[propext, Quot.sound]` |
| `w12_after_ret_full_bucket_ge_100` | `[propext, Classical.choice, Quot.sound, w12_after_ret_full_bucket_cert._native.native_decide.ax_1_1]` |
| `w12_after_ret_all_vp_ge_100` | `[propext, Classical.choice, Quot.sound, w12_after_ret_full_bucket_cert._native.native_decide.ax_1_1]` |
| `routeFloor1_le_duration` | `[propext]` |
| `axeEndOptimal_of_routeFloor1` | `[propext, Classical.choice, Quot.sound]` |
| `headline_exact_17671_v2` | `[propext, Classical.choice, Quot.sound]` + repo `native_decide`/`bv_decide` witness axioms (`w12_after_ret_full_bucket_cert._native.native_decide.ax_1_1`, `w42_col30_exits218_empty_365._native.native_decide.ax_1_1`, `Room4ClosureBridge.*`, `Room4WaterStep.*`, `Proofs.*`, `Static.*`, `Room84EarlyCert.r2_stageB_20_cert`, `r1/r2/r3_*`, `w11_seg1_spawn45_cert`, `warp_exact_drop22_ge_468`, `finalRoom_dp_empty_at_26`, `soundXFrontier_empty_at_32`) — zero `sorryAx`, zero `ofReduceBool`, zero `trustCompiler` |
