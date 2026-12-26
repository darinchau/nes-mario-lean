# 163 — Wave 2 Capstone: `HeadlineExactV3` (`17,671` V3 & US-ROM ACE Barrier Synthesis)

**Date**: 2026-12-27  
**Scope**: Campaign 3 Wave 2 Capstone (`ace-barrier-c`, base `main` at `90b9c8c`, `534/534` Lake jobs passing)  
**Branch**: `wave2-v3` (local commit; not pushed)

## Owned Files Added (2)

1. [`NesMario/Bounds/HeadlineExactV3.lean`](../NesMario/Bounds/HeadlineExactV3.lean) (`namespace NesMario.Bounds.HeadlineExactV3`, **599 lines**, **0 `native_decide`**, **0 `sorry`**, **0 custom `axiom`**, **0 `unsafe`**, **0 `partial`**, **0 `admit`**)
2. [`notes/163-exact-17671-v3-and-ace-barrier-synthesis.md`](../notes/163-exact-17671-v3-and-ace-barrier-synthesis.md) (this capstone report)

No existing files (`NesMario/All.lean`, `NesMario.lean`, `notes/README.md`, or `scratch/`) were modified.

---

## 1. `(a) → (b) → (c)` Architecture

`HeadlineExactV3.lean` composes all four Campaign 3 Wave 1 modules in strict dependency order:

| Layer | Wave 1 Modules (Lines) | Key Role in `HeadlineExactV3` |
|---|---|---|
| **(a) Machine-to-Room Physics & Stripped Decomposition** | `EndgameAndLoadTickRefinement.lean` (`1,500`), `PlayerPhysicsTickRefinement.lean` (`1,744`), `DecompStripCert.lean` (`4,445`) | Direct `NesMario.cpuTick` specs (`cputick_endgame_and_player_specs_verified`), `headline_exact_17671_v2_export` (8/8 exact worlds, `0`-frame gap), and `routeFloor1_export` / `routeFloor1_le_duration_export` / `axeEndOptimal_of_routeFloor1_export` (bypassing `Coverage.routeFloor`'s `0`-fold bug) |
| **(b) Unconditional Termination & `GlobalResidualV3`** | `FrameHaltsBound.lean` (`1,422`), `GlobalResidualV3.lean` (`5,282`) | Replaces `TraceHaltsReadyV2` with `TraceResidualsV3` (**7 fields**, **zero** `200,000`-tick fuel/termination assumption, **≤ 29,782** ticks proved from the `262 × 341 = 89,342`-dot PPU grid) and proves `nonAce_v3_safe_and_classified`, `nonAce_axeEndOptimal_v3_17671`, and `nonAce_tasObjective_v3_17671` |
| **(c) US-ROM (`super-mario.nes`) ACE Barrier & Dichotomy** | `UsRomAceBarrier.lean` (`1,582`) | Defines single-run `NonAceRunV3 pads`, proves `traceResidualsV3_take`, proves `usRom_nonAceRunV3_ge_17671_and_locked` (`17,671 ≤ pads.length` plus every-prefix PC lock `pc ∈ cfgNodes.toList ∧ 0x8000 ≤ pc.toNat ∧ frozen = false`), proves `usRom_17671_or_ace_dichotomy` and `usRom_objective_17671_or_ace_dichotomy`, and bundles the `2,304` `JumpEngine` census + sole `$DE15` `OperMode = 2` writer + `usRom_no_gameEndGlitch_without_ace` |

---

## 2. Exact `HeadlineExactV3` Theorem Inventory & `#print axioms`

All **15** audited public declarations pass with **0** `sorryAx`, **0** `ofReduceBool`, **0** `trustCompiler`, and **0** non-`native_decide`/non-`bv_decide` extra axioms (`non_nat = 0`). `bv_decide` witnesses (`9`) appear strictly on theorems consuming `headline_exact_17671_v2` (and hence `NonAceAssumptionsV3` / `NonAceRunV3` optimality theorems); `HeadlineExactV3.lean` itself introduces **`0`** new `native_decide` or `bv_decide` axioms.

| Layer | Theorem / Export | Std | Extra (`nd` / `bv`) | Summary |
|---|---|---:|---:|---|
| `(a)` | `cputick_endgame_and_player_specs_verified` | 3 | 24 (24 / 0) | 10-way conjunction: `resetScreenTimer_exec`, `resetSpritesAndScreenTimer_fire_exec`, `screenTimerLoadT1_bridge`, `raiseFlag_32frames_bridge`, `autoControlPlayer_right_bridge`, `procSkid_exec`, `moveObjectHorizontally_exec`, `movePlayerHorizontally_exec`, `w83_handleClimbing_cpuTick_iff`, `w11_handleClimbing_cpuTick_iff` |
| `(a)` | `headline_exact_17671_v2_export` | 3 | 32 (23 / 9) | Re-export of `DecompStripCert.headline_exact_17671_v2` (`Exact17671SoundDecompV2 dur → 17671 ≤ dur`) |
| `(a)` | `routeFloor1_le_duration_export` | 1 | 0 | Non-empty `RouteCoverage (c :: cs)` floor bound (re-export of `DecompStripCert.routeFloor1_le_duration`) |
| `(a)` | `axeEndOptimal_of_routeFloor1_export` | 3 | 0 | `AxeEndOptimalFrom` via `routeFloor1` (re-export of `DecompStripCert.axeEndOptimal_of_routeFloor1`) |
| `(b)` | `NonAceAssumptionsV3.toRun` | 3 | 55 (55 / 0) | Projects a finishing run under global `NonAceAssumptionsV3` to single-run `NonAceRunV3 pads` |
| `(b)` | `nonAceRunV3_safe_and_classified` | 3 | 358 | Single-run `frameBoundary smbRom`, `StackClosureInv`, `GlobalSafeInvV3`, non-ACE PC lock, and `15,640` / `21,712` route classification |
| `(b)` | `nonAce_v3_safe_and_classified` | 3 | 412 | Global `NonAceAssumptionsV3` wrapper around `nonAceRunV3_safe_and_classified` |
| `(b)` | `nonAce_axeEndOptimal_v3_17671` | 3 | 437 (428 / 9) | **Flagship boot-to-axe `17,671` optimality** under `NonAceAssumptionsV3` (via `routeFloor1` and `headline_exact_17671_v2`) |
| `(b)` | `nonAce_tasObjective_v3_17671` | 3 | 437 (428 / 9) | **Flagship `Smb.objective` `17,671` optimality** (1P + 2P) under `NonAceObjAssumptionsV3` |
| `(c)` | `traceResidualsV3_take` | 3 | 0 | Prefix closure: `TraceResidualsV3 pads n → ∀ k, TraceResidualsV3 (pads.take k) n` |
| `(c)` | `usRom_nonAceRunV3_ge_17671_and_locked` | 3 | 383 (374 / 9) | If `machineFinished` and `NonAceRunV3 pads`, then `17671 ≤ pads.length` AND every prefix `k ≤ pads.length` stays in `cfgNodes.toList`, `≥ 0x8000`, `frozen = false` |
| `(c)` | `usRom_17671_or_ace_dichotomy` | 3 | 383 (374 / 9) | `machineFinished smbBootState pads → 17671 ≤ pads.length ∨ ¬ NonAceRunV3 pads` |
| `(c)` | `usRom_lt_17671_implies_not_nonAceRunV3` | 3 | 383 (374 / 9) | Contrapositive: `pads.length < 17671 → ¬ NonAceRunV3 pads` |
| `(c)` | `usRom_objective_17671_or_ace_dichotomy` | 3 | 383 (374 / 9) | Single-run objective variant: `machineObjective smbBootState pads = some d → 17671 ≤ d ∨ ¬ NonAceObjRunV3 pads d` |
| `(c)` | `usRom_gameEndGlitch_barrier_bundle` | 3 | 12 (12 / 0) | Conjunction of `usRom_jumpEngine_2304_census`, `usRom_sole_operMode2_writer_DE15`, and `usRom_no_gameEndGlitch_without_ace` |

---

## 3. `V2 → V3` Hypothesis Delta

### Global Machine Assumptions (`NonAceAssumptionsV2` → `NonAceAssumptionsV3`)

| Dimension | `HeadlineExact17671.NonAceAssumptionsV2` | `HeadlineExactV3.NonAceAssumptionsV3` | Status |
|---|---|---|---|
| Frame termination / fuel | Assumed `HaltsReadyV2 200000` inside `TraceHaltsReadyV2` | **Unconditional** `≤ 29,782 ≤ 200,000` ticks via `FrameHaltsBound` (`PpuCoordsValid` + `ppuDotsTo241_1`) | **Eliminated** |
| Residual structure fields | `GlobalResidualV2` (**8** fields) | `GlobalResidualV3` (**7** fields) | **Shrunk (8 → 7)** |
| `eightAgree` (8 `OperMode` dispatch sites) | Residual assumption | `EightModeEntryAgreeV3` (`$8215` exclusivity across all 18 `dispatchSites`) | **Deleted (0)** |
| `checkedDispatchSites` | 10 sites | **7** sites (`$92C8`, `$BDBD`, `$D2E5` folded into `GlobalSafeInvV3`) | **Shrunk (10 → 7)** |
| `absXWeak` | 15 `objOfs` + 3 local + `DigitsMathLoopSafe` | **15 `objOfs` sites only** (`$84FA`, `$8F80`, `$B8A2` + `DigitsMathLoopSafeV3` fixing `$8F7A` exit folded) | **Shrunk (20 → 15)** |
| Direct writer bans `{$92B7, $92BF, $DE70}` | Excluded in `stepMemGuards` | Direct `cpuTick` proofs via `AreaParserTaskSafeV3` (`$92C8` call-closure disjointness) & `FlagpoleWriterSafeV3` | **Eliminated** |
| `hnot68` (`wAllPtrHiDirectSites`) | Removed in V2 via `PtrHiDirectSafeV2` | Kept absent (`PtrHiDirectSafeV2`) | **Absent** |
| `iywWeak`, `iyrRomLoaded`, `rootNmi` | Residual | Residual (`9` `highStackIywSites`, `39` ROM `nonJeIyrSites`, `RootNmiOnly`) | Unchanged |
| `Coverage` floor | `routeFloorNonempty` local helper | Re-exported `DecompStripCert.routeFloor1` / `axeEndOptimal_of_routeFloor1` | Unified |
| World decomposition | `Exact17671SoundDecomp` | `DecompStripCert.Exact17671SoundDecompV2` | **Upgraded** |

### World Decomposition (`Exact17671SoundDecomp` → `Exact17671SoundDecompV2`)

- **World `1-2($C0)` return**: bucket representative `vr0 = lo12` **eliminated** — `w12_after_ret_all_vp_ge_100` certifies all `10,496` initial speeds `vp ∈ 0..10,495` across all `41` buckets via `Std.HashMap` multi-seed DP (`w12_after_ret_full_bucket_cert`).
- **World `4-2`**: obsolete `587 ≤ n42_main` **eliminated** via `w42_grid_exact_1889_of_1052` (`617 - 164 + 1052 + 47 = 1552`, slack `12 ≤ 12`); `h42_main_cases` covers coin-tracked `col 30` BFS (`≥ 218`) + `m3` post-clip (`≥ 365`, total `584`), `col 72→78` climb (`588`, companion `m3` air `581`), or `1052 ≤ n42_main + n42_warp`.
  - **Accuracy note on `c30InitAllCoins`**: `DecompStripCert.lean:2613, 2616, 2853` sets `c30Init.coins := 4` (`0b100`) and `c30InitAllCoins := { c30Init with coins := 7 }` (`0b111`), so `w42_col30_coin_bfs_ge_218` checks **`coins ∈ {4, 7}`** (rather than "all `7` coin-bit combinations" as worded in `notes/160` §4).
- **World `8-4` Room 4 (`696`)**: bare `h84_4 : 696 ≤ n84_4` replaced directly by `Room4IndirectElim.no_entry_before_696_no_indirect` (`0/9` indirect sites left).
- **World `1-1($C2)`**: `Exact17671SoundDecompV2` **routes `$C2` through `CoinRoom11Cert.w11_c2_exact_ge_111`** (`tc11`, `h11_c_cases`) alongside the **10 green `c2_*` ROM-pinning & sub-certificate theorems** in `DecompStripCert.lean`: `c2_area_ptr_rom`, `c2_area_bytes_rom`, `c2_p3_all512_cert`, `c2_col4_early_no25_col_cert`, `c2_land_clear_cert`, `c2_extra_v_cert`, `c2_early_land_cert`, `c2_interval_pre34_cert`, `c2_vert_all_cert`, and `c2_early_aux_cert` (plus helper lemma `c2_p3_le22_lt`, `11` `theorem c2_*` declarations total). The end-to-end 2D induction glue closing `∀ ps n, c2SidePipeGoal (runC2 ps n) = true → 111 ≤ n + 1` remains deferred.

---

## 4. Key Empirical & Disassembly Findings Across Campaign 3

1. **`ram[0x01] = 0x40` on 68 HappyLee frames (`notes/161`)**: across the `17,868`-frame `cynes` trace of `happylee_4m54_032_official.fm2`, scratch byte `ram[0x01]` hits `0x40` on **68 frames** during `GameEngineSubroutine = 0x08` (`samples = [(2755, 64, 8), (2756, 64, 8), (2961, 64, 8), (2992, 64, 8), (2993, 64, 8)]`), while `ram[0x07]` never hits `{0x3F, 0x40}`. This documents a pre-existing tightening target in `GlobalSafeInv`. Also verified `max_071F = 7 ≤ 8`, `max_010F = 0 < 5`, `max_0733 = 0 < 3` (`0` diffs).
2. **`SMB_GameEndGlitch_ACE_TAS.bk2` 2P Luigi correction (`notes/162`)**: refines `notes/37` §4 — frames `11124..19341` (`8,218f`) are **2P Luigi gameplay** (`0` `U+D`, `0` `Start`/`Select`, `20` unique bytes, `H = 2.107 b/f` vs Run 1 `2.124 b/f`, `2,435/4,000` frames matching Run 1 ignoring `B`, matching transition idle gaps `282/1175/207f` vs Run 1 `282/1180/205f`, no text ASCII strings), followed by soft reset (`19343`), `476f` P2 idle (`19342..19817`), and a `256f` Run 3 opening (`19562..19817`). The **sole** impossible-input burst (`U+D`, P2 `Start`, tail P1 `Select`) occupies only the final **`12` frames (`19818..19829`, `24 B`)**:
   - `P1`: `CE 4E 8C 4E 8C 4E 8C 81 E3 03 E3 03` (`H = 2.459 b/f`)
   - `P2`: `8C 8F 8D 8D 90 90 87 8A 87 87 87 81` (`H = 2.585 b/f`)
3. **US-ROM `cynes` frame-698 `DemoTimer` desync (`notes/162`)**: `super-mario.nes` (MD5 `811b027e…` file / `8e363018…` PRG+CHR vs JP-ROM `55898e37…`) steps `DemoTimer ($07A2)` from `24` (`f = 6`, `ITC = 20`) to `0` at `f = 511` (`+22f`, then `23 × 21f`). The `.bk2` first `Start` at `f = 698` lands inside the attract demo and resets the title instead of launching 1P gameplay.
4. **US-ROM `18 × 128 = 2,304` `JumpEngine` census & sole `$DE15` writer (`notes/162`)**: full 32 KiB `NesMario.smbPrg` scans certify `18` `JSR $8E04` sites, sole `JMP (ind)` `[$8E16]`, **`247` intended** (`247/247` `≥ $8000` & `∈ cfgNodes`; corrects `notes/55`'s `251`/`962` due to exact `.dd2` lengths `$9743 = 3`, `$C7A8 = 6`), **`410` work RAM** (`103` ZP, `30` Stack, `22` OAM, `255` pages `$03..$07`), **`189` mirror**, **`492` I/O & expansion**, and **`966` non-intended ROM** (`334` `∈ cfgNodes`, `632` `∉ cfgNodes`); `18/18` tight off-by-one escapes; unique collision `($C27F, 55, 56 → $C30E)`; and `19` literal `$0770` hits (`0` mirrors, `11` reads, `8` writers) with **`$DE15` (`HandleAxeMetatile`)** as the sole legal `OperMode = 2` writer.
5. **Disassembly address & physics fixes (`notes/159`, `notes/160`)**: `AutoControlPlayer` starts at **`$B0E6`** (not `$B0DF`), `MovePlayerHorizontally` / `MoveObjectHorizontally` are **`$BF09..$BF4C`** (not `$D786`), `ResetSpritesAndScreenTimer` fire path takes **`394` ticks** (not `395`), `ImpedePlayerMove` (`$DF4B`) retains both `xmf` (`$0705`) and `xabs` (`$0700`), and SMB1's vertical cap allows `vy = 5` (`ymf < 0x10`, `vfd ≥ 0x80`).

---

## 5. Honest Residual Scope

- **`$9743` (`checkedDispatchSitesV3`, len 3)**: sole direct writer of `$0733` is `$9CA3`; folding it requires an `$0733` indexed/indirect-write aliasing guard not yet added to `stepMemGuardsV3`.
- **`ram[0x01] = 0x40` (`GlobalSafeInv`)**: the 68 HappyLee frames during `GameEngineSubroutine = 0x08` are flagged for future tightening of `GlobalSafeInv` (`ptrHi` guards).
- **`1-1($C2)` end-to-end 2D glue**: `Exact17671SoundDecompV2` retains `CoinRoom11Cert.w11_c2_exact_ge_111` alongside the 10 green `c2_*` theorems.
- **Other trajectory inputs in `Exact17671SoundDecompV2`**: `4-2` pre-`col 30` play (`t = 0..200`), `col 30` post-clip trajectory hypotheses, `col 72→78` milestone timestamps, `4-2` warp room (`warpRoom_frames_ge_468_cert`), `8-3`, and `8-4` Rooms 1–3 / 5 retain their explicit trajectory hypotheses.
- **Objective dichotomy scope**: `usRom_objective_17671_or_ace_dichotomy` is scoped to a single run (`NonAceObjRunV3 pads d`); 2P elimination quantifies across all 1P runs in `nonAce_tasObjective_v3_17671` via `TwoPlayerElimAssumptions 17671`.
- **Minor existing docstring nit (`notes/162` verification `#128`)**: `UsRomAceBarrier.usRom_non_de15_writers_ne_2`'s docstring mentions `$9257 → 0` (certified inside `non_de15_rom_entries_cert`), while its 5 theorem conjuncts step `$82C9`, `$8481`, `$91E3`, `$927C`, and `$82F2`.
- **`Coverage.routeFloor`**: pre-existing `0`-fold bug left untouched outside owned files and bypassed via `DecompStripCert.routeFloor1`.

---

## 6. Verification Gates

| Gate | Result |
|---|---|
| `lake build NesMario.Bounds.HeadlineExactV3` | **Exit `0`** (`291` jobs, **`0` errors**, **`0` warnings** in `HeadlineExactV3.lean`) |
| Code-only hygiene scan (comments & strings stripped) | **`0` hits** for `native_decide`, `sorry`, `sorry_skip`, `admit`, `unsafe `, `partial `, `axiom ` |
| UTF-8 no-BOM collision check (`import NesMario.All` + `import NesMario.Bounds.HeadlineExactV3`) | **`COLL_EXIT=0`** |
| `#print axioms` (`15/15` public theorems) | **`BAD=0`**, **`non_nat=0`** (`0` `sorryAx`, `0` `ofReduceBool`, `0` `trustCompiler`) |

### Reproduce

```powershell
$env:PYTHONUTF8="1"
lake build NesMario.Bounds.HeadlineExactV3
[System.IO.File]::WriteAllText("$env:TEMP\coll_v3.lean", "import NesMario.All`nimport NesMario.Bounds.HeadlineExactV3`n", (New-Object System.Text.UTF8Encoding($false)))
lake env lean "$env:TEMP\coll_v3.lean"
```
