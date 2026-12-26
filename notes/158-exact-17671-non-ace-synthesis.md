# 158 — Exact 8/8-World `17,671 / 17,671` Non-ACE Optimality Synthesis

Campaign 2 Wave 2 Step 3 capstone (`paths-reset`, base `main` at `cdebf1a`, `513/513` jobs green).

Owned files added (zero edits to existing `.lean`/`.py` files, `NesMario.lean`, `NesMario/All.lean`, `notes/README.md`, or `scratch/`):
- [`NesMario/Bounds/HeadlineExact17671.lean`](../NesMario/Bounds/HeadlineExact17671.lean) (`890` lines, **`0` `native_decide`**, `0` warnings, `0` `sorry`/`admit`/custom `axiom`/`unsafe`/`partial`, `0` `Room84EarlyCert` unsound Pareto bridge references)
- [`notes/158-exact-17671-non-ace-synthesis.md`](../notes/158-exact-17671-non-ace-synthesis.md) (this synthesis note)

---

## 1. Master Table — All 8/8 Exact Worlds (`17,671 / 17,671`, Gap `0`)

| World | Frame Range | HappyLee (4:54.032) | Certified Bound | Gap | Primary Theorems Wired into `Exact17671SoundDecomp` |
| --- | --- | ---: | ---: | ---: | --- |
| **1-1** | `[195, 1945)` | `1,750` | **`1,750`** | **`0`** | `Rooms11And12Cert.w11_seg1_ge_368` (`368`), `CoinRoom11Cert.w11_c2_exact_ge_111` (`111`), `w11_t0_11_ge_126` (`126`), `w11_pre_sft4_exact_1622`, `w11_grid_exact_1750` (`SFT4 = 1817, ITC = 20`) |
| **1-2** | `[1945, 3980)` | `2,035` | **`2,035`** | **`0`** | `Rooms11And12Cert.intro29_exact_ge_334` (`334`), `w12_c0_exact_ge_1273` (`1,083 + 15 + 75 + 100`), `CoinRoom11Cert.w12_after_ret_sound_ge_100` (`R1112_4` retired), `w12_grid_exact_2035_of_parts` (`7`f slack before `3815, ITC = 19`) |
| **4-1** | `[3980, 6043)` | `2,063` | **`2,063`** | **`0`** | `FrameRuleGrid.w41_grid_exact_2063` (`1 + segRefundBound 401 1437 + 125 + 32`, `5923, ITC = 12`) |
| **4-2** | `[6043, 7932)` | `1,889` | **`1,889`** | **`0`** | `Room42ExactCert.warpRoom_frames_ge_468_cert` (`468`), `world42_exact_1889_cert` (`617 + 584 + 468 = 1669`), `FrameRuleGrid.w42_grid_exact_1889_of_1719` (`587 + 468 + 47`, `7772, ITC = 14`) |
| **8-1** | `[7932, 10978)` | `3,046` | **`3,046`** | **`0`** | `FrameRuleGrid.w81_grid_exact_3046` (`1 + segRefundBound 301 2404 + 125 + 32`, `10703, ITC = 3`) |
| **8-2** | `[10978, 13121)` | `2,143` | **`2,143`** | **`0`** | `FrameRuleGrid.w82_play_t0_a2_ge_1825` + `w82_grid_exact_2143` (`12847, ITC = 2`) |
| **8-3** | `[13121, 15222)` | `2,101` | **`2,101`** | **`0`** | `Room84R3And83Cert.w83_play_to_3414_ge_1366` + `w83_joint_play_t0_ge_1538_full` (`1,366 + 172 = 1,538`, `1816`, gap `2 ≤ 9 = flagpoleEarlySlack 11`) + `w83_grid_exact_2101_of_1366` (`14939, ITC = 11`); `headline_exact_17671_via_v4` uses `1367` (`1817`) |
| **8-4** | `[15222, 17866)` | `2,644` | **`2,644`** | **`0`** | `Room84Soundness.room1_sound_ge_524` (`524`), `room2_sound_ge_267` (`267`), `Room84R3And83Cert.room3_exact_ge_195` (`195`), `HANDRUNG_PROVEN` (`684`), `n84_4 ≥ 696`, `FinalRoomCert.finalRoom_frames_ge_279_cert` (`n84_5 + 1 ≥ 279 ≥ 278`) |
| **TOTAL** | **`[195, 17866)`** | **`17,671`** | **`17,671`** | **`0`** | **`world_bounds_exact_17671_table`, `headline_exact_17671`, `headline_exact_17671_via_v4`** |

---

## 2. Full 20-Rung Monotonicity Ladder (`headline_exact_ladder_20_rungs`)

Verified in Lean with axiom `[propext]` only:

| Rung | Expression | Bound (frames) | Gap vs `17,671` | % of TAS |
| ---: | --- | ---: | ---: | ---: |
| 1 | `routeBoundRamp84Proven` | `11,735` | `5,936` | `66.41%` |
| 2 | `+ endLevelBound (530)` | `12,265` | `5,406` | `69.41%` |
| 3 | `+ loadFramesTotal (1,057)` | `13,322` | `4,349` | `75.39%` |
| 4 | Load / transition tightening | `13,482` | `4,189` | `76.29%` |
| 5 | Early route/endgame tightening | `14,988` | `2,683` | `84.82%` |
| 6 | Intermediate tightening | `15,007` | `2,664` | `84.92%` |
| 7 | Pre-V2 baseline | `15,054` | `2,617` | `85.19%` |
| 8 | `headlineT1ABase` | `16,674` | `997` | `94.36%` |
| 9 | `headlineT1A` | `17,080` | `591` | `96.66%` |
| 10 | `headlineT1B` | `17,138` | `533` | `96.98%` |
| 11 | `headlineT2` | `17,174` | `497` | `97.19%` |
| 12 | `headlineV3Cons` | `17,265` | `406` | `97.70%` |
| 13 | `headlineV3T1A` | `17,301` | `370` | `97.91%` |
| 14 | `headlineV3T1B` | `17,359` | `312` | `98.23%` |
| 15 | `headlineV3T2` | `17,387` | `284` | `98.39%` |
| 16 | `headlineV4T1A` | `17,501` | `170` | `99.04%` |
| 17 | `headlineV4T1B` | `17,543` | `128` | `99.28%` |
| 18 | `headlineV4T2` | `17,564` | `107` | `99.39%` |
| 19 | `headlineExact7of8` (7/8 exact; `1-1` last `21`f rule open) | `17,650` | `21` | `99.88%` |
| **20** | **`headlineExact17671` (8/8 exact)** | **`17,671`** | **`0`** | **`100.00%`** |

---

## 3. What Campaign 2 Stripped & Closed

| Eliminated Item / Assumption | Module / Note | How It Was Closed |
| --- | --- | --- |
| **`W6` warp chamber, `t = 0..32` prefix, and wrapper** | `Room42Bridge.lean` (`notes/153`), `Room42ExactCert.lean` (`notes/157`) | `warpChamber_from_7642_ge_80` (all `256` bytes), `entry7246_x24_32_le_16208`, and `warpRoom_frames_ge_{468,469,472_air,473_air24,473_from7561_air}_cert` fixing `clamp24`, `skid10`, and `k * 456`. |
| **`R84_6` & `xZone`/`paretoSorted` bridge theorems** | `Room84Soundness.lean`, `Room84R3And83Cert.lean` (`notes/152`), `FinalRoomCert.lean`, `HeadlineExact17671.lean` | Replaced by `room1_sound_ge_524`, `room2_sound_ge_267`, `room3_exact_ge_195`, and `finalRoom_frames_ge_279_cert`; zero `xZone` or `paretoSorted` references in `HeadlineExact17671.lean`. |
| **`R1112_4` (`1-2($C0)` return soundness)** | `CoinRoom11Cert.lean` (`notes/156`) | Retired via public `w12RetSuccsFixed` (all 3 `#84` tightenings), `w12RetMaxLFixed_sound`, `w12_after_ret_fixed_check_all` (`330` DP calls, `0` fails), and `w12_after_ret_sound_ge_100`. |
| **`R1112_5` (`1-1($C2)` gap `4..5`f) & `1-1` `T0`** | `Rooms11And12Cert.lean` (`notes/152`), `CoinRoom11Cert.lean` (`notes/156`) | Closed `106/107 → 111` via 4-phase exact certs (`c2PadClasses`, `c2DedupMax`, `yi ∈ {3,4}` `24,093`-state check) and `w11_t0_11_ge_126` → `w11_grid_exact_1750`. |
| **`hstart0` and broken `RouteSegment.isReset`** | `ResetAndTwoPlayerElim.lean` (`notes/154`) | Corrected `HalfwayPageNybbles` (`$91BD..$91CC`, not `$AF28`; W8 all `0`), defined `isTrueReset` (`noTrueReset referencePath = true`), and proved `eraseTrueResetWalk_mem_routePaths` eliminating both `hnoReset` and `hstart0`. |
| **2-Player mode (`$077A`, `$0753`)** | `ResetAndTwoPlayerElim.lean` (`notes/154`) | Full 32 KiB PRG scan (`$077A` sole writer `$8293` title screen; `$0753` sole writer `$9292` `TransposePlayers`), `twoPlayer_cannot_beat_onePlayer`, and `cynes` verification (`0` shortcuts, min death-to-control penalty `361`f `≥ 151`f). |
| **`PauseRoutine` (`$0777` lockout & wall-time cost)** | `PhysicsTickRefinement.lean` (`notes/155`), `FrameRuleGrid.lean` | `pauseRoutine_start_toggle_exec`, `pauseRoutine_clear_d7_exec`, `pauseRoutine_44frame_lockout` (`[propext, Quot.sound]`), wired alongside `pause_toggle_strictly_slower` in `physics_timing_refinements_verified`. |
| **`DecTimers`, `ITC` 21f cycle, `DelayToAreaEnd`** | `PhysicsTickRefinement.lean` (`notes/155`), `HeadlineExact17671.lean` | `decTimers_step_exec`, `itc_21frame_period` (`[propext, Quot.sound]`), `delayToAreaEnd_exec` wired in `physics_timing_refinements_verified` and `physics_cputick_exec_specs_verified`. *(Note from `#82`: `residual_shrink_audit.py` prints `DecTimers ok=16763, reloads=800, diffs=0`; `notes/155` text had `16765`.)* |
| **`stepFlagpole.2.2` (`0x13 ≤ s2.s`)** | `GlobalResidualShrink.lean` (`notes/155`) | Eliminated unconditionally via `sp_ge_13_of_stackClosure` (handles `JumpEngine` `PLA` `$8E06`/`$8E09` and sole `TXS` `$8009` via `NmiQuiet`). |
| **`68/68` direct `$01/$07/$E8/$EA/$F6` writers & `hnot68`** | `GlobalResidualShrink.lean` (`notes/155`), `HeadlineExact17671.lean` | `47/68` closed without external RAM preconditions (`+12` over `35/68`: `+8 $01`, `+4 $07`, `4/4 $E8/$EA/$F6`) and `21/68` external-data-dependent writers certified via `cpuTick_preserves_01_07_at_all64_stackInv` → `68/68` accounted for. `GlobalResidualV2` drops from `10 → 8` fields with **zero `hnot68`**. |
| **`#77` ignored-pads note (`Bounds.tickN i smbBootState`)** | `HeadlineExact17671.lean` | Replaced by pad-driven **`HaltsReadyV2` / `TraceHaltsReadyV2`**, `haltsReady_of_haltsReadyV2`, `stepAux_globalSafeInv_of_haltsReadyV2`, `step_globalSafeInv_and_frameBoundary_v2`, `runFrames_globalSafeInv_and_next_exact`, and `smb_runFrames_globalSafeInv_v2` along the exact `NesMario.step` pad trace. |

---

## 4. Honest Residual Interface (`NonAceAssumptionsV2` / `NonAceObjAssumptionsV2`)

Every remaining machine-to-model obligation is explicit and unhidden in `NesMario/Bounds/HeadlineExact17671.lean`:

| Layer | Explicit Remaining Hypothesis / Scope |
| --- | --- |
| **Per-tick CPU / NMI non-ACE (`GlobalResidualShrink`)** | `TraceHaltsReadyV2 pads smbBootState` (`HaltsReadyV2 200000` along the pad-driven trace, requiring `GlobalResidualV2` on every pre-boundary tick — zero `hnot68`, zero ignored pads). `PhysicsTickRefinement` execution specs assume `NesMario.Static.LocalClean n` (no NMI interruption / DMA stall / fault during the short basic block). Static sole-caller certs (`newCallerCerts_true`) are over `cfgEdges`. |
| **1-player & route skeleton (`RouteOnePlayer`, `ResetAndTwoPlayerElim`, `VineAndPathBridge`)** | `Inv`, `invBoot`, `invStep`, `invOnePlayer`, `invFrameCase`; `activeResets : ActiveResetsRevisit [] (machineKeyTrace smbBootState pads)`; `romLegal`; `erasedComponents : RunComponentObligationV3Cert (compressKeys out) pads.length` (subsumes within-area `HalfwayPage` death non-shortcut bound); `finishRouteKey` (`isAxeEnd → ⟨7, 3, 3⟩`). |
| **`Smb.objective` & 2P (`NonAceObjAssumptionsV2`)** | `objToAxeEnd` (`c ≤ 4,041`; `21,712 - 4,041 = 17,671`), `numPlayersLe1`, `currentPlayerLe1`, and `twoPlayerElim : TwoPlayerElimAssumptions 17671` (P1-alive bisimulation on text/palette reads + P1-death swap to P2 at `(0,0,0)` with `≥ 151`f penalty). |
| **World `1-2` (`R1112_1..R1112_3`) & `R1112_4` rep** | `R1112_1` (ROM slices certified against `smbPrg`), `R1112_2` (`RemainingRooms.RR3` `col 168` clip `15`f + `WarpZoneControl = 4`), `R1112_3` (tunnel `cols 168..176` stays `st = 0`). `w12_after_ret_sound_ge_100` certifies bucket representative `vr0 = lo` (`330` DP calls in Lean; `mid`/`hi` `606` calls checked in `coin_room11_check.py`). |
| **World `1-1($C2)` (`CoinRoom11Cert`)** | `w11_c2_exact_ge_111` takes the 4 phase-exit disjunctions as hypotheses (not yet mechanically linked to the full 2D tile engine for `c2NoEarly25Check` and `c2Yi34NoDy12Check`), and `w11_c2_run173_sound` starts from `w11C2Phase3Inits` (`v = 24.ff, fc ∈ {1,2,3}, md = 1, rp = false, rt ∈ {0,10}`; extended `md`/`rt`/air envelope verified in Python). |
| **World `4-2` (`Room42ExactCert`, `M6` & `F_warp`)** | `warpRoom_frames_ge_468_cert` takes explicit trajectory hypotheses `hvC_pos`, `hnoCol`, `hcross`, `hdropAir`, `hgoal`, `hn120`. Main-room `stepWarp_m3Succs_sound` / `m3EmptyHM_sound` take explicit `hcol`, `warpNoSideHit`, `hx640`, `hp`, `hair`, `hsteps`. Coin-tracked `col 30` earliest exit `tExit ≥ 218` (BFS), `0x04` `SideCheck` `+1 px/f` ejection at `f = 6803` (`cynes`), and `col 22/72/78/80` climb timing linking `mPostUnion3_col72_78_empty` (`576`) to `583` remain outside Lean. |
| **World `8-3` & `8-4`** | `Exact17671SoundDecomp` takes `DryLegRun`, slide/walk envelopes for `8-3`, and `Room84Soundness` / `room3_exact_ge_195` / `FinalRoomCert` trajectory hypotheses for `8-4` (`n84_4 ≥ 696`, `HANDRUNG_PROVEN = 684`). |
| **Pre-existing `Coverage.routeFloor` bug** | `NesMario/Bounds/Coverage.lean:43-46` returns `0` for every list (`routeFloor [] = 0`); left untouched outside owned scope and bypassed cleanly via `Optimal17671.routeFloorNonempty` + `Coverage.exists_case_bound`. |

---

## 5. Verification Gates & `#print axioms` Summary

- **`lake build NesMario.Bounds.HeadlineExact17671`**: **exit `0`** (`255` jobs, **`0` errors, `0` warnings** in `HeadlineExact17671.lean`).
- **Code-only hygiene scan** (comments and strings stripped): **`0`** hits for `\bsorry\b`, `\badmit\b`, `\baxiom\b`, `\bunsafe\b`, `\bpartial\b`, **`\bnative_decide\b`**, `\bxZone\b`, `\bparetoSorted\b`, `\bRoom84EarlyCert\.bridge\b`.
- **UTF-8 no-BOM collision check** (`import NesMario.All` + `import NesMario.Bounds.HeadlineExact17671`): **exit `0`**.
- **`#print axioms`** (**`20/20` clean, `BAD_COUNT = 0`, `0` `sorryAx` / `ofReduceBool` / `trustCompiler` / unexpected axioms**):

| Theorem | Total | Standard Axioms | Named `native_decide` Witnesses |
| --- | ---: | --- | ---: |
| `world_bounds_exact_17671_table` | `0` | `[]` | `0` |
| `headline_exact_ladder_20_rungs` | `1` | `[propext]` | `0` |
| `w83_grid_exact_2101_of_1366` | `2` | `[propext, Quot.sound]` | `0` |
| `w12_grid_exact_2035_of_parts` | `2` | `[propext, Quot.sound]` | `0` |
| `headline_exact_17671_via_v4` | `2` | `[propext, Quot.sound]` | `0` |
| `globalSafeInv_pad1`, `globalSafeInv_clear_frameReady` | `3` | `[propext, Classical.choice, Quot.sound]` | `0` |
| `physics_timing_refinements_verified` | `3` | `[propext, Classical.choice, Quot.sound]` | `0` |
| `physics_cputick_exec_specs_verified` | `10` | `[propext, Classical.choice, Quot.sound]` | `7` |
| `headline_exact_17671` | `15` | `[propext, Classical.choice, Quot.sound]` | `12` |
| `haltsReady_of_haltsReadyV2` | `50` | `[propext, Classical.choice, Quot.sound]` | `47` |
| `stepAux_globalSafeInv_of_haltsReadyV2` | `50` | `[propext, Classical.choice, Quot.sound]` | `47` |
| `step_globalSafeInv_and_frameBoundary_v2` | `50` | `[propext, Classical.choice, Quot.sound]` | `47` |
| `runFrames_globalSafeInv_and_next_exact` | `50` | `[propext, Classical.choice, Quot.sound]` | `47` |
| `smb_runFrames_globalSafeInv_v2` | `65` | `[propext, Classical.choice, Quot.sound]` | `62` |
| `nonAce_tasObjective_ge_17671_legacy` | `66` | `[propext, Classical.choice, Quot.sound]` | `63` |
| `nonAce_axeEndOptimal_17671_legacy` | `78` | `[propext, Classical.choice, Quot.sound]` | `75` |
| `nonAce_v2_safe_and_classified` | `127` | `[propext, Classical.choice, Quot.sound]` | `124` |
| **`nonAce_axeEndOptimal_exact_17671`** | **`139`** | `[propext, Classical.choice, Quot.sound]` | **`136`** |
| **`nonAce_tasObjective_exact_17671`** | **`139`** | `[propext, Classical.choice, Quot.sound]` | **`136`** |

The `12` named `native_decide` witnesses of `headline_exact_17671` are: `w12_after_ret_fixed_check_all`, `finalRoom_dp_empty_at_26`, `soundXFrontier_empty_at_32`, `warp_exact_drop22_ge_468`, `r2_stageB_20_cert`, `r3_caseB_check_all`, `r3_mode1_all40_le`, `r3_ret_all456_all31_lt`, `r3_spawn45_real_cert`, `r1_spawn45_exact_cert`, `r2_spawn45_exact_cert`, and `w11_seg1_spawn45_cert`.
