# 155 — Global Residual Shrinkage and Core Timing `cpuTick` Refinement

This note records Campaign 2 Priority `(a)` building on `notes/149-global-noace-bridge-and-residuals.md`:

- `NesMario/Proofs/GlobalResidualShrink.lean` (**2,587 lines**; `lake build` **141s**, 0 errors, 0 warnings, 0 `sorry`/`axiom`/`unsafe`/`admit`/`partial`).
- `NesMario/Proofs/PhysicsTickRefinement.lean` (**1,526 lines**; `lake build` **149s**, 0 errors, 0 warnings, 0 `sorry`/`axiom`/`unsafe`/`admit`/`partial`).
- `tools/route/residual_shrink_audit.py`: **exit 0**, **0 diffs vs `cynes`** on `super-mario.nes` + `happylee_4m54_032_official.fm2`.
- Combined collision check (`import NesMario.All`, `import NesMario.Proofs.GlobalResidualShrink`, `import NesMario.Proofs.PhysicsTickRefinement`): **exit 0, 0 warnings, 0 collisions**.
- Owned files only: no edits to `NesMario.lean`, `NesMario/All.lean`, `notes/README.md`, or any pre-existing `.lean`/`.py` file; untracked `scratch/` left untouched.

---

## 1. Before / After: `GlobalResidual` → `GlobalResidualV2`

| Metric | Before (`GlobalNoAceBridge.GlobalResidual`) | After (`GlobalResidualShrink.GlobalResidualV2`) |
|---|---:|---:|
| Structure fields | **10** | **8** (`stepFlagpole.2.2` eliminated; `step071F`/`stepModeState`/`stepFlagpole.1-2` merged into `stepMemGuards`) |
| Trailing-NMI SP clause (`stepFlagpole.2.2`: `0x13 ≤ s2.s.toNat`) | Residual assumption | **Eliminated unconditionally** via `sp_ge_13_of_stackClosure` |
| Blanket direct pointer high-byte exclusion (`wAllPtrHiDirectSites`, 68 sites) | **68** PCs banned (`n.pc ∉ wAllPtrHiDirectSites`) | Replaced by `PtrHiDirectSafeV2` (`PtrHiWriterValOk n ∧ n.pc ∉ wIyrRomPtrDirectSites`) |
| `$0001` direct writers closed structurally / unconditionally / at entry | **12 / 33** | **20 / 33** (**+8**: `$88D0, $8989, $BBD7, $C4D1, $C730, $CE9A, $D576, $D580`) |
| `$0007` direct writers closed structurally / unconditionally / at entry | **19 / 31** | **23 / 31** (**+4**: `$8E14, $9809, $BFE9, $EFBE`) |
| `$00E8/$00EA/$00F6` direct writers closed | **4 / 4** | **4 / 4** (unchanged, `PointerAndIndexInv`) |
| Total direct pointer high-byte writers closed without external RAM preconditions | **35 / 68** | **47 / 68** (**+12**) |
| Remaining external-data-dependent `$01`/`$07` writers with exact `cpuTick` certificates | 0 (unclassified 33) | **21 / 68** (`13 $01 + 8 $07`), all covered by `cpuTick_preserves_01_07_at_all64_writers`, `wPtrHiCond21_exec`, and `cpuTick_preserves_01_07_at_all64_stackInv` → **68 / 68** accounted for |
| `EightModeEntryAgree` (8 `LDA addr → JSR $8E04` blocks) | Raw assumption on `JSR` PCs | Propagated across all 9 block entry PCs (`eightBlockCfgCert_true`, `eightAgree_propagates_across_blocks`) |
| `DigitsMath` sites (`$8F87`, `$8F91`) inside `highStackAbsXSites` | Raw `AbsXSafeWeak` | Loop-inductive `DigitsMathLoopSafe` across `$8F66..$8F94` (`digitsMathLoopCert_true`, `digitsMathLoop_step_exec`) |
| `absXObjOffsetSites` (15 sites) inside `highStackAbsXSites` | Raw `X ≤ 6` | Kernel-checked `absXObjOffset15_safe_of_le6` (and sharp `absXObjOffset15_safe_even_at_8` for `X ≤ 0xB0`) |
| `stepPtrHi` preservation without `hnot68` | Requires `n.pc ∉ wAllPtrHiDirectSites` | `globalSafeInv_step_of_residualV2` and `globalSafeInv_tickN_of_residualV2` take pure `GlobalResidualV2` (**zero `hnot68`**) |

*Honest bridge caveat:* `globalResidual_of_v2` takes an explicit `hnot68 : n.pc ∉ wAllPtrHiDirectSites` argument solely because the legacy `GlobalNoAceBridge.GlobalResidual.stepPtrHi` field literally states `n.pc ∉ wAllPtrHiDirectSites`. The V2 preservation theorems (`reducedStepSide_of_globalSafeInv_v2`, `globalSafeInv_step_of_residualV2`, `globalSafeInv_tickN_of_residualV2`) do **not** take `hnot68`.

---

## 2. `GlobalResidualShrink.lean` Results

### 2.1 Complete Discharge & Classification of All 33 Remaining `$0001` (21) & `$0007` (12) Writers

`ptrHiPartitionV2_true` verifies the exact partition of `w0001DirectSites` (33) and `w0007DirectSites` (31) (`12 + 8 + 13 = 33`, `19 + 4 + 8 = 31`, `21` conditional), plus exact opcodes (`STA/STX/STY zp` except `INC $01` at `$8721` and `DEC $07` at `$E380, $E702, $EFE7`).

**12 newly discharged writers (no external RAM value hypothesis):**

| Target | Site | Theorem | Notes |
|---|---|---|---|
| `$01` | `$8989` | `writer_8989_01_attrib_exec` | `LDA $01; ADC #$C0; STA $01` — output in `{0xC0..0xFF, 0x00}` (`attrib_add8_loop_safe` also proves all 7 `AttribLoop` iterations at `$899D` avoid `{0x3F, 0x40}`) |
| `$01` | `$BBD7` | `writer_bbd7_01_const3_exec` | Constant `0x03` |
| `$01` | `$C4D1` | `writer_c4d1_01_and03_exec` | `AND #$03; STA $01` (`≤ 0x03`) |
| `$01` | `$C730` | `writer_c730_01_enemyid_exec` | Sole `cfgEdges` preds `$C723, $C72F` (`newCallerCerts_true`) |
| `$01` | `$CE9A` | `writer_ce9a_01_firebar_exec` | Firebar routine (`CMP #$09` carry cert) |
| `$01` | `$D576`, `$D580` | `writer_d576_d580_01_nt_exec` | Nametable high-byte bit construction (`nt_hi_bits_cert`), `$D580` chained from `$D576` |
| `$01` | `$88D0` | `writer_88d0_01_drawmt_exec` | `DrawMTLoop`, sole `cfgEdges` preds `$88CF, $8941`, `X ≤ 12` |
| `$07` | `$9809` | `writer_9809_07_castle_split_exec` | `JSR GetLrgObjAttrib` (`$9BC7` entry) |
| `$07` | `$BFE9` | `writer_bfe9_07_alteryp_exec` | `AlterYPosition` |
| `$07` | `$EFBE` | `writer_efbe_07_renderplayer_exec` | `RenderPlayer`, sole `cfgEdges` preds `$EF4A, $EF77` |
| `$07` | `$8E14` | `writer_8e14_07_jumpengine_exec` | `JumpEngine`; `all8DispatchHiGe80_true` certifies all 8 dispatch tables have `hi ≥ 0x80` |

**21 external-data-dependent writers** (exact source preconditions in `PtrHiWriterValOk`):
- `$0001` (13): `[$899D, $8A99, $8ECB, $9497, $B7D7, $B801, $BF15, $D691, $DA56, $DD0D, $E258, $E2A6, $E2EB]`
- `$0007` (8): `[$9B1C, $C021, $C16C, $CD7B, $CE06, $D410, $F200, $F243]`
- Certified uniformly via `cpuTick_preserves_01_07_at_all64_writers`, `wPtrHiCond21_exec`, and `cpuTick_preserves_01_07_at_all64_stackInv` (the latter holds under `StackInv` alone even if `dmaPending` or trailing `interrupt` fires, via `interrupt_preserves_zp_ptr_bytes`).
- `writer_cond_computed_examples_exec` gives exact 2-tick source-expression certificates for `$C16A → $C16E` (`(A &&& 0xF0) ≠ 0x40`), `$9496 → $9499` (`Y ∉ {0x3E, 0x3F}`), and `$DD0C → $DD0F` (pulled stack byte `∉ {0x3F, 0x40}`).

*Honest note:* Static sole-caller closure (`newCallerCerts_true`) is certified over `cfgEdges`, matching the scope caveat in `notes/146` and `notes/149`.

### 2.2 `EightModeEntryAgree` Propagation, Loop-Local `AbsX`, and `sp_ge_13_of_stackClosure`

- **`eightBlockCfgCert_true` & `eightAgree_propagates_across_blocks`**: verifies CFG predecessors and ROM bytes for all 9 entry PCs (`[0x8212, 0x8231, 0x838B, 0x83A0, 0x8567, 0x9218, 0xAEDC, 0xB04A, 0xB343]`, including the `$838B → $83A0` Victory bridge and `$B343..$B34E` `Player_State` guard) and proves `Bounds.tickN k` (`k ∈ {1, 2, 3, 5}`) reaches `eightModeDispatchSites` with `EightModeEntryAgree m` and `m.a.toNat < len`.
- **`digitsMathLoopCert_true` & `digitsMathLoop_step_exec`**: proves single-tick `cpuTick` preservation of `X ≤ 5` across all 17 PCs of `DigitsMathRoutine` (`$8F68..$8F94`, covering `$8F87` and `$8F91`), with `$8F79: DEX` decrementing `1 ≤ X ≤ 5 → X' ≤ 4` and exiting to `$8F7C` when `X = 0`.
- **`objOffset_15_cert_true`, `absXObjOffset15_safe_of_le6`, `absXObjOffset15_safe_even_at_8`**: proves all 15 `absXObjOffsetSites` satisfy `base + X ≤ 0x1DC` not only for `X ≤ 6`, but up to `X ≤ 0xB0`.
- **`sp_ge_13_of_stackClosure`**: proves `StackClosureInv n → s2.nmiDelay = true → 0x13 ≤ s2.s.toNat` directly from `shape_pull_headroom_cert`, `exec_sp_delta_bounds`, and `addr_run_s_s`:
  - Handles the two `PLA` instructions inside `JumpEngine` (`$8E06` with `rem = 2`, `$8E09` with `rem = 1`) via `JumpEnginePcInv`.
  - Handles the sole `TXS` instruction in `shapeTable` (`$8009`, `txs_only_8009_cert`), where `pre8046_8009_cert` proves `isPre8046Pc 0x8009 = true`, `k = 0`, `fs = []`, so `StackClosureInv` supplies `NmiQuiet n`, contradicting `s2.nmiDelay = true` via `cpuTick_nmiQuiet`.

---

## 3. `PhysicsTickRefinement.lean` — Direct `NesMario.cpuTick` Timing Proofs

All theorems execute directly on `NesMario.cpuTick` + `NesMario.smbPrg` under explicit `LocalClean` (no NMI interruption / DMA stall / fault during the short basic block):

| Routine | ROM Slice | Theorems | Exact Property |
|---|---|---|---|
| `DecTimers` | `$8100..$8118` (25 B) | `decTimersLoop_exec`, `decTimers_reload_exec`, `decTimers_step_exec`, `itc_21frame_period` | If `ram[$077F] = 0`, reloads `$077F := 0x14` (20) and decrements active timers across `$0780..$07A3` (incl. `$07A0` and `$0787`). If `1 ≤ ram[$077F] ≤ 0x14`, decrements `$077F` by 1 and decrements `$0780..$0794` while leaving `$0795..$07A3` (incl. `$07A0`) unchanged. `itc_21frame_period` proves the exact 21-frame cycle with **only `[propext, Quot.sound]`** (zero `native_decide`). |
| `PauseRoutine` | `$8182..$81C5` (68 B) | `pauseRoutine_countdown_exec`, `pauseRoutine_start_toggle_exec`, `pauseRoutine_clear_d7_exec`, `pauseRoutine_44frame_lockout` | Start edge (`$06FC &&& 0x10 ≠ 0`, `$0776 &&& 0x80 = 0`) takes 16 ticks (`$819D → $81C5`), sets `GamePauseTimer` `$0777 := 0x2B` (43), toggles bit 0 and sets bit 7 of `$0776`, and writes `$FA := old_$0776 + 1`. No-Start clears bit 7 in 6 ticks. Countdown decrements `$0777` in 3 ticks. `pauseRoutine_44frame_lockout` proves the 43-tick nonzero countdown (`44` frames incl. trigger) with **only `[propext, Quot.sound]`**. |
| `DelayToAreaEnd` | `$D3A2..$D3AF` (14 B) | `delayToAreaEnd_exec` | Single-frame execution from `$D3A5` (`X ≤ 6`): returns to `$D3AF` in 2 ticks if `ram[$0796 + X] ≠ 0`, in 4 ticks if `ram[$0796 + X] = 0 ∧ ram[$07B1] ≠ 0`, or increments `$0746` and jumps to `$D3A1` in 5 ticks if both are 0. |

*Note on ROM range:* The actual `DecTimers` loop is `$8100..$8118` (25 B, exiting at `$8119`) and `PauseRoutine` is `$8182..$81C5` (68 B); `PauseTimer` is `$0777` (not `$0776`, which holds `GamePauseStatus`).

### Differential Verification vs `cynes` (`tools/route/residual_shrink_audit.py`)

- `DecTimers`: `ok=16765 (reloads=800, decs=15965), diffs=0` across `happylee_4m54_032_official.fm2`.
- `PauseRoutine`: `ok=46, diffs=0` (pause / 43-frame countdown / clear / unpause).
- Script also reports the exact ROM byte slices for `DecTimers`, `PauseRoutine`, `RaiseFlagSetoffFworks` (`$D34E..$D364`, 23 B), and `DelayToAreaEnd`, plus the 21 `$0001` and 12 `$0007` remaining direct writers.

---

## 4. Verification & Axiom Audit

- `lake build NesMario.Proofs.GlobalResidualShrink NesMario.Proofs.PhysicsTickRefinement`: **exit 0 (145 jobs)**; `GlobalResidualShrink` built in **141s** (0 errors, 0 warnings), `PhysicsTickRefinement` built in **149s** / replayed clean (0 errors, 0 warnings).
- Hygiene scan (comments stripped):
  - `NesMario/Proofs/GlobalResidualShrink.lean`: `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `admit`, `0` `partial`.
  - `NesMario/Proofs/PhysicsTickRefinement.lean`: `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `admit`, `0` `partial`.
- Collision check (`import NesMario.All` + `GlobalResidualShrink` + `PhysicsTickRefinement`): **exit 0, 0 collisions**.
- `#print axioms` (**37 theorems total**: 29 in `GlobalResidualShrink.lean`, 8 in `PhysicsTickRefinement.lean`):
  - **0 `sorryAx`, 0 `ofReduceBool`, 0 `trustCompiler`**.
  - Pure standard axioms (`0` `native_decide` witnesses): `attrib_add8_loop_safe`, `itc_21frame_period`, `pauseRoutine_44frame_lockout` (`[propext, Quot.sound]`).
  - **123** unique non-standard witnesses total (including transitive imports), all named `native_decide` certificates, of which **51** are newly introduced in these two modules (`ptrHiPartitionV2_true`, `all8DispatchHiGe80_true`, `newCallerCerts_true`, `extraOpsS_cert`, `extraOpsT_cert`, `rs_*`/`rw_*` ROM slices, `eightBlockCfgCert_true`, `digitsMathLoopCert_true`, `digitsMathLoop_step_exec`, `objOffset_15_cert_true`, `pre8046_8009_cert`, `shape_pull_headroom_cert`, `txs_only_8009_cert`, `romSlice_decTimers_cert`, `romSlice_pause_cert`, `romSlice_endgame_cert`, `pause_eor_ora_80_cert`, `setNZ_N_iff_ge128`, `setNZ_Z_iff_zero`, `attrib_adc_c0_cert`, `firebar_ce8f_cert`, `firebar_cmp9_carry`, `nt_hi_bits_cert`, `wPtrHiCond21_exec`, `writer_88d0_01_drawmt_exec`, `writer_ce9a_01_firebar_exec`, `writer_cond_computed_examples_exec`, `writer_d576_d580_01_nt_exec`).
- Key headline theorem axiom counts (`std` / `extra` non-standard `native_decide` witnesses):
  - `decTimersLoop_exec`, `decTimers_reload_exec`, `decTimers_step_exec`: `3 / 6`
  - `pauseRoutine_start_toggle_exec`: `3 / 6`; `pauseRoutine_clear_d7_exec`: `3 / 5`; `delayToAreaEnd_exec`: `3 / 5`
  - `sp_ge_13_of_stackClosure`, `globalResidual_of_v2`: `3 / 7`
  - `reducedStepSide_of_globalSafeInv_v2`: `3 / 5`
  - `globalSafeInv_step_of_residualV2`: `3 / 47`
  - `globalSafeInv_tickN_of_residualV2`: `3 / 61`
