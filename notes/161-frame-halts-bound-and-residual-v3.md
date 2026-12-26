# 161 — Unconditional PPU Frame Termination (`FrameHaltsBound`) and `GlobalResidualV3`

This note records Campaign 3 Priority `(b)` building on `main` at `abe7de0` and `notes/155-global-residual-shrink-and-tick-refinement.md`:

- `NesMario/Proofs/FrameHaltsBound.lean` (**1,422 lines**; **0 errors, 0 warnings**, `0` `sorry`/`axiom`/`unsafe`/`admit`/`partial`, **`0` new `native_decide` witnesses**).
- `NesMario/Proofs/GlobalResidualV3.lean` (**5,282 lines**; **0 errors, 0 warnings**, `0` `sorry`/`axiom`/`unsafe`/`admit`/`partial`).
- `lake build NesMario.Proofs.FrameHaltsBound NesMario.Proofs.GlobalResidualV3`: **exit 0** (`259` jobs, `219.9s`, **0 errors, 0 warnings in owned files**).
- `tools/route/halts_and_residual_v3_check.py`: **exit 0**, **`TOTAL_DIFFS=0`** on `super-mario.nes` + `happylee_4m54_032_official.fm2` (`17,868` frames).
- Collision check (`import NesMario.All` + `import NesMario.Proofs.FrameHaltsBound` + `import NesMario.Proofs.GlobalResidualV3`, UTF-8 no-BOM): **exit 0, 0 warnings, 0 collisions**.
- Owned files only: no edits to `NesMario.lean`, `NesMario/All.lean`, `notes/README.md`, or any pre-existing `.lean`/`.py` file; untracked `scratch/` left untouched.

---

## 1. `FrameHaltsBound.lean` — Eliminating the `200,000`-Tick Termination Hypothesis

`NesMario/Proofs/FrameHaltsBound.lean` proves unconditional per-frame termination on the exact `262 × 341 = 89,342`-dot NES PPU grid, eliminating the fuel/termination hypothesis from `HaltsReadyV2` and `TraceHaltsReadyV2`:

- **`PpuCoordsValid n`** (`n.dy.toNat ≤ 261 ∧ n.dx.toNat ≤ 340`) holds after *every* `NesMario.reset` (`reset_ppuCoordsValid`) and therefore at `smbBootState` (`smbBootState_ppuCoordsValid`, zero `native_decide`).
- Preserved across `Ppu.tick` (`Ppu_tick_coordsValid`), `{ n with pad1 := pad }` (`ppuCoordsValid_pad1`), `{ n with frameReady := false }` (`ppuCoordsValid_clear_frameReady`), `readCpu`/`writeCpu`, `rawRead`/`rawWrite`/`rawDummy`, `dma`, `busRead`, `dummyRead`, `addr` (`addr_progM`), `exec` (`exec_progM`), `interrupt` (`interrupt_progM`), `cpuTick` (`cpuTick_ppuCoordsValid`), and `NesMario.step` (`step_ppuCoordsValid`).
- **Monotonicity of `frameReady`**: once `n.frameReady = true`, `Ppu.tick` (`Ppu_tick_frameReady_mono`), `busRead` (`busRead_fr_mono`), `addr`/`exec`/`interrupt`, and `cpuTick` (`cpuTick_frameReady_mono`) preserve `frameReady = true`.
- **Circular dot distance `ppuDotsTo241_1 dy dx := (241 * 341 + 89342 - (dy * 341 + dx)) % 89342`** (`< 89,342`, equals `0` iff `dy = 241 ∧ dx = 0`):
  - Every `Ppu.tick` from a valid state with `frameReady = false` either sets `frameReady = true` (at `(241, 0 → 1)`) or strictly decreases `ppuDotsTo241_1` (`Ppu_tick_dots_step`, `Ppu_tick_dots_lt`), handling the odd-frame pre-render skip `(261, 338) → (261, 340)` (decreases by `2`, never skips `(241, 0)`).
  - Every non-frozen `cpuTick` begins with `fetch` (`≥ 3` `Ppu.tick`s via `rawRead_progress`/`busRead_progress`), so if `(cpuTick.run n).2.frameReady = false`, `ppuDotsTo241_1` strictly decreases by `≥ 3` (`cpuTick_progress`).
  - Therefore `frameReady = true` is guaranteed within **`maxCpuTicksPerFrame := 29782`** (`⌊89,341 / 3⌋ + 2 ≤ 200,000`, `maxCpuTicksPerFrame_le_200000`).
- **Master unconditional termination bridges** (zero fuel/termination hypothesis):
  - `haltsReadyV2_29782_of_step_inv`
  - `haltsReadyV2_200000_of_step_inv`
  - `haltsReadyV2_200000_of_global_pred`
  - `traceHaltsReadyV2_of_globalResidual_inv_from` / `traceHaltsReadyV2_of_globalResidual_inv`
  - `smb_runFrames_globalSafeInv_of_residual_inv`

---

## 2. Before / After: `GlobalResidual` (V1) → `GlobalResidualV2` → `GlobalResidualV3`

| Metric / Field | V1 (`GlobalResidual`) | V2 (`GlobalResidualV2`) | V3 (`GlobalResidualV3` + `GlobalSafeInvV3`) |
|---|---:|---:|---:|
| Structure fields | **10** | **8** | **7** (`eightAgree` deleted entirely) |
| `eightAgree` (8 `OperMode` dispatch sites) | Raw assumption on `JSR` PCs | Propagated across 9 entry PCs | **Eliminated unconditionally** (`EightModeEntryAgreeV3`, `$8215` target exclusivity across all 18 `dispatchSites`) |
| `checkedDispatchSites` (`tenDispatch` → `sevenDispatch`) | 10 sites | 10 sites | **7 sites** (`$92C8`, `$BDBD`, `$D2E5` eliminated via `AreaParserTaskSafeV3` + `LocalDispatchGuardsV3`) |
| `absXWeak` / `absXWeakV2` / `absXObjOfsOnly` | 20 sites (raw) | 15 `objOfs` + 3 local + `DigitsMathLoopSafe` | **15 `objOfs` sites only** (`$84FA`, `$8F80`, `$B8A2` + `DigitsMathLoopSafeV3` folded into `GlobalSafeInvV3`) |
| Direct `$071F` writers `$92B7`, `$92BF` | Excluded in `step071F` | Excluded in `stepMemGuards` | **Eliminated** from `stepMemGuardsV3` (direct `cpuTick` proof via `AreaParserTaskSafeV3` + `$92C8` call-closure disjointness) |
| Direct `$010F` writer `$DE70` | Excluded in `stepFlagpole` | Excluded in `stepMemGuards` | **Eliminated** from `stepMemGuardsV3` (direct `cpuTick` proof via `FlagpoleWriterSafeV3`, `X ≤ 4`, `SP ≥ 0xDC`) |
| Trailing-NMI SP clause (`stepFlagpole.2.2`) | Residual assumption | Eliminated (`sp_ge_13_of_stackClosure`) | **Eliminated** |
| Direct pointer high-byte writers (`wAllPtrHiDirectSites`, 68 sites) | 68 PCs banned (`hnot68`) | `PtrHiDirectSafeV2` (47 closed, 21 cond, 4 ROM excluded) | `PtrHiDirectSafeV2` (unchanged) |
| `iywWeak` (9 `highStackIywSites`) | Residual | Residual | Residual (unchanged) |
| `iyrRomLoaded` (39 ROM-table `nonJeIyrSites`) | Residual | Residual | Residual (unchanged) |
| `rootNmi` (`RootNmiOnly`) | Residual | Residual | Residual (unchanged) |
| Frame termination fuel (`200,000` ticks) | Assumed (`HaltsReady`) | Assumed (`HaltsReadyV2` / `TraceHaltsReadyV2`) | **Eliminated unconditionally** (`≤ 29,782 ≤ 200,000` ticks via `FrameHaltsBound`) |

---

## 3. `GlobalResidualV3.lean` Folded Predicates, Key Fixes, & Honest Caveats

`GlobalSafeInvV3` pairs `base : GlobalSafeInv n` with 7 boot-true (`globalSafeInvV3_boot`) inductively preserved predicates:

1. **`EightModeEntryAgreeV3`**: all 8 `OperMode` dispatch blocks (`$8212..$B34E`) plus all 13 `JumpEngine` PCs (`$8E04..$8E16`). Certified exclusive to `$8215` across all 18 `dispatchSites` by `globalCfgV3Cert_true`.
2. **`DigitsMathLoopSafeV3`** (**fixes `$8F7A` exit over-constraint**): `PointerAndIndexInv.DigitsMathLoopSafe` required `X ≤ 5` at `$8F7A`, which fails on loop exit when `DEX` at `$8F79` wraps `0 → 0xFF` (`N = 1`). `DigitsMathLoopSafeV3` restricts `X ≤ 5` to the 16 core PCs (`digitsMathLoopCorePcs`) and records `(n.x.toNat ≤ 5 ∨ n.p &&& Flag.N ≠ 0)` at `$8F7A`, so `BPL` exits to `$8F7C` when `N = 1` (`digitsMathCoreV3Cert_true`, `addToScoreLoop_safe_of_digitsMathV3`).
3. **`LocalAbsXSafeV3`**: folds `$84F0..$84FA` (`4× LSR → TAX; ≤ 0x0F`), `$8F7E..$8F84` (`LDX #$06; DEX/BPL; ≤ 0x06`), and `$B899..$B8A2` (`LDY $010F; LDX $B850,Y; ≤ 4` using ROM table `[3, 3, 4, 4, 4]`).
4. **`FlagpoleWriterSafeV3`**: certifies `$DE61..$DE70` (`LDX #$04; ...; STX $010F`) with `1 ≤ X ≤ 4` (or `X = 0, Z = 1` at `$DE6E`), eliminating `n.pc ≠ 0xDE70` from `stepMemGuardsV3` directly via `s2_store_abw_ram` + `interrupt_preserves_10F_of_sp_ge_13`.
5. **`AreaParserTaskSafeV3`**: certifies `$92B0..$92BF` (`LDY $071F; BNE; LDY #$08; STY $071F; DEY; TYA; JSR $92C8; DEC $071F`), proving `ram[$071F] ≤ 8` at `$92B7` (`STY $071F` with `Y = 8`) and `$92BF` (`DEC $071F` with `1 ≤ ram[$071F] ≤ 8`) and eliminating `n.pc ≠ 0x92B7`, `n.pc ≠ 0x92BF`, and dispatch site `$92C8` (`A = Y - 1 ≤ 7 < 8`).
6. **`LocalDispatchGuardsV3`**: eliminates `$D2E5` (`CMP #$05; BCS; JSR $8E04`) and `$BDBD` (`JSR $BDF6; BCC; TYA; CMP #$09; BCC; SBC #$05; JSR $8E04`, using `bdf6ClosureCert_true` for exact 7-PC closure `$BDF6..$BE01`).
7. **`StackMetaInvV3`**: tracks `FramesWF`, `StackMatches`, JSR-return provenance, and `FramesAboveInClosure` for the sole callers of `$92BF` (`$92BC`) and `$BDB4` (`$BDB1`), plus exact `JumpEngine` `(1,2)/(1,1)/(1,0)` frame depths. Also handles the 3 pruned non-call edges (`$BEB1 → $BEB3`, `$D963 → $D965`, `$F3AF → $F3B1`) by proving them dead directly from `FlagsHold`.

**Key headline theorems**:
- `globalSafeInvV3_boot`, `framesWF_rest_unique`, `tenDispatch_of_v3`, `absXSafeWeak_of_v3`, `reducedStepSide_of_globalSafeInvV3`, `folded_target_pred`
- `globalSafeInvV3_step_of_residualV3`, `globalSafeInvV3_tickN_of_residualV3`
- `haltsReadyV3_29782_of_residualV3`, `haltsReadyV3_200000_of_residualV3`, `traceHaltsReadyV3_of_residualV3`, `haltsReady_of_residualV3`, `smb_runFrames_globalSafeInvV3_of_residualV3`
- `globalResidualV2_of_v3`, `haltsReadyV2_of_residualV3`, `traceHaltsReadyV2_of_residualV3`

### Honest Caveats & Empirical Findings
- **`$9743` (`checkedDispatchSitesV3`, 3 entries)**: sole direct writer of `$0733` in `shapeTable` (`k ≤ 2`) is `$9CA3` (`STA $0733`), so proving `$9743` unconditionally requires an aliasing guard ruling out indexed/indirect writes to `$0733`. This guard was **not** added to `stepMemGuardsV3`; `$9743` remains in `checkedDispatchSitesV3`.
- **Legacy V2 bridge (`haltsReadyV2_of_residualV3` / `traceHaltsReadyV2_of_residualV3`)**: takes V2-only syntactic exclusions `FrameV2Syn` / `TraceV2Syn` (`n.pc ∉ {$92B7, $92BF, $DE70}` and over-strong `$8F7A → X ≤ 5`) solely to match the unchanged legacy `HaltsReadyV2` type. The native V3 theorems (`haltsReadyV3_*`, `traceHaltsReadyV3_of_residualV3`, `haltsReady_of_residualV3`, `smb_runFrames_globalSafeInvV3_of_residualV3`) take **pure `GlobalResidualV3` with zero `hne3`, zero `h8f7a`, zero `hnot68`, and zero fuel/termination hypothesis**.
- **Pre-existing `GlobalSafeInv` empirical finding (`ram[0x01] = 0x40`)**: across the `17,868`-frame HappyLee `4:54.032` `cynes` trace, `ram[0x01]` hits `0x40` on **68 frames** (`samples=[(2755, 64, 8), (2756, 64, 8), (2961, 64, 8), (2992, 64, 8), (2993, 64, 8)]`, during `GameEngineSubroutine = 0x08`), while `ram[0x07]` never hits `{0x3F, 0x40}`. This is documented for future tightening of `GlobalSafeInv` (not modified here).
- **Static call-closure scope**: `c92c8ClosureCert_true` (`1,070` PCs, `0` hits on `$92B0..$92BF`), `bdf6ClosureCert_true` (`7` PCs), and `globalCfgV3Cert_true` certify over `shapeTable` (`k ≤ 2`) and `directStaticSuccs`, consistent with `notes/146`, `notes/149`, and `notes/155`.

---

## 4. Verification & Axiom Audit

### Differential & Exhaustive Audit (`tools/route/halts_and_residual_v3_check.py`)
```
[1/3] PPU grid exhaustive check: 89,342 dots x 2 skip modes, max_d=89341, max_cpuTicks=29782 < 200,000, diffs=0
[2/3] Static ROM/CFG audit: 18 dispatch sites (8 mode folded, 3/10 checked folded: $92C8/$BDBD/$D2E5; $9743 sole writer=$9CA3 needs $0733 aliasing guard; 7 data/style remain), $92C8 closure=1070 (0 hits on $92B0..$92BF), $BDF6 closure=7, all 103 folded PCs at k=1, diffs=0
[3/3] cynes full-TAS check (17868 frames): max_071F=7<=8, max_010F=0<5, max_0733=0<3, scratch_ram01_0x40=68 (documented finding; samples=[(2755, 64, 8), (2756, 64, 8), (2961, 64, 8), (2992, 64, 8), (2993, 64, 8)]), diffs=0
TOTAL_DIFFS=0
```

### Build, Hygiene, & Collision Checks
- `lake build NesMario.Proofs.FrameHaltsBound NesMario.Proofs.GlobalResidualV3`: **exit 0 (`259` jobs, `219.9s`), `0` errors, `0` warnings in owned files**.
- Code-only hygiene scan (comments stripped): `FrameHaltsBound.lean` (`1,422` lines): `0` hits; `GlobalResidualV3.lean` (`5,282` lines): `0` hits for `sorry` / `axiom` / `unsafe` / `admit` / `partial`.
- Collision check (`import NesMario.All`, `import NesMario.Proofs.FrameHaltsBound`, `import NesMario.Proofs.GlobalResidualV3`): **exit 0, 0 collisions**.

### `#print axioms` Audit (`0` `sorryAx`, `0` `ofReduceBool`, `0` `trustCompiler`)
Across **826** transitively printed theorems in the build log plus **25** standalone checks on `FrameHaltsBound` (`BAD=0` across all; `865` unique named `_native.native_decide.ax_*` witnesses total, `0` new in `FrameHaltsBound`, `276` V3-scoped witnesses in `GlobalResidualV3`):

- **`FrameHaltsBound.lean` (25 theorems, `0` bad)**:
  - `ppuDotsTo241_1_lt`: `0` axioms total.
  - All 19 other core PPU/CPU/reset/step theorems (`ppuDotsTo241_1_eq_zero_iff`, `Ppu_tick_*`, `raw*_progress`, `dma_progress`, `busRead_progress`, `addr_progM`, `exec_progM`, `interrupt_progM`, `cpuTick_*`, `reset_ppuCoordsValid`, `smbBootState_ppuCoordsValid`, `step_ppuCoordsValid`): `3` std (`propext, Classical.choice, Quot.sound`), **`0` extra**.
  - `haltsReadyV2_29782_of_step_inv`, `haltsReadyV2_200000_of_step_inv`, `haltsReadyV2_200000_of_global_pred`: `3` std / `47` extra (existing V2 witnesses only).
  - `traceHaltsReadyV2_of_globalResidual_inv`: `3` std / `61` extra; `smb_runFrames_globalSafeInv_of_residual_inv`: `3` std / `62` extra.
- **`GlobalResidualV3.lean` (20 theorems, `0` bad)**:
  - `framesWF_rest_unique`, `absXSafeWeak_of_v3`: `3` std / **`0` extra**.
  - `checkedDispatchSites_v3_partition`, `c92c8ClosureCert_true`, `bdf6ClosureCert_true`, `globalCfgV3Cert_true`, `digitsMathCoreV3Cert_true`, `tenDispatch_of_v3`: `3` std / `1` extra.
  - `reducedStepSide_of_globalSafeInvV3`: `3` std / `6` extra; `globalSafeInvV3_boot`: `3` std / `15` extra; `folded_target_pred`: `3` std / `47` extra.
  - `globalSafeInvV3_step_of_residualV3`, `haltsReadyV3_29782_of_residualV3`, `haltsReadyV3_200000_of_residualV3`, `haltsReady_of_residualV3`, `haltsReadyV2_of_residualV3`: `3` std / `335` extra.
  - `globalSafeInvV3_tickN_of_residualV3`, `traceHaltsReadyV3_of_residualV3`, `traceHaltsReadyV2_of_residualV3`: `3` std / `349` extra.
  - `smb_runFrames_globalSafeInvV3_of_residualV3`: `3` std / `350` extra.
