# 149 — Global No-ACE Bridge, Residual Partition, and Writer Closure

This note records Wave 3 closure work building on `notes/141-mode-dispatch-and-reduced-step-side.md` and `notes/146-mode-closure-and-pointer-invariants.md`:

- `NesMario/Proofs/GlobalNoAceBridge.lean` (**1,320 lines**; `lake build` **27.1s**, 0 errors, 0 warnings, 0 `sorry`/`axiom`/`unsafe`/`admit`/`partial`).
- Combined import & declaration collision check (`NesMario.All` + `IndirectSafety` + `ModeDispatchGuards` + `PointerAndIndexInv` + `ModeStateClosure` + `GlobalNoAceBridge`): **exit 0 (6.0s), 0 collisions**.
- Branch: `wave3-strip-global-dispatch` (base `8e63196`).
- No forbidden files modified (`NesMario.lean`, `NesMario/All.lean`, `notes/README.md`, and all pre-existing Wave 1/2 and core files untouched; untracked `scratch/` left untouched).

---

## 1. Complete Residual Partition of `36 zpIdxLowSites + 2 absIdxLowZpSites` (`376/376`)

`lowIdxPartitionCert_true` and `aywMaxBaseCert_true` extend `ModeStateClosure.indexedPartitionCert_true` to cover every remaining indexed mode/state store:

| Bucket | Count | Addressing / Base | Safe condition |
|---|---:|---|---|
| `zpIdxMidSites` *(Wave 2)* | **275** | `.zxw`/`.zxr`, `0x1E..0xDF` | `base + X < 0x100` |
| `zpIdxHighSites` *(Wave 2 + `aywMaxBaseCert_true`)* | **2** | `.zxw`/`.zxr`, `$B724/$B748` (`0xE4`) | `X < 0x1C` |
| `zpIdxLowBase15Sites` | **18** | `.zxw`/`.zxr`, `0x0F` | `X ≤ 13` |
| `zpIdxLowBase16Sites` | **16** | `.zxw`/`.zxr`, `0x16` | `X ≤ 6` |
| `zpIdxLowLoopSites` | **2** | `$C412: STA $01,X`, `$EFA9: STA $02,X` | `X ≤ 12` / `X ≤ 11` |
| `absIdxHighSites` *(Wave 2 + `.ayw` cert)* | **22** | non-`.ayw` `≤ 0x07DD`; `.ayw` `≤ 0x07D7` | `base + idx < 0x800` |
| `absIdxMid2Sites` *(Wave 2 + `.ayw` cert)* | **3** | non-`.ayw` `≤ 0x0761`; **0** `.ayw` sites | `base + idx < 0x770` |
| `absIdxMid1Sites` *(Wave 2 + `.ayw` cert)* | **36** | non-`.ayw` `≤ 0x0736`; `.ayw` `≤ 0x06AE` | `base + idx < 0x73C` |
| `absIdxLowZpSites` | **2** | `$C583: STA $000F,Y`, `$CF4A: STA $0001,Y` (`.ayw`) | `Y ≤ 13` / `Y ≤ 12` |

Exact `.ayw` bases verified across `absIdxHighSites` (`$8F75: $07D7`, `$8FB2: $07D7`, `$8FD6: $07B0`), `absIdxMid2Sites` (`[]`), and `absIdxMid1Sites` (`$9448: $06A1`, `$BAB0: $06AE`).

Proved theorems:
- `zpIdxLow36_safe_of_bounds`: discharges all **36/36** `zpIdxLowSites` under `LowIdxSlotBounds`.
- `absIdxLow2_safe_of_bounds`: discharges both **2/2** `absIdxLowZpSites` under `LowIdxSlotBounds`.
- `modeStateResidualIdxSafe_of_lowBounds`: reduces `ModeStateResidualIdxSafe` to `zpIdxMidSites`/`zpIdxHighSites` no-wrap, `AbsIdxRangeOk`, `LowIdxSlotBounds`, and the 9 `highStackIywSites`.
- `all376_indexed_safe_of_slot_bounds`: proves that whenever `X ≤ 5 ∧ Y ≤ 12`, **all 313/313 ZP-indexed and all 63/63 abs-indexed stores (`376/376`)** miss all 5 mode/state RAM bytes (leaving only `highStackIywSites`).
- `loop_entries_c40d_efa4_cf45_exec`: 1-tick symbolic `Bounds.tickN 1` entry proofs for `$C40D` (`X = 2`), `$EFA4` (`X = 5`), and `$CF45` (`Y = 2`).

---

## 2. All Remaining 8 Direct Writers of `ObjectOffset` (`$0008` → `17/17`)

Verified disjoint from `PointerAndIndexInv.w0008SmallImmEntries` (9/17, `disj08=true`). All 8 store PCs (`$9643, $BB98, $AF24, $B689, $BB7B, $CFF5, $D1A9, $D1B3`) are confirmed members of `w0008DirectSites` (length 17):

| Site | Theorem | Ticks | Result |
|---|---|---:|---|
| `$9641 → $9645` | `writer_9641_and7_0008_exec` | 2 | `AND #$07; STA $08` → unconditional `ram[0x08] ≤ 7` |
| `$BB96 → $BB9A` | `writer_bb96_0008_exec` | 2 | `LDX #$08; STX $08` → unconditional `ram[0x08] = 8` (confirms `$08 ≤ 6` is loop-local, not global) |
| `$B664, $B669 → $B68B` | `writer_b664_b669_to_b689_exec` | 3 | `LDX #$00/#$01; JSR $B689; STX $08` → unconditional `ram[0x08] ≤ 1`; `b689CallerCert_true` certifies `[$B666, $B66B]` are the sole 2 predecessors of `$B689` in `cfgEdges` |
| `$AF23 → $AF26` | `writer_af23_dex_0008_exec` | 2 | `DEX; STX $08` (`1 ≤ X ≤ 6 → ram[0x08] ≤ 5`) |
| `$B689, $BB7B, $CFF5` | `writer_stx_0008_exec` | 1 | `STX $08` (`X ≤ 6 → ram[0x08] ≤ 6`) |
| `$D1A6 → $D1AB` | `writer_d1a6_stx_0008_exec` | 2 | `LDX $06CF; STX $08` (`ram[0x6CF] ≤ 6 → ram[0x08] ≤ 6`) |
| `$D1B2 → $D1B5` | `writer_d1b2_pla_0008_exec` | 2 | `PLA; STA $08` (popped stack byte `≤ 6 → ram[0x08] ≤ 6`) |

*Honest note:* Static caller closure for `$B689` is certified over `cfgEdges` (same scope caveat as `notes/146`: dynamic return integrity remains guarded by `StackClosureInv` + `DispatchSafe`).

---

## 3. Extra ZP Pointer High-Byte Direct Writers (`$01` → `12/33`, `$07` → `19/31`)

All 5 new `$01` store PCs (`$80C1, $8974, $EBB2, $CEA8, $8721`) are confirmed members of `w0001DirectSites` (33) and disjoint from `w0001ImmEntries` (7, `disj01=true`). All 5 new `$07` store PCs (`$9BC2, $B6FE, $E380, $E702, $EFE7`) are confirmed members of `w0007DirectSites` (31) and disjoint from `w0007ImmEntries` (11), `$88E7`, `$9BEC`, and `$90D2` (`disj07=true`):

| Target | Site | Theorem | Ticks | Result |
|---|---|---|---:|---|
| `$01` | `$80BE → $80C3` | `writer_80be_01_vram_exec` | 2 | `VRAM_AddrTable_High` (`$806D`, 19B, all `∈ {0x03, 0x8C, 0x8D}`): `X < 19 → $01 ∉ {0x3F, 0x40}` |
| `$01` | `$8972 → $8976` | `writer_8972_01_and1f_exec` | 2 | `AND #$1F; STA $01` → unconditional `≤ 0x1F` (`∉ {0x3F, 0x40}`) |
| `$01` | `$EBAF → $EBB4` | `writer_ebaf_01_table_exec` | 2 | `LDA $E73F,X; STA $01` → **unconditional** for **all** `X : UInt8` (0 hits of `0x3F/0x40` in `$E73F..$E83E`) |
| `$01` | `$CEA5 → $CEAA` | `writer_cea5_01_table_exec` | 2 | `LDA $CCC7,Y; STA $01` (`Y < 64 → $01 ∉ {0x3F, 0x40}`) |
| `$01` | `$8721 → $8723` | `writer_8721_01_inc_exec` | 1 | `INC $01` (`$01 ∉ {0x3E, 0x3F} → $01' ∉ {0x3F, 0x40}`) |
| `$07` | `$9BC0, $B6FC` | `writer_9bc0_b6fc_07_and_exec` | 2 | `AND #$0F` / `AND #$01; STA $07` → unconditional `∉ {0x3F, 0x40}` |
| `$07` | `$E380, $E702, $EFE7` | `writer_dec_07_three_exec` | 1 | `DEC $07` (`$07 ∉ {0x40, 0x41} → $07' ∉ {0x3F, 0x40}`) |

*(Exact name note: the module header docstring in `GlobalNoAceBridge.lean` refers to the combined theorems above using individual names `loop_c40d_entry_exec` / `loop_efa4_entry_exec` / `loop_cf45_entry_exec` and `writer_9bc0_07_and0f_exec` / `writer_b6fc_07_and01_exec`; the actual exported names are `loop_entries_c40d_efa4_cf45_exec` and `writer_9bc0_b6fc_07_and_exec`.)*

New local helpers (`step_dec_zpr_g`, `step_ldx_abr_ram_g`, `step_lda_axr_rom_g`, `mAbsIdx_true_run_g`, `rdM_ta_g`, `rdM_rm_rom_g`, `extraOpTable_of_mem`) reuse only public `NmiDiscipline` / `IndirectSafety` / `CfgStep` lemmas. Note `$C16A` (`AND #$F0; STA $07`) preserves `0x40` (`0x40 &&& 0xF0 = 0x40`), so it is intentionally excluded.

Coverage summary for direct writers of `wAllPtrHiDirectSites` (68 total):
- `$00E8/$00EA/$00F6`: **4/4** proved (`PointerAndIndexInv`)
- `$0001`: **12/33** proved (7 `PointerAndIndexInv` + 5 `GlobalNoAceBridge`); **21/33** remaining
- `$0007`: **19/31** proved (1 `IndirectSafety` `$90D2` + 13 `PointerAndIndexInv` + 5 `GlobalNoAceBridge`); **12/31** remaining
- Total: **35/68** direct pointer high-byte writers proved (**33/68** remaining)

---

## 4. Unified `GlobalSafeInv`, `GlobalResidual`, & Bridge Theorems

- `GlobalSafeInv n` joins:
  1. `StackClosureInv n` (`StackStepClosure`)
  2. `(n.ram.get! 0x71F).toNat ≤ 8` (`DispatchGuards` / `DispatchClosure`)
  3. `ModeStateInv n` (`ModeDispatchGuards` / `ModeStateClosure`)
  4. `FlagpoleScoreInv n` (`PointerAndIndexInv`, honestly modeled on stack page 1)
  5. `IyrRomPtrBootOrRom n` (`PointerAndIndexInv`, boot-true `hi = 0 ∨ 0x80 ≤ hi` for `$E8/$EA/$F6`)
  6. `n.ram.get! 0x01 ≠ 0x3F ∧ n.ram.get! 0x01 ≠ 0x40 ∧ n.ram.get! 0x07 ≠ 0x3F ∧ n.ram.get! 0x07 ≠ 0x40`
- `globalSafeInv_boot : GlobalSafeInv smbBootState`: **completely unconditional** (zero residual hypotheses).
- `dispatchSafe_of_globalSafeInv`: derives `DispatchSafe n` from `GlobalSafeInv n` + `GlobalResidual n`.
- `reducedStepSide_of_globalSafeInv`: derives `ReducedStepSide n` from `GlobalSafeInv n` + `GlobalResidual n` (joining `IyrPtrHiSafeWeak` via `iyrPtrHiSafeWeak_of_zpPtrHiSafe`).
- `globalSafeInv_step_of_residuals`: single-tick preservation `GlobalSafeInv n → GlobalResidual n → GlobalSafeInv (cpuTick.run n).2` (using `stackClosureInv_sp_ge_dc` to discharge `0x16 ≤ n.s.toNat` for `FlagpoleScoreInv`, and internal `cpuTick_preserves_bootPtrHi_outside` for `IyrRomPtrBootOrRom` and `$01/$07`).
- `globalSafeInv_tickN_of_residuals`: `k`-tick induction from `smbBootState`.

### Exact remaining `GlobalResidual` fields (honest gap to unconditional no-ACE)

1. `tenDispatch`: the 10 non-mode `checkedDispatchSites` (with `$BDB1` reduced to `ram[0x71F] ≤ 8` via `guard_bdb1_of_stackClosure`).
2. `eightAgree`: `EightModeEntryAgree` outside the 8 entry sequences (discharged at entry by `ModeStateClosure.entry_agree_all_eight_exec`).
3. `absXWeak`: `AbsXSafeWeak` (15 loop-local `$08` sites + 2 `DigitsMath` sites; `$BB98 = 8` proves `$08 ≤ 6` must be proved loop-locally).
4. `iywWeak`: `IywPtrSafeWeak` (9 `highStackIywSites`).
5. `iyrRomLoaded`: `IyrRomPtrInv` (`0x80 ≤ $E8, $EA, $F6`) at the 39 ROM-table `nonJeIyrSites` (cold boot starts at `0`).
6. `rootNmi`: `RootNmiOnly` (hardware timing assumption: NMI fires only at root stack depth `k = 0`).
7. `step071F`: outside `$92B7`, `$92BF`, `w071fIndexedSites`, and `highStackIywSites`.
8. `stepModeState`: outside the 51 `wModeStateDirectSites` + `ModeStateResidualIdxSafe` (reduced by `all376_indexed_safe_of_slot_bounds` to `X ≤ 5 ∧ Y ≤ 12` + `highStackIywSites`).
9. `stepFlagpole`: outside `$DE70`, aliasing `ptrZpIndexedSites`/`flagpoleAbsIndexedSites`/`highStackIywSites`, plus trailing-NMI `0x13 ≤ s2.s.toNat`.
10. `stepPtrHi`: outside the 68 `wAllPtrHiDirectSites` (33 remaining `$01/$07` direct writers + remaining caller preconditions on proved writers) and aliasing `ptrZpIndexedSites`/`ptrAbsIndexedSites`/`highStackIywSites`.

---

## 5. Axiom & Verification Audit

- `lake build NesMario.Proofs.GlobalNoAceBridge`: **exit 0, 27.1s, 0 errors, 0 warnings**.
- Hygiene scan (`GlobalNoAceBridge.lean`, comments stripped): **0** `sorry`, `axiom`, `unsafe`, `admit`, `partial`.
- `#print axioms` (26 theorem reports inside `GlobalNoAceBridge.lean`, 192 total including transitive imports): **0 `sorryAx`, 0 `ofReduceBool`, 0 `trustCompiler`**, 64 unique non-standard witnesses (all named `native_decide` certificates), including the 7 new witnesses in `GlobalNoAceBridge.lean`:
  - `aywMaxBaseCert_true._native.native_decide.ax_1`
  - `b689CallerCert_true._native.native_decide.ax_1`
  - `extraOpSpecs_cert._native.native_decide.ax_1`
  - `extraPtrHiCert_true._native.native_decide.ax_1`
  - `lowIdxPartitionCert_true._native.native_decide.ax_1`
  - `romSlice_loops_cert._native.native_decide.ax_1`
  - `romSlice_objOfs_cert._native.native_decide.ax_1`
- `NesMario.All` + all 5 proof modules combined `lake env lean --stdin` import check: **exit 0 (6.0s), 0 declaration name collisions**.
- Exact `#eval` counts confirmed: `zp15=18 zp16=16 zpLoop=2 absLo=2`, `w0008=17 w0001=33 w0007=31 wAllPtrHi=68`, `wModeState=51 ptrZpIdx=313 ptrAbsIdx=55 highIyw=9 nonJeIyr=49`, `len01=7 len07=11 len08=9`, `disj01=true disj07=true disj08=true`.
