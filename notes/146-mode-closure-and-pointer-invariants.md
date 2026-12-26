# 146 — Mode/State Closure, Indexed Store Partitions, and Pointer/Index Invariants

This note records Wave 2 closure work on the open obligations listed in `notes/141-mode-dispatch-and-reduced-step-side.md` §5 (items 1–5):

- `NesMario/Proofs/ModeStateClosure.lean` (**1,102 lines**; `lake build` **10.7s**, 0 errors, 0 warnings, 0 `sorry`/`axiom`/`unsafe`/`admit`/`partial`)
- `NesMario/Proofs/PointerAndIndexInv.lean` (**1,555 lines**; `lake build` **26.5s**, 0 errors, 0 warnings, 0 `sorry`/`axiom`/`unsafe`/`admit`/`partial`)
- Combined import & declaration collision check (`NesMario.All` + `IndirectSafety` + `ModeDispatchGuards` + `PointerAndIndexInv` + `ModeStateClosure`): **exit 0, 0 collisions**.
- No forbidden files modified (`NesMario.lean`, `NesMario/All.lean`, `notes/README.md`, and all pre-existing Wave 1 / core files untouched).

---

## 1. `ModeStateClosure.lean`

### 1.1 Kernel-checked CFG reachability (`incReachCert_true`)

Certified over `cfgNodes` (10,712 nodes) and `cfgEdges` (12,531 edges), stopping expansion at `RTS` (`$60`), `RTI` (`$40`), `JMP (ind)` (`$6C`), and `JSR JumpEngine` (`$20 $04 $8E`). The certificate also verifies:
- All **8 `JumpEngine` tables** match ROM byte-for-byte (`operModeTargets`, `titleTargets`, `victoryTargets`, `screenRoutineTargets`, `gameOverTargets`, `gameModeTargets`, `gameEngineTargets`, `playerStateTargets`).
- Every regular `JSR` node in `cfgNodes` (593 nodes) has **both** its fallthrough (`pc + 3`) and callee target in `cfgEdges`, and every `RTS` node has **0** outgoing edges.

Exact reachability results:
- **5 `INC $073C` sites** (`$85EE, $86A2, $86F6, $8745, $88AA`): reverse-CFG closure stops cleanly inside `ScreenRoutine[0..13]` with **zero orphan roots** and never hits `ScreenRoutine[14]` (`$8749`). Forward-CFG from `$8749` hits `[]` (`inc_073c_dispatch_safe` bridges to `writer_073c_inc_exec`).
- **6 `INC $0772` sites** (`$845D, $874E, $905D, $90C8, $9233, $D009`):
  - `T0($8FCF)`, `G0($8FE4)` → `[$905D]` (`0 + 1 = 1 < 4`)
  - `T2($9061)`, `G2($9071)` → `[$90C8]` (`2 + 1 = 3 < 4`)
  - `V0($CFEC)` → `[$D009]` (`0 + 1 = 1 < 5`)
  - `V1($83B0)` → `[$874E]` (`1 + 1 = 2 < 5`)
  - `V2($83BD)`, `V3($83F6)` → `[$845D]` (`2/3 + 1 ≤ 4 < 5`)
  - `O0($9224)` → `[$9233]` (`0 + 1 = 1 < 3`)
  - `T3($8245)`, `G3($AEEA)`, `V4($8461)`, `O2($9237)` → `[]`
  - `T1/G1/O1($8567)` → `[]` before `ScreenRoutine` dispatch; inside `ScreenRoutine[0..14]`, only indices `{6, 12, 13, 14}` reach `[$874E]` (`task = 1 → 2 < 3 ≤ modeTaskLimit m`).
  - Reverse-CFG orphan-root checks pass for all 6 sites (`inc_0772_dispatch_safe` bridges to `writer_0772_inc_exec`).
- **`$82F2` (`INC $0770`)**: forward-reachable only from `T3($8245)` across all 16 task entries.
- **`$B2BF` (`INC $0E`)**: forward-reachable only from `GE[4]($B2A4)` (`FlagpoleSlide`) across all 13 `GameEngineSubroutine` entries.
- **`$D948` (`SetPRout`)**: `setPRoutCallerCert_true` certifies exact static callers `[$D849, $D946]`, `$D849 ← [$D847]`, `$D847 ← [$D837, $D845]`, and `$D946 ← [$D944, $D963]`.

*Scope caveat:* CFG reachability closes static intra-procedural and callee-entry callers in `cfgNodes`; dynamic return-address / `JumpEngine` dispatch integrity remains guarded by `StackClosureInv` + `DispatchSafe`.

### 1.2 All 6 remaining direct writers via symbolic `Bounds.tickN`

| Site | Theorem | Ticks | Result |
|---|---|---:|---|
| `$846D → $8478` | `writer_846d_to_8478_exec` | 4 | Unconditional `ram[0x772] = 0` (discharges `$8475` `A = 0`) |
| `$926F → $9281` | `writer_926f_to_9281_exec` | 7 | Unconditional `$0E = 0, $0772 = 0, $0770 = 1` (discharges `$9277` `A = 0`) |
| `$D835, $D845, $D944, $D961 → $D94C` | `writer_setprout_all_four_callers_exec` | 6 / 5 / 4 / 5 | Unconditional `$0E < 13, $1D < 4` (all 4 `SetPRout` callers; `$D961` proves `LDA #$0B; BNE` always branches via `lda_nz_bne_taken_cert`) |
| `$82F2 → $82F5` | `writer_82f2_title3_exec` | 1 | `(0, 3) → (1, 3)` preserving full `ModeStateInv` (`3 < 4`) |
| `$B2BF → $B2C1` | `writer_b2bf_flagpole_exec` | 1 | `$0E = 4 → 5 < 13` |
| `$8031 → $8034` | `writer_8031_boot_exec` | 1 | ROM cert for `$802B: JSR $90CC; STA $4011; STA $0770` + `A = 0 → $0770 = 0` |

### 1.3 Indexed store partition & range-safety discharge (`indexedPartitionCert_true`)

Exact partition of `wModeStateZpIndexedSites` (**313** PCs, all `.zxw`/`.zxr`) and `wModeStateAbsIndexedSites` (**63** PCs, 53 `.axw` / 3 `.axm` / 7 `.ayw`):

| Bucket | Count | Bases | Safe condition |
|---|---:|---|---|
| `zpIdxMidSites` | **275** | `0x1E..0xDF` | `base + X < 0x100` |
| `zpIdxHighSites` | **2** | `0xE4` (`$B724, $B748`) | `X < 0x1C` (`base + X < 0x100`) |
| `zpIdxLowSites` *(residual)* | **36** | `{0x01, 0x02, 0x0F, 0x16}` | direct alias check |
| `absIdxHighSites` | **22** | `0x780..0x7DD` | `base + idx < 0x800` |
| `absIdxMid2Sites` | **3** | `$8E8E:$074A, $929E:$075A, $92A2:$0761` | `base + idx < 0x770` |
| `absIdxMid1Sites` | **36** | `0x600..0x736` | `base + idx < 0x73C` |
| `absIdxLowZpSites` *(residual)* | **2** | `$C583:$000F, $CF4A:$0001` (both `.ayw`) | direct alias check |

Proved theorems:
- `modeState_zp_idx_safe_of_ranges` (**277/313** ZP-indexed stores discharged by no-wrap `base + X < 0x100`).
- `modeState_abs_idx_safe_of_ranges` (**61/63** abs-indexed stores discharged by `AbsIdxRangeOk`).
- `absIdx61_safe_of_idx_le_5`: whenever `absIdxReg n ≤ 5`, **all 61/63** non-low-ZP abs-indexed stores miss all 5 mode/state addresses.
- `cpuTick_preserves_modeStateInv_of_ranges` and `stackClosure_preserves_modeStateInv_of_ranges`: bridge directly into `ModeDispatchGuards`, shrinking the indexed residual from 376 stores to **36 low-ZP + 2 low-abs** (plus the 9 `highStackIywSites`).

### 1.4 `EightModeEntryAgree` entry-sequence closure

- `entry_838b_to_83a3_exec`: 2-tick Victory bridge (`$838B: JSR $83A0` followed by `$83A0: LDA $0772`), establishing `ram[0x770] = 2 ∧ A = ram[0x772]` at `$83A3`.
- `entry_agree_all_eight_exec`: lifts all 8 `ModeDispatchGuards.entry_*_exec` theorems (plus `$838B`) to prove `EightModeEntryAgree` and `ModeStateInv` preservation on arrival at each `JSR JumpEngine` PC (including stack-page and `$0789` non-interference on `$838B` and `$B343`).
- `dispatchSafe_at_all_eight_entries`: removes the `EightModeEntryAgree` hypothesis at the 8 entry PCs (plus `$838B`), leaving only `ModeStateInv` + `ModeDispatchEntryPre`.

---

## 2. `PointerAndIndexInv.lean`

### 2.1 Kernel-checked writer census (`pointerAndIndexWriterCert_true`)

Exact direct store/RMW counts in `cfgNodes` and indexed filter counts in `nonIrqShapePcs`:
- **Direct writers**: `$010F` = **1** (`$DE70`), `$0008` = **17**, `$00E8` = **2** (`$9C56, $9CB1`), `$00EA` = **1** (`$9C41`), `$00F6` = **1** (`$F706`), `$0001` = **33**, `$0007` = **31** (`wAllPtrHiDirectSites` = **68**).
- **Indexed filters**: `ptrZpIndexedSites` = **313**, `ptrAbsIndexedSites` = **55**, `flagpoleAbsIndexedSites` = **23**, `objOfsAbsIndexedSites` = **31**.
- **ROM table check**: all **49/49** `MusicHeaderData` offset entries (`romByteAt (0xF90D + i)`) index into `romByteAt (0xF90F + off) ∈ [0xF9, 0xFE]` (`≥ 0x80`).
- **Immediate-entry certs**: `w0008SmallImmEntries` = **9** (`imm ≤ 5`), `w0001ImmEntries` = **7** (`∉ {0x3F, 0x40}`), `w0007ImmEntries` = **11** (`∉ {0x3F, 0x40}`).

### 2.2 `FlagpoleScore`, `DigitsMathRoutine`, and `ObjectOffset`

- `FlagpoleScoreInv` (`ram[0x10F] < 5`):
  - `flagpoleScoreInv_boot`: true at `smbBootState`.
  - `writer_de61_entry_exec` (1 tick: `LDX #$04`) and `writer_de70_flagpoleScore_exec` (1 tick: `STX $010F`, `X < 5 → FlagpoleScoreInv`).
  - `cpuTick_preserves_flagpoleScoreInv_outside`: **honestly accounts for `$010F` living on stack page 1 (`$0100..$01FF`)**, using `stack_ne_10f_cert` (256-case kernel check for `sp ≥ 0x10`) and slack-indexed `AgreeS` / `SpPresP` combinators under explicit stack-pointer headroom (`0x16 ≤ n.s.toNat` and `0x13 ≤ s2.s.toNat` before any trailing NMI push; `StackClosureInv` supplies `0xDC ≤ n.s.toNat` via `stackClosureInv_sp_ge_dc`).
- `DigitsMathRoutine` (`$8F87`, `$8F91`):
  - `digitsMath_entry_exec` (1 tick: `$8F66: LDX #$05`) and `addToScoreLoop_safe_of_digitsMath` (pure `[propext]`).
- `ObjectOffset` (`$0008`):
  - `writer_0008_nine_small_exec` discharges **9/17** direct writers (`LDX #imm; STX $08`, `imm ≤ 5`).
  - ROM audit note (not separate Lean `tickN` theorems in `PointerAndIndexInv.lean`): `$9641: AND #$07; STA $08` bounds `$08 ≤ 7`, and `$BB96: LDX #$08; STX $08` **sets `$08 = 8`**, so `$08 ≤ 6` is a **loop-local** invariant at the 15 `absXObjOffsetSites`, not a global RAM invariant. The remaining 6 direct writers (`$AF24, $B689, $BB7B, $CFF5, $D1A9, $D1B3`) remain open.

### 2.3 ZP pointer high-byte invariants (`$01, $07, $E8, $EA, $F6`)

- **Cold-boot reality**: `smbBootState` zeroes RAM (`$01=$07=$E8=$EA=$F6=0`), so `IyrRomPtrInv` (`0x80 ≤ hi`) is **false** at cold boot; `iyrRomPtrBootOrRom_boot` proves the boot-true predicate (`hi = 0 ∨ 0x80 ≤ hi`).
- **4/4 direct writers of `$E8, $EA, $F6` proved symbolically**:
  - `writer_9c3e_ea_exec` (`Y < 34 → 0x80 ≤ ram[0xEA]`)
  - `writer_9c53_e8_exec` (`Y < 34 → 0x80 ≤ ram[0xE8]`)
  - `writer_9cad_e8_exec` (`0x80 ≤ ram[0xE8] < 0xFF → 0x80 ≤ ram'[0xE8]`)
  - `writer_f703_f6_exec` (`∃ i < 49, Y = romByteAt (0xF90D + i) → 0x80 ≤ ram[0xF6]`)
- **Direct writers of `$01` (33) and `$07` (31)**:
  - `writer_0001_seven_imm_exec`: **7/33** literal `$01` writers (`∉ {0x3F, 0x40}`).
  - `writer_0007_eleven_imm_exec`: **11/31** literal `$07` writers (`∉ {0x3F, 0x40}`).
  - `writer_88e2_07_metatile_exec`: `$88E2 → $88E7` (`MetatileGraphics_High`, `Y < 4 → $07 ∉ {0x3F, 0x40}`).
  - `writer_9be7_07_blockbuf_exec`: `$9BE7 → $9BEC` (`BlockBufferAddr`, `Y < 2 → $07 = 0x05`).
  - Outside-writer preservation: `cpuTick_preserves_iyrRomPtrInv_outside` (outside 4 direct writers) and `cpuTick_preserves_zpPtrHiSafe_outside` (outside 68 direct writers).
  - ROM audit note (not a separate Lean `tickN` theorem): `$80BE: LDA $806D,X; STA $01` loads `VRAM_AddrTable_High` (`$806D..$807F`, 19 bytes, all `∈ {0x03, 0x8C, 0x8D}`).

*(Minor docstring note: `PointerAndIndexInv.lean`'s module header mentions `$80BE`, `$9641`, `$BB96`, `$F6F5`, and `DigitsMathLoopInv`; the exact proved names in that file are the theorems listed above, `DigitsMathLoopSafe`, and `writer_f703_f6_exec`.)*

---

## 3. Axiom & Collision Verification

Verified via `lake build` and a combined `lake env lean --stdin` script importing `NesMario.All` + `IndirectSafety` + `ModeDispatchGuards` + `PointerAndIndexInv` + `ModeStateClosure`:

- **Declaration collisions**: `0` (`RC=0`).
- **Axiom audit across 38 `#print axioms` reports** (19 from `ModeStateClosure.lean`, 19 from `PointerAndIndexInv.lean`):
  - `sorryAx`: **0**
  - `Lean.ofReduceBool`: **0**
  - `Lean.trustCompiler`: **0**
  - Unexpected axioms: **0**
  - Pure `[propext]`: `addToScoreLoop_safe_of_digitsMath`.
  - All other theorems depend solely on `[propext, Classical.choice, Quot.sound]` and named kernel `native_decide` witnesses (60 unique witness axioms across the transitive dependency graph, including `incReachCert_true`, `setPRoutCallerCert_true`, `indexedPartitionCert_true`, `pointerAndIndexWriterCert_true`, `flagpoleScoreInv_boot`, `iyrRomPtrBootOrRom_boot`, `stack_ne_10f_cert`, `lda_nz_bne_taken_cert`, `romSlice_*_cert`, and Wave 1 / `Static` certificates).

---

## 4. Honest List of Remaining Open Obligations

1. **Dynamic caller/dispatch preconditions** connecting `ModeStateClosure` into a single closed step theorem: `Inc073cSlotPre`, `Inc0772SlotPre`, `ModeDispatchEntryPre`, and `InitializeMemory` (`$90CC`) returning `A = 0` to `$8031`.
2. **Residual indexed & indirect mode/state non-aliasing**: **36** low-ZP indexed stores (`zpIdxLowSites`), **2** low-ZP abs-indexed stores (`absIdxLowZpSites`: `$C583, $CF4A`), the **9** `highStackIywSites`, plus runtime range bounds discharging `ModeStateResidualIdxSafe` for the 277 + 61 partitioned sites.
3. **Remaining `ObjectOffset` (`$08`) writers & loop-local bounds**: 8/17 direct writers outside `w0008SmallImmEntries` (including `$BB98 = 8`), plus loop-local proofs that `ObjectOffset ≤ 6` at the 15 `absXObjOffsetSites` and `X ≤ 5` across the `DigitsMathRoutine` loop body (`$8F68..$8F94`).
4. **Remaining computed ZP pointer high-byte writers**: 26/33 `$01` writers (including `$80BE` `VRAM_AddrTable_High` and `$8721: INC $01`) and 18/31 `$07` writers (including `$90D2` and 3 `DEC $07` sites), plus caller bounds (`Y < 34` at `$9C3E/$9C53`, valid `MusicHeaderData` offset at `$F703`, `$E8 < 0xFF` at `$9CAD`, `Y < 4` at `$88E2`, `Y < 2` at `$9BE7`, `A < 0x20` for `GetBlockBufferAddr`).
5. **`RootNmiOnly`** (NMI delivery only at stack depth `k = 0`) and the remaining **10 `checkedDispatchSites`** (`DispatchClosure.lean` / `DispatchGuards.lean`).
