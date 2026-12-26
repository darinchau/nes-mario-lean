# 141 — Mode/State Dispatch Guards and Weakened `ReducedStepSide`

This note records the formal and empirical closure work discharging the 8 global mode/state
`JumpEngine` dispatch sites (`eightModeDispatchSites`) and shrinking the non-dispatch conjuncts of
`ReducedStepSide` (`highStackAbsXSites`, `highStackIywSites`, `nonJeIyrSites`, and `RootNmiOnly`).

## Artifacts

- `NesMario/Proofs/IndirectSafety.lean` (2,240 lines; `lake build` **30s**, 0 errors, 1 unused-simp warning at line 1706)
- `NesMario/Proofs/ModeDispatchGuards.lean` (1,453 lines; `lake build` **29s**, 0 errors, 0 warnings)
- `tools/route/mode_dispatch_audit.py` (writes `.cache/route/mode_dispatch_audit.json`, parses `CfgData.lean` and `StackShapeData.lean` directly)
- No forbidden files modified (`NesMario.lean`, `NesMario/All.lean`, `notes/README.md`, `StackStepClosure.lean`, `DispatchGuards.lean`, `DispatchClosure.lean`, `DispatchCert.lean` untouched).
- In-memory import check (`import NesMario.All; import NesMario.Proofs.IndirectSafety; import NesMario.Proofs.ModeDispatchGuards`): **exit 0, 0 collisions** (122 public declarations audited against 3,788 existing declarations).

## 1. The 8 Mode/State Dispatch Sites (`eightModeDispatchSites`)

Verified directly against `decompiled.html`, ROM bytes (`modeStateWriterCert_true`), and
`Bounds.tickN` symbolic entry theorems:

| Site | Len | RAM byte | Routine / Mode condition | Entry theorem |
|---|---:|---|---|---|
| `$8215` | 4 | `$0770` (`OperMode`) | unconditional (`< 4`) | `entry_8212_to_8215_exec` (1 tick) |
| `$8234` | 4 | `$0772` (`OperMode_Task`) | `OperMode = 0` (`< 4`) | `entry_8231_to_8234_exec` (1 tick) |
| `$83A3` | 5 | `$0772` (`OperMode_Task`) | `OperMode = 2` (`< 5`) | `entry_83a0_to_83a3_exec` (1 tick) |
| `$856A` | 15 | `$073C` (`ScreenRoutineTask`) | unconditional (`< 15`) | `entry_8567_to_856a_exec` (1 tick) |
| `$921B` | 3 | `$0772` (`OperMode_Task`) | `OperMode = 3` (`< 3`) | `entry_9218_to_921b_exec` (1 tick) |
| `$AEDF` | 4 | `$0772` (`OperMode_Task`) | `OperMode = 1` (`< 4`) | `entry_aedc_to_aedf_exec` (1 tick) |
| `$B04C` | 13 | `$000E` (`GameEngineSubroutine`) | unconditional (`< 13`) | `entry_b04a_to_b04c_exec` (1 tick) |
| `$B34E` | 4 | `$001D` (`Player_State`) | unconditional (`< 4`) | `entry_b343_to_b34e_exec` (3 or 5 ticks) |

Confirmation on `$921B` (`GameOverMode`): `decompiled.html` lines 2738–2743 confirm `$9218: lda $0772`
loads **`OperMode_Task`** (`$0772`, len 3: `SetupGameOver`, `ScreenRoutines`, `RunGameOver`), not
`AreaParserTaskNum`.

HappyLee TAS runtime audit (`cynes`, `happylee_4m54_032_official.fm2`):
- Boot (`smbBootState`): `$0770=0, $0772=0, $073C=0, $000E=0, $001D=0` (`modeStateInv_boot` kernel-proved).
- Observed maxima: `0770 ≤ 2`, `073C ≤ 14`, `000E ≤ 8`, `001D ≤ 3`, and `OperMode_Task` by mode `{0: 3, 1: 3, 2: 0, 3: 0}`.

## 2. Complete ROM Writer Census (`modeStateWriterCert_true`)

Kernel-checked against `cfgNodes` (10,712 nodes) and `nonIrqShapePcs` (10,693 nodes):

- **Direct stores/RMWs = 51 total** (`wModeStateDirectSites`):
  - `$0770` (`OperMode`): **8** — `$8031 STA, $82CB STA, $82F2 INC, $8483 STA, $91E5 STA, $9260 STA, $927E STA, $DE15 STA`
  - `$0772` (`OperMode_Task`): **14** — `$82CE STA, $82FD STA, $845D INC, $8475 STA, $874E INC, $905D INC, $90C8 INC, $91E0 STA, $9233 INC, $925A STA, $9279 STA, $B218 STA, $D009 INC, $DE10 STA`
  - `$073C` (`ScreenRoutineTask`): **7** — `$85EE INC, $86A2 INC, $86E2 STA, $86F6 INC, $8745 INC, $88AA INC, $9226 STA`
  - `$000E` (`GameEngineSubroutine`): **12** — `$91BA STA, $9277 STA, $B0D5 STA, $B1B8 STA, $B27A STA, $B2BF INC, $B8AA STA, $D948 STA, $DDFC STA, $DE75 STA, $DE86 STA, $DF01 STA`
  - `$001D` (`Player_State`): **10** — `$9143 STA, $919E STA, $B0BF STA, $B1D8 STY, $B4B9 STA, $D94A STY, $DBF2 STA, $DC84 STA, $DD5C STA, $DE8A STA`
- **Indexed stores/RMWs in `nonIrqShapePcs`**:
  - `wModeStateZpIndexedSites`: **313** PCs (union across ZP-indexed writes; per-byte `cfgNodes` hits are 0 for `$0770/$0772/$073C`, 317 each for `$000E/$001D` including out-of-`nonIrqShapePcs` nodes).
  - `wModeStateAbsIndexedSites`: **63** PCs (union of abs-indexed writes that can alias any of the 5 bytes; per-byte `cfgNodes` counts: 40 for `$0770`, 40 for `$0772`, 37 for `$073C`, 31 for `$000E`, 32 for `$001D`).
- **Indirect stores in `nonIrqShapePcs`**: exact equality `nonIrqShapePcs.filter isIndirectWrite = highStackIywSites` (**9** PCs).

Note on bridges proved in `ModeDispatchGuards.lean`:
- `eightModeDispatchSafe_of_modeStateInv : ModeStateInv n → EightModeEntryAgree n → ...` (**pure `[propext]`**)
- `dispatchSafe_of_ten_and_modeStateInv` (eliminates all 8 `eightModeDispatchSites` from `DispatchSafe`)
- `reducedStepSide_of_modeStateInv_and_weak` (combines `checkedDispatchSites`, `ModeStateInv`, `EightModeEntryAgree`, `AbsXSafeWeak`, `IywPtrSafeWeak`, `IyrPtrHiSafeWeak`, and `RootNmiOnly` → `ReducedStepSide`)
- `cpuTick_preserves_modeStateInv_outside` and `stackClosure_preserves_modeStateInv_outside` (preservation across every non-writer PC and non-aliasing indexed/indirect write)

## 3. Direct Writer Discharge Status (51/51 Covered by Symbolic Theorems)

| RAM byte | Total | Unconditionally discharged | Conditionally proved (caller/precondition required) |
|---|---:|---:|---:|
| `$001D` (`Player_State`) | 10 | **9** literal (`writer_001d_nine_exec`) + **`$D94A`** (`writer_d948_setprout_exec`, `Y < 4`; 4 ROM callers pass `0/1`) | 0 (1 caller precondition `Y < 4` at `$D948`) |
| `$000E` (`GameEngineSubroutine`) | 12 | **9** literal (`writer_000e_nine_exec`) + **`$9277`** (`writer_9277_continue_exec`, `A = 0`) + **`$D948`** (`writer_d948_setprout_exec`, `A < 13`; 4 ROM callers pass `9/10/11/12`) | **1** `INC` (`$B2BF`, `writer_b2bf_inc_000e_exec`, requires `$000E = 4 → 5`) |
| `$0770` (`OperMode`) | 8 | **5** literal/paired (`$82CB`, `$91E5`, `$DE15` in `writer_mode_switch_pair_exec`; `$9260` in `writer_9257_terminate_exec`; `$8483` in `writer_8481_mode1_exec` preserving `$0772=0`) + **`$8031`** (`A=0`) + **`$927E`** (`A=0` at `$9277`) | **1** `INC` (`$82F2`, `writer_82f2_inc_0770_exec`, requires `$0770 = 0 → 1`) |
| `$073C` (`ScreenRoutineTask`) | 7 | **2** literal (`$86E2 → 8`, `$9226 → 0` via `writer_073c_literal_exec`) | **5** `INC` (`$85EE, $86A2, $86F6, $8745, $88AA` via `writer_073c_inc_exec`, require `ram[0x73C] < 14`) |
| `$0772` (`OperMode_Task`) | 14 | **7** literal/paired (`$82CE, $91E0, $DE10` via `writer_mode_switch_pair_exec`; `$925A` via `writer_9257_terminate_exec`; `$82FD, $B218` via `writer_82fb_b216_task0_exec`; `$9279` via `writer_9277_continue_exec` given `A=0`) + **`$8475`** (`writer_8475_task0_exec`, requires `A=0`) | **6** `INC` (`$845D, $874E, $905D, $90C8, $9233, $D009` via `writer_0772_inc_exec`, require `ram[0x772] + 1 < modeTaskLimit ram[0x770]`) |

## 4. Shrinking `ReducedStepSide` (`IndirectSafety.lean`)

`reducedStepSide_of_weak : ReducedStepSideWeak n → ReducedStepSide n` collapses the remaining
non-dispatch conjuncts as follows:

1. **`highStackAbsXSites` (20 PCs, bases `$0110..$0134`, `highStackAbsX_partition_cert`)**:
   - **3** local-entry sites symbolically discharged:
     - `$84FA`: `guard_84f0_to_84fa_exec7` (7 ticks, unconditional `X ≤ 0x0F`)
     - `$8F80`: `guard_8f7e_to_8f80_exec` (1 tick, unconditional `X = 6`)
     - `$B8A2`: `guard_b899_to_b8a2_exec` (3 ticks, `FlagpoleScore ($010F) < 5 → X ≤ 4`; ROM `FlagpoleScoreDigits` `$B850..$B854` ≤ 4 kernel-verified)
   - **2** `AddToScore` loop sites (`$8F87`, `$8F91`): open loop invariant (`X ≤ 5`)
   - **15** `ObjectOffset` (`$08`) sites: open global invariant (`X ≤ 6`)
   - Combined into `AbsXSafeWeak` → `highStackAbsX_of_weak` (`X ≤ 0xA8`).

2. **`highStackIywSites` (9 PCs, `highStackIyw_partition_cert`)**:
   - `$871C` (`DrawTitleScreen`, ZP `$00/$01`): `guard_870e_to_8716_exec` (4 ticks, sets `$00=0, $01=3, Y=0`); requires `$01 ∈ {3, 4}`.
   - `$90DC` (`InitializeMemory`, ZP `$06/$07`): `guard_90cc_to_90d4_exec` (4 ticks, sets `$06=0, $07=7, A=0, X=7`); requires `$06=0, $07 ≤ 7, ($07=1 → Y < 0x60)`.
   - **7** block-buffer `STA ($06),Y` sites (`$94F7, $B9B5, $BD4B, $BE35, $BEF4, $DE20, $E007`): `getBlockBufferAddr_exec13` (13 ticks, `A < 0x20 → $07 = 0x05`; ROM `BlockBufferAddr` `$9BDD..$9BE0 = [0x00, 0xD0, 0x05, 0x05]`) and `guard_bee7_to_beeb_exec` (2 ticks, sets `$07 = 0x05`); requires `$07 = 0x05`.
   - Combined into `IywPtrSafeWeak` → `highStackIyw_of_weak` (collapses 45 per-site predicates to 3 ZP high-byte rules).

3. **`nonJeIyrSites` (49 PCs, `nonJeIyr_zp_partition_cert`)**:
   - Exact 5-family ZP partition: `$00/$01` (4), `$06/$07` (6), `$E7/$E8` (19), `$E9/$EA` (14), `$F5/$F6` (6).
   - Kernel-verified ROM high-byte tables: `AreaDataAddrHigh` (`$9D4E..$9D6F`, 34B) in `0xA1..0xAE`, `EnemyDataAddrHigh` (`$9D06..$9D27`, 34B) in `0x9D..0xA1`, `MetatileGraphics_High` (`$8B0C..$8B0F`, 4B) in `0x8B..0x8C`, `VRAM_AddrTable_High` (`$806D..$807F`, 19B) ∈ `{0x03, 0x8C, 0x8D}`.
   - Combined into `IyrPtrHiSafeWeak` → `nonJeIyr_of_weak` (collapses 98 target inequalities to 5 ZP high-byte checks: `hi ∉ {0x3F, 0x40}` for `$01/$07` and `0x80 ≤ hi` for `$E8/$EA/$F6`).

4. **`RootNmiOnly`**: Retained explicitly as the remaining hardware timing assumption (NMI delivery occurs only at root stack depth `k = 0`).

## 5. Honest List of Remaining Open Obligations

To eliminate `StackClosureInv` / `ReducedStepSide` completely from a top-level closed theorem, the
following obligations remain outside these two modules:

1. **5 `INC $073C` state-machine bounds** (`ram[0x73C] < 14`) and **6 `INC $0772` mode-task bounds** (`ram[0x772] + 1 < modeTaskLimit ram[0x770]`), plus caller preconditions for `$82F2` (`$0770 = 0`), `$8475` (`A = 0`), `$9277` (`A = 0`), `$B2BF` (`$000E = 4`), `$D948` (`A < 13, Y < 4`), and `$8031` (`A = 0`).
2. **Non-aliasing proofs for indexed stores/RMWs** (`wModeStateZpIndexedSites` = 313, `wModeStateAbsIndexedSites` = 63) and the **9 indirect stores** (`highStackIywSites`) showing they never hit `{0x0770, 0x0772, 0x073C, 0x000E, 0x001D}`.
3. **17 remaining `highStackAbsXSites` index bounds**: 2 `AddToScore` loop sites (`$8F87`, `$8F91`, `X ≤ 5`), 15 `ObjectOffset` sites (`X ≤ 6`), and caller `FlagpoleScore < 5` for `$B899 → $B8A2`.
4. **Global ZP pointer high-byte invariants**: `IywPtrSafeWeak` (9 `iyw` stores; `A < 0x20` for `GetBlockBufferAddr` callers) and `IyrPtrHiSafeWeak` (49 `nonJeIyrSites`: `$01, $07 ∉ {0x3F, 0x40}` and `0x80 ≤ $E8, $EA, $F6`).
5. **`EightModeEntryAgree`**: linking the 8 entry theorems (`$8212`, `$8231`, `$83A0`, `$8567`, `$9218`, `$AEDC`, `$B04A`, `$B343`) and their enclosing `OperMode` dispatch branches to reach the 8 `JSR JumpEngine` PCs without intervening writes.
6. **`RootNmiOnly`**: PPU/CPU timing proof that NMI fires only at root stack depth (`k = 0`).
7. **The other 10 `checkedDispatchSites`** (tracked in `DispatchClosure.lean` / `DispatchGuards.lean`).

## 6. Axiom Audit (`#print axioms`)

Verified via `lake build` logs on all 11 printed theorems in `IndirectSafety.lean` and all 24
printed theorems in `ModeDispatchGuards.lean`:

- **`sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler` hits**: **0**
- **Pure standard axiom highlight**: `eightModeDispatchSafe_of_modeStateInv` depends only on `[propext]`.
- All other theorems depend solely on `[propext, Classical.choice, Quot.sound]` plus named kernel
  `native_decide` witnesses (`modeStateWriterCert_true`, `modeStateInv_boot`, `romSlice_*_cert`,
  `ModeStep.modeOpSpecs_cert`, `ModeStep.lsr4_le_15_cert`, `ModeStep.u8_stack_arith_cert`,
  `cmpP_Z_cert`, `highStackAbsX_partition_cert`, `highStackIyw_partition_cert`,
  `nonJeIyr_zp_partition_cert`, `official_write_mode_cert'`, and imported `cfgPrg_eq_smbPrg` /
  `StackStepClosure` / `DispatchClosure` certificates).
