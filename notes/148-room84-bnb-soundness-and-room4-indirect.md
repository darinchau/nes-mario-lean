# 148 — Unconditional World 8-4 BNB Soundness & Room 4 9/9 Indirect-Store Elimination

Wave 3 deliverables on branch `wave3-room84-early` (base `8e63196`):

- `NesMario/Endgame/Room84Soundness.lean` (1,339 lines) — unconditional, zero-Pareto branch-and-bound soundness for World 8-4 Rooms 1–3, stripping all `bnbSpawnRun.isEmpty` and `bnbR2BRun.filter.isEmpty` bridge hypotheses.
- `NesMario/Endgame/Room4IndirectElim.lean` (577 lines) — kernel-checked CFG reachability certificate plus symbolic guard eliminating the remaining 2/9 indirect stores (`$871C` `OutputTScr`, `$90DC` `InitializeMemory`) from Room 4 gameplay.

No existing/forbidden files were modified (`NesMario.lean`, `NesMario/All.lean`, `notes/README.md`, `Room84EarlyCert.lean`, `Room4ClosureBridge.lean` untouched).

---

## 1. Audit Finding in `Room84EarlyCert.lean` (Unmodified)

Auditing `Room84EarlyCert.packKey` / `paretoSorted` for inductive soundness revealed two edge cases that prevent a naive global dominance theorem on `paretoSorted`:

1. `Room84EarlyCert.xZone` splits at `{11, 25, 28, 33}` and omits `16` (`Vertical.jumpIndex` switches `vf`/`vfd` from `0x20`/`0x70` to `0x1E`/`0x60` at `vx = 16`) and `1` (`vx = 0` skips friction when `lr = 0` in `xStep`, whereas `vx = 1` subtracts `adder`).
2. Before staircase/pipe drop edges (`R1` cols `2→3→4→5→6`, `R2` col `4→5`), a strictly larger `x24` can walk off a ledge one frame earlier and lose jump eligibility, so `paretoSorted` is not inductively monotone across cliffs without room-specific proofs.

Rather than modifying `Room84EarlyCert.lean`, `Room84Soundness.lean` bypasses `xZone`, `nearColEdge`, and `paretoSorted` completely.

---

## 2. Unconditional Zero-Pareto BNB Soundness (`Room84Soundness.lean`)

### Design
- Reuses `Room84EarlyCert.stepSpawn`, `stepR2B`, `dedupExact`, `dedupExact_mem`, `r1HasFloor`/`r2HasFloor`/`r3HasFloor`, and `r1Init`/`r2Init`/`r3Init` verbatim with **zero Pareto drops** (`dedupExact` only).
- Defines `capAdd` and `airVelStep` (no `px` dependence), handling the `xStepOver` `(24, 255)` clamp-up band when `air = false` via `Nat.max (capAdd 40 456 v) (if v / 256 < 25 then capAdd 24 456 v else 0)`.
- Extracts `xTail2` and `xStepTailRes` (`xStepOver_eq_tail`, `xStepTailRes_proj`, `xStepTailRes_flags`) to prove `xStepOver_le_airVelStep` cleanly without tuple-expansion blowup.
- Proves `maxGainAir_sound` over constant-`fyMin` `maxGainAirGo` (`fyMin = 80` for R1, `144` for R2/R3; signed 16-bit velocity `signedVy256` without artificial `4*256` cap so `vy = 5, ymf = 0x0F` is covered via `ValidS vyCap` with `4 ≤ vyCap`, `vyCap + rem < 128`).
- Proves `bnbExactRun_sound`: `(bnbExactRun hasFloor fyMin target T init).isEmpty = true` unconditionally implies `(s T).x24 ≤ target` for every valid `stepSpawn` trajectory starting at `init`.
- **Kernel certificates** (zero Pareto):
  - `r1_spawn45_exact_cert`: `(bnbExactRun r1HasFloor 80 26256 45 r1Init).isEmpty = true` (`native_decide`).
  - `r2_spawn45_exact_cert`: `(bnbExactRun r2HasFloor 144 491152 45 r2Init).isEmpty = true` (`native_decide`).
  - `r3_spawn45_sound`: derived free from `r2_spawn45_sound` via polymorphic `stepSpawn_shift` (`+1280 px = +327,680 subpx` translation) — zero extra `native_decide`.
- **Unconditional Stage B (`bnbR2BRun_sound`)**: uses `xStepExact_vel_bound`, `clamp_r2B_bound` (matching `stepR2B`'s `clampWall` preserving `nxmf`), a virtual pre-clamp velocity sequence in `maxGainNat_bounds_r2B`, `dedupExact_mem`, and `Room84EarlyCert.r2_stageB_20_cert` to strip the `bnbR2BRun.filter.isEmpty` hypothesis.
- **No `r3_spawn45_cert` axiom leak**: `r3_tPost_ge_114` and the `tBwd ≥ 32`/`35` checks are proved directly in `Room84Soundness.lean` (reusing `r3_post45_braked_113_lt`, `r3_caseB_ret_plain_31_lt`, `r3_caseB_ret_climb14_34_lt`), so `room3_sound_ge_191_plain` and `room3_sound_ge_193_climb` depend only on `r2_spawn45_exact_cert`, not `r3_spawn45_cert`.

### Main Hypothesis-Free Theorems
- `r1_spawn45_sound`: `(s 45).x24 ≤ 26256`
- `r2_spawn45_sound`: `(s 45).x24 ≤ 491152`
- `r3_spawn45_sound`: `(s 45).x24 ≤ 818832`
- `bnbR2BRun_sound`: `¬ ((sb 20).st == 0 && (sb 20).y == 64 && 623616 ≤ (sb 20).x24) = true`
- `room1_sound_ge_524`: `524 ≤ n` (gap `0`)
- `room2_sound_ge_267`: `267 ≤ n` (gap `0`)
- `room3_sound_ge_191_plain`: `191 ≤ n` (gap `4`)
- `room3_sound_ge_193_climb`: `193 ≤ n` (gap `2`)
- `world84_sound_ge_2643`: `2643 ≤ n1 + n2 + n3 + HANDRUNG_PROVEN.sum + n4 + n5` (gap `2`, `567/569 = 99.6%`)

### Honest Remaining Scope (`Room84Soundness`)
- `r2_stageB_20_cert` still starts from HappyLee's `r2BInit` (`f = 16162` bounce state).
- `stepSpawn` / `stepR2B` trajectory hypotheses (`s 0 = init`, `∀ k, s (k+1) ∈ stepSpawn ...`) remain model-level hypotheses; full `cpuTick` refinement from `NesMario.step` is outside Wave 3 scope.

---

## 3. Room 4 9/9 Indirect-Store Elimination (`Room4IndirectElim.lean`)

### Certificate & Theorems
- `gameplayEntrySites := 0xAEEA :: gameEngineTargets` (14 entries: `GameMode[3]` plus all 13 `GameEngineRoutine` targets including `GE[8] = PlayerCtrlRoutine = $B0E9`).
- `room4IndirectCfgCert_true` (`native_decide`):
  - Checks regular `JSR` callee+fallthrough edges and `RTS` 0 out-edges inside `cfgNodes`/`cfgEdges`, expanding until `RTS`/`RTI`/`JMP (ind)`/`JSR JumpEngine`.
  - Forward CFG from every entry in `gameplayEntrySites` reaches neither `0x871C` (`OutputTScr`) nor `0x90DC` (`InitializeMemory`).
  - Reverse CFG from `0x871C` stops at `[0x86FF]` (`DrawTitleScreen`, `ScreenRoutine[12]`) with zero orphans; ROM bytes at `0x86FF..0x8703` are `AD 70 07 D0 4A` (`LDA $0770; BNE +$4A`).
  - Reverse CFG from `0x90DC` stops at `[0x90CC]` (`InitializeMemory`) with zero orphans; sole static callers of `0x90CC` in `cfgNodes` are `[0x802B, 0x8FD1, 0x8FE6]` (`ColdBoot`, `TitleMode[0]`, `GameMode[0]`).
- `gameplay_cfg_ne_871C`, `gameplay_cfg_ne_90DC`.
- `drawTitleScreen_skips_if_operMode_nz`: symbolic 2-tick proof that `ram[0x0770] ≠ 0` forces `$86FF` to branch directly to `$874E` without touching RAM.
- `allNineIyw_avoids_room4_in_gameplay`: combines `room4IndirectCfgCert_true` + `Room4ClosureBridge.blockBufIyw_avoids_room4` to eliminate **all 9/9** `highStackIywSites` in gameplay.
- `cpuTick_preserves_room4Bytes_in_gameplay`, `cpuTick_preserves_room4Pos_in_gameplay`, `tickN_preserves_room4Pos_in_gameplay`.
- `GameplayPosWindowCert`, `frameLaw_of_gameplayPosWindow`, `no_entry_before_696_no_indirect`: proves `696 ≤ n` with zero `highStackIywSites`, zero `hnot871C`, and zero `hnot90DC` obligations.

### Honest Remaining Scope (`Room4IndirectElim`)
- CFG reachability covers static intra-procedural + callee-entry edges inside `cfgNodes`; dynamic return-address and `JumpEngine` dispatch integrity remain under `StackClosureInv` / `DispatchSafe` (as in `ModeStateClosure.lean`).

---

## 4. Verification Outputs

- **`lake build NesMario.Endgame.Room4IndirectElim`** (via `build_w3.log`): `[186/189] Built NesMario.Endgame.Room4IndirectElim (68s)`, 0 errors, 0 warnings in `Room4IndirectElim.lean`.
- **`lake build NesMario.Endgame.Room84Soundness`** (via `build_r84_final2.log`): `Build completed successfully (61 jobs)`, `[60/61] Built NesMario.Endgame.Room84Soundness (61s)`, 0 errors, 0 warnings in `Room84Soundness.lean`.
- **Hygiene grep** (`sorry`/`axiom`/`unsafe`/`admit`/`partial` excluding comments/`#print axioms`): 0 code hits in either file (2 docstring lines in `Room84Soundness.lean` mentioning `zero r3_spawn45_cert axiom dependency`).
- **`NesMario.All` collision check** (`chk_collision_w3.lean` importing `NesMario.All`, `NesMario.Endgame.Room84Soundness`, `NesMario.Endgame.Room4IndirectElim`): `COLL_EXIT=0`, 0 errors, 0 warnings.
- **`#print axioms` summary** (0 `sorryAx`, 0 `ofReduceBool`, 0 `trustCompiler` across all 23 printed theorems):
  - `Room84Soundness` (13/13 clean):
    - Standard only: `maxGainAir_sound`, `bnbExactRun_sound`, `world84_sound_ge_2643`.
    - `+ r1_spawn45_exact_cert._native.native_decide.ax_1_1`: `r1_spawn45_exact_cert`, `r1_spawn45_sound`, `room1_sound_ge_524`.
    - `+ r2_spawn45_exact_cert._native.native_decide.ax_1_1`: `r2_spawn45_exact_cert`, `r2_spawn45_sound`, `r3_spawn45_sound`, `room3_sound_ge_191_plain`, `room3_sound_ge_193_climb`.
    - `+ r2_stageB_20_cert._native.native_decide.ax_1_1`: `bnbR2BRun_sound`.
    - `+ r2_stageB_20_cert` + `r2_spawn45_exact_cert`: `room2_sound_ge_267`.
  - `Room4IndirectElim` (10/10 clean):
    - `room4IndirectCfgCert_true`, `gameplay_cfg_ne_871C`, `gameplay_cfg_ne_90DC`: standard + `room4IndirectCfgCert_true._native.native_decide.ax_1`.
    - `drawTitleScreen_skips_if_operMode_nz`: standard + `cfgPrg_eq_smbPrg`, `room4IndirectCfgCert_true`, `ModeStep.modeOpSpecs_cert`.
    - `allNineIyw_avoids_room4_in_gameplay`: standard + `highStackIyw_partition_cert`, `room4WriterCert_true`, `room4IndirectCfgCert_true`.
    - `cpuTick_preserves_room4Bytes_in_gameplay`, `cpuTick_preserves_room4Pos_in_gameplay`, `tickN_preserves_room4Pos_in_gameplay`, `frameLaw_of_gameplayPosWindow`: standard + `highStackIyw_partition_cert`, `highStack_iyw_exact`, `staticStackCert_true`, `cfgPrg_eq_smbPrg`, `cfg_nodes_rom`, `shape_mem_cfgNodes`, `room4WriterCert_true`, `room4IndirectCfgCert_true`, `ModeStep.u8_stack_arith_cert`, `Room4ClosureBridge.official_write_mode_cert_r4`.
    - `no_entry_before_696_no_indirect`: same + the 9 named `NesMario.Room4WaterStep.*._native.bv_decide.ax_*` witnesses.
