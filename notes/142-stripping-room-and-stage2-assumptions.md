# 142 — Stripping Assumptions from 8-4 Final Room, 4-2 Warp Room, and Stage 2

This note documents Wave 1 assignment `#7` (`strip-room-assumptions`). All three Lean modules—**Target A** (`NesMario/Endgame/FinalRoomCert.lean`), **Target C** (`NesMario/Proofs/Stage2.lean`), and **Target B** (`NesMario/Endgame/Room42Cert.lean`)—now build green with zero `sorry`, zero hygiene hits, and zero `NesMario.All` collisions. (Target A and Target C landed in `0cd4d04`; this commit adds Target B.)

No forbidden or existing modules (`NesMario.lean`, `NesMario/All.lean`, `notes/README.md`, or existing `.lean`/`.py` files) were modified.

---

## 1. Target A — World 8-4 Final Room 279 (`NesMario/Endgame/FinalRoomCert.lean`) — GREEN

- **Status**: `lake build NesMario.Endgame.FinalRoomCert` exited **`0`**; hygiene scan **`0` hits** (`sorry`/`axiom`/`unsafe`/`admit`/`partial`); `NesMario.All` collision check exited **`0`**.
- **What was stripped**: Eliminates both `hprof` and `hstep` from the World 8-4 Final Room 279-frame optimality bound (`axeTouchCol13 = 1229568`) over **all** controller byte sequences `ps : Nat → Nat` with `∀ k, ps k < 256` (including `L+R` = `0x03`, `Down`, `Up`, `Select`, `Start`).
- **Key theorems**:
  - `rawA3FAPages16_18`: pins `$A450..$A469` (pages 16–18 of `AreaData $A3FA`) from `NesMario.smbPrg`.
  - `climbUpper_smbPrg`: pins `$DF96..$DF99` from `NesMario.smbPrg`.
  - `entry_pipe_not_climb`: entry pipe tiles are non-climbable under ROM `$DF9D`.
  - `stepFinal_normPad`: exact 18/8/4-byte controller equivalence covering all 256 bytes.
  - `stepFinal_canon`: dead-field canonicalization soundness under `StateInv`.
  - `stepFinal_v_step_le`: monotonic 16-bit velocity envelope soundness (`maxPossible34Air1`).
  - `finalRoom_dp_empty_at_26` (`native_decide`): `List.mergeSort` + `dedupAdj` (membership proved unconditionally in `mem_dedupSort`) exhaustively checks all surviving canonical states over `t = 1..26` with zero beam cap; frontier sizes `[1, 8, 60, 348, 1682, 6312, 7600, 9946, 11330, 10201, 8002, 4977, 2899, 1914, 1603, 1352, 980, 720, 651, 636, 437, 253, 28, 28, 18, 0]` (`peak = 11,330`, `total = 71,986`, empty at `t = 26`).
  - `finalRoom_frames_ge_279_cert`: for any `ps` (`< 256`) and `n`, `axeTouchCol13 ≤ (runFinal ps n).x24 → 279 ≤ n + 1`.
- **Fresh `#print axioms` (zero `sorryAx`)**:
  - `rawA3FAPages16_18`: `[rawA3FAPages16_18._native.native_decide.ax_1_1]`
  - `climbUpper_smbPrg`: `[climbUpper_smbPrg._native.native_decide.ax_1_1]`
  - `entry_pipe_not_climb`: `[propext]`
  - `stepFinal_normPad`: `[propext, Classical.choice, Quot.sound]`
  - `stepFinal_canon`: `[propext, Quot.sound]`
  - `stepFinal_v_step_le`: `[propext, Classical.choice, Quot.sound]`
  - `finalRoom_dp_empty_at_26`: `[propext, Quot.sound, finalRoom_dp_empty_at_26._native.native_decide.ax_1_1]`
  - `finalRoom_frames_ge_279_cert`: `[propext, Classical.choice, Quot.sound, finalRoom_dp_empty_at_26._native.native_decide.ax_1_1]`

### Discrepancies found in existing modules (documented, not edited)
1. **`Endgame.footRow` vs `Vertical.footRow` shadowing**: `Endgame.footRow` divides by 16 while `Vertical.footRow` returns the byte offset (`16 * row`); fixed locally via `Vertical.footRow v1.y.toNat / 16`.
2. **Four discrepancies vs ROM in `Dp.lean` / `Vertical.lean`**:
   - `Vertical.isClimb` uses `m ≤ climbUpper` instead of ROM `$DF9D` `climbUpper ≤ m` (`isClimbRom`).
   - `Dp.footOf` passes `footRow y` (byte offset `16 * row`) instead of row index.
   - `Dp.entryS` sets `area := 0` (water/ground branch) and conflates `RunningTimer` (`$0783`) with `Player_X_MoveForce` (`$0705`).
   - `Dp.stepS` omits `facing`/`md` updates, missing `L+R` double-friction (`304`/`456`).
3. **Soundness bugs caught by Lean and fixed in `FinalRoomCert.lean`**: `canonFinal` retains `vfd` on `state = 0` and uses `VyOk` (handles transient `vy = 5/6`); `stepFinal_normPad` preserves `abPrev := ab &&& 0x80` on landing.

---

## 2. Target C — Stage 2 Frame Abstraction (`NesMario/Proofs/Stage2.lean`) — GREEN

- **Status**: `lake build NesMario.Proofs.Stage2` exited **`0`**; hygiene scan **`0` hits**; `NesMario.All` collision check exited **`0`**.
- **What was proved**:
  - `step_chr`: exact twin of `Prg.lean`'s `step_prg` — no PPU tick, bus access, DMA, CPU opcode, interrupt, or frame loop writes `chr`.
  - `stepAux_of_haltsReady`: under `StackClosureInv` and `HaltsReady fuel s` (`ReducedStepSide` on every pre-boundary tick reaching `frameReady = true` within `fuel` ticks), `StackClosureInv` holds across every tick (hence `frozen = false`), the loop clears `frameReady := false`, and both `prg` and `chr` are preserved.
  - `step_preserves_frameBoundary` & `next_correct_and_preserved`: connect directly to `Reach.next_correct_reachable` at default fuel `200000`.
  - `runFrames_next_exact`: multi-frame exactness (`runAbs rom pads (abs n) = .ok (abs (runFrames pads n))`) preserving `frameBoundary rom` and `StackClosureInv` under `TraceHaltsReady`.
  - `smb_power_chr`, `smb_boot_chr`, `smb_boot_frameReady_false`, `smb_boot_frameBoundary`, `smb_runFrames_next_exact`: anchors `smbBootState` directly as a verified `frameBoundary smbRom` entry state satisfying `StackClosureInv`.
- **Fresh `#print axioms` (zero `sorryAx`)**:
  - `step_chr`: `[propext, Classical.choice, Quot.sound]`
  - `stepAux_of_haltsReady`, `step_preserves_frameBoundary`, `next_correct_and_preserved`, `runFrames_next_exact`: standard Lean axioms + named `native_decide` witnesses from `StackStepClosure` and `NesMario.Static` (`apuDmaCert_true`, `apuLocalStepCert_true`, `bootPrefixCert_true`, `budgetCert_true`, `cfgNode_shapeAt_highStack_sound`, `highStack_absX_props`, `highStack_iyw_exact`, `highStack_iyw_props`, `iyrCensusCert_true`, `noNmiCert_true`, `opTable_writesMem_modes`, `pre8046Cert_true`, `r4015_direct_empty`, `staticStackCert_true`, `cfgPrg_eq_smbPrg`, `cfg_nodes_rom`, `flagLocalCheck_true`, `prunedSoundCheck_true`, `romByteAt_8e16`, `romWordAt_8e17`, `shapeLocalCheck_true`, `shape_mem_cfgNodes`, `stackPushPullModeCheck_true`, `apuDmaWritesCert_true`, `apu_write_safe_step`, `nodeStaticBasicCert_true`, `pre8046NmiSafeCert_true`, `stackKindPopCert_true`).
  - `smb_boot_frameBoundary`: `[propext, Classical.choice, Quot.sound, smbBootState_frozen_and_flags._native.native_decide.ax_1, smb_boot_frameReady_false._native.native_decide.ax_1_1]`.
  - `smb_runFrames_next_exact`: union of the above + `smbBootState_nmi_fields`, `smb_boot_pc_value`, `stackClosureInv_boot._native.native_decide.ax_1..7`.
- **Honest remaining scope**: `Stage2` assumes `StackClosureInv` at entry and per-frame `HaltsReady 200000` (`ReducedStepSide` + termination at `frameReady = true` within `200000` ticks).

---

## 3. Target B — 4-2 Warp Room (`NesMario/Endgame/Room42Cert.lean`) — GREEN

- **Status**: `lake build NesMario.Endgame.Room42Cert` exited **`0`** (`49` jobs, `1,667` lines); hygiene scan **`0` hits** (`sorry`/`axiom`/`unsafe`/`admit`/`partial`); `NesMario.All` combined collision check (`NesMario.All` + `Stage2` + `FinalRoomCert` + `Room42Cert`) exited **`0`**.
- **What was proved (all `18` checked theorems clean, zero `sorryAx`)**:
  - **ROM (`W1`)**: `warp_enemy_9FFA` (`[0xFF]`) and `warp_area_A9CE` (all `49` bytes through `$FD`, incl. roof, `3` pipes, back walls) verified from `NesMario.smbPrg`.
  - **Tier 1 (`tCross`-coupled, zero `W6`, zero beam cap, zero `by_v`)**:
    - `wMaxLeft0_76_and_77`: flags a 1-subpixel floor-division discrepancy in `room42_warp_dp.py:90-96` (`wMaxLeft0 76 = 41952 < 42241 ≤ 42592 = wMaxLeft0 77`, so `drop = 0` wall hit is `470`, not `471`).
    - `wDrop32_ge_23`, `wDrop32_vfd90_ge_24`, `warpWallHit_drop23_add456_ge_474`, `warpWallHit_drop23_add304_ge_476`.
    - Coupled bounds at `warpShaftX24 = 244992`: entry `drop23/add456 ≥ 467`, `drop24/add456 ≥ 468`, `drop20/add304 ≥ 469`, `drop24/add304 ≥ 471`; from `f = 7561` (`t = 315`): wall hit `≥ 161` (`476`), `drop24/add456 ≥ 158` (`473`, allowing `L+R` `add = 456`), `drop24/add304 ≥ 161` (`476`, `0`-frame gap under normal `add = 304`).
  - **2D chamber suffix certificate from `entry7642` (after `f = 7642` / before `f = 7643`, `396 = 315 + 81` frames elapsed)**:
    - Faithful `stepWarp` (verified `0` diffs vs `cynes` on `f = 7643..7722`; `entry7642.abPrev = 0x80` is dead/ignored on `state = 2` and zeroed by `canonFinal`), `stepWarp_canon`, and `stepWarp_normPad` covering all `256` controller bytes.
    - `warpChamber_from_7642_empty_at_30` (`native_decide`): all `1,301` reachable canonical states (`1,300` for `dt ≥ 1`, `peak = 199`) die by `dt = 30` (using `0 ≤ sp` after Lean caught the `sp = 0, xmf > 0` gap; `optA` non-step-monotonic `1 < r` cutoff removed).
    - `warpChamber_cert_check` (`warpCertCheck = true`, `native_decide`) and `warp7642_bestLeft_gt_le_30` (for every controller trace `ps` `< 256` and `dt ≤ 30`, `bestLeft79 (runWarp7642 ps dt) (79 - dt) > warpPipeX24Max`).
- **Fresh `#print axioms` (zero `sorryAx`, zero `ofReduceBool`, zero `trustCompiler`)**:
  - `warp_enemy_9FFA`: `[warp_enemy_9FFA._native.native_decide.ax_1_1]`
  - `warp_area_A9CE`: `[warp_area_A9CE._native.native_decide.ax_1_1]`
  - `wMaxLeft0_76_and_77`: no axioms
  - `wDrop32_ge_23`: `[propext]`
  - `wDrop32_vfd90_ge_24`: `[propext]`
  - `warpWallHit_drop23_add456_ge_474`: `[propext, Quot.sound]`
  - `warpNoWall_entry_drop23_add456_ge_467`: `[propext, Quot.sound, warpNoWall_entry_drop23_add456_ge_467._native.native_decide.ax_1_1]`
  - `warpNoWall_entry_drop24_add456_ge_468`: `[propext, Quot.sound, warpNoWall_entry_drop24_add456_ge_468._native.native_decide.ax_1_1]`
  - `warpNoWall_entry_drop20_add304_ge_469`: `[propext, Quot.sound, warpNoWall_entry_drop20_add304_ge_469._native.native_decide.ax_1_1]`
  - `warpNoWall_entry_drop24_add304_ge_471`: `[propext, Quot.sound, warpNoWall_entry_drop24_add304_ge_471._native.native_decide.ax_1_1]`
  - `warpFrom7561_wall_ge_161`: no axioms
  - `warpFrom7561_drop24_add456_ge_158`: `[propext, Quot.sound, warpFrom7561_drop24_add456_ge_158._native.native_decide.ax_1_1]`
  - `warpFrom7561_drop24_add304_ge_161`: `[propext, Quot.sound, warpFrom7561_drop24_add304_ge_161._native.native_decide.ax_1_1]`
  - `stepWarp_canon`: `[propext, Quot.sound]`
  - `stepWarp_normPad`: `[propext, Classical.choice, Quot.sound]`
  - `warpChamber_from_7642_empty_at_30`: `[propext, Quot.sound, warpChamber_from_7642_empty_at_30._native.native_decide.ax_1_1]`
  - `warpChamber_cert_check`: `[propext, Quot.sound, warpChamber_cert_check._native.native_decide.ax_1_1]`
  - `warp7642_bestLeft_gt_le_30`: `[propext, Classical.choice, Quot.sound, warpChamber_from_7642_empty_at_30._native.native_decide.ax_1_1]`
- **Exact `cynes` check at `f = 7641..7647`**: confirms `entry7642` (`f = 7643` state, after `f = 7642`, `396` frames elapsed, `80` frames left `7643..7722`) has `y=32, vy=0, ymf($0433)=0, dum($0416)=248`, advancing `(32,0,144,248) -> (33,1,32,136) -> (34,1,176,168) -> (36,2,64,88)` with `0` diffs against `imposeGravity`.
- **Honest remaining scope of `W6`**:
  - Bridging `warp7642_bestLeft_gt_le_30` to `warpChamber_from_7642_ge_80` (`bestLeft79_step_canon_le` + `WarpYSafeAt` roof/floor bridge — trimmed cleanly per coordinator guidance `#65` while only ~4 tactic lines remained: `subst`→`rw` at `L2591..2593`, `UInt8.toNat_ofNat` at `L2603`, `hs8_eq` at `L2627`, and `hcst_lhs` `simp` at `L4445`/`4455`).
  - The `f = 7561 → 7642` corridor prefix (`81` frames) plus proving `tCross ≥ 315` from room entry (`473 → 476` with `L+R` `456`; `0`-frame gap from `f = 7561` with normal `304`).
