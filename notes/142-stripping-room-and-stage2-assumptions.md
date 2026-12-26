# 142 — Stripping Assumptions from 8-4 Final Room, 4-2 Warp Room, and Stage 2

This note documents Wave 1 assignment `#7` (`strip-room-assumptions`). Per coordinator guidance (`#43`), the two green, zero-`sorry` Lean modules—**Target A** (`NesMario/Endgame/FinalRoomCert.lean`) and **Target C** (`NesMario/Proofs/Stage2.lean`)—are committed first for immediate landing, while **Target B** (`NesMario/Endgame/Room42Cert.lean`) remains uncommitted in progress (details and exact blocker below).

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
  - `finalRoom_frames_ge_279_cert`: for any `ps` (`< 256`) and `n`, `axeTouchCol13 ≤ (runFinal ps n).x24 → 279 ≤ n`.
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

## 3. Target B — 4-2 Warp Room (`NesMario/Endgame/Room42Cert.lean`) — IN PROGRESS (Uncommitted)

**Not included in this commit.** Core mathematical pieces are verified, but full Lean elaboration still hits tactic/timeout fixes in the ~2,000-line soundness bridge (`bestLeft79_step_canon_le` + `stepWarp_warpYSafeAt`, lines `1660..3770`).

### Already verified findings & partial results in `Room42Cert.lean`
- **ROM (`W1`)**: `warp_enemy_9FFA` (`[0xFF]`) and `warp_area_A9CE` (49 bytes through `$FD`, incl. roof, 3 pipes, back walls) verified from `NesMario.smbPrg` (passing in prefix check `1..255`).
- **Tier 1 (`tCross`-coupled, zero `W6`, passing in prefix check `1..466` in `1.7s`)**:
  - `wMaxLeft0_76_and_77`: flags a 1-subpixel floor-division discrepancy in `room42_warp_dp.py:90-96` (`wMaxLeft0 76 = 41952 < 42241 ≤ 42592 = wMaxLeft0 77`).
  - `wDrop32_ge_23`, `wDrop32_vfd90_ge_24`, `warpWallHit_drop23_add456_ge_474`, `warpWallHit_drop23_add304_ge_476`.
  - Coupled bounds at `warpShaftX24 = 244992`: entry `drop23/add456 ≥ 467`, `drop24/add456 ≥ 468`, `drop20/add304 ≥ 469`, `drop24/add304 ≥ 471`; from `f = 7561` (`t = 315`): wall hit `≥ 161` (`476`), `drop24/add456 ≥ 158` (`473`, exact; `96` subpixels left of `entry7642.x24 = 245088`), `drop24/add304 ≥ 161` (`476`).
- **Exact `cynes` check at `f = 7641..7647`**: confirms `entry7642` (`f = 7643` state, after `f = 7642`, `396` frames elapsed, `80` frames left `7643..7722`) has `y=32, vy=0, ymf($0433)=0, dum($0416)=248`, advancing `(32,0,144,248) -> (33,1,32,136) -> (34,1,176,168) -> (36,2,64,88)` with 0 diffs against `imposeGravity`. Note `entry7642.abPrev := 0x80` differs from `cynes` `0`, which is dead/ignored on `state = 2` (`canonFinal` zeros `abPrev`).
- **Soundness fixes caught by Lean**:
  - `optA`: removed non-step-monotonic `1 < r` cutoff so `optA` is defined for all `rem ≥ 0`.
  - `bestLeft79`: changed `if 0 < sp then 0 else ...` to `if 0 ≤ sp then 0 else ...` after Lean caught the `sp = 0, xmf > 0` gap (`v0` must be `≤ 0`).
  - Verified via Lean `#eval` (`20.8s`, `rc=0`) with `0 ≤ sp`: frontier sizes `[1, 3, 9, 23, 56, 106, 39, 1, 1, 1, 1, 2, 3, 4, 5, 6, 7, 10, 14, 18, 26, 37, 55, 84, 127, 171, 199, 184, 62, 46, 0, 0]` (`peak = 199`, `sum = 1,301`, `sum[1:] = 1,300`, empty at `dt = 30`), **`warpCertCheck = true`**.
- **Honest remaining scope of `W6`**: even after `Room42Cert.lean` builds green, `W6` remains only on the `f = 7561 → 7642` corridor prefix (`81` frames) plus proving `tCross ≥ 315` from room entry (`473 → 476` with `L+R` `456`; `0`-frame gap from `f = 7561` with normal `304`).

### Exact blocker on `Room42Cert.lean`
- Prefix `1..1610` has `8` localized errors (`runMonoL_le_skip`, `bestLeft79_canon_ge`, `dropStepsAux_lt_35_of_vyOk`, `stepWarp_x24_ge_sub_640`).
- Prefix `1..2000` finishes in `20.9s` (`35` errors); `1..2500` times out (`>25s`), pinpointing the slow tactic inside lines `2000..2500` (`bestLeft79_step_canon_le`).
