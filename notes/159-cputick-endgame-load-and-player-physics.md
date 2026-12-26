# 159 — Direct `NesMario.cpuTick` Refinement of Endgame, Load, and Player Physics Subroutines

**Date**: 2026-12-26  
**Scope**: Campaign 3 Priority `(a)` Part 1 (`tick-phys-a1`)  
**Base**: `main` at `abe7de0` (`516/516` jobs green)

## Owned Files

1. [EndgameAndLoadTickRefinement.lean](file:///NesMario/Proofs/EndgameAndLoadTickRefinement.lean) (`namespace NesMario.Proofs.EndgameLoadTick`)
2. [PlayerPhysicsTickRefinement.lean](file:///NesMario/Proofs/PlayerPhysicsTickRefinement.lean) (`namespace NesMario.Proofs.PlayerPhysicsTick`)
3. [tick_refinement_check.py](file:///tools/endgame/tick_refinement_check.py)
4. [159-cputick-endgame-load-and-player-physics.md](file:///notes/159-cputick-endgame-load-and-player-physics.md)

No existing files (`NesMario.lean`, `NesMario/All.lean`, `notes/README.md`, `scratch/`, or prior `.lean`/`.py` modules) were modified.

---

## ROM Address & Control-Flow Corrections (Verified vs `decompiled.html` & `super-mario.nes`)

All 12 ROM byte slices were verified directly against `NesMario.smbPrg` (via `romSlice_*_cert`) and `super-mario.nes` (via `tick_refinement_check.py`, `diffs=0`). Key corrections relative to initial notes:

| Subroutine | Verified PRG range | Note / Correction |
|---|---|---|
| `ResetSpritesAndScreenTimer` | `$889D..$88AD` (17 B) | `ScreenRoutines` (`$8567`) points **both** Subtask 5 (`$8577`) and Subtask 7 (`$857B`) to `$889D`. Subtask 6 (`$8579`) is `DisplayIntermediate` (`$86A8`), which calls `JSR $88A5` (`ResetScreenTimer`) at `$86CA`. |
| `MoveAllSpritesOffscreen` | `$8220..$8230` (17 B) | Uses `2C A0 04` (`BIT $04A0`) skip trick; loops 64 times writing `0xF8` to `$0200, $0204, ..., $02FC` (`387` ticks). Combined fire branch of `ResetSpritesAndScreenTimer` is **`394` ticks** (`3 + 387 + 1 + 3`), not `395`. |
| `PlayerEndLevel` `SFT 0 → 1` | `$B2E9..$B2F0` (8 B) | `AD 46 07 D0 03 EE 46 07` (`StarFlagTaskControl` `$0746`). |
| `GameTimerFireworks` (`SFT = 1 → 2`) | `$D2F2..$D311` (32 B) | Reads `GameTimerDisplay+2` (`$07FA`), sets `FireworksCounter` (`$06D7`) and `Enemy_State,X` (`$1E+X`), increments `$0746` (`1 → 2`). Executes in the same frame as `0 → 1` on flagpole entry. |
| `AwardGameTimerPoints` (`SFT = 2 → 3`) | `$D312..$D31C` (11 B) | `ORA` over `$07F8, $07F9, $07FA`; `BEQ $D30E` increments `$0746` (`2 → 3`). |
| `RaiseFlagSetoffFworks` (`SFT = 3`) | `$D34E..$D364` (23 B) | `DEC $CF,X` (`D6 CF`) is `(.DEC, .zxr)` in `opTable`. Branches to `SetoffF` (`$D359`) once `Enemy_Y_Position,X < 0x72`. |
| `DrawFlagSetTimer` (`SFT = 3 → 4`) | `$D399..$D3A1` (9 B) | Writes `6` to `Enemy_Timer,X` (`$0796+X`) and increments `$0746` (`3 → 4`). Task 4 `DelayToAreaEnd` is already refined in `PhysicsTickRefinement.delayToAreaEnd_exec`. |
| `AutoControlPlayer` | **`$B0E6..$B0E8`** (3 B) | Starts at **`$B0E6`** (`8D FC 06: STA $06FC`), not `$B0DF` (`$B0DF..$B0E5` is `ExitEntr` at the end of `PlayerEntrance`: `STA $0716; STA $0758; RTS`). Falls directly into `PlayerCtrlRoutine` (`$B0E9`). |
| `ProcSkid` | `$B5B3..$B5C4` (18 B) | Falls into `SetAnimSpd` at `$B5C5`. `< 0x0B` branch resets `$45 := $33, $57 := 0, $0705 := 0` (8 ticks); `≥ 0x0B` skips straight to `$B5C5` (3 ticks). |
| `MovePlayerHorizontally` / `MoveObjectHorizontally` | **`$BF09..$BF0E`** / **`$BF0F..$BF4C`** (62 B) | `$D786` is unrelated enemy collision code. `MoveObjectHorizontally` takes `35` ticks if `vx < 128` or `37` ticks if `vx ≥ 128`; `MovePlayerHorizontally` takes `2` ticks if `$070E ≠ 0`, else `38` or `40` ticks. |
| `RetXC` | `$E429..$E431` (9 B) | Stores `SprObject_X_Position,X ($86+X) &&& 0x0F` into `$04`, restores `A := $03`. |
| `HandleClimbing` X-window | `$DE2E..$DE38` (11 B) | Enters `ChkForFlagpole ($DE39)` iff `6 ≤ ram[0x04] < 10` (`5` ticks); exits to `ExHC ($DE38)` in `3` ticks if `< 6`, or `5` ticks if `≥ 10`. |

---

## Theorem Summary (`23` Public Theorems, `0` Errors, `0` Warnings, `0` `sorryAx`)

All `cpuTick` theorems hold directly on `NesMario.cpuTick` + `NesMario.smbPrg` under `LocalClean` (`prg = smbPrg`, `frozen = false`, `dmaPending = false`, `NmiQuiet`).

### `NesMario.Proofs.EndgameAndLoadTickRefinement` (`12` theorems)

| Theorem | Summary |
|---|---|
| `resetScreenTimer_exec` | `$88A5 → $88AE` (3 ticks): sets `ScreenTimer ($07A0) := 7`, increments `ScreenRoutineTask ($073C)`. |
| `resetSpritesAndScreenTimer_wait_exec` | `$889D → $88AD` (2 ticks): when `$07A0 ≠ 0`, leaves RAM unchanged. |
| `moveAllSpritesOffscreen_exec` | `$8220 → $8230` (387 ticks): fills OAM Y bytes `$0200, $0204, ..., $02FC` with `0xF8`, preserves stack & `$073C`. |
| `resetSpritesAndScreenTimer_fire_exec` | `$889D → $88AE` (394 ticks): when `$07A0 = 0`, calls `MoveAllSpritesOffscreen`, resets `$07A0 := 7`, increments `$073C`. |
| `screenTimerLoadT1_bridge` | Bridges `$88A5` arming to `FrameRuleGrid.screenTimerLoadT1 c1 sArm = sArm + itcAfter c1 sArm + 1 + 6 * 21 + 16` (`propext, Quot.sound` only). |
| `starFlag_task0_to_1_exec` | `$B2E9 → $B2F1`: increments `$0746` (`0 → 1`) iff `$0746 = 0` (3 ticks vs 2 ticks). |
| `gameTimerFireworks_exec` | `$D2F2 → $D311` (7/10/13/14 ticks): handles all `GameTimerDisplay+2` (`$07FA`) cases (`1/3/6/other`) and increments `$0746` (`1 → 2`). |
| `awardGameTimerPoints_exec` | `$D312 → $D311/$D31D`: increments `$0746` (`2 → 3`) iff `$07F8 ||| $07F9 ||| $07FA = 0`. |
| `raiseFlagSetoffFworks_exec` | `$D34E → $D365/$D359`: decrements `$CF+X` by 1 while `≥ 0x72` (5 ticks); branches to `SetoffF` (`$D359`) once `< 0x72` (3 ticks). |
| `setoffF_exec` | `$D359 → $D365/$D396`: handles fireworks counter check (`$06D7`) and sets sound effect `$06CB := 0x16` when positive. |
| `drawFlagSetTimer_inc_exec` | `$D399 → $D3A1` (3 ticks): sets `$0796+X := 6` and increments `$0746` (`3 → 4`). |
| `raiseFlag_32frames_bridge` | Bridges `raiseFlagSetoffFworks_exec` to `EndLevelCoupling.flagRaiseStep` (`32` frames from `0x90` to `0x71`, then triggers `SetoffF`). |

### `NesMario.Proofs.PlayerPhysicsTickRefinement` (`11` theorems)

| Theorem | Summary |
|---|---|
| `autoControlPlayer_exec` | `$B0E6 → $B0E9` (1 tick): writes `SavedJoypad1Bits ($06FC) := A`. |
| `autoControlPlayer_right_bridge` | For `A = 0x01`, sets `$06FC := 0x01` and checks `FrameRuleGrid.stepAutoRight ⟨0, 1, 1, false⟩ = ⟨152, 1, 1, false⟩`. |
| `procSkid_exec` | `$B5B3 → $B5C5`: `< 0x0B` (8 ticks) resets `$45 := $33, $57 := 0, $0705 := 0`; `≥ 0x0B` (3 ticks) preserves all RAM. |
| `moveHorizSpec_x24_eq` | Exact signed 24-bit arithmetic identity `packX24(page', xpos', xmf') ≡ packX24(page, xpos, xmf) + 16 * s8(vx) (mod 2^24)`. |
| `moveObjectHorizontally_exec` | `$BF0F → $BF4C` (35/37 ticks, any `X ≤ 0x0F`): exact `cpuTick` update of `($6D+X, $86+X, $0400+X)` matching `moveHorizSpec` and returning signed pixel delta in `A`. |
| `movePlayerHorizontally_exec` | `$BF09 → $BF4C`: early return (2 ticks) if `$070E ≠ 0`; else `X := 0` and runs `MoveObjectHorizontally` (38/40 ticks). |
| `retXC_exec` | `$E429 → $E431` (4 ticks): writes `ram[0x86+X] &&& 0x0F` to `$04` and restores `A := ram[0x03]`. |
| `handleClimbing_window_exec` | `$DE2E → $DE39/$DE38`: enters `$DE39` in 5 ticks iff `6 ≤ ram[0x04] < 10`; exits to `$DE38` in 3 ticks (`< 6`) or 5 ticks (`≥ 10`). |
| `retXC_then_handleClimbing_iff` | Composes `RetXC` (`X = 0`) and `HandleClimbing` using `pc`-independence of `NmiQuiet`: `(if off < 6 then tickN 3 else tickN 5).pc = 0xDE39 ↔ 6 ≤ off < 10`. |
| `w83_handleClimbing_cpuTick_iff` | Bridges World `8-3` flagpole (`col 214`) to `Room84R3And83Cert.w83_handleClimbing_px_iff` (`3414 ≤ px ≤ 3417`). |
| `w11_handleClimbing_cpuTick_iff` | Bridges World `1-1(2)` flagpole (`col 198`) to `Rooms11And12Cert.w11_handleClimbing_px_iff` (`3158 ≤ px ≤ 3161`). |

---

## `#print axioms` & Hygiene Verification

- Code-only scan (comments stripped) on both `.lean` files: **0** hits for `sorry`, `axiom `, `unsafe `, `admit`, `partial`.
- `#print axioms` on all **23/23** public theorems: **0** `sorryAx`, **0** `ofReduceBool`, **0** `trustCompiler`.
  - `screenTimerLoadT1_bridge`: `[propext, Quot.sound]`.
  - All other 22 theorems: `[propext, Classical.choice, Quot.sound]` plus `_native.native_decide.ax_*` certificate axioms (matching `PhysicsTickRefinement.lean`'s pattern: `cfgPrg_eq_smbPrg`, `modeOpSpecs_cert`, `u8_stack_arith_cert`, local `romSlice_*_cert`, `extraOps*_check`, byte-table helpers `setNZ_*`/`cmpP_*`/`setFlag_*`/`u16_hi_ne_zero_iff_*`, `asl4_eq`, `lsr4_eq`, `moveHorizSpec_x24_eq`, and the 1-byte `hor` check inside `moveObjectHorizontally_exec`).
- `lake build NesMario.Proofs.EndgameAndLoadTickRefinement NesMario.Proofs.PlayerPhysicsTickRefinement`: **exit `0`** (`207` jobs, **`0` errors**, **`0` warnings** in owned files).
- Collision check (`import NesMario.All`, `import NesMario.Proofs.EndgameAndLoadTickRefinement`, `import NesMario.Proofs.PlayerPhysicsTickRefinement`, UTF-8 no-BOM): **`COLL_EXIT=0`**.

---

## Differential Verification vs `cynes` (`tools/endgame/tick_refinement_check.py`)

Command: `python tools/endgame/tick_refinement_check.py` (against `super-mario.nes` + `happylee_4m54_032_official.fm2`) — **exit `0`, `TOTAL DIFFS = 0`**:

- `[ROM] 12/12 slices verified, diffs=0`
- `[moveHorizSpec] 16,384 exhaustive boundary tuples verified, diffs=0`
- `[ScreenTimer] arms=8, wait_checks=1089, fire_checks=8, hold_diffs=0, fire_diffs=0` (on `ScreenTimer = 1 ∧ ITC = 0`, `DecTimers` precedes `ScreenRoutines` on the same frame so `ScreenRoutineTask` jumps `7 → 8` and reloads `ScreenTimer := 7` within that frame)
- `[StarFlag] 0->1=5, 1->2=5 (diffs=0), 2_hold=1492 (diffs=0), 2->3=5 (diffs=0), 3_dec=155 (diffs=0), 3->4=5 (diffs=0), 3_durs=[32, 32, 32, 32, 32]` (`0 → 1` and `1 → 2` both occur within one frame)
- `[AutoControlPlayer] castle_walk_frames=486, diffs=0`
- `[MoveObjectHorizontally] exact_matches=11673, diffs=0`
- `[ProcSkid] stop_events=0, diffs=0` (HappyLee never hits a grounded `< 0x0B` skid-stop)
- `[ProcSkid live probe] vx=10 -> abs=1 (reset!), vx=11 -> abs=10 (kept!), diffs=0` (savestate injected at frame `196`, `RAM_OFF = 11234`)
- `[FlagpoleGrab] grabs=5, details=[(1288, 5, 3158, 6, 3161, 9), (5424, 5, 3590, 6, 3593, 9), (10344, 5, 6006, 6, 6009, 9), (12475, 5, 3443, 3, 3449, 9), (14489, 4, 3412, 4, 3417, 9)], diffs=0` (on `f = 12475` `8-2` and `f = 14489` `8-3`, Mario moves into `[6..9]` during the frame before `PutPlayerOnVine` snaps to `off = 9`)
