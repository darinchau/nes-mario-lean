/-
# `NesMario.Bounds.Handoff` — the area-reload rung (B1)

`EightFour.lean` credits every 8-4 pipe hand-off with `HANDRUNG = [170,170,170,174]` frames, but
its *code-proven* variant could only justify `144 = 48 + 96`: the `ChangeAreaTimer` countdown
(`$defa`) and the `EntrMode2` rise (`$b09b`).  The missing `26` frames are the **area-reload
loop** that runs between those two phases — `InitializeArea` (`$8fe4`), the `ScreenRoutines`
ladder (`$8567`), `SecondaryGameSetup` (`$9071`) and the entrance-spawn frame.  This file decodes
that loop from the ROM's own task ladders and proves it costs at least 26 frames, which closes
the hand-off: `48/52 + 26 + 96 = 170/174`.

## One hand-off, frame by frame (TAS frames 15745..15916, `.cache/trace.csv`)

| frames | count | ROM phase |
|---|---|---|
| 15746..15793 | 48 | `VerticalPipeEntry` (`$b1e5`) -> `ChgAreaPipe` (`$b20b`): `dec ChangeAreaTimer` 48 -> 1, player sinks 1 px/frame (y 96 -> 144) |
| 15794 | 1 | timer hits 0 -> `ChgAreaMode` (`$b213`): `inc DisableScreenFlag`, `OperMode_Task := 0`; `GameCoreRoutine` (`$aeea`) then sees task < 3 and returns without running the engine |
| 15795 | 1 | `OperMode_Task = 0` -> `InitializeArea`: `InitializeMemory` clears `$0000-$074b` (so `GameEngineSubroutine := 0` and `ScreenRoutineTask := 0`), `ColumnSets := #$0b` (`$902a`), `inc OperMode_Task` (`$905d`) |
| 15796..15817 | 22 | `OperMode_Task = 1` -> `ScreenRoutines`: the subtask ladder decoded below |
| 15818 | 1 | `OperMode_Task = 2` -> `SecondaryGameSetup` (`$9071`): `inc OperMode_Task` (`$90c8`) |
| 15819 | 1 | `OperMode_Task = 3` with `GameEngineSubroutine = 0` -> `Entrance_GameTimerSetup` (`$9131`): player -> x = 56, y = 240, `GameEngineSubroutine := 7` (`$91b8`) |
| 15820..15915 | 96 | `PlayerEntrance` -> `EntrMode2`: `MovePlayerYAxis` with `A = $ff`, 1 px/frame, until `Player_Y_Position < $91` (240 -> 144) |
| 15916 | — | `PlayerCtrlRoutine` (`GameEngineSubroutine = 8`) — control resumes |

`48 + 1 + 1 + 22 + 1 + 1 + 96 = 170`.  The side-exit pipe (8-4.4 -> 8-4.5, frames
17414..17588) is the same table with `ChangeAreaTimer = 52`: `52 + 26 + 96 = 174`.  In both
cases the reload rung `1 + 1 + 22 + 1 + 1 = 26` is the part this file proves.

## Scope of the 26

The short reload is the `AltEntranceControl ≠ 0` branch of `DisplayIntermediate` (`$86b1`:
`lda AltEntranceControl / bne NoInter`).  Pipe entries into a castle area (`AreaType = 3`, so
`VerticalPipeEntry` sets y = 2) and side-exit pipes (`SideExitPipeEntry` sets y = 2) always take
it.  With `AltEntranceControl = 0` (warp-zone pipes, and the flagpole/level-load path) the
`PlayerInter` branch instead spends `ScreenTimer` (`$07a0`) on a 126-frame intermediate display,
which is the separate level-load rung (`OperMode_Task = 1` for 138 frames in the TAS).
-/

import NesMario.Bounds.Timer

namespace NesMario.Bounds

/-! ## Layer 1: the entry counter (`ChangeAreaTimer`) -/

/-- `HandlePipeEntry` (`$defa`: `lda #$30 / sta ChangeAreaTimer`) and `ChgAreaPipe` (`$b20b`:
`dec ChangeAreaTimer / bne ExitCAPipe`) spend exactly one frame per decrement, so a vertical pipe
entry freezes the player for 48 frames after the trigger. -/
def changeAreaTimerVertical : Nat := 48

/-- `SideExitPipeEntry` (`$b206`) loads `AreaChangeTimerData,y` (`$de03` = `$a0, $34`) indexed by
`ScreenLeft_PageLoc ≠ 0` (`$dde2`), so on page 0 the counter is `$34 = 52`. -/
def changeAreaTimerSidePage0 : Nat := 52

/-! ## Layer 2: the reload loop (`OperMode_Task = 0,1,2,3`) -/

/-- `InitializeArea` (`$8fe4`) stores `#$0b` into `ColumnSets` (`$902a`/`$902c`). -/
def columnSetsInit : Nat := 11

/-- `AreaParserTaskControl` (`$86e6`) renders one column set per frame (`dec ColumnSets / bpl`);
starting from 11 the ladder therefore ends after 12 frames (`bpl` taken for 11 … 0). -/
def parserFrames : Nat := columnSetsInit + 1

/-- The one-frame advance of `ScreenRoutines` (`$8567`), read off its `JumpEngine` table
(`$856d`) and the tail of each subtask, on the pipe-entry path (`OperMode = 1`,
`AltEntranceControl ≠ 0`, game timer alive).  Subtasks 5 and 7 (`ResetSpritesAndScreenTimer`)
are only reached on the intermediate-display path and are not part of this ladder. -/
def nextSubtask : Nat → Nat
  | 0  => 1   -- `InitScreen` (`$858b`): `jmp IncSubtask`
  | 1  => 2   -- `SetupIntermediate` (`$859b`): `jmp IncSubtask`
  | 2  => 3   -- `WriteTopStatusLine` (`$8652`): `jsr WriteGameText`, `jmp IncSubtask`
  | 3  => 4   -- `WriteBottomStatusLine` (`$865a`): `jmp IncSubtask`
  | 4  => 6   -- `DisplayTimeUp` (`$8693`): `beq NoTimeUp` -> `$86a2` `inc` + `jmp IncSubtask`
  | 6  => 8   -- `DisplayIntermediate` (`$86a8`): `AltEntranceControl ≠ 0` -> `NoInter` (`$86e0`)
              --    `lda #$08 / sta ScreenRoutineTask`
  | 8  => 9   -- `AreaParserTaskControl` (`$86e6`): once `ColumnSets` expires, `inc ScreenRoutineTask`
  | 9  => 10  -- `GetAreaPalette` (`$85bf`): `jmp IncSubtask`
  | 10 => 11  -- `GetBackgroundColor` (`$85e3`): `NoBGColor` (`$85ee`) `inc`, then `GetPlayerColors`
  | 11 => 12  -- `GetAlternatePalette1` (`$8643`): `NoAltPal` `jmp IncSubtask`
  | 12 => 13  -- `DrawTitleScreen` (`$86ff`): `OperMode ≠ 0` -> `bne IncModeTask_B` (`$874e`)
              --    which increments `OperMode_Task`: the mode leaves `ScreenRoutines` here
  | n  => n

/-- The `ScreenRoutineTask` ladder of a pipe entry.  Task 8 is the parser, which repeats. -/
def screenLadder : List Nat := [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12]

/-- ROM consistency: every consecutive pair of the ladder is exactly one `nextSubtask` step. -/
def IsLadder : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (nextSubtask a = b) && IsLadder (b :: rest)

/-- Ladder entries that cost one frame each: everything except the parser entry. -/
def oneFrameSubtasks : Nat := screenLadder.length - 1

/-- Frames spent under `OperMode_Task = 1` (`ScreenRoutines`) per pipe entry. -/
def screenRoutineFrames : Nat := oneFrameSubtasks + parserFrames

/-- `OperMode_Task = 0`: `InitializeArea`, which always ends with `inc OperMode_Task` (`$905d`). -/
def initAreaFrames : Nat := 1

/-- `OperMode_Task = 2`: `SecondaryGameSetup` (`$9071`), which ends with `inc OperMode_Task`
(`$90c8`). -/
def secondarySetupFrames : Nat := 1

/-- The first `OperMode_Task = 3` frame.  `GameEngineSubroutine` is 0 there, because
`InitializeArea`'s `InitializeMemory` cleared `$0000-$074b`; `Entrance_GameTimerSetup` (`$9131`)
runs in that frame and leaves `GameEngineSubroutine = 7` (`$91b8`), so the rise can only begin on
the following frame. -/
def spawnFrames : Nat := 1

/-- Reload frames as a function of the parser ladder length, so the rung can be re-instantiated
against any measured `ColumnSets` ≥ 11. -/
def reloadFramesOf (cols : Nat) : Nat :=
  initAreaFrames + (oneFrameSubtasks + (cols + 1)) + secondarySetupFrames + spawnFrames

/-- Reload frames after the `OperMode_Task := 0` write of `ChgAreaMode`. -/
def reloadFrames : Nat := reloadFramesOf columnSetsInit

/-- **The reload rung**: `ChgAreaMode`'s own frame plus the reload loop.  `GameCoreRoutine`
(`$aeea`) returns without running the engine while `OperMode_Task < 3` (`cmp #$03 / bcs`), so
every one of these frames is spent before the entrance can be set up. -/
def handoffFrames : Nat := 1 + reloadFrames

/-! ## Layer 3: the rise (`EntrMode2`) -/

/-- `PlayerStarting_Y_Pos` of a pipe exit is `$f0 = 240` (TAS: y = 240 on the first rise frame,
frames 15820 and 17492). -/
def riseFrom : Nat := 240

/-- `EntrMode2` (`$b09b`: `cmp #$91 / bcc PlayerRdy`): the rise ends at the first y < 145. -/
def riseStop : Nat := 145

/-- `MovePlayerYAxis` (`$b200`) with `A = $ff` is 1 px/frame: `240 - 144 = 96`. -/
def riseFrames : Nat := riseFrom - (riseStop - 1)

/-! ## The composed rung -/

/-- Vertical pipe hand-off: timer 48 + reload 26 + rise 96. -/
def pipeHandoffVertical : Nat := changeAreaTimerVertical + handoffFrames + riseFrames

/-- Side-exit pipe hand-off: timer 52 + the same reload + the same rise. -/
def pipeHandoffSide : Nat := changeAreaTimerSidePage0 + handoffFrames + riseFrames

/-! ## Machine checks -/

theorem screenLadder_len : screenLadder.length = 11 := by decide

/-- The ladder really is the ROM's one-frame-per-task orbit. -/
theorem screenLadder_rom : IsLadder screenLadder = true := by decide

theorem parserFrames_eq : parserFrames = 12 := by decide

theorem oneFrameSubtasks_eq : oneFrameSubtasks = 10 := by decide

theorem screenRoutineFrames_eq : screenRoutineFrames = 22 := by decide

theorem reloadFrames_eq : reloadFrames = 25 := by decide

theorem handoffFrames_eq : handoffFrames = 26 := by decide

theorem riseFrames_eq : riseFrames = 96 := by decide

/-- The reload rung is monotone in the parser ladder. -/
theorem reloadFramesOf_eq (cols : Nat) : reloadFramesOf cols = 14 + cols := by
  simp [reloadFramesOf, initAreaFrames, oneFrameSubtasks, screenLadder, secondarySetupFrames,
    spawnFrames]
  omega

/-- **`handoffFrames_ge`** — any area entry that renders at least `columnSetsInit + 1` column
sets pays the full 26-frame reload rung. -/
theorem handoffFrames_ge (cols : Nat) (h : columnSetsInit ≤ cols) : 26 ≤ 1 + reloadFramesOf cols := by
  have h11 : 11 ≤ cols := by simpa [columnSetsInit] using h
  rw [reloadFramesOf_eq]
  omega

theorem pipeHandoffVertical_eq : pipeHandoffVertical = 170 := by decide

theorem pipeHandoffSide_eq : pipeHandoffSide = 174 := by decide

/-- The hand-off decomposed into its three ROM-cited phases. -/
theorem handoff_decomposition :
    (changeAreaTimerVertical, changeAreaTimerSidePage0, handoffFrames, riseFrames,
        pipeHandoffVertical, pipeHandoffSide) = (48, 52, 26, 96, 170, 174) := by decide

/-- The rung is a *lower* bound: it never exceeds the frames the reference TAS spends between
consecutive control sections (`EightFour.HANDRUNG = [170, 170, 170, 174]`). -/
theorem pipeHandoff_le_measured : pipeHandoffVertical ≤ 170 ∧ pipeHandoffSide ≤ 174 := by decide

/-! ### Axiom audit -/

#print axioms handoffFrames_eq
#print axioms handoffFrames_ge
#print axioms handoff_decomposition
#print axioms pipeHandoff_le_measured

end NesMario.Bounds
