/-
# `NesMario.Bounds.Load` — rung B2: the level-load reload

A level entry (`OperMode ≠ 0`, `AltEntranceControl = 0`) runs the `OperMode_Task` ladder

    task 0  ChgAreaMode                      1 frame  (`inc DisableScreenFlag`, chg 48/52 of B1)
    task 1  ScreenRoutines   0,1,2,3,4       5 frames
                             6              1 frame   (`DisplayIntermediate` -> `PlayerInter`)
                             7              `ScreenTimer` wait
                             8             12 frames  (`ColumnSets` 11 -> 12, proved in B1)
                             9,10,11,12     4 frames
    task 2  SecondaryGameSetup               1 frame
    task 3  GameCoreRoutine / spawn          1 frame   (`GameEngineSubroutine = 0`)

Subtask 6 (`DisplayIntermediate` `$86a8` -> `PlayerInter` `$86c2` -> `jsr ResetScreenTimer`
`$86ca`) arms the timer with seven ticks

    88a5  ResetScreenTimer: lda #$07
    88a7        sta ScreenTimer
    88aa        inc ScreenRoutineTask      ; 6 -> 7

and subtask 7 (`ResetSpritesAndScreenTimer` `$889d`) holds while it is non-zero, then re-arms it
and advances:

    889d  lda ScreenTimer
    88a0  bne NoReset
    88a2  jsr MoveAllSpritesOffscreen
    88a5  ... (re-arm 7, inc ScreenRoutineTask -> 8)

`DecTimers` (`$8131`) decrements the timer once per frame-rule period (`NesMario.Bounds.Timer`,
21 frames, first tick no earlier than one frame after the arming frame), so the seventh tick
lands on `fireAtPh phase (arm + 1) + 6 * 21`, at least 127 frames after the arming frame. Subtask 7
runs on every frame between the arming frame and the tick frame, so its hold is at least
`127 - 1 = 126` frames.

Total per level entry: `1 + 5 + 1 + 126 + 12 + 4 + 1 + 1 = 151` frames.

Measured on the seven loads of the HappyLee route: 164, 165, 164, 160, 164, 164, 164
(1,145 frames), so the rung is 151 per load and 1,057 for the route.
-/
import NesMario.Bounds.Assembled
import NesMario.Bounds.EndLevel

namespace NesMario.Bounds

/-- `ScreenTimer` is armed with `#$07` by `ResetScreenTimer` (`$88a5`). -/
def loadTicks : Nat := 7

/-- Frame of the seventh tick: the first tick is no earlier than `arm + 1`, the remaining six are
21 frames apart. -/
def loadTickFrame (phase arm : Nat) : Nat :=
  fireAtPh phase (arm + 1) + (loadTicks - 1) * period

/-- Frames spent in subtask 7: from the frame after the arming frame up to the frame *before* the
tick frame, on which the subtask sees the zero timer and advances. -/
def loadHoldFrames (phase arm : Nat) : Nat := loadTickFrame phase arm - arm - 1

/-- **`loadHoldFrames_ge`** — the subtask holds for at least 126 frames
(`7 * 21 - 21`): the first tick is never later than `arm + 20`, the last is six periods after it,
and the hold stops one frame before it. -/
theorem loadHoldFrames_ge (phase arm : Nat) : 126 ≤ loadHoldFrames phase arm := by
  simp only [loadHoldFrames, loadTickFrame, loadTicks, period]
  have := fireAtPh_ge phase (arm + 1)
  omega

/-- ... and at most 146 (`126 + 20`). -/
theorem loadHoldFrames_le (phase arm : Nat) : loadHoldFrames phase arm ≤ 146 := by
  simp only [loadHoldFrames, loadTickFrame, loadTicks, period]
  have := fireAtPh_le phase (arm + 1)
  omega

/-- The cost of a level entry as a function of the timer phase and the arming frame. -/
def levelLoadFramesExact (phase arm : Nat) : Nat :=
  1 + 5 + 1 + loadHoldFrames phase arm + 12 + 4 + 1 + 1

/-- **Rung B2** — every level entry costs at least 151 frames. -/
def levelLoadFrames : Nat := 151

/-- The rung is a lower bound on the parametrised cost. -/
theorem levelLoadFrames_le (phase arm : Nat) : levelLoadFrames ≤ levelLoadFramesExact phase arm := by
  simp only [levelLoadFrames, levelLoadFramesExact]
  have := loadHoldFrames_ge phase arm
  omega

/-- The rung in closed form. -/
theorem levelLoadFrames_eq : levelLoadFrames = 1 + 5 + 1 + 126 + 12 + 4 + 1 + 1 := by decide

/-- The number of level loads on the route: 1-1, 4-1, 4-2, 8-1, 8-2, 8-3, 8-4 (1-2 is entered
through the pipe that B1's hand-off rung covers). -/
def loadsInRoute : Nat := 7

/-- **Rung B2, route total** — `7 * 151 = 1,057` frames. -/
def loadFramesTotal : Nat := loadsInRoute * levelLoadFrames

theorem loadFramesTotal_eq : loadFramesTotal = 1057 := by decide

/-- The rung never exceeds the measured loads (164+165+164+160+164+164+164 = 1,145). -/
theorem loadFramesTotal_le_tas : loadFramesTotal ≤ 1145 := by decide

/-! ## Composition with the travel and end-of-level bounds -/

/-- Three disjoint parts add up: if a run decomposes into travel, end-of-level and reload frames,
the sum of the three lower bounds is a lower bound on the run. -/
theorem total_of_three_parts {A B L K E R D : Nat}
    (hA : A ≤ K) (hB : B ≤ E) (hL : L ≤ R) (hD : K + E + R = D) : A + B + L ≤ D := by
  omega

/-- **Headline with rung B2** — travel + end-of-level + the seven level loads:
`11735 + 530 + 1057 = 13,322`. -/
theorem headline_with_loads :
    routeBoundRamp84Proven + endLevelBound + loadFramesTotal = 13322 := by
  rw [routeBoundRamp84Proven_eq, endLevelBound_eq, loadFramesTotal_eq]

/-- The composed bound in gap form: `17671 - 13322 = 4,349` frames of the TAS are still
unaccounted for. -/
theorem headline_with_loads_gap :
    17671 - (routeBoundRamp84Proven + endLevelBound + loadFramesTotal) = 4349 := by
  rw [headline_with_loads]

end NesMario.Bounds

/-! ## Axiom audit -/

#print axioms NesMario.Bounds.loadHoldFrames_ge
#print axioms NesMario.Bounds.loadHoldFrames_le
#print axioms NesMario.Bounds.levelLoadFrames_le
#print axioms NesMario.Bounds.levelLoadFrames_eq
#print axioms NesMario.Bounds.loadFramesTotal_eq
#print axioms NesMario.Bounds.loadFramesTotal_le_tas
#print axioms NesMario.Bounds.total_of_three_parts
#print axioms NesMario.Bounds.headline_with_loads
#print axioms NesMario.Bounds.headline_with_loads_gap
