/-
# `NesMario.Bounds.EndLevel` — rung A1: the `DelayToAreaEnd` constants

Every flagpole level ends with `StarFlagTaskControl = 4`, which runs `DelayToAreaEnd` (`$d3a2`):

```
d3a2  lda EnemyIntervalTimer,x   ; timer armed at $d399 with #$06
d3a5  bne ExitNA                 ; not expired yet
d3a7  lda EventMusicBuffer       ; ... and the star music must have stopped
d3aa  bne ExitNA
d3ac  inc StarFlagTaskControl    ; -> task 5, PlayerEndLevel's tail loads the next area
```

and the timer is decremented by `DecTimers` (`$8131`, `dec EnemyIntervalTimer,x`) only on
frame-rule firing frames, i.e. once per 21 frames on the grid of `NesMario.Bounds.Timer`. Six
ticks are therefore needed, the first of them no earlier than one frame after the timer is
armed, so the phase of the six ticks is the phase of the grid at `arrival + 1` and the wait is

    flagTaskDelayFrames phase arrival = fireAtPh phase (arrival + 1) + 5 * 21

which is at least `106` frames and at most `126` — the same `d .. d+20` window as
`Bounds.Timer.outPh`, with `d = 106`.

This rung counts the *provable* part of the end-of-level sequence only. The other two phases of
`notes/58` are deliberately left out:

* task 2 (`AwardGameTimerPoints` `$d312`) pays the remaining game timer out at one unit per frame.
  It is a refund of the time the player saved during the level, not an independent cost, so
  counting it here would double-count frames already bounded by the travel legs (rung A2 in
  `notes/58` handles it as a coupling instead);
* task 3 (`RaiseFlagSetoffFworks` `$d34e`) raises the flag from its post-slide `y` to `$72` at one
  pixel per frame. Measured 32 frames on all five flagpoles, but the ROM path that leaves the flag
  object at `y = $91` has not been identified yet, so it is not claimed;
* task 0 (`AutoControlPlayer` walk to the castle) is a positional leg and belongs to the ramp
  bound.

Five flagpoles (1-1, 4-1, 8-1, 8-2, 8-3; 8-4 ends at the axe) contribute `5 * 106 = 530` frames.
-/
import NesMario.Bounds.EightFour
import NesMario.Bounds.Timer

namespace NesMario.Bounds

/-- `EnemyIntervalTimer,x` is armed with `#$06` by `DelayToAreaEnd` (`$d399`). -/
def delayTicks : Nat := 6

/-- Frames from the arming frame `arrival` to the firing frame on which the sixth tick expires:
the first tick can only land on a frame-rule firing frame at or after `arrival + 1`, the
remaining five are 21 frames apart. -/
def flagTaskDelayFrames (phase arrival : Nat) : Nat :=
  fireAtPh phase (arrival + 1) + (delayTicks - 1) * period

/-- **`flagTaskDelay_ge`** — `DelayToAreaEnd` keeps the player for at least 106 frames
(`6 * 21 - 20`): the first tick is never later than `arrival + 20`. -/
theorem flagTaskDelay_ge (phase arrival : Nat) : arrival + 106 ≤ flagTaskDelayFrames phase arrival := by
  simp only [flagTaskDelayFrames, delayTicks, period]
  have := fireAtPh_ge phase (arrival + 1)
  omega

/-- **`flagTaskDelay_le`** — ... and at most 126, the `d + 20` window of `Bounds.Timer`. -/
theorem flagTaskDelay_le (phase arrival : Nat) : flagTaskDelayFrames phase arrival ≤ arrival + 126 := by
  simp only [flagTaskDelayFrames, delayTicks, period]
  have := fireAtPh_le phase (arrival + 1)
  omega

/-- The six-tick wait does not depend on the arrival frame except through its residue modulo 21. -/
theorem flagTaskDelay_period (phase arrival : Nat) (_hpa : phase ≤ arrival + 1) :
    flagTaskDelayFrames phase (arrival + 21) = flagTaskDelayFrames phase arrival + 21 := by
  simp only [flagTaskDelayFrames, delayTicks, period]
  rw [show arrival + 21 + 1 = (arrival + 1) + 21 by omega,
      fireAtPh_period _ _ (by omega)]

/-- The number of flagpoles in the route (8-4 ends at the axe, not a flagpole). -/
def flagpoles : Nat := 5

/-- **Rung A1** — the constants of the end-of-level sequence: `106` frames of `DelayToAreaEnd`
per flagpole. -/
def endLevelBound : Nat := flagpoles * 106

/-- The rung in closed form. -/
theorem endLevelBound_eq : endLevelBound = 530 := by decide

/-- The rung is monotone in the number of flagpoles (for a different route). -/
theorem endLevelBound_mono (n : Nat) (h : n ≤ flagpoles) : n * 106 ≤ endLevelBound := by
  simp only [endLevelBound]
  exact Nat.mul_le_mul_right 106 h

/-- The rung never exceeds what the TAS actually spends in `ges 5` on the five flagpoles
(`DelayToAreaEnd` phases 126 + 118 + 109 + 108 + 117 = 578; the rung claims 530). -/
theorem endLevelBound_le_tas : endLevelBound ≤ 578 := by decide

/-! ## Composition with the travel bound -/

/-- **Headline with rung A1** — travel plus the end-of-level constants. The two frame sets are
disjoint: `routeBoundRamp84Proven` bounds control frames (`GameEngineSubroutine = 8`,
`OperMode_Task = 3`) together with the pipe hand-offs (`ges 3/7`), while `endLevelBound` bounds
`ges 5` frames of `DelayToAreaEnd`, in which the player is moved by `AutoControlPlayer` and the
`StarFlagTaskControl` ladder is waiting on the interval timer. Gap to the TAS: 17671 - 12265. -/
theorem routeBound_plus_endLevel : routeBoundRamp84Proven + endLevelBound = 12265 := by
  rw [routeBoundRamp84Proven_eq, endLevelBound_eq]

/-- The composed bound in gap form: 5,406 frames of the TAS are still unaccounted for. -/
theorem routeBound_plus_endLevel_gap : 17671 - (routeBoundRamp84Proven + endLevelBound) = 5406 := by
  rw [routeBound_plus_endLevel]

end NesMario.Bounds

/-! ## Axiom audit -/

#print axioms NesMario.Bounds.flagTaskDelay_ge
#print axioms NesMario.Bounds.flagTaskDelay_le
#print axioms NesMario.Bounds.endLevelBound_eq
#print axioms NesMario.Bounds.endLevelBound_le_tas
#print axioms NesMario.Bounds.routeBound_plus_endLevel
#print axioms NesMario.Bounds.routeBound_plus_endLevel_gap
