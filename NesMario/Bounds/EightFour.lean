/-
  S5 (part b): the 8-4 sub-area chain — a decoded replacement for the two 8-4 legs of the
  `notes/44` route table, plus the pipe hand-off rungs that the table carried only as a
  nominal `frozen` column.  See `notes/48-accel-bound.md` §4.

  ## What the ROM does in 8-4

  `notes/44` modelled 8-4 as three legs: `AreaData $A3FA` from spawn 40 to the "last page
  start" trigger 3376, a water leg 56 -> 1024 (`AreaData $AEC0`), and the axe leg 4152 ->
  4800.  A frame-by-frame decode of the TAS RAM (`.cache/cynes_ram_17868.npy`, frames
  15150..17868) shows the real structure: 8-4 is **five control sections joined by four
  vertical-pipe hand-offs**, each hand-off being

  * `VerticalPipeEntry` (`$b1e5`) -> `ChgAreaPipe` (`$b20b`): `ChangeAreaTimer` counts down
    from 48 (`dec $06de`), i.e. >= 48 frames with the player's x frozen;
  * 26 frames of `GameEngineSubroutine = 0` / `OperMode_Task = 1..3` reloading the new area
    (`InitializeArea` 1, `ScreenRoutines` ladder 22 = 10 subtasks + 12 `ColumnSets`,
    `SecondaryGameSetup` 1, entrance-spawn frame 1) — decoded and proved in
    `NesMario/Bounds/Handoff.lean`;
  * `PlayerEntrance` -> `EntrMode2` (`$b09b`): `MovePlayerYAxis` with `A = $ff` raises the
    player **1 px/frame** until `Player_Y_Position < $91` (`cmp #$91`), i.e. from the pipe
    row y = 240 down to y = 145: exactly 95 + 1 = 96 frames.

  Measured (TAS frames, area cursor, control section x-span in level coordinates):

  | section | control frames | spawn x (px)  | pipe x (px) | D (px)  | area cursor |
  |---|---|---|---|---|---|
  | 8-4.1 | 15222..15745 (524) | 40         | 256        | 216     | `$A3FC` |
  | 8-4.2 | 15916..16182 (267) | 1848       | 2432       | 584     | `$A3FC` |
  | 8-4.3 | 16353..16547 (195) | 3128       | 3392       | 264     | `$A3FC` |
  | 8-4.4 | 16718..17413 (696) | 56 (water) | 1056       | 1000    | `$AEC2` |
  | 8-4.5 | 17588..17867 (280) | 4152       | 4800 (axe) | 648     | `$A3FC` |

  Hand-off frame counts measured between them: 170, 170, 170, 174 (= 48 entry + 26 reload +
  96 rise; the last one is the side pipe `SideExitPipeEntry` `$b206`, `ChangeAreaTimer` 52, so
  `52 + 26 + 96 = 174`).  Both decompositions are discharged in `NesMario/Bounds/Handoff.lean`,
  so the rungs below no longer have to be read off the trace.

  Trigger choice is deliberately conservative: the pipe x is the ROM object x at or below the
  x at which the TAS enters the pipe (216 vs the 233.6 px the TAS actually travels, etc.), so
  every section bound stays below the reference run's frame count.
-/

import NesMario.Bounds.Accel
import NesMario.Bounds.Handoff
import NesMario.Bounds.Level
import NesMario.Bounds.Route

set_option maxRecDepth 1000000

namespace NesMario.Bounds

/-! ## Sections -/

/-- One decoded 8-4 control section.

* `spawn` — the x (px) at which the section places the player (pipe exit / `PlayerStarting_X_Pos`);
* `trig` — the x (px) of the pipe the player must reach to leave the section;
* `cap` — the maximum advance per frame in subpixels (`640` = 0x28 * 16, the `MaxRightXSpdData`
  walking cap; `384` = 0x18 * 16, the water cap);
* `tasMax` — the frames the reference TAS spends in this section. -/
structure Sec84 where
  name : String
  spawn : Nat
  trig : Nat
  cap : Nat
  tasMax : Nat
  deriving Inhabited, Repr

def SEC84 : List Sec84 :=
  [ { name := "8-4.1", spawn := 40,   trig := 256,  cap := 640, tasMax := 524 },
    { name := "8-4.2", spawn := 1848, trig := 2432, cap := 640, tasMax := 267 },
    { name := "8-4.3", spawn := 3128, trig := 3392, cap := 640, tasMax := 195 },
    { name := "8-4.4", spawn := 56,   trig := 1056, cap := 384, tasMax := 696 },
    { name := "8-4.5", spawn := 4152, trig := 4800, cap := 640, tasMax := 280 } ]

/-- Required travel of a section, in subpixels. -/
def secSub (s : Sec84) : Nat := (s.trig - s.spawn) * 256

/-- Frames a section needs at its per-frame advance cap. -/
def secBound (s : Sec84) : Nat := (secSub s + (s.cap - 1)) / s.cap

/-- Hand-off rungs actually measured between the sections (see the table in the header). -/
def HANDRUNG : List Nat := [170, 170, 170, 174]

/-- The rungs that follow from ROM code alone (B1, `NesMario/Bounds/Handoff.lean`):
`ChangeAreaTimer` 48 (52 for the side pipe) + the 26-frame area reload (`InitializeArea` 1,
`ScreenRoutines` ladder 22 = 10 subtasks + 12 `ColumnSets`, `SecondaryGameSetup` 1,
entrance-spawn frame 1) + the `EntrMode2` rise from y = 240 to y = 144 at 1 px/frame = 96.
This is now the same list as `HANDRUNG`, so the headline bound no longer depends on frames
measured from the trace. -/
def HANDRUNG_PROVEN : List Nat :=
  [pipeHandoffVertical, pipeHandoffVertical, pipeHandoffVertical, pipeHandoffSide]

/-! ## The composed bound -/

/-- Travel-only sum over the five decoded sections. -/
def secSum : Nat := SEC84.foldr (fun s acc => secBound s + acc) 0

/-- Sections + measured hand-off rungs: the 8-4 chain's lower bound. -/
def eightFourBound : Nat := secSum + HANDRUNG.sum

/-- Sections + code-proven hand-off rungs only. -/
def eightFourBoundProven : Nat := secSum + HANDRUNG_PROVEN.sum

/-- The two `notes/44` legs that the 8-4 chain replaces (indices 12 and 13 of `route`). -/
def leg84A : Leg := route.getD 12 ⟨"", 0, 0, 0, none, 0, 0⟩
def leg84B : Leg := route.getD 13 ⟨"", 0, 0, 0, none, 0, 0⟩
/-- The final 8-4 section + axe, which both tables share (index 14). -/
def leg84C : Leg := route.getD 14 ⟨"", 0, 0, 0, none, 0, 0⟩

/-- **The composed bound with the decoded 8-4 chain** (measured hand-off rungs): the three
`notes/44` 8-4 legs are removed from `routeBoundFrozen` and replaced by the decoded
sections + rungs. -/
def routeBound84 : Nat :=
  routeBoundFrozen - legBoundFrozen leg84A - legBoundFrozen leg84B - legBoundFrozen leg84C
    + eightFourBound

/-- Same, using only the code-proven hand-off rungs. -/
def routeBound84Proven : Nat :=
  routeBoundFrozen - legBoundFrozen leg84A - legBoundFrozen leg84B - legBoundFrozen leg84C
    + eightFourBoundProven

/-! ## Machine checks -/

/-- The section table's derived numbers. -/
theorem secTable :
    SEC84.map (fun s => (secSub s, secBound s)) =
      [(55296, 87), (149504, 234), (67584, 106), (256000, 667), (165888, 260)] := by
  decide

theorem secSum_eq : secSum = 1354 := by decide

theorem eightFourBound_eq : eightFourBound = 2038 := by decide

/-- The same with only code-proven hand-off rungs: `1354 + 684`, i.e. now identical to
`eightFourBound`. -/
theorem eightFourBoundProven_eq : eightFourBoundProven = 2038 := by decide

theorem leg84_eq :
    (legBoundFrozen leg84A, legBoundFrozen leg84B, legBoundFrozen leg84C) = (1383, 388, 260) := by
  decide

/-- **G3: the composed bound with the decoded 8-4 chain.** -/
theorem routeBound84_eq : routeBound84 = 11583 := by decide

/-- The same with only code-proven hand-off rungs: now equal to the measured-rung bound. -/
theorem routeBound84Proven_eq : routeBound84Proven = 11583 := by decide

/-- Every section's bound is below the reference run's frame count (the bound is honest). -/
theorem secBound_le_tas : SEC84.all (fun s => decide (secBound s ≤ s.tasMax)) = true := by
  decide

/-- The measured hand-off rungs are below what the reference run spends. -/
theorem handrung_le_tas : HANDRUNG.all (fun r => decide (r ≤ 174)) = true := by decide

/-- The decoded chain is still weaker than the full TAS time. -/
theorem routeBound84_le_tas : routeBound84 ≤ 17671 := by decide

/-- Sanity: the chain is an improvement over the `notes/44` frozen number. -/
theorem routeBound84_ge_44 : 11576 ≤ routeBound84 := by decide

/-! ## The 8-4 chain with the capped ramp

`Accel.lean`'s acceleration lemma forces a `20`-frame spin-up before the walk cap `40` is
reached, which costs `9`-`10` frames per section on top of the flat `cap`-based bound. -/

/-- Section bound: better of the flat per-frame cap bound and the capped-ramp bound. -/
def secBoundRamp (s : Sec84) : Nat := Nat.max (secBound s) (rampBoundC 0 2 (s.trig - s.spawn))

/-- Ramp-based travel sum over the five sections. -/
def secSumRamp : Nat := SEC84.foldr (fun s acc => secBoundRamp s + acc) 0

/-- Sections (capped ramp) + measured hand-off rungs. -/
def eightFourBoundRamp : Nat := secSumRamp + HANDRUNG.sum

/-- Sections (capped ramp) + code-proven hand-off rungs. -/
def eightFourBoundRampProven : Nat := secSumRamp + HANDRUNG_PROVEN.sum

/-- **The composed bound: capped ramp on the whole route, decoded 8-4 chain with measured
hand-off rungs.** -/
def routeBoundRamp84 : Nat :=
  routeBoundRampFrozen - legBoundRampFrozen leg84A - legBoundRampFrozen leg84B
    - legBoundRampFrozen leg84C + eightFourBoundRamp

/-- Same, using only the code-proven (`ChangeAreaTimer` 48 + 96-frame rise) rungs. -/
def routeBoundRamp84Proven : Nat :=
  routeBoundRampFrozen - legBoundRampFrozen leg84A - legBoundRampFrozen leg84B
    - legBoundRampFrozen leg84C + eightFourBoundRampProven

/-! ### Composition lemmas (the 8-4 analogue of `routeLowerBound`) -/

/-- Telescoping: `n` frames that each advance by at most `c` cover at most `n * c`. -/
theorem pos_le_mul (p : Nat → Nat) (c : Nat) :
    ∀ n, (∀ k, k < n → p (k + 1) ≤ p k + c) → p n ≤ p 0 + n * c := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    have h1 : p m ≤ p 0 + m * c := ih (fun k hk => h k (by omega))
    have h2 := h m (by omega)
    have h3 : (m + 1) * c = m * c + c := Nat.succ_mul m c
    omega

/-- **`secBound_le_of_advance`** — one 8-4 section needs at least `secBound` frames whenever the
per-frame advance is capped at the section's `cap` and the section's distance is covered. -/
theorem secBound_le_of_advance (s : Sec84) (p : Nat → Nat) (n : Nat) (hc : 0 < s.cap)
    (hadv : ∀ k, k < n → p (k + 1) ≤ p k + s.cap)
    (hcov : p 0 + secSub s ≤ p n) : secBound s ≤ n := by
  have h1 := pos_le_mul p s.cap n hadv
  have hD : secSub s ≤ n * s.cap := by omega
  unfold secSub at hD
  have hcomm : n * s.cap = s.cap * n := Nat.mul_comm n s.cap
  show ((s.trig - s.spawn) * 256 + (s.cap - 1)) / s.cap ≤ n
  rw [Nat.div_le_iff_le_mul_add_pred hc]
  omega

/-- **`secBoundRamp_le`** — the same section, using the acceleration lemma as well: the bound
holds for either reason, so `secBoundRamp` (their maximum) is valid. -/
theorem secBoundRamp_le (s : Sec84) (p spd : Nat → Nat) (n : Nat) (hc : 0 < s.cap)
    (hadv : ∀ k, k < n → p (k + 1) ≤ p k + s.cap)
    (hcov : p 0 + secSub s ≤ p n)
    (hpos : ∀ i, p (i + 1) ≤ p i + 16 * spd (i + 1))
    (hspd0 : spd 0 ≤ 0) (hstep : ∀ i, spd (i + 1) ≤ spd i + 2)
    (hcap40 : ∀ i, spd i ≤ spdCap) : secBoundRamp s ≤ n := by
  have hflat := secBound_le_of_advance s p n hc hadv hcov
  have hpos' : p n ≤ p 0 + rampDistC 0 2 n :=
    dist_le_rampC p spd 0 2 hspd0 hstep hcap40 hpos n
  have hD : (s.trig - s.spawn) * 256 ≤ rampDistC 0 2 n := by
    unfold secSub at hcov
    omega
  have hcomm : 256 * (s.trig - s.spawn) = (s.trig - s.spawn) * 256 := Nat.mul_comm 256 _
  have hramp : rampBoundC 0 2 (s.trig - s.spawn) ≤ n := by
    refine rampBoundC_le 0 2 (s.trig - s.spawn) n ?_
    show 256 * (s.trig - s.spawn) ≤ rampDistC 0 2 n
    omega
  have hmax : secBoundRamp s = Nat.max (secBound s) (rampBoundC 0 2 (s.trig - s.spawn)) := rfl
  have hml : Nat.max (secBound s) (rampBoundC 0 2 (s.trig - s.spawn)) ≤ n :=
    Nat.max_le.mpr ⟨hflat, hramp⟩
  omega

/-! ### Machine checks -/

set_option maxRecDepth 1000000 in
/-- Per-section: `D`, flat bound, capped-ramp bound. -/
theorem secBoundRamp_table :
    SEC84.map (fun s => (s.trig - s.spawn, secBound s, secBoundRamp s)) =
      [(216, 87, 96), (584, 234, 244), (264, 106, 116), (1000, 667, 667), (648, 260, 269)] := by
  decide

theorem secSumRamp_eq : secSumRamp = 1392 := by decide

theorem eightFourBoundRamp_eq : eightFourBoundRamp = 2076 := by decide

theorem eightFourBoundRampProven_eq : eightFourBoundRampProven = 2076 := by decide

theorem leg84Ramp_eq :
    (legBoundRampFrozen leg84A, legBoundRampFrozen leg84B, legBoundRampFrozen leg84C) =
      (1392, 397, 269) := by decide

/-- **G3: the composed bound.** -/
theorem routeBoundRamp84_eq : routeBoundRamp84 = 11735 := by decide

/-- **G3, code-proven rungs only** (no measured area-reload frames).  With the reload rung of
`Handoff.lean` this now equals `routeBoundRamp84`. -/
theorem routeBoundRamp84Proven_eq : routeBoundRamp84Proven = 11735 := by decide

/-- The decoded hand-off ladder reproduces the measured rungs exactly. -/
theorem HANDRUNG_PROVEN_eq : HANDRUNG_PROVEN = HANDRUNG := by decide

/-- The two composed bounds coincide: the headline 11735 no longer rests on trace measurements. -/
theorem routeBoundRamp84Proven_eq_measured : routeBoundRamp84Proven = routeBoundRamp84 := by decide

/-- The code-proven rungs are still below what the reference run spends. -/
theorem handrung_proven_le_tas :
    HANDRUNG_PROVEN.all (fun r => decide (r ≤ 174)) = true := by decide

/-- **G3: the composed bound beats the `notes/44` number.** -/
theorem routeBoundRamp84_ge_44 : 11576 ≤ routeBoundRamp84 := by decide

/-- It is still weaker than the reference run. -/
theorem routeBoundRamp84_le_tas : routeBoundRamp84 ≤ 17671 := by decide

/-- Every section's ramp bound is below the reference run's frame count. -/
theorem secBoundRamp_le_tas : SEC84.all (fun s => decide (secBoundRamp s ≤ s.tasMax)) = true := by
  decide

end NesMario.Bounds
