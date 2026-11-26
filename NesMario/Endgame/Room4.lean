/-
  Room-4 optimality: the assembly (notes/91, notes/92).

  `NesMario/Endgame/WaterRoom.lean` already proves the lower bound in its own language:

    frames_to_pipe : Run n x v -> pos ≤ 14336 + 16*v -> SideIndex i ->
        ((pos / 256 + xA i) / 16, row) ∈ pipeBottoms -> 696 ≤ n

  It joins (i) the DP abstraction of the room's speed ramp (`L4DP`, `ramp_bound`,
  `envelope`, `dpMax 30 = 341`), (ii) the decoded water-pipe bottom cell
  (`water_pipe_layout = [(68, 6)]`) with the side-check adder bound (`side_reach`), and
  (iii) the threshold that cell forces (`contact_min`).  This file states the same bound
  in the `x24` language the ROM uses, pins the exact constants, records the tightness
  arithmetic (why 696 and not 697 is *possible*), and lists the obligations that remain
  hypotheses rather than theorems.

  Conventions.  `x24 = ($6d << 16) | ($86 << 8) | $0400`; one `$57` unit is 16 x24 units
  (`Δx24 = 16 * $57`, notes/91 §1); the room-4 entry is `x24 = 14336` (page 0, `$86` = 56);
  the pipe's tested point reaches level column 68 at `x24 = 275200` (page 4, `$86` = 51).

  Obligations and their status:

  * L1 ledger, `x24 = 14336 + 16 * Σ$57` — *assumed* (`hpos`): measured on every frame of
    the HappyLee run, `tools/vram/room4_probe.py` (notes/91 §1);
  * L2 simulation, machine travel dominated by `Run` — *assumed* by `L4DP`'s design (its
    four-pad automaton is an over-approximation, so its maximum is a valid upper bound);
  * provenance, the sampled cell is a live pipe bottom — *hypothesis* `hit`/`terrain`; the
    ROM decode is `water_pipe_layout`, the staleness side is `frames_to_live_bottom`'s
    `terrain`/`resident`.  Measured, not proved: the `$0564` dump and the kill-poke of
    notes/92 §2/§4;
  * (A) no gameplay `$0400` store besides the dormant pipelined copy `$bf34` — static
    analysis plus the `$0300 = 0` measurement (notes/92 §5); it does not enter the
    threshold at all, since `BlockBufferCollision` reads `$86` only.
-/
import NesMario.Endgame.Ramp84
import NesMario.Endgame.WaterRoom

namespace NesMario.Room4

open NesMario.WaterRoom NesMario.Bounds

/-! ## Constants -/

/-- Room-4 entry position: `$6d = 0`, `$86 = 56`, `$0400 = 0`. -/
def entryX24 : Nat := 14336

/-- The position at which the side check's tested point reaches level column 68. -/
def pipeX24 : Nat := 275200

/-- `Δx24 = 16 * $57`: one `$57` unit is sixteen x24 units. -/
def unitX24 : Nat := 16

/-- The `Σ $57` the threshold requires, exactly: `(275200 - 14336) / 16`. -/
def needUnits : Nat := 16304

/-- The threshold is exact, with no rounding: `14336 + 16 * 16304 = 275200`. -/
theorem needUnits_exact : entryX24 + unitX24 * needUnits = pipeX24 := by decide

/-- The room is 16325 units long (`Ramp84.room`), 21 more than the threshold needs. -/
theorem room_slack : needUnits + 21 = Ramp84.room := by decide

/-! ## The threshold in units

`contact_min` says any hit on the water-pipe bottom cell forces `275200 ≤ x24`.  With the
ledger written as an equality that converts to a bound on the accumulated `Σ $57`. -/

/-- A pipe-bottom hit forces at least 16304 units of travel. -/
theorem hit_needs_units {pos v i row : Nat} (hpos : pos = entryX24 + unitX24 * v)
    (hi : SideIndex i) (hit : ((pos / 256 + xA i) / 16, row) ∈ pipeBottoms) :
    needUnits ≤ v := by
  have h := contact_min hi hit
  simp only [entryX24, unitX24, needUnits] at hpos ⊢
  omega

/-- The same from the weakened ledger: an upper bound on the position is enough, so the
    theorem does not need the "no lost movement" half of L1 to be exact. -/
theorem hit_needs_units' {pos v i row : Nat} (hpos : pos ≤ entryX24 + unitX24 * v)
    (hi : SideIndex i) (hit : ((pos / 256 + xA i) / 16, row) ∈ pipeBottoms) :
    needUnits ≤ v := by
  have h := contact_min hi hit
  simp only [entryX24, unitX24, needUnits] at hpos ⊢
  omega

/-! ## The assembled lower bound -/

/-- **Room 4 needs 696 frames.**  From a `Run` of the room's ramp (the DP abstraction), the
    ledger equality, and a hit on the decoded pipe cell: the elapsed frame count is at least
    696, and the travel is at least 16304 units.

    Everything except `hpos` (L1), the `Run` itself (L2's over-approximation) and `hit`
    (provenance) is discharged: `frames_to_pipe` contains the DP/ramp/envelope proof, and
    `contact_min`/`water_pipe_layout` the ROM side. -/
theorem optimal_696 {n : Nat} {x : L4DP.St} {v pos i row : Nat} (r : Run n x v)
    (hpos : pos = entryX24 + unitX24 * v) (hi : SideIndex i)
    (hit : ((pos / 256 + xA i) / 16, row) ∈ pipeBottoms) :
    696 ≤ n ∧ needUnits ≤ v :=
  ⟨frames_to_pipe r (Nat.le_of_eq hpos) hi hit, hit_needs_units hpos hi hit⟩

/-- The lower bound in the position form the ROM predicate uses. -/
theorem no_entry_before_696 {n : Nat} {x : L4DP.St} {v pos i row : Nat} (r : Run n x v)
    (hpos : pos = entryX24 + unitX24 * v) (hi : SideIndex i)
    (hit : ((pos / 256 + xA i) / 16, row) ∈ pipeBottoms) :
    pipeX24 ≤ entryX24 + unitX24 * v := by
  have h := optimal_696 r hpos hi hit
  have := needUnits_exact
  simp only [entryX24, unitX24] at this ⊢
  omega

/-! ## Tightness: 696 is not ruled out

`Ramp84.l4_tight` carries the ramp and 666 cap frames to exactly 16325 units, so the
threshold (16304) is inside the room with 21 units to spare: no arithmetic obstruction
prevents 696 frames.  `l4_short` is the complementary statement for 695. -/

/-- 695 frames at the cap after the TAS ramp fall short of the *threshold*, not just of the
    room: this is the units form of the 48-x24-unit gap measured at `$86 = 50`. -/
theorem l4_695_short_of_threshold : 341 + (695 - 30) * 24 < needUnits := by decide

/-- 696 frames carry the room; the threshold sits 21 units inside it. -/
theorem l4_696_enough : needUnits ≤ 341 + (696 - 30) * 24 := by decide

/-- The TAS's own entry frame: the position after the room's 16325 units. -/
theorem tas_entry_position : entryX24 + unitX24 * Ramp84.room = 275536 := by decide

/-- The best possible position after 695 frames (the TAS's own position at the start of its
    entry frame): 48 x24 units short of the threshold. -/
theorem best_after_695 : entryX24 + unitX24 * 16301 = 275152 := by decide

/-- The shortfall, in x24 units: less than one `$86` step (256). -/
theorem shortfall_48 : pipeX24 - 275152 = 48 := by decide

end NesMario.Room4
