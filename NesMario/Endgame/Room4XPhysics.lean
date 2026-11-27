import NesMario.Endgame.Room4WaterStep

/-! `X_Physics` (`$b51c`) row selection, and why it cannot escape the water-step model.

`$b51c` picks two *independent* rows before friction runs:

* the cap row `y` — `MaxLeftXSpdData $b440 = d8 e8 f0` (`-40,-24,-16`), `MaxRightXSpdData
  $b443 = 28 18 10` (`40,24,16`), overwritten by `$b446 = 0c` (`12`) when
  `GameEngineSubroutine = 7`;
* the friction row `$00` — `FrictionData $b447 = e4 98 d0` (`228,152,208`).

`y` is `2` on the ground in water (`$b52d`/`$b52e`/`$b545`), `0` when airborne with
`$0700 >= 25` (`$b527`), else `1`.  `$00` is `0` only in that airborne fast case, `2` only
when `RunningSpeed != 0` or `$0700 >= 33` (`$b548`/`$b54d`/`$b554`), else `1`.

From the room entry invariant (`$0700 <= 24`, `$0703 = 0`, `GameEngineSubroutine = 8`) the
selection therefore lands on friction row `1` (`152`) and cap row `1` or `2` (`24` / `16`),
which is exactly `update` with `single = 152` and `cap = 24 / 16`.  So the rows are
excluded *by the guards* — no claim that other movies cannot reach them. -/

namespace NesMario.Room4XPhysics

open NesMario.Room4WaterStep

abbrev B := BitVec 8
abbrev W := BitVec 16

/-- The bytes `$b51c` reads before it picks its rows. -/
structure RowData where
  state : Bool   -- `Player_State = 0`
  water : Bool   -- `AreaType = 0`
  ab : B         -- `$0700 Player_XSpeedAbsolute`
  running : B    -- `$0703 RunningSpeed`
  ges : B        -- `$0e GameEngineSubroutine`

/-- The `y` register after `$b51c..$b56c` (cap row). -/
def capRow (r : RowData) : Nat :=
  if r.state then (if r.water then 2 else 1)
  else if 25 ≤ r.ab.toNat then 0 else 1

/-- The `$00` byte after `$b51c..$b572` (friction row). -/
def fricRow (r : RowData) : Nat :=
  if !r.state && 25 ≤ r.ab.toNat then 0
  else if r.running ≠ 0 || 33 ≤ r.ab.toNat then 2 else 1

/-- `MaxLeftXSpdData` / `MaxRightXSpdData` per cap row, with the `GES = 7` override. -/
def capOf (r : RowData) : Nat :=
  if r.ges.toNat = 7 then 12 else
    match capRow r with
    | 0 => 40
    | 1 => 24
    | _ => 16

/-- `FrictionData` per friction row. -/
def fricOf (r : RowData) : Nat :=
  match fricRow r with
  | 0 => 228
  | 1 => 152
  | _ => 208

/-- The room entry invariant, as the guards `$b51c` sees them. -/
def Guarded (r : RowData) : Prop :=
  r.ab.toNat ≤ 24 ∧ r.running = 0 ∧ r.ges.toNat = 8

theorem guarded_rows {r : RowData} (h : Guarded r) :
    fricRow r = 1 ∧ fricOf r = 152 ∧ (capRow r = 1 ∨ capRow r = 2) ∧ capOf r ≤ 24 := by
  obtain ⟨hab, hrun, hges⟩ := h
  have h25 : ¬ (25 ≤ r.ab.toNat) := by omega
  have h33 : ¬ (33 ≤ r.ab.toNat) := by omega
  have hf : fricRow r = 1 := by simp [fricRow, h25, h33, hrun]
  have hc : capRow r = 1 ∨ capRow r = 2 := by
    by_cases hs : r.state <;> by_cases hw : r.water <;> simp [capRow, hs, hw, h25]
  refine ⟨hf, by simp [fricOf, hf], hc, ?_⟩
  have hges7 : r.ges.toNat ≠ 7 := by omega
  rcases hc with hc | hc <;> simp [capOf, hges7, hc]

/-- On guarded data the cap row is exactly the model's ground flag. -/
theorem capOf_guarded {r : RowData} (h : Guarded r) :
    capOf r = if r.state && r.water then 16 else 24 := by
  obtain ⟨hab, _, hges⟩ := h
  have h25 : ¬ (25 ≤ r.ab.toNat) := by omega
  have hges7 : r.ges.toNat ≠ 7 := by omega
  by_cases hs : r.state <;> by_cases hw : r.water <;> simp [capOf, capRow, hs, hw, h25, hges7]

/-- Corollary used by the room bound: on guarded data the cap the ROM imposes is the model's
`ground ? 16 : 24`, and its friction unit is the model's `152`.  The remaining bridge to
`update` is syntactic (the ROM step with these two rows *is* `update`), not numerical. -/
theorem guarded_friction_forms {r : RowData} (h : Guarded r) :
    fricOf r = 152 ∧ (capOf r = 16 ∨ capOf r = 24) := by
  obtain ⟨_, hf, hc, _⟩ := guarded_rows h
  have hges := h.2.2
  have hges7 : r.ges.toNat ≠ 7 := by rw [hges]; decide
  refine ⟨hf, ?_⟩
  rcases hc with hc | hc <;> simp [capOf, hges7, hc]

end NesMario.Room4XPhysics
