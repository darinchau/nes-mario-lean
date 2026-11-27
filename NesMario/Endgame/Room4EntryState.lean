import NesMario.Endgame.WaterRoom

/-!
# How much of the frame-16719 entry state does room-4 optimality actually need?

`Room4.optimal_696` anchors the displacement ledger at the movie's own entry position
(`14336`) and conditions on the whole entry tuple. This file separates the two:

* the **position** enters only through the window `[14000, 14384)` — inside it 695 frames are
  short of the decoded trigger (`275200`) while 696 frames cover it; outside it the answer
  changes by a frame in one direction or the other;
* the **motion state** enters only through the 30-frame ramp constant (`v ≤ 341`), which
  `WaterRoom.ramp_bound` proves for the whole `Run` relation and `speed_envelope` extends to
  every prefix length.

Everything else in the entry state (Y, page, camera, timer, RNG, objects, the scroll buffer)
is unused: the trigger is a function of `x24`, and the ledger only needs the displacement from
the entry position.

Scope: the lower-bound (impossibility) side. The `696` upper side is the movie itself plus the
`Ramp84` attainability arithmetic; nothing here claims `696` is reachable from an arbitrary
`X0` in the window.
-/

namespace NesMario.Room4EntryState

open NesMario.WaterRoom NesMario.Bounds L4DP

/-- **Position-only conditioning, impossibility side.** If the entry `x24` is below `14384`,
695 frames are short — whatever the rest of the entry state is, provided only that the
displacement ledger is anchored at that entry position and the per-frame envelope holds. -/
theorem no_entry_before_696_of_x0 {X0 n : Nat} {x : L4DP.St} {v pos i row : Nat}
    (r : Run n x v)
    (hx : pos ≤ X0 + 16 * v) (h0 : X0 < 14384) (hi : SideIndex i)
    (hit : ((pos / 256 + xA i) / 16, row) ∈ pipeBottoms) : 696 ≤ n := by
  have hc := contact_min hi hit
  obtain ⟨ha, hb⟩ := speed_envelope r
  by_cases hn : 30 ≤ n
  · have := hb hn
    omega
  · omega

/-- The linear core of `no_entry_before_696_of_x0`: below `14384` the distance left to the
trigger exceeds what `695` frames can carry (`341 + 665·24 = 16301` units). -/
theorem short_of_695_frames (X0 : Nat) (h : X0 < 14384) : 16301 * 16 < 275200 - X0 := by
  omega

/-- The same statement above the window's top: from `14384` on, the arithmetic obstruction
to a 695-frame contact disappears (it does not claim that a strategy exists). -/
theorem unblocked_of_x0_ge (X0 : Nat) (h : 14384 ≤ X0) : 275200 - X0 ≤ 16301 * 16 := by
  omega

/-- The window's bottom: below `14000` the demand exceeds the whole `696`-frame room
(`341 + 666·24 = 16325` units), so 696 would not suffice even in principle. -/
theorem out_of_room_of_x0_lt (X0 : Nat) (h : X0 < 14000) : 16325 * 16 < 275200 - X0 := by
  omega

/-- From `14000` upward the demand fits inside 696 frames. -/
theorem in_room_of_x0_ge (X0 : Nat) (h : 14000 ≤ X0) : 275200 - X0 ≤ 16325 * 16 := by
  omega

/-- The units the room demands of an entry at `X0`: the least `v` with `X0 + 16 v ≥ 275200`. -/
def needFrom (X0 : Nat) : Nat := (275200 - X0 + 15) / 16

/-- At the window's top edge the demand is exactly the 695-frame maximum, `16301`. -/
theorem needFrom_14384 : needFrom 14384 = 16301 := by decide

/-- One subpixel lower and 695 frames are short: the top edge is exact. -/
theorem needFrom_14383 : needFrom 14383 = 16302 := by decide

/-- At the window's bottom edge the demand is exactly the 696-frame room, `16325`. -/
theorem needFrom_14000 : needFrom 14000 = 16325 := by decide

/-- The movie's own entry position is strictly inside the window. -/
theorem entry_in_window : 14000 ≤ 14336 ∧ 14336 < 14384 := by decide

/-- Window width in `x24` units: `384`, i.e. 24 units of `$57` — one frame at the cap. -/
theorem window_width : 14384 - 14000 = 384 := by decide

end NesMario.Room4EntryState
