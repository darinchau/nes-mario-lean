import NesMario.Endgame.Room4EntryState
import NesMario.Endgame.Room4Simulation

/-!
# Room 4, conditional on the entry state alone

The assembled theorem of `notes/102`/`notes/103` is stated here in the form the work package
[90](90-vram-0400-room4.md) asked for: **the only thing the statement knows about the entry is a
byte predicate on the entry snapshot**.  Everything the entry state could otherwise contribute has
been removed:

* the position enters only through `EntryOk.window : X24 entry < 14384` (proved sufficient for the
  impossibility side by `Room4EntryState.no_entry_before_696_of_x0`);
* the motion state enters only through the ramp, which is already a theorem
  (`Room4Ramp.ramp_30`, `WaterRoom.ramp_bound`) and therefore does not appear as a hypothesis;
* Y position, page, camera, timers, RNG, objects, block buffer are provably unused (`notes/98` §2).

What is left are exactly the three ROM obligations of `notes/103` §3:

| slot | hypothesis here | route |
|---|---|---|
| 2–4 | `FrameBounds (machine entry pad) n` | (a) `Endgame/Room4SpeedLaw.lean` |
| 5 | `ledger : pos ≤ X24 entry + 16 * score (machine entry pad) n` | (a) or (b) |
| 6 | `hit : (…, row) ∈ pipeBottoms` | decode glue (`notes/92`) |

Both routes (a) and (b) discharge slots 2–5; slot 6 is a two-day transcription.
-/

namespace NesMario.Room4EntryOnly

open NesMario NesMario.WaterRoom NesMario.Bounds NesMario.Room4Simulation L4DP

/-- `x24 = ($6d << 16) | ($86 << 8) | $0400`, the 24-bit position the trigger compares. -/
def X24 (m : Nes) : Nat :=
  Smb.r8 m.ram 0x6d * 65536 + Smb.r8 m.ram 0x86 * 256 + Smb.r8 m.ram 0x0400

/-- What room-4 optimality actually needs from the entry snapshot.

`window` is the load-bearing field: at `X0 < 14384` the decoded trigger `275200` is more than
`16301` units away, and `16301` is the largest 695-frame score any ramp can reach.  `rest` is the
entry's own contribution to `FrameBounds.rest`; the two documentation fields record the movie's
values and are not used by the theorem below. -/
structure EntryOk (entry : Nes) : Prop where
  /-- The speed byte is zero at the snapshot (frame 16719). -/
  rest : Smb.r8 entry.ram 0x57 = 0
  /-- The fraction byte is zero at the snapshot. -/
  restForce : Smb.r8 entry.ram 0x705 = 0
  /-- The position is below the window's top edge. -/
  window : X24 entry < 14384
  /-- The position is above the window's bottom edge (`14000` keeps 696 frames enough). -/
  above : 14000 ≤ X24 entry
  /-- The room begins in page `0` (the movie's `$6d = 0`). -/
  page : Smb.r8 entry.ram 0x6d = 0

/-- **696 frames from the entry state alone** (impossibility side).

The three hypotheses are the ROM obligations listed in the header; none of them mentions an entry
byte.  `machine_to_run` turns the machine prefix into a `Run` and `no_entry_before_696_of_x0`
consumes the window. -/
theorem no_entry_before_696_of_entry (entry : Nes) (pad : Nat → UInt8) {n pos i row : Nat}
    (e : EntryOk entry) (b : FrameBounds (machine entry pad) n)
    (ledger : pos ≤ X24 entry + 16 * score (machine entry pad) n)
    (hi : SideIndex i) (hit : ((pos / 256 + xA i) / 16, row) ∈ pipeBottoms) : 696 ≤ n := by
  obtain ⟨v, hr, hv⟩ := machine_to_run entry pad n b
  have hx : pos ≤ X24 entry + 16 * v := by omega
  exact Room4EntryState.no_entry_before_696_of_x0 hr hx e.window hi hit

/-- The same statement with the ledger written in `Run` terms, i.e. with the machine prefix
already abstracted away.  This is the shape routes (a)/(b) must instantiate. -/
theorem no_entry_before_696_of_run (entry : Nes) {n pos v : Nat} {x : L4DP.St} {i row : Nat}
    (e : EntryOk entry) (r : Run n x v) (ledger : pos ≤ X24 entry + 16 * v)
    (hi : SideIndex i) (hit : ((pos / 256 + xA i) / 16, row) ∈ pipeBottoms) : 696 ≤ n :=
  Room4EntryState.no_entry_before_696_of_x0 r ledger e.window hi hit

/-- The movie's entry value lies strictly inside the window, so the window is not vacuous. -/
theorem movie_entry_in_window : 14336 < 14384 ∧ 14000 ≤ 14336 := by decide

/-- Width of the admissible entry window, in `x24` units. -/
theorem window_width : 14384 - 14000 = 384 := by decide

/-- Sanity: the entry predicate's `window` field is exactly the premise used downstream. -/
example (m : Nes) (e : EntryOk m) : X24 m < 14384 := e.window

end NesMario.Room4EntryOnly
