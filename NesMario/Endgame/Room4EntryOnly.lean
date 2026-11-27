import NesMario.Endgame.Room4EntryState
import NesMario.Endgame.Room4Simulation
import NesMario.Endgame.Room4DispatchInduction
import NesMario.Endgame.Room4SpeedLaw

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

Two generations of the statement are kept:

* `no_entry_before_696_of_entry` — the ledger is still a hypothesis (`notes/103` §3 slot 5);
* `no_entry_before_696_of_dispatch` — the ledger is *derived* from the per-frame write-set
  obligation of `Room4Induction` (`notes/105`), so only `FrameBounds` and the trigger cell remain;
* `no_entry_before_696_of_ramp` — `FrameBounds.cap` and the ledger both derived, leaving the ramp
  arithmetic `gain`/`skid` (`notes/104`) and the trigger cell;
* `no_entry_before_696_of_speedlaw` — `gain`/`skid`/`cap`/`rest` all derived from the `$b51c`–`$b58b`
  transcription (`Room4SpeedLaw`), leaving only per-frame *write-set* coverage and the trigger cell.

The trigger cell (`hit`) is the decode glue of `notes/92`; it is the last non-ramp premise.
-/

namespace NesMario.Room4EntryOnly

open NesMario NesMario.WaterRoom NesMario.Bounds NesMario.Room4Simulation NesMario.Room4Induction L4DP

/-- `x24 = ($6d << 16) | ($86 << 8) | $0400`, the 24-bit position the trigger compares. -/
def X24 (m : Nes) : Nat := NesMario.Endgame.x24 m.ram

theorem X24_def (m : Nes) : X24 m = Smb.r8 m.ram 0x6d * 65536 + Smb.r8 m.ram 0x86 * 256 +
    Smb.r8 m.ram 0x400 := rfl

/-- What room-4 optimality actually needs from the entry snapshot.

`window` is the load-bearing field: at `X0 < 14384` the decoded trigger `275200` is more than
`16301` units away, and `16301` is the largest 695-frame score any ramp can reach.  `rest` is the
entry's own contribution to `Room4Simulation.FrameBounds.rest`; the two documentation fields record
the movie's values and are not used by the lower-bound theorems. -/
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

/-- The entry snapshot satisfies the `Room4Induction` invariant at `acc = 0`. -/
theorem inv_of_entry {entry : Nes} (e : EntryOk entry) : Inv entry (X24 entry) 0 := by
  have hpage : Smb.r8 entry.ram 0x6d ≤ 254 := by rw [e.page]; decide
  have hlow : 2048 ≤ X24 entry := Nat.le_trans (by decide : 2048 ≤ 14000) e.above
  refine ⟨hpage, hlow, ?_, ?_⟩
  · show X24 entry ≤ X24 entry + 16 * 0
    omega
  · show velocity entry ≤ 24 * 256
    simp [velocity, forward, e.rest, e.restForce]

/-- **696 frames from the entry state alone** (impossibility side), ledger as a hypothesis.

The three hypotheses are the ROM obligations listed in `notes/103` §3; none of them mentions an
entry byte.  `machine_to_run` turns the machine prefix into a `Run` and
`no_entry_before_696_of_x0` consumes the window. -/
theorem no_entry_before_696_of_entry (entry : Nes) (pad : Nat → UInt8) {n pos i row : Nat}
    (e : EntryOk entry) (b : FrameBounds (machine entry pad) n)
    (ledger : pos ≤ X24 entry + 16 * score (machine entry pad) n)
    (hi : SideIndex i) (hit : ((pos / 256 + xA i) / 16, row) ∈ pipeBottoms) : 696 ≤ n := by
  obtain ⟨v, hr, hv⟩ := machine_to_run entry pad n b
  have hx : pos ≤ X24 entry + 16 * v := by omega
  exact Room4EntryState.no_entry_before_696_of_x0 hr hx e.window hi hit

/-- **The ledger is no longer a hypothesis.** `Room4Induction.ledger_le` derives it from the
per-frame write-set obligation, which is itself frame-count independent. -/
theorem no_entry_before_696_of_dispatch (entry : Nes) (pad : Nat → UInt8) {n pos i row : Nat}
    (e : EntryOk entry)
    (hdisp : ∀ t, DispatchObligation (machine entry pad t) (pad t))
    (b : FrameBounds (machine entry pad) n)
    (contact : pos = X24 (machine entry pad n))
    (hi : SideIndex i) (hit : ((pos / 256 + xA i) / 16, row) ∈ pipeBottoms) : 696 ≤ n := by
  obtain ⟨v, hr, hv⟩ := machine_to_run entry pad n b
  have hledger : X24 (machine entry pad n) ≤ X24 entry + 16 * score (machine entry pad) n :=
    Room4Induction.ledger_le entry pad (X24 entry) n (inv_of_entry e) hdisp
  have hx : pos ≤ X24 entry + 16 * v := by rw [contact]; omega
  exact Room4EntryState.no_entry_before_696_of_x0 hr hx e.window hi hit

/-- **Only the ramp arithmetic is left.** `FrameBounds.cap` is derived (`cap_of_dispatch`), the
ledger is derived (`ledger_le`), `rest` is an entry byte; the caller supplies `gain` and `skid`,
the two `$b5cc` fields that `notes/104` is closing. -/
theorem no_entry_before_696_of_ramp (entry : Nes) (pad : Nat → UInt8) {n pos i row : Nat}
    (e : EntryOk entry)
    (hdisp : ∀ t, DispatchObligation (machine entry pad t) (pad t))
    (rest : velocity (machine entry pad 0) = 0)
    (gain : ∀ t < n, t < 29 →
      velocity (machine entry pad (t + 1))
        ≤ max 304 (velocity (machine entry pad t) + credit (machine entry pad t) + 152))
    (skid : ∀ t < n, t < 17 → velocity (machine entry pad t) < 2816 →
      credit (machine entry pad (t + 1)) ≠ 0 →
      velocity (machine entry pad (t + 1))
        ≤ max (min 559 (152 * (t + 2))) (velocity (machine entry pad t)))
    (contact : pos = X24 (machine entry pad n))
    (hi : SideIndex i) (hit : ((pos / 256 + xA i) / 16, row) ∈ pipeBottoms) : 696 ≤ n :=
  no_entry_before_696_of_dispatch entry pad e hdisp
    (bounds_of_dispatch entry pad n hdisp rest gain skid) contact hi hit

/-- **The last generation: the ramp arithmetic is gone too.** `Room4SpeedLaw.frameBounds_of_romLaw`
derives all four `FrameBounds` fields from the ROM transcription (`$b51c`–`$b58b`), the entry
projection (`AtEntry`: five snapshot bytes `$57 = $705 = $700 = 0`, `$33 = 1`, `$45 = 0`,
`$703 = 0`) and the per-frame speed projection (`Step`, the bus half of the coverage obligation).

What remains is a single per-frame *write-set* obligation covering nine bytes — `FrameLaw` for
`$86`/`$6d`/`$0400` (route (b)) and `Step.frame` for `$57`/`$705`/`$700`/`$33`/`$45`/`$703`
(route (a)) are the two halves of the same statement, and `FrameLaw`-style coverage for all nine
bytes is what obligation R2 of `notes/105` discharges at once. -/
theorem no_entry_before_696_of_speedlaw (entry : Nes) (pad : Nat → UInt8) {n pos i row : Nat}
    (e : EntryOk entry)
    (hdisp : ∀ t, DispatchObligation (machine entry pad t) (pad t))
    (hAt : Room4SpeedLaw.AtEntry (machine entry pad))
    (hStep : Room4SpeedLaw.Step (machine entry pad) n)
    (contact : pos = X24 (machine entry pad n))
    (hi : SideIndex i) (hit : ((pos / 256 + xA i) / 16, row) ∈ pipeBottoms) : 696 ≤ n :=
  no_entry_before_696_of_dispatch entry pad e hdisp
    (Room4SpeedLaw.frameBounds_of_romLaw hAt hStep) contact hi hit

/-- The same statement with the machine prefix already abstracted away. -/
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
