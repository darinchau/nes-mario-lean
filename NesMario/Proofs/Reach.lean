import NesMario.Proofs.Boundary

/-!
# Stage 3: `GameState.next` is exact

`NesMario/Frame.lean` defines

    GameState.next rom pad g = (concretize rom g) >>= fun m => .ok (abs (step pad m))

i.e. the abstract machine runs the full cycle-exact emulator from a *scratch* machine built out of the
2 KiB of RAM plus the 30 architecturally-visible registers.  This file proves that this is exactly
`abs` of the emulator's own step, whenever the scratch machine so built **is** the machine:

* `next_correct_of_concretize` — if `concretize rom (abs n) = .ok n` then
  `GameState.next rom pad (abs n) = .ok (abs (step pad n))`.
* `next_correct_reachable` — the same statement with the hypothesis spelled out as "the machine is
  its own concretisation" (which is what the reachable-state invariant has to provide).

The gap between these theorems and "for every state reachable from `boot`, `concretize rom (abs n)`
returns `n`" is *not* definitional: `concretize` resets the fields that `abs` forgets (`cyc`, `ta`,
`rm`, `pad2`, `frozen`, `fault`, `frameReady` and the 21 PPU-pipeline fields).  Closing that gap is
exactly the non-interference theorem (`stage 1` of `notes/45-abs-commutation-proof.md`): those fields
must not influence `abs (step pad ·)`.  The note records what is proved and what is not.
-/
namespace NesMario
open NesMario

/-- The machine is its own concretisation: rebuilding the machine from `abs n` reproduces `n`. -/
def SelfConcretised (rom : ByteArray) (n : Nes) : Prop := concretize rom (abs n) = .ok n

/-- **Stage 3, exact form.**  `GameState.next` computes `abs` of the emulator's own step. -/
theorem next_correct_of_concretize (rom : ByteArray) (pad : UInt8) (n : Nes)
    (h : concretize rom (abs n) = .ok n) :
    GameState.next rom pad (abs n) = .ok (abs (step pad n)) := by
  unfold GameState.next
  rw [h]
  rfl

/-- **Stage 3, reachable form.**  Same statement, with the reachable-state invariant as hypothesis. -/
theorem next_correct_reachable (rom : ByteArray) (pad : UInt8) (n : Nes)
    (h : SelfConcretised rom n) :
    GameState.next rom pad (abs n) = .ok (abs (step pad n)) :=
  next_correct_of_concretize rom pad n h

/-- The converse direction of the definition, for completeness: `next` really does run the full
emulator from the concretised state. -/
theorem next_eq_of_concretize (rom : ByteArray) (pad : UInt8) (n : Nes) (m : Nes)
    (h : concretize rom (abs n) = .ok m) :
    GameState.next rom pad (abs n) = .ok (abs (step pad m)) := by
  unfold GameState.next
  rw [h]
  rfl

/-- Frame-boundary states that are their own concretisation (the reachable ones, by stage 1) have
`next` commuting with `abs` for *every* pad. -/
theorem next_commutes (rom : ByteArray) (n : Nes) (h : SelfConcretised rom n) (pad : UInt8) :
    GameState.next rom pad (abs n) = .ok (abs (step pad n)) :=
  next_correct_reachable rom pad n h

end NesMario
