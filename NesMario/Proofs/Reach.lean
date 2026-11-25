import NesMario.Proofs.Stage1

/-!
# The frame map, and the hypothesis it needs

`NesMario/Frame.lean` defines

    GameState.next rom pad g = (concretize rom g) >>= fun m => .ok (abs (step pad m))

i.e. the abstract machine runs the full cycle-exact emulator from a *scratch* machine built out of
the 77 fields of `g`.  The frame map is therefore exact — `GameState.next rom pad (abs n)` *is*
`abs` of the emulator's own step — as soon as the scratch machine agrees with `n` on the seven
fields `abs` forgets, *up to the two junk fields* `cyc`/`fault`, and the step ignores those.

* `next_correct_of_concretize` — exactness holds unconditionally once `concretize` returns `n`:
  this is definitional, no hypothesis about the machine at all.
* `next_correct_reachable` — the same statement from the frame-boundary predicate of
  `NesMario/Proofs/Stage1.lean` plus `CongF (step pad)`.  This is the non-vacuous form: the residue
  is `frameBoundary` (`prg`/`chr`/`pad1`/`frozen`/`frameReady` at the ROM's values) and the
  non-interference of `cyc`/`fault` (`CongF`, not the stronger `Junky`, which `apuTick`/`setFault`
  violate — `notes/45-abs-commutation-proof.md` §8.6), not "the machine is its own concretisation".
* `next_eq_of_concretize` — the converse direction of the definition, for completeness.

The earlier formulation (`SelfConcretised rom n : concretize rom (abs n) = .ok n`) is *vacuous on
reachable states*: `concretize` takes `cyc` from `Nes.ofINes` (`0`), while every state after the
first CPU tick has `cyc > 0` — `Nes.step` never resets it and `abs` does not carry it, so
`concretize_abs_eq_iff` (`NesMario/Proofs/Stage1.lean`) cannot hold.  That is why stage 1 is stated
with `Nes.setJunk`, which is exactly the freedom two frame-boundary states always have.

What remains (stage 2, `notes/45-abs-commutation-proof.md` §4): `frameBoundary` is preserved by
`step`, and `CongF (step pad)` needs the CPU/bus/APU assembly around the already-proved primitives
(`NesMario/Proofs/StepCong.lean` and `NesMario/Proofs/StepCongPpu.lean`: the PPU dot body is closed,
so the residue is `CongF` for `apuTick`/`setFault` and the `stepAux` fuel loop).
-/
namespace NesMario

/-- **Frame map, exact form.**  If the concrete realiser of `abs n` is `n` itself then the abstract
frame map computes `abs` of the emulator's step.  Purely definitional. -/
theorem next_correct_of_concretize (rom : ByteArray) (pad : UInt8) (n : Nes)
    (h : concretize rom (abs n) = .ok n) :
    GameState.next rom pad (abs n) = .ok (abs (step pad n)) := by
  unfold GameState.next
  rw [h]
  rfl

/-- **Frame map, reachable form.**  A frame boundary plus non-interference of the junk fields gives
exactness.  (This is `next_eq_abs_step`, restated as the stage-3 interface.) -/
theorem next_correct_reachable (rom : ByteArray) (pad : UInt8) (n : Nes)
    (h : frameBoundary rom n) (hcong : CongF (step pad)) :
    GameState.next rom pad (abs n) = .ok (abs (step pad n)) := by
  obtain ⟨base, hb, hprg, hchr, hpad1, hfrozen, hfr⟩ := h
  exact next_eq_abs_step rom base n pad hb hprg hchr hpad1 hfrozen hfr hcong

/-- Parameterised by the ROM's own initial state rather than by a `frameBoundary` proof, for callers
that already hold `Nes.ofINes rom = .ok base`. -/
theorem next_correct_of_boundary (rom : ByteArray) (base n : Nes) (pad : UInt8)
    (hb : Nes.ofINes rom = .ok base)
    (hprg : n.prg = base.prg) (hchr : n.chr = base.chr)
    (hpad1 : n.pad1 = base.pad1) (hfrozen : n.frozen = base.frozen)
    (hfr : n.frameReady = base.frameReady) (hcong : CongF (step pad)) :
    GameState.next rom pad (abs n) = .ok (abs (step pad n)) :=
  next_eq_abs_step rom base n pad hb hprg hchr hpad1 hfrozen hfr hcong

/-- The converse direction of the definition, for completeness: `next` really does run the full
emulator from the concretised state. -/
theorem next_eq_of_concretize (rom : ByteArray) (pad : UInt8) (n : Nes) (m : Nes)
    (h : concretize rom (abs n) = .ok m) :
    GameState.next rom pad (abs n) = .ok (abs (step pad m)) := by
  unfold GameState.next
  rw [h]
  rfl

end NesMario
