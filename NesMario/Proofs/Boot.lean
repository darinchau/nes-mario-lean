import NesMario.Nes
import NesMario.Proofs.Fetch

set_option maxHeartbeats 400000

/-!
# Exact boot and reset projections

These lemmas expose the reset-vector semantics without reducing a complete frame.
`boot` remains the hard-console recipe `power`, one zero-input `step`, then `reset`.
-/

namespace NesMario

@[simp] private theorem pureId_boot {α : Type} (x : α) : (pure x : Id α) = x := rfl
@[simp] private theorem bindId_boot {α β : Type} (a : Id α) (f : α → Id β) : (a >>= f) = f a := rfl
@[simp] private theorem mapId_boot {α β : Type} (f : α → β) (a : Id α) : (f <$> a) = f a := rfl

@[simp] theorem dummyRead_pc (n : Nes) : (dummyRead n).pc = n.pc := by
  unfold dummyRead
  split <;> simp

@[simp] theorem dummyRead_prg (n : Nes) : (dummyRead n).prg = n.prg := by
  unfold dummyRead
  split <;> simp

private theorem fold_dummy_pc (l : List Nat) (n : Nes) :
    (l.foldl (fun s _ => dummyRead s) n).pc = n.pc := by
  induction l generalizing n with
  | nil => rfl
  | cons _ l ih => simp only [List.foldl_cons, ih, dummyRead_pc]

private theorem fold_dummy_prg (l : List Nat) (n : Nes) :
    (l.foldl (fun s _ => dummyRead s) n).prg = n.prg := by
  induction l generalizing n with
  | nil => rfl
  | cons _ l ih => simp only [List.foldl_cons, ih, dummyRead_prg]

@[simp] theorem dummies_pc (n : Nes) (k : Nat) : (dummies n k).pc = n.pc := by
  exact fold_dummy_pc (List.range k) n

@[simp] theorem dummies_prg (n : Nes) (k : Nat) : (dummies n k).prg = n.prg := by
  exact fold_dummy_prg (List.range k) n

@[simp] theorem reset_pc (n : Nes) : (NesMario.reset n).pc = vecAt n 0xFFFC := by
  simp [NesMario.reset]

@[simp] theorem reset_prg (n : Nes) : (NesMario.reset n).prg = n.prg := by
  simp [NesMario.reset]

/-- Power-on loads the reset vector from the successfully parsed machine. -/
theorem power_pc_ofINes {rom : ByteArray} {base : Nes}
    (h : Nes.ofINes rom = .ok base) :
    (NesMario.power rom).map (fun n => n.pc) = .ok (vecAt base 0xFFFC) := by
  let n0 : Nes := { base with s := 0xFD, p := 0x04, pc := vecAt base 0xFFFC, dx := 0xFF00, dy := 0xFF00, vblank := true, overflow := true }
  have hs : NesMario.power rom = .ok (dummies n0 8) := by
    unfold NesMario.power
    rw [h]
    rfl
  calc
    (NesMario.power rom).map (fun n => n.pc) =
        (Except.ok (dummies n0 8) : Except String Nes).map (fun n => n.pc) := by rw [hs]
    _ = .ok ((dummies n0 8).pc) := rfl
    _ = .ok (vecAt base 0xFFFC) := by
      apply congrArg (fun x : UInt16 => (Except.ok x : Except String UInt16))
      rw [dummies_pc]

/-- Reset in the boot recipe reloads the vector after the one zero-input frame. -/
theorem boot_pc_of_power {rom : ByteArray} {base : Nes}
    (h : NesMario.power rom = .ok base) :
    (NesMario.boot rom).map (fun n => n.pc) =
      .ok (vecAt (NesMario.step 0 base) 0xFFFC) := by
  have hs : NesMario.boot rom = .ok (NesMario.reset (NesMario.step 0 base)) := by
    unfold NesMario.boot
    rw [h]
    rfl
  rw [hs]
  exact congrArg (fun x : UInt16 => (Except.ok x : Except String UInt16))
    (reset_pc _)

end NesMario
