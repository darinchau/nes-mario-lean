import NesMario.Proofs.Fetch

/-!
# CPU status preservation through the exact PPU/bus timing path

RMW instructions need the carry flag after the first bus write.  These
projection lemmas prove that all PPU and bus timing operations preserve `p`;
they do not compare or simplify whole `Nes` records.
-/

namespace NesMario

private theorem ite_p {p : Prop} [Decidable p] (a b : Nes) :
    (if p then a else b).p = (if p then a.p else b.p) := by split <;> rfl

namespace Ppu

private theorem incX_p (n : Nes) : (incX n).p = n.p := by simp [incX, ite_p]
private theorem incY_p (n : Nes) : (incY n).p = n.p := by simp [incY, ite_p]
private theorem resetX_p (n : Nes) : (resetX n).p = n.p := by simp [resetX, ite_p]
private theorem resetY_p (n : Nes) : (resetY n).p = n.p := by simp [resetY, ite_p]
private theorem loadBg_p (n : Nes) : (loadBg n).p = n.p := by
  simp [loadBg, incX_p, ite_p]
private theorem clearFg_p (n : Nes) : (clearFg n).p = n.p := by simp [clearFg, ite_p]
private theorem evalFg_p (n : Nes) : (evalFg n).p = n.p := by simp [evalFg, ite_p]
private theorem updFgOne_p (n : Nes) (i : Nat) : (updFgOne n i).p = n.p := by
  simp [updFgOne, ite_p]
private theorem updFg_p (n : Nes) : (updFg n).p = n.p := by
  have fold (l : List Nat) (s : Nes) : (l.foldl updFgOne s).p = s.p := by
    induction l generalizing s with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons, ih, updFgOne_p]
  simp [updFg, fold, ite_p]
private theorem loadFg_p (n : Nes) : (loadFg n).p = n.p := by
  simp [loadFg, ite_p]
private theorem blend_p (n : Nes) : (blend n).p = n.p := by simp [blend, ite_p]
private theorem decayStep_p (n : Nes) : (decayStep n).p = n.p := by simp [decayStep, ite_p]
private theorem tickCommon_p (n : Nes) : (tickCommon n).p = n.p := by simp [tickCommon, ite_p]
private theorem dotVisible_p (n : Nes) : (dotVisible n).p = n.p := by
  simp [dotVisible, ite_p, loadBg_p, incY_p, resetX_p, updFg_p, clearFg_p,
    evalFg_p, loadFg_p, blend_p]
private theorem dotPrerender_p (n : Nes) : (dotPrerender n).p = n.p := by
  simp [dotPrerender, ite_p, loadBg_p, incY_p, resetX_p, resetY_p,
    updFg_p, loadFg_p]

@[simp] theorem tick_p (n : Nes) : (tick n).p = n.p := by
  simp [tick, tickWrap, tickNoWrap, tickCommon_p, resetFg, decayStep_p, dotVisible_p,
    dotPrerender_p, ite_p]

@[simp] theorem regRead_p (n : Nes) (r : UInt16) : (regRead n r).1.p = n.p := by
  unfold regRead
  repeat' split
  all_goals first | rfl | simp [ite_p, incX_p, incY_p]

@[simp] theorem regWrite_p (n : Nes) (r : UInt16) (v : UInt8) :
    (regWrite n r v).p = n.p := by
  unfold regWrite
  split <;> simp [ite_p, vwrite, incX_p, incY_p]

end Ppu

@[simp] theorem writeCpu_p (n : Nes) (a : UInt16) (v : UInt8) :
    (writeCpu n a v).p = n.p := by
  unfold writeCpu
  split <;> simp_all [ite_p, Nes.setFault]

@[simp] theorem ppu3pre_p (n : Nes) : (ppu3pre n).p = n.p := by simp [ppu3pre]
@[simp] theorem poll_p (n : Nes) : (poll n).p = n.p := rfl
@[simp] theorem apuTick_p (n : Nes) : (apuTick n).p = n.p := rfl

@[simp] theorem rawWrite_p (n : Nes) (a : UInt16) (v : UInt8) :
    (rawWrite n a v).p = n.p := by simp [rawWrite]

end NesMario
