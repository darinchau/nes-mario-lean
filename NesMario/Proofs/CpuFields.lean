import NesMario.Proofs.CpuRam

/-! Preservation of CPU addressing fields by PPU and bus timing.
These are projection lemmas only; they do not constrain which instructions are reached. -/

namespace NesMario

private theorem ite_ta {p : Prop} [Decidable p] (a b : Nes) :
    (if p then a else b).ta = (if p then a.ta else b.ta) := by split <;> rfl

namespace Ppu

private theorem incX_ta (n : Nes) : (incX n).ta = n.ta := by simp [incX, ite_ta]
private theorem incY_ta (n : Nes) : (incY n).ta = n.ta := by simp [incY, ite_ta]
private theorem resetX_ta (n : Nes) : (resetX n).ta = n.ta := by simp [resetX, ite_ta]
private theorem resetY_ta (n : Nes) : (resetY n).ta = n.ta := by simp [resetY, ite_ta]
private theorem loadBg_ta (n : Nes) : (loadBg n).ta = n.ta := by simp [loadBg, incX_ta, ite_ta]
private theorem clearFg_ta (n : Nes) : (clearFg n).ta = n.ta := by simp [clearFg, ite_ta]
private theorem evalFg_ta (n : Nes) : (evalFg n).ta = n.ta := by simp [evalFg, ite_ta]
private theorem updFgOne_ta (n : Nes) (i : Nat) : (updFgOne n i).ta = n.ta := by
  simp [updFgOne, ite_ta]
private theorem updFg_ta (n : Nes) : (updFg n).ta = n.ta := by
  have fold (l : List Nat) (s : Nes) : (l.foldl updFgOne s).ta = s.ta := by
    induction l generalizing s with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons, ih, updFgOne_ta]
  simp [updFg, fold, ite_ta]
private theorem loadFg_ta (n : Nes) : (loadFg n).ta = n.ta := by simp [loadFg, incX_ta, ite_ta]
private theorem blend_ta (n : Nes) : (blend n).ta = n.ta := by simp [blend, ite_ta]
private theorem decayStep_ta (n : Nes) : (decayStep n).ta = n.ta := by simp [decayStep, ite_ta]
private theorem tickCommon_ta (n : Nes) : (tickCommon n).ta = n.ta := by simp [tickCommon, ite_ta]
private theorem dotVisible_ta (n : Nes) : (dotVisible n).ta = n.ta := by
  simp [dotVisible, ite_ta, loadBg_ta, incX_ta, incY_ta, resetX_ta, updFg_ta, clearFg_ta,
    evalFg_ta, loadFg_ta, blend_ta]
private theorem dotPrerender_ta (n : Nes) : (dotPrerender n).ta = n.ta := by
  simp [dotPrerender, ite_ta, loadBg_ta, incX_ta, incY_ta, resetX_ta, resetY_ta,
    updFg_ta, loadFg_ta]

@[simp] theorem tick_ta (n : Nes) : (tick n).ta = n.ta := by
  simp [tick, tickWrap, tickNoWrap, tickCommon_ta, resetFg, decayStep_ta, dotVisible_ta,
    dotPrerender_ta, ite_ta]

@[simp] theorem regRead_ta (n : Nes) (r : UInt16) : (regRead n r).1.ta = n.ta := by
  unfold regRead
  repeat' split
  all_goals first | rfl | simp [ite_ta, incX_ta, incY_ta]

@[simp] theorem regWrite_ta (n : Nes) (r : UInt16) (v : UInt8) :
    (regWrite n r v).ta = n.ta := by
  unfold regWrite
  split <;> simp [ite_ta, vwrite, incX_ta, incY_ta]

end Ppu

@[simp] theorem readCpu_ta (n : Nes) (a : UInt16) : (readCpu n a).1.ta = n.ta := by
  unfold readCpu
  repeat' (first | rfl | exact Ppu.regRead_ta .. | split)

@[simp] theorem writeCpu_ta (n : Nes) (a : UInt16) (v : UInt8) :
    (writeCpu n a v).ta = n.ta := by
  unfold writeCpu
  split <;> simp_all [ite_ta, Nes.setFault]

@[simp] theorem ppu3pre_ta (n : Nes) : (ppu3pre n).ta = n.ta := by simp [ppu3pre]
@[simp] theorem poll_ta (n : Nes) : (poll n).ta = n.ta := rfl
@[simp] theorem apuTick_ta (n : Nes) : (apuTick n).ta = n.ta := rfl

@[simp] theorem rawRead_ta (n : Nes) (a : UInt16) : (rawRead n a).1.ta = n.ta := by
  simp [rawRead]

@[simp] theorem rawWrite_ta (n : Nes) (a : UInt16) (v : UInt8) :
    (rawWrite n a v).ta = n.ta := by simp [rawWrite]

@[simp] theorem rawDummy_ta (n : Nes) : (rawDummy n).ta = n.ta := by simp [rawDummy]

private theorem dmaLoop_ta (base : UInt16) (i fuel : Nat) (n : Nes) :
    (dmaLoop base i fuel n).ta = n.ta := by
  induction fuel generalizing i n with
  | zero => rfl
  | succ fuel ih => simp [dmaLoop, ih]

@[simp] theorem dma_ta (n : Nes) : (dma n).ta = n.ta := by simp [dma, dmaLoop_ta, ite_ta]
@[simp] theorem busRead_ta (n : Nes) (a : UInt16) : (busRead n a).1.ta = n.ta := by
  simp [busRead, ite_ta]
@[simp] theorem dummyRead_ta (n : Nes) : (dummyRead n).ta = n.ta := by simp [dummyRead, ite_ta]

end NesMario
