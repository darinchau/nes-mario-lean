import NesMario.Cpu

/-! RAM frame rules for the cycle-exact bus. In particular, sprite DMA and PPU dots do
not change CPU RAM: a write can affect a tracked byte only at its effective RAM address.
These are bus rules, not claims about the set of instructions reached by any movie. -/

namespace NesMario

private theorem ite_ram {p : Prop} [Decidable p] (a b : Nes) :
    (if p then a else b).ram = (if p then a.ram else b.ram) := by split <;> rfl

namespace Ppu

private theorem incX_ram (n : Nes) : (incX n).ram = n.ram := by simp [incX, ite_ram]
private theorem incY_ram (n : Nes) : (incY n).ram = n.ram := by simp [incY, ite_ram]
private theorem resetX_ram (n : Nes) : (resetX n).ram = n.ram := by simp [resetX, ite_ram]
private theorem resetY_ram (n : Nes) : (resetY n).ram = n.ram := by simp [resetY, ite_ram]
private theorem loadBg_ram (n : Nes) : (loadBg n).ram = n.ram := by
  simp [loadBg, incX_ram, ite_ram]
private theorem clearFg_ram (n : Nes) : (clearFg n).ram = n.ram := by
  simp [clearFg, ite_ram]
private theorem evalFg_ram (n : Nes) : (evalFg n).ram = n.ram := by
  simp [evalFg, ite_ram]
private theorem loadFg_ram (n : Nes) : (loadFg n).ram = n.ram := by
  simp [loadFg, ite_ram]
private theorem updFgOne_ram (n : Nes) (i : Nat) : (updFgOne n i).ram = n.ram := by
  simp [updFgOne, ite_ram]
private theorem updFg_ram (n : Nes) : (updFg n).ram = n.ram := by
  have fold (l : List Nat) (s : Nes) : (l.foldl updFgOne s).ram = s.ram := by
    induction l generalizing s with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons, ih, updFgOne_ram]
  simp [updFg, fold, ite_ram]
private theorem blend_ram (n : Nes) : (blend n).ram = n.ram := by
  simp [blend, ite_ram]
private theorem decayStep_ram (n : Nes) : (decayStep n).ram = n.ram := by
  simp [decayStep, ite_ram]
private theorem tickCommon_ram (n : Nes) : (tickCommon n).ram = n.ram := by
  simp [tickCommon, ite_ram]
private theorem dotVisible_ram (n : Nes) : (dotVisible n).ram = n.ram := by
  simp [dotVisible, ite_ram, loadBg_ram, incY_ram, resetX_ram, updFg_ram, clearFg_ram,
    evalFg_ram, loadFg_ram, blend_ram]
private theorem dotPrerender_ram (n : Nes) : (dotPrerender n).ram = n.ram := by
  simp [dotPrerender, ite_ram, loadBg_ram, incY_ram, resetX_ram, resetY_ram, updFg_ram, loadFg_ram]

@[simp] theorem tick_ram (n : Nes) : (tick n).ram = n.ram := by
  simp [tick, tickWrap, tickNoWrap, tickCommon_ram, resetFg, decayStep_ram, dotVisible_ram,
    dotPrerender_ram, ite_ram]

@[simp] theorem regRead_ram (n : Nes) (r : UInt16) : (regRead n r).1.ram = n.ram := by
  unfold regRead
  repeat' split
  all_goals first | rfl | simp [ite_ram, incX_ram, incY_ram]

@[simp] theorem regWrite_ram (n : Nes) (r : UInt16) (v : UInt8) :
    (regWrite n r v).ram = n.ram := by
  unfold regWrite
  split <;> simp [ite_ram, vwrite, incX_ram, incY_ram]

end Ppu

@[simp] theorem readCpu_ram (n : Nes) (a : UInt16) : (readCpu n a).1.ram = n.ram := by
  unfold readCpu
  repeat' (first | rfl | exact Ppu.regRead_ram .. | split)

/-- Internal RAM is mirrored every `$0800`; other bus regions leave it unchanged. -/
@[simp] theorem writeCpu_ram (n : Nes) (a : UInt16) (v : UInt8) :
    (writeCpu n a v).ram =
      if a < 0x2000 then n.ram.set! (a &&& 0x7FF).toNat v else n.ram := by
  unfold writeCpu
  split <;> simp_all [ite_ram, Nes.setFault]

@[simp] theorem rawRead_ram (n : Nes) (a : UInt16) : (rawRead n a).1.ram = n.ram := by
  simp [rawRead, ppu3pre, poll, apuTick, readCpu_ram]

@[simp] theorem rawWrite_ram (n : Nes) (a : UInt16) (v : UInt8) :
    (rawWrite n a v).ram =
      if a < 0x2000 then n.ram.set! (a &&& 0x7FF).toNat v else n.ram := by
  simp [rawWrite, ppu3pre, poll, apuTick]

@[simp] theorem rawDummy_ram (n : Nes) : (rawDummy n).ram = n.ram := by
  simp [rawDummy, ppu3pre, poll, apuTick]

private theorem dmaLoop_ram (base : UInt16) (i fuel : Nat) (n : Nes) :
    (dmaLoop base i fuel n).ram = n.ram := by
  induction fuel generalizing i n with
  | zero => rfl
  | succ fuel ih => simp [dmaLoop, ih]

@[simp] theorem dma_ram (n : Nes) : (dma n).ram = n.ram := by
  simp [dma, dmaLoop_ram, ite_ram]

@[simp] theorem busRead_ram (n : Nes) (a : UInt16) : (busRead n a).1.ram = n.ram := by
  simp [busRead, ite_ram]

@[simp] theorem dummyRead_ram (n : Nes) : (dummyRead n).ram = n.ram := by
  simp [dummyRead, ite_ram]

end NesMario
