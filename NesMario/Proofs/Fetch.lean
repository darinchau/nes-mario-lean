import NesMario.Proofs.CpuFields

/-!
Exact CPU fetch/ROM bridge.  These are deliberately projection lemmas: no proof
compares or simplifies the whole `Nes` record.
-/

namespace NesMario

private theorem ite_pc {p : Prop} [Decidable p] (a b : Nes) :
    (if p then a else b).pc = (if p then a.pc else b.pc) := by split <;> rfl
private theorem ite_prg {p : Prop} [Decidable p] (a b : Nes) :
    (if p then a else b).prg = (if p then a.prg else b.prg) := by split <;> rfl

namespace Ppu

private theorem incX_pc (n : Nes) : (incX n).pc = n.pc := by simp [incX, ite_pc]
private theorem incY_pc (n : Nes) : (incY n).pc = n.pc := by simp [incY, ite_pc]
private theorem resetX_pc (n : Nes) : (resetX n).pc = n.pc := by simp [resetX, ite_pc]
private theorem resetY_pc (n : Nes) : (resetY n).pc = n.pc := by simp [resetY, ite_pc]
private theorem loadBg_pc (n : Nes) : (loadBg n).pc = n.pc := by
  simp [loadBg, incX_pc, ite_pc]
private theorem clearFg_pc (n : Nes) : (clearFg n).pc = n.pc := by simp [clearFg, ite_pc]
private theorem evalFg_pc (n : Nes) : (evalFg n).pc = n.pc := by simp [evalFg, ite_pc]
private theorem updFgOne_pc (n : Nes) (i : Nat) : (updFgOne n i).pc = n.pc := by
  simp [updFgOne, ite_pc]
private theorem updFg_pc (n : Nes) : (updFg n).pc = n.pc := by
  have fold (l : List Nat) (s : Nes) : (l.foldl updFgOne s).pc = s.pc := by
    induction l generalizing s with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons, ih, updFgOne_pc]
  simp [updFg, fold, ite_pc]
private theorem loadFg_pc (n : Nes) : (loadFg n).pc = n.pc := by
  simp [loadFg, ite_pc]
private theorem blend_pc (n : Nes) : (blend n).pc = n.pc := by simp [blend, ite_pc]
private theorem decayStep_pc (n : Nes) : (decayStep n).pc = n.pc := by simp [decayStep, ite_pc]
private theorem tickCommon_pc (n : Nes) : (tickCommon n).pc = n.pc := by simp [tickCommon, ite_pc]
private theorem dotVisible_pc (n : Nes) : (dotVisible n).pc = n.pc := by
  simp [dotVisible, ite_pc, loadBg_pc, incY_pc, resetX_pc, updFg_pc, clearFg_pc,
    evalFg_pc, loadFg_pc, blend_pc]
private theorem dotPrerender_pc (n : Nes) : (dotPrerender n).pc = n.pc := by
  simp [dotPrerender, ite_pc, loadBg_pc, incY_pc, resetX_pc, resetY_pc,
    updFg_pc, loadFg_pc]

@[simp] theorem tick_pc (n : Nes) : (tick n).pc = n.pc := by
  simp [tick, tickWrap, tickNoWrap, tickCommon_pc, resetFg, decayStep_pc, dotVisible_pc,
    dotPrerender_pc, ite_pc]

@[simp] theorem regRead_pc (n : Nes) (r : UInt16) : (regRead n r).1.pc = n.pc := by
  unfold regRead
  repeat' split
  all_goals first | rfl | simp [ite_pc, incX_pc, incY_pc]

private theorem incX_prg (n : Nes) : (incX n).prg = n.prg := by simp [incX, ite_prg]
private theorem incY_prg (n : Nes) : (incY n).prg = n.prg := by simp [incY, ite_prg]
private theorem resetX_prg (n : Nes) : (resetX n).prg = n.prg := by simp [resetX, ite_prg]
private theorem resetY_prg (n : Nes) : (resetY n).prg = n.prg := by simp [resetY, ite_prg]
private theorem loadBg_prg (n : Nes) : (loadBg n).prg = n.prg := by
  simp [loadBg, incX_prg, ite_prg]
private theorem clearFg_prg (n : Nes) : (clearFg n).prg = n.prg := by simp [clearFg, ite_prg]
private theorem evalFg_prg (n : Nes) : (evalFg n).prg = n.prg := by simp [evalFg, ite_prg]
private theorem updFgOne_prg (n : Nes) (i : Nat) : (updFgOne n i).prg = n.prg := by
  simp [updFgOne, ite_prg]
private theorem updFg_prg (n : Nes) : (updFg n).prg = n.prg := by
  have fold (l : List Nat) (s : Nes) : (l.foldl updFgOne s).prg = s.prg := by
    induction l generalizing s with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons, ih, updFgOne_prg]
  simp [updFg, fold, ite_prg]
private theorem loadFg_prg (n : Nes) : (loadFg n).prg = n.prg := by
  simp [loadFg, ite_prg]
private theorem blend_prg (n : Nes) : (blend n).prg = n.prg := by simp [blend, ite_prg]
private theorem decayStep_prg (n : Nes) : (decayStep n).prg = n.prg := by
  simp [decayStep, ite_prg]
private theorem tickCommon_prg (n : Nes) : (tickCommon n).prg = n.prg := by
  simp [tickCommon, ite_prg]
private theorem dotVisible_prg (n : Nes) : (dotVisible n).prg = n.prg := by
  simp [dotVisible, ite_prg, loadBg_prg, incY_prg, resetX_prg, updFg_prg, clearFg_prg,
    evalFg_prg, loadFg_prg, blend_prg]
private theorem dotPrerender_prg (n : Nes) : (dotPrerender n).prg = n.prg := by
  simp [dotPrerender, ite_prg, loadBg_prg, incY_prg, resetX_prg, resetY_prg,
    updFg_prg, loadFg_prg]

@[simp] theorem tick_prg (n : Nes) : (tick n).prg = n.prg := by
  simp [tick, tickWrap, tickNoWrap, tickCommon_prg, resetFg, decayStep_prg, dotVisible_prg,
    dotPrerender_prg, ite_prg]

@[simp] theorem regRead_prg (n : Nes) (r : UInt16) : (regRead n r).1.prg = n.prg := by
  unfold regRead
  repeat' split
  all_goals first | rfl | simp [ite_prg, incX_prg, incY_prg]

@[simp] theorem regWrite_pc (n : Nes) (r : UInt16) (v : UInt8) :
    (regWrite n r v).pc = n.pc := by
  unfold regWrite
  split <;> simp [ite_pc, vwrite, incX_pc, incY_pc]

@[simp] theorem regWrite_prg (n : Nes) (r : UInt16) (v : UInt8) :
    (regWrite n r v).prg = n.prg := by
  unfold regWrite
  split <;> simp [ite_prg, vwrite, incX_prg, incY_prg]

end Ppu

@[simp] theorem readCpu_pc (n : Nes) (a : UInt16) : (readCpu n a).1.pc = n.pc := by
  unfold readCpu
  repeat' (first | rfl | exact Ppu.regRead_pc .. | split)

@[simp] theorem readCpu_prg (n : Nes) (a : UInt16) : (readCpu n a).1.prg = n.prg := by
  unfold readCpu
  repeat' (first | rfl | exact Ppu.regRead_prg .. | split)

@[simp] theorem ppu3pre_pc (n : Nes) : (ppu3pre n).pc = n.pc := by simp [ppu3pre]
@[simp] theorem poll_pc (n : Nes) : (poll n).pc = n.pc := rfl
@[simp] theorem apuTick_pc (n : Nes) : (apuTick n).pc = n.pc := rfl
@[simp] theorem ppu3pre_prg (n : Nes) : (ppu3pre n).prg = n.prg := by simp [ppu3pre]
@[simp] theorem poll_prg (n : Nes) : (poll n).prg = n.prg := rfl
@[simp] theorem apuTick_prg (n : Nes) : (apuTick n).prg = n.prg := rfl

@[simp] theorem rawRead_pc (n : Nes) (a : UInt16) : (rawRead n a).1.pc = n.pc := by
  simp [rawRead]
@[simp] theorem rawRead_prg (n : Nes) (a : UInt16) : (rawRead n a).1.prg = n.prg := by
  simp [rawRead]

@[simp] theorem writeCpu_pc (n : Nes) (a : UInt16) (v : UInt8) :
    (writeCpu n a v).pc = n.pc := by
  unfold writeCpu
  split <;> simp_all [ite_pc, Nes.setFault]
@[simp] theorem writeCpu_prg (n : Nes) (a : UInt16) (v : UInt8) :
    (writeCpu n a v).prg = n.prg := by
  unfold writeCpu
  split <;> simp_all [ite_prg, Nes.setFault]

@[simp] theorem rawWrite_pc (n : Nes) (a : UInt16) (v : UInt8) :
    (rawWrite n a v).pc = n.pc := by simp [rawWrite]
@[simp] theorem rawWrite_prg (n : Nes) (a : UInt16) (v : UInt8) :
    (rawWrite n a v).prg = n.prg := by simp [rawWrite]
@[simp] theorem rawDummy_pc (n : Nes) : (rawDummy n).pc = n.pc := by simp [rawDummy]
@[simp] theorem rawDummy_prg (n : Nes) : (rawDummy n).prg = n.prg := by simp [rawDummy]

private theorem dmaLoop_pc (base : UInt16) (i fuel : Nat) (n : Nes) :
    (dmaLoop base i fuel n).pc = n.pc := by
  induction fuel generalizing i n with
  | zero => rfl
  | succ fuel ih => simp [dmaLoop, ih]
private theorem dmaLoop_prg (base : UInt16) (i fuel : Nat) (n : Nes) :
    (dmaLoop base i fuel n).prg = n.prg := by
  induction fuel generalizing i n with
  | zero => rfl
  | succ fuel ih => simp [dmaLoop, ih]

@[simp] theorem dma_pc (n : Nes) : (dma n).pc = n.pc := by simp [dma, dmaLoop_pc, ite_pc]
@[simp] theorem dma_prg (n : Nes) : (dma n).prg = n.prg := by simp [dma, dmaLoop_prg, ite_prg]
@[simp] theorem busRead_pc (n : Nes) (a : UInt16) : (busRead n a).1.pc = n.pc := by
  simp [busRead, ite_pc]
@[simp] theorem busRead_prg (n : Nes) (a : UInt16) : (busRead n a).1.prg = n.prg := by
  simp [busRead, ite_prg]

/-- The ROM arm of `readCpu`; all earlier address tests are excluded by `ha`. -/
theorem readCpu_rom (n : Nes) (a : UInt16) (ha : a ≥ 0x8000) :
    (readCpu n a).2 = n.prg.get! (a - 0x8000).toNat := by
  unfold readCpu
  have ha' : 0x8000 ≤ a.toNat := by
    have h := UInt16.le_iff_toNat_le.mp ha
    simpa [UInt16.toNat_ofNat] using h
  have h1 : ¬a < 0x2000 := by
    rw [UInt16.lt_iff_toNat_lt]
    simp only [UInt16.toNat_ofNat]
    omega
  have h2 : ¬a < 0x4000 := by
    rw [UInt16.lt_iff_toNat_lt]
    simp only [UInt16.toNat_ofNat]
    omega
  simp only [h1, h2, ↓reduceIte]
  repeat' split
  all_goals simp_all

/-- `rawRead` returns the byte selected before its final PPU dot and NMI poll. -/
theorem rawRead_rom (n : Nes) (a : UInt16) (ha : a ≥ 0x8000) :
    (rawRead n a).2 = n.prg.get! (a - 0x8000).toNat := by
  change (readCpu (ppu3pre (apuTick n)) a).2 = _
  rw [readCpu_rom _ _ ha, ppu3pre_prg, apuTick_prg]

/-- Fetch itself does not set `ta`: both the bus read and any preceding DMA preserve it.
The old program counter is installed by the addressing mode's later `setTa`, not by `fetch`. -/
@[simp] theorem fetch_run_ta (n : Nes) : (NesMario.fetch.run n).2.ta = n.ta := by
  change (busRead { n with pc := n.pc + 1 } n.pc).1.ta = n.ta
  rw [busRead_ta]

/-- The post-fetch program counter is exactly the old counter plus one (modulo `UInt16`). -/
@[simp] theorem fetch_run_pc (n : Nes) : (NesMario.fetch.run n).2.pc = n.pc + 1 := by
  change (busRead { n with pc := n.pc + 1 } n.pc).1.pc = n.pc + 1
  rw [busRead_pc]

/-- Exact ROM fetch result.  This needs no `dmaPending` hypothesis: DMA preserves PRG ROM,
and the byte is selected by `readCpu` before the final PPU dot and NMI poll. -/
theorem fetch_run_rom_value (n : Nes) (hpc : n.pc ≥ 0x8000) :
    (NesMario.fetch.run n).1 = (rawRead n n.pc).2 := by
  rw [rawRead_rom n n.pc hpc]
  change (busRead { n with pc := n.pc + 1 } n.pc).2 = _
  unfold busRead
  split <;> simp only [rawRead_rom _ _ hpc, dma_prg]

/-- The same ROM fetch equation exposed directly as the embedded PRG byte. -/
theorem fetch_run_rom (n : Nes) (hpc : n.pc ≥ 0x8000) :
    (NesMario.fetch.run n).1 = n.prg.get! (n.pc - 0x8000).toNat := by
  rw [fetch_run_rom_value n hpc, rawRead_rom n n.pc hpc]

/-- Fetch also preserves PRG ROM, which lets this bridge compose across operands. -/
@[simp] theorem fetch_run_prg (n : Nes) : (NesMario.fetch.run n).2.prg = n.prg := by
  change (busRead { n with pc := n.pc + 1 } n.pc).1.prg = n.prg
  rw [busRead_prg]

/-- Reusable exact fetch bridge for instruction addresses in ROM. -/
theorem fetch_run_rom_bridge (n : Nes) (hpc : n.pc ≥ 0x8000) :
    (NesMario.fetch.run n).2.ta = n.ta ∧
      (NesMario.fetch.run n).2.pc = n.pc + 1 ∧
      (NesMario.fetch.run n).1 = (rawRead n n.pc).2 :=
  ⟨fetch_run_ta n, fetch_run_pc n, fetch_run_rom_value n hpc⟩

/-- The requested `ta = n.pc` conclusion is available precisely when `ta` already
held that address.  Without `hta`, the unconditional statement is false: `fetch` never writes `ta`. -/
theorem fetch_run_rom_bridge_ta (n : Nes) (hpc : n.pc ≥ 0x8000) (hta : n.ta = n.pc) :
    (NesMario.fetch.run n).2.ta = n.pc ∧
      (NesMario.fetch.run n).2.pc = n.pc + 1 ∧
      (NesMario.fetch.run n).1 = (rawRead n n.pc).2 := by
  exact ⟨by rw [fetch_run_ta, hta], fetch_run_pc n, fetch_run_rom_value n hpc⟩

end NesMario
