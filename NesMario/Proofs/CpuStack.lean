import NesMario.Proofs.Fetch
import NesMario.Proofs.CpuRam

/-!
# Stack-pointer preservation and bus read value projections

These projection lemmas track `s` (stack pointer), `ram`, and the exact bytes
returned by ROM/RAM bus reads without comparing or unfolding whole `Nes` records.
-/

namespace NesMario

private theorem ite_s {p : Prop} [Decidable p] (a b : Nes) :
    (if p then a else b).s = (if p then a.s else b.s) := by split <;> rfl

namespace Ppu

private theorem incX_s (n : Nes) : (incX n).s = n.s := by simp [incX, ite_s]
private theorem incY_s (n : Nes) : (incY n).s = n.s := by simp [incY, ite_s]
private theorem resetX_s (n : Nes) : (resetX n).s = n.s := by simp [resetX, ite_s]
private theorem resetY_s (n : Nes) : (resetY n).s = n.s := by simp [resetY, ite_s]
private theorem loadBg_s (n : Nes) : (loadBg n).s = n.s := by
  simp [loadBg, incX_s, ite_s]
private theorem clearFg_s (n : Nes) : (clearFg n).s = n.s := by simp [clearFg, ite_s]
private theorem evalFg_s (n : Nes) : (evalFg n).s = n.s := by simp [evalFg, ite_s]
private theorem updFgOne_s (n : Nes) (i : Nat) : (updFgOne n i).s = n.s := by
  simp [updFgOne, ite_s]
private theorem updFg_s (n : Nes) : (updFg n).s = n.s := by
  have fold (l : List Nat) (s : Nes) : (l.foldl updFgOne s).s = s.s := by
    induction l generalizing s with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons, ih, updFgOne_s]
  simp [updFg, fold, ite_s]
private theorem loadFg_s (n : Nes) : (loadFg n).s = n.s := by
  simp [loadFg, ite_s]
private theorem blend_s (n : Nes) : (blend n).s = n.s := by simp [blend, ite_s]
private theorem decayStep_s (n : Nes) : (decayStep n).s = n.s := by simp [decayStep, ite_s]
private theorem tickCommon_s (n : Nes) : (tickCommon n).s = n.s := by simp [tickCommon, ite_s]
private theorem dotVisible_s (n : Nes) : (dotVisible n).s = n.s := by
  simp [dotVisible, ite_s, loadBg_s, incY_s, resetX_s, updFg_s, clearFg_s,
    evalFg_s, loadFg_s, blend_s]
private theorem dotPrerender_s (n : Nes) : (dotPrerender n).s = n.s := by
  simp [dotPrerender, ite_s, loadBg_s, incY_s, resetX_s, resetY_s,
    updFg_s, loadFg_s]

@[simp] theorem tick_s (n : Nes) : (tick n).s = n.s := by
  simp [tick, tickWrap, tickNoWrap, tickCommon_s, resetFg, decayStep_s, dotVisible_s,
    dotPrerender_s, ite_s]

@[simp] theorem regRead_s (n : Nes) (r : UInt16) : (regRead n r).1.s = n.s := by
  unfold regRead
  repeat' split
  all_goals first | rfl | simp [ite_s, incX_s, incY_s]

@[simp] theorem regWrite_s (n : Nes) (r : UInt16) (v : UInt8) :
    (regWrite n r v).s = n.s := by
  unfold regWrite
  split <;> simp [ite_s, vwrite, incX_s, incY_s]

end Ppu

@[simp] theorem readCpu_s (n : Nes) (a : UInt16) : (readCpu n a).1.s = n.s := by
  unfold readCpu
  repeat' (first | rfl | exact Ppu.regRead_s .. | split)

@[simp] theorem writeCpu_s (n : Nes) (a : UInt16) (v : UInt8) :
    (writeCpu n a v).s = n.s := by
  unfold writeCpu
  split <;> simp_all [ite_s, Nes.setFault]

@[simp] theorem ppu3pre_s (n : Nes) : (ppu3pre n).s = n.s := by simp [ppu3pre]
@[simp] theorem poll_s (n : Nes) : (poll n).s = n.s := rfl
@[simp] theorem apuTick_s (n : Nes) : (apuTick n).s = n.s := rfl

@[simp] theorem rawRead_s (n : Nes) (a : UInt16) : (rawRead n a).1.s = n.s := by
  simp [rawRead]

@[simp] theorem rawWrite_s (n : Nes) (a : UInt16) (v : UInt8) :
    (rawWrite n a v).s = n.s := by simp [rawWrite]

@[simp] theorem rawDummy_s (n : Nes) : (rawDummy n).s = n.s := by simp [rawDummy]

private theorem dmaLoop_s (base : UInt16) (i fuel : Nat) (n : Nes) :
    (dmaLoop base i fuel n).s = n.s := by
  induction fuel generalizing i n with
  | zero => rfl
  | succ fuel ih => simp [dmaLoop, ih]

@[simp] theorem dma_s (n : Nes) : (dma n).s = n.s := by simp [dma, dmaLoop_s, ite_s]
@[simp] theorem busRead_s (n : Nes) (a : UInt16) : (busRead n a).1.s = n.s := by
  simp [busRead, ite_s]
@[simp] theorem dummyRead_s (n : Nes) : (dummyRead n).s = n.s := by simp [dummyRead, ite_s]

@[simp] theorem fetch_run_s (n : Nes) : (NesMario.fetch.run n).2.s = n.s := by
  change (busRead { n with pc := n.pc + 1 } n.pc).1.s = n.s
  rw [busRead_s]

@[simp] theorem fetch_run_ram (n : Nes) : (NesMario.fetch.run n).2.ram = n.ram := by
  change (busRead { n with pc := n.pc + 1 } n.pc).1.ram = n.ram
  rw [busRead_ram]

@[simp] theorem rd_run_s (n : Nes) (a : UInt16) : ((NesMario.rd a).run n).2.s = n.s := by
  change (busRead n a).1.s = n.s
  rw [busRead_s]

@[simp] theorem rd_run_ram (n : Nes) (a : UInt16) : ((NesMario.rd a).run n).2.ram = n.ram := by
  change (busRead n a).1.ram = n.ram
  rw [busRead_ram]

@[simp] theorem rdM_run_s (n : Nes) (a : UInt16) : ((NesMario.rdM a).run n).2.s = n.s := by
  change (busRead n a).1.s = n.s
  exact busRead_s n a

@[simp] theorem rdM_run_ram (n : Nes) (a : UInt16) : ((NesMario.rdM a).run n).2.ram = n.ram := by
  change (busRead n a).1.ram = n.ram
  exact busRead_ram n a

@[simp] theorem addr_imp_s (n : Nes) : ((NesMario.addr .imp).run n).2.s = n.s := by
  exact rdM_run_s n n.pc

@[simp] theorem addr_imp_ram (n : Nes) : ((NesMario.addr .imp).run n).2.ram = n.ram := by
  exact rdM_run_ram n n.pc

/-- State-monad computations whose resulting CPU RAM is unchanged. -/
def RamM {α : Type} (f : M α) : Prop := ∀ n : Nes, (f.run n).2.ram = n.ram

theorem RamM.pure {α : Type} (a : α) : RamM (Pure.pure a : M α) := fun _ => rfl
theorem RamM.get : RamM (MonadState.get : M Nes) := fun _ => rfl
theorem RamM.bind {α β : Type} {f : M α} {g : α → M β}
    (hf : RamM f) (hg : ∀ a, RamM (g a)) : RamM (f >>= g) := by
  intro n
  change ((g (f.run n).1).run (f.run n).2).2.ram = n.ram
  calc
    ((g (f.run n).1).run (f.run n).2).2.ram = (f.run n).2.ram := hg _ _
    _ = n.ram := hf n

theorem RamM.modify {f : Nes → Nes} (hf : ∀ n, (f n).ram = n.ram) : RamM (modify f) := hf

theorem rd_ramM (a : UInt16) : RamM (NesMario.rd a) := fun n => rd_run_ram n a
theorem fetch_ramM : RamM NesMario.fetch := fun n => fetch_run_ram n
theorem setTa_ramM (a : UInt16) : RamM (NesMario.setTa a) := RamM.modify fun _ => rfl
theorem setRm_ramM (v : UInt8) : RamM (NesMario.setRm v) := RamM.modify fun _ => rfl
theorem rdM_ramM (a : UInt16) : RamM (NesMario.rdM a) :=
  RamM.bind (rd_ramM a) (fun v => setRm_ramM v)

theorem addr_ind_ramM : RamM (NesMario.addr .ind) := by
  unfold NesMario.addr
  exact RamM.bind fetch_ramM (fun _ =>
    RamM.bind fetch_ramM (fun _ =>
      RamM.bind (rd_ramM _) (fun _ =>
        RamM.bind (rd_ramM _) (fun _ => setTa_ramM _))))

@[simp] theorem addr_ind_ram (n : Nes) : ((NesMario.addr .ind).run n).2.ram = n.ram :=
  addr_ind_ramM n

/-- Exact ROM value returned by a bus read at a PRG address (`≥ $8000`). -/
theorem busRead_rom (n : Nes) (a : UInt16) (ha : a ≥ 0x8000) :
    (busRead n a).2 = n.prg.get! (a - 0x8000).toNat := by
  unfold busRead
  split <;> simp only [rawRead_rom _ _ ha, dma_prg]

theorem rd_rom_val (n : Nes) (a : UInt16) (ha : a ≥ 0x8000) :
    ((NesMario.rd a).run n).1 = n.prg.get! (a - 0x8000).toNat := by
  change (busRead n a).2 = _
  exact busRead_rom n a ha

/-- Exact RAM byte returned by `readCpu` in the mirrored 2 KiB internal RAM space (`< $2000`). -/
theorem readCpu_ram_val (n : Nes) (a : UInt16) (ha : a < 0x2000) :
    (readCpu n a).2 = n.ram.get! (a &&& 0x7FF).toNat := by
  unfold readCpu
  simp only [ha, ↓reduceIte]

theorem rawRead_ram_val (n : Nes) (a : UInt16) (ha : a < 0x2000) :
    (rawRead n a).2 = n.ram.get! (a &&& 0x7FF).toNat := by
  change (readCpu (ppu3pre (apuTick n)) a).2 = _
  rw [readCpu_ram_val _ _ ha]
  simp [ppu3pre, apuTick, Ppu.tick_ram]

theorem busRead_ram_val (n : Nes) (a : UInt16) (ha : a < 0x2000) :
    (busRead n a).2 = n.ram.get! (a &&& 0x7FF).toNat := by
  unfold busRead
  split <;> simp only [rawRead_ram_val _ _ ha, dma_ram]

theorem rd_ram_val (n : Nes) (a : UInt16) (ha : a < 0x2000) :
    ((NesMario.rd a).run n).1 = n.ram.get! (a &&& 0x7FF).toNat := by
  change (busRead n a).2 = _
  exact busRead_ram_val n a ha

end NesMario
