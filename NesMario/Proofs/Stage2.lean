import NesMario.Proofs.Reach
import NesMario.Proofs.Boundary
import NesMario.Proofs.Prg
import NesMario.Proofs.BootSmb
import NesMario.Proofs.StackStepClosure

/-!
# Stage 2: `frameBoundary` preservation across `step` and multi-frame runs

`NesMario/Proofs/Reach.lean` proves that `GameState.next rom pad (abs n) = .ok (abs (step pad n))`
whenever `frameBoundary rom n` holds, i.e. there exists `base` with `Nes.ofINes rom = .ok base` and

* `n.prg = base.prg`
* `n.chr = base.chr`
* `n.frozen = base.frozen` (`false`)
* `n.frameReady = base.frameReady` (`false`)

This module closes Stage 2 by proving:

1. **CHR-ROM preservation (`step_chr`)**: the exact twin of `Prg.lean`'s `step_prg`, proving that
   no PPU tick, bus access, DMA transfer, CPU opcode, interrupt, or frame loop ever writes `chr`.
2. **Loop fault-freedom and latch clearing (`stepAux_of_haltsReady`)**: if `StackClosureInv` holds
   at entry and the tick sequence reaches `frameReady = true` within `fuel` ticks with
   `ReducedStepSide` on every pre-boundary tick (`HaltsReady fuel s`), then `StackClosureInv` holds
   at every tick (hence `frozen = false`, ruling out faults/JAM/unmodeled IRQ/DMC), the loop exits
   via the `frameReady` arm which clears `frameReady := false`, and both `prg` and `chr` are
   unchanged.
3. **Single-frame and multi-frame abstraction exactness**: `step_preserves_frameBoundary` and
   `runFrames_next_exact` connect directly to `Reach.next_correct_reachable`, proving that
   `GameState.next` agrees with `abs ∘ step` on every frame of an arbitrary multi-frame pad stream
   inside the verified domain.
4. **SMB boot entry (`smb_boot_chr`, `smb_boot_frameBoundary`)**: anchors `smbBootState` directly
   as a valid `frameBoundary smbRom` entry state satisfying `StackClosureInv`.

Note on existing files: `Stage1.lean`, `Reach.lean`, `Boundary.lean`, `Prg.lean`, `BootSmb.lean`,
and `StackStepClosure.lean` are imported read-only and never modified.
-/

set_option maxHeartbeats 1000000

namespace NesMario.Proofs

open NesMario

/-! ## 1. `chr` preservation (twin of `PrgM` / `Prg`) -/

private theorem ite_chr {p : Prop} [Decidable p] (a b : Nes) :
    (if p then a else b).chr = (if p then a.chr else b.chr) := by split <;> rfl

namespace PpuChr

private theorem incX_chr (n : Nes) : (Ppu.incX n).chr = n.chr := by simp [Ppu.incX, ite_chr]
private theorem incY_chr (n : Nes) : (Ppu.incY n).chr = n.chr := by simp [Ppu.incY, ite_chr]
private theorem resetX_chr (n : Nes) : (Ppu.resetX n).chr = n.chr := by simp [Ppu.resetX, ite_chr]
private theorem resetY_chr (n : Nes) : (Ppu.resetY n).chr = n.chr := by simp [Ppu.resetY, ite_chr]
private theorem loadBg_chr (n : Nes) : (Ppu.loadBg n).chr = n.chr := by
  simp [Ppu.loadBg, incX_chr, ite_chr]
private theorem clearFg_chr (n : Nes) : (Ppu.clearFg n).chr = n.chr := by simp [Ppu.clearFg, ite_chr]
private theorem evalFg_chr (n : Nes) : (Ppu.evalFg n).chr = n.chr := by simp [Ppu.evalFg, ite_chr]
private theorem loadFg_chr (n : Nes) : (Ppu.loadFg n).chr = n.chr := by simp [Ppu.loadFg, ite_chr]
private theorem updFgOne_chr (n : Nes) (i : Nat) : (Ppu.updFgOne n i).chr = n.chr := by
  simp [Ppu.updFgOne, ite_chr]
private theorem updFg_chr (n : Nes) : (Ppu.updFg n).chr = n.chr := by
  have fold (l : List Nat) (s : Nes) : (l.foldl Ppu.updFgOne s).chr = s.chr := by
    induction l generalizing s with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons, ih, updFgOne_chr]
  simp [Ppu.updFg, fold, ite_chr]
private theorem blend_chr (n : Nes) : (Ppu.blend n).chr = n.chr := by simp [Ppu.blend, ite_chr]
private theorem decayStep_chr (n : Nes) : (Ppu.decayStep n).chr = n.chr := by
  simp [Ppu.decayStep, ite_chr]
private theorem tickCommon_chr (n : Nes) : (Ppu.tickCommon n).chr = n.chr := by
  simp [Ppu.tickCommon, ite_chr]
private theorem dotVisible_chr (n : Nes) : (Ppu.dotVisible n).chr = n.chr := by
  simp [Ppu.dotVisible, ite_chr, loadBg_chr, incY_chr, resetX_chr, updFg_chr, clearFg_chr,
    evalFg_chr, loadFg_chr, blend_chr]
private theorem dotPrerender_chr (n : Nes) : (Ppu.dotPrerender n).chr = n.chr := by
  simp [Ppu.dotPrerender, ite_chr, loadBg_chr, incY_chr, resetX_chr, resetY_chr,
    updFg_chr, loadFg_chr]

theorem tick_chr (n : Nes) : (Ppu.tick n).chr = n.chr := by
  simp [Ppu.tick, Ppu.tickWrap, Ppu.tickNoWrap, tickCommon_chr, Ppu.resetFg, decayStep_chr,
    dotVisible_chr, dotPrerender_chr, ite_chr]

theorem regRead_chr (n : Nes) (r : UInt16) : (Ppu.regRead n r).1.chr = n.chr := by
  unfold Ppu.regRead
  repeat' split
  all_goals first | rfl | simp [ite_chr, incX_chr, incY_chr]
  all_goals (dsimp only; split <;> simp [ite_chr, incX_chr, incY_chr])

theorem regWrite_chr (n : Nes) (r : UInt16) (v : UInt8) : (Ppu.regWrite n r v).chr = n.chr := by
  unfold Ppu.regWrite
  split <;> simp [ite_chr, Ppu.vwrite, incX_chr, incY_chr]

end PpuChr

theorem readCpu_chr (n : Nes) (a : UInt16) : (readCpu n a).1.chr = n.chr := by
  unfold readCpu
  repeat' (first | rfl | exact PpuChr.regRead_chr .. | split)

theorem writeCpu_chr (n : Nes) (a : UInt16) (v : UInt8) : (writeCpu n a v).chr = n.chr := by
  unfold writeCpu
  repeat' (first | rfl | exact PpuChr.regWrite_chr .. | split | simp [ite_chr, Nes.setFault])

theorem ppu3pre_chr (n : Nes) : (ppu3pre n).chr = n.chr := by
  simp [ppu3pre, PpuChr.tick_chr]

theorem poll_chr (n : Nes) : (poll n).chr = n.chr := rfl
theorem apuTick_chr (n : Nes) : (apuTick n).chr = n.chr := rfl

theorem rawRead_chr (n : Nes) (a : UInt16) : (rawRead n a).1.chr = n.chr := by
  simp [rawRead, poll_chr, PpuChr.tick_chr, readCpu_chr, ppu3pre_chr, apuTick_chr]

theorem rawWrite_chr (n : Nes) (a : UInt16) (v : UInt8) : (rawWrite n a v).chr = n.chr := by
  simp [rawWrite, poll_chr, PpuChr.tick_chr, writeCpu_chr, ppu3pre_chr, apuTick_chr]

theorem rawDummy_chr (n : Nes) : (rawDummy n).chr = n.chr := by
  simp [rawDummy, poll_chr, PpuChr.tick_chr, ppu3pre_chr, apuTick_chr]

private theorem dmaLoop_chr (base : UInt16) (i fuel : Nat) (n : Nes) :
    (dmaLoop base i fuel n).chr = n.chr := by
  induction fuel generalizing i n with
  | zero => rfl
  | succ fuel ih =>
    simp only [dmaLoop, ih, rawRead_chr, rawWrite_chr]

theorem dma_chr (n : Nes) : (dma n).chr = n.chr := by
  simp only [dma]
  rw [dmaLoop_chr, rawDummy_chr]
  split <;> simp only [rawDummy_chr]

theorem busRead_chr (n : Nes) (a : UInt16) : (busRead n a).1.chr = n.chr := by
  simp [busRead, dma_chr, rawRead_chr, ite_chr]

theorem dummyRead_chr (n : Nes) : (dummyRead n).chr = n.chr := by
  unfold dummyRead; split <;> simp [dma_chr, rawDummy_chr]

private theorem dummies_chr (n : Nes) (k : Nat) : (dummies n k).chr = n.chr := by
  have fold (l : List Nat) (s : Nes) : (l.foldl (fun t _ => dummyRead t) s).chr = s.chr := by
    induction l generalizing s with
    | nil => rfl
    | cons _ l ih => simp only [List.foldl_cons, ih, dummyRead_chr]
  exact fold (List.range k) n

theorem reset_chr (n : Nes) : (NesMario.reset n).chr = n.chr := by
  simp [NesMario.reset, dummies_chr, rawWrite_chr]

/-- State-monad computations leaving `chr` unchanged. -/
def ChrM {α : Type} (f : M α) : Prop := ∀ n : Nes, (f.run n).2.chr = n.chr

private theorem ChrM.pure {α : Type} (a : α) : ChrM (Pure.pure a : M α) := fun _ => rfl
private theorem ChrM.get : ChrM (MonadState.get : M Nes) := fun _ => rfl
private theorem ChrM.bind {α β : Type} {f : M α} {g : α → M β}
    (hf : ChrM f) (hg : ∀ a, ChrM (g a)) : ChrM (f >>= g) := fun n => by
  change ((g (f.run n).1).run (f.run n).2).2.chr = n.chr
  exact (hg _ _).trans (hf n)
private theorem ChrM.modify {f : Nes → Nes} (hf : ∀ n, (f n).chr = n.chr) :
    ChrM (MonadStateOf.modifyGet fun s => ((), f s)) := fun n => hf n
private theorem ChrM.modifyGet {α : Type} {f : Nes → α × Nes}
    (hf : ∀ n, (f n).2.chr = n.chr) : ChrM (MonadStateOf.modifyGet f) := fun n => hf n
private theorem ChrM.rd (a : UInt16) : ChrM (NesMario.rd a) := fun n => busRead_chr n a
private theorem ChrM.wr (a : UInt16) (v : UInt8) : ChrM (NesMario.wr a v) := fun n => rawWrite_chr n a v
private theorem ChrM.setTa (a : UInt16) : ChrM (setTa a) := fun _ => rfl
private theorem ChrM.setRm (v : UInt8) : ChrM (setRm v) := fun _ => rfl
private theorem ChrM.fault (msg : String) : ChrM (NesMario.fault msg) := fun _ => rfl
private theorem ChrM.modP (f : UInt8 → UInt8) : ChrM (NesMario.modP f) := fun _ => rfl
private theorem ChrM.fetch : ChrM NesMario.fetch :=
  ChrM.bind (fun _ => rfl) (fun pc => ChrM.rd pc)
private theorem ChrM.rdM (a : UInt16) : ChrM (NesMario.rdM a) :=
  ChrM.bind (ChrM.rd a) (fun v => ChrM.setRm v)
private theorem ChrM.push (v : UInt8) : ChrM (NesMario.push v) :=
  ChrM.bind (fun _ => rfl) (fun s => ChrM.wr (0x100 ||| s.toUInt16) v)

private theorem ChrM.mAbw : ChrM mAbw :=
  ChrM.bind ChrM.fetch fun _ => ChrM.bind ChrM.fetch fun _ => ChrM.setTa _

private theorem ChrM.mAbsIdx (i : UInt8) (fix : Bool) : ChrM (NesMario.mAbsIdx i fix) := by
  unfold NesMario.mAbsIdx
  refine ChrM.bind ChrM.fetch fun _ => ChrM.bind ChrM.fetch fun _ =>
    ChrM.bind (ChrM.rdM _) fun _ => ?_
  split
  · refine ChrM.bind (ChrM.setTa _) fun _ => ?_
    split
    · exact ChrM.rdM _
    · exact ChrM.pure ()
  · exact ChrM.setTa _

private theorem ChrM.mIxw : ChrM NesMario.mIxw := by
  unfold NesMario.mIxw
  refine ChrM.bind ChrM.fetch fun _ => ChrM.bind (ChrM.rdM _) fun _ =>
    ChrM.bind ChrM.get fun _ => ChrM.bind (ChrM.rd _) fun _ =>
      ChrM.bind (ChrM.rd _) fun _ => ChrM.setTa _

private theorem ChrM.mIy (fix : Bool) : ChrM (NesMario.mIy fix) := by
  unfold NesMario.mIy
  refine ChrM.bind ChrM.fetch fun _ => ChrM.bind (ChrM.rd _) fun _ =>
    ChrM.bind ChrM.get fun _ => ChrM.bind (ChrM.rd _) fun _ =>
      ChrM.bind (ChrM.rdM _) fun _ => ?_
  split
  · refine ChrM.bind (ChrM.setTa _) fun _ => ?_
    split
    · exact ChrM.rdM _
    · exact ChrM.pure ()
  · exact ChrM.setTa _

private theorem ChrM.mZi (i : UInt8) : ChrM (mZi i) :=
  ChrM.bind ChrM.fetch fun _ => ChrM.bind (ChrM.rdM _) fun _ => ChrM.setTa _

theorem addr_chr (m : Mode) (n : Nes) : (NesMario.addr m).run n |>.2.chr = n.chr := by
  have hm : ChrM (NesMario.addr m) := by
    cases m <;> simp only [NesMario.addr]
    · exact ChrM.bind ChrM.mAbw fun _ => ChrM.bind ChrM.get fun _ => ChrM.rdM _
    · exact ChrM.mAbw
    · exact ChrM.bind ChrM.get fun _ => ChrM.rdM _
    · exact ChrM.bind ChrM.get fun _ => ChrM.bind (ChrM.mAbsIdx _ false) fun _ =>
        ChrM.bind ChrM.get fun _ => ChrM.rdM _
    · exact ChrM.bind ChrM.get fun _ => ChrM.mAbsIdx _ true
    · exact ChrM.bind ChrM.get fun _ => ChrM.mAbsIdx _ false
    · exact ChrM.bind ChrM.get fun _ => ChrM.bind (ChrM.mAbsIdx _ false) fun _ =>
        ChrM.bind ChrM.get fun _ => ChrM.rdM _
    · exact ChrM.bind ChrM.get fun _ => ChrM.mAbsIdx _ true
    · exact ChrM.bind ChrM.get fun _ => ChrM.mAbsIdx _ false
    · exact ChrM.bind ChrM.fetch fun v => ChrM.setRm v
    · exact ChrM.bind ChrM.get fun _ => ChrM.rdM _
    · exact ChrM.bind ChrM.fetch fun _ => ChrM.bind ChrM.fetch fun _ =>
        ChrM.bind (ChrM.rd _) fun _ => ChrM.bind (ChrM.rd _) fun _ => ChrM.setTa _
    · exact ChrM.bind ChrM.mIxw fun _ => ChrM.bind ChrM.get fun _ => ChrM.rdM _
    · exact ChrM.mIxw
    · exact ChrM.bind (ChrM.mIy false) fun _ => ChrM.bind ChrM.get fun _ => ChrM.rdM _
    · exact ChrM.mIy true
    · exact ChrM.mIy false
    · exact ChrM.bind ChrM.fetch fun _ => ChrM.setTa _
    · exact ChrM.bind ChrM.fetch fun _ => ChrM.bind (ChrM.setTa _) fun _ =>
        ChrM.bind ChrM.get fun _ => ChrM.rdM _
    · exact ChrM.bind ChrM.fetch fun _ => ChrM.setTa _
    · exact ChrM.bind ChrM.get fun _ => ChrM.bind (ChrM.mZi _) fun _ =>
        ChrM.bind ChrM.get fun _ => ChrM.rdM _
    · exact ChrM.bind ChrM.get fun _ => ChrM.mZi _
    · exact ChrM.bind ChrM.get fun _ => ChrM.bind (ChrM.mZi _) fun _ =>
        ChrM.bind ChrM.get fun _ => ChrM.rdM _
    · exact ChrM.bind ChrM.get fun _ => ChrM.mZi _
  exact hm n

@[simp] theorem branch_chr (cond : Bool) (n : Nes) : (NesMario.branch cond).run n |>.2.chr = n.chr := by
  by_cases h : cond <;>
    simp [NesMario.branch, NesMario.rd, NesMario.getTa, busRead_chr,
      StateT.run, StateT.run_get, StateT.run_bind, StateT.run_pure, StateT.get,
      StateT.bind, StateT.pure, StateT.modifyGet, StateT.run_modify,
      Bind.bind, Pure.pure, modify, MonadState.get, getThe,
      MonadStateOf.get, MonadStateOf.modifyGet, MonadState.modifyGet,
      instMonadStateOfMonadStateOf, instMonadStateOfStateTOfMonad, h]
  all_goals by_cases hc : n.ta + n.pc &&& 65280 = n.pc &&& 65280 <;>
    simp [hc, busRead_chr, StateT.run, StateT.run_get, StateT.run_bind, StateT.run_pure,
      StateT.get, StateT.bind, StateT.pure, StateT.modifyGet, StateT.run_modify,
      Bind.bind, Pure.pure, modify, MonadState.get, getThe,
      MonadStateOf.get, MonadStateOf.modifyGet, MonadState.modifyGet,
      instMonadStateOfMonadStateOf, instMonadStateOfStateTOfMonad]

@[simp] theorem branch_chr_apply (cond : Bool) (n : Nes) :
    (NesMario.branch cond n).2.chr = n.chr := by
  change (NesMario.branch cond).run n |>.2.chr = n.chr
  exact branch_chr cond n

@[simp] theorem rd_chr_apply (a : UInt16) (n : Nes) : (NesMario.rd a n).2.chr = n.chr := by
  exact busRead_chr n a

@[simp] theorem wr_chr_apply (a : UInt16) (v : UInt8) (n : Nes) : (NesMario.wr a v n).2.chr = n.chr := by
  exact rawWrite_chr n a v

theorem exec_chr (mn : Mn) (n : Nes) : (NesMario.exec mn).run n |>.2.chr = n.chr := by
  cases mn <;>
    simp [NesMario.exec, NesMario.accOp, NesMario.adc, NesMario.cmp, NesMario.aslF,
      NesMario.lsrF, NesMario.rolF, NesMario.rorF, NesMario.flag, NesMario.modP,
      NesMario.setA, NesMario.setX, NesMario.setY, NesMario.rmw, NesMario.push,
      NesMario.pullS, NesMario.wr, NesMario.rd, NesMario.getTa, NesMario.setRm,
      NesMario.fault, NesMario.setTa, busRead_chr, rawWrite_chr,
      StateT.run, StateT.run_get, StateT.run_bind, StateT.run_pure, StateT.get,
      StateT.bind, StateT.pure, StateT.modifyGet, StateT.run_modify,
      Bind.bind, Pure.pure, modify, MonadState.get, getThe,
      MonadStateOf.get, MonadStateOf.modifyGet, MonadState.modifyGet,
      instMonadStateOfMonadStateOf, instMonadStateOfStateTOfMonad]
  all_goals try (split <;> rfl)

theorem interrupt_chr (n : Nes) : (NesMario.interrupt.run n).2.chr = n.chr := by
  have hm : ChrM NesMario.interrupt := by
    unfold NesMario.interrupt
    refine ChrM.bind ChrM.get fun _ => ChrM.bind (ChrM.rd _) fun _ =>
      ChrM.bind ChrM.get fun _ => ChrM.bind (ChrM.rd _) fun _ =>
        ChrM.bind ChrM.get fun _ => ChrM.bind (ChrM.push _) fun _ =>
          ChrM.bind (ChrM.push _) fun _ => ChrM.bind ChrM.get fun n3 => ?_
    cases n3.nmiShould
    · refine ChrM.bind (ChrM.fault _) fun _ =>
        ChrM.bind (fun _ => rfl) fun _ =>
          ChrM.bind ChrM.get fun _ => ChrM.bind (ChrM.push _) fun _ =>
            ChrM.bind (ChrM.modP _) fun _ => ChrM.bind (ChrM.rd _) fun _ =>
              ChrM.bind (ChrM.rd _) fun _ => (fun _ => rfl)
    · refine ChrM.bind (fun _ => rfl) fun _ =>
        ChrM.bind ChrM.get fun _ => ChrM.bind (ChrM.push _) fun _ =>
          ChrM.bind (ChrM.modP _) fun _ => ChrM.bind (ChrM.rd _) fun _ =>
            ChrM.bind (ChrM.rd _) fun _ => (fun _ => rfl)
  exact hm n

theorem cpuTick_chr (n : Nes) : (NesMario.cpuTick.run n).2.chr = n.chr := by
  have hm : ChrM NesMario.cpuTick := by
    unfold NesMario.cpuTick
    apply ChrM.bind ChrM.get
    intro n0
    split
    · exact ChrM.pure ()
    · apply ChrM.bind ChrM.fetch
      intro opc
      dsimp only
      apply ChrM.bind (fun s => addr_chr _ s)
      intro _
      apply ChrM.bind (fun s => exec_chr _ s)
      intro _
      apply ChrM.bind ChrM.get
      intro n1
      split
      · exact interrupt_chr
      · exact ChrM.pure ()
  exact hm n

theorem stepAux_chr (pad : UInt8) (fuel : Nat) (n : Nes) :
    (NesMario.stepAux pad fuel n).chr = n.chr := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    rw [NesMario.stepAux_succ]
    split
    · rfl
    · simp only
      split
      · exact cpuTick_chr n
      · exact (ih _).trans (cpuTick_chr n)

/-- **`step` never modifies CHR-ROM.** -/
theorem step_chr (pad : UInt8) (n : Nes) (fuel : Nat) :
    (NesMario.step pad n fuel).chr = n.chr := by
  simp only [NesMario.step]
  exact stepAux_chr pad fuel _

/-! ## 2. Frame-loop invariants and `frameBoundary` preservation -/

/-- One CPU instruction step (unconditional). -/
def tickStep (n : Nes) : Nes := (NesMario.cpuTick.run n).2

/-- Iterate `tickStep` `k` times. -/
def iterTick : Nat → Nes → Nes
  | 0, n => n
  | k + 1, n => iterTick k (tickStep n)

theorem iterTick_prg (k : Nat) (n : Nes) : (iterTick k n).prg = n.prg := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact (ih _).trans (cpuTick_prg n)

theorem iterTick_chr (k : Nat) (n : Nes) : (iterTick k n).chr = n.chr := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact (ih _).trans (cpuTick_chr n)

private theorem jumpEnginePcInv_clear_frameReady (n : Nes) (pc site : UInt16) (idx rem : Nat)
    (h : JumpEnginePcInv n pc site idx rem) :
    JumpEnginePcInv { n with frameReady := false } pc site idx rem := by
  exact h

private theorem framesWF_clear_frameReady (n : Nes) (pc : UInt16) (k d : UInt8)
    (ct : List UInt8) (fs : List Frame) (h : FramesWF n pc k d ct fs) :
    FramesWF { n with frameReady := false } pc k d ct fs := by
  rcases h with ⟨hsh, hk, hrest⟩
  refine ⟨hsh, hk, ?_⟩
  by_cases hje : inJumpEngine pc = true
  · simp only [hje, ↓reduceIte] at hrest ⊢
    rcases hrest with ⟨hct, hk1, site, len, idx, rem, rest, hfs, hds, hidx, htail, hjep⟩
    exact ⟨hct, hk1, site, len, idx, rem, rest, hfs, hds, hidx, htail,
      jumpEnginePcInv_clear_frameReady n pc site idx rem hjep⟩
  · simp only [hje, ↓reduceIte] at hrest ⊢
    exact hrest

set_option linter.constructorNameAsVariable false in
private theorem stackInv_clear_frameReady (n : Nes) (h : StackInv n) :
    StackInv { n with frameReady := false } := by
  rcases h with ⟨hprg, hram, hfz, hnd, hfl, k, d, ct, fs, hwf, hsm, hsz⟩
  refine ⟨hprg, hram, hfz, hnd, ?_, k, d, ct, fs,
    framesWF_clear_frameReady n n.pc k d ct fs hwf, hsm, hsz⟩
  unfold FlagsHold at hfl ⊢
  revert hfl
  generalize NesMario.Static.flagsAt n.pc = mv
  exact id

private theorem apuDmaLocalInv_clear_frameReady (n : Nes) (h : ApuDmaLocalInv n) :
    ApuDmaLocalInv { n with frameReady := false } := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, ?_⟩
  intro k d ct fs hwf hsm hsz
  apply a17 k d ct fs _ hsm hsz
  rcases hwf with ⟨hsh, hk, hrest⟩
  refine ⟨hsh, hk, ?_⟩
  by_cases hje : inJumpEngine n.pc = true
  · simp only [hje, ↓reduceIte] at hrest ⊢
    rcases hrest with ⟨hct, hk1, site, len, idx, rem, rest, hfs, hds, hidx, htail, hjep⟩
    exact ⟨hct, hk1, site, len, idx, rem, rest, hfs, hds, hidx, htail, hjep⟩
  · simp only [hje, ↓reduceIte] at hrest ⊢
    exact hrest

/-- Clearing `frameReady` preserves `StackClosureInv` (none of its fields read `frameReady`). -/
theorem stackClosureInv_clear_frameReady (n : Nes) (h : StackClosureInv n) :
    StackClosureInv { n with frameReady := false } := by
  rcases h with ⟨h1, h2, h3, k, d, ct, fs, hwf, hsm, hsz, hbd, hnn, hsp⟩
  exact ⟨stackInv_clear_frameReady n h1, h2, apuDmaLocalInv_clear_frameReady n h3,
    k, d, ct, fs, framesWF_clear_frameReady n n.pc k d ct fs hwf, hsm, hsz, hbd, hnn, hsp⟩

/-- Minimal loop termination + per-tick side-condition predicate: `s` hits `frameReady = true`
within `fuel` ticks, with `ReducedStepSide` holding on every strictly pre-boundary tick. -/
def HaltsReady : Nat → Nes → Prop
  | 0, _ => False
  | k + 1, s => s.frameReady = true ∨ (ReducedStepSide s ∧ HaltsReady k (tickStep s))

/-- Construct `HaltsReady` from an explicit witness tick `j < fuel` where `frameReady = true`. -/
theorem haltsReady_of_exists_ready : ∀ (fuel j : Nat) (s : Nes),
    j < fuel →
    (iterTick j s).frameReady = true →
    (∀ i, i < j → ReducedStepSide (iterTick i s)) →
    HaltsReady fuel s
  | 0, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, hr, _ => Or.inl hr
  | k + 1, j + 1, s, hj, hr, hside =>
    Or.inr ⟨hside 0 (Nat.zero_lt_succ j),
      haltsReady_of_exists_ready k j (tickStep s) (Nat.lt_of_succ_lt_succ hj) hr
        (fun i hi => hside (i + 1) (Nat.succ_lt_succ hi))⟩

/-- **Core `stepAux` preservation theorem under `StackClosureInv` + `HaltsReady`.**
Proves `prg`, `chr`, `frozen = false`, `frameReady = false`, and `StackClosureInv` preservation. -/
theorem stepAux_of_haltsReady (pad : UInt8) : ∀ (fuel : Nat) (s : Nes),
    StackClosureInv s →
    HaltsReady fuel s →
    (stepAux pad fuel s).prg = s.prg ∧
    (stepAux pad fuel s).chr = s.chr ∧
    (stepAux pad fuel s).frozen = false ∧
    (stepAux pad fuel s).frameReady = false ∧
    StackClosureInv (stepAux pad fuel s)
  | 0, _, _, h => False.elim h
  | k + 1, s, hinv, h => by
    by_cases hfr : s.frameReady = true
    · rw [stepAux_succ_of_frameReady pad k s hfr]
      exact ⟨rfl, rfl, hinv.1.2.2.1, rfl, stackClosureInv_clear_frameReady s hinv⟩
    · have hfr' : s.frameReady = false := Bool.eq_false_iff.mpr hfr
      rcases h with h1 | ⟨hside, hrest⟩
      · exact absurd h1 hfr
      · have hnext : StackClosureInv (tickStep s) := stackClosureInv_cpuTick s hinv hside
        have hfz : (tickStep s).frozen = false := hnext.1.2.2.1
        rw [stepAux_succ_of_not_frameReady pad k s hfr']
        simp only [show (cpuTick.run s).2 = tickStep s from rfl, hfz, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hprg, hchr, hfz', hfr'', hinv'⟩ := stepAux_of_haltsReady pad k (tickStep s) hnext hrest
        exact ⟨hprg.trans (cpuTick_prg s), hchr.trans (cpuTick_chr s), hfz', hfr'', hinv'⟩

/-- Generic `stepAux` preservation theorem needing only per-tick non-freeze and fuel sufficiency
(decoupled from `StackClosureInv`). -/
theorem stepAux_frameFields_of_noFreeze (pad : UInt8) : ∀ (fuel : Nat) (s : Nes),
    s.frozen = false →
    (∃ j, j < fuel ∧ (iterTick j s).frameReady = true ∧
      ∀ i, i ≤ j → (iterTick i s).frozen = false) →
    (stepAux pad fuel s).prg = s.prg ∧
    (stepAux pad fuel s).chr = s.chr ∧
    (stepAux pad fuel s).frozen = false ∧
    (stepAux pad fuel s).frameReady = false
  | 0, _, _, ⟨_, hj, _, _⟩ => absurd hj (Nat.not_lt_zero _)
  | k + 1, s, hfz, ⟨j, hj, hr, hnf⟩ => by
    by_cases hfr : s.frameReady = true
    · rw [stepAux_succ_of_frameReady pad k s hfr]
      exact ⟨rfl, rfl, hfz, rfl⟩
    · have hfr' : s.frameReady = false := Bool.eq_false_iff.mpr hfr
      cases j with
      | zero => exact absurd hr hfr
      | succ j' =>
        have hfz1 : (tickStep s).frozen = false := hnf 1 (Nat.succ_le_succ (Nat.zero_le _))
        rw [stepAux_succ_of_not_frameReady pad k s hfr']
        simp only [show (cpuTick.run s).2 = tickStep s from rfl, hfz1, Bool.false_eq_true, ↓reduceIte]
        have hrec := stepAux_frameFields_of_noFreeze pad k (tickStep s) hfz1
          ⟨j', Nat.lt_of_succ_lt_succ hj, hr, fun i hi => hnf (i + 1) (Nat.succ_le_succ hi)⟩
        exact ⟨hrec.1.trans (cpuTick_prg s), hrec.2.1.trans (cpuTick_chr s), hrec.2.2.1, hrec.2.2.2⟩

/-- `AtFrameBoundary` directly supplies the two non-ROM fields of `frameBoundary` (given ROM match). -/
theorem frameBoundary_of_atFrameBoundary {rom : ByteArray} {base n : Nes}
    (hb : Nes.ofINes rom = .ok base)
    (hprg : n.prg = base.prg) (hchr : n.chr = base.chr)
    (hat : AtFrameBoundary n) :
    frameBoundary rom n := by
  have hdef : base.frozen = false ∧ base.frameReady = false := by
    unfold Nes.ofINes at hb
    simp only [Except.bind, Except.pure, Pure.pure, Bind.bind] at hb
    repeat' (split at hb)
    all_goals try dsimp only at hb
    all_goals try simp_all
    all_goals try (subst hb; exact ⟨rfl, rfl⟩)
  exact ⟨base, hb, hprg, hchr, hat.notFrozen.trans hdef.1.symm, hat.notReady.trans hdef.2.symm⟩

/-- **Stage 2 (single step).** Under `StackClosureInv` and `HaltsReady`, `NesMario.step` preserves
both `frameBoundary rom` and `StackClosureInv`. -/
theorem step_preserves_frameBoundary (rom : ByteArray) (pad : UInt8) (n : Nes) (fuel : Nat)
    (hfb : frameBoundary rom n)
    (hinv : StackClosureInv n)
    (hhalt : HaltsReady fuel { n with pad1 := pad }) :
    frameBoundary rom (step pad n fuel) ∧ StackClosureInv (step pad n fuel) := by
  obtain ⟨base, hb, hprg, hchr, hfz_b, hfr_b⟩ := hfb
  have hinv_p : StackClosureInv { n with pad1 := pad } := stackClosureInv_pad1 n pad hinv
  have hstep := stepAux_of_haltsReady pad fuel { n with pad1 := pad } hinv_p hhalt
  have hdef : base.frozen = false ∧ base.frameReady = false := by
    unfold Nes.ofINes at hb
    simp only [Except.bind, Except.pure, Pure.pure, Bind.bind] at hb
    repeat' (split at hb)
    all_goals try dsimp only at hb
    all_goals try simp_all
    all_goals try (subst hb; exact ⟨rfl, rfl⟩)
  refine ⟨⟨base, hb, ?_, ?_, ?_, ?_⟩, hstep.2.2.2.2⟩
  · simpa [NesMario.step] using hstep.1.trans hprg
  · simpa [NesMario.step] using hstep.2.1.trans hchr
  · simpa [NesMario.step, hdef.1] using hstep.2.2.1
  · simpa [NesMario.step, hdef.2] using hstep.2.2.2.1

/-- Default-fuel (`200000`) single-frame exactness + preservation, connected directly to
`Reach.next_correct_reachable`. -/
theorem next_correct_and_preserved (rom : ByteArray) (pad : UInt8) (n : Nes)
    (hfb : frameBoundary rom n)
    (hinv : StackClosureInv n)
    (hhalt : HaltsReady 200000 { n with pad1 := pad }) :
    GameState.next rom pad (abs n) = .ok (abs (step pad n)) ∧
    frameBoundary rom (step pad n) ∧
    StackClosureInv (step pad n) :=
  ⟨next_correct_reachable rom pad n hfb,
   step_preserves_frameBoundary rom pad n 200000 hfb hinv hhalt⟩

/-! ## 3. Multi-frame abstraction exactness -/

/-- Run a sequence of controller bytes through the concrete emulator (`fuel = 200000`). -/
def runFrames : List UInt8 → Nes → Nes
  | [], n => n
  | pad :: rest, n => runFrames rest (step pad n)

/-- Run a sequence of controller bytes through the abstract frame map `GameState.next`. -/
def runAbs (rom : ByteArray) : List UInt8 → GameState → Except String GameState
  | [], g => .ok g
  | pad :: rest, g => GameState.next rom pad g >>= runAbs rom rest

/-- Per-frame `HaltsReady` along a finite controller sequence. -/
def TraceHaltsReady : List UInt8 → Nes → Prop
  | [], _ => True
  | pad :: rest, n =>
      HaltsReady 200000 { n with pad1 := pad } ∧ TraceHaltsReady rest (step pad n)

/-- **Stage 2 (multi-frame preservation + exactness).** For any pad list `pads` whose ticks
stay in the verified `StackClosureInv` / `ReducedStepSide` domain and halt with `frameReady`
within `200000` ticks per frame:
1. `GameState.next` iterated over `pads` agrees with `abs ∘ runFrames pads` with zero error;
2. `frameBoundary rom` and `StackClosureInv` hold at the end of the entire run. -/
theorem runFrames_next_exact (rom : ByteArray) : ∀ (pads : List UInt8) (n : Nes),
    frameBoundary rom n →
    StackClosureInv n →
    TraceHaltsReady pads n →
    runAbs rom pads (abs n) = .ok (abs (runFrames pads n)) ∧
    frameBoundary rom (runFrames pads n) ∧
    StackClosureInv (runFrames pads n)
  | [], n, hfb, hinv, _ => ⟨rfl, hfb, hinv⟩
  | pad :: rest, n, hfb, hinv, ⟨hhalt, hrest⟩ => by
    have ⟨hnext, hfb', hinv'⟩ := next_correct_and_preserved rom pad n hfb hinv hhalt
    have ih := runFrames_next_exact rom rest (step pad n) hfb' hinv' hrest
    refine ⟨?_, ih.2.1, ih.2.2⟩
    simp only [runAbs, hnext, Except.bind, runFrames]
    exact ih.1

/-! ## 4. Concrete SMB boot entry satisfies `frameBoundary smbRom` -/

theorem smb_power_chr : smbPowerState.chr = smbChr := by
  unfold smbPowerState
  rw [dummies_chr]
  rfl

theorem smb_boot_chr : smbBootState.chr = smbChr := by
  unfold smbBootState
  rw [reset_chr, step_chr]
  exact smb_power_chr

theorem smb_boot_frameReady_false : smbBootState.frameReady = false := by
  native_decide

/-- **`smbBootState` is a verified `frameBoundary smbRom` entry state.** -/
theorem smb_boot_frameBoundary : frameBoundary smbRom smbBootState :=
  ⟨smbMachine, smbRom_parses, smb_boot_prg, smb_boot_chr,
   smbBootState_frozen_and_flags.1, smb_boot_frameReady_false⟩

/-- **Multi-frame SMB theorem from hard-console boot.** Starting from `smbBootState`, any pad
stream satisfying `TraceHaltsReady` executes identically in the abstract frame map `GameState.next`
and in the cycle-exact NES emulator `step`, preserving `frameBoundary smbRom` and
`StackClosureInv` across every frame. -/
theorem smb_runFrames_next_exact (pads : List UInt8)
    (htrace : TraceHaltsReady pads smbBootState) :
    runAbs smbRom pads (abs smbBootState) = .ok (abs (runFrames pads smbBootState)) ∧
    frameBoundary smbRom (runFrames pads smbBootState) ∧
    StackClosureInv (runFrames pads smbBootState) :=
  runFrames_next_exact smbRom pads smbBootState
    smb_boot_frameBoundary stackClosureInv_boot htrace

#print axioms step_chr
#print axioms stepAux_of_haltsReady
#print axioms step_preserves_frameBoundary
#print axioms next_correct_and_preserved
#print axioms runFrames_next_exact
#print axioms smb_boot_frameBoundary
#print axioms smb_runFrames_next_exact

end NesMario.Proofs
