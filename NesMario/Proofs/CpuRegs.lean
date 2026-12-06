import NesMario.Static.CfgStep
import NesMario.Proofs.RouteBody

/-!
# CPU register projections, full `RamM`/`RegsM` addressing, and single-tick step lemmas

These projection and combinator lemmas track `a`, `x`, `y`, `p`, `pc`, `ta`, `rm`,
and `ram` across PPU/bus timing, `fetch`, `addr`, and `exec`, avoiding whole-record
`Nes` unfolding during multi-tick block proofs.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace NesMario

/-! ## Part A: Bundled `(a, x, y, p)` preservation through PPU and bus operations -/

private def cpuRegs (n : Nes) : UInt8 × UInt8 × UInt8 × UInt8 :=
  (n.a, n.x, n.y, n.p)

private theorem cpuRegs_eq_iff (m n : Nes) :
    cpuRegs m = cpuRegs n ↔ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y ∧ m.p = n.p := by
  simp [cpuRegs]

local macro "mk_bus_reg_pres " proj:ident
    rawReadN:ident rawWriteN:ident busReadN:ident dummyReadN:ident : command =>
  `(section
  private theorem ite_f {p : Prop} [Decidable p] (a b : Nes) :
      $proj (if p then a else b) = (if p then $proj a else $proj b) := by split <;> rfl
  private theorem incX_f (n : Nes) : $proj (Ppu.incX n) = $proj n := by
    simp [Ppu.incX, ite_f]
  private theorem incY_f (n : Nes) : $proj (Ppu.incY n) = $proj n := by
    simp [Ppu.incY, ite_f]
  private theorem resetX_f (n : Nes) : $proj (Ppu.resetX n) = $proj n := by
    simp [Ppu.resetX, ite_f]
  private theorem resetY_f (n : Nes) : $proj (Ppu.resetY n) = $proj n := by
    simp [Ppu.resetY, ite_f]
  private theorem loadBg_f (n : Nes) : $proj (Ppu.loadBg n) = $proj n := by
    simp [Ppu.loadBg, incX_f, ite_f]
  private theorem clearFg_f (n : Nes) : $proj (Ppu.clearFg n) = $proj n := by
    simp [Ppu.clearFg, ite_f]
  private theorem evalFg_f (n : Nes) : $proj (Ppu.evalFg n) = $proj n := by
    simp [Ppu.evalFg, ite_f]
  private theorem updFgOne_f (n : Nes) (i : Nat) : $proj (Ppu.updFgOne n i) = $proj n := by
    simp [Ppu.updFgOne, ite_f]
  private theorem updFg_f (n : Nes) : $proj (Ppu.updFg n) = $proj n := by
    have fold (l : List Nat) (s : Nes) : $proj (l.foldl Ppu.updFgOne s) = $proj s := by
      induction l generalizing s with
      | nil => rfl
      | cons i l ih => rw [List.foldl_cons, ih, updFgOne_f]
    simp [Ppu.updFg, fold, ite_f]
  private theorem loadFg_f (n : Nes) : $proj (Ppu.loadFg n) = $proj n := by
    simp [Ppu.loadFg, ite_f]
  private theorem blend_f (n : Nes) : $proj (Ppu.blend n) = $proj n := by
    simp [Ppu.blend, ite_f]
  private theorem decayStep_f (n : Nes) : $proj (Ppu.decayStep n) = $proj n := by
    simp [Ppu.decayStep, ite_f]
  private theorem tickCommon_f (n : Nes) : $proj (Ppu.tickCommon n) = $proj n := by
    simp [Ppu.tickCommon, ite_f]
  private theorem dotVisible_f (n : Nes) : $proj (Ppu.dotVisible n) = $proj n := by
    simp [Ppu.dotVisible, ite_f, loadBg_f, incY_f, resetX_f, updFg_f, clearFg_f,
      evalFg_f, loadFg_f, blend_f]
  private theorem dotPrerender_f (n : Nes) : $proj (Ppu.dotPrerender n) = $proj n := by
    simp [Ppu.dotPrerender, ite_f, loadBg_f, incY_f, resetX_f, resetY_f,
      updFg_f, loadFg_f]
  private theorem tick_f (n : Nes) : $proj (Ppu.tick n) = $proj n := by
    simp [Ppu.tick, Ppu.tickWrap, Ppu.tickNoWrap, tickCommon_f, Ppu.resetFg, decayStep_f,
      dotVisible_f, dotPrerender_f, ite_f]
  private theorem regRead_f (n : Nes) (r : UInt16) : $proj (Ppu.regRead n r).1 = $proj n := by
    unfold Ppu.regRead
    repeat' split
    all_goals first | rfl | simp [ite_f, incX_f, incY_f]
  private theorem regWrite_f (n : Nes) (r : UInt16) (v : UInt8) :
      $proj (Ppu.regWrite n r v) = $proj n := by
    unfold Ppu.regWrite
    split <;> simp [ite_f, Ppu.vwrite, incX_f, incY_f]
  private theorem readCpu_f (n : Nes) (a : UInt16) : $proj (readCpu n a).1 = $proj n := by
    unfold readCpu
    repeat' (first | rfl | exact regRead_f .. | split)
  private theorem writeCpu_f (n : Nes) (a : UInt16) (v : UInt8) :
      $proj (writeCpu n a v) = $proj n := by
    unfold writeCpu
    split <;> simp_all [regWrite_f, ite_f, Nes.setFault]
  private theorem ppu3pre_f (n : Nes) : $proj (ppu3pre n) = $proj n := by
    simp [ppu3pre, tick_f]
  private theorem poll_f (n : Nes) : $proj (poll n) = $proj n := rfl
  private theorem apuTick_f (n : Nes) : $proj (apuTick n) = $proj n := rfl
  @[simp] theorem $rawReadN (n : Nes) (a : UInt16) : $proj (rawRead n a).1 = $proj n := by
    simp [rawRead, poll_f, tick_f, readCpu_f, ppu3pre_f, apuTick_f]
  @[simp] theorem $rawWriteN (n : Nes) (a : UInt16) (v : UInt8) :
      $proj (rawWrite n a v) = $proj n := by
    simp [rawWrite, poll_f, tick_f, writeCpu_f, ppu3pre_f, apuTick_f]
  private theorem rawDummy_f (n : Nes) : $proj (rawDummy n) = $proj n := by
    simp [rawDummy, poll_f, tick_f, ppu3pre_f, apuTick_f]
  private theorem dmaLoop_f (base : UInt16) (i fuel : Nat) (n : Nes) :
      $proj (dmaLoop base i fuel n) = $proj n := by
    induction fuel generalizing i n with
    | zero => rfl
    | succ fuel ih => simp [dmaLoop, ih]
  private theorem dma_f (n : Nes) : $proj (dma n) = $proj n := by
    simp [dma, dmaLoop_f, rawDummy_f, ite_f]
  @[simp] theorem $busReadN (n : Nes) (a : UInt16) : $proj (busRead n a).1 = $proj n := by
    simp [busRead, dma_f, ite_f]
  @[simp] theorem $dummyReadN (n : Nes) : $proj (dummyRead n) = $proj n := by
    simp [dummyRead, rawDummy_f, dma_f, ite_f]
  end)

mk_bus_reg_pres Nes.a rawRead_a rawWrite_a busRead_a dummyRead_a
mk_bus_reg_pres Nes.x rawRead_x rawWrite_x busRead_x dummyRead_x
mk_bus_reg_pres Nes.y rawRead_y rawWrite_y busRead_y dummyRead_y

private theorem ite_p {p : Prop} [Decidable p] (a b : Nes) :
    (if p then a else b).p = (if p then a.p else b.p) := by
  split <;> rfl

@[simp] theorem readCpu_p (n : Nes) (a : UInt16) : (readCpu n a).1.p = n.p := by
  unfold readCpu
  repeat' (first | rfl | exact Ppu.regRead_p .. | split)

@[simp] theorem rawRead_p (n : Nes) (a : UInt16) : (rawRead n a).1.p = n.p := by
  simp [rawRead]

@[simp] theorem rawDummy_p (n : Nes) : (rawDummy n).p = n.p := by
  simp [rawDummy]

private theorem dmaLoop_p (base : UInt16) (i fuel : Nat) (n : Nes) :
    (dmaLoop base i fuel n).p = n.p := by
  induction fuel generalizing i n with
  | zero => rfl
  | succ fuel ih => simp [dmaLoop, ih]

@[simp] theorem dma_p (n : Nes) : (dma n).p = n.p := by
  simp [dma, dmaLoop_p, ite_p]

@[simp] theorem busRead_p (n : Nes) (a : UInt16) : (busRead n a).1.p = n.p := by
  simp [busRead, ite_p]

@[simp] theorem dummyRead_p (n : Nes) : (dummyRead n).p = n.p := by
  simp [dummyRead, ite_p]

theorem busRead_cpuRegs (n : Nes) (a : UInt16) : cpuRegs (busRead n a).1 = cpuRegs n := by
  simp [cpuRegs]

theorem rawWrite_cpuRegs (n : Nes) (a : UInt16) (v : UInt8) :
    cpuRegs (rawWrite n a v) = cpuRegs n := by
  simp [cpuRegs]

@[simp] theorem fetch_run_cpuRegs (n : Nes) : cpuRegs (NesMario.fetch.run n).2 = cpuRegs n := by
  change cpuRegs (busRead { n with pc := n.pc + 1 } n.pc).1 = cpuRegs n
  rw [busRead_cpuRegs]
  rfl

@[simp] theorem fetch_run_a (n : Nes) : (NesMario.fetch.run n).2.a = n.a :=
  ((cpuRegs_eq_iff _ _).mp (fetch_run_cpuRegs n)).1
@[simp] theorem fetch_run_x (n : Nes) : (NesMario.fetch.run n).2.x = n.x :=
  ((cpuRegs_eq_iff _ _).mp (fetch_run_cpuRegs n)).2.1
@[simp] theorem fetch_run_y (n : Nes) : (NesMario.fetch.run n).2.y = n.y :=
  ((cpuRegs_eq_iff _ _).mp (fetch_run_cpuRegs n)).2.2.1
@[simp] theorem fetch_run_p (n : Nes) : (NesMario.fetch.run n).2.p = n.p :=
  ((cpuRegs_eq_iff _ _).mp (fetch_run_cpuRegs n)).2.2.2

@[simp] theorem rd_run_a (n : Nes) (a : UInt16) : ((NesMario.rd a).run n).2.a = n.a :=
  busRead_a n a
@[simp] theorem rd_run_x (n : Nes) (a : UInt16) : ((NesMario.rd a).run n).2.x = n.x :=
  busRead_x n a
@[simp] theorem rd_run_y (n : Nes) (a : UInt16) : ((NesMario.rd a).run n).2.y = n.y :=
  busRead_y n a
@[simp] theorem rd_run_p (n : Nes) (a : UInt16) : ((NesMario.rd a).run n).2.p = n.p :=
  busRead_p n a

@[simp] theorem rdM_run_a (n : Nes) (a : UInt16) : ((NesMario.rdM a).run n).2.a = n.a :=
  busRead_a n a
@[simp] theorem rdM_run_x (n : Nes) (a : UInt16) : ((NesMario.rdM a).run n).2.x = n.x :=
  busRead_x n a
@[simp] theorem rdM_run_y (n : Nes) (a : UInt16) : ((NesMario.rdM a).run n).2.y = n.y :=
  busRead_y n a
@[simp] theorem rdM_run_p (n : Nes) (a : UInt16) : ((NesMario.rdM a).run n).2.p = n.p :=
  busRead_p n a

/-! ## Part B: Compositional `RamM` and `RegsM` across all addressing modes -/

theorem RamM.modifyGet {α : Type} {f : Nes → α × Nes}
    (hf : ∀ n, (f n).2.ram = n.ram) : RamM (modifyGet f) := hf

theorem RamM.getRaw {α : Type} (g : Nes → M α) (hg : ∀ s, RamM (g s)) :
    RamM (MonadState.get >>= g) :=
  RamM.bind RamM.get hg

theorem RamM.ite {α : Type} {c : Prop} [Decidable c] {f g : M α}
    (hf : RamM f) (hg : RamM g) : RamM (if c then f else g) := by
  split <;> assumption

theorem getTa_ramM : RamM NesMario.getTa := by
  unfold NesMario.getTa
  exact RamM.bind RamM.get (fun _ => RamM.pure _)

theorem mAbw_ramM : RamM NesMario.mAbw := by
  unfold NesMario.mAbw
  exact RamM.bind fetch_ramM (fun _ => RamM.bind fetch_ramM (fun _ => setTa_ramM _))

theorem mAbsIdx_ramM (i : UInt8) (fix : Bool) : RamM (NesMario.mAbsIdx i fix) := by
  unfold NesMario.mAbsIdx
  refine RamM.bind fetch_ramM (fun _ => RamM.bind fetch_ramM (fun _ =>
    RamM.bind (rdM_ramM _) (fun _ => ?_)))
  exact RamM.ite (RamM.bind (setTa_ramM _) (fun _ => RamM.ite (rdM_ramM _) (RamM.pure ())))
    (setTa_ramM _)

theorem mIxw_ramM : RamM NesMario.mIxw := by
  unfold NesMario.mIxw
  exact RamM.bind fetch_ramM (fun _ => RamM.bind (rdM_ramM _) (fun _ =>
    RamM.getRaw _ (fun _ => RamM.bind (rd_ramM _) (fun _ =>
      RamM.bind (rd_ramM _) (fun _ => setTa_ramM _)))))

theorem mIy_ramM (fix : Bool) : RamM (NesMario.mIy fix) := by
  unfold NesMario.mIy
  refine RamM.bind fetch_ramM (fun _ => RamM.bind (rd_ramM _) (fun _ =>
    RamM.getRaw _ (fun _ => RamM.bind (rd_ramM _) (fun _ =>
      RamM.bind (rdM_ramM _) (fun _ => ?_)))))
  exact RamM.ite (RamM.bind (setTa_ramM _) (fun _ => RamM.ite (rdM_ramM _) (RamM.pure ())))
    (setTa_ramM _)

theorem mZi_ramM (i : UInt8) : RamM (NesMario.mZi i) := by
  unfold NesMario.mZi
  exact RamM.bind fetch_ramM (fun _ => RamM.bind (rdM_ramM _) (fun _ => setTa_ramM _))

theorem addr_ramM (md : Mode) : RamM (NesMario.addr md) := by
  cases md <;> unfold NesMario.addr
  · exact RamM.bind mAbw_ramM (fun _ => RamM.bind getTa_ramM rdM_ramM)
  · exact mAbw_ramM
  · exact RamM.getRaw _ (fun _ => rdM_ramM _)
  · exact RamM.getRaw _ (fun s => RamM.bind (mAbsIdx_ramM s.x false) (fun _ =>
      RamM.bind getTa_ramM rdM_ramM))
  · exact RamM.getRaw _ (fun s => mAbsIdx_ramM s.x true)
  · exact RamM.getRaw _ (fun s => mAbsIdx_ramM s.x false)
  · exact RamM.getRaw _ (fun s => RamM.bind (mAbsIdx_ramM s.y false) (fun _ =>
      RamM.bind getTa_ramM rdM_ramM))
  · exact RamM.getRaw _ (fun s => mAbsIdx_ramM s.y true)
  · exact RamM.getRaw _ (fun s => mAbsIdx_ramM s.y false)
  · exact RamM.bind fetch_ramM setRm_ramM
  · exact RamM.getRaw _ (fun _ => rdM_ramM _)
  · exact RamM.bind fetch_ramM (fun _ => RamM.bind fetch_ramM (fun _ =>
      RamM.bind (rd_ramM _) (fun _ => RamM.bind (rd_ramM _) (fun _ => setTa_ramM _))))
  · exact RamM.bind mIxw_ramM (fun _ => RamM.bind getTa_ramM rdM_ramM)
  · exact mIxw_ramM
  · exact RamM.bind (mIy_ramM false) (fun _ => RamM.bind getTa_ramM rdM_ramM)
  · exact mIy_ramM true
  · exact mIy_ramM false
  · exact RamM.bind fetch_ramM (fun _ => setTa_ramM _)
  · exact RamM.bind fetch_ramM (fun _ => RamM.bind (setTa_ramM _) (fun _ =>
      RamM.bind getTa_ramM rdM_ramM))
  · exact RamM.bind fetch_ramM (fun _ => setTa_ramM _)
  · exact RamM.getRaw _ (fun s => RamM.bind (mZi_ramM s.x) (fun _ =>
      RamM.bind getTa_ramM rdM_ramM))
  · exact RamM.getRaw _ (fun s => mZi_ramM s.x)
  · exact RamM.getRaw _ (fun s => RamM.bind (mZi_ramM s.y) (fun _ =>
      RamM.bind getTa_ramM rdM_ramM))
  · exact RamM.getRaw _ (fun s => mZi_ramM s.y)

@[simp] theorem addr_run_ram (md : Mode) (n : Nes) :
    ((NesMario.addr md).run n).2.ram = n.ram :=
  addr_ramM md n

theorem branch_ramM (cond : Bool) : RamM (NesMario.branch cond) := by
  unfold NesMario.branch
  apply RamM.ite _ (RamM.pure ())
  refine RamM.getRaw _ (fun _ => RamM.bind (rd_ramM _) (fun _ =>
    RamM.bind getTa_ramM (fun _ => ?_)))
  exact RamM.ite (RamM.bind (rd_ramM _) (fun _ => by apply RamM.modify; intro _; rfl))
    (by apply RamM.modify; intro _; rfl)

theorem exec_ram_of_branch (mn : Mn) (hbr : BranchMn mn = true) (n : Nes) :
    ((NesMario.exec mn).run n).2.ram = n.ram := by
  rw [exec_branch mn hbr n]
  exact branch_ramM _ n

/-- State-monad computations whose resulting `(a, x, y, p)` tuple is unchanged. -/
def RegsM {α : Type} (f : M α) : Prop :=
  ∀ n : Nes, cpuRegs (f.run n).2 = cpuRegs n

theorem RegsM.pure {α : Type} (a : α) : RegsM (Pure.pure a : M α) := fun _ => rfl
theorem RegsM.get : RegsM (MonadState.get : M Nes) := fun _ => rfl

theorem RegsM.bind {α β : Type} {f : M α} {g : α → M β}
    (hf : RegsM f) (hg : ∀ a, RegsM (g a)) : RegsM (f >>= g) := by
  intro n
  change cpuRegs ((g (f.run n).1).run (f.run n).2).2 = cpuRegs n
  calc
    cpuRegs ((g (f.run n).1).run (f.run n).2).2 = cpuRegs (f.run n).2 := hg _ _
    _ = cpuRegs n := hf n

theorem RegsM.modify {f : Nes → Nes} (hf : ∀ n, cpuRegs (f n) = cpuRegs n) :
    RegsM (modify f) := hf

theorem RegsM.getRaw {α : Type} (g : Nes → M α) (hg : ∀ s, RegsM (g s)) :
    RegsM (MonadState.get >>= g) :=
  RegsM.bind RegsM.get hg

theorem RegsM.ite {α : Type} {c : Prop} [Decidable c] {f g : M α}
    (hf : RegsM f) (hg : RegsM g) : RegsM (if c then f else g) := by
  split <;> assumption

theorem rd_regsM (a : UInt16) : RegsM (NesMario.rd a) := fun n => busRead_cpuRegs n a
theorem fetch_regsM : RegsM NesMario.fetch := fun n => fetch_run_cpuRegs n
theorem setTa_regsM (a : UInt16) : RegsM (NesMario.setTa a) := RegsM.modify fun _ => rfl
theorem setRm_regsM (v : UInt8) : RegsM (NesMario.setRm v) := RegsM.modify fun _ => rfl
theorem rdM_regsM (a : UInt16) : RegsM (NesMario.rdM a) :=
  RegsM.bind (rd_regsM a) (fun v => setRm_regsM v)
theorem getTa_regsM : RegsM NesMario.getTa := by
  unfold NesMario.getTa
  exact RegsM.bind RegsM.get (fun _ => RegsM.pure _)

theorem mAbw_regsM : RegsM NesMario.mAbw := by
  unfold NesMario.mAbw
  exact RegsM.bind fetch_regsM (fun _ => RegsM.bind fetch_regsM (fun _ => setTa_regsM _))

theorem mAbsIdx_regsM (i : UInt8) (fix : Bool) : RegsM (NesMario.mAbsIdx i fix) := by
  unfold NesMario.mAbsIdx
  refine RegsM.bind fetch_regsM (fun _ => RegsM.bind fetch_regsM (fun _ =>
    RegsM.bind (rdM_regsM _) (fun _ => ?_)))
  exact RegsM.ite (RegsM.bind (setTa_regsM _) (fun _ => RegsM.ite (rdM_regsM _) (RegsM.pure ())))
    (setTa_regsM _)

theorem mIxw_regsM : RegsM NesMario.mIxw := by
  unfold NesMario.mIxw
  exact RegsM.bind fetch_regsM (fun _ => RegsM.bind (rdM_regsM _) (fun _ =>
    RegsM.getRaw _ (fun _ => RegsM.bind (rd_regsM _) (fun _ =>
      RegsM.bind (rd_regsM _) (fun _ => setTa_regsM _)))))

theorem mIy_regsM (fix : Bool) : RegsM (NesMario.mIy fix) := by
  unfold NesMario.mIy
  refine RegsM.bind fetch_regsM (fun _ => RegsM.bind (rd_regsM _) (fun _ =>
    RegsM.getRaw _ (fun _ => RegsM.bind (rd_regsM _) (fun _ =>
      RegsM.bind (rdM_regsM _) (fun _ => ?_)))))
  exact RegsM.ite (RegsM.bind (setTa_regsM _) (fun _ => RegsM.ite (rdM_regsM _) (RegsM.pure ())))
    (setTa_regsM _)

theorem mZi_regsM (i : UInt8) : RegsM (NesMario.mZi i) := by
  unfold NesMario.mZi
  exact RegsM.bind fetch_regsM (fun _ => RegsM.bind (rdM_regsM _) (fun _ => setTa_regsM _))

theorem addr_regsM (md : Mode) : RegsM (NesMario.addr md) := by
  cases md <;> unfold NesMario.addr
  · exact RegsM.bind mAbw_regsM (fun _ => RegsM.bind getTa_regsM rdM_regsM)
  · exact mAbw_regsM
  · exact RegsM.getRaw _ (fun _ => rdM_regsM _)
  · exact RegsM.getRaw _ (fun s => RegsM.bind (mAbsIdx_regsM s.x false) (fun _ =>
      RegsM.bind getTa_regsM rdM_regsM))
  · exact RegsM.getRaw _ (fun s => mAbsIdx_regsM s.x true)
  · exact RegsM.getRaw _ (fun s => mAbsIdx_regsM s.x false)
  · exact RegsM.getRaw _ (fun s => RegsM.bind (mAbsIdx_regsM s.y false) (fun _ =>
      RegsM.bind getTa_regsM rdM_regsM))
  · exact RegsM.getRaw _ (fun s => mAbsIdx_regsM s.y true)
  · exact RegsM.getRaw _ (fun s => mAbsIdx_regsM s.y false)
  · exact RegsM.bind fetch_regsM setRm_regsM
  · exact RegsM.getRaw _ (fun _ => rdM_regsM _)
  · exact RegsM.bind fetch_regsM (fun _ => RegsM.bind fetch_regsM (fun _ =>
      RegsM.bind (rd_regsM _) (fun _ => RegsM.bind (rd_regsM _) (fun _ => setTa_regsM _))))
  · exact RegsM.bind mIxw_regsM (fun _ => RegsM.bind getTa_regsM rdM_regsM)
  · exact mIxw_regsM
  · exact RegsM.bind (mIy_regsM false) (fun _ => RegsM.bind getTa_regsM rdM_regsM)
  · exact mIy_regsM true
  · exact mIy_regsM false
  · exact RegsM.bind fetch_regsM (fun _ => setTa_regsM _)
  · exact RegsM.bind fetch_regsM (fun _ => RegsM.bind (setTa_regsM _) (fun _ =>
      RegsM.bind getTa_regsM rdM_regsM))
  · exact RegsM.bind fetch_regsM (fun _ => setTa_regsM _)
  · exact RegsM.getRaw _ (fun s => RegsM.bind (mZi_regsM s.x) (fun _ =>
      RegsM.bind getTa_regsM rdM_regsM))
  · exact RegsM.getRaw _ (fun s => mZi_regsM s.x)
  · exact RegsM.getRaw _ (fun s => RegsM.bind (mZi_regsM s.y) (fun _ =>
      RegsM.bind getTa_regsM rdM_regsM))
  · exact RegsM.getRaw _ (fun s => mZi_regsM s.y)

@[simp] theorem addr_run_a (md : Mode) (n : Nes) : ((NesMario.addr md).run n).2.a = n.a :=
  ((cpuRegs_eq_iff _ _).mp (addr_regsM md n)).1
@[simp] theorem addr_run_x (md : Mode) (n : Nes) : ((NesMario.addr md).run n).2.x = n.x :=
  ((cpuRegs_eq_iff _ _).mp (addr_regsM md n)).2.1
@[simp] theorem addr_run_y (md : Mode) (n : Nes) : ((NesMario.addr md).run n).2.y = n.y :=
  ((cpuRegs_eq_iff _ _).mp (addr_regsM md n)).2.2.1
@[simp] theorem addr_run_p (md : Mode) (n : Nes) : ((NesMario.addr md).run n).2.p = n.p :=
  ((cpuRegs_eq_iff _ _).mp (addr_regsM md n)).2.2.2

/-! ## Part C: Exact addressing `ta` / `rm` operand projections -/

theorem addr_imm_rm (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000) :
    ((NesMario.addr .imm).run n).2.rm = Static.romByteAt n.pc := by
  unfold NesMario.addr
  rw [StateT.run_bind, bindId]
  change (NesMario.fetch.run n).1 = Static.romByteAt n.pc
  exact Static.fetch_eq_romByteAt n hpc hprg

theorem addr_zpw_ta (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000) :
    ((NesMario.addr .zpw).run n).2.ta = (Static.romByteAt n.pc).toUInt16 := by
  unfold NesMario.addr
  rw [StateT.run_bind, bindId]
  change (NesMario.fetch.run n).1.toUInt16 = (Static.romByteAt n.pc).toUInt16
  rw [Static.fetch_eq_romByteAt n hpc hprg]

theorem mAbw_ta_rom (n : Nes) (hprg : n.prg = smbPrg)
    (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) :
    (NesMario.mAbw.run n).2.ta = Static.romWordAt n.pc := by
  rw [mAbw_ta]
  have h1 := Static.fetch_eq_romByteAt n hpc0 hprg
  have h2 := Static.fetch_eq_romByteAt (NesMario.fetch.run n).2
    (by simpa [fetch_run_pc] using hpc1) (by rw [fetch_run_prg, hprg])
  rw [h1, h2]
  simp [Static.romWordAt]

theorem addr_abw_ta_rom (n : Nes) (hprg : n.prg = smbPrg)
    (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) :
    ((NesMario.addr .abw).run n).2.ta = Static.romWordAt n.pc :=
  mAbw_ta_rom n hprg hpc0 hpc1

theorem addr_abr_ta_rom (n : Nes) (hprg : n.prg = smbPrg)
    (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) :
    ((NesMario.addr .abr).run n).2.ta = Static.romWordAt n.pc := by
  unfold NesMario.addr
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId]
  change ((NesMario.rdM _).run (NesMario.mAbw.run n).2).2.ta = Static.romWordAt n.pc
  change (busRead (NesMario.mAbw.run n).2 _).1.ta = Static.romWordAt n.pc
  rw [busRead_ta]
  exact mAbw_ta_rom n hprg hpc0 hpc1

theorem addr_abr_rm_ram (n : Nes) (hprg : n.prg = smbPrg)
    (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (ha : Static.romWordAt n.pc < 0x2000) :
    ((NesMario.addr .abr).run n).2.rm =
      n.ram.get! (Static.romWordAt n.pc &&& 0x7FF).toNat := by
  unfold NesMario.addr
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId]
  let m1 := (NesMario.mAbw.run n).2
  have hta : m1.ta = Static.romWordAt n.pc := mAbw_ta_rom n hprg hpc0 hpc1
  have hram : m1.ram = n.ram := mAbw_ramM n
  have hm : ((NesMario.getTa).run m1).1 = Static.romWordAt n.pc := hta
  change ((NesMario.rdM m1.ta).run m1).2.rm = _
  unfold NesMario.rdM NesMario.setRm
  rw [StateT.run_bind, bindId]
  change ((NesMario.rd m1.ta).run m1).1 = _
  rw [hta, rd_ram_val _ _ ha, hram]

/-! ## Part D: Status-flag tests for comparisons and zero-branches -/

theorem setFlag_N_Z_test (p : UInt8) (b : Bool) :
    (setFlag p Flag.N b &&& Flag.Z != 0) = (p &&& Flag.Z != 0) := by
  cases b <;> revert p <;> decide

theorem setFlag_Z_test (p : UInt8) (b : Bool) :
    (setFlag p Flag.Z b &&& Flag.Z != 0) = b := by
  cases b <;> revert p <;> decide

theorem setFlag_C_Z_test (p : UInt8) (b : Bool) :
    (setFlag p Flag.C b &&& Flag.Z != 0) = (p &&& Flag.Z != 0) := by
  cases b <;> revert p <;> decide

theorem setNZ_Z_test (p v : UInt8) :
    (setNZ p v &&& Flag.Z != 0) = (v == 0) := by
  unfold setNZ
  rw [setFlag_N_Z_test, setFlag_Z_test]

theorem uint8_sub_eq_zero (a b : UInt8) : (a - b == 0) = (a == b) := by
  by_cases h : a = b
  · subst h
    simp
  · have h1 : (a == b) = false := beq_false_of_ne h
    have h2 : (a - b == 0) = false := by
      apply beq_false_of_ne
      intro h0
      apply h
      calc
        a = (a - b) + b := (UInt8.sub_add_cancel a b).symm
        _ = 0 + b := by rw [h0]
        _ = b := UInt8.zero_add b
    rw [h1, h2]

/-! ## Part E: Exact single-tick `cpuTick` lemmas for route-writer blocks -/

/-- A `cpuTick` is clean when the CPU is unfrozen and no final NMI/IRQ fires. -/
def TickClean (n : Nes) : Prop :=
  n.frozen = false ∧
    let p := opTable[(NesMario.fetch.run n).1.toNat]!
    (((do let _ ← NesMario.fetch; NesMario.addr p.2; NesMario.exec p.1).run n).2).nmiDelay = false

private theorem decode_at_rom (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (mn : Mn) (md : Mode)
    (hop_st : opTable[(Static.romByteAt n.pc).toNat]! = (mn, md)) :
    (opTable[(NesMario.fetch.run n).1.toNat]!).1 = mn ∧
      (opTable[(NesMario.fetch.run n).1.toNat]!).2 = md := by
  have hf := Static.fetch_eq_romByteAt n hpc hprg
  have hpair : opTable[(NesMario.fetch.run n).1.toNat]! = (mn, md) := by
    rw [hf, hop_st]
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

private theorem nmi_of_clean (n : Nes) (hclean : TickClean n) (mn : Mn) (md : Mode)
    (hop : (opTable[(NesMario.fetch.run n).1.toNat]!).1 = mn)
    (hod : (opTable[(NesMario.fetch.run n).1.toNat]!).2 = md) :
    (((do let _ ← NesMario.fetch; NesMario.addr md; NesMario.exec mn).run n).2).nmiDelay = false := by
  simpa [hop, hod] using hclean.2

theorem cpuTick_pure_linear (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hclean : TickClean n) (mn : Mn) (md : Mode)
    (hlin : LinearMn mn = true) (hpure : Bounds.RoutePureMn mn = true)
    (hop_st : opTable[(Static.romByteAt n.pc).toNat]! = (mn, md)) :
    (NesMario.cpuTick.run n).2.pc = n.pc + Static.modeLength md ∧
      (NesMario.cpuTick.run n).2.ram = n.ram ∧
      (NesMario.cpuTick.run n).2.prg = n.prg := by
  obtain ⟨hop, hod⟩ := decode_at_rom n hprg hpc mn md hop_st
  have hnmi := nmi_of_clean n hclean mn md hop hod
  refine ⟨?_, ?_, cpuTick_prg n⟩
  · rw [Static.linear_cpuTick_pc n mn md hlin hclean.1 hop hod hnmi, Static.linearNextPc_eq]
  · rw [cpuTick_run_core n mn md hclean.1 hop hod hnmi]
    rw [Bounds.exec_ram_of_routePure mn hpure, addr_run_ram, fetch_run_ram]

theorem cpuTick_lda_imm (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hclean : TickClean n)
    (hbyte : Static.romByteAt n.pc = 0xA9) :
    (NesMario.cpuTick.run n).2.pc = n.pc + 2 ∧
      (NesMario.cpuTick.run n).2.ram = n.ram ∧
      (NesMario.cpuTick.run n).2.prg = n.prg ∧
      (NesMario.cpuTick.run n).2.a = Static.romByteAt (n.pc + 1) ∧
      (NesMario.cpuTick.run n).2.x = n.x ∧
      (NesMario.cpuTick.run n).2.y = n.y ∧
      (NesMario.cpuTick.run n).2.p = setNZ n.p (Static.romByteAt (n.pc + 1)) := by
  have hop_st : opTable[(Static.romByteAt n.pc).toNat]! = (.LDA, .imm) := by
    rw [hbyte]; rfl
  obtain ⟨hop, hod⟩ := decode_at_rom n hprg hpc .LDA .imm hop_st
  have hnmi := nmi_of_clean n hclean .LDA .imm hop hod
  have hpc_eq := Static.linear_cpuTick_pc n .LDA .imm rfl hclean.1 hop hod hnmi
  rw [Static.linearNextPc_eq] at hpc_eq
  change (NesMario.cpuTick.run n).2.pc = n.pc + 2 at hpc_eq
  rw [cpuTick_run_core n .LDA .imm hclean.1 hop hod hnmi]
  let m1 := ((NesMario.addr .imm).run (NesMario.fetch.run n).2).2
  have hrm : m1.rm = Static.romByteAt (n.pc + 1) := by
    simpa [m1, fetch_run_pc] using
      addr_imm_rm (NesMario.fetch.run n).2 (by rw [fetch_run_prg, hprg])
        (by simpa [fetch_run_pc] using hpc1)
  have hram : m1.ram = n.ram := by simp [m1]
  have hx : m1.x = n.x := by simp [m1]
  have hy : m1.y = n.y := by simp [m1]
  have hp : m1.p = n.p := by simp [m1]
  have hprg1 : m1.prg = n.prg := by simp [m1, addr_prg]
  have hex : ((NesMario.exec .LDA).run m1).2.ram = m1.ram ∧
      ((NesMario.exec .LDA).run m1).2.prg = m1.prg ∧
      ((NesMario.exec .LDA).run m1).2.a = m1.rm ∧
      ((NesMario.exec .LDA).run m1).2.x = m1.x ∧
      ((NesMario.exec .LDA).run m1).2.y = m1.y ∧
      ((NesMario.exec .LDA).run m1).2.p = setNZ m1.p m1.rm := by
    simp [NesMario.exec, setA, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId]
  refine ⟨by rw [← cpuTick_run_core n .LDA .imm hclean.1 hop hod hnmi]; exact hpc_eq,
    hex.1.trans hram, hex.2.1.trans hprg1, hex.2.2.1.trans hrm,
    hex.2.2.2.1.trans hx, hex.2.2.2.2.1.trans hy, by rw [hex.2.2.2.2.2, hp, hrm]⟩

theorem cpuTick_ldx_imm (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hclean : TickClean n)
    (hbyte : Static.romByteAt n.pc = 0xA2) :
    (NesMario.cpuTick.run n).2.pc = n.pc + 2 ∧
      (NesMario.cpuTick.run n).2.ram = n.ram ∧
      (NesMario.cpuTick.run n).2.prg = n.prg ∧
      (NesMario.cpuTick.run n).2.a = n.a ∧
      (NesMario.cpuTick.run n).2.x = Static.romByteAt (n.pc + 1) ∧
      (NesMario.cpuTick.run n).2.y = n.y ∧
      (NesMario.cpuTick.run n).2.p = setNZ n.p (Static.romByteAt (n.pc + 1)) := by
  have hop_st : opTable[(Static.romByteAt n.pc).toNat]! = (.LDX, .imm) := by
    rw [hbyte]; rfl
  obtain ⟨hop, hod⟩ := decode_at_rom n hprg hpc .LDX .imm hop_st
  have hnmi := nmi_of_clean n hclean .LDX .imm hop hod
  have hpc_eq := Static.linear_cpuTick_pc n .LDX .imm rfl hclean.1 hop hod hnmi
  rw [Static.linearNextPc_eq] at hpc_eq
  change (NesMario.cpuTick.run n).2.pc = n.pc + 2 at hpc_eq
  rw [cpuTick_run_core n .LDX .imm hclean.1 hop hod hnmi]
  let m1 := ((NesMario.addr .imm).run (NesMario.fetch.run n).2).2
  have hrm : m1.rm = Static.romByteAt (n.pc + 1) := by
    simpa [m1, fetch_run_pc] using
      addr_imm_rm (NesMario.fetch.run n).2 (by rw [fetch_run_prg, hprg])
        (by simpa [fetch_run_pc] using hpc1)
  have hram : m1.ram = n.ram := by simp [m1]
  have ha : m1.a = n.a := by simp [m1]
  have hy : m1.y = n.y := by simp [m1]
  have hp : m1.p = n.p := by simp [m1]
  have hprg1 : m1.prg = n.prg := by simp [m1, addr_prg]
  have hex : ((NesMario.exec .LDX).run m1).2.ram = m1.ram ∧
      ((NesMario.exec .LDX).run m1).2.prg = m1.prg ∧
      ((NesMario.exec .LDX).run m1).2.a = m1.a ∧
      ((NesMario.exec .LDX).run m1).2.x = m1.rm ∧
      ((NesMario.exec .LDX).run m1).2.y = m1.y ∧
      ((NesMario.exec .LDX).run m1).2.p = setNZ m1.p m1.rm := by
    simp [NesMario.exec, setX, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId]
  refine ⟨by rw [← cpuTick_run_core n .LDX .imm hclean.1 hop hod hnmi]; exact hpc_eq,
    hex.1.trans hram, hex.2.1.trans hprg1, hex.2.2.1.trans ha,
    hex.2.2.2.1.trans hrm, hex.2.2.2.2.1.trans hy, by rw [hex.2.2.2.2.2, hp, hrm]⟩

theorem cpuTick_lda_abr_ram (n : Nes) (hprg : n.prg = smbPrg)
    (hpc : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000)
    (hclean : TickClean n) (hbyte : Static.romByteAt n.pc = 0xAD)
    (hlt : Static.romWordAt (n.pc + 1) < 0x2000) :
    (NesMario.cpuTick.run n).2.pc = n.pc + 3 ∧
      (NesMario.cpuTick.run n).2.ram = n.ram ∧
      (NesMario.cpuTick.run n).2.prg = n.prg ∧
      (NesMario.cpuTick.run n).2.a = n.ram.get! (Static.romWordAt (n.pc + 1) &&& 0x7FF).toNat ∧
      (NesMario.cpuTick.run n).2.x = n.x ∧
      (NesMario.cpuTick.run n).2.y = n.y ∧
      (NesMario.cpuTick.run n).2.p =
        setNZ n.p (n.ram.get! (Static.romWordAt (n.pc + 1) &&& 0x7FF).toNat) := by
  have hop_st : opTable[(Static.romByteAt n.pc).toNat]! = (.LDA, .abr) := by
    rw [hbyte]; rfl
  obtain ⟨hop, hod⟩ := decode_at_rom n hprg hpc .LDA .abr hop_st
  have hnmi := nmi_of_clean n hclean .LDA .abr hop hod
  have hpc_eq := Static.linear_cpuTick_pc n .LDA .abr rfl hclean.1 hop hod hnmi
  rw [Static.linearNextPc_eq] at hpc_eq
  change (NesMario.cpuTick.run n).2.pc = n.pc + 3 at hpc_eq
  rw [cpuTick_run_core n .LDA .abr hclean.1 hop hod hnmi]
  let m1 := ((NesMario.addr .abr).run (NesMario.fetch.run n).2).2
  have hrm : m1.rm = n.ram.get! (Static.romWordAt (n.pc + 1) &&& 0x7FF).toNat := by
    simpa [m1, fetch_run_pc, fetch_run_ram] using
      addr_abr_rm_ram (NesMario.fetch.run n).2 (by rw [fetch_run_prg, hprg])
        (by simpa [fetch_run_pc] using hpc1)
        (by simpa [fetch_run_pc, UInt16.add_assoc] using hpc2)
        (by simpa [fetch_run_pc] using hlt)
  have hram : m1.ram = n.ram := by simp [m1]
  have hx : m1.x = n.x := by simp [m1]
  have hy : m1.y = n.y := by simp [m1]
  have hp : m1.p = n.p := by simp [m1]
  have hprg1 : m1.prg = n.prg := by simp [m1, addr_prg]
  have hex : ((NesMario.exec .LDA).run m1).2.ram = m1.ram ∧
      ((NesMario.exec .LDA).run m1).2.prg = m1.prg ∧
      ((NesMario.exec .LDA).run m1).2.a = m1.rm ∧
      ((NesMario.exec .LDA).run m1).2.x = m1.x ∧
      ((NesMario.exec .LDA).run m1).2.y = m1.y ∧
      ((NesMario.exec .LDA).run m1).2.p = setNZ m1.p m1.rm := by
    simp [NesMario.exec, setA, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId]
  refine ⟨by rw [← cpuTick_run_core n .LDA .abr hclean.1 hop hod hnmi]; exact hpc_eq,
    hex.1.trans hram, hex.2.1.trans hprg1, hex.2.2.1.trans hrm,
    hex.2.2.2.1.trans hx, hex.2.2.2.2.1.trans hy, by rw [hex.2.2.2.2.2, hp, hrm]⟩

theorem cpuTick_cmp_imm (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hclean : TickClean n)
    (hbyte : Static.romByteAt n.pc = 0xC9) :
    (NesMario.cpuTick.run n).2.pc = n.pc + 2 ∧
      (NesMario.cpuTick.run n).2.ram = n.ram ∧
      (NesMario.cpuTick.run n).2.prg = n.prg ∧
      (NesMario.cpuTick.run n).2.a = n.a ∧
      (NesMario.cpuTick.run n).2.x = n.x ∧
      (NesMario.cpuTick.run n).2.y = n.y ∧
      (NesMario.cpuTick.run n).2.p =
        setNZ (setFlag n.p Flag.C (n.a >= Static.romByteAt (n.pc + 1)))
          (n.a - Static.romByteAt (n.pc + 1)) := by
  have hop_st : opTable[(Static.romByteAt n.pc).toNat]! = (.CMP, .imm) := by
    rw [hbyte]; rfl
  obtain ⟨hop, hod⟩ := decode_at_rom n hprg hpc .CMP .imm hop_st
  have hnmi := nmi_of_clean n hclean .CMP .imm hop hod
  have hpc_eq := Static.linear_cpuTick_pc n .CMP .imm rfl hclean.1 hop hod hnmi
  rw [Static.linearNextPc_eq] at hpc_eq
  change (NesMario.cpuTick.run n).2.pc = n.pc + 2 at hpc_eq
  rw [cpuTick_run_core n .CMP .imm hclean.1 hop hod hnmi]
  let m1 := ((NesMario.addr .imm).run (NesMario.fetch.run n).2).2
  have hrm : m1.rm = Static.romByteAt (n.pc + 1) := by
    simpa [m1, fetch_run_pc] using
      addr_imm_rm (NesMario.fetch.run n).2 (by rw [fetch_run_prg, hprg])
        (by simpa [fetch_run_pc] using hpc1)
  have hram : m1.ram = n.ram := by simp [m1]
  have ha : m1.a = n.a := by simp [m1]
  have hx : m1.x = n.x := by simp [m1]
  have hy : m1.y = n.y := by simp [m1]
  have hp : m1.p = n.p := by simp [m1]
  have hprg1 : m1.prg = n.prg := by simp [m1, addr_prg]
  have hex : ((NesMario.exec .CMP).run m1).2.ram = m1.ram ∧
      ((NesMario.exec .CMP).run m1).2.prg = m1.prg ∧
      ((NesMario.exec .CMP).run m1).2.a = m1.a ∧
      ((NesMario.exec .CMP).run m1).2.x = m1.x ∧
      ((NesMario.exec .CMP).run m1).2.y = m1.y ∧
      ((NesMario.exec .CMP).run m1).2.p =
        setNZ (setFlag m1.p Flag.C (m1.a >= m1.rm)) (m1.a - m1.rm) := by
    simp [NesMario.exec, cmp, modP, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId]
  refine ⟨by rw [← cpuTick_run_core n .CMP .imm hclean.1 hop hod hnmi]; exact hpc_eq,
    hex.1.trans hram, hex.2.1.trans hprg1, hex.2.2.1.trans ha,
    hex.2.2.2.1.trans hx, hex.2.2.2.2.1.trans hy, by rw [hex.2.2.2.2.2, hp, ha, hrm]⟩

theorem cpuTick_sta_abw_ram (n : Nes) (hprg : n.prg = smbPrg)
    (hpc : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000)
    (hclean : TickClean n) (hbyte : Static.romByteAt n.pc = 0x8D)
    (hlt : Static.romWordAt (n.pc + 1) < 0x2000) :
    (NesMario.cpuTick.run n).2.pc = n.pc + 3 ∧
      (NesMario.cpuTick.run n).2.ram = n.ram.set! (Static.romWordAt (n.pc + 1) &&& 0x7FF).toNat n.a ∧
      (NesMario.cpuTick.run n).2.prg = n.prg ∧
      (NesMario.cpuTick.run n).2.a = n.a ∧
      (NesMario.cpuTick.run n).2.x = n.x ∧
      (NesMario.cpuTick.run n).2.y = n.y := by
  have hop_st : opTable[(Static.romByteAt n.pc).toNat]! = (.STA, .abw) := by
    rw [hbyte]; rfl
  obtain ⟨hop, hod⟩ := decode_at_rom n hprg hpc .STA .abw hop_st
  have hnmi := nmi_of_clean n hclean .STA .abw hop hod
  have hpc_eq := Static.linear_cpuTick_pc n .STA .abw rfl hclean.1 hop hod hnmi
  rw [Static.linearNextPc_eq] at hpc_eq
  change (NesMario.cpuTick.run n).2.pc = n.pc + 3 at hpc_eq
  rw [cpuTick_run_core n .STA .abw hclean.1 hop hod hnmi]
  let m1 := ((NesMario.addr .abw).run (NesMario.fetch.run n).2).2
  have hta : m1.ta = Static.romWordAt (n.pc + 1) := by
    simpa [m1, fetch_run_pc] using
      addr_abw_ta_rom (NesMario.fetch.run n).2 (by rw [fetch_run_prg, hprg])
        (by simpa [fetch_run_pc] using hpc1)
        (by simpa [fetch_run_pc, UInt16.add_assoc] using hpc2)
  have hram : m1.ram = n.ram := by simp [m1]
  have ha : m1.a = n.a := by simp [m1]
  have hx : m1.x = n.x := by simp [m1]
  have hy : m1.y = n.y := by simp [m1]
  have hprg1 : m1.prg = n.prg := by simp [m1, addr_prg]
  have hex : ((NesMario.exec .STA).run m1).2 = rawWrite m1 m1.ta m1.a := by
    simp [NesMario.exec, getTa, wr, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId]
  have hram' : ((NesMario.exec .STA).run m1).2.ram =
      n.ram.set! (Static.romWordAt (n.pc + 1) &&& 0x7FF).toNat n.a := by
    rw [hex, rawWrite_ram, hta, hram, ha]
    simp only [hlt, ↓reduceIte]
  refine ⟨by rw [← cpuTick_run_core n .STA .abw hclean.1 hop hod hnmi]; exact hpc_eq,
    hram', by rw [hex, rawWrite_prg, hprg1], by rw [hex, rawWrite_a, ha],
    by rw [hex, rawWrite_x, hx], by rw [hex, rawWrite_y, hy]⟩

theorem cpuTick_stx_abw_ram (n : Nes) (hprg : n.prg = smbPrg)
    (hpc : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000)
    (hclean : TickClean n) (hbyte : Static.romByteAt n.pc = 0x8E)
    (hlt : Static.romWordAt (n.pc + 1) < 0x2000) :
    (NesMario.cpuTick.run n).2.pc = n.pc + 3 ∧
      (NesMario.cpuTick.run n).2.ram = n.ram.set! (Static.romWordAt (n.pc + 1) &&& 0x7FF).toNat n.x ∧
      (NesMario.cpuTick.run n).2.prg = n.prg ∧
      (NesMario.cpuTick.run n).2.a = n.a ∧
      (NesMario.cpuTick.run n).2.x = n.x ∧
      (NesMario.cpuTick.run n).2.y = n.y := by
  have hop_st : opTable[(Static.romByteAt n.pc).toNat]! = (.STX, .abw) := by
    rw [hbyte]; rfl
  obtain ⟨hop, hod⟩ := decode_at_rom n hprg hpc .STX .abw hop_st
  have hnmi := nmi_of_clean n hclean .STX .abw hop hod
  have hpc_eq := Static.linear_cpuTick_pc n .STX .abw rfl hclean.1 hop hod hnmi
  rw [Static.linearNextPc_eq] at hpc_eq
  change (NesMario.cpuTick.run n).2.pc = n.pc + 3 at hpc_eq
  rw [cpuTick_run_core n .STX .abw hclean.1 hop hod hnmi]
  let m1 := ((NesMario.addr .abw).run (NesMario.fetch.run n).2).2
  have hta : m1.ta = Static.romWordAt (n.pc + 1) := by
    simpa [m1, fetch_run_pc] using
      addr_abw_ta_rom (NesMario.fetch.run n).2 (by rw [fetch_run_prg, hprg])
        (by simpa [fetch_run_pc] using hpc1)
        (by simpa [fetch_run_pc, UInt16.add_assoc] using hpc2)
  have hram : m1.ram = n.ram := by simp [m1]
  have ha : m1.a = n.a := by simp [m1]
  have hx : m1.x = n.x := by simp [m1]
  have hy : m1.y = n.y := by simp [m1]
  have hprg1 : m1.prg = n.prg := by simp [m1, addr_prg]
  have hex : ((NesMario.exec .STX).run m1).2 = rawWrite m1 m1.ta m1.x := by
    simp [NesMario.exec, getTa, wr, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId]
  have hram' : ((NesMario.exec .STX).run m1).2.ram =
      n.ram.set! (Static.romWordAt (n.pc + 1) &&& 0x7FF).toNat n.x := by
    rw [hex, rawWrite_ram, hta, hram, hx]
    simp only [hlt, ↓reduceIte]
  refine ⟨by rw [← cpuTick_run_core n .STX .abw hclean.1 hop hod hnmi]; exact hpc_eq,
    hram', by rw [hex, rawWrite_prg, hprg1], by rw [hex, rawWrite_a, ha],
    by rw [hex, rawWrite_x, hx], by rw [hex, rawWrite_y, hy]⟩

theorem cpuTick_sty_abw_ram (n : Nes) (hprg : n.prg = smbPrg)
    (hpc : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000)
    (hclean : TickClean n) (hbyte : Static.romByteAt n.pc = 0x8C)
    (hlt : Static.romWordAt (n.pc + 1) < 0x2000) :
    (NesMario.cpuTick.run n).2.pc = n.pc + 3 ∧
      (NesMario.cpuTick.run n).2.ram = n.ram.set! (Static.romWordAt (n.pc + 1) &&& 0x7FF).toNat n.y ∧
      (NesMario.cpuTick.run n).2.prg = n.prg ∧
      (NesMario.cpuTick.run n).2.a = n.a ∧
      (NesMario.cpuTick.run n).2.x = n.x ∧
      (NesMario.cpuTick.run n).2.y = n.y := by
  have hop_st : opTable[(Static.romByteAt n.pc).toNat]! = (.STY, .abw) := by
    rw [hbyte]; rfl
  obtain ⟨hop, hod⟩ := decode_at_rom n hprg hpc .STY .abw hop_st
  have hnmi := nmi_of_clean n hclean .STY .abw hop hod
  have hpc_eq := Static.linear_cpuTick_pc n .STY .abw rfl hclean.1 hop hod hnmi
  rw [Static.linearNextPc_eq] at hpc_eq
  change (NesMario.cpuTick.run n).2.pc = n.pc + 3 at hpc_eq
  rw [cpuTick_run_core n .STY .abw hclean.1 hop hod hnmi]
  let m1 := ((NesMario.addr .abw).run (NesMario.fetch.run n).2).2
  have hta : m1.ta = Static.romWordAt (n.pc + 1) := by
    simpa [m1, fetch_run_pc] using
      addr_abw_ta_rom (NesMario.fetch.run n).2 (by rw [fetch_run_prg, hprg])
        (by simpa [fetch_run_pc] using hpc1)
        (by simpa [fetch_run_pc, UInt16.add_assoc] using hpc2)
  have hram : m1.ram = n.ram := by simp [m1]
  have ha : m1.a = n.a := by simp [m1]
  have hx : m1.x = n.x := by simp [m1]
  have hy : m1.y = n.y := by simp [m1]
  have hprg1 : m1.prg = n.prg := by simp [m1, addr_prg]
  have hex : ((NesMario.exec .STY).run m1).2 = rawWrite m1 m1.ta m1.y := by
    simp [NesMario.exec, getTa, wr, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId]
  have hram' : ((NesMario.exec .STY).run m1).2.ram =
      n.ram.set! (Static.romWordAt (n.pc + 1) &&& 0x7FF).toNat n.y := by
    rw [hex, rawWrite_ram, hta, hram, hy]
    simp only [hlt, ↓reduceIte]
  refine ⟨by rw [← cpuTick_run_core n .STY .abw hclean.1 hop hod hnmi]; exact hpc_eq,
    hram', by rw [hex, rawWrite_prg, hprg1], by rw [hex, rawWrite_a, ha],
    by rw [hex, rawWrite_x, hx], by rw [hex, rawWrite_y, hy]⟩

theorem cpuTick_sta_zpw (n : Nes) (hprg : n.prg = smbPrg)
    (hpc : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hclean : TickClean n) (hbyte : Static.romByteAt n.pc = 0x85) :
    (NesMario.cpuTick.run n).2.pc = n.pc + 2 ∧
      (NesMario.cpuTick.run n).2.ram = n.ram.set! (Static.romByteAt (n.pc + 1)).toNat n.a ∧
      (NesMario.cpuTick.run n).2.prg = n.prg ∧
      (NesMario.cpuTick.run n).2.a = n.a ∧
      (NesMario.cpuTick.run n).2.x = n.x ∧
      (NesMario.cpuTick.run n).2.y = n.y := by
  have hop_st : opTable[(Static.romByteAt n.pc).toNat]! = (.STA, .zpw) := by
    rw [hbyte]; rfl
  obtain ⟨hop, hod⟩ := decode_at_rom n hprg hpc .STA .zpw hop_st
  have hnmi := nmi_of_clean n hclean .STA .zpw hop hod
  have hpc_eq := Static.linear_cpuTick_pc n .STA .zpw rfl hclean.1 hop hod hnmi
  rw [Static.linearNextPc_eq] at hpc_eq
  change (NesMario.cpuTick.run n).2.pc = n.pc + 2 at hpc_eq
  rw [cpuTick_run_core n .STA .zpw hclean.1 hop hod hnmi]
  let m1 := ((NesMario.addr .zpw).run (NesMario.fetch.run n).2).2
  have hta : m1.ta = (Static.romByteAt (n.pc + 1)).toUInt16 := by
    simpa [m1, fetch_run_pc] using
      addr_zpw_ta (NesMario.fetch.run n).2 (by rw [fetch_run_prg, hprg])
        (by simpa [fetch_run_pc] using hpc1)
  have hlt : (Static.romByteAt (n.pc + 1)).toUInt16 < 0x2000 := by
    have hb : (Static.romByteAt (n.pc + 1)).toUInt16.toNat < 256 := by
      simp [(Static.romByteAt (n.pc + 1)).toNat_lt]
    rw [UInt16.lt_iff_toNat_lt]
    simp only [UInt16.toNat_ofNat]
    omega
  have hand : ((Static.romByteAt (n.pc + 1)).toUInt16 &&& 0x7FF).toNat =
      (Static.romByteAt (n.pc + 1)).toNat := by
    have hel : ∀ b : UInt8, (b.toUInt16 &&& 0x7FF).toNat = b.toNat := by
      intro b; revert b; decide
    exact hel _
  have hram : m1.ram = n.ram := by simp [m1]
  have ha : m1.a = n.a := by simp [m1]
  have hx : m1.x = n.x := by simp [m1]
  have hy : m1.y = n.y := by simp [m1]
  have hprg1 : m1.prg = n.prg := by simp [m1, addr_prg]
  have hex : ((NesMario.exec .STA).run m1).2 = rawWrite m1 m1.ta m1.a := by
    simp [NesMario.exec, getTa, wr, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId]
  have hram' : ((NesMario.exec .STA).run m1).2.ram =
      n.ram.set! (Static.romByteAt (n.pc + 1)).toNat n.a := by
    rw [hex, rawWrite_ram, hta, hram, ha, hand]
    simp only [hlt, ↓reduceIte]
  refine ⟨by rw [← cpuTick_run_core n .STA .zpw hclean.1 hop hod hnmi]; exact hpc_eq,
    hram', by rw [hex, rawWrite_prg, hprg1], by rw [hex, rawWrite_a, ha],
    by rw [hex, rawWrite_x, hx], by rw [hex, rawWrite_y, hy]⟩

theorem cpuTick_inc_abr_ram (n : Nes) (hprg : n.prg = smbPrg) (hsize : n.ram.size = 0x800)
    (hpc : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000)
    (hclean : TickClean n) (hbyte : Static.romByteAt n.pc = 0xEE)
    (hlt : Static.romWordAt (n.pc + 1) < 0x2000) :
    (NesMario.cpuTick.run n).2.pc = n.pc + 3 ∧
      (NesMario.cpuTick.run n).2.ram =
        n.ram.set! (Static.romWordAt (n.pc + 1) &&& 0x7FF).toNat
          (n.ram.get! (Static.romWordAt (n.pc + 1) &&& 0x7FF).toNat + 1) ∧
      (NesMario.cpuTick.run n).2.prg = n.prg := by
  have hop_st : opTable[(Static.romByteAt n.pc).toNat]! = (.INC, .abr) := by
    rw [hbyte]; rfl
  obtain ⟨hop, hod⟩ := decode_at_rom n hprg hpc .INC .abr hop_st
  have hnmi := nmi_of_clean n hclean .INC .abr hop hod
  have hpc_eq := Static.linear_cpuTick_pc n .INC .abr rfl hclean.1 hop hod hnmi
  rw [Static.linearNextPc_eq] at hpc_eq
  change (NesMario.cpuTick.run n).2.pc = n.pc + 3 at hpc_eq
  have hprg' : (NesMario.cpuTick.run n).2.prg = n.prg := cpuTick_prg n
  rw [cpuTick_run_core n .INC .abr hclean.1 hop hod hnmi]
  let m1 := ((NesMario.addr .abr).run (NesMario.fetch.run n).2).2
  have hta : m1.ta = Static.romWordAt (n.pc + 1) := by
    simpa [m1, fetch_run_pc] using
      addr_abr_ta_rom (NesMario.fetch.run n).2 (by rw [fetch_run_prg, hprg])
        (by simpa [fetch_run_pc] using hpc1)
        (by simpa [fetch_run_pc, UInt16.add_assoc] using hpc2)
  have hrm : m1.rm = n.ram.get! (Static.romWordAt (n.pc + 1) &&& 0x7FF).toNat := by
    simpa [m1, fetch_run_pc, fetch_run_ram] using
      addr_abr_rm_ram (NesMario.fetch.run n).2 (by rw [fetch_run_prg, hprg])
        (by simpa [fetch_run_pc] using hpc1)
        (by simpa [fetch_run_pc, UInt16.add_assoc] using hpc2)
        (by simpa [fetch_run_pc] using hlt)
  have hram1 : m1.ram = n.ram := by simp [m1]
  have hsize1 : m1.ram.size = 0x800 := by rw [hram1, hsize]
  have hinc := Bounds.exec_inc_ram m1 hsize1
  rw [hta, hrm, hram1] at hinc
  simp only [hlt, ↓reduceIte] at hinc
  exact ⟨by rw [← cpuTick_run_core n .INC .abr hclean.1 hop hod hnmi]; exact hpc_eq,
    hinc, by rw [← cpuTick_run_core n .INC .abr hclean.1 hop hod hnmi]; exact hprg'⟩

theorem cpuTick_branch_exact (n : Nes) (hprg : n.prg = smbPrg)
    (hpc : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hclean : TickClean n) (mn : Mn) (hbr : BranchMn mn = true)
    (hop_st : opTable[(Static.romByteAt n.pc).toNat]! = (mn, .rel)) :
    (NesMario.cpuTick.run n).2.pc =
      (if BranchCond mn n.p then
        n.pc + 2 + Static.signExtend (Static.romByteAt (n.pc + 1))
       else n.pc + 2) ∧
      (NesMario.cpuTick.run n).2.ram = n.ram ∧
      (NesMario.cpuTick.run n).2.prg = n.prg := by
  obtain ⟨hop, hod⟩ := decode_at_rom n hprg hpc mn .rel hop_st
  have hnmi := nmi_of_clean n hclean mn .rel hop hod
  have hpc_br := Static.cpuTick_branch_pc n mn hbr hclean.1 hop hod hnmi
  have hbase_pc : (Static.BranchBase n).pc = n.pc + 2 := Static.branch_base_pc n
  have hbase_ta : (Static.BranchBase n).ta = Static.signExtend (Static.romByteAt (n.pc + 1)) := by
    rw [Static.branch_base_ta, Static.branchOffset_eq n hprg (by simpa [fetch_run_pc] using hpc1)]
  have hbase_p : (Static.BranchBase n).p = n.p := by
    simp [Static.BranchBase]
  have hpc_eq : (NesMario.cpuTick.run n).2.pc =
      (if BranchCond mn n.p then
        n.pc + 2 + Static.signExtend (Static.romByteAt (n.pc + 1))
       else n.pc + 2) := by
    rw [hpc_br]
    dsimp only [Static.branchPcAt]
    rw [hbase_p, hbase_pc, hbase_ta]
  have hram : (NesMario.cpuTick.run n).2.ram = n.ram := by
    rw [cpuTick_run_core n mn .rel hclean.1 hop hod hnmi,
      exec_ram_of_branch mn hbr, addr_run_ram, fetch_run_ram]
  exact ⟨hpc_eq, hram, cpuTick_prg n⟩

end NesMario
