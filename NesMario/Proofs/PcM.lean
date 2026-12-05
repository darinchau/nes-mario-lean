import NesMario.Proofs.Fetch
import NesMario.Proofs.GenBus

/-!
# PC deltas for state-monad computations

`PcM δ f` says that a computation advances the program counter by `δ`. Bus operations
have delta zero; instruction fetch has delta one. This complements `PrgM`: PC changes
are intentional, while PRG ROM remains immutable.
-/

namespace NesMario
open Flag

/-- A computation whose final PC is the input PC plus a fixed UInt16 delta. -/
def PcM {α : Type} (δ : UInt16) (f : M α) : Prop :=
  ∀ n : Nes, (f.run n).2.pc = n.pc + δ

theorem PcM.pure {α : Type} (a : α) : PcM 0 (pure a : M α) := by
  intro n
  simp [StateT.run_pure, UInt16.add_zero]

theorem PcM.bind {α β : Type} {δ η : UInt16} {f : M α} {g : α → M β}
    (hf : PcM δ f) (hg : ∀ a, PcM η (g a)) : PcM (δ + η) (f >>= g) := by
  intro n
  change ((g (f.run n).1).run (f.run n).2).2.pc = n.pc + (δ + η)
  rw [hg, hf]
  exact UInt16.add_assoc _ _ _

theorem PcM.modify {δ : UInt16} {f : Nes → Nes}
    (hf : ∀ n, (f n).pc = n.pc + δ) : PcM δ (modify f) := by
  intro n
  exact hf n

theorem PcM.modifyGet {α : Type} {δ : UInt16} {f : Nes → α × Nes}
    (hf : ∀ n, (f n).2.pc = n.pc + δ) : PcM δ (modifyGet f) := by
  intro n
  exact hf n

theorem PcM.get : PcM 0 (MonadState.get : M Nes) := by
  intro n
  simp [StateT.run_get, UInt16.add_zero]

theorem run_get_value (n : Nes) :
    StateT.run (get : M Nes) n = (n, n) := by rfl

theorem run_get_bind {α : Type} (n : Nes) (f : Nes → M α) :
    StateT.run (do let x ← get; f x) n = StateT.run (f n) n := by
  rw [StateT.run_bind, StateT.run_get]
  rfl

theorem id_pure_flip {α β : Type} (a : α) (f : α → Id β) :
    (f =<< (pure a : Id α)) = f a := by rfl

theorem run_pure_bind {α β : Type} (a : α) (f : α → M β) (n : Nes) :
    StateT.run (do let x ← pure a; f x) n = StateT.run (f a) n := by
  rw [StateT.run_bind, StateT.run_pure]
  rfl

theorem rd_run (n : Nes) (a : UInt16) :
    StateT.run (rd a) n = ((busRead n a).2, (busRead n a).1) := by rfl

theorem wr_run (n : Nes) (a : UInt16) (v : UInt8) :
    StateT.run (wr a v) n = ((), rawWrite n a v) := by rfl

theorem push_run (n : Nes) (v : UInt8) :
    StateT.run (push v) n =
      ((), rawWrite { n with s := n.s - 1 } (0x100 ||| n.s.toUInt16) v) := by
  unfold push
  rfl

theorem rd_pcM (a : UInt16) : PcM 0 (rd a) := by
  intro n
  change (busRead n a).1.pc = n.pc + 0
  simpa using busRead_pc n a

theorem wr_pcM (a : UInt16) (v : UInt8) : PcM 0 (wr a v) := by
  intro n
  change (rawWrite n a v).pc = n.pc + 0
  simpa using rawWrite_pc n a v

theorem setTa_pcM (a : UInt16) : PcM 0 (setTa a) := by
  apply PcM.modify
  intro n
  simp [UInt16.add_zero]

theorem setRm_pcM (v : UInt8) : PcM 0 (setRm v) := by
  apply PcM.modify
  intro n
  simp [UInt16.add_zero]

theorem fetch_pcM : PcM 1 fetch := by
  intro n
  exact fetch_run_pc n

theorem rdM_pcM (a : UInt16) : PcM 0 (rdM a) := by
  unfold rdM
  have h := PcM.bind (rd_pcM a) (fun v => setRm_pcM v)
  simpa using h

theorem getTa_pcM : PcM 0 getTa := by
  intro n
  change n.pc = n.pc + 0
  simp [UInt16.add_zero]

theorem PcM.getField {α : Type} (f : Nes → α) :
    PcM 0 (do let n ← (MonadState.get : M Nes); Pure.pure (f n)) := by
  simpa [UInt16.add_zero] using
    (PcM.bind PcM.get (fun n => PcM.pure (f n)))

theorem modP_pcM (f : UInt8 → UInt8) : PcM 0 (modP f) := by
  intro n
  simp [modP, StateT.run_modify, UInt16.add_zero]

theorem flag_pcM (f : UInt8) : PcM 0 (flag f) := by
  simpa [flag, UInt16.add_zero] using
    (PcM.getField (fun n => n.p &&& f != 0))

theorem rmw_pcM (f : UInt8 → Bool → UInt8 × Option Bool) : PcM 0 (rmw f) := by
  intro n
  simp [rmw, PcM, StateT.run, StateT.run_bind, StateT.run_get, StateT.run_pure,
    StateT.get, StateT.bind, StateT.pure, StateT.modifyGet, StateT.run_modify,
    Bind.bind, Pure.pure, modify, MonadState.get, getThe, MonadStateOf.get,
    MonadStateOf.modifyGet, MonadState.modifyGet, instMonadStateOfMonadStateOf,
    instMonadStateOfStateTOfMonad, getTa, wr, flag, modP, setRm,
    rawWrite_pc, rawRead_pc, busRead_pc, UInt16.add_zero]
  all_goals try split <;> simp_all [rawWrite_pc, rawRead_pc, busRead_pc]

theorem mAbw_pcM : PcM 2 mAbw := by
  have h : PcM (1 + (1 + 0)) mAbw := by
    exact PcM.bind fetch_pcM (fun lo =>
      PcM.bind fetch_pcM (fun hi => setTa_pcM _))
  have hd : (1 + (1 + 0) : UInt16) = 2 := by decide
  rw [← hd]
  exact h

/-- With no freeze and no final NMI, a CPU tick is exactly fetch, addressing, and body. -/
theorem cpuTick_run_core (n : Nes) (mn : Mn) (md : Mode)
    (hfrozen : n.frozen = false)
    (hop : (opTable[(fetch.run n).1.toNat]!).1 = mn)
    (hod : (opTable[(fetch.run n).1.toNat]!).2 = md)
    (hnmi : (((do let _ ← fetch; addr md; exec mn).run n).2).nmiDelay = false) :
    StateT.run cpuTick n =
      StateT.run (exec mn) (StateT.run (addr md) (StateT.run fetch n).2).2 := by
  unfold cpuTick
  rw [StateT.run_bind]
  rw [StateT.run_get]
  rw [bindId]
  simp only [pureId, hfrozen, Bool.false_eq_true, ↓reduceIte]
  rw [StateT.run_bind]
  simp only [bindId]
  rw [hop, hod]
  rw [StateT.run_bind]
  simp only [bindId]
  rw [StateT.run_bind]
  simp only [bindId]
  rw [StateT.run_bind]
  simp only [bindId]
  rw [StateT.run_get]
  simp only [pureId]
  simp only [StateT.run_bind, bindId, pureId] at hnmi ⊢
  simp only [hnmi, Bool.false_eq_true, ↓reduceIte]
  simp only [StateT.run_pure, pureId]
  rfl

def BranchMn : Mn → Bool
  | .BCC | .BCS | .BNE | .BEQ | .BPL | .BMI | .BVC | .BVS => true
  | _ => false

def BranchCond : Mn → UInt8 → Bool
  | .BCC => fun p => !(p &&& C != 0)
  | .BCS => fun p => p &&& C != 0
  | .BNE => fun p => !(p &&& Z != 0)
  | .BEQ => fun p => p &&& Z != 0
  | .BPL => fun p => !(p &&& N != 0)
  | .BMI => fun p => p &&& N != 0
  | .BVC => fun p => !(p &&& V != 0)
  | .BVS => fun p => p &&& V != 0
  | _ => fun _ => false

/-- Every branch mnemonic has the exact generic branch body. -/
theorem exec_branch (mn : Mn) (h : BranchMn mn = true) (n : Nes) :
    StateT.run (exec mn) n = StateT.run (branch (BranchCond mn n.p)) n := by
  cases mn <;> simp [BranchMn] at h ⊢
  all_goals simp [exec, BranchCond, StateT.run, StateT.run_bind,
    StateT.run_get, StateT.run_pure, StateT.bind, StateT.get, StateT.pure,
    StateT.modifyGet, MonadState.get, getThe, MonadStateOf.get,
    instMonadStateOfMonadStateOf, instMonadStateOfStateTOfMonad,
    Bind.bind, Pure.pure, bindId, pureId, flag]

/-- Branching either keeps the post-address PC or adds the relative TA. -/
theorem branch_pc (n : Nes) (cond : Bool) :
    (StateT.run (branch cond) n).2.pc = if cond then n.pc + n.ta else n.pc := by
  unfold branch
  split <;> simp [StateT.run, StateT.run_bind, StateT.run_get, StateT.run_pure,
    StateT.run_modify, StateT.bind, StateT.get, StateT.pure,
    StateT.modifyGet, modifyGet, MonadStateOf.modifyGet, MonadState.modifyGet,
    MonadState.get, getThe, MonadStateOf.get,
    instMonadStateOfMonadStateOf, instMonadStateOfStateTOfMonad,
    Bind.bind, Pure.pure, bindId, pureId, rd, getTa, modify,
    rawRead_pc, busRead_pc]
  all_goals split <;> simp [StateT.run_modifyGet, StateT.modifyGet,
    StateT.bind, StateT.get, StateT.pure, Bind.bind, Pure.pure, bindId, pureId,
    rawRead_pc, busRead_pc, UInt16.add_comm]

/-- Relative addressing installs the sign-extended operand in `ta`. -/
theorem addr_rel_ta (n : Nes) :
    (StateT.run (addr .rel) n).2.ta =
      (if ((fetch.run n).1 &&& 0x80) != 0 then
        ((fetch.run n).1).toUInt16 ||| 0xFF00
      else ((fetch.run n).1).toUInt16) := by
  unfold addr
  unfold setTa
  rw [StateT.run_bind]
  rw [bindId]
  rw [StateT.run_modify]
  rfl

end NesMario
