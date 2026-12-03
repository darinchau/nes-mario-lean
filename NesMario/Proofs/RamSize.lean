import NesMario.Proofs.Prg
import NesMario.Proofs.StepCongCpu

/-! RAM-size preservation for the exact CPU.  This is the size analogue of PrgM;
it proves boot invariants without reducing a complete frame with `decide`. -/
namespace NesMario
open Flag

@[simp] theorem busRead_ram_size (n : Nes) (a : UInt16) :
    (busRead n a).1.ram.size = n.ram.size := by rw [busRead_ram]

@[simp] theorem rawWrite_ram_size_local (n : Nes) (a : UInt16) (v : UInt8) :
    (NesMario.rawWrite n a v).ram.size = n.ram.size := by
  rw [rawWrite_ram]
  split <;> simp [ByteArray.size_set!]



/-- State-monad computations whose resulting PRG image is unchanged. -/
def RamSizeM {α : Type} (f : M α) : Prop := ∀ n : Nes, (f.run n).2.ram.size = n.ram.size

theorem RamSizeM.pure {α : Type} (a : α) : RamSizeM (pure a : M α) := by
  intro n
  rfl

theorem RamSizeM.get : RamSizeM (MonadState.get : M Nes) := by
  intro n
  rfl

theorem RamSizeM.bind {α β : Type} {f : M α} {g : α → M β}
    (hf : RamSizeM f) (hg : ∀ a, RamSizeM (g a)) : RamSizeM (f >>= g) := by
  intro n
  change ((g (f.run n).1).run (f.run n).2).2.ram.size = n.ram.size
  calc
    ((g (f.run n).1).run (f.run n).2).2.ram.size = (f.run n).2.ram.size := hg _ _
    _ = n.ram.size := hf n

theorem RamSizeM.modify {f : Nes → Nes} (hf : ∀ n, (f n).ram.size = n.ram.size) :
    RamSizeM (modify f) := by
  intro n
  exact hf n

theorem RamSizeM.modifyGet {α : Type} {f : Nes → α × Nes}
    (hf : ∀ n, (f n).2.ram.size = n.ram.size) : RamSizeM (modifyGet f) := by
  intro n
  exact hf n

/-- Local projection used only to retain the shape of the adapted field lemmas. -/
def ramSizeClean (n : Nes) : Nes := { n with cyc := 0, fault := none }

/-- A local state-field getter used by the PRG-preservation proofs. -/
def ramSizeGetField {α : Type} (f : Nes → α) : M α := NesMario.getField f

theorem RamSizeM.getField {α : Type} (f : Nes → α)
    (_hf : ∀ n, f (ramSizeClean n) = f n) : RamSizeM (ramSizeGetField f) := by
  unfold ramSizeGetField
  apply RamSizeM.bind
  · exact RamSizeM.get
  · intro n
    exact RamSizeM.pure _

theorem RamSizeM.getBindField {α β : Type} (f : Nes → α) (g : α → M β)
    (hf : ∀ n, f (ramSizeClean n) = f n) (hg : ∀ a, RamSizeM (g a)) :
    RamSizeM (ramSizeGetField f >>= g) := by
  exact RamSizeM.bind (RamSizeM.getField f hf) hg

theorem RamSizeM.getRaw {α : Type} (g : Nes → M α)
    (hg : ∀ n, RamSizeM (g n)) (_hgc : ∀ n, g (ramSizeClean n) = g n) :
    RamSizeM (MonadState.get >>= g) := by
  exact RamSizeM.bind RamSizeM.get hg

theorem rd_ramSizeM (a : UInt16) : RamSizeM (rd a) := by
  unfold rd
  apply RamSizeM.modifyGet
  intro n
  exact busRead_ram_size n a

theorem wr_ramSizeM (a : UInt16) (v : UInt8) : RamSizeM (wr a v) := by
  unfold wr
  apply RamSizeM.modify
  intro n
  exact rawWrite_ram_size_local n a v

theorem setTa_ramSizeM (a : UInt16) : RamSizeM (setTa a) := by
  apply RamSizeM.modify
  intro n
  rfl

theorem setRm_ramSizeM (v : UInt8) : RamSizeM (setRm v) := by
  apply RamSizeM.modify
  intro n
  rfl

theorem fetch_ramSizeM : RamSizeM fetch := by
  unfold fetch
  apply RamSizeM.bind
  · apply RamSizeM.modifyGet
    intro n
    rfl
  · intro pc
    exact rd_ramSizeM pc

theorem rdM_ramSizeM (a : UInt16) : RamSizeM (rdM a) := by
  unfold rdM
  apply RamSizeM.bind
  · exact rd_ramSizeM a
  · intro v
    exact setRm_ramSizeM v

theorem fault_ramSizeM (msg : String) : RamSizeM (fault msg) := by
  apply RamSizeM.modify
  intro n
  rfl

theorem push_ramSizeM (v : UInt8) : RamSizeM (push v) := by
  unfold push
  apply RamSizeM.bind
  · apply RamSizeM.modifyGet
    intro n
    rfl
  · intro s
    exact wr_ramSizeM (0x100 ||| s.toUInt16) v

theorem modP_ramSizeM (f : UInt8 → UInt8) : RamSizeM (modP f) := by
  apply RamSizeM.modify
  intro n
  rfl

theorem getTa_ramSizeM : RamSizeM getTa := by
  exact RamSizeM.getField (fun n => n.ta) (fun n => rfl)

theorem getX_ramSizeM : RamSizeM (ramSizeGetField (fun n => n.x)) := by
  exact RamSizeM.getField (fun n => n.x) (fun n => rfl)

theorem getY_ramSizeM : RamSizeM (ramSizeGetField (fun n => n.y)) := by
  exact RamSizeM.getField (fun n => n.y) (fun n => rfl)

theorem mAbw_ramSizeM : RamSizeM mAbw := by
  unfold mAbw
  apply RamSizeM.bind
  · exact fetch_ramSizeM
  · intro lo
    apply RamSizeM.bind
    · exact fetch_ramSizeM
    · intro hi
      exact setTa_ramSizeM _

theorem mAbsIdx_ramSizeM (i : UInt8) (fix : Bool) : RamSizeM (mAbsIdx i fix) := by
  unfold mAbsIdx
  apply RamSizeM.bind
  · exact fetch_ramSizeM
  · intro lo
    apply RamSizeM.bind
    · exact fetch_ramSizeM
    · intro hi
      apply RamSizeM.bind
      · exact rdM_ramSizeM _
      · intro _
        split
        · apply RamSizeM.bind
          · exact setTa_ramSizeM _
          · intro _
            split
            · exact rdM_ramSizeM _
            · exact RamSizeM.pure ()
        · exact setTa_ramSizeM _

theorem mIxw_ramSizeM : RamSizeM mIxw := by
  unfold mIxw
  apply RamSizeM.bind
  · exact fetch_ramSizeM
  · intro p
    apply RamSizeM.bind
    · exact rdM_ramSizeM _
    · intro _
      change RamSizeM (do
        let x ← ramSizeGetField (fun n => n.x)
        let p := p + x
        let lo ← rd p.toUInt16
        let hi ← rd (p + 1).toUInt16
        setTa (lo.toUInt16 ||| (hi.toUInt16 <<< 8)))
      apply RamSizeM.bind
      · exact getX_ramSizeM
      · intro x
        apply RamSizeM.bind
        · exact rd_ramSizeM _
        · intro lo
          apply RamSizeM.bind
          · exact rd_ramSizeM _
          · intro hi
            exact setTa_ramSizeM _

theorem mIy_ramSizeM (fix : Bool) : RamSizeM (mIy fix) := by
  unfold mIy
  apply RamSizeM.bind
  · exact fetch_ramSizeM
  · intro p
    apply RamSizeM.bind
    · exact rd_ramSizeM _
    · intro lo
      change RamSizeM (do
        let y ← ramSizeGetField (fun n => n.y)
        let tr : UInt16 := lo.toUInt16 + y.toUInt16
        let hi ← rd (p + 1).toUInt16
        let ta : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
        rdM ta
        if tr &&& 0xFF00 != 0 then
          setTa (ta + 0x100)
          if fix then rdM (ta + 0x100)
        else setTa ta)
      apply RamSizeM.bind
      · exact getY_ramSizeM
      · intro y
        apply RamSizeM.bind
        · exact rd_ramSizeM _
        · intro hi
          apply RamSizeM.bind
          · exact rdM_ramSizeM _
          · intro _
            split
            · apply RamSizeM.bind
              · exact setTa_ramSizeM _
              · intro _
                split
                · exact rdM_ramSizeM _
                · exact RamSizeM.pure ()
            · exact setTa_ramSizeM _

theorem mZi_ramSizeM (i : UInt8) : RamSizeM (mZi i) := by
  unfold mZi
  apply RamSizeM.bind
  · exact fetch_ramSizeM
  · intro z
    apply RamSizeM.bind
    · exact rdM_ramSizeM _
    · intro _
      exact setTa_ramSizeM _

theorem RamSizeM.getBindGet {α β : Type} (f : Nes → α) (k : α → M β)
    (_hf : ∀ n, f (ramSizeClean n) = f n) (hk : ∀ a, RamSizeM (k a)) :
    RamSizeM (MonadState.get >>= fun n => k (f n)) := by
  exact RamSizeM.bind RamSizeM.get (fun n => hk (f n))

theorem addr_ramSizeM (m : Mode) : RamSizeM (addr m) := by
  cases m <;> simp only [addr]
  · apply RamSizeM.bind
    · exact mAbw_ramSizeM
    · intro _
      apply RamSizeM.bind
      · exact getTa_ramSizeM
      · intro ta
        exact rdM_ramSizeM ta
  · exact mAbw_ramSizeM
  · apply RamSizeM.getBindField (fun n => n.pc)
    · intro n
      rfl
    · intro pc
      exact rdM_ramSizeM pc
  · apply RamSizeM.getBindField (fun n => n.x) (fun x => do
      mAbsIdx x false
      let ta ← getTa
      rdM ta)
    · intro n
      rfl
    · intro x
      apply RamSizeM.bind
      · exact mAbsIdx_ramSizeM x false
      · intro _
        apply RamSizeM.bind
        · exact getTa_ramSizeM
        · intro ta
          exact rdM_ramSizeM ta
  · apply RamSizeM.getBindField (fun n => n.x) (fun x => mAbsIdx x true)
    · intro n
      rfl
    · intro x
      exact mAbsIdx_ramSizeM x true
  · apply RamSizeM.getBindField (fun n => n.x) (fun x => mAbsIdx x false)
    · intro n
      rfl
    · intro x
      exact mAbsIdx_ramSizeM x false
  · apply RamSizeM.getBindField (fun n => n.y) (fun y => do
      mAbsIdx y false
      let ta ← getTa
      rdM ta)
    · intro n
      rfl
    · intro y
      apply RamSizeM.bind
      · exact mAbsIdx_ramSizeM y false
      · intro _
        apply RamSizeM.bind
        · exact getTa_ramSizeM
        · intro ta
          exact rdM_ramSizeM ta
  · apply RamSizeM.getBindField (fun n => n.y) (fun y => mAbsIdx y true)
    · intro n
      rfl
    · intro y
      exact mAbsIdx_ramSizeM y true
  · apply RamSizeM.getBindField (fun n => n.y) (fun y => mAbsIdx y false)
    · intro n
      rfl
    · intro y
      exact mAbsIdx_ramSizeM y false
  · apply RamSizeM.bind
    · exact fetch_ramSizeM
    · intro v
      exact setRm_ramSizeM v
  · apply RamSizeM.getBindField (fun n => n.pc)
    · intro n
      rfl
    · intro pc
      exact rdM_ramSizeM pc
  · apply RamSizeM.bind
    · exact fetch_ramSizeM
    · intro lo
      apply RamSizeM.bind
      · exact fetch_ramSizeM
      · intro hi
        apply RamSizeM.bind
        · exact rd_ramSizeM _
        · intro l
          apply RamSizeM.bind
          · exact rd_ramSizeM _
          · intro h
            exact setTa_ramSizeM _
  · apply RamSizeM.bind
    · exact mIxw_ramSizeM
    · intro _
      apply RamSizeM.bind
      · exact getTa_ramSizeM
      · intro ta
        exact rdM_ramSizeM ta
  · exact mIxw_ramSizeM
  · apply RamSizeM.bind
    · exact mIy_ramSizeM false
    · intro _
      apply RamSizeM.bind
      · exact getTa_ramSizeM
      · intro ta
        exact rdM_ramSizeM ta
  · exact mIy_ramSizeM true
  · exact mIy_ramSizeM false
  · apply RamSizeM.bind
    · exact fetch_ramSizeM
    · intro o
      exact setTa_ramSizeM _
  · apply RamSizeM.bind
    · exact fetch_ramSizeM
    · intro v
      apply RamSizeM.bind
      · exact setTa_ramSizeM _
      · intro _
        apply RamSizeM.bind
        · exact getTa_ramSizeM
        · intro ta
          exact rdM_ramSizeM ta
  · apply RamSizeM.bind
    · exact fetch_ramSizeM
    · intro v
      exact setTa_ramSizeM _
  · apply RamSizeM.getBindField (fun n => n.x) (fun x => do
      mZi x
      let ta ← getTa
      rdM ta)
    · intro n
      rfl
    · intro x
      apply RamSizeM.bind
      · exact mZi_ramSizeM x
      · intro _
        apply RamSizeM.bind
        · exact getTa_ramSizeM
        · intro ta
          exact rdM_ramSizeM ta
  · apply RamSizeM.getBindField (fun n => n.x)
    · intro n
      rfl
    · intro x
      exact mZi_ramSizeM x
  · apply RamSizeM.getBindField (fun n => n.y) (fun y => do
      mZi y
      let ta ← getTa
      rdM ta)
    · intro n
      rfl
    · intro y
      apply RamSizeM.bind
      · exact mZi_ramSizeM y
      · intro _
        apply RamSizeM.bind
        · exact getTa_ramSizeM
        · intro ta
          exact rdM_ramSizeM ta
  · apply RamSizeM.getBindField (fun n => n.y)
    · intro n
      rfl
    · intro y
      exact mZi_ramSizeM y

/-- Local unfolding of the interrupt tail, kept separate from the older congruence module
so its simp environment does not leak into the fixed-ROM proofs. -/
def ramSizeInterruptTail (pc : UInt16) : M Unit := do
  push (pc >>> 8).toUInt8
  push pc.toUInt8
  let nmi := (← get).nmiShould
  unless nmi do fault "IRQ sequence (not modelled)"
  let vec : UInt16 := if nmi then 0xFFFA else 0xFFFE
  modify fun n => { n with nmiShould := false }
  let _ ← get
  push ((← get).p ||| U)
  modP (· ||| I)
  let lo ← rd vec
  let hi ← rd (vec + 1)
  modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) }

theorem interruptTail_ramSizeM (pc : UInt16) : RamSizeM (ramSizeInterruptTail pc) := by
  unfold ramSizeInterruptTail
  apply RamSizeM.bind (push_ramSizeM _)
  intro _
  apply RamSizeM.bind (push_ramSizeM _)
  intro _
  apply RamSizeM.getRaw
  · intro n3
    dsimp only
    cases n3.nmiShould
    · apply RamSizeM.bind (fault_ramSizeM _)
      intro _
      apply RamSizeM.bind (by apply RamSizeM.modify; intro n; rfl)
      intro _
      apply RamSizeM.getRaw
      · intro n4
        apply RamSizeM.getRaw
        · intro n5
          apply RamSizeM.bind (push_ramSizeM _)
          intro _
          apply RamSizeM.bind (modP_ramSizeM _)
          intro _
          apply RamSizeM.bind (rd_ramSizeM _)
          intro lo
          apply RamSizeM.bind (rd_ramSizeM _)
          intro hi
          apply RamSizeM.modify
          intro n
          rfl
        · intro n
          rfl
      · intro n
        rfl
    · apply RamSizeM.bind (by apply RamSizeM.modify; intro n; rfl)
      intro _
      apply RamSizeM.getRaw
      · intro n4
        apply RamSizeM.getRaw
        · intro n5
          apply RamSizeM.bind (push_ramSizeM _)
          intro _
          apply RamSizeM.bind (modP_ramSizeM _)
          intro _
          apply RamSizeM.bind (rd_ramSizeM _)
          intro lo
          apply RamSizeM.bind (rd_ramSizeM _)
          intro hi
          apply RamSizeM.modify
          intro n
          rfl
        · intro n
          rfl
      · intro n
        rfl
  · intro n
    rfl

set_option maxHeartbeats 1000000 in
theorem interrupt_ramSizeM : RamSizeM interrupt := by
  unfold interrupt
  change RamSizeM (MonadState.get >>= fun n0 => rd n0.pc >>= fun _ =>
    MonadState.get >>= fun n1 => rd n1.pc >>= fun _ =>
      MonadState.get >>= fun n2 => ramSizeInterruptTail n2.pc)
  apply RamSizeM.getRaw
  · intro n0
    apply RamSizeM.bind (rd_ramSizeM _)
    intro _
    apply RamSizeM.getRaw
    · intro n1
      apply RamSizeM.bind (rd_ramSizeM _)
      intro _
      apply RamSizeM.getRaw
      · intro n2
        exact interruptTail_ramSizeM n2.pc
      · intro n
        rfl
    · intro n
      rfl
  · intro n
    rfl


@[simp] theorem branch_ramSize_bool (cond : Bool) (n : Nes) :
    (NesMario.branch cond).run n |>.2.ram.size = n.ram.size := by
  by_cases h : cond <;>
    simp [NesMario.branch, NesMario.rd, NesMario.getTa,
      StateT.run, StateT.run_get, StateT.run_bind, StateT.run_pure, StateT.get,
      StateT.bind, StateT.pure, StateT.modifyGet, StateT.run_modify, Bind.bind,
      Pure.pure, modify, MonadState.get, getThe, MonadStateOf.get,
      MonadStateOf.modifyGet, MonadState.modifyGet, instMonadStateOfMonadStateOf,
      instMonadStateOfStateTOfMonad, pureId, bindId, mapId, h]
  all_goals by_cases hc : n.ta + n.pc &&& 65280 = n.pc &&& 65280 <;>
    simp [hc, StateT.run, StateT.run_get, StateT.run_bind, StateT.run_pure,
      StateT.get, StateT.bind, StateT.pure, StateT.modifyGet, StateT.run_modify,
      Bind.bind, Pure.pure, modify, MonadState.get, getThe, MonadStateOf.get,
      MonadStateOf.modifyGet, MonadState.modifyGet, instMonadStateOfMonadStateOf,
      instMonadStateOfStateTOfMonad, pureId, bindId, mapId]

@[simp] theorem branch_ramSize_bool_apply (cond : Bool) (n : Nes) :
    (NesMario.branch cond n).2.ram.size = n.ram.size := by
  change (NesMario.branch cond).run n |>.2.ram.size = n.ram.size
  exact branch_ramSize_bool cond n

@[simp] theorem push_ramSize_apply (v : UInt8) (n : Nes) :
    (NesMario.push v n).2.ram.size = n.ram.size := by
  exact push_ramSizeM v n

@[simp] theorem wr_ramSize_apply (a : UInt16) (v : UInt8) (n : Nes) :
    (NesMario.wr a v n).2.ram.size = n.ram.size := by
  exact wr_ramSizeM a v n

theorem exec_brk_ramSize : RamSizeM (NesMario.exec .BRK) := by
  simp only [NesMario.exec]
  refine RamSizeM.getRaw (fun _ => _) ?_ (by intros; rfl)
  intro _
  apply RamSizeM.bind (by
    apply RamSizeM.modify
    intro n
    rfl)
  intro _
  apply RamSizeM.getBindGet (fun n => n.pc) (fun pc => do
    push (pc >>> 8).toUInt8
    push pc.toUInt8
    let vec : UInt16 := if (← get).nmiShould then 0xFFFA else 0xFFFE
    modify fun n => { n with nmiShould := false }
    push ((← get).p ||| B ||| U)
    modP (· ||| I)
    let lo ← rd vec
    let hi ← rd (vec + 1)
    modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8), nmiDelay := false })
  · intros; rfl
  · intro pc
    apply RamSizeM.bind (push_ramSizeM _)
    intro _
    apply RamSizeM.bind (push_ramSizeM _)
    intro _
    apply RamSizeM.getBindGet (fun n => n.nmiShould) (fun nmi => do
      let vec : UInt16 := if nmi then 0xFFFA else 0xFFFE
      modify fun n => { n with nmiShould := false }
      push ((← get).p ||| B ||| U)
      modP (· ||| I)
      let lo ← rd vec
      let hi ← rd (vec + 1)
      modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8), nmiDelay := false })
    · intros; rfl
    · intro nmi
      dsimp only
      apply RamSizeM.bind (by apply RamSizeM.modify; intro n; rfl)
      intro _
      apply RamSizeM.getBindGet (fun n => n.p) (fun p => do
        push (p ||| B ||| U)
        modP (· ||| I)
        let lo ← rd (if nmi then (0xFFFA : UInt16) else 0xFFFE)
        let hi ← rd ((if nmi then (0xFFFA : UInt16) else 0xFFFE) + 1)
        modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8), nmiDelay := false })
      · intros; rfl
      · intro p
        apply RamSizeM.bind (push_ramSizeM _)
        intro _
        apply RamSizeM.bind (modP_ramSizeM _)
        intro _
        apply RamSizeM.bind (rd_ramSizeM _)
        intro lo
        apply RamSizeM.bind (rd_ramSizeM _)
        intro hi
        apply RamSizeM.modify
        intro n
        rfl

theorem exec_jsr_ramSize : RamSizeM (NesMario.exec .JSR) := by
  simp only [NesMario.exec]
  apply RamSizeM.getBindGet (fun n => n.rm) (fun _ => do
    let _ ← rd (← get).pc
    let pc := (← get).pc - 1
    push (pc >>> 8).toUInt8
    push pc.toUInt8
    modify fun n => { n with pc := n.ta })
  · intros; rfl
  · intro _
    apply RamSizeM.getBindGet (fun n => n.pc) (fun pc0 => do
      let _ ← rd pc0
      let pc := (← get).pc - 1
      push (pc >>> 8).toUInt8
      push pc.toUInt8
      modify fun n => { n with pc := n.ta })
    · intros; rfl
    · intro pc0
      apply RamSizeM.bind (rd_ramSizeM _)
      intro _
      apply RamSizeM.getBindGet (fun n => n.pc) (fun pc => do
        push ((pc - 1) >>> 8).toUInt8
        push (pc - 1).toUInt8
        modify fun n => { n with pc := n.ta })
      · intros; rfl
      · intro pc
        apply RamSizeM.bind (push_ramSizeM _)
        intro _
        apply RamSizeM.bind (push_ramSizeM _)
        intro _
        apply RamSizeM.modify
        intro n
        rfl

theorem getRm_ramSizeM : RamSizeM (getField (fun n : Nes => n.rm)) := by
  exact RamSizeM.getField _ (by intros; rfl)

theorem getA_ramSizeM : RamSizeM (getField (fun n : Nes => n.a)) := by
  exact RamSizeM.getField _ (by intros; rfl)

theorem flag_ramSizeM (f : UInt8) : RamSizeM (flag f) := by
  intro n
  rfl

theorem adc_ramSizeM (m : UInt8) : RamSizeM (adc m) := by
  exact RamSizeM.modify (by intro; rfl)

theorem cmp_ramSizeM (r m : UInt8) : RamSizeM (cmp r m) := by
  exact modP_ramSizeM _

theorem setA_ramSizeM (v : UInt8) : RamSizeM (setA v) := by
  exact RamSizeM.modify (by intro; rfl)

theorem withTaRm_ramSizeM (body : UInt16 → UInt8 → M Unit)
    (h : ∀ ta m, RamSizeM (body ta m)) :
    RamSizeM (do
      let ta ← getTa
      let m ← getField (fun n => n.rm)
      body ta m) := by
  apply RamSizeM.bind getTa_ramSizeM
  intro ta
  apply RamSizeM.bind getRm_ramSizeM
  intro m
  exact h ta m

theorem exec_dcp_ramSize : RamSizeM (NesMario.exec .DCP) := by

    simp only [NesMario.exec]
    change RamSizeM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.rm) >>= fun m => do
        wr ta m
        let r := m - 1
        let a ← getField (fun n : Nes => n.a)
        cmp a r
        wr ta r
        setRm r)
    exact RamSizeM.bind getRm_ramSizeM (fun _ => withTaRm_ramSizeM _ (by
      intro ta m
      apply RamSizeM.bind (wr_ramSizeM ta m)
      intro _
      change RamSizeM (getField (fun n : Nes => n.a) >>= fun a => do
        cmp a (m - 1)
        wr ta (m - 1)
        setRm (m - 1))
      exact RamSizeM.bind getA_ramSizeM (fun a =>
        RamSizeM.bind (cmp_ramSizeM a (m - 1)) (fun _ =>
          RamSizeM.bind (wr_ramSizeM ta (m - 1)) (fun _ => setRm_ramSizeM _)))))

theorem exec_isc_ramSize : RamSizeM (NesMario.exec .ISC) := by

    simp only [NesMario.exec]
    change RamSizeM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.rm) >>= fun m => do
        wr ta m
        let r := m + 1
        adc (r ^^^ 0xFF)
        wr ta r
        setRm r)
    exact RamSizeM.bind getRm_ramSizeM (fun _ => withTaRm_ramSizeM _ (by
      intro ta m
      apply RamSizeM.bind (wr_ramSizeM ta m)
      intro _
      exact RamSizeM.bind (adc_ramSizeM ((m + 1) ^^^ 0xFF)) (fun _ =>
        RamSizeM.bind (wr_ramSizeM ta (m + 1)) (fun _ => setRm_ramSizeM _))))

theorem exec_rla_ramSize : RamSizeM (NesMario.exec .RLA) := by

    simp only [NesMario.exec]
    change RamSizeM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.rm) >>= fun m => do
        wr ta m
        let r := (if (← flag C) then (1 : UInt8) else 0) ||| (m <<< 1)
        modP (setFlag · C (m &&& 0x80 != 0))
        setA ((← get).a &&& r)
        wr ta r
        setRm r)
    apply RamSizeM.bind getRm_ramSizeM
    intro _
    apply withTaRm_ramSizeM
    intro ta m
    apply RamSizeM.bind (wr_ramSizeM ta m)
    intro _
    apply RamSizeM.bind (flag_ramSizeM C)
    intro c
    apply RamSizeM.bind (modP_ramSizeM _)
    intro _
    change RamSizeM (getField (fun n : Nes => n.a) >>= fun a => do
      setA (a &&& ((if c then (1 : UInt8) else 0) ||| (m <<< 1)))
      wr ta ((if c then (1 : UInt8) else 0) ||| (m <<< 1))
      setRm ((if c then (1 : UInt8) else 0) ||| (m <<< 1)))
    exact RamSizeM.bind getA_ramSizeM (fun a =>
      RamSizeM.bind (setA_ramSizeM _) (fun _ =>
        RamSizeM.bind (wr_ramSizeM _ _) (fun _ => setRm_ramSizeM _)))

theorem exec_rra_ramSize : RamSizeM (NesMario.exec .RRA) := by

    simp only [NesMario.exec]
    change RamSizeM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.rm) >>= fun m => do
        wr ta m
        let c0 := m &&& 0x01 != 0
        let r := (if (← flag C) then (0x80 : UInt8) else 0) ||| (m >>> 1)
        modP (setFlag · C c0)
        adc r
        wr ta r
        setRm r)
    apply RamSizeM.bind getRm_ramSizeM
    intro _
    apply withTaRm_ramSizeM
    intro ta m
    apply RamSizeM.bind (wr_ramSizeM ta m)
    intro _
    apply RamSizeM.bind (flag_ramSizeM C)
    intro c
    apply RamSizeM.bind (modP_ramSizeM _)
    intro _
    exact RamSizeM.bind (adc_ramSizeM _) (fun _ =>
      RamSizeM.bind (wr_ramSizeM _ _) (fun _ => setRm_ramSizeM _))

theorem exec_slo_ramSize : RamSizeM (NesMario.exec .SLO) := by

    simp only [NesMario.exec]
    change RamSizeM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.rm) >>= fun m => do
        wr ta m
        let r := m <<< 1
        modP (setFlag · C (m &&& 0x80 != 0))
        setA ((← get).a ||| r)
        wr ta r
        setRm r)
    apply RamSizeM.bind getRm_ramSizeM
    intro _
    apply withTaRm_ramSizeM
    intro ta m
    apply RamSizeM.bind (wr_ramSizeM ta m)
    intro _
    apply RamSizeM.bind (modP_ramSizeM _)
    intro _
    change RamSizeM (getField (fun n : Nes => n.a) >>= fun a => do
      setA (a ||| (m <<< 1))
      wr ta (m <<< 1)
      setRm (m <<< 1))
    exact RamSizeM.bind getA_ramSizeM (fun a =>
      RamSizeM.bind (setA_ramSizeM _) (fun _ =>
        RamSizeM.bind (wr_ramSizeM _ _) (fun _ => setRm_ramSizeM _)))

theorem exec_sre_ramSize : RamSizeM (NesMario.exec .SRE) := by

    simp only [NesMario.exec]
    change RamSizeM (getField (fun n : Nes => n.rm) >>= fun _ => getTa >>= fun ta =>
      getField (fun n : Nes => n.rm) >>= fun m => do
        wr ta m
        let r := m >>> 1
        modP (setFlag · C (m &&& 0x01 != 0))
        setA ((← get).a ^^^ r)
        wr ta r
        setRm r)
    apply RamSizeM.bind getRm_ramSizeM
    intro _
    apply withTaRm_ramSizeM
    intro ta m
    apply RamSizeM.bind (wr_ramSizeM ta m)
    intro _
    apply RamSizeM.bind (modP_ramSizeM _)
    intro _
    change RamSizeM (getField (fun n : Nes => n.a) >>= fun a => do
      setA (a ^^^ (m >>> 1))
      wr ta (m >>> 1)
      setRm (m >>> 1))
    exact RamSizeM.bind getA_ramSizeM (fun a =>
      RamSizeM.bind (setA_ramSizeM _) (fun _ =>
        RamSizeM.bind (wr_ramSizeM _ _) (fun _ => setRm_ramSizeM _)))


set_option maxHeartbeats 1000000 in
theorem exec_ramSize (mn : Mn) (n : Nes) :
    (NesMario.exec mn).run n |>.2.ram.size = n.ram.size := by

  cases mn
  case BRK => exact exec_brk_ramSize n
  case JSR => exact exec_jsr_ramSize n
  case DCP => exact exec_dcp_ramSize n
  case ISC => exact exec_isc_ramSize n
  case RLA => exact exec_rla_ramSize n
  case RRA => exact exec_rra_ramSize n
  case SLO => exact exec_slo_ramSize n
  case SRE => exact exec_sre_ramSize n
  all_goals simp [NesMario.exec, NesMario.accOp, NesMario.adc, NesMario.cmp, NesMario.aslF,
      NesMario.lsrF, NesMario.rolF, NesMario.rorF, NesMario.flag, NesMario.modP, NesMario.setA,
      NesMario.setX, NesMario.setY, NesMario.rmw,
      NesMario.pullS, NesMario.rd, NesMario.getTa, NesMario.setRm,
      StateT.run, StateT.run_get, StateT.run_bind, StateT.run_pure, StateT.get,
      StateT.bind, StateT.pure, StateT.modifyGet, StateT.run_modify, Bind.bind,
      Pure.pure, modify, MonadState.get, getThe, MonadStateOf.get,
      MonadStateOf.modifyGet, MonadState.modifyGet, instMonadStateOfMonadStateOf,
      instMonadStateOfStateTOfMonad, pureId, bindId, mapId, rawWrite_ram_size_local, busRead_ram]
  all_goals try (exact branch_ramSize_bool _ n)
  all_goals try (split <;> rfl)
  all_goals try simp [ByteArray.size_set!]
  all_goals try (split <;> simp_all [wr_ramSize_apply, ByteArray.size_set!])
  all_goals try (split <;> simp [ByteArray.size_set!])
  all_goals
    rename_i x a s heq
    have hw := wr_ramSize_apply n.ta n.rm n
    rw [heq] at hw
    exact hw

theorem cpuTick_ramSize (n : Nes) :
    (NesMario.cpuTick.run n).2.ram.size = n.ram.size := by
  unfold NesMario.cpuTick
  apply RamSizeM.getRaw
  · intro n0
    split
    · exact RamSizeM.pure ()
    · apply RamSizeM.bind fetch_ramSizeM
      intro opc
      dsimp only
      apply RamSizeM.bind (addr_ramSizeM _)
      intro _
      apply RamSizeM.bind (show RamSizeM (NesMario.exec _) from fun n => exec_ramSize _ n)
      intro _
      apply RamSizeM.getRaw
      · intro n1
        split
        · exact interrupt_ramSizeM
        · exact RamSizeM.pure ()
      · intro n1
        rfl
  · intro n0
    rfl

theorem stepAux_ram_size (pad : UInt8) (fuel : Nat) (n : Nes) :
    (NesMario.stepAux pad fuel n).ram.size = n.ram.size := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    rw [NesMario.stepAux_succ]
    split
    · rfl
    · simp only
      split
      · exact cpuTick_ramSize n
      · calc
          (NesMario.stepAux pad fuel (NesMario.cpuTick.run n).2).ram.size =
              (NesMario.cpuTick.run n).2.ram.size := ih _
          _ = n.ram.size := cpuTick_ramSize n

theorem step_ram_size (pad : UInt8) (n : Nes) (fuel : Nat) :
    (NesMario.step pad n fuel).ram.size = n.ram.size := by
  simp only [NesMario.step]
  exact stepAux_ram_size pad fuel _

end NesMario
