import NesMario.Proofs.Fetch

namespace NesMario
open Flag

/-- State-monad computations whose resulting PRG image is unchanged. -/
def PrgM {α : Type} (f : M α) : Prop := ∀ n : Nes, (f.run n).2.prg = n.prg

theorem PrgM.pure {α : Type} (a : α) : PrgM (pure a : M α) := by
  intro n
  rfl

theorem PrgM.get : PrgM (MonadState.get : M Nes) := by
  intro n
  rfl

theorem PrgM.bind {α β : Type} {f : M α} {g : α → M β}
    (hf : PrgM f) (hg : ∀ a, PrgM (g a)) : PrgM (f >>= g) := by
  intro n
  change ((g (f.run n).1).run (f.run n).2).2.prg = n.prg
  calc
    ((g (f.run n).1).run (f.run n).2).2.prg = (f.run n).2.prg := hg _ _
    _ = n.prg := hf n

theorem PrgM.modify {f : Nes → Nes} (hf : ∀ n, (f n).prg = n.prg) :
    PrgM (modify f) := by
  intro n
  exact hf n

theorem PrgM.modifyGet {α : Type} {f : Nes → α × Nes}
    (hf : ∀ n, (f n).2.prg = n.prg) : PrgM (modifyGet f) := by
  intro n
  exact hf n

/-- Local projection used only to retain the shape of the adapted field lemmas. -/
def prgClean (n : Nes) : Nes := { n with cyc := 0, fault := none }

/-- A local state-field getter used by the PRG-preservation proofs. -/
def prgGetField {α : Type} (f : Nes → α) : M α := get >>= fun n => pure (f n)

theorem PrgM.getField {α : Type} (f : Nes → α)
    (_hf : ∀ n, f (prgClean n) = f n) : PrgM (prgGetField f) := by
  unfold prgGetField
  apply PrgM.bind
  · exact PrgM.get
  · intro n
    exact PrgM.pure _

theorem PrgM.getBindField {α β : Type} (f : Nes → α) (g : α → M β)
    (hf : ∀ n, f (prgClean n) = f n) (hg : ∀ a, PrgM (g a)) :
    PrgM (prgGetField f >>= g) := by
  exact PrgM.bind (PrgM.getField f hf) hg

theorem PrgM.getRaw {α : Type} (g : Nes → M α)
    (hg : ∀ n, PrgM (g n)) (_hgc : ∀ n, g (prgClean n) = g n) :
    PrgM (MonadState.get >>= g) := by
  exact PrgM.bind PrgM.get hg

theorem rd_prgM (a : UInt16) : PrgM (rd a) := by
  unfold rd
  apply PrgM.modifyGet
  intro n
  exact busRead_prg n a

theorem wr_prgM (a : UInt16) (v : UInt8) : PrgM (wr a v) := by
  unfold wr
  apply PrgM.modify
  intro n
  exact rawWrite_prg n a v

theorem setTa_prgM (a : UInt16) : PrgM (setTa a) := by
  apply PrgM.modify
  intro n
  rfl

theorem setRm_prgM (v : UInt8) : PrgM (setRm v) := by
  apply PrgM.modify
  intro n
  rfl

theorem fetch_prgM : PrgM fetch := by
  unfold fetch
  apply PrgM.bind
  · apply PrgM.modifyGet
    intro n
    rfl
  · intro pc
    exact rd_prgM pc

theorem rdM_prgM (a : UInt16) : PrgM (rdM a) := by
  unfold rdM
  apply PrgM.bind
  · exact rd_prgM a
  · intro v
    exact setRm_prgM v

theorem fault_prgM (msg : String) : PrgM (fault msg) := by
  apply PrgM.modify
  intro n
  rfl

theorem push_prgM (v : UInt8) : PrgM (push v) := by
  unfold push
  apply PrgM.bind
  · apply PrgM.modifyGet
    intro n
    rfl
  · intro s
    exact wr_prgM (0x100 ||| s.toUInt16) v

theorem modP_prgM (f : UInt8 → UInt8) : PrgM (modP f) := by
  apply PrgM.modify
  intro n
  rfl

theorem getTa_prgM : PrgM getTa := by
  exact PrgM.getField (fun n => n.ta) (fun n => rfl)

theorem getX_prgM : PrgM (prgGetField (fun n => n.x)) := by
  exact PrgM.getField (fun n => n.x) (fun n => rfl)

theorem getY_prgM : PrgM (prgGetField (fun n => n.y)) := by
  exact PrgM.getField (fun n => n.y) (fun n => rfl)

theorem mAbw_prgM : PrgM mAbw := by
  unfold mAbw
  apply PrgM.bind
  · exact fetch_prgM
  · intro lo
    apply PrgM.bind
    · exact fetch_prgM
    · intro hi
      exact setTa_prgM _

theorem mAbsIdx_prgM (i : UInt8) (fix : Bool) : PrgM (mAbsIdx i fix) := by
  unfold mAbsIdx
  apply PrgM.bind
  · exact fetch_prgM
  · intro lo
    apply PrgM.bind
    · exact fetch_prgM
    · intro hi
      apply PrgM.bind
      · exact rdM_prgM _
      · intro _
        split
        · apply PrgM.bind
          · exact setTa_prgM _
          · intro _
            split
            · exact rdM_prgM _
            · exact PrgM.pure ()
        · exact setTa_prgM _

theorem mIxw_prgM : PrgM mIxw := by
  unfold mIxw
  apply PrgM.bind
  · exact fetch_prgM
  · intro p
    apply PrgM.bind
    · exact rdM_prgM _
    · intro _
      change PrgM (do
        let x ← prgGetField (fun n => n.x)
        let p := p + x
        let lo ← rd p.toUInt16
        let hi ← rd (p + 1).toUInt16
        setTa (lo.toUInt16 ||| (hi.toUInt16 <<< 8)))
      apply PrgM.bind
      · exact getX_prgM
      · intro x
        apply PrgM.bind
        · exact rd_prgM _
        · intro lo
          apply PrgM.bind
          · exact rd_prgM _
          · intro hi
            exact setTa_prgM _

theorem mIy_prgM (fix : Bool) : PrgM (mIy fix) := by
  unfold mIy
  apply PrgM.bind
  · exact fetch_prgM
  · intro p
    apply PrgM.bind
    · exact rd_prgM _
    · intro lo
      change PrgM (do
        let y ← prgGetField (fun n => n.y)
        let tr : UInt16 := lo.toUInt16 + y.toUInt16
        let hi ← rd (p + 1).toUInt16
        let ta : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
        rdM ta
        if tr &&& 0xFF00 != 0 then
          setTa (ta + 0x100)
          if fix then rdM (ta + 0x100)
        else setTa ta)
      apply PrgM.bind
      · exact getY_prgM
      · intro y
        apply PrgM.bind
        · exact rd_prgM _
        · intro hi
          apply PrgM.bind
          · exact rdM_prgM _
          · intro _
            split
            · apply PrgM.bind
              · exact setTa_prgM _
              · intro _
                split
                · exact rdM_prgM _
                · exact PrgM.pure ()
            · exact setTa_prgM _

theorem mZi_prgM (i : UInt8) : PrgM (mZi i) := by
  unfold mZi
  apply PrgM.bind
  · exact fetch_prgM
  · intro z
    apply PrgM.bind
    · exact rdM_prgM _
    · intro _
      exact setTa_prgM _

theorem addr_prgM (m : Mode) : PrgM (addr m) := by
  cases m <;> simp only [addr]
  · apply PrgM.bind
    · exact mAbw_prgM
    · intro _
      apply PrgM.bind
      · exact getTa_prgM
      · intro ta
        exact rdM_prgM ta
  · exact mAbw_prgM
  · apply PrgM.getBindField (fun n => n.pc)
    · intro n
      rfl
    · intro pc
      exact rdM_prgM pc
  · apply PrgM.getBindField (fun n => n.x) (fun x => do
      mAbsIdx x false
      let ta ← getTa
      rdM ta)
    · intro n
      rfl
    · intro x
      apply PrgM.bind
      · exact mAbsIdx_prgM x false
      · intro _
        apply PrgM.bind
        · exact getTa_prgM
        · intro ta
          exact rdM_prgM ta
  · apply PrgM.getBindField (fun n => n.x) (fun x => mAbsIdx x true)
    · intro n
      rfl
    · intro x
      exact mAbsIdx_prgM x true
  · apply PrgM.getBindField (fun n => n.x) (fun x => mAbsIdx x false)
    · intro n
      rfl
    · intro x
      exact mAbsIdx_prgM x false
  · apply PrgM.getBindField (fun n => n.y) (fun y => do
      mAbsIdx y false
      let ta ← getTa
      rdM ta)
    · intro n
      rfl
    · intro y
      apply PrgM.bind
      · exact mAbsIdx_prgM y false
      · intro _
        apply PrgM.bind
        · exact getTa_prgM
        · intro ta
          exact rdM_prgM ta
  · apply PrgM.getBindField (fun n => n.y) (fun y => mAbsIdx y true)
    · intro n
      rfl
    · intro y
      exact mAbsIdx_prgM y true
  · apply PrgM.getBindField (fun n => n.y) (fun y => mAbsIdx y false)
    · intro n
      rfl
    · intro y
      exact mAbsIdx_prgM y false
  · apply PrgM.bind
    · exact fetch_prgM
    · intro v
      exact setRm_prgM v
  · apply PrgM.getBindField (fun n => n.pc)
    · intro n
      rfl
    · intro pc
      exact rdM_prgM pc
  · apply PrgM.bind
    · exact fetch_prgM
    · intro lo
      apply PrgM.bind
      · exact fetch_prgM
      · intro hi
        apply PrgM.bind
        · exact rd_prgM _
        · intro l
          apply PrgM.bind
          · exact rd_prgM _
          · intro h
            exact setTa_prgM _
  · apply PrgM.bind
    · exact mIxw_prgM
    · intro _
      apply PrgM.bind
      · exact getTa_prgM
      · intro ta
        exact rdM_prgM ta
  · exact mIxw_prgM
  · apply PrgM.bind
    · exact mIy_prgM false
    · intro _
      apply PrgM.bind
      · exact getTa_prgM
      · intro ta
        exact rdM_prgM ta
  · exact mIy_prgM true
  · exact mIy_prgM false
  · apply PrgM.bind
    · exact fetch_prgM
    · intro o
      exact setTa_prgM _
  · apply PrgM.bind
    · exact fetch_prgM
    · intro v
      apply PrgM.bind
      · exact setTa_prgM _
      · intro _
        apply PrgM.bind
        · exact getTa_prgM
        · intro ta
          exact rdM_prgM ta
  · apply PrgM.bind
    · exact fetch_prgM
    · intro v
      exact setTa_prgM _
  · apply PrgM.getBindField (fun n => n.x) (fun x => do
      mZi x
      let ta ← getTa
      rdM ta)
    · intro n
      rfl
    · intro x
      apply PrgM.bind
      · exact mZi_prgM x
      · intro _
        apply PrgM.bind
        · exact getTa_prgM
        · intro ta
          exact rdM_prgM ta
  · apply PrgM.getBindField (fun n => n.x)
    · intro n
      rfl
    · intro x
      exact mZi_prgM x
  · apply PrgM.getBindField (fun n => n.y) (fun y => do
      mZi y
      let ta ← getTa
      rdM ta)
    · intro n
      rfl
    · intro y
      apply PrgM.bind
      · exact mZi_prgM y
      · intro _
        apply PrgM.bind
        · exact getTa_prgM
        · intro ta
          exact rdM_prgM ta
  · apply PrgM.getBindField (fun n => n.y)
    · intro n
      rfl
    · intro y
      exact mZi_prgM y

/-- Local unfolding of the interrupt tail, kept separate from the older congruence module
so its simp environment does not leak into the fixed-ROM proofs. -/
def prgInterruptTail (pc : UInt16) : M Unit := do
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

theorem interruptTail_prgM (pc : UInt16) : PrgM (prgInterruptTail pc) := by
  unfold prgInterruptTail
  apply PrgM.bind (push_prgM _)
  intro _
  apply PrgM.bind (push_prgM _)
  intro _
  apply PrgM.getRaw
  · intro n3
    dsimp only
    cases n3.nmiShould
    · apply PrgM.bind (fault_prgM _)
      intro _
      apply PrgM.bind (by apply PrgM.modify; intro n; rfl)
      intro _
      apply PrgM.getRaw
      · intro n4
        apply PrgM.getRaw
        · intro n5
          apply PrgM.bind (push_prgM _)
          intro _
          apply PrgM.bind (modP_prgM _)
          intro _
          apply PrgM.bind (rd_prgM _)
          intro lo
          apply PrgM.bind (rd_prgM _)
          intro hi
          apply PrgM.modify
          intro n
          rfl
        · intro n
          rfl
      · intro n
        rfl
    · apply PrgM.bind (by apply PrgM.modify; intro n; rfl)
      intro _
      apply PrgM.getRaw
      · intro n4
        apply PrgM.getRaw
        · intro n5
          apply PrgM.bind (push_prgM _)
          intro _
          apply PrgM.bind (modP_prgM _)
          intro _
          apply PrgM.bind (rd_prgM _)
          intro lo
          apply PrgM.bind (rd_prgM _)
          intro hi
          apply PrgM.modify
          intro n
          rfl
        · intro n
          rfl
      · intro n
        rfl
  · intro n
    rfl

set_option maxHeartbeats 1000000 in
theorem interrupt_prgM : PrgM interrupt := by
  unfold interrupt
  change PrgM (MonadState.get >>= fun n0 => rd n0.pc >>= fun _ =>
    MonadState.get >>= fun n1 => rd n1.pc >>= fun _ =>
      MonadState.get >>= fun n2 => prgInterruptTail n2.pc)
  apply PrgM.getRaw
  · intro n0
    apply PrgM.bind (rd_prgM _)
    intro _
    apply PrgM.getRaw
    · intro n1
      apply PrgM.bind (rd_prgM _)
      intro _
      apply PrgM.getRaw
      · intro n2
        exact interruptTail_prgM n2.pc
      · intro n
        rfl
    · intro n
      rfl
  · intro n
    rfl

end NesMario
