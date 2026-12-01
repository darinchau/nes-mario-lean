import NesMario.Proofs.StepCongCpu
import NesMario.Proofs.GenBus

/-!
# Exact 6502 instruction congruence

Instruction bodies preserve the observable projection `Nes.clean`.  This module keeps the
large opcode case split separate from the bus and addressing proofs.
-/
namespace NesMario
open Flag

theorem adc_cong (m : UInt8) : CongM (adc m) := by
  apply CongM.modify
  intro n
  rfl

theorem cmp_cong (r m : UInt8) : CongM (cmp r m) := by
  exact modP_cong _

theorem accOp_cong (f : UInt8 → Bool → UInt8 × Bool) : CongM (accOp f) := by
  unfold accOp
  apply CongM.getBindField (fun n => n.a) (fun a => do
    let (r, c) := f a (← flag C)
    modify fun n => { n with a := r, p := setNZ (setFlag n.p C c) r })
  · intro n
    rfl
  · intro a
    apply CongM.bind (flag_cong C)
    intro c
    apply CongM.modify
    intro n
    rfl

theorem rmw_cong (f : UInt8 → Bool → UInt8 × Option Bool) : CongM (rmw f) := by
  unfold rmw
  apply CongM.bind getTa_cong
  intro ta
  apply CongM.getBindField (fun n => n.rm) (fun m => do
    wr ta m
    let (r, c) := f m (← flag C)
    modP fun p => setNZ (match c with | some c => setFlag p C c | none => p) r
    setRm r
    wr ta r)
  · intro n
    rfl
  · intro m
    apply CongM.bind (wr_cong ta m)
    intro _
    apply CongM.bind (flag_cong C)
    intro cFlag
    rcases h : f m cFlag with ⟨r, c⟩
    simp only [h]
    apply CongM.bind (modP_cong _)
    intro _
    apply CongM.bind (setRm_cong _)
    intro _
    exact wr_cong ta r

theorem branch_cong (cond : Bool) : CongM (branch cond) := by
  unfold branch
  cases cond
  · exact CongM.pure ()
  · apply CongM.getBindField (fun n => n.pc) (fun pc => do
      let _ ← rd pc
      let tr := (← getTa) + pc
      if tr &&& 0xFF00 != pc &&& 0xFF00 then let _ ← rd pc
      modify fun n => { n with pc := tr })
    · intro n
      rfl
    · intro pc
      apply CongM.bind (rd_cong pc)
      intro _
      apply CongM.bind getTa_cong
      intro ta
      dsimp only
      split
      · apply CongM.bind (rd_cong pc)
        intro _
        apply CongM.modify
        intro n
        rfl
      · apply CongM.modify
        intro n
        rfl

theorem withTaRm_cong (body : UInt16 → UInt8 → M Unit)
    (h : ∀ ta m, CongM (body ta m)) :
    CongM (do
      let ta ← getTa
      let m ← getField (fun n => n.rm)
      body ta m) := by
  apply CongM.bind getTa_cong
  intro ta
  apply CongM.bind getRm_cong
  intro m
  exact h ta m

end NesMario
