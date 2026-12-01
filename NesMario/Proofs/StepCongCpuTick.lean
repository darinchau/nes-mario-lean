import NesMario.Proofs.StepCongExecCases

/-! # CPU-tick and frame-step congruence

The opcode and addressing proofs are in `StepCongExecCases`.  This file closes the remaining
`CongF (step pad)` obligation: `cpuTick` preserves the cleaned machine state, and `stepAux` is
proved by induction on its fuel.  The induction is stated for arbitrary pairs with equal cleaned
states because a CPU tick can change the erased `cyc` and `fault` fields.
-/
namespace NesMario
open Flag

theorem CongM.getRaw {α : Type} (g : Nes → M α)
    (hg : ∀ n, CongM (g n)) (hgc : ∀ n, g (Nes.clean n) = g n) :
    CongM (get >>= g) := by
  intro n
  change ((g n).run n).1 = ((g (Nes.clean n)).run (Nes.clean n)).1 ∧
    Nes.clean ((g n).run n).2 = Nes.clean ((g (Nes.clean n)).run (Nes.clean n)).2
  rw [hgc n]
  exact hg n n

def interruptTail (pc : UInt16) : M Unit := do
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

set_option maxHeartbeats 1000000 in
theorem interruptTail_cong (pc : UInt16) : CongM (interruptTail pc) := by
  unfold interruptTail
  apply CongM.bind (push_cong _)
  intro _
  apply CongM.bind (push_cong _)
  intro _
  apply CongM.getRaw
  · intro n3
    dsimp only
    cases n3.nmiShould
    · apply CongM.bind (fault_cong _)
      intro _
      apply CongM.bind (by apply CongM.modify; intro n; rfl)
      intro _
      apply CongM.getRaw
      · intro n4
        apply CongM.getRaw
        · intro n5
          apply CongM.bind (push_cong _)
          intro _
          apply CongM.bind (modP_cong _)
          intro _
          apply CongM.bind (rd_cong _)
          intro lo
          apply CongM.bind (rd_cong _)
          intro hi
          apply CongM.modify
          intro n
          rfl
        · intro n
          rfl
      · intro n
        rfl
    · apply CongM.bind (by apply CongM.modify; intro n; rfl)
      intro _
      apply CongM.getRaw
      · intro n4
        apply CongM.getRaw
        · intro n5
          apply CongM.bind (push_cong _)
          intro _
          apply CongM.bind (modP_cong _)
          intro _
          apply CongM.bind (rd_cong _)
          intro lo
          apply CongM.bind (rd_cong _)
          intro hi
          apply CongM.modify
          intro n
          rfl
        · intro n
          rfl
      · intro n
        rfl
  · intro n
    rfl

set_option maxHeartbeats 1000000 in
theorem interrupt_cong : CongM interrupt := by
  unfold interrupt
  change CongM (get >>= fun n0 => rd n0.pc >>= fun _ =>
    get >>= fun n1 => rd n1.pc >>= fun _ =>
      get >>= fun n2 => interruptTail n2.pc)
  apply CongM.getRaw
  · intro n0
    apply CongM.bind (rd_cong _)
    intro _
    apply CongM.getRaw
    · intro n1
      apply CongM.bind (rd_cong _)
      intro _
      apply CongM.getRaw
      · intro n2
        exact interruptTail_cong n2.pc
      · intro n
        rfl
    · intro n
      rfl
  · intro n
    rfl

set_option maxHeartbeats 1000000 in
theorem cpuTick_cong : CongM cpuTick := by
  unfold cpuTick
  apply CongM.getRaw
  · intro n
    split
    · exact CongM.pure ()
    · apply CongM.bind fetch_cong
      intro opc
      dsimp only
      apply CongM.bind (addr_cong _)
      intro _
      apply CongM.bind (exec_cong _)
      intro _
      apply CongM.getRaw
      · intro n'
        split
        · exact interrupt_cong
        · exact CongM.pure ()
      · intro n'
        rfl
  · intro n
    rfl

theorem stepAux_cong (pad : UInt8) (fuel : Nat) : ∀ n m : Nes,
    Nes.clean n = Nes.clean m →
      Nes.clean (stepAux pad fuel n) = Nes.clean (stepAux pad fuel m) := by
  induction fuel with
  | zero =>
      intro n m hnm
      rw [stepAux_zero, stepAux_zero]
      change { Nes.clean n with frozen := true } =
        { Nes.clean m with frozen := true }
      rw [hnm]
  | succ fuel ih =>
      intro n m hnm
      have hfr : n.frameReady = m.frameReady := by
        have h := congrArg (fun x : Nes => x.frameReady) hnm
        simpa using h
      cases hn : n.frameReady with
      | true =>
          have hm : m.frameReady = true := by rw [← hfr]; exact hn
          rw [stepAux_succ_of_frameReady _ _ _ hn,
            stepAux_succ_of_frameReady _ _ _ hm]
          change { Nes.clean n with frameReady := false } =
            { Nes.clean m with frameReady := false }
          rw [hnm]
      | false =>
          have hm : m.frameReady = false := by rw [← hfr]; exact hn
          rw [stepAux_succ_of_not_frameReady _ _ _ hn,
            stepAux_succ_of_not_frameReady _ _ _ hm]
          have hstates : Nes.clean (cpuTick.run n).2 = Nes.clean (cpuTick.run m).2 := by
            calc
              Nes.clean (cpuTick.run n).2 = Nes.clean (cpuTick.run (Nes.clean n)).2 :=
                (cpuTick_cong n).2
              _ = Nes.clean (cpuTick.run (Nes.clean m)).2 := by rw [hnm]
              _ = Nes.clean (cpuTick.run m).2 := (cpuTick_cong m).2.symm
          have hfrozen : (cpuTick.run n).2.frozen = (cpuTick.run m).2.frozen := by
            have h := congrArg (fun x : Nes => x.frozen) hstates
            simpa using h
          cases hn1 : (cpuTick.run n).2.frozen with
          | true =>
              have hm1 : (cpuTick.run m).2.frozen = true := by rw [← hfrozen]; exact hn1
              simp only [hn1, hm1, ite_true]
              exact hstates
          | false =>
              have hm1 : (cpuTick.run m).2.frozen = false := by rw [← hfrozen]; exact hn1
              simp only [hn1, hm1, ite_false]
              exact ih _ _ hstates

theorem step_cong (pad : UInt8) : CongF (step pad) := by
  intro n
  unfold step
  apply stepAux_cong pad 200000
  rfl

end NesMario
