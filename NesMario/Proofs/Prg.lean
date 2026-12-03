import NesMario.Proofs.Boot
import NesMario.Proofs.GenBus
import NesMario.Proofs.PrgM

namespace NesMario

open NesMario.Gen

set_option maxHeartbeats 1000000 in
@[simp] theorem branch_prg (cond : Bool) (n : Nes) : (NesMario.branch cond).run n |>.2.prg = n.prg := by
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

/-- Direct StateM application form used after `StateT.run` reduction. -/
@[simp] theorem branch_prg_apply (cond : Bool) (n : Nes) :
    (NesMario.branch cond n).2.prg = n.prg := by
  change (NesMario.branch cond).run n |>.2.prg = n.prg
  exact branch_prg cond n

set_option maxHeartbeats 1000000 in
theorem exec_prg (mn : Mn) (n : Nes) : (NesMario.exec mn).run n |>.2.prg = n.prg := by
  cases mn <;>
    simp [NesMario.exec, NesMario.accOp, NesMario.adc, NesMario.cmp, NesMario.aslF,
      NesMario.lsrF, NesMario.rolF, NesMario.rorF, NesMario.flag, NesMario.modP, NesMario.setA,
      NesMario.setX, NesMario.setY, NesMario.rmw, NesMario.push,
      NesMario.pullS, NesMario.wr, NesMario.rd, NesMario.getTa, NesMario.setRm,
      StateT.run, StateT.run_get, StateT.run_bind, StateT.run_pure, StateT.get,
      StateT.bind, StateT.pure, StateT.modifyGet, StateT.run_modify, Bind.bind,
      Pure.pure, modify, MonadState.get, getThe, MonadStateOf.get,
      MonadStateOf.modifyGet, MonadState.modifyGet, instMonadStateOfMonadStateOf,
      instMonadStateOfStateTOfMonad, pureId, bindId, mapId]
  all_goals try (split <;> rfl)

@[simp] theorem rd_prg (a : UInt16) (n : Nes) : (NesMario.rd a).run n |>.2.prg = n.prg := by
  simp [NesMario.rd, StateT.run, StateT.modifyGet, StateT.run_modify,
    Bind.bind, Pure.pure, modify, MonadState.get, getThe, MonadStateOf.get,
    MonadStateOf.modifyGet, MonadState.modifyGet, instMonadStateOfMonadStateOf,
    instMonadStateOfStateTOfMonad, pureId, bindId, mapId]

@[simp] theorem rd_prg_apply (a : UInt16) (n : Nes) : (NesMario.rd a n).2.prg = n.prg := by
  change (NesMario.rd a).run n |>.2.prg = n.prg
  exact rd_prg a n

@[simp] theorem wr_prg (a : UInt16) (v : UInt8) (n : Nes) : (NesMario.wr a v n).2.prg = n.prg := by
  simp [NesMario.wr, StateT.run, StateT.modifyGet, StateT.run_modify,
    Bind.bind, Pure.pure, modify, MonadState.get, getThe, MonadStateOf.get,
    MonadStateOf.modifyGet, MonadState.modifyGet, instMonadStateOfMonadStateOf,
    instMonadStateOfStateTOfMonad, pureId, bindId, mapId]

@[simp] theorem fetch_prg_apply (n : Nes) : (NesMario.fetch n).2.prg = n.prg := by
  change (NesMario.fetch.run n).2.prg = n.prg
  exact fetch_run_prg n

theorem addr_prg (m : Mode) (n : Nes) : (NesMario.addr m).run n |>.2.prg = n.prg := by
  exact addr_prgM m n

theorem interrupt_prg (n : Nes) : (NesMario.interrupt.run n).2.prg = n.prg := by
  exact interrupt_prgM n

set_option maxHeartbeats 1000000 in
theorem cpuTick_prg (n : Nes) : (NesMario.cpuTick.run n).2.prg = n.prg := by
  unfold NesMario.cpuTick
  apply PrgM.getRaw
  · intro n0
    split
    · exact PrgM.pure ()
    · apply PrgM.bind fetch_prgM
      intro opc
      dsimp only
      apply PrgM.bind (addr_prgM _)
      intro _
      apply PrgM.bind (show PrgM (NesMario.exec _) from fun n => exec_prg _ n)
      intro _
      apply PrgM.getRaw
      · intro n1
        split
        · exact interrupt_prgM
        · exact PrgM.pure ()
      · intro n1
        rfl
  · intro n0
    rfl

theorem stepAux_prg (pad : UInt8) (fuel : Nat) (n : Nes) :
    (NesMario.stepAux pad fuel n).prg = n.prg := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    rw [NesMario.stepAux_succ]
    split
    · rfl
    · simp only
      split
      · exact cpuTick_prg n
      · calc
          (NesMario.stepAux pad fuel (NesMario.cpuTick.run n).2).prg =
              (NesMario.cpuTick.run n).2.prg := ih _
          _ = n.prg := cpuTick_prg n

theorem step_prg (pad : UInt8) (n : Nes) (fuel : Nat) :
    (NesMario.step pad n fuel).prg = n.prg := by
  simp only [NesMario.step]
  exact stepAux_prg pad fuel _

end NesMario
