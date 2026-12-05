import NesMario.Proofs.RouteExec
import NesMario.Proofs.PcM
import NesMario.Proofs.CpuRam

/-!
# Route-safe control-flow bodies

Stack-based control flow reads or writes only the stack region. The route bytes
are at `$075f`–`$0770`, outside the `$0100`–`$01ff` stack window.
-/
namespace NesMario.Bounds

open NesMario
set_option maxHeartbeats 1000000
set_option maxRecDepth 1000000

/-- RTS reads the stack and updates PC, preserving CPU RAM. -/
theorem exec_ram_RTS (n : Nes) :
    ((NesMario.exec .RTS).run n).2.ram = n.ram := by
  simp [NesMario.exec, NesMario.pullS, StateT.run, StateT.bind, StateT.get,
    StateT.pure, StateT.run_bind, StateT.run_get, StateT.run_pure,
    StateT.run_modify, modify, StateT.modifyGet, modifyGet,
    MonadStateOf.modifyGet, MonadState.modifyGet, MonadState.get, getThe,
    MonadStateOf.get, instMonadStateOfMonadStateOf,
    instMonadStateOfStateTOfMonad, Bind.bind, Pure.pure, bindId, pureId,
    rd, rd_run, rawRead_ram, busRead_ram]

/-- RTI reads the stack and updates status and PC, preserving CPU RAM. -/
theorem exec_ram_RTI (n : Nes) :
    ((NesMario.exec .RTI).run n).2.ram = n.ram := by
  simp [NesMario.exec, NesMario.pullS, StateT.run, StateT.bind, StateT.get,
    StateT.pure, StateT.run_bind, StateT.run_get, StateT.run_pure,
    StateT.run_modify, modify, StateT.modifyGet, modifyGet,
    MonadStateOf.modifyGet, MonadState.modifyGet, MonadState.get, getThe,
    MonadStateOf.get, instMonadStateOfMonadStateOf,
    instMonadStateOfStateTOfMonad, Bind.bind, Pure.pure, bindId, pureId,
    rd, rd_run, rawRead_ram, busRead_ram, NesMario.modP]

/-- A RAM-preserving instruction body satisfies the route-body law. -/
theorem execRouteLaw_of_ram_preserving {mn : Mn}
    (hram : ∀ n : Nes, ((NesMario.exec mn).run n).2.ram = n.ram) :
    ExecRouteLaw mn := by
  intro n hn hv
  have hi : RouteInv (NesMario.exec mn) := by
    intro n hn
    constructor
    · rw [hram]
      exact hn
    · simp [machineRouteKey, hram]
  exact ⟨(hi n hn).1, Or.inl (Or.inl (hi n hn).2.symm)⟩

/-- RTS is route-safe without a stack-destination assumption. -/
theorem execRouteLaw_RTS : ExecRouteLaw .RTS :=
  execRouteLaw_of_ram_preserving exec_ram_RTS

/-- RTI is route-safe without a stack-destination assumption. -/
theorem execRouteLaw_RTI : ExecRouteLaw .RTI :=
  execRouteLaw_of_ram_preserving exec_ram_RTI

set_option maxHeartbeats 1000000 in
theorem execRouteLaw_JSR : ExecRouteLaw .JSR := by
  intro n hn hv
  constructor
  · exact (NesMario.exec_ramSize .JSR n).trans hn
  · left; left
    simp only [NesMario.exec, StateT.run_bind, StateT.run_get,
      StateT.run_modify, rd_run, busRead_ram, bindId, pureId, mapId]
    change machineRouteKey n =
      machineRouteKey ((StateT.run (NesMario.push _)
        (StateT.run (NesMario.push _) _).2).2)
    rw [push_machineRouteKey, push_machineRouteKey]
    all_goals simp [machineRouteKey, ramRouteKey, busRead_ram, hn]

/-- Control-flow bodies covered by this route proof. -/
def RouteControlMn : Mn → Bool
  | .RTS | .RTI | .JSR => true
  | _ => false

/-- Dispatch for the control-flow body fragment. -/
theorem execRouteLaw_of_control {mn : Mn}
    (h : RouteControlMn mn = true) : ExecRouteLaw mn := by
  cases mn <;> simp only [RouteControlMn] at h
  all_goals try { exact (Bool.false_eq_true.mp h).elim }
  case RTS => exact execRouteLaw_RTS
  case RTI => exact execRouteLaw_RTI
  case JSR => exact execRouteLaw_JSR

end NesMario.Bounds
