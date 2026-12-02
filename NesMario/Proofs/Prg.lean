import NesMario.Proofs.Boot

namespace NesMario

@[simp] private theorem pureId_prg {α : Type} (x : α) : (pure x : Id α) = x := rfl
@[simp] private theorem bindId_prg {α β : Type} (a : Id α) (f : α → Id β) : (a >>= f) = f a := rfl
@[simp] private theorem mapId_prg {α β : Type} (f : α → β) (a : Id α) : (f <$> a) = f a := rfl

set_option maxHeartbeats 400000 in
theorem exec_prg (mn : Mn) (n : Nes) : (NesMario.exec mn).run n |>.2.prg = n.prg := by
  cases mn <;>
    (unfold NesMario.exec NesMario.accOp;
      simp [NesMario.flag, NesMario.modP, NesMario.setA, NesMario.setX,
        NesMario.setY, NesMario.rmw, NesMario.branch, NesMario.push,
        NesMario.pullS, NesMario.wr, NesMario.rd, NesMario.getTa,
        NesMario.setRm, StateT.run, StateT.bind, StateT.get, StateT.modifyGet,
        StateT.run_modify, pureId_prg, bindId_prg])

set_option maxHeartbeats 400000 in
theorem addr_prg (m : Mode) (n : Nes) : (NesMario.addr m).run n |>.2.prg = n.prg := by
  cases m <;>
    (unfold NesMario.addr NesMario.mAbw NesMario.mAbsIdx NesMario.mIxw
      NesMario.mIy NesMario.mZi;
      simp [NesMario.fetch, NesMario.rd, NesMario.wr, NesMario.setTa,
        NesMario.setRm, NesMario.rdM, NesMario.getTa, StateT.run,
        StateT.bind, StateT.get, StateT.modifyGet, StateT.run_modify,
        pureId_prg, bindId_prg, mapId_prg])
  all_goals try (split <;> rfl)
  all_goals rfl

set_option maxHeartbeats 400000 in
theorem interrupt_prg (n : Nes) : (NesMario.interrupt.run n).2.prg = n.prg := by
  unfold NesMario.interrupt
  simp [NesMario.rd, NesMario.wr, NesMario.push, NesMario.modP,
    NesMario.fault, StateT.run, StateT.bind, StateT.get, StateT.modifyGet,
    StateT.run_modify, pureId_prg, bindId_prg, mapId_prg]

set_option maxHeartbeats 400000 in
theorem cpuTick_prg (n : Nes) : (NesMario.cpuTick.run n).2.prg = n.prg := by
  simp [NesMario.cpuTick, StateT.run, StateT.bind, StateT.get, StateT.set,
    StateT.modifyGet, StateT.run_modify, pureId_prg, bindId_prg, mapId_prg]
  try (split <;> rfl)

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
