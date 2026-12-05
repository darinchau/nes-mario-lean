import NesMario.Proofs.PcAddr

namespace NesMario

/-- Bodies that do not directly replace or conditionally change the program counter. -/
def LinearMn : Mn → Bool
  | .BCC | .BCS | .BEQ | .BMI | .BNE | .BPL | .BVC | .BVS
  | .BRK | .JSR | .JMP | .RTS | .RTI => false
  | _ => true

/-- A linear body does not change the program counter beyond its fetch delta. -/
theorem exec_pc_linear (mn : Mn) (h : LinearMn mn = true) : PcM 0 (exec mn) := by
  cases mn <;> simp [LinearMn] at h ⊢
  case ASL =>
    change PcM 0 ((MonadState.get : M Nes) >>= fun _ => rmw _)
    simpa [UInt16.add_zero] using (PcM.bind PcM.get (fun _ => rmw_pcM _))
  case LSR =>
    change PcM 0 ((MonadState.get : M Nes) >>= fun _ => rmw _)
    simpa [UInt16.add_zero] using (PcM.bind PcM.get (fun _ => rmw_pcM _))
  case ROL =>
    change PcM 0 ((MonadState.get : M Nes) >>= fun _ => rmw _)
    simpa [UInt16.add_zero] using (PcM.bind PcM.get (fun _ => rmw_pcM _))
  case ROR =>
    change PcM 0 ((MonadState.get : M Nes) >>= fun _ => rmw _)
    simpa [UInt16.add_zero] using (PcM.bind PcM.get (fun _ => rmw_pcM _))
  case INC =>
    change PcM 0 ((MonadState.get : M Nes) >>= fun _ => rmw _)
    simpa [UInt16.add_zero] using (PcM.bind PcM.get (fun _ => rmw_pcM _))
  case DEC =>
    change PcM 0 ((MonadState.get : M Nes) >>= fun _ => rmw _)
    simpa [UInt16.add_zero] using (PcM.bind PcM.get (fun _ => rmw_pcM _))
  all_goals intro n
  all_goals
    simp [exec, PcM, StateT.run, StateT.run_get, StateT.run_bind, StateT.run_pure,
      StateT.get, StateT.bind, StateT.pure, StateT.modifyGet, StateT.run_modify,
      Bind.bind, Pure.pure, modify, MonadState.get, getThe, MonadStateOf.get,
      MonadStateOf.modifyGet, MonadState.modifyGet, instMonadStateOfMonadStateOf,
      instMonadStateOfStateTOfMonad, pureId, bindId, mapId, UInt16.add_zero,
      rmw, push, pullS, rd, wr, rdM, getTa, flag, modP, setA, setX, setY, adc, cmp,
      rawRead_pc, rawWrite_pc, busRead_pc]
  all_goals try simp only [rawWrite_pc, rawRead_pc, busRead_pc]
  all_goals try simp [setRm, modify, modifyGet, StateT.run, StateT.run_modify,
    StateT.run_modifyGet, StateT.modifyGet, MonadStateOf.modifyGet, MonadStateOf.get,
    getThe, instMonadStateOfMonadStateOf, instMonadStateOfStateTOfMonad,
    rawWrite_pc, rawRead_pc, busRead_pc]
  all_goals try rfl
  all_goals try split <;> rfl

end NesMario
