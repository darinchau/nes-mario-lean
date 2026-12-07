import NesMario.Static.CfgBranch

/-!
# Direct absolute jump linkage

`JMP` and the call half of `JSR` install the absolute `ta` operand.  The static
successor table also contains the JSR return edge; that edge is a separate stack
obligation, not a claim about the next PC of JSR itself.
-/
namespace NesMario.Static

/-- State after an opcode fetch followed by absolute-write addressing (`JMP`/`JSR` use `.abw`). -/
def JumpBase (n : Nes) : Nes :=
  (StateT.run (addr .abw) (StateT.run fetch n).2).2

theorem jump_base_ta_formula (n : Nes) :
    (JumpBase n).ta =
      (fetch.run (fetch.run n).2).1.toUInt16 |||
        ((fetch.run (fetch.run (fetch.run n).2).2).1.toUInt16 <<< 8) := by
  exact mAbw_ta (StateT.run fetch n).2

/-- Absolute addressing reads the little-endian ROM operand. -/
theorem jump_base_ta_rom (n : Nes) (hprg : n.prg = smbPrg)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) :
    (JumpBase n).ta = romWordAt (n.pc + 1) := by
  have hpc1' : (StateT.run fetch n).2.pc ≥ 0x8000 := by
    simpa using hpc1
  have hpc2' : (StateT.run fetch (StateT.run fetch n).2).2.pc ≥ 0x8000 := by
    simpa [fetch_run_pc, UInt16.add_assoc] using hpc2
  have hprg1 : (StateT.run fetch n).2.prg = smbPrg := by
    rw [fetch_run_prg, hprg]
  have hprg2 : (StateT.run fetch (StateT.run fetch n).2).2.prg = smbPrg := by
    rw [fetch_run_prg, fetch_run_prg, hprg]
  have h1 := fetch_eq_romByteAt (StateT.run fetch n).2 hpc1' hprg1
  have h2 := fetch_eq_romByteAt (StateT.run fetch (StateT.run fetch n).2).2 hpc2' hprg2
  have h1' : (StateT.run fetch (StateT.run fetch n).2).1 = romByteAt (n.pc + 1) := by
    simpa using h1
  have h2' : (StateT.run fetch (StateT.run fetch (StateT.run fetch n).2).2).1 =
      romByteAt (n.pc + 2) := by
    simpa [fetch_run_pc, UInt16.add_assoc] using h2
  rw [jump_base_ta_formula]
  unfold romWordAt
  rw [h1', h2']
  simp [UInt16.add_assoc]

theorem exec_jmp_pc (n : Nes) :
    (StateT.run (exec .JMP) n).2.pc = n.ta := by
  simp [exec, StateT.run, StateT.run_bind, StateT.bind, StateT.get, StateT.pure,
    StateT.run_modify, modify, StateT.modifyGet, modifyGet,
    MonadStateOf.modifyGet, MonadState.modifyGet, MonadState.get, getThe,
    MonadStateOf.get, instMonadStateOfMonadStateOf,
    instMonadStateOfStateTOfMonad, Bind.bind, Pure.pure, bindId, pureId]

theorem exec_jsr_pc (n : Nes) :
    (StateT.run (exec .JSR) n).2.pc = n.ta := by
  simp only [exec, StateT.run, StateT.bind, StateT.get, StateT.pure,
    StateT.run_bind, run_get_bind, id_pure_flip, run_pure_bind,
    run_get_value, StateT.run_get, StateT.run_pure, StateT.run_modify,
    StateT.modifyGet, modify, modifyGet, MonadStateOf.modifyGet,
    MonadState.modifyGet, MonadState.get, getThe, MonadStateOf.get,
    instMonadStateOfMonadStateOf, instMonadStateOfStateTOfMonad,
    Bind.bind, Pure.pure, bindId, pureId, rd, push, wr, rd_run, wr_run, push_run,
    rawRead_pc, rawWrite_pc, rawRead_ta, rawWrite_ta, busRead_pc, busRead_ta]

/-- A fixed-ROM direct JMP lands in its statically decoded target. -/
theorem cpuTick_jmp_staticSuccessors (n : Nes) (hprg : n.prg = smbPrg)
    (hpc : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000)
    (hfrozen : n.frozen = false)
    (hop : (NesMario.opTable[(NesMario.fetch.run n).1.toNat]!).1 = .JMP)
    (hod : (NesMario.opTable[(NesMario.fetch.run n).1.toNat]!).2 = .abw)
    (hnmi : (((do let _ ← NesMario.fetch; NesMario.addr .abw; NesMario.exec .JMP).run
      n).2).nmiDelay = false) :
    (NesMario.cpuTick.run n).2.pc ∈ staticSuccessors n.pc := by
  have hbyte : (NesMario.fetch.run n).1 = romByteAt n.pc :=
    fetch_eq_romByteAt n hpc hprg
  have htable : (NesMario.opTable[(romByteAt n.pc).toNat]!) = (.JMP, .abw) := by
    rw [← hbyte]
    exact Prod.ext hop hod
  have hle := UInt16.le_iff_toNat_le.mp hpc
  have hnlt : ¬ n.pc < 0x8000 := by
    intro hlt
    have hlt' := UInt16.lt_iff_toNat_lt.mp hlt
    simp at hle hlt'
    omega
  have hcore := cpuTick_run_core n .JMP .abw hfrozen hop hod hnmi
  rw [hcore, exec_jmp_pc]
  simp only [staticSuccessors, hnlt, ↓reduceIte, htable]
  exact List.mem_singleton.mpr (jump_base_ta_rom n hprg hpc1 hpc2)

/-- JSR has its static call target as the actual next PC.  The second static
edge is the possible later return edge, not an additional next-PC outcome. -/
theorem cpuTick_jsr_staticSuccessors (n : Nes) (hprg : n.prg = smbPrg)
    (hpc : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000)
    (hfrozen : n.frozen = false)
    (hop : (NesMario.opTable[(NesMario.fetch.run n).1.toNat]!).1 = .JSR)
    (hod : (NesMario.opTable[(NesMario.fetch.run n).1.toNat]!).2 = .abw)
    (hnmi : (((do let _ ← NesMario.fetch; NesMario.addr .abw; NesMario.exec .JSR).run
      n).2).nmiDelay = false) :
    (NesMario.cpuTick.run n).2.pc ∈ staticSuccessors n.pc := by
  have hbyte : (NesMario.fetch.run n).1 = romByteAt n.pc :=
    fetch_eq_romByteAt n hpc hprg
  have htable : (NesMario.opTable[(romByteAt n.pc).toNat]!) = (.JSR, .abw) := by
    rw [← hbyte]
    exact Prod.ext hop hod
  have hle := UInt16.le_iff_toNat_le.mp hpc
  have hnlt : ¬ n.pc < 0x8000 := by
    intro hlt
    have hlt' := UInt16.lt_iff_toNat_lt.mp hlt
    simp at hle hlt'
    omega
  have hcore := cpuTick_run_core n .JSR .abw hfrozen hop hod hnmi
  rw [hcore, exec_jsr_pc]
  simp only [staticSuccessors, hnlt, ↓reduceIte, htable]
  split <;> exact List.mem_cons.mpr (Or.inl (jump_base_ta_rom n hprg hpc1 hpc2))

end NesMario.Static