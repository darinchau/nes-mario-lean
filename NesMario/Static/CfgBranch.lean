import NesMario.Static.CfgLinear
import NesMario.Proofs.PcM

namespace NesMario.Static

/-- State after fetching a branch opcode and its relative operand. -/
def BranchBase (n : Nes) : Nes :=
  (StateT.run (addr .rel) (StateT.run fetch n).2).2

/-- The operand fetch performed by relative addressing. -/
def BranchOffset (n : Nes) : UInt8 :=
  (fetch.run (fetch.run n).2).1

/-- Exact PC after a branch, before the optional final interrupt. -/
def branchPcAt (mn : Mn) (n : Nes) : UInt16 :=
  let base := BranchBase n
  if BranchCond mn base.p then base.pc + base.ta else base.pc

theorem branch_base_pc (n : Nes) : (BranchBase n).pc = n.pc + 2 := by
  have h := PcM.bind (f := fetch) (g := fun _ => addr .rel)
    fetch_pcM (fun _ => addr_pcM .rel)
  simpa [BranchBase, PcM, StateT.run_bind, bindId, UInt16.add_assoc,
    UInt16.add_zero, modePcDelta] using h n

theorem branch_base_ta (n : Nes) :
    (BranchBase n).ta = signExtend (BranchOffset n) := by
  simpa [BranchBase, BranchOffset, signExtend] using
    (addr_rel_ta (StateT.run fetch n).2)

theorem branchOffset_eq (n : Nes) (hprg : n.prg = smbPrg)
    (hpc1 : (fetch.run n).2.pc ≥ 0x8000) :
    BranchOffset n = romByteAt (n.pc + 1) := by
  unfold BranchOffset
  rw [fetch_eq_romByteAt (fetch.run n).2 hpc1 (by rw [fetch_run_prg, hprg])]
  rw [fetch_run_pc]

/-- Exact CPU branch PC, with no final interrupt. -/
theorem cpuTick_branch_pc (n : Nes) (mn : Mn) (hbr : BranchMn mn = true)
    (hfrozen : n.frozen = false)
    (hop : (opTable[(fetch.run n).1.toNat]!).1 = mn)
    (hod : (opTable[(fetch.run n).1.toNat]!).2 = .rel)
    (hnmi : (((do let _ ← fetch; addr .rel; exec mn).run n).2).nmiDelay = false) :
    (cpuTick.run n).2.pc = branchPcAt mn n := by
  rw [cpuTick_run_core n mn .rel hfrozen hop hod hnmi]
  rw [exec_branch mn hbr]
  simpa [branchPcAt, BranchBase] using
    (branch_pc (BranchBase n) (BranchCond mn (BranchBase n).p))

theorem branchPcAt_mem_staticSuccessors (n : Nes) (mn : Mn)
    (hbranch : BranchMn mn = true)
    (hpc : n.pc ≥ 0x8000)
    (hbyte : (opTable[(romByteAt n.pc).toNat]!).1 = mn)
    (hmode : (opTable[(romByteAt n.pc).toNat]!).2 = .rel)
    (hoff : BranchOffset n = romByteAt (n.pc + 1)) :
    branchPcAt mn n ∈ staticSuccessors n.pc := by
  have hb := branch_base_pc n
  have ht := branch_base_ta n
  rw [hoff] at ht
  by_cases hcond : BranchCond mn (BranchBase n).p <;>
    cases mn <;> simp [BranchMn] at hbranch
  all_goals
    simp [branchPcAt, staticSuccessors, hpc, hbyte, hmode, hb, ht, modeLength, hcond]

/-- A decoded, non-frozen branch with no final NMI follows a static CFG edge. -/
theorem cpuTick_branch_staticSuccessors (n : Nes) (mn : Mn)
    (hbr : BranchMn mn = true)
    (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hpc1 : (fetch.run n).2.pc ≥ 0x8000)
    (hfrozen : n.frozen = false)
    (hop : (opTable[(fetch.run n).1.toNat]!).1 = mn)
    (hod : (opTable[(fetch.run n).1.toNat]!).2 = .rel)
    (hnmi : (((do let _ ← fetch; addr .rel; exec mn).run n).2).nmiDelay = false) :
    (cpuTick.run n).2.pc ∈ staticSuccessors n.pc := by
  rw [cpuTick_branch_pc n mn hbr hfrozen hop hod hnmi]
  have hf := fetch_eq_romByteAt n hpc hprg
  rw [hf] at hop hod
  exact branchPcAt_mem_staticSuccessors n mn hbr hpc hop hod
    (branchOffset_eq n hprg hpc1)

end NesMario.Static
