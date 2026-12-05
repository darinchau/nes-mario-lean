import NesMario.Static.Cfg
import NesMario.Rom
import NesMario.Proofs.PcM
import NesMario.Proofs.PcAddr
import NesMario.Proofs.RouteLinear

/-!
# Exact machine linkage for linear CFG steps

This module connects the compositional PC proofs to the real `cpuTick`. It does not
assert that all reachable states are linear: branches, interrupts, indirect jumps,
and stack control flow have separate successor proofs.
-/
set_option maxRecDepth 100000

namespace NesMario.Static

/-- The PC expression produced by the exact PC combinator. -/
def linearNextPc (md : Mode) (pc : UInt16) : UInt16 :=
  pc + 1 + modePcDelta md

/-- The combinator length agrees with the static instruction-length table. -/
theorem linearNextPc_eq (md : Mode) (pc : UInt16) :
    linearNextPc md pc = pc + modeLength md := by
  cases md <;> simp [linearNextPc, modePcDelta, modeLength, UInt16.add_assoc]

/-- A flipped `Id` bind reduces definitionally. -/
theorem id_bind_pure_rev {α β : Type} (f : α → Id β) (a : α) :
    (f =<< (pure a : Id α)) = f a := rfl

/-- A pure `Id` bind in do-notation reduces definitionally. -/
theorem id_do_pure {α β : Type} (a : α) (f : α → Id β) :
    (do let x ← (pure a : Id α); f x) = f a := rfl

/-- Exact PC evolution for one non-frozen, non-interrupting linear CPU tick. -/
theorem linear_cpuTick_pc (n : Nes) (mn : Mn) (md : Mode)
    (hlin : LinearMn mn = true)
    (hfrozen : n.frozen = false)
    (hop : (opTable[(fetch.run n).1.toNat]!).1 = mn)
    (hod : (opTable[(fetch.run n).1.toNat]!).2 = md)
    (hnmi : (((do let _ ← fetch; addr md; exec mn).run n).2).nmiDelay = false) :
    (cpuTick.run n).2.pc = linearNextPc md n.pc := by
  have hcomp := PcM.bind
    (PcM.bind fetch_pcM (fun _ => addr_pcM md))
    (fun _ => exec_pc_linear mn hlin)
  unfold cpuTick
  rw [StateT.run_bind]
  rw [StateT.run_get]
  rw [bindId]
  simp only [pureId, hfrozen, Bool.false_eq_true, ↓reduceIte]
  rw [StateT.run_bind]
  simp only [bindId]
  rw [hop, hod]
  rw [StateT.run_bind]
  simp only [bindId]
  rw [StateT.run_bind]
  simp only [bindId]
  rw [StateT.run_bind]
  simp only [bindId]
  rw [StateT.run_get]
  simp only [pureId]
  simp only [StateT.run_bind, bindId, pureId] at hnmi ⊢
  simp only [hnmi, Bool.false_eq_true, ↓reduceIte]
  simp only [StateT.run_pure, pureId]
  simpa [linearNextPc, PcM, StateT.run_bind, StateT.run_pure, bindId, pureId,
    id_bind_pure_rev, UInt16.add_zero, UInt16.add_assoc] using hcomp n

/-- A computed linear successor in the static graph is the actual next PC. -/
theorem linear_cpuTick_cfgNext (n : Nes) (mn : Mn) (md : Mode)
    (hlin : LinearMn mn = true)
    (hfrozen : n.frozen = false)
    (hop : (opTable[(fetch.run n).1.toNat]!).1 = mn)
    (hod : (opTable[(fetch.run n).1.toNat]!).2 = md)
    (hnmi : (((do let _ ← fetch; addr md; exec mn).run n).2).nmiDelay = false)
    (hnext : linearNextPc md n.pc ∈ cfgNodes.toList) :
    (cpuTick.run n).2.pc ∈ cfgNodes.toList := by
  rw [linear_cpuTick_pc n mn md hlin hfrozen hop hod hnmi]
  exact hnext

/-- Decode the fixed ROM at a ROM program counter using the exact CPU opcode table. -/
def staticDecodeAt (pc : UInt16) : Mn × Mode :=
  (staticMn pc, staticMode pc)

/-- Fixed-ROM fetch agrees with the static decoder at every ROM address. -/
theorem fixed_fetch_static (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000) :
    (fetch.run n).1 = smbPrg.get! (n.pc - 0x8000).toNat := by
  rw [fetch_run_rom n hpc, hprg]

/-- Linear exact stepping for a fixed-ROM state, with decoding supplied by the ROM. -/
theorem fixed_cpuTick_cfgNext (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hlin : LinearMn (staticDecodeAt n.pc).1 = true)
    (hfrozen : n.frozen = false)
    (hnmi : (((do
      let _ ← fetch
      addr (staticDecodeAt n.pc).2
      exec (staticDecodeAt n.pc).1).run n).2).nmiDelay = false)
    (hnext : linearNextPc (staticDecodeAt n.pc).2 n.pc ∈ cfgNodes.toList) :
    (cpuTick.run n).2.pc ∈ cfgNodes.toList := by
  refine linear_cpuTick_cfgNext n (staticDecodeAt n.pc).1 (staticDecodeAt n.pc).2
    hlin hfrozen ?_ ?_ hnmi hnext
  · change (opTable[(fetch.run n).1.toNat]!).1 = staticMn n.pc
    rw [fetch_eq_romByteAt n hpc hprg]
    rfl
  · change (opTable[(fetch.run n).1.toNat]!).2 = staticMode n.pc
    rw [fetch_eq_romByteAt n hpc hprg]
    rfl

/-- Finite check that every linear CFG node has its computed successor in the CFG. -/
def linearCfgSafe : Bool :=
  cfgNodes.toList.all (fun pc =>
    decide (LinearMn (staticMn pc) = true →
      linearNextPc (staticMode pc) pc ∈ cfgNodes.toList))

theorem linearCfgSafe_true : linearCfgSafe = true := by
  native_decide

theorem linearNext_mem (pc : UInt16) (hpc : pc ∈ cfgNodes.toList)
    (hlin : LinearMn (staticDecodeAt pc).1 = true) :
    linearNextPc (staticDecodeAt pc).2 pc ∈ cfgNodes.toList := by
  have h := List.all_eq_true.mp linearCfgSafe_true pc hpc
  have h' : LinearMn (staticMn pc) = true →
      linearNextPc (staticMode pc) pc ∈ cfgNodes.toList := of_decide_eq_true h
  have hl : LinearMn (staticMn pc) = true := by
    simpa [staticDecodeAt] using hlin
  simpa [staticDecodeAt] using h' hl

/-- Exact linear CFG closure with the finite successor certificate discharged. -/
theorem fixed_cpuTick_cfgNext_auto (n : Nes) (hprg : n.prg = smbPrg)
    (hnode : n.pc ∈ cfgNodes.toList)
    (hlin : LinearMn (staticDecodeAt n.pc).1 = true)
    (hfrozen : n.frozen = false)
    (hnmi : (((do
      let _ ← fetch
      addr (staticDecodeAt n.pc).2
      exec (staticDecodeAt n.pc).1).run n).2).nmiDelay = false) :
    (cpuTick.run n).2.pc ∈ cfgNodes.toList := by
  exact fixed_cpuTick_cfgNext n hprg (cfg_nodes_rom n.pc hnode) hlin hfrozen hnmi
    (linearNext_mem n.pc hnode hlin)

end NesMario.Static
