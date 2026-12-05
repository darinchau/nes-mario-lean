import NesMario.Static.CfgJump
import NesMario.Proofs.CpuStack
import NesMario.Proofs.Prg
import NesMario.Proofs.BootSmb
import NesMario.Bounds.RouteFrame

/-!
# Unified single-tick CFG transition, dynamic formulas, and `TickReachable` closure

This module closes the single-tick CFG gap across all instruction classes (including
frozen ticks, `BRK`, NMI/IRQ `interrupt`, and all 13 non-linear opcodes) and lifts
the result to `Bounds.TickReachable smbRom`, reducing the program-counter obligation
`n.pc ≥ 0x8000` solely to the three `cfgUnresolved` dynamic-transfer sites (`RTS`,
`RTI`, and `JMP (.ind)` at `$8E16`).
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace NesMario.Static

open NesMario

/-! ## Part A: Exact ROM vector reads for `interrupt` and `BRK` -/

theorem rd_eq_romByteAt (n : Nes) (a : UInt16) (ha : a ≥ 0x8000)
    (hprg : n.prg = smbPrg) : ((NesMario.rd a).run n).1 = romByteAt a := by
  have hle := UInt16.le_iff_toNat_le.mp ha
  have hnlt : ¬ a < 0x8000 := by
    intro hlt
    have hlt' := UInt16.lt_iff_toNat_lt.mp hlt
    simp at hle hlt'
    omega
  rw [rd_rom_val n a ha, hprg]
  simp [romByteAt, hnlt, cfgPrg_eq_smbPrg]

private theorem vec_suffix_pc_rom (vec : UInt16) (n : Nes) (hprg : n.prg = smbPrg)
    (hv0 : vec ≥ 0x8000) (hv1 : vec + 1 ≥ 0x8000) :
    ((do
      let lo ← NesMario.rd vec
      let hi ← NesMario.rd (vec + 1)
      modify fun (n : Nes) => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) } : M Unit).run n).2.pc =
      romWordAt vec := by
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId]
  have hlo : ((NesMario.rd vec).run n).1 = romByteAt vec :=
    rd_eq_romByteAt n vec hv0 hprg
  have hprg1 : ((NesMario.rd vec).run n).2.prg = smbPrg := by
    rw [rd_prg, hprg]
  have hhi : ((NesMario.rd (vec + 1)).run ((NesMario.rd vec).run n).2).1 =
      romByteAt (vec + 1) :=
    rd_eq_romByteAt _ (vec + 1) hv1 hprg1
  change ((NesMario.rd vec).run n).1.toUInt16 |||
      (((NesMario.rd (vec + 1)).run ((NesMario.rd vec).run n).2).1.toUInt16 <<< 8) =
    romWordAt vec
  rw [hlo, hhi]
  rfl

private theorem vec_suffix_pc_nmiDelay_rom (vec : UInt16) (n : Nes) (hprg : n.prg = smbPrg)
    (hv0 : vec ≥ 0x8000) (hv1 : vec + 1 ≥ 0x8000) :
    ((do
      let lo ← NesMario.rd vec
      let hi ← NesMario.rd (vec + 1)
      modify fun (n : Nes) =>
        { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8), nmiDelay := false } : M Unit).run n).2.pc =
      romWordAt vec := by
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId]
  have hlo : ((NesMario.rd vec).run n).1 = romByteAt vec :=
    rd_eq_romByteAt n vec hv0 hprg
  have hprg1 : ((NesMario.rd vec).run n).2.prg = smbPrg := by
    rw [rd_prg, hprg]
  have hhi : ((NesMario.rd (vec + 1)).run ((NesMario.rd vec).run n).2).1 =
      romByteAt (vec + 1) :=
    rd_eq_romByteAt _ (vec + 1) hv1 hprg1
  change ((NesMario.rd vec).run n).1.toUInt16 |||
      (((NesMario.rd (vec + 1)).run ((NesMario.rd vec).run n).2).1.toUInt16 <<< 8) =
    romWordAt vec
  rw [hlo, hhi]
  rfl

private def PcInVecs (f : M Unit) : Prop :=
  ∀ n : Nes, n.prg = smbPrg →
    (f.run n).2.pc = romWordAt 0xFFFA ∨ (f.run n).2.pc = romWordAt 0xFFFE

private theorem PcInVecs.bind_left {α : Type} {f : M α} {g : α → M Unit}
    (hf : PrgM f) (hg : ∀ a, PcInVecs (g a)) : PcInVecs (f >>= g) := by
  intro n hprg
  change ((g (f.run n).1).run (f.run n).2).2.pc = _ ∨ _
  exact hg (f.run n).1 (f.run n).2 ((hf n).trans hprg)

private theorem PcInVecs.getRaw {g : Nes → M Unit}
    (hg : ∀ s, PcInVecs (g s)) : PcInVecs (MonadState.get >>= g) := by
  intro n hprg
  exact hg n n hprg

private theorem interrupt_pcInVecs : PcInVecs NesMario.interrupt := by
  unfold NesMario.interrupt
  apply PcInVecs.getRaw
  intro n0
  apply PcInVecs.bind_left (rd_prgM _)
  intro _
  apply PcInVecs.getRaw
  intro n1
  apply PcInVecs.bind_left (rd_prgM _)
  intro _
  apply PcInVecs.getRaw
  intro n2
  apply PcInVecs.bind_left (push_prgM _)
  intro _
  apply PcInVecs.bind_left (push_prgM _)
  intro _
  apply PcInVecs.getRaw
  intro n3
  dsimp only
  cases n3.nmiShould
  · apply PcInVecs.bind_left (fault_prgM _)
    intro _
    apply PcInVecs.bind_left (by apply PrgM.modify; intro _; rfl)
    intro _
    apply PcInVecs.getRaw
    intro n4
    apply PcInVecs.bind_left (push_prgM _)
    intro _
    apply PcInVecs.bind_left (modP_prgM _)
    intro _
    intro m hm
    exact Or.inr (vec_suffix_pc_rom 0xFFFE m hm (by decide) (by decide))
  · apply PcInVecs.bind_left (by apply PrgM.modify; intro _; rfl)
    intro _
    apply PcInVecs.getRaw
    intro n4
    apply PcInVecs.bind_left (push_prgM _)
    intro _
    apply PcInVecs.bind_left (modP_prgM _)
    intro _
    intro m hm
    exact Or.inl (vec_suffix_pc_rom 0xFFFA m hm (by decide) (by decide))

theorem interrupt_pc_rom (n : Nes) (hprg : n.prg = smbPrg) :
    (NesMario.interrupt.run n).2.pc = romWordAt 0xFFFA ∨
      (NesMario.interrupt.run n).2.pc = romWordAt 0xFFFE :=
  interrupt_pcInVecs n hprg

theorem romWordAt_fffa_mem_seeds : romWordAt 0xFFFA ∈ cfgSeeds.toList := by
  native_decide

theorem romWordAt_fffe_mem_seeds : romWordAt 0xFFFE ∈ cfgSeeds.toList := by
  native_decide

theorem romWordAt_fffc_mem_seeds : romWordAt 0xFFFC ∈ cfgSeeds.toList := by
  native_decide

theorem interrupt_pc_mem_cfgNodes (n : Nes) (hprg : n.prg = smbPrg) :
    (NesMario.interrupt.run n).2.pc ∈ cfgNodes.toList := by
  rcases interrupt_pc_rom n hprg with h | h <;> rw [h]
  · exact cfg_seeds_mem _ romWordAt_fffa_mem_seeds
  · exact cfg_seeds_mem _ romWordAt_fffe_mem_seeds

private theorem exec_brk_pcInVecs : PcInVecs (NesMario.exec .BRK) := by
  unfold NesMario.exec
  apply PcInVecs.getRaw
  intro n0
  dsimp only
  apply PcInVecs.bind_left (by apply PrgM.modify; intro _; rfl)
  intro _
  apply PcInVecs.getRaw
  intro n1
  apply PcInVecs.bind_left (push_prgM _)
  intro _
  apply PcInVecs.bind_left (push_prgM _)
  intro _
  apply PcInVecs.getRaw
  intro n2
  cases n2.nmiShould
  · apply PcInVecs.bind_left (by apply PrgM.modify; intro _; rfl)
    intro _
    apply PcInVecs.getRaw
    intro n3
    apply PcInVecs.bind_left (push_prgM _)
    intro _
    apply PcInVecs.bind_left (modP_prgM _)
    intro _
    intro m hm
    exact Or.inr (vec_suffix_pc_nmiDelay_rom 0xFFFE m hm (by decide) (by decide))
  · apply PcInVecs.bind_left (by apply PrgM.modify; intro _; rfl)
    intro _
    apply PcInVecs.getRaw
    intro n3
    apply PcInVecs.bind_left (push_prgM _)
    intro _
    apply PcInVecs.bind_left (modP_prgM _)
    intro _
    intro m hm
    exact Or.inl (vec_suffix_pc_nmiDelay_rom 0xFFFA m hm (by decide) (by decide))

theorem exec_brk_pc_rom (n : Nes) (hprg : n.prg = smbPrg) :
    ((NesMario.exec .BRK).run n).2.pc = romWordAt 0xFFFA ∨
      ((NesMario.exec .BRK).run n).2.pc = romWordAt 0xFFFE :=
  exec_brk_pcInVecs n hprg

theorem exec_brk_pc_mem_cfgNodes (n : Nes) (hprg : n.prg = smbPrg) :
    ((NesMario.exec .BRK).run n).2.pc ∈ cfgNodes.toList := by
  rcases exec_brk_pc_rom n hprg with h | h <;> rw [h]
  · exact cfg_seeds_mem _ romWordAt_fffa_mem_seeds
  · exact cfg_seeds_mem _ romWordAt_fffe_mem_seeds

/-! ## Part B: Finite `opTable` and `cfgNodes` side-condition certificates -/

private theorem mode_eq_of_beq {a b : Mode} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim (Bool.false_ne_true h)

private def opTableModeOk : Bool :=
  (List.range 256).all fun i =>
    let p := opTable[i]!
    (!BranchMn p.1 || (p.2 == .rel)) &&
    (!(p.1 == .JMP) || (p.2 == .abw || p.2 == .ind)) &&
    (!(p.1 == .JSR) || (p.2 == .abw)) &&
    (!(p.1 == .BRK) || (p.2 == .imp)) &&
    (!(p.1 == .RTS) || (p.2 == .imp)) &&
    (!(p.1 == .RTI) || (p.2 == .imp))

private theorem opTableModeOk_true : opTableModeOk = true := by decide

private theorem opTableModeOk_at (b : UInt8) :
    let p := opTable[b.toNat]!
    (!BranchMn p.1 || (p.2 == .rel)) = true ∧
    (!(p.1 == .JMP) || (p.2 == .abw || p.2 == .ind)) = true ∧
    (!(p.1 == .JSR) || (p.2 == .abw)) = true ∧
    (!(p.1 == .BRK) || (p.2 == .imp)) = true ∧
    (!(p.1 == .RTS) || (p.2 == .imp)) = true ∧
    (!(p.1 == .RTI) || (p.2 == .imp)) = true := by
  have h := List.all_eq_true.mp opTableModeOk_true b.toNat (List.mem_range.mpr b.toNat_lt)
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem opTable_branch_mode (b : UInt8) (h : BranchMn (opTable[b.toNat]!).1 = true) :
    (opTable[b.toNat]!).2 = .rel := by
  have h0 := (opTableModeOk_at b).1
  rw [h] at h0
  exact mode_eq_of_beq (by simpa using h0)

theorem opTable_jmp_mode (b : UInt8) (h : (opTable[b.toNat]!).1 = .JMP) :
    (opTable[b.toNat]!).2 = .abw ∨ (opTable[b.toNat]!).2 = .ind := by
  have h0 := (opTableModeOk_at b).2.1
  rw [h] at h0
  have hb : ((opTable[b.toNat]!).2 == .abw || (opTable[b.toNat]!).2 == .ind) = true := by
    simpa [show (Mn.JMP == Mn.JMP) = true from rfl] using h0
  rcases Bool.or_eq_true _ _ |>.mp hb with h1 | h2
  · exact Or.inl (mode_eq_of_beq h1)
  · exact Or.inr (mode_eq_of_beq h2)

theorem opTable_jsr_mode (b : UInt8) (h : (opTable[b.toNat]!).1 = .JSR) :
    (opTable[b.toNat]!).2 = .abw := by
  have h0 := (opTableModeOk_at b).2.2.1
  rw [h] at h0
  exact mode_eq_of_beq (by simpa [show (Mn.JSR == Mn.JSR) = true from rfl] using h0)

theorem opTable_brk_mode (b : UInt8) (h : (opTable[b.toNat]!).1 = .BRK) :
    (opTable[b.toNat]!).2 = .imp := by
  have h0 := (opTableModeOk_at b).2.2.2.1
  rw [h] at h0
  exact mode_eq_of_beq (by simpa [show (Mn.BRK == Mn.BRK) = true from rfl] using h0)

theorem opTable_rts_mode (b : UInt8) (h : (opTable[b.toNat]!).1 = .RTS) :
    (opTable[b.toNat]!).2 = .imp := by
  have h0 := (opTableModeOk_at b).2.2.2.2.1
  rw [h] at h0
  exact mode_eq_of_beq (by simpa [show (Mn.RTS == Mn.RTS) = true from rfl] using h0)

theorem opTable_rti_mode (b : UInt8) (h : (opTable[b.toNat]!).1 = .RTI) :
    (opTable[b.toNat]!).2 = .imp := by
  have h0 := (opTableModeOk_at b).2.2.2.2.2
  rw [h] at h0
  exact mode_eq_of_beq (by simpa [show (Mn.RTI == Mn.RTI) = true from rfl] using h0)

def cfgSuccessorsRomCheck : Bool :=
  cfgNodes.toList.all fun pc =>
    (staticSuccessors pc).all fun dst => decide (dst ≥ 0x8000)

theorem cfgSuccessorsRomCheck_true : cfgSuccessorsRomCheck = true := by
  native_decide

theorem cfg_staticSuccessors_mem {pc dst : UInt16}
    (hpc : pc ∈ cfgNodes.toList) (hdst : dst ∈ staticSuccessors pc) :
    dst ∈ cfgNodes.toList := by
  have hrom : dst ≥ 0x8000 := by
    have ha := List.all_eq_true.mp cfgSuccessorsRomCheck_true pc hpc
    exact of_decide_eq_true (List.all_eq_true.mp ha dst hdst)
  exact (cfg_edges_closed (pc, dst) (cfg_edges_complete pc hpc dst hdst hrom)).2

def cfgOperandBoundsCheck : Bool :=
  cfgNodes.toList.all fun pc =>
    let mn := staticMn pc
    let md := staticMode pc
    (!BranchMn mn || decide (pc + 1 ≥ 0x8000)) &&
    (!((mn == .JMP && md == .abw) || mn == .JSR) ||
      (decide (pc + 1 ≥ 0x8000) && decide (pc + 2 ≥ 0x8000))) &&
    (!((mn == .JMP && md == .ind) || mn == .RTS || mn == .RTI) ||
      decide (pc ∈ cfgUnresolved.toList))

theorem cfgOperandBoundsCheck_true : cfgOperandBoundsCheck = true := by
  native_decide

private theorem cfgOperandBounds_at {pc : UInt16} (hpc : pc ∈ cfgNodes.toList) :
    let mn := staticMn pc
    let md := staticMode pc
    (!BranchMn mn || decide (pc + 1 ≥ 0x8000)) = true ∧
    (!((mn == .JMP && md == .abw) || mn == .JSR) ||
      (decide (pc + 1 ≥ 0x8000) && decide (pc + 2 ≥ 0x8000))) = true ∧
    (!((mn == .JMP && md == .ind) || mn == .RTS || mn == .RTI) ||
      decide (pc ∈ cfgUnresolved.toList)) = true := by
  have h := List.all_eq_true.mp cfgOperandBoundsCheck_true pc hpc
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ## Part C: Unified exact single-tick CFG transition theorem -/

theorem cpuTick_frozen_pc (n : Nes) (hf : n.frozen = true) :
    (NesMario.cpuTick.run n).2.pc = n.pc := by
  unfold NesMario.cpuTick
  rw [StateT.run_bind, StateT.run_get, bindId]
  simp only [hf, ↓reduceIte, StateT.run_pure, pureId]

private theorem cpuTick_core_prg (n : Nes) (mn : Mn) (md : Mode) (hprg : n.prg = smbPrg) :
    (((do let _ ← NesMario.fetch; NesMario.addr md; NesMario.exec mn).run n).2).prg = smbPrg := by
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId, exec_prg, addr_prg, fetch_run_prg, hprg]

private theorem cpuTick_nmi_state (n : Nes) (hfrozen : n.frozen = false) :
    let opc := (NesMario.fetch.run n).1
    let (mn, md) := opTable[opc.toNat]!
    let s := ((do let _ ← NesMario.fetch; NesMario.addr md; NesMario.exec mn).run n).2
    (NesMario.cpuTick.run n).2 = if s.nmiDelay then (NesMario.interrupt.run s).2 else s := by
  have hs : (StateT.run (exec opTable[(NesMario.fetch.run n).1.toNat]!.1)
      (StateT.run (addr opTable[(NesMario.fetch.run n).1.toNat]!.2)
        (NesMario.fetch.run n).2).2).2 =
      ((do let _ ← NesMario.fetch
           NesMario.addr opTable[(NesMario.fetch.run n).1.toNat]!.2
           NesMario.exec opTable[(NesMario.fetch.run n).1.toNat]!.1).run n).2 := by
    rw [StateT.run_bind, bindId, StateT.run_bind, bindId]
  unfold NesMario.cpuTick
  rw [StateT.run_bind, StateT.run_get, bindId]
  simp only [pureId, hfrozen, Bool.false_eq_true, ↓reduceIte]
  rw [StateT.run_bind, bindId]
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_get]
  simp only [pureId, StateT.run_bind, bindId]
  by_cases hc : (StateT.run (exec opTable[(NesMario.fetch.run n).1.toNat]!.1)
      (StateT.run (addr opTable[(NesMario.fetch.run n).1.toNat]!.2)
        (NesMario.fetch.run n).2).2).2.nmiDelay = true
  · have hc' : (((do
        let _ ← NesMario.fetch
        NesMario.addr opTable[(NesMario.fetch.run n).1.toNat]!.2
        NesMario.exec opTable[(NesMario.fetch.run n).1.toNat]!.1).run n).2).nmiDelay = true := by
      rw [← hs]; exact hc
    simp only [hc', ↓reduceIte, hs]
  · have hc' : (((do
        let _ ← NesMario.fetch
        NesMario.addr opTable[(NesMario.fetch.run n).1.toNat]!.2
        NesMario.exec opTable[(NesMario.fetch.run n).1.toNat]!.1).run n).2).nmiDelay = false := by
      rw [← hs]
      cases hnd : (StateT.run (exec opTable[(NesMario.fetch.run n).1.toNat]!.1)
        (StateT.run (addr opTable[(NesMario.fetch.run n).1.toNat]!.2)
          (NesMario.fetch.run n).2).2).2.nmiDelay with
      | false => rfl
      | true => exact (hc hnd).elim
    simp only [hc', Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pureId, hs]

/-- Every non-unresolved ROM CFG node steps under `cpuTick` to a ROM CFG node,
unconditionally across frozen states, interrupts/BRK, linear opcodes, branches,
`JMP .abw`, and `JSR`. Only `RTS`, `RTI`, and `JMP (.ind)` remain in `cfgUnresolved`. -/
theorem cpuTick_cfg_step (n : Nes) (hprg : n.prg = smbPrg) (hnode : n.pc ∈ cfgNodes.toList) :
    (NesMario.cpuTick.run n).2.pc ∈ cfgNodes.toList ∨ n.pc ∈ cfgUnresolved.toList := by
  cases hf : n.frozen
  case true =>
    exact Or.inl (by rw [cpuTick_frozen_pc n hf]; exact hnode)
  case false =>
    let opc := (NesMario.fetch.run n).1
    let mn := (opTable[opc.toNat]!).1
    let md := (opTable[opc.toNat]!).2
    let s := ((do let _ ← NesMario.fetch; NesMario.addr md; NesMario.exec mn).run n).2
    have hsplit : (NesMario.cpuTick.run n).2 =
        if s.nmiDelay then (NesMario.interrupt.run s).2 else s :=
      cpuTick_nmi_state n hf
    cases hnmi : s.nmiDelay
    case true =>
      have hirq : (NesMario.cpuTick.run n).2 = (NesMario.interrupt.run s).2 := by
        rw [hsplit, hnmi]; rfl
      rw [hirq]
      exact Or.inl (interrupt_pc_mem_cfgNodes s (cpuTick_core_prg n mn md hprg))
    case false =>
      have hpc : n.pc ≥ 0x8000 := cfg_nodes_rom n.pc hnode
      have hopc : opc = romByteAt n.pc := fetch_eq_romByteAt n hpc hprg
      have hmn_st : mn = staticMn n.pc := by
        change (opTable[opc.toNat]!).1 = (opTable[(romByteAt n.pc).toNat]!).1
        rw [hopc]
      have hmd_st : md = staticMode n.pc := by
        change (opTable[opc.toNat]!).2 = (opTable[(romByteAt n.pc).toNat]!).2
        rw [hopc]
      cases hlin : LinearMn mn
      case true =>
        have hlin_st : LinearMn (staticDecodeAt n.pc).1 = true := by
          simpa [staticDecodeAt, ← hmn_st] using hlin
        have hnmi' : (((do
            let _ ← NesMario.fetch
            NesMario.addr (staticDecodeAt n.pc).2
            NesMario.exec (staticDecodeAt n.pc).1).run n).2).nmiDelay = false := by
          dsimp only [staticDecodeAt]
          rw [← hmn_st, ← hmd_st]
          exact hnmi
        exact Or.inl (fixed_cpuTick_cfgNext_auto n hprg hnode hlin_st hf hnmi')
      case false =>
        have hop : (opTable[(NesMario.fetch.run n).1.toNat]!).1 = mn := rfl
        have hod : (opTable[(NesMario.fetch.run n).1.toNat]!).2 = md := rfl
        have hbnds := cfgOperandBounds_at hnode
        cases hcase : mn <;> simp only [hcase, LinearMn] at hlin <;> try contradiction
        -- The 8 branches
        case BCC | BCS | BEQ | BMI | BNE | BPL | BVC | BVS =>
          have hbr : BranchMn mn = true := by simp [hcase, BranchMn]
          have hmd_rel : md = .rel := opTable_branch_mode opc (by simpa [mn] using hbr)
          have hpc1 : n.pc + 1 ≥ 0x8000 := by
            have hb1 := hbnds.1
            have hbr_st : BranchMn (staticMn n.pc) = true := by
              rw [← hmn_st]; exact hbr
            rw [hbr_st] at hb1
            exact of_decide_eq_true (by simpa using hb1)
          have hpc1' : (NesMario.fetch.run n).2.pc ≥ 0x8000 := by
            simpa [fetch_run_pc] using hpc1
          have hod_rel : (opTable[(NesMario.fetch.run n).1.toNat]!).2 = .rel := by
            simpa [md] using hmd_rel
          have hnmi_rel : (((do let _ ← NesMario.fetch; NesMario.addr .rel; NesMario.exec mn).run
              n).2).nmiDelay = false := by
            simpa [s, md, hmd_rel] using hnmi
          exact Or.inl (cfg_staticSuccessors_mem hnode
            (cpuTick_branch_staticSuccessors n mn hbr hprg hpc hpc1' hf hop hod_rel hnmi_rel))
        -- JSR
        case JSR =>
          have hmd_abw : md = .abw := opTable_jsr_mode opc (by simpa [mn] using hcase)
          have hpc12 : n.pc + 1 ≥ 0x8000 ∧ n.pc + 2 ≥ 0x8000 := by
            have hb2 := hbnds.2.1
            have hj_st : staticMn n.pc = .JSR := by rw [← hmn_st, hcase]
            rw [hj_st] at hb2
            have hb2' : decide (n.pc + 1 ≥ 0x8000) = true ∧ decide (n.pc + 2 ≥ 0x8000) = true := by
              simpa [show (Mn.JSR == Mn.JSR) = true from rfl] using hb2
            exact ⟨of_decide_eq_true hb2'.1, of_decide_eq_true hb2'.2⟩
          have hod_abw : (opTable[(NesMario.fetch.run n).1.toNat]!).2 = .abw := by
            simpa [md] using hmd_abw
          have hnmi_abw : (((do let _ ← NesMario.fetch; NesMario.addr .abw; NesMario.exec .JSR).run
              n).2).nmiDelay = false := by
            simpa [s, md, hmd_abw, hcase] using hnmi
          have hop_jsr : (opTable[(NesMario.fetch.run n).1.toNat]!).1 = .JSR := by
            simpa [mn] using hcase
          exact Or.inl (cfg_staticSuccessors_mem hnode
            (cpuTick_jsr_staticSuccessors n hprg hpc hpc12.1 hpc12.2 hf hop_jsr hod_abw hnmi_abw))
        -- JMP (.abw vs .ind)
        case JMP =>
          rcases opTable_jmp_mode opc (by simpa [mn] using hcase) with hmd_abw | hmd_ind
          · have hpc12 : n.pc + 1 ≥ 0x8000 ∧ n.pc + 2 ≥ 0x8000 := by
              have hb2 := hbnds.2.1
              have hj_st : staticMn n.pc = .JMP := by rw [← hmn_st, hcase]
              have hmd_st' : staticMode n.pc = .abw := by rw [← hmd_st]; exact hmd_abw
              rw [hj_st, hmd_st'] at hb2
              have hb2' : decide (n.pc + 1 ≥ 0x8000) = true ∧ decide (n.pc + 2 ≥ 0x8000) = true := by
                simpa [show (Mn.JMP == Mn.JMP) = true from rfl,
                  show (Mode.abw == Mode.abw) = true from rfl] using hb2
              exact ⟨of_decide_eq_true hb2'.1, of_decide_eq_true hb2'.2⟩
            have hod_abw : (opTable[(NesMario.fetch.run n).1.toNat]!).2 = .abw := by
              simpa [md] using hmd_abw
            have hnmi_abw : (((do let _ ← NesMario.fetch; NesMario.addr .abw; NesMario.exec .JMP).run
                n).2).nmiDelay = false := by
              simpa [s, md, hmd_abw, hcase] using hnmi
            have hop_jmp : (opTable[(NesMario.fetch.run n).1.toNat]!).1 = .JMP := by
              simpa [mn] using hcase
            exact Or.inl (cfg_staticSuccessors_mem hnode
              (cpuTick_jmp_staticSuccessors n hprg hpc hpc12.1 hpc12.2 hf hop_jmp hod_abw hnmi_abw))
          · have hb3 := hbnds.2.2
            have hj_st : staticMn n.pc = .JMP := by rw [← hmn_st, hcase]
            have hmd_st' : staticMode n.pc = .ind := by rw [← hmd_st]; exact hmd_ind
            rw [hj_st, hmd_st'] at hb3
            exact Or.inr (of_decide_eq_true (by
              simpa [show (Mn.JMP == Mn.JMP) = true from rfl,
                show (Mode.ind == Mode.ind) = true from rfl] using hb3))
        -- BRK
        case BRK =>
          have hmd_imp : md = .imp := opTable_brk_mode opc (by simpa [mn] using hcase)
          have hod_imp : (opTable[(NesMario.fetch.run n).1.toNat]!).2 = .imp := by
            simpa [md] using hmd_imp
          have hnmi_imp : (((do let _ ← NesMario.fetch; NesMario.addr .imp; NesMario.exec .BRK).run
              n).2).nmiDelay = false := by
            simpa [s, md, hmd_imp, hcase] using hnmi
          have hop_brk : (opTable[(NesMario.fetch.run n).1.toNat]!).1 = .BRK := by
            simpa [mn] using hcase
          have hcore := cpuTick_run_core n .BRK .imp hf hop_brk hod_imp hnmi_imp
          have hprg_pre : ((NesMario.addr .imp).run (NesMario.fetch.run n).2).2.prg = smbPrg := by
            rw [addr_prg, fetch_run_prg, hprg]
          exact Or.inl (by
            rw [hcore]
            exact exec_brk_pc_mem_cfgNodes _ hprg_pre)
        -- RTS
        case RTS =>
          have hb3 := hbnds.2.2
          have hr_st : staticMn n.pc = .RTS := by rw [← hmn_st, hcase]
          rw [hr_st] at hb3
          exact Or.inr (of_decide_eq_true (by
            simpa [show (Mn.RTS == Mn.RTS) = true from rfl] using hb3))
        -- RTI
        case RTI =>
          have hb3 := hbnds.2.2
          have hr_st : staticMn n.pc = .RTI := by rw [← hmn_st, hcase]
          rw [hr_st] at hb3
          exact Or.inr (of_decide_eq_true (by
            simpa [show (Mn.RTI == Mn.RTI) = true from rfl] using hb3))

/-! ## Part D: Exact dynamic PC formulas for `RTS`, `RTI`, and `JMP (.ind)` (`$8E16`) -/

def stackAddr (sp : UInt8) : UInt16 := 0x100 ||| sp.toUInt16

def ramWord (ram : ByteArray) (loAddr hiAddr : UInt16) : UInt16 :=
  (ram.get! (loAddr &&& 0x7FF).toNat).toUInt16 |||
    ((ram.get! (hiAddr &&& 0x7FF).toNat).toUInt16 <<< 8)

theorem stackAddr_lt_2000 (sp : UInt8) : stackAddr sp < 0x2000 := by
  revert sp
  decide

private theorem pullS_fst (m : Nes) : (NesMario.pullS.run m).1 = stackAddr (m.s + 1) := rfl
private theorem pullS_snd_s (m : Nes) : (NesMario.pullS.run m).2.s = m.s + 1 := rfl
private theorem pullS_snd_ram (m : Nes) : (NesMario.pullS.run m).2.ram = m.ram := rfl
private theorem modP_snd_s (f : UInt8 → UInt8) (m : Nes) :
    ((NesMario.modP f).run m).2.s = m.s := rfl
private theorem modP_snd_ram (f : UInt8 → UInt8) (m : Nes) :
    ((NesMario.modP f).run m).2.ram = m.ram := rfl

theorem exec_rts_pc (n : Nes) :
    ((NesMario.exec .RTS).run n).2.pc =
      ramWord n.ram (stackAddr (n.s + 1)) (stackAddr (n.s + 2)) + 1 := by
  simp only [NesMario.exec, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId, pureId]
  have h1 : (NesMario.pullS.run n).1 = stackAddr (n.s + 1) := pullS_fst n
  have hs1 : (NesMario.pullS.run n).2.s = n.s + 1 := pullS_snd_s n
  have hram1 : (NesMario.pullS.run n).2.ram = n.ram := pullS_snd_ram n
  let m1 := (NesMario.pullS.run n).2
  let m2 := ((NesMario.rd m1.pc).run m1).2
  let m3 := ((NesMario.rd m2.pc).run m2).2
  have hm3_s : m3.s = n.s + 1 := by simp [m3, m2, m1, hs1]
  have hm3_ram : m3.ram = n.ram := by simp [m3, m2, m1, hram1]
  have hlo : ((NesMario.rd (NesMario.pullS.run n).1).run m3).1 =
      n.ram.get! (stackAddr (n.s + 1) &&& 0x7FF).toNat := by
    rw [h1, rd_ram_val _ _ (stackAddr_lt_2000 _), hm3_ram]
  let m4 := ((NesMario.rd (NesMario.pullS.run n).1).run m3).2
  have hm4_s : m4.s = n.s + 1 := by simp [m4, hm3_s]
  have hm4_ram : m4.ram = n.ram := by simp [m4, hm3_ram]
  have hs2 : (NesMario.pullS.run m4).1 = stackAddr (n.s + 2) := by
    rw [pullS_fst, hm4_s, UInt8.add_assoc]; rfl
  have hhi : ((NesMario.rd (NesMario.pullS.run m4).1).run (NesMario.pullS.run m4).2).1 =
      n.ram.get! (stackAddr (n.s + 2) &&& 0x7FF).toNat := by
    rw [hs2, rd_ram_val _ _ (stackAddr_lt_2000 _), pullS_snd_ram, hm4_ram]
  change ((((NesMario.rd (NesMario.pullS.run n).1).run m3).1).toUInt16 |||
      ((((NesMario.rd (NesMario.pullS.run m4).1).run (NesMario.pullS.run m4).2).1).toUInt16 <<< 8)) + 1 = _
  rw [hlo, hhi]
  rfl

theorem cpuTick_rts_pc (n : Nes)
    (hfrozen : n.frozen = false)
    (hop : (opTable[(NesMario.fetch.run n).1.toNat]!).1 = .RTS)
    (hnmi : (((do let _ ← NesMario.fetch; NesMario.addr .imp; NesMario.exec .RTS).run n).2).nmiDelay = false) :
    (NesMario.cpuTick.run n).2.pc =
      ramWord n.ram (stackAddr (n.s + 1)) (stackAddr (n.s + 2)) + 1 := by
  have hod : (opTable[(NesMario.fetch.run n).1.toNat]!).2 = .imp :=
    opTable_rts_mode _ hop
  rw [cpuTick_run_core n .RTS .imp hfrozen hop hod hnmi, exec_rts_pc]
  simp [fetch_run_ram, fetch_run_s, addr_imp_ram, addr_imp_s]

theorem exec_rti_pc (n : Nes) :
    ((NesMario.exec .RTI).run n).2.pc =
      ramWord n.ram (stackAddr (n.s + 2)) (stackAddr (n.s + 3)) := by
  simp only [NesMario.exec, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId, pureId]
  let m1 := (NesMario.pullS.run n).2
  have hm1_s : m1.s = n.s + 1 := pullS_snd_s n
  have hm1_ram : m1.ram = n.ram := pullS_snd_ram n
  let m2 := ((NesMario.rd m1.pc).run m1).2
  let m3 := ((NesMario.rd (NesMario.pullS.run n).1).run m2).2
  let m4 := ((NesMario.modP fun _ => ((NesMario.rd (NesMario.pullS.run n).1).run m2).1 &&& 0xCF).run m3).2
  have hm4_s : m4.s = n.s + 1 := by
    simp [m4, m3, m2, modP_snd_s, hm1_s]
  have hm4_ram : m4.ram = n.ram := by
    simp [m4, m3, m2, modP_snd_ram, hm1_ram]
  have hlo_addr : (NesMario.pullS.run m4).1 = stackAddr (n.s + 2) := by
    rw [pullS_fst, hm4_s, UInt8.add_assoc]; rfl
  let m5 := ((NesMario.rd (NesMario.pullS.run m4).1).run (NesMario.pullS.run m4).2).2
  have hm5_s : m5.s = n.s + 2 := by
    simp [m5, pullS_snd_s, hm4_s, UInt8.add_assoc]
  have hm5_ram : m5.ram = n.ram := by
    simp [m5, pullS_snd_ram, hm4_ram]
  have hhi_addr : (NesMario.pullS.run m5).1 = stackAddr (n.s + 3) := by
    rw [pullS_fst, hm5_s, UInt8.add_assoc]; rfl
  have hlo : ((NesMario.rd (NesMario.pullS.run m4).1).run (NesMario.pullS.run m4).2).1 =
      n.ram.get! (stackAddr (n.s + 2) &&& 0x7FF).toNat := by
    rw [hlo_addr, rd_ram_val _ _ (stackAddr_lt_2000 _), pullS_snd_ram, hm4_ram]
  have hhi : ((NesMario.rd (NesMario.pullS.run m5).1).run (NesMario.pullS.run m5).2).1 =
      n.ram.get! (stackAddr (n.s + 3) &&& 0x7FF).toNat := by
    rw [hhi_addr, rd_ram_val _ _ (stackAddr_lt_2000 _), pullS_snd_ram, hm5_ram]
  change ((NesMario.rd (NesMario.pullS.run m4).1).run (NesMario.pullS.run m4).2).1.toUInt16 |||
      (((NesMario.rd (NesMario.pullS.run m5).1).run (NesMario.pullS.run m5).2).1.toUInt16 <<< 8) = _
  rw [hlo, hhi]
  rfl

theorem cpuTick_rti_pc (n : Nes)
    (hfrozen : n.frozen = false)
    (hop : (opTable[(NesMario.fetch.run n).1.toNat]!).1 = .RTI)
    (hnmi : (((do let _ ← NesMario.fetch; NesMario.addr .imp; NesMario.exec .RTI).run n).2).nmiDelay = false) :
    (NesMario.cpuTick.run n).2.pc =
      ramWord n.ram (stackAddr (n.s + 2)) (stackAddr (n.s + 3)) := by
  have hod : (opTable[(NesMario.fetch.run n).1.toNat]!).2 = .imp :=
    opTable_rti_mode _ hop
  rw [cpuTick_run_core n .RTI .imp hfrozen hop hod hnmi, exec_rti_pc]
  simp [fetch_run_ram, fetch_run_s, addr_imp_ram, addr_imp_s]

/-- Indirect addressing with an internal-RAM pointer not on a page boundary
reads the target address directly from RAM. -/
theorem addr_ind_ta_ram (n : Nes) (hprg : n.prg = smbPrg)
    (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hptr0 : romWordAt n.pc < 0x2000)
    (hptr1 : romWordAt n.pc + 1 < 0x2000)
    (hnowrap : (romWordAt n.pc &&& 0xFF == 0xFF) = false) :
    ((NesMario.addr .ind).run n).2.ta =
      ramWord n.ram (romWordAt n.pc) (romWordAt n.pc + 1) := by
  unfold NesMario.addr
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_bind, bindId,
    StateT.run_bind, bindId]
  have hlo : (NesMario.fetch.run n).1 = romByteAt n.pc := fetch_eq_romByteAt n hpc0 hprg
  have hprg1 : (NesMario.fetch.run n).2.prg = smbPrg := by rw [fetch_run_prg, hprg]
  have hpc1' : (NesMario.fetch.run n).2.pc ≥ 0x8000 := by simpa [fetch_run_pc] using hpc1
  have hhi : (NesMario.fetch.run (NesMario.fetch.run n).2).1 = romByteAt (n.pc + 1) := by
    simpa [fetch_run_pc] using fetch_eq_romByteAt (NesMario.fetch.run n).2 hpc1' hprg1
  have hptr_eq : ((NesMario.fetch.run n).1.toUInt16 |||
      ((NesMario.fetch.run (NesMario.fetch.run n).2).1.toUInt16 <<< 8)) = romWordAt n.pc := by
    rw [hlo, hhi]; rfl
  let s2 := (NesMario.fetch.run (NesMario.fetch.run n).2).2
  have hs2_ram : s2.ram = n.ram := by simp [s2, fetch_run_ram]
  rw [hptr_eq]
  simp only [hnowrap, Bool.false_eq_true, ↓reduceIte]
  have hl : ((NesMario.rd (romWordAt n.pc)).run s2).1 =
      n.ram.get! (romWordAt n.pc &&& 0x7FF).toNat := by
    rw [rd_ram_val _ _ hptr0, hs2_ram]
  have hh : ((NesMario.rd (romWordAt n.pc + 1)).run ((NesMario.rd (romWordAt n.pc)).run s2).2).1 =
      n.ram.get! ((romWordAt n.pc + 1) &&& 0x7FF).toNat := by
    rw [rd_ram_val _ _ hptr1, rd_run_ram, hs2_ram]
  change ((NesMario.rd (romWordAt n.pc)).run s2).1.toUInt16 |||
      (((NesMario.rd (romWordAt n.pc + 1)).run ((NesMario.rd (romWordAt n.pc)).run s2).2).1.toUInt16 <<< 8) = _
  rw [hl, hh]
  rfl

theorem cpuTick_jmp_ind_pc_ram (n : Nes) (hprg : n.prg = smbPrg)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000)
    (hptr0 : romWordAt (n.pc + 1) < 0x2000)
    (hptr1 : romWordAt (n.pc + 1) + 1 < 0x2000)
    (hnowrap : (romWordAt (n.pc + 1) &&& 0xFF == 0xFF) = false)
    (hfrozen : n.frozen = false)
    (hop : (opTable[(NesMario.fetch.run n).1.toNat]!).1 = .JMP)
    (hod : (opTable[(NesMario.fetch.run n).1.toNat]!).2 = .ind)
    (hnmi : (((do let _ ← NesMario.fetch; NesMario.addr .ind; NesMario.exec .JMP).run n).2).nmiDelay = false) :
    (NesMario.cpuTick.run n).2.pc =
      ramWord n.ram (romWordAt (n.pc + 1)) (romWordAt (n.pc + 1) + 1) := by
  rw [cpuTick_run_core n .JMP .ind hfrozen hop hod hnmi, exec_jmp_pc]
  have hta := addr_ind_ta_ram (NesMario.fetch.run n).2
    (by rw [fetch_run_prg, hprg])
    (by simpa [fetch_run_pc] using hpc1)
    (by simpa [fetch_run_pc, UInt16.add_assoc] using hpc2)
    (by simpa [fetch_run_pc] using hptr0)
    (by simpa [fetch_run_pc] using hptr1)
    (by simpa [fetch_run_pc] using hnowrap)
  simpa [fetch_run_pc, fetch_run_ram] using hta

theorem romByteAt_8e16 : romByteAt 0x8E16 = 0x6C := by native_decide
theorem romWordAt_8e17 : romWordAt 0x8E17 = 0x0006 := by native_decide

/-- Specialization to SMB's sole indirect jump (`$8E16: jmp ($0006)` in `JumpEngine`). -/
theorem cpuTick_jumpEngine_pc (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc = 0x8E16)
    (hfrozen : n.frozen = false)
    (hnmi : (((do let _ ← NesMario.fetch; NesMario.addr .ind; NesMario.exec .JMP).run n).2).nmiDelay = false) :
    (NesMario.cpuTick.run n).2.pc = ramWord n.ram 0x0006 0x0007 := by
  have hbyte : (NesMario.fetch.run n).1 = 0x6C := by
    rw [fetch_eq_romByteAt n (by rw [hpc]; decide) hprg, hpc, romByteAt_8e16]
  have hop : (opTable[(NesMario.fetch.run n).1.toNat]!).1 = .JMP := by
    rw [hbyte]; rfl
  have hod : (opTable[(NesMario.fetch.run n).1.toNat]!).2 = .ind := by
    rw [hbyte]; rfl
  have h := cpuTick_jmp_ind_pc_ram n hprg
    (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; change romWordAt 0x8E17 < 0x2000; rw [romWordAt_8e17]; decide)
    (by rw [hpc]; change romWordAt 0x8E17 + 1 < 0x2000; rw [romWordAt_8e17]; decide)
    (by rw [hpc]; change (romWordAt 0x8E17 &&& 0xFF == 0xFF) = false; rw [romWordAt_8e17]; decide)
    hfrozen hop hod hnmi
  simpa [hpc, romWordAt_8e17] using h

/-! ## Part E: Inductive `TickReachable` closure discharging `hpc` from dynamic returns -/

theorem tickReachable_prg : ∀ n : Nes, Bounds.TickReachable smbRom n → n.prg = smbPrg := by
  intro n hn
  induction hn with
  | boot => exact smb_boot_prg
  | step p _ ih => rw [step_prg, ih]
  | tick _ ih => rw [cpuTick_prg, ih]
  | pad p _ ih => exact ih
  | frame _ ih => exact ih
  | fault _ ih => exact ih

theorem stepAux_tickReachable (rom : ByteArray) (pad : UInt8) (fuel : Nat) (n : Nes)
    (hn : Bounds.TickReachable rom n) :
    Bounds.TickReachable rom (NesMario.stepAux pad fuel n) := by
  induction fuel generalizing n with
  | zero =>
    rw [NesMario.stepAux_zero]
    exact Bounds.TickReachable.fault hn
  | succ fuel ih =>
    rw [NesMario.stepAux_succ]
    split
    · exact Bounds.TickReachable.frame hn
    · simp only
      split
      · exact Bounds.TickReachable.tick hn
      · exact ih _ (Bounds.TickReachable.tick hn)

private theorem stepAux_cfg_pc
    (hdyn : ∀ n : Nes, Bounds.TickReachable smbRom n → n.pc ∈ cfgUnresolved.toList →
      (NesMario.cpuTick.run n).2.pc ∈ cfgNodes.toList)
    (pad : UInt8) (fuel : Nat) (n : Nes)
    (hr : Bounds.TickReachable smbRom n) (hpc : n.pc ∈ cfgNodes.toList) :
    (NesMario.stepAux pad fuel n).pc ∈ cfgNodes.toList := by
  induction fuel generalizing n with
  | zero =>
    rw [NesMario.stepAux_zero]
    exact hpc
  | succ fuel ih =>
    rw [NesMario.stepAux_succ]
    split
    · exact hpc
    · simp only
      have hr' : Bounds.TickReachable smbRom (NesMario.cpuTick.run n).2 :=
        Bounds.TickReachable.tick hr
      have hpc' : (NesMario.cpuTick.run n).2.pc ∈ cfgNodes.toList := by
        rcases cpuTick_cfg_step n (tickReachable_prg n hr) hpc with h | hu
        · exact h
        · exact hdyn n hr hu
      split
      · exact hpc'
      · exact ih _ hr' hpc'

theorem tickReachable_pc_mem_cfgNodes
    (hdyn : ∀ n : Nes, Bounds.TickReachable smbRom n → n.pc ∈ cfgUnresolved.toList →
      (NesMario.cpuTick.run n).2.pc ∈ cfgNodes.toList) :
    ∀ n : Nes, Bounds.TickReachable smbRom n → n.pc ∈ cfgNodes.toList := by
  intro n hn
  induction hn with
  | boot =>
    have hpc : smbBootState.pc = romWordAt 0xFFFC := by
      rw [smb_boot_pc_value]
      native_decide
    rw [hpc]
    exact cfg_seeds_mem _ romWordAt_fffc_mem_seeds
  | step p hn ih =>
    unfold NesMario.step
    exact stepAux_cfg_pc hdyn p 200000 _ (Bounds.TickReachable.pad p hn) ih
  | tick hn ih =>
    rcases cpuTick_cfg_step _ (tickReachable_prg _ hn) ih with h | hu
    · exact h
    · exact hdyn _ hn hu
  | pad p _ ih => exact ih
  | frame _ ih => exact ih
  | fault _ ih => exact ih

/-- Discharges the `hpc` premise of `Bounds.boot_machineRouteWalkLaw_of_official`
solely from the 32 dynamic-return sites (`RTS`, `RTI`, `$8E16`). -/
theorem tickReachable_pc_rom
    (hdyn : ∀ n : Nes, Bounds.TickReachable smbRom n → n.pc ∈ cfgUnresolved.toList →
      (NesMario.cpuTick.run n).2.pc ∈ cfgNodes.toList) :
    ∀ n : Nes, Bounds.TickReachable smbRom n → n.ram.size = 0x800 →
      (Bounds.machineRouteKey n).Valid → n.pc ≥ 0x8000 := by
  intro n hn _ _
  exact cfg_nodes_rom n.pc (tickReachable_pc_mem_cfgNodes hdyn n hn)

end NesMario.Static

#print axioms NesMario.Static.cpuTick_cfg_step
#print axioms NesMario.Static.cpuTick_rts_pc
#print axioms NesMario.Static.cpuTick_rti_pc
#print axioms NesMario.Static.cpuTick_jumpEngine_pc
#print axioms NesMario.Static.tickReachable_pc_rom
