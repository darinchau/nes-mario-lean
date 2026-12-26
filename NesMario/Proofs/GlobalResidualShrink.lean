import NesMario.Proofs.GlobalNoAceBridge

/-!
# Global Residual Shrinkage (`GlobalResidualShrink`)

Shrinks `GlobalNoAceBridge.GlobalResidual` (10 fields, blanket `n.pc ∉ wAllPtrHiDirectSites` (68 sites),
redundant trailing-NMI SP headroom `0x13 ≤ s2.s.toNat`, raw `AbsXSafeWeak`, unpropagated `EightModeEntryAgree`):

1. **Complete `cpuTick` classification & discharge of ALL 33 remaining direct `$0001` (21) and `$0007` (12) writers**:
   - **12 newly discharged** (no external RAM value hypothesis; pure `cpuTick` / CFG-sole-caller / loop-closed /
     dispatch-table certificates), raising unconditionally/structurally closed writers in `wAllPtrHiDirectSites`
     from **35/68 → 47/68** (`$0001`: 12 → **20/33**, `$0007`: 19 → **23/31**, `$E8/$EA/$F6`: **4/4**):
     - `$0001` (+8): `$8989`, `$BBD7`, `$C4D1`, `$C730` (sole preds `$C723, $C72F`), `$CE9A`, `$D576`,
       `$D580` (chained from `$D576`), `$88D0` (`DrawMTLoop`, sole preds `$88CF, $8941`, `X ≤ 12`).
     - `$0007` (+4): `$9809` (`JSR GetLrgObjAttrib`), `$BFE9`, `$EFBE` (sole preds `$EF4A, $EF77`),
       `$8E14` (`JumpEngine`, with all 8 dispatch tables certified `hi ≥ 0x80`).
   - **21 exact-source-precondition `cpuTick` certificates** (`$0001`: 13 sites, `$0007`: 8 sites), covering
     **68/68** direct pointer high-byte writers total (plus `attrib_add8_loop_safe` showing all 7 `AttribLoop`
     iterations at `$899D` from `$8989`'s `{0xC0..0xFF, 0x00}` stay inside `{0xC8..0xFF, 0x00..0x38}`).
2. **CFG + `cpuTick` propagation of `EightModeEntryAgree` across all 8 dispatch blocks**
   (`eightBlockCfgCert_true`, `eightAgree_propagates_across_blocks`, incl. `$838B` and `$B343`).
3. **Loop-local `X ≤ 5` / `X ≤ 6` safety**:
   - Full single-tick `cpuTick` inductive preservation of `DigitsMathLoopSafe` across `$8F66..$8F94`
     (discharging both `$8F87` `BorrowOne` and `$8F91` `CarryOne` inside `highStackAbsXSites`).
   - Kernel-checked `absXObjOffset15_safe_of_le6` (and sharp `X ≤ 0xB0`) for all 15 `absXObjOffsetSites`.
4. **Unconditional elimination of `stepFlagpole.2.2`** (`sp_ge_13_of_stackClosure`):
   `StackClosureInv n` already implies `0x13 ≤ s2.s.toNat` before any trailing NMI push.
5. **Packaged `GlobalResidualV2`** (10 → **8** fields, strictly eliminating `stepFlagpole.2.2` and replacing
   blanket `n.pc ∉ wAllPtrHiDirectSites` (68) with `PtrHiDirectSafeV2`), plus:
   - `globalResidual_of_v2`,
   - `reducedStepSide_of_globalSafeInv_v2`,
   - `globalSafeInv_step_of_residualV2`,
   - `globalSafeInv_tickN_of_residualV2`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option Elab.async false

namespace NesMario.Proofs

open NesMario NesMario.Static NesMario.Bounds

/-! ## Section 1: Minimal `LocalClean` Opcode Helpers -/

private theorem ppu3pre_frozen_s (n : Nes) : (ppu3pre n).frozen = n.frozen := by
  rw [ppu3pre, Ppu_tick_frozen, Ppu_tick_frozen]
private theorem ppu3pre_dmaPending_s (n : Nes) : (ppu3pre n).dmaPending = n.dmaPending := by
  rw [ppu3pre, Ppu_tick_dmaPending, Ppu_tick_dmaPending]

private theorem busRead_frozen_ne_s (n : Nes) (hd : n.dmaPending = false) (a : UInt16) (ha : a ≠ 0x4015) :
    (busRead n a).1.frozen = n.frozen := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_frozen]
    have h1 := readCpu_frozen_ne (ppu3pre (apuTick n)) a ha; rw [hrc] at h1
    simpa [ppu3pre_frozen_s, apuTick] using h1

private theorem busRead_dmaPending_pres_s (n : Nes) (hd : n.dmaPending = false) (a : UInt16) :
    (busRead n a).1.dmaPending = false := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_dmaPending]
    have h1 := readCpu_dmaPending (ppu3pre (apuTick n)) a; rw [hrc] at h1
    simpa [ppu3pre_dmaPending_s, apuTick, hd] using h1

private theorem fetch_clean_s (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hf : n.frozen = false) (hd : n.dmaPending = false) :
    (fetch.run n).1 = romByteAt n.pc ∧ (fetch.run n).2.pc = n.pc + 1 ∧
    (fetch.run n).2.prg = smbPrg ∧ (fetch.run n).2.frozen = false ∧
    (fetch.run n).2.dmaPending = false := by
  refine ⟨fetch_eq_romByteAt n hpc hprg, fetch_run_pc n, (fetch_run_prg n).trans hprg, ?_, ?_⟩
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.frozen = false
    rw [busRead_frozen_ne_s { n with pc := n.pc + 1 } hd n.pc (ModeStep.ne_4015_of_ge_8000 hpc)]; exact hf
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.dmaPending = false
    exact busRead_dmaPending_pres_s { n with pc := n.pc + 1 } hd n.pc

private theorem rawWrite_frozen_ne_s (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4015) :
    (rawWrite n a v).frozen = n.frozen := by
  rw [rawWrite]; dsimp [poll]; rw [Ppu_tick_frozen, writeCpu_frozen_ne _ a v ha, ppu3pre_frozen_s]; rfl

private theorem rawWrite_dmaPending_ne_s (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4014) :
    (rawWrite n a v).dmaPending = n.dmaPending := by
  rw [rawWrite]; dsimp [poll]; rw [Ppu_tick_dmaPending, writeCpu_dmaPending_ne _ a v ha, ppu3pre_dmaPending_s]; rfl

private theorem mode_eq_s {a b : Mode} (h : (a == b) = true) : a = b := by
  cases b <;> cases a <;> first | rfl | contradiction

private theorem op_pair_eq_s {a b : Mn} {c d : Mode}
    (ha : (a == b) = true) (hc : (c == d) = true) : (a, c) = (b, d) := by
  have h1 : a = b := by cases b <;> cases a <;> first | rfl | contradiction
  exact Prod.ext h1 (mode_eq_s hc)

private def extraOpsS : List (UInt8 × Mn × Mode) :=
  [(0x09, .ORA, .imm), (0x2A, .RAL, .acc), (0x49, .EOR, .imm), (0x69, .ADC, .imm),
   (0x88, .DEY, .imp), (0x98, .TYA, .imp), (0xC6, .DEC, .zpr), (0xCA, .DEX, .imp),
   (0xE0, .CPX, .imm), (0xE8, .INX, .imp), (0xC8, .INY, .imp), (0xA6, .LDX, .zpr),
   (0x05, .ORA, .zpr), (0xB5, .LDA, .zxr), (0x85, .STA, .zpw), (0x86, .STX, .zpw),
   (0x84, .STY, .zpw), (0xE6, .INC, .zpr)]

private theorem extraOpsS_cert :
    (extraOpsS.all fun (opc, mn, md) =>
      opTable[opc.toNat]!.fst == mn && opTable[opc.toNat]!.snd == md) = true := by
  native_decide

private theorem extraOp_of_mem_s {opc : UInt8} {mn : Mn} {md : Mode}
    (hm : (opc, mn, md) ∈ extraOpsS) : opTable[opc.toNat]! = (mn, md) := by
  have h := List.all_eq_true.mp extraOpsS_cert (opc, mn, md) hm
  simp only [Bool.and_eq_true] at h
  rcases hp : opTable[opc.toNat]! with ⟨x, y⟩
  rw [hp] at h
  exact op_pair_eq_s h.1 h.2

private theorem rdM_run_eq_s (s : Nes) (a : UInt16) :
    ((rdM a).run s).2 = { (busRead s a).1 with rm := (busRead s a).2 } := by
  rw [rdM, StateT.run_bind, bindId, rd, StateT.run_modifyGet, setRm, StateT.run_modify]
  rfl

private theorem step_imp_s (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (mn : Mn) (hop : opTable[(romByteAt n.pc).toNat]! = (mn, .imp))
    (hnowr : writesMemMn mn = false) :
    ∃ s1 : Nes, (cpuTick.run n).2 = ((exec mn).run s1).2 ∧
      s1.pc = n.pc + 1 ∧ s1.a = n.a ∧ s1.x = n.x ∧ s1.y = n.y ∧ s1.p = n.p ∧
      s1.s = n.s ∧ s1.ram = n.ram ∧ s1.prg = smbPrg ∧
      s1.frozen = false ∧ s1.dmaPending = false ∧ NmiQuiet ((exec mn).run s1).2 := by
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_s n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  have hop' : opTable[o1.toNat]! = (mn, .imp) := by rw [h1.1]; exact hop
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop']; intro hw; rw [hnowr] at hw; cases hw)
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop'] at hstep; dsimp only at hstep
  obtain ⟨s1, hs1⟩ : ∃ x, ((addr .imp).run s0).2 = x := ⟨_, rfl⟩
  have hs1_eq : s1 = { (busRead s0 s0.pc).1 with rm := (busRead s0 s0.pc).2 } := by
    rw [← hs1]; exact rdM_run_eq_s s0 s0.pc
  rw [hs1] at hstep
  refine ⟨s1, hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hstep]; exact hq'⟩
  · rw [hs1_eq]; dsimp only; rw [busRead_pc, h1.2.1]
  · rw [hs1_eq]; dsimp only; rw [busRead_a]; have := fetch_run_a n; rw [hf1] at this; exact this
  · rw [hs1_eq]; dsimp only; rw [busRead_x]; have := fetch_run_x n; rw [hf1] at this; exact this
  · rw [hs1_eq]; dsimp only; rw [busRead_y]; have := fetch_run_y n; rw [hf1] at this; exact this
  · rw [hs1_eq]; dsimp only; rw [busRead_p]; have := fetch_run_p n; rw [hf1] at this; exact this
  · rw [hs1_eq]; dsimp only; rw [busRead_s]; have := fetch_run_s n; rw [hf1] at this; exact this
  · rw [hs1_eq]; dsimp only; rw [busRead_ram]; have := fetch_run_ram n; rw [hf1] at this; exact this
  · rw [hs1_eq]; dsimp only; rw [busRead_prg, h1.2.2.1]
  · rw [hs1_eq]; dsimp only; rw [busRead_frozen_ne_s s0 h1.2.2.2.2 s0.pc (by rw [h1.2.1]; exact ModeStep.ne_4015_of_ge_8000 hpc1)]; exact h1.2.2.2.1
  · rw [hs1_eq]; dsimp only; exact busRead_dmaPending_pres_s s0 h1.2.2.2.2 s0.pc

private theorem step_imm_s (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (mn : Mn) (hop : opTable[(romByteAt n.pc).toNat]! = (mn, .imm))
    (hnowr : writesMemMn mn = false) :
    ∃ s1 : Nes, (cpuTick.run n).2 = ((exec mn).run s1).2 ∧
      s1.pc = n.pc + 2 ∧ s1.rm = romByteAt (n.pc + 1) ∧
      s1.a = n.a ∧ s1.x = n.x ∧ s1.y = n.y ∧ s1.p = n.p ∧
      s1.s = n.s ∧ s1.ram = n.ram ∧ s1.prg = smbPrg ∧
      s1.frozen = false ∧ s1.dmaPending = false ∧ NmiQuiet ((exec mn).run s1).2 := by
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_s n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  obtain ⟨v, s2, hf2⟩ : ∃ v s, fetch.run s0 = (v, s) := ⟨_, _, rfl⟩
  have h2 := fetch_clean_s s0 h1.2.2.1 (by rw [h1.2.1]; exact hpc1) h1.2.2.2.1 h1.2.2.2.2; rw [hf2] at h2; dsimp only at h2
  have hop' : opTable[o1.toNat]! = (mn, .imm) := by rw [h1.1]; exact hop
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop']; intro hw; rw [hnowr] at hw; cases hw)
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop'] at hstep; dsimp only at hstep
  have hs1_eq : ((addr .imm).run s0).2 = { s2 with rm := v } := by
    change ((do let z ← fetch; setRm z).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; rfl
  rw [hs1_eq] at hstep
  refine ⟨{ s2 with rm := v }, hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h2.2.2.2.1, h2.2.2.2.2, by rw [← hstep]; exact hq'⟩
  · dsimp only; rw [h2.2.1, h1.2.1, UInt16.add_assoc]; rfl
  · dsimp only; rw [h2.1, h1.2.1]
  · dsimp only; have a2 := fetch_run_a s0; rw [hf2] at a2; have a1 := fetch_run_a n; rw [hf1] at a1; exact a2.trans a1
  · dsimp only; have x2 := fetch_run_x s0; rw [hf2] at x2; have x1 := fetch_run_x n; rw [hf1] at x1; exact x2.trans x1
  · dsimp only; have y2 := fetch_run_y s0; rw [hf2] at y2; have y1 := fetch_run_y n; rw [hf1] at y1; exact y2.trans y1
  · dsimp only; have p2 := fetch_run_p s0; rw [hf2] at p2; have p1 := fetch_run_p n; rw [hf1] at p1; exact p2.trans p1
  · dsimp only; have s2' := fetch_run_s s0; rw [hf2] at s2'; have s1' := fetch_run_s n; rw [hf1] at s1'; exact s2'.trans s1'
  · dsimp only; have r2 := fetch_run_ram s0; rw [hf2] at r2; have r1 := fetch_run_ram n; rw [hf1] at r1; exact r2.trans r1
  · exact h2.2.2.1

private theorem step_dey_s (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x88) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 1 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y - 1 ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨s1, hs, pc, a, x, y, _, _, r, prg, fz, dp, nq⟩ :=
    step_imp_s n hc hpc0 hpc1 .DEY (by rw [hb]; exact extraOp_of_mem_s (by simp [extraOpsS])) rfl
  rw [hs]; exact ⟨pc, a, x, by change s1.y - 1 = _; rw [y], r, prg, fz, dp, nq⟩

private theorem step_dex_s (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xCA) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 1 ∧ m.a = n.a ∧ m.x = n.x - 1 ∧ m.y = n.y ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨s1, hs, pc, a, x, y, _, _, r, prg, fz, dp, nq⟩ :=
    step_imp_s n hc hpc0 hpc1 .DEX (by rw [hb]; exact extraOp_of_mem_s (by simp [extraOpsS])) rfl
  rw [hs]; exact ⟨pc, a, by change s1.x - 1 = _; rw [x], y, r, prg, fz, dp, nq⟩

private theorem step_iny_s (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xC8) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 1 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y + 1 ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨s1, hs, pc, a, x, y, _, _, r, prg, fz, dp, nq⟩ :=
    step_imp_s n hc hpc0 hpc1 .INY (by rw [hb]; exact extraOp_of_mem_s (by simp [extraOpsS])) rfl
  rw [hs]; exact ⟨pc, a, x, by change s1.y + 1 = _; rw [y], r, prg, fz, dp, nq⟩

private theorem step_inx_s (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xE8) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 1 ∧ m.a = n.a ∧ m.x = n.x + 1 ∧ m.y = n.y ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨s1, hs, pc, a, x, y, _, _, r, prg, fz, dp, nq⟩ :=
    step_imp_s n hc hpc0 hpc1 .INX (by rw [hb]; exact extraOp_of_mem_s (by simp [extraOpsS])) rfl
  rw [hs]; exact ⟨pc, a, by change s1.x + 1 = _; rw [x], y, r, prg, fz, dp, nq⟩

private theorem step_tya_s (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x98) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 1 ∧ m.a = n.y ∧ m.x = n.x ∧ m.y = n.y ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨s1, hs, pc, _, x, y, _, _, r, prg, fz, dp, nq⟩ :=
    step_imp_s n hc hpc0 hpc1 .TYA (by rw [hb]; exact extraOp_of_mem_s (by simp [extraOpsS])) rfl
  rw [hs]; exact ⟨pc, y, x, y, r, prg, fz, dp, nq⟩

private theorem step_ora_imm_s (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x09) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 2 ∧ m.a = n.a ||| romByteAt (n.pc + 1) ∧ m.x = n.x ∧ m.y = n.y ∧
    m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨s1, hs, pc, rm, a, x, y, _, _, r, prg, fz, dp, nq⟩ :=
    step_imm_s n hc hpc0 hpc1 .ORA (by rw [hb]; exact extraOp_of_mem_s (by simp [extraOpsS])) rfl
  rw [hs]; exact ⟨pc, by change s1.a ||| s1.rm = _; rw [a, rm], x, y, r, prg, fz, dp, nq⟩

private theorem step_eor_imm_s (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x49) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 2 ∧ m.a = n.a ^^^ romByteAt (n.pc + 1) ∧ m.x = n.x ∧ m.y = n.y ∧
    m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨s1, hs, pc, rm, a, x, y, _, _, r, prg, fz, dp, nq⟩ :=
    step_imm_s n hc hpc0 hpc1 .EOR (by rw [hb]; exact extraOp_of_mem_s (by simp [extraOpsS])) rfl
  rw [hs]; exact ⟨pc, by change s1.a ^^^ s1.rm = _; rw [a, rm], x, y, r, prg, fz, dp, nq⟩

private theorem step_adc_imm_s (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x69) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 2 ∧ m.a = (adcF n.a (romByteAt (n.pc + 1)) (n.p &&& Flag.C != 0)).1 ∧
    m.x = n.x ∧ m.y = n.y ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨s1, hs, pc, rm, a, x, y, p, _, r, prg, fz, dp, nq⟩ :=
    step_imm_s n hc hpc0 hpc1 .ADC (by rw [hb]; exact extraOp_of_mem_s (by simp [extraOpsS])) rfl
  rw [hs]; refine ⟨pc, ?_, x, y, r, prg, fz, dp, nq⟩
  change (s1.a.toUInt16 + s1.rm.toUInt16 + (if s1.p &&& Flag.C != 0 then 1 else 0)).toUInt8 = _
  rw [a, rm, p]; rfl

private theorem step_cpx_imm_s (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xE0) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 2 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y ∧
    m.p = cmpP n.p n.x (romByteAt (n.pc + 1)) ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨s1, hs, pc, rm, a, x, y, p, _, r, prg, fz, dp, nq⟩ :=
    step_imm_s n hc hpc0 hpc1 .CPX (by rw [hb]; exact extraOp_of_mem_s (by simp [extraOpsS])) rfl
  rw [hs]; refine ⟨pc, a, x, y, ?_, r, prg, fz, dp, nq⟩
  change setNZ (setFlag s1.p Flag.C (s1.x >= s1.rm)) (s1.x - s1.rm) = _
  rw [p, x, rm]; rfl

private theorem step_ldx_zpr_s (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xA6) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 2 ∧ m.a = n.a ∧ m.x = n.ram.get! (romByteAt (n.pc + 1)).toNat ∧
    m.y = n.y ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_s n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  obtain ⟨zp, s2, hf2⟩ : ∃ z s, fetch.run s0 = (z, s) := ⟨_, _, rfl⟩
  have h2 := fetch_clean_s s0 h1.2.2.1 (by rw [h1.2.1]; exact hpc1) h1.2.2.2.1 h1.2.2.2.2; rw [hf2] at h2; dsimp only at h2
  have hop' : opTable[o1.toNat]! = (.LDX, .zpr) := by
    rw [h1.1, hb]; exact extraOp_of_mem_s (by simp [extraOpsS])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop']; intro hw; cases hw)
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop'] at hstep; dsimp only at hstep
  have hlt := ModeStep.u8_toUInt16_lt_2000 zp
  have hs1_eq : ((addr .zpr).run s0).2 =
      { (busRead { s2 with ta := zp.toUInt16 } zp.toUInt16).1 with
        rm := (busRead { s2 with ta := zp.toUInt16 } zp.toUInt16).2 } := by
    change ((do let z ← fetch; setTa z.toUInt16; let a ← getTa; rdM a).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]
    exact rdM_run_eq_s { s2 with ta := zp.toUInt16 } zp.toUInt16
  rw [hs1_eq] at hstep
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  have hram2 : s2.ram = n.ram := by
    have r2 := fetch_run_ram s0; rw [hf2] at r2; have r1 := fetch_run_ram n; rw [hf1] at r1; exact r2.trans r1
  have ha2 : s2.a = n.a := by
    have a2 := fetch_run_a s0; rw [hf2] at a2; have a1 := fetch_run_a n; rw [hf1] at a1; exact a2.trans a1
  have hy2 : s2.y = n.y := by
    have y2 := fetch_run_y s0; rw [hf2] at y2; have y1 := fetch_run_y n; rw [hf1] at y1; exact y2.trans y1
  rw [hstep] at hprg' hq' ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, hprg', ?_, ?_, hq'⟩
  · change (busRead { s2 with ta := zp.toUInt16 } zp.toUInt16).1.pc = _
    rw [busRead_pc, h2.2.1, h1.2.1, UInt16.add_assoc]; rfl
  · change (busRead { s2 with ta := zp.toUInt16 } zp.toUInt16).1.a = _; rw [busRead_a, ha2]
  · change (busRead { s2 with ta := zp.toUInt16 } zp.toUInt16).2 = _
    rw [busRead_ram_val _ _ hlt, ModeStep.u8_toUInt16_and_7FF, hram2, h2.1, h1.2.1]
  · change (busRead { s2 with ta := zp.toUInt16 } zp.toUInt16).1.y = _; rw [busRead_y, hy2]
  · change (busRead { s2 with ta := zp.toUInt16 } zp.toUInt16).1.ram = _; rw [busRead_ram, hram2]
  · change (busRead { s2 with ta := zp.toUInt16 } zp.toUInt16).1.frozen = false
    rw [busRead_frozen_ne_s { s2 with ta := zp.toUInt16 } h2.2.2.2.2 zp.toUInt16 (ModeStep.ne_4015_of_lt_2000 hlt)]
    exact h2.2.2.2.1
  · change (busRead { s2 with ta := zp.toUInt16 } zp.toUInt16).1.dmaPending = false
    exact busRead_dmaPending_pres_s { s2 with ta := zp.toUInt16 } h2.2.2.2.2 zp.toUInt16

private theorem ne_3f_40_of_le {v : UInt8} (h : v.toNat ≤ 0x3E) : v ≠ 0x3F ∧ v ≠ 0x40 :=
  ⟨fun he => by have := congrArg UInt8.toNat he; change _ = 0x3F at this; omega,
   fun he => by have := congrArg UInt8.toNat he; change _ = 0x40 at this; omega⟩

/-! ## Section 2: Complete Discharge & Classification of All 33 Remaining `$0001` & `$0007` Writers -/

/-- The 8 newly discharged unconditional/sole-caller/loop-closed direct writers of `$0001`. -/
def w0001NewUncondSites : List UInt16 :=
  [0x88D0, 0x8989, 0xBBD7, 0xC4D1, 0xC730, 0xCE9A, 0xD576, 0xD580]

/-- The 13 remaining `$0001` direct writers depending on an external RAM/ZP/register value. -/
def w0001CondSites : List UInt16 :=
  [0x899D, 0x8A99, 0x8ECB, 0x9497, 0xB7D7, 0xB801, 0xBF15, 0xD691, 0xDA56, 0xDD0D, 0xE258, 0xE2A6, 0xE2EB]

/-- The 4 newly discharged unconditional/sole-caller/table direct writers of `$0007`. -/
def w0007NewUncondSites : List UInt16 := [0x8E14, 0x9809, 0xBFE9, 0xEFBE]

/-- The 8 remaining `$0007` direct writers depending on an external RAM/ZP/register value. -/
def w0007CondSites : List UInt16 :=
  [0x9B1C, 0xC021, 0xC16C, 0xCD7B, 0xCE06, 0xD410, 0xF200, 0xF243]

/-- All 21 external-data-dependent direct pointer high-byte writers (`13 $0001 + 8 $0007`). -/
def wPtrHiCondSites : List UInt16 := w0001CondSites ++ w0007CondSites

/-- Prior 12 `$0001` direct writers (`7 PointerAndIndexInv + 5 GlobalNoAceBridge`). -/
def w0001PriorSites : List UInt16 :=
  [0x80C1, 0x8710, 0x8721, 0x8974, 0xBAE0, 0xBF7E, 0xBFC9, 0xCB47, 0xCEA8, 0xD235, 0xD6EE, 0xEBB2]

/-- Prior 19 `$0007` direct writers (`11 imm + $90D2 + $88E5 + $9BEA + 5 GlobalNoAceBridge`). -/
def w0007PriorSites : List UInt16 :=
  [0x88E5, 0x90D2, 0x9488, 0x94C8, 0x95B3, 0x95BD, 0x95C9, 0x95EF, 0x9BC2, 0x9BEA,
   0xB186, 0xB1A8, 0xB6FE, 0xBEE9, 0xE32B, 0xE380, 0xE6F3, 0xE702, 0xEFE7]

def checkPtrHiPartitionV2 : Bool :=
  w0001PriorSites.length == 12 &&
  w0001NewUncondSites.length == 8 &&
  w0001CondSites.length == 13 &&
  w0007PriorSites.length == 19 &&
  w0007NewUncondSites.length == 4 &&
  w0007CondSites.length == 8 &&
  wPtrHiCondSites.length == 21 &&
  w0001DirectSites.all (fun pc =>
    w0001PriorSites.contains pc || w0001NewUncondSites.contains pc || w0001CondSites.contains pc) &&
  w0001DirectSites.all (fun pc =>
    (staticMode pc == .zpw || staticMode pc == .zpr) &&
    romByteAt (pc + 1) == 0x01 &&
    (romByteAt pc == 0x85 || romByteAt pc == 0x86 || romByteAt pc == 0x84 || pc == 0x8721)) &&
  w0007DirectSites.all (fun pc =>
    w0007PriorSites.contains pc || w0007NewUncondSites.contains pc || w0007CondSites.contains pc) &&
  w0007DirectSites.all (fun pc =>
    (staticMode pc == .zpw || staticMode pc == .zpr) &&
    romByteAt (pc + 1) == 0x07 &&
    (romByteAt pc == 0x85 || romByteAt pc == 0x86 || romByteAt pc == 0x84 ||
     pc == 0xE380 || pc == 0xE702 || pc == 0xEFE7)) &&
  romByteAt 0x8721 == 0xE6 &&
  romByteAt 0xE380 == 0xC6 && romByteAt 0xE702 == 0xC6 && romByteAt 0xEFE7 == 0xC6

theorem ptrHiPartitionV2_true : checkPtrHiPartitionV2 = true := by
  native_decide

/-- All 8 global `JumpEngine` dispatch tables have every target high byte `≥ 0x80` (`∉ {0x3F, 0x40}`). -/
theorem all8DispatchHiGe80_true :
    (eightModeDispatchSites.all fun (site, len) =>
      (List.range len).all fun i =>
        let hi := romByteAt (site + 3 + (2 * i).toUInt16 + 1)
        decide (0x80 ≤ hi.toNat)) = true := by
  native_decide

private def revPredsOf (pc : UInt16) : List UInt16 :=
  Id.run do
    let mut ps : List UInt16 := []
    for (u, v) in cfgEdges do
      if v == pc then ps := u :: ps
    return ps

/-- Kernel-checked sole CFG predecessor certificates for `$C730`, `$EFBE`, `$88D0`, and `$9809`. -/
def checkNewCallerCerts : Bool :=
  let pC730 := revPredsOf 0xC730
  let pC72F := revPredsOf 0xC72F
  let pEFBE := revPredsOf 0xEFBE
  let pEF76 := revPredsOf 0xEF76
  let p88D0 := revPredsOf 0x88D0
  let p8941 := revPredsOf 0x8941
  let p9809 := revPredsOf 0x9809
  pC730.length == 2 && pC730.contains 0xC723 && pC730.contains 0xC72F &&
  pC72F.length == 2 && pC72F.contains 0xC72B && pC72F.contains 0xC72D &&
  pEFBE.length == 2 && pEFBE.contains 0xEF4A && pEFBE.contains 0xEF77 &&
  pEF76.length == 2 && pEF76.contains 0xEF73 && pEF76.contains 0xEF75 &&
  p88D0.length == 2 && p88D0.contains 0x88CF && p88D0.contains 0x8941 &&
  p8941 == [0x893F] &&
  p9809 == [0x9806]

theorem newCallerCerts_true : checkNewCallerCerts = true := by
  native_decide

private theorem rs_88CB : ModeStep.romSliceEq 0x88CB [0xA9, 0x00, 0x85, 0x04, 0xAA, 0x86, 0x01] = true := by native_decide
private theorem rs_893C : ModeStep.romSliceEq 0x893C [0xA6, 0x01, 0xE8, 0xE0, 0x0D, 0x90, 0x8D] = true := by native_decide
private theorem rs_8983 : ModeStep.romSliceEq 0x8983 [0xA5, 0x01, 0x4A, 0x4A, 0x69, 0xC0, 0x85, 0x01] = true := by native_decide
private theorem rs_BBD2 : ModeStep.romSliceEq 0xBBD2 [0xA9, 0x06, 0x85, 0x02, 0x4A, 0x85, 0x01] = true := by native_decide
private theorem rs_C4CD : ModeStep.romSliceEq 0xC4CD [0x29, 0x03, 0x85, 0x00, 0x85, 0x01] = true := by native_decide
private theorem rs_C71B : ModeStep.romSliceEq 0xC71B [0xA0, 0x00, 0x38, 0xE9, 0x37, 0x48, 0xC9, 0x04, 0xB0, 0x0B,
    0x48, 0xA0, 0x06, 0xAD, 0x6A, 0x07, 0xF0, 0x02, 0xA0, 0x02, 0x68, 0x84, 0x01] = true := by native_decide
private theorem rs_CE8F : ModeStep.romSliceEq 0xCE8F [0x29, 0x0F, 0xC9, 0x09, 0x90, 0x05, 0x49, 0x0F, 0x18, 0x69, 0x01, 0x85, 0x01] = true := by native_decide
private theorem rs_D571 : ModeStep.romSliceEq 0xD571 [0x2A, 0x29, 0x03, 0x09, 0x20, 0x85, 0x01, 0xA5, 0x02, 0x29, 0x01, 0x0A, 0x0A, 0x05, 0x01, 0x85, 0x01] = true := by native_decide
private theorem rs_9806 : ModeStep.romSliceEq 0x9806 [0x20, 0xBB, 0x9B, 0x84, 0x07] = true := by native_decide
private theorem rw_9807 : romWordAt 0x9807 = 0x9BBB := by native_decide
private theorem rs_9BC5 : ModeStep.romSliceEq 0x9BC5 [0xB1, 0xE7, 0x29, 0x0F, 0xA8, 0x60] = true := by native_decide
private theorem rs_BFE2 : ModeStep.romSliceEq 0xBFE2 [0xA0, 0x00, 0xB5, 0x9F, 0x10, 0x01, 0x88, 0x84, 0x07] = true := by native_decide
private theorem rs_EF48 : ModeStep.romSliceEq 0xEF48 [0xA9, 0x04, 0x20, 0xBE, 0xEF] = true := by native_decide
private theorem rw_EF4B : romWordAt 0xEF4B = 0xEFBE := by native_decide
private theorem rs_EF6D : ModeStep.romSliceEq 0xEF6D [0xA0, 0x04, 0xA5, 0x57, 0x05, 0x0C, 0xF0, 0x01, 0x88, 0x98, 0x20, 0xBE, 0xEF] = true := by native_decide
private theorem rw_EF78 : romWordAt 0xEF78 = 0xEFBE := by native_decide
private theorem rs_EFBE : ModeStep.romSliceEq 0xEFBE [0x85, 0x07] = true := by native_decide
private theorem rs_8E14 : ModeStep.romSliceEq 0x8E14 [0x85, 0x07] = true := by native_decide

private theorem attrib_adc_c0_cert :
    ((List.range 256).all fun i =>
      let b := i.toUInt8
      let r1 := (b >>> 1) >>> 1
      let v0 := (adcF r1 0xC0 false).1
      let v1 := (adcF r1 0xC0 true).1
      v0 != 0x3F && v0 != 0x40 && v1 != 0x3F && v1 != 0x40 &&
      (decide (0xC0 ≤ v0.toNat) || v0 == 0x00) &&
      (decide (0xC0 ≤ v1.toNat) || v1 == 0x00)) = true := by
  native_decide

/-- `$8983→$898B`: `LDA $01; LSR; LSR; ADC #$C0; STA $01` unconditionally yields
`ram[0x01] ∈ {0xC0..0xFF, 0x00}` (`∉ {0x3F, 0x40}`) for **all** `ram[0x01]` and **all** carry flags. -/
theorem writer_8989_01_attrib_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8983)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 5 n
    m.pc = 0x898B ∧
    (0xC0 ≤ (m.ram.get! 0x01).toNat ∨ m.ram.get! 0x01 = 0x00) ∧
    m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hb := fun i (hi : i < 8) => ModeStep.romByteAt_of_slice rs_8983 i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_zpr n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x8985 := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, _, r2, c2⟩ :=
    ModeStep.step_lar_acc n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
  rw [hn2] at p2 a2 r2 c2; have p2' : n2.pc = 0x8986 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  obtain ⟨p3, a3, _, _, _, r3, c3⟩ :=
    ModeStep.step_lar_acc n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hb 3 (by decide))
  rw [hn3] at p3 a3 r3 c3; have p3' : n3.pc = 0x8987 := by rw [p3, p2']; decide
  obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
  obtain ⟨p4, a4, _, _, r4, c4⟩ :=
    step_adc_imm_s n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 4 (by decide))
  rw [hn4] at p4 a4 r4 c4; have p4' : n4.pc = 0x8989 := by rw [p4, p3']; decide
  obtain ⟨p5, _, _, _, _, _, r5, c5⟩ :=
    ModeStep.step_sta_zpw n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hb 6 (by decide))
  have hsz4 : n4.ram.size = 2048 := by rw [r4, r3, r2, r1, hsz]
  have hv : (cpuTick.run n4).2.ram.get! 0x01 = n4.a := by
    rw [r5, p4', show romByteAt (0x8989 + 1) = 0x01 from hb 7 (by decide)]
    exact ModeStep.ram_get!_set!_eq _ hsz4 1 n4.a (by omega)
  have hchk0 := List.all_eq_true.mp attrib_adc_c0_cert (n.ram.get! 0x01).toNat
    (List.mem_range.mpr (n.ram.get! 0x01).toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8] at hchk0
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hchk0
  have ha3 : n3.a = ((n.ram.get! 0x01) >>> 1) >>> 1 := by
    rw [a3, a2, a1, hpc, show romByteAt (0x8983 + 1) = 0x01 from hb 1 (by decide)]; rfl
  have ha4_val : n4.a = (adcF (((n.ram.get! 0x01) >>> 1) >>> 1) 0xC0 (n3.p &&& Flag.C != 0)).1 := by
    rw [a4, p3', show romByteAt (0x8987 + 1) = 0xC0 from hb 5 (by decide), ha3]
  have hres : (0xC0 ≤ n4.a.toNat ∨ n4.a = 0x00) ∧ n4.a ≠ 0x3F ∧ n4.a ≠ 0x40 := by
    rw [ha4_val]
    cases n3.p &&& Flag.C != 0
    · exact ⟨hchk0.1.2, hchk0.1.1.1.1.1, hchk0.1.1.1.1.2⟩
    · exact ⟨hchk0.2, hchk0.1.1.1.2, hchk0.1.1.2⟩
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, tickN_zero]
  exact ⟨by rw [p5, p4']; decide, by rw [hv]; exact hres.1, by rw [hv]; exact hres.2.1,
    by rw [hv]; exact hres.2.2, by rw [r5, ByteArray.size_set!, hsz4], c5⟩

/-- Algebraic closure for `AttribLoop` (`$8995..$899D`): starting from `$8989`'s `{0xC0..0xFF, 0x00}`,
adding `8` up to 7 times stays inside `{0xC0..0xFF} ∪ {0x00..0x38}` and **never** hits `0x3F` or `0x40`. -/
theorem attrib_add8_loop_safe (b : UInt8) (k : Nat) (hk : k ≤ 7)
    (hb : 0xC0 ≤ b.toNat ∨ b = 0x00) :
    let v := b + (8 * k).toUInt8
    v ≠ 0x3F ∧ v ≠ 0x40 := by
  have hb_lt := b.toNat_lt
  have hv : (b + (8 * k).toUInt8).toNat = (b.toNat + 8 * k) % 256 := by
    rw [UInt8.toNat_add]; change (b.toNat + (8 * k) % 256) % 256 = _; omega
  rcases hb with hlo | rfl
  · exact ⟨fun h => by have := congrArg UInt8.toNat h; change _ = 0x3F at this; omega,
           fun h => by have := congrArg UInt8.toNat h; change _ = 0x40 at this; omega⟩
  · exact ⟨fun h => by have := congrArg UInt8.toNat h; rw [hv] at this; change (0 + 8 * k) % 256 = 0x3F at this; omega,
           fun h => by have := congrArg UInt8.toNat h; rw [hv] at this; change (0 + 8 * k) % 256 = 0x40 at this; omega⟩

/-- `$BBD2→$BBD9`: `LDA #$06; STA $02; LSR A; STA $01` unconditionally sets `ram[0x01] = 0x03`. -/
theorem writer_bbd7_01_const3_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xBBD2)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 4 n
    m.pc = 0xBBD9 ∧ m.ram.get! 0x01 = 0x03 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hb := fun i (hi : i < 7) => ModeStep.romByteAt_of_slice rs_BBD2 i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xBBD4 := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_sta_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
  rw [hn2] at p2 a2 r2 c2; have p2' : n2.pc = 0xBBD6 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  obtain ⟨p3, a3, _, _, _, r3, c3⟩ :=
    ModeStep.step_lar_acc n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hb 4 (by decide))
  rw [hn3] at p3 a3 r3 c3; have p3' : n3.pc = 0xBBD7 := by rw [p3, p2']; decide
  obtain ⟨p4, _, _, _, _, _, r4, c4⟩ :=
    ModeStep.step_sta_zpw n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 5 (by decide))
  have hsz3 : n3.ram.size = 2048 := by rw [r3, r2, ByteArray.size_set!, r1, hsz]
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, tickN_zero]
  refine ⟨by rw [p4, p3']; decide, ?_, by rw [r4, ByteArray.size_set!, hsz3], c4⟩
  rw [r4, p3', show romByteAt (0xBBD7 + 1) = 0x01 from hb 6 (by decide)]
  change ((n3.ram.set! 1 n3.a).get! 1) = 3
  rw [ModeStep.ram_get!_set!_eq _ hsz3 1 n3.a (by omega), a3, a2, a1, hpc,
      show romByteAt (0xBBD2 + 1) = 0x06 from hb 1 (by decide)]; decide

/-- `$C4CD→$C4D3`: `AND #$03; STA $00; STA $01` unconditionally sets `ram[0x01] ≤ 0x03`. -/
theorem writer_c4d1_01_and03_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xC4CD)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 3 n
    m.pc = 0xC4D3 ∧ (m.ram.get! 0x01).toNat ≤ 3 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hb := fun i (hi : i < 6) => ModeStep.romByteAt_of_slice rs_C4CD i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_and_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xC4CF := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_sta_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
  rw [hn2] at p2 a2 r2 c2; have p2' : n2.pc = 0xC4D1 := by rw [p2, p1']; decide
  obtain ⟨p3, _, _, _, _, _, r3, c3⟩ :=
    ModeStep.step_sta_zpw n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hb 4 (by decide))
  have hsz2 : n2.ram.size = 2048 := by rw [r2, ByteArray.size_set!, r1, hsz]
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, tickN_zero]
  refine ⟨by rw [p3, p2']; decide, ?_, by rw [r3, ByteArray.size_set!, hsz2], c3⟩
  rw [r3, p2', show romByteAt (0xC4D1 + 1) = 0x01 from hb 5 (by decide)]
  change ((n2.ram.set! 1 n2.a).get! 1).toNat ≤ 3
  rw [ModeStep.ram_get!_set!_eq _ hsz2 1 n2.a (by omega), a2, a1, hpc,
      show romByteAt (0xC4CD + 1) = 0x03 from hb 1 (by decide), UInt8.toNat_and]
  change (n.a.toNat &&& (2 ^ 2 - 1)) ≤ 3; rw [Nat.and_two_pow_sub_one_eq_mod _ 2]; omega

/-- `$C730: STY $01` (sole CFG preds `[$C723, $C72F]`, certified by `newCallerCerts_true`):
from `$C71B` gives `Y = 0`; from `$C726`/`$C72D` gives `Y ∈ {2, 6}`. All `∉ {0x3F, 0x40}`. -/
theorem writer_c730_01_enemyid_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hbranch : (n.pc = 0xC71B) ∨ (n.pc = 0xC726) ∨ (n.pc = 0xC72D)) :
    (n.pc = 0xC71B → (Bounds.tickN 1 n).y = 0) ∧
    (n.pc = 0xC726 → (Bounds.tickN 1 n).y = 6) ∧
    (n.pc = 0xC72D → (Bounds.tickN 1 n).y = 2) ∧
    (∀ m : Nes, LocalClean m → m.pc = 0xC730 → m.ram.size = 2048 →
      (m.y = 0 ∨ m.y = 2 ∨ m.y = 6) →
      let m' := Bounds.tickN 1 m
      m'.pc = 0xC732 ∧ m'.ram.get! 0x01 ≠ 0x3F ∧ m'.ram.get! 0x01 ≠ 0x40 ∧ m'.ram.size = 2048 ∧ LocalClean m') := by
  let _ := hsz; let _ := hbranch
  have hb := fun i (hi : i < 23) => ModeStep.romByteAt_of_slice rs_C71B i hi
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun m hcm hpm hszm hy => ?_⟩
  · obtain ⟨_, _, _, y1, _, _, _⟩ := ModeStep.step_ldy_imm n hc (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; exact hb 0 (by decide))
    rw [tickN_succ, tickN_zero, y1, h]; exact hb 1 (by decide)
  · obtain ⟨_, _, _, y1, _, _, _⟩ := ModeStep.step_ldy_imm n hc (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; exact hb 11 (by decide))
    rw [tickN_succ, tickN_zero, y1, h]; exact hb 12 (by decide)
  · obtain ⟨_, _, _, y1, _, _, _⟩ := ModeStep.step_ldy_imm n hc (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; exact hb 18 (by decide))
    rw [tickN_succ, tickN_zero, y1, h]; exact hb 19 (by decide)
  · obtain ⟨p1, _, _, _, _, _, r1, c1⟩ := ModeStep.step_sty_zpw m hcm (by rw [hpm]; decide) (by rw [hpm]; decide) (by rw [hpm]; exact hb 21 (by decide))
    have hv : (cpuTick.run m).2.ram.get! 0x01 = m.y := by
      rw [r1, hpm, show romByteAt (0xC730 + 1) = 0x01 from hb 22 (by decide)]
      exact ModeStep.ram_get!_set!_eq _ hszm 1 m.y (by omega)
    rw [tickN_succ, tickN_zero]
    exact ⟨by rw [p1, hpm]; decide, by rw [hv]; rcases hy with hy | hy | hy <;> (rw [hy]; decide),
      by rw [hv]; rcases hy with hy | hy | hy <;> (rw [hy]; decide), by rw [r1, ByteArray.size_set!, hszm], c1⟩

private theorem firebar_ce8f_cert :
    ((List.range 256).all fun i =>
      let a := i.toUInt8 &&& 0x0F
      if a < 9 then decide (a.toNat ≤ 8)
      else decide (((a ^^^ 0x0F) + 1).toNat ≤ 8)) = true := by
  native_decide

private theorem firebar_cmp9_carry (p a : UInt8) :
    (cmpP p a 9 &&& Flag.C != 0) = decide (a >= 9) := by
  have h : ((List.range 256).all fun i =>
    (List.range 256).all fun j =>
      ((cmpP i.toUInt8 j.toUInt8 9 &&& Flag.C != 0) == decide (j.toUInt8 >= 9))) = true := by native_decide
  have h1 := List.all_eq_true.mp h p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  have h2 := List.all_eq_true.mp h1 a.toNat (List.mem_range.mpr a.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8, ModeStep.toNat_toUInt8] at h2
  exact beq_iff_eq.mp h2

/-- `$CE8F→$CE9C`: `AND #$0F; CMP #$09; BCC; EOR #$0F; CLC; ADC #$01; STA $01`
unconditionally sets `ram[0x01] ≤ 8` (`∉ {0x3F, 0x40}`) for **all** `A, P`. -/
theorem writer_ce9a_01_firebar_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xCE8F)
    (hsz : n.ram.size = 2048) :
    ∃ k, (k = 4 ∨ k = 7) ∧
      let m := Bounds.tickN k n
      m.pc = 0xCE9C ∧ (m.ram.get! 0x01).toNat ≤ 8 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hb := fun i (hi : i < 13) => ModeStep.romByteAt_of_slice rs_CE8F i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_and_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xCE91 := by rw [p1, hpc]; decide
  have ha1 : n1.a = n.a &&& 0x0F := by rw [a1, hpc]; exact congrArg (n.a &&& ·) (hb 1 (by decide))
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, pp2, _, r2, c2⟩ :=
    ModeStep.step_cmp_imm n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
  rw [hn2] at p2 a2 pp2 r2 c2; have p2' : n2.pc = 0xCE93 := by rw [p2, p1']; decide
  have hop3 : opTable[(romByteAt n2.pc).toNat]! = (.BCC, .rel) := by
    rw [p2', show romByteAt 0xCE93 = 0x90 from hb 4 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  obtain ⟨p3, a3, _, _, _, _, r3, c3⟩ :=
    ModeStep.step_branch n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) .BCC rfl hop3
  rw [hn3] at p3 a3 r3 c3
  have hfc := List.all_eq_true.mp firebar_ce8f_cert n.a.toNat (List.mem_range.mpr n.a.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8] at hfc
  have hsz3 : n3.ram.size = 2048 := by rw [r3, r2, r1, hsz]
  have hcc : (n2.p &&& Flag.C != 0) = decide (n1.a >= 9) := by
    rw [pp2, p1', show romByteAt (0xCE91 + 1) = 0x09 from hb 3 (by decide)]
    exact firebar_cmp9_carry n1.p n1.a
  by_cases hlt9 : n1.a < 9
  · have hbc : BranchCond .BCC n2.p = true := by
      have hf9 : decide (n1.a >= 9) = false := decide_eq_false (fun hge =>
        have h1 := UInt8.lt_iff_toNat_lt.mp hlt9
        have h2 := UInt8.le_iff_toNat_le.mp hge
        by omega)
      change (!(n2.p &&& Flag.C != 0)) = true
      rw [hcc, hf9]; rfl
    have p3' : n3.pc = 0xCE9A := by
      rw [hbc, p2', show romByteAt (0xCE93 + 1) = 0x05 from hb 5 (by decide)] at p3; exact p3.trans (by decide)
    obtain ⟨p4, _, _, _, _, _, r4, c4⟩ :=
      ModeStep.step_sta_zpw n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 11 (by decide))
    refine ⟨4, Or.inl rfl, ?_⟩
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, tickN_zero]
    refine ⟨by rw [p4, p3']; decide, ?_, by rw [r4, ByteArray.size_set!, hsz3], c4⟩
    rw [r4, p3', show romByteAt (0xCE9A + 1) = 0x01 from hb 12 (by decide)]
    change ((n3.ram.set! 1 n3.a).get! 1).toNat ≤ 8
    rw [ModeStep.ram_get!_set!_eq _ hsz3 1 n3.a (by omega), a3, a2]
    have := UInt8.lt_iff_toNat_lt.mp hlt9; change n1.a.toNat < 9 at this; omega
  · have hge9 : n1.a >= 9 := UInt8.le_iff_toNat_le.mpr (by
      exact Nat.le_of_not_lt fun hlt => hlt9 (UInt8.lt_iff_toNat_lt.mpr hlt))
    have hbc : BranchCond .BCC n2.p = false := by
      change (!(n2.p &&& Flag.C != 0)) = false
      rw [hcc, decide_eq_true hge9]; rfl
    have p3' : n3.pc = 0xCE95 := by
      rw [hbc, p2'] at p3; simp only [Bool.false_eq_true, ↓reduceIte] at p3; exact p3.trans (by decide)
    obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
    obtain ⟨p4, a4, _, _, r4, c4⟩ :=
      step_eor_imm_s n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 6 (by decide))
    rw [hn4] at p4 a4 r4 c4; have p4' : n4.pc = 0xCE97 := by rw [p4, p3']; decide
    obtain ⟨n5, hn5⟩ : ∃ x, (cpuTick.run n4).2 = x := ⟨_, rfl⟩
    obtain ⟨p5, a5, _, _, pp5, _, r5, c5⟩ :=
      ModeStep.step_clc n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hb 8 (by decide))
    rw [hn5] at p5 a5 pp5 r5 c5; have p5' : n5.pc = 0xCE98 := by rw [p5, p4']; decide
    obtain ⟨n6, hn6⟩ : ∃ x, (cpuTick.run n5).2 = x := ⟨_, rfl⟩
    obtain ⟨p6, a6, _, _, r6, c6⟩ :=
      step_adc_imm_s n5 c5 (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; exact hb 9 (by decide))
    rw [hn6] at p6 a6 r6 c6; have p6' : n6.pc = 0xCE9A := by rw [p6, p5']; decide
    obtain ⟨p7, _, _, _, _, _, r7, c7⟩ :=
      ModeStep.step_sta_zpw n6 c6 (by rw [p6']; decide) (by rw [p6']; decide) (by rw [p6']; exact hb 11 (by decide))
    have hcf : (n5.p &&& Flag.C != 0) = false := by
      have hclc : ((List.range 256).all fun i => (setFlag i.toUInt8 Flag.C false &&& Flag.C == 0)) = true := by
        native_decide
      have hh := List.all_eq_true.mp hclc n4.p.toNat (List.mem_range.mpr n4.p.toBitVec.isLt)
      rw [ModeStep.toNat_toUInt8] at hh
      rw [pp5, beq_iff_eq.mp hh]; decide
    have ha6_eq : n6.a = (n1.a ^^^ 0x0F) + 1 := by
      rw [a6, p5', show romByteAt (0xCE98 + 1) = 0x01 from hb 10 (by decide), hcf, a5, a4, p3',
          show romByteAt (0xCE95 + 1) = 0x0F from hb 7 (by decide), a3, a2]
      dsimp [adcF]; simp only [UInt16.add_zero]
      apply UInt8.toNat.inj
      rw [UInt16.toNat_toUInt8, UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16, UInt8.toNat_add]
      have := (n1.a ^^^ 0x0F).toNat_lt; change ((n1.a ^^^ 0x0F).toNat + 1) % 65536 % 256 = ((n1.a ^^^ 0x0F).toNat + 1) % 256; omega
    have hsz6 : n6.ram.size = 2048 := by rw [r6, r5, r4, hsz3]
    refine ⟨7, Or.inr rfl, ?_⟩
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5, tickN_succ, hn6, tickN_succ, tickN_zero]
    refine ⟨by rw [p7, p6']; decide, ?_, by rw [r7, ByteArray.size_set!, hsz6], c7⟩
    rw [r7, p6', show romByteAt (0xCE9A + 1) = 0x01 from hb 12 (by decide)]
    change ((n6.ram.set! 1 n6.a).get! 1).toNat ≤ 8
    rw [ModeStep.ram_get!_set!_eq _ hsz6 1 n6.a (by omega), ha6_eq]
    rw [ha1] at hlt9 ⊢
    rw [ite_eq_right hlt9] at hfc
    exact decide_eq_true_eq.mp hfc

private theorem nt_hi_bits_cert :
    ((List.range 256).all fun i =>
      let v1 := (i.toUInt8 &&& 0x03) ||| 0x20
      decide (0x20 ≤ v1.toNat && v1.toNat ≤ 0x23) &&
      decide (0x20 ≤ (v1 ||| 0x04).toNat && (v1 ||| 0x04).toNat ≤ 0x27)) = true := by
  native_decide

/-- `$D572→$D578` AND `$D572→$D582`: unconditionally set `ram[0x01] ∈ {0x20..0x23}` (at `$D576`)
and `ram[0x01] ∈ {0x20..0x27}` (at `$D580`), both `∉ {0x3F, 0x40}`. -/
theorem writer_d576_d580_01_nt_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD572)
    (hsz : n.ram.size = 2048) :
    let m1 := Bounds.tickN 3 n
    let m2 := Bounds.tickN 9 n
    m1.pc = 0xD578 ∧ 0x20 ≤ (m1.ram.get! 0x01).toNat ∧ (m1.ram.get! 0x01).toNat ≤ 0x23 ∧
    m2.pc = 0xD582 ∧ 0x20 ≤ (m2.ram.get! 0x01).toNat ∧ (m2.ram.get! 0x01).toNat ≤ 0x27 ∧
    m2.ram.size = 2048 ∧ LocalClean m2 := by
  have hb := fun i (hi : i < 17) => ModeStep.romByteAt_of_slice rs_D571 i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_and_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 1 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xD574 := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, r2, c2⟩ :=
    step_ora_imm_s n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 3 (by decide))
  rw [hn2] at p2 a2 r2 c2; have p2' : n2.pc = 0xD576 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  obtain ⟨p3, _, _, _, _, _, r3, c3⟩ :=
    ModeStep.step_sta_zpw n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hb 5 (by decide))
  rw [hn3] at p3 r3 c3; have p3' : n3.pc = 0xD578 := by rw [p3, p2']; decide
  have hsz2 : n2.ram.size = 2048 := by rw [r2, r1, hsz]
  have hsz3 : n3.ram.size = 2048 := by rw [r3, ByteArray.size_set!, hsz2]
  have hv1 : n3.ram.get! 0x01 = (n.a &&& 0x03) ||| 0x20 := by
    rw [r3, p2', show romByteAt (0xD576 + 1) = 0x01 from hb 6 (by decide), a2, p1',
        show romByteAt (0xD574 + 1) = 0x20 from hb 4 (by decide), a1, hpc,
        show romByteAt (0xD572 + 1) = 0x03 from hb 2 (by decide)]
    exact ModeStep.ram_get!_set!_eq _ hsz2 1 _ (by omega)
  have hnt := List.all_eq_true.mp nt_hi_bits_cert n.a.toNat (List.mem_range.mpr n.a.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8] at hnt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnt
  obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
  obtain ⟨p4, a4, _, _, _, _, r4, c4⟩ :=
    ModeStep.step_lda_zpr n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 7 (by decide))
  rw [hn4] at p4 a4 r4 c4; have p4' : n4.pc = 0xD57A := by rw [p4, p3']; decide
  obtain ⟨n5, hn5⟩ : ∃ x, (cpuTick.run n4).2 = x := ⟨_, rfl⟩
  obtain ⟨p5, a5, _, _, _, r5, c5⟩ :=
    ModeStep.step_and_imm n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hb 9 (by decide))
  rw [hn5] at p5 a5 r5 c5; have p5' : n5.pc = 0xD57C := by rw [p5, p4']; decide
  obtain ⟨n6, hn6⟩ : ∃ x, (cpuTick.run n5).2 = x := ⟨_, rfl⟩
  obtain ⟨p6, a6, _, _, _, r6, c6⟩ :=
    ModeStep.step_aal_acc n5 c5 (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; exact hb 11 (by decide))
  rw [hn6] at p6 a6 r6 c6; have p6' : n6.pc = 0xD57D := by rw [p6, p5']; decide
  obtain ⟨n7, hn7⟩ : ∃ x, (cpuTick.run n6).2 = x := ⟨_, rfl⟩
  obtain ⟨p7, a7, _, _, _, r7, c7⟩ :=
    ModeStep.step_aal_acc n6 c6 (by rw [p6']; decide) (by rw [p6']; decide) (by rw [p6']; exact hb 12 (by decide))
  rw [hn7] at p7 a7 r7 c7; have p7' : n7.pc = 0xD57E := by rw [p7, p6']; decide
  have hop8 : opTable[(romByteAt n7.pc).toNat]! = (.ORA, .zpr) := by
    rw [p7', show romByteAt 0xD57E = 0x05 from hb 13 (by decide)]
    exact extraOp_of_mem_s (by simp [extraOpsS])
  obtain ⟨o8, s80, hf8⟩ : ∃ o s, fetch.run n7 = (o, s) := ⟨_, _, rfl⟩
  have h8_1 := fetch_clean_s n7 c7.1 (by rw [p7']; decide) c7.2.1 c7.2.2.1; rw [hf8] at h8_1; dsimp only at h8_1
  obtain ⟨zp8, s82, hf82⟩ : ∃ z s, fetch.run s80 = (z, s) := ⟨_, _, rfl⟩
  have h8_2 := fetch_clean_s s80 h8_1.2.2.1 (by rw [h8_1.2.1, p7']; decide) h8_1.2.2.2.1 h8_1.2.2.2.2; rw [hf82] at h8_2; dsimp only at h8_2
  have hop8' : opTable[o8.toNat]! = (.ORA, .zpr) := by rw [h8_1.1]; exact hop8
  obtain ⟨hq8, heq8⟩ := cpuTick_nmiQuiet n7 c7.2.2.2 (by rw [hf8]; dsimp only; rw [hop8']; intro hw; cases hw)
  have hst8 := heq8 c7.2.1; rw [hf8] at hst8; dsimp only at hst8; rw [hop8'] at hst8; dsimp only at hst8
  have hlt8 := ModeStep.u8_toUInt16_lt_2000 zp8
  have hs8_eq : ((addr .zpr).run s80).2 =
      { (busRead { s82 with ta := zp8.toUInt16 } zp8.toUInt16).1 with
        rm := (busRead { s82 with ta := zp8.toUInt16 } zp8.toUInt16).2 } := by
    change ((do let z ← fetch; setTa z.toUInt16; let a ← getTa; rdM a).run s80).2 = _
    rw [StateT.run_bind, bindId, hf82]
    exact rdM_run_eq_s { s82 with ta := zp8.toUInt16 } zp8.toUInt16
  rw [hs8_eq] at hst8
  obtain ⟨n8, hn8⟩ : ∃ x, (cpuTick.run n7).2 = x := ⟨_, rfl⟩
  have hram8_pre : s82.ram = n3.ram := by
    have rr2 := fetch_run_ram s80; rw [hf82] at rr2; have rr1 := fetch_run_ram n7; rw [hf8] at rr1
    exact rr2.trans (rr1.trans (r7.trans (r6.trans (r5.trans r4))))
  have ha8_pre : s82.a = n7.a := by
    have aa2 := fetch_run_a s80; rw [hf82] at aa2; have aa1 := fetch_run_a n7; rw [hf8] at aa1; exact aa2.trans aa1
  have p8' : n8.pc = 0xD580 := by
    rw [← hn8, hst8]; change (busRead { s82 with ta := zp8.toUInt16 } zp8.toUInt16).1.pc = _
    rw [busRead_pc, h8_2.2.1, h8_1.2.1, p7']; decide
  have r8' : n8.ram = n3.ram := by
    rw [← hn8, hst8]; change (busRead { s82 with ta := zp8.toUInt16 } zp8.toUInt16).1.ram = _
    rw [busRead_ram, hram8_pre]
  have c8 : LocalClean n8 := ⟨by rw [← hn8, cpuTick_prg, c7.1],
    by rw [← hn8, hst8]; change (busRead { s82 with ta := zp8.toUInt16 } zp8.toUInt16).1.frozen = false
       exact (busRead_frozen_ne_s { s82 with ta := zp8.toUInt16 } h8_2.2.2.2.2 zp8.toUInt16 (ModeStep.ne_4015_of_lt_2000 hlt8)).trans h8_2.2.2.2.1,
    by rw [← hn8, hst8]; exact busRead_dmaPending_pres_s { s82 with ta := zp8.toUInt16 } h8_2.2.2.2.2 zp8.toUInt16, by rw [← hn8]; exact hq8⟩
  have ha8_val : n8.a = n7.a ||| n3.ram.get! 0x01 := by
    rw [← hn8, hst8]
    change (busRead { s82 with ta := zp8.toUInt16 } zp8.toUInt16).1.a |||
      (busRead { s82 with ta := zp8.toUInt16 } zp8.toUInt16).2 = _
    rw [busRead_a, ha8_pre, busRead_ram_val _ _ hlt8, ModeStep.u8_toUInt16_and_7FF, hram8_pre, h8_2.1, h8_1.2.1, p7',
        show romByteAt (0xD57E + 1) = 0x01 from hb 14 (by decide)]; rfl
  obtain ⟨p9, _, _, _, _, _, r9, c9⟩ :=
    ModeStep.step_sta_zpw n8 c8 (by rw [p8']; decide) (by rw [p8']; decide) (by rw [p8']; exact hb 15 (by decide))
  have htk3 : Bounds.tickN 3 n = n3 := by rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_zero]
  have htk9 : Bounds.tickN 9 n = (cpuTick.run n8).2 := by
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4,
        tickN_succ, hn5, tickN_succ, hn6, tickN_succ, hn7, tickN_succ, hn8, tickN_succ, tickN_zero]
  rw [htk3, htk9]
  have hbound2 : 0x20 ≤ n8.a.toNat ∧ n8.a.toNat ≤ 0x27 := by
    have h7_bits : n7.a = 0 ∨ n7.a = 4 := by
      rw [a7, a6, a5, p4', show romByteAt (0xD57A + 1) = 0x01 from hb 10 (by decide)]
      have h01 : n4.a &&& 1 = 0 ∨ n4.a &&& 1 = 1 := by
        have hc01 : ((List.range 256).all fun i => (i.toUInt8 &&& 1 == 0) || (i.toUInt8 &&& 1 == 1)) = true := by
          native_decide
        have hh := List.all_eq_true.mp hc01 n4.a.toNat (List.mem_range.mpr n4.a.toBitVec.isLt)
        rw [ModeStep.toNat_toUInt8] at hh
        simpa [Bool.or_eq_true, beq_iff_eq] using hh
      rcases h01 with h0 | h1
      · rw [h0]; left; decide
      · rw [h1]; right; decide
    rw [ha8_val, hv1]
    rcases h7_bits with h0 | h4
    · rw [h0, UInt8.zero_or]; exact ⟨hnt.1.1, by omega⟩
    · rw [h4, UInt8.or_comm]; exact hnt.2
  have hsz8 : n8.ram.size = 2048 := by rw [r8', hsz3]
  have hv2 : (cpuTick.run n8).2.ram.get! 0x01 = n8.a := by
    rw [r9, p8', show romByteAt (0xD580 + 1) = 0x01 from hb 16 (by decide)]
    exact ModeStep.ram_get!_set!_eq _ hsz8 1 n8.a (by omega)
  exact ⟨p3', by rw [hv1]; exact hnt.1.1, by rw [hv1]; exact hnt.1.2,
    by rw [p9, p8']; decide, by rw [hv2]; exact hbound2.1, by rw [hv2]; exact hbound2.2,
    by rw [r9, ByteArray.size_set!, hsz8], c9⟩

/-- `$88CB→$88D2` & `$893C→$88D2` (`DrawMTLoop`, sole CFG preds `[$88CF, $8941]`):
entry sets `X = 0`, backedge checks `X < 0x0D` (`≤ 12`). Both guarantee `ram[0x01] ≤ 12` (`∉ {0x3F, 0x40}`). -/
theorem writer_88d0_01_drawmt_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (he : n.pc = 0x88CB ∨ (n.pc = 0x893C ∧ (n.ram.get! 0x01).toNat < 12)) :
    (n.pc = 0x88CB →
      let m := Bounds.tickN 4 n
      m.pc = 0x88D2 ∧ (m.ram.get! 0x01).toNat = 0 ∧ m.ram.size = 2048 ∧ LocalClean m) ∧
    (n.pc = 0x893C → (n.ram.get! 0x01).toNat < 12 →
      let m := Bounds.tickN 5 n
      m.pc = 0x88D2 ∧ (m.ram.get! 0x01).toNat ≤ 12 ∧ m.ram.size = 2048 ∧ LocalClean m) := by
  let _ := he
  have hbE := fun i (hi : i < 7) => ModeStep.romByteAt_of_slice rs_88CB i hi
  have hbB := fun i (hi : i < 7) => ModeStep.romByteAt_of_slice rs_893C i hi
  refine ⟨fun h => ?_, fun h hlt12 => ?_⟩
  · obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, _, r1, c1⟩ := ModeStep.step_lda_imm n hc (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; exact hbE 0 (by decide))
    rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x88CD := by rw [p1, h]; decide
    obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
    obtain ⟨p2, a2, _, _, _, _, r2, c2⟩ := ModeStep.step_sta_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hbE 2 (by decide))
    rw [hn2] at p2 a2 r2 c2; have p2' : n2.pc = 0x88CF := by rw [p2, p1']; decide
    obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
    obtain ⟨p3, _, x3, _, _, r3, c3⟩ := ModeStep.step_tax n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hbE 4 (by decide))
    rw [hn3] at p3 x3 r3 c3; have p3' : n3.pc = 0x88D0 := by rw [p3, p2']; decide
    obtain ⟨p4, _, _, _, _, _, r4, c4⟩ := ModeStep.step_stx_zpw n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hbE 5 (by decide))
    have hsz3 : n3.ram.size = 2048 := by rw [r3, r2, ByteArray.size_set!, r1, hsz]
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, tickN_zero]
    refine ⟨by rw [p4, p3']; decide, ?_, by rw [r4, ByteArray.size_set!, hsz3], c4⟩
    rw [r4, p3', show romByteAt (0x88D0 + 1) = 0x01 from hbE 6 (by decide)]
    change ((n3.ram.set! 1 n3.x).get! 1).toNat = 0
    rw [ModeStep.ram_get!_set!_eq _ hsz3 1 n3.x (by omega), x3, a2, a1, h,
        show romByteAt (0x88CB + 1) = 0x00 from hbE 1 (by decide)]; rfl
  · obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
    obtain ⟨p1, _, x1, _, r1, c1⟩ := step_ldx_zpr_s n hc (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; exact hbB 0 (by decide))
    rw [hn1] at p1 x1 r1 c1; have p1' : n1.pc = 0x893E := by rw [p1, h]; decide
    have hx1 : n1.x = n.ram.get! 0x01 := by rw [x1, h, show romByteAt (0x893C + 1) = 0x01 from hbB 1 (by decide)]; rfl
    obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
    obtain ⟨p2, _, x2, _, r2, c2⟩ := step_inx_s n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hbB 2 (by decide))
    rw [hn2] at p2 x2 r2 c2; have p2' : n2.pc = 0x893F := by rw [p2, p1']; decide
    have hx2_n : n2.x.toNat = (n.ram.get! 0x01).toNat + 1 := by
      rw [x2, hx1, UInt8.toNat_add]; change ((n.ram.get! 0x01).toNat + 1) % 256 = _; omega
    obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
    obtain ⟨p3, _, x3, _, pp3, r3, c3⟩ := step_cpx_imm_s n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hbB 3 (by decide))
    rw [hn3] at p3 x3 pp3 r3 c3; have p3' : n3.pc = 0x8941 := by rw [p3, p2']; decide
    have hbc : BranchCond .BCC n3.p = true := by
      dsimp [BranchCond]; rw [pp3, p2', show romByteAt (0x893F + 1) = 0x0D from hbB 4 (by decide)]
      have hcf : ((cmpP n2.p n2.x 0x0D) &&& Flag.C != 0) = decide (n2.x >= 0x0D) := by
        have hc' : ((List.range 256).all fun i => (List.range 256).all fun j =>
          ((cmpP i.toUInt8 j.toUInt8 0x0D &&& Flag.C != 0) == decide (j.toUInt8 >= 0x0D))) = true := by native_decide
        have h1 := List.all_eq_true.mp hc' n2.p.toNat (List.mem_range.mpr n2.p.toBitVec.isLt)
        have h2 := List.all_eq_true.mp h1 n2.x.toNat (List.mem_range.mpr n2.x.toBitVec.isLt)
        rw [ModeStep.toNat_toUInt8, ModeStep.toNat_toUInt8] at h2; exact beq_iff_eq.mp h2
      rw [hcf]
      have : decide (n2.x >= 0x0D) = false := decide_eq_false (by intro hge; have := UInt8.le_iff_toNat_le.mp hge; change 13 ≤ n2.x.toNat at this; omega)
      rw [this]; rfl
    have hop4 : opTable[(romByteAt n3.pc).toNat]! = (.BCC, .rel) := by
      rw [p3', show romByteAt 0x8941 = 0x90 from hbB 5 (by decide)]
      exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
    obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
    obtain ⟨p4, _, x4, _, _, _, r4, c4⟩ :=
      ModeStep.step_branch n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide) .BCC rfl hop4
    rw [hn4] at p4 x4 r4 c4
    have p4' : n4.pc = 0x88D0 := by
      rw [hbc, p3', show romByteAt (0x8941 + 1) = 0x8D from hbB 6 (by decide)] at p4; exact p4.trans (by decide)
    obtain ⟨p5, _, _, _, _, _, r5, c5⟩ :=
      ModeStep.step_stx_zpw n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hbE 5 (by decide))
    have hsz4 : n4.ram.size = 2048 := by rw [r4, r3, r2, r1, hsz]
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, tickN_zero]
    refine ⟨by rw [p5, p4']; decide, ?_, by rw [r5, ByteArray.size_set!, hsz4], c5⟩
    rw [r5, p4', show romByteAt (0x88D0 + 1) = 0x01 from hbE 6 (by decide)]
    change ((n4.ram.set! 1 n4.x).get! 1).toNat ≤ 12
    rw [ModeStep.ram_get!_set!_eq _ hsz4 1 n4.x (by omega), x4, x3]; omega

/-- Clean split proof for `GetLrgObjAttrib` tail (`$9BC7→$9BCA`: `Y ≤ 0x0F`) and
`$9809: STY $07` (sole CFG pred `$9806: JSR $9BBB` certified by `newCallerCerts_true`). -/
theorem writer_9809_07_castle_split_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x9BC7)
    (m : Nes) (hcm : LocalClean m) (hpm : m.pc = 0x9809) (hszm : m.ram.size = 2048) :
    (Bounds.tickN 2 n).pc = 0x9BCA ∧ (Bounds.tickN 2 n).y.toNat ≤ 0x0F ∧
    (m.y.toNat ≤ 0x0F →
      let m' := Bounds.tickN 1 m
      m'.pc = 0x980B ∧ (m'.ram.get! 0x07).toNat ≤ 0x0F ∧ m'.ram.size = 2048 ∧ LocalClean m') := by
  have hslT := rs_9BC5
  have hslC := rs_9806
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_and_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hslT 2 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x9BC9 := by rw [p1, hpc]; decide
  obtain ⟨p2, _, _, y2, _, r2, c2⟩ :=
    ModeStep.step_tay n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hslT 4 (by decide))
  have hy2 : (cpuTick.run n1).2.y.toNat ≤ 0x0F := by
    rw [y2, a1, hpc, show romByteAt (0x9BC7 + 1) = 0x0F from ModeStep.romByteAt_of_slice hslT 3 (by decide),
        UInt8.toNat_and]
    change (n.a.toNat &&& (2 ^ 4 - 1)) ≤ 0x0F; rw [Nat.and_two_pow_sub_one_eq_mod _ 4]; omega
  rw [tickN_succ, hn1, tickN_succ, tickN_zero]
  refine ⟨by rw [p2, p1']; decide, hy2, fun hy => ?_⟩
  obtain ⟨p3, _, _, _, _, _, r3, c3⟩ :=
    ModeStep.step_sty_zpw m hcm (by rw [hpm]; decide) (by rw [hpm]; decide)
      (by rw [hpm]; exact ModeStep.romByteAt_of_slice hslC 3 (by decide))
  rw [tickN_succ, tickN_zero]
  refine ⟨by rw [p3, hpm]; decide, ?_, by rw [r3, ByteArray.size_set!, hszm], c3⟩
  rw [r3, hpm, show romByteAt (0x9809 + 1) = 0x07 from ModeStep.romByteAt_of_slice hslC 4 (by decide)]
  change ((m.ram.set! 7 m.y).get! 7).toNat ≤ 0x0F
  rw [ModeStep.ram_get!_set!_eq _ hszm 7 m.y (by omega)]; exact hy

/-- `$BFE2→$BFEB` (`AlterYP`): `LDY #$00; LDA $9F,X; BPL; DEY; STY $07` unconditionally
sets `ram[0x07] ∈ {0x00, 0xFF}` (`∉ {0x3F, 0x40}`). -/
theorem writer_bfe9_07_alteryp_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xBFE2)
    (hsz : n.ram.size = 2048) :
    ∃ k, (k = 4 ∨ k = 5) ∧
      let m := Bounds.tickN k n
      m.pc = 0xBFEB ∧ (m.ram.get! 0x07 = 0x00 ∨ m.ram.get! 0x07 = 0xFF) ∧
      m.ram.size = 2048 ∧ LocalClean m := by
  have hb := fun i (hi : i < 9) => ModeStep.romByteAt_of_slice rs_BFE2 i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, _, _, y1, _, r1, c1⟩ :=
    ModeStep.step_ldy_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 y1 r1 c1; have p1' : n1.pc = 0xBFE4 := by rw [p1, hpc]; decide
  have hy1 : n1.y = 0 := by rw [y1, hpc]; exact hb 1 (by decide)
  -- Step 2: LDA $9F,X (`0xB5`, `.zxr`)
  obtain ⟨o2, s20, hf2⟩ : ∃ o s, fetch.run n1 = (o, s) := ⟨_, _, rfl⟩
  have h2_1 := fetch_clean_s n1 c1.1 (by rw [p1']; decide) c1.2.1 c1.2.2.1; rw [hf2] at h2_1; dsimp only at h2_1
  obtain ⟨zp2, s22, hf22⟩ : ∃ z s, fetch.run s20 = (z, s) := ⟨_, _, rfl⟩
  have h2_2 := fetch_clean_s s20 h2_1.2.2.1 (by rw [h2_1.2.1, p1']; decide) h2_1.2.2.2.1 h2_1.2.2.2.2; rw [hf22] at h2_2; dsimp only at h2_2
  have hop2 : opTable[o2.toNat]! = (.LDA, .zxr) := by
    rw [h2_1.1, p1', show romByteAt 0xBFE4 = 0xB5 from hb 2 (by decide)]; exact extraOp_of_mem_s (by simp [extraOpsS])
  obtain ⟨hq2, heq2⟩ := cpuTick_nmiQuiet n1 c1.2.2.2 (by rw [hf2]; dsimp only; rw [hop2]; intro hw; cases hw)
  have hst2 := heq2 c1.2.1; rw [hf2] at hst2; dsimp only at hst2; rw [hop2] at hst2; dsimp only at hst2
  let addr2 : UInt16 := (zp2 + s22.x).toUInt16
  let s23 : Nes := { (busRead s22 zp2.toUInt16).1 with rm := (busRead s22 zp2.toUInt16).2 }
  have hlt2z := ModeStep.u8_toUInt16_lt_2000 zp2
  have hlt2 := ModeStep.u8_toUInt16_lt_2000 (zp2 + s22.x)
  have hs2_eq : ((addr .zxr).run s20).2 =
      { (busRead { s23 with ta := addr2 } addr2).1 with
        rm := (busRead { s23 with ta := addr2 } addr2).2 } := by
    have hx_eq : s20.x = s22.x := by have hx := fetch_run_x s20; rw [hf22] at hx; exact hx.symm
    have hmzi : ((mZi s22.x).run s20).2 = { s23 with ta := addr2 } := by
      rw [mZi, StateT.run_bind, bindId, hf22, StateT.run_bind, bindId, rdM_run_eq_s]
      rfl
    have hstep1 : ((addr .zxr).run s20).2 =
        ((rdM ((mZi s22.x).run s20).2.ta).run ((mZi s22.x).run s20).2).2 := by
      change ((do let s ← get; mZi s.x; let a ← getTa; rdM a).run s20).2 = _
      rw [StateT.run_bind, StateT.run_get, bindId, pureId, hx_eq, StateT.run_bind, bindId]; rfl
    rw [hstep1, hmzi]; exact rdM_run_eq_s { s23 with ta := addr2 } addr2
  rw [hs2_eq] at hst2
  have hs23_fz : s23.frozen = false :=
    (busRead_frozen_ne_s s22 h2_2.2.2.2.2 zp2.toUInt16 (ModeStep.ne_4015_of_lt_2000 hlt2z)).trans h2_2.2.2.2.1
  have hs23_dp : s23.dmaPending = false := busRead_dmaPending_pres_s s22 h2_2.2.2.2.2 zp2.toUInt16
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  have p2' : n2.pc = 0xBFE6 := by
    rw [← hn2, hst2]; change (busRead { s23 with ta := addr2 } addr2).1.pc = _
    rw [busRead_pc]; change s23.pc = _; change (busRead s22 zp2.toUInt16).1.pc = _
    rw [busRead_pc, h2_2.2.1, h2_1.2.1, p1']; decide
  have hy2 : n2.y = 0 := by
    rw [← hn2, hst2]; change (busRead { s23 with ta := addr2 } addr2).1.y = _
    rw [busRead_y]; change s23.y = _; change (busRead s22 zp2.toUInt16).1.y = _; rw [busRead_y]
    have yy2 := fetch_run_y s20; rw [hf22] at yy2; have yy1 := fetch_run_y n1; rw [hf2] at yy1
    exact yy2.trans (yy1.trans hy1)
  have r2_eq : n2.ram = n.ram := by
    rw [← hn2, hst2]; change (busRead { s23 with ta := addr2 } addr2).1.ram = _
    rw [busRead_ram]; change s23.ram = _; change (busRead s22 zp2.toUInt16).1.ram = _; rw [busRead_ram]
    have rr2 := fetch_run_ram s20; rw [hf22] at rr2; have rr1 := fetch_run_ram n1; rw [hf2] at rr1
    exact rr2.trans (rr1.trans r1)
  have c2 : LocalClean n2 := ⟨by rw [← hn2, cpuTick_prg, c1.1],
    by rw [← hn2, hst2]; change (busRead { s23 with ta := addr2 } addr2).1.frozen = false
       exact (busRead_frozen_ne_s { s23 with ta := addr2 } hs23_dp addr2 (ModeStep.ne_4015_of_lt_2000 hlt2)).trans hs23_fz,
    by rw [← hn2, hst2]; exact busRead_dmaPending_pres_s { s23 with ta := addr2 } hs23_dp addr2, by rw [← hn2]; exact hq2⟩
  -- Step 3: BPL +1 (`$BFE6` → `$BFE9` or `$BFE8`)
  have hop3 : opTable[(romByteAt n2.pc).toNat]! = (.BPL, .rel) := by
    rw [p2', show romByteAt 0xBFE6 = 0x10 from hb 4 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  obtain ⟨p3, _, _, y3, _, _, r3, c3⟩ :=
    ModeStep.step_branch n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) .BPL rfl hop3
  rw [hn3] at p3 y3 r3 c3
  cases hbpl : BranchCond .BPL n2.p
  · rw [hbpl, p2'] at p3; simp only [Bool.false_eq_true, ↓reduceIte] at p3
    have p3' : n3.pc = 0xBFE8 := p3.trans (by decide)
    obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
    obtain ⟨p4, _, _, y4, r4, c4⟩ :=
      step_dey_s n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 6 (by decide))
    rw [hn4] at p4 y4 r4 c4; have p4' : n4.pc = 0xBFE9 := by rw [p4, p3']; decide
    obtain ⟨p5, _, _, _, _, _, r5, c5⟩ :=
      ModeStep.step_sty_zpw n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hb 7 (by decide))
    have hsz4 : n4.ram.size = 2048 := by rw [r4, r3, r2_eq, hsz]
    refine ⟨5, Or.inr rfl, ?_⟩
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, tickN_zero]
    refine ⟨by rw [p5, p4']; decide, Or.inr ?_, by rw [r5, ByteArray.size_set!, hsz4], c5⟩
    rw [r5, p4', show romByteAt (0xBFE9 + 1) = 0x07 from hb 8 (by decide)]
    change ((n4.ram.set! 7 n4.y).get! 7) = 0xFF
    rw [ModeStep.ram_get!_set!_eq _ hsz4 7 n4.y (by omega), y4, y3, hy2]; decide
  · rw [hbpl, p2', show romByteAt (0xBFE6 + 1) = 0x01 from hb 5 (by decide)] at p3
    have p3' : n3.pc = 0xBFE9 := p3.trans (by decide)
    obtain ⟨p4, _, _, _, _, _, r4, c4⟩ :=
      ModeStep.step_sty_zpw n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 7 (by decide))
    have hsz3 : n3.ram.size = 2048 := by rw [r3, r2_eq, hsz]
    refine ⟨4, Or.inl rfl, ?_⟩
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, tickN_zero]
    refine ⟨by rw [p4, p3']; decide, Or.inl ?_, by rw [r4, ByteArray.size_set!, hsz3], c4⟩
    rw [r4, p3', show romByteAt (0xBFE9 + 1) = 0x07 from hb 8 (by decide)]
    change ((n3.ram.set! 7 n3.y).get! 7) = 0x00
    rw [ModeStep.ram_get!_set!_eq _ hsz3 7 n3.y (by omega), y3, hy2]

/-- `$EF48` & `$EF6D..$EF77` → `$EFBE` (`RenderPlayerSub: STA $07`, sole CFG preds `[$EF4A, $EF77]`
certified by `newCallerCerts_true`): unconditionally arrives with `A ∈ {3, 4}` (`∉ {0x3F, 0x40}`). -/
theorem writer_efbe_07_renderplayer_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048) :
    (n.pc = 0xEF48 →
      let m := Bounds.tickN 3 n
      m.pc = 0xEFC0 ∧ m.ram.get! 0x07 = 4 ∧ m.ram.size = 2048 ∧ LocalClean m) ∧
    (n.pc = 0xEF76 → (n.y = 3 ∨ n.y = 4) →
      let m := Bounds.tickN 3 n
      m.pc = 0xEFC0 ∧ (m.ram.get! 0x07 = 3 ∨ m.ram.get! 0x07 = 4) ∧ m.ram.size = 2048 ∧ LocalClean m) ∧
    (n.pc = 0xEFBE → (n.a = 3 ∨ n.a = 4) →
      let m := Bounds.tickN 1 n
      m.pc = 0xEFC0 ∧ m.ram.get! 0x07 ≠ 0x3F ∧ m.ram.get! 0x07 ≠ 0x40 ∧ m.ram.size = 2048 ∧ LocalClean m) := by
  have hslA := rs_EF48; have hwA := rw_EF4B; have hslB := rs_EF6D; have hwB := rw_EF78; have hslS := rs_EFBE
  refine ⟨fun h => ?_, fun h hy => ?_, fun h ha => ?_⟩
  · obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
      ModeStep.step_lda_imm n hc (by rw [h]; decide) (by rw [h]; decide)
        (by rw [h]; exact ModeStep.romByteAt_of_slice hslA 0 (by decide))
    rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xEF4A := by rw [p1, h]; decide
    have ha1 : n1.a = 4 := by rw [a1, h]; exact ModeStep.romByteAt_of_slice hslA 1 (by decide)
    obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
    obtain ⟨p2, a2, _, _, _, _, r2, c2⟩ :=
      ModeStep.step_jsr_abw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
        (by rw [p1']; decide) (by rw [p1']; decide)
        (by rw [p1']; exact ModeStep.romByteAt_of_slice hslA 2 (by decide))
    rw [hn2] at p2 a2 r2 c2
    have p2' : n2.pc = 0xEFBE := by rw [p2, p1', show (0xEF4A : UInt16) + 1 = 0xEF4B by decide, hwA]
    obtain ⟨p3, _, _, _, _, _, r3, c3⟩ :=
      ModeStep.step_sta_zpw n2 c2 (by rw [p2']; decide) (by rw [p2']; decide)
        (by rw [p2']; exact ModeStep.romByteAt_of_slice hslS 0 (by decide))
    have hsz2 : n2.ram.size = 2048 := by rw [r2, ByteArray.size_set!, ByteArray.size_set!, r1, hsz]
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, tickN_zero]
    refine ⟨by rw [p3, p2']; decide, ?_, by rw [r3, ByteArray.size_set!, hsz2], c3⟩
    rw [r3, p2', show romByteAt (0xEFBE + 1) = 0x07 from ModeStep.romByteAt_of_slice hslS 1 (by decide), a2, ha1]
    exact ModeStep.ram_get!_set!_eq _ hsz2 7 4 (by omega)
  · obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, r1, c1⟩ :=
      step_tya_s n hc (by rw [h]; decide) (by rw [h]; decide)
        (by rw [h]; exact ModeStep.romByteAt_of_slice hslB 9 (by decide))
    rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xEF77 := by rw [p1, h]; decide
    obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
    obtain ⟨p2, a2, _, _, _, _, r2, c2⟩ :=
      ModeStep.step_jsr_abw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
        (by rw [p1']; decide) (by rw [p1']; decide)
        (by rw [p1']; exact ModeStep.romByteAt_of_slice hslB 10 (by decide))
    rw [hn2] at p2 a2 r2 c2
    have p2' : n2.pc = 0xEFBE := by rw [p2, p1', show (0xEF77 : UInt16) + 1 = 0xEF78 by decide, hwB]
    obtain ⟨p3, _, _, _, _, _, r3, c3⟩ :=
      ModeStep.step_sta_zpw n2 c2 (by rw [p2']; decide) (by rw [p2']; decide)
        (by rw [p2']; exact ModeStep.romByteAt_of_slice hslS 0 (by decide))
    have hsz2 : n2.ram.size = 2048 := by rw [r2, ByteArray.size_set!, ByteArray.size_set!, r1, hsz]
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, tickN_zero]
    refine ⟨by rw [p3, p2']; decide, ?_, by rw [r3, ByteArray.size_set!, hsz2], c3⟩
    rw [r3, p2', show romByteAt (0xEFBE + 1) = 0x07 from ModeStep.romByteAt_of_slice hslS 1 (by decide), a2, a1]
    change ((n2.ram.set! 7 n.y).get! 7 = 3 ∨ (n2.ram.set! 7 n.y).get! 7 = 4)
    rw [ModeStep.ram_get!_set!_eq _ hsz2 7 n.y (by omega)]; exact hy
  · obtain ⟨p1, _, _, _, _, _, r1, c1⟩ :=
      ModeStep.step_sta_zpw n hc (by rw [h]; decide) (by rw [h]; decide)
        (by rw [h]; exact ModeStep.romByteAt_of_slice hslS 0 (by decide))
    have hv : (cpuTick.run n).2.ram.get! 0x07 = n.a := by
      rw [r1, h, show romByteAt (0xEFBE + 1) = 0x07 from ModeStep.romByteAt_of_slice hslS 1 (by decide)]
      exact ModeStep.ram_get!_set!_eq _ hsz 7 n.a (by omega)
    rw [tickN_succ, tickN_zero]
    exact ⟨by rw [p1, h]; decide, by rw [hv]; rcases ha with ha | ha <;> (rw [ha]; decide),
      by rw [hv]; rcases ha with ha | ha <;> (rw [ha]; decide), by rw [r1, ByteArray.size_set!, hsz], c1⟩

/-- `$8E14: STA $07` inside `JumpEngine`: safe whenever `A ≥ 0x80` (certified for all 8 global
dispatch tables by `all8DispatchHiGe80_true`, and for all 10 checked dispatch tables in `DispatchGuards`). -/
theorem writer_8e14_07_jumpengine_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8E14)
    (hsz : n.ram.size = 2048) (hhi : 0x80 ≤ n.a.toNat) :
    let m := Bounds.tickN 1 n
    m.pc = 0x8E16 ∧ m.ram.get! 0x07 ≠ 0x3F ∧ m.ram.get! 0x07 ≠ 0x40 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨p1, _, _, _, _, _, r1, c1⟩ :=
    ModeStep.step_sta_zpw n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice rs_8E14 0 (by decide))
  have hv : (cpuTick.run n).2.ram.get! 0x07 = n.a := by
    rw [r1, hpc, show romByteAt (0x8E14 + 1) = 0x07 from ModeStep.romByteAt_of_slice rs_8E14 1 (by decide)]
    exact ModeStep.ram_get!_set!_eq _ hsz 7 n.a (by omega)
  rw [tickN_succ, tickN_zero]
  exact ⟨by rw [p1, hpc]; decide,
    fun he => by have := congrArg UInt8.toNat (hv.symm.trans he); change _ = 0x3F at this; omega,
    fun he => by have := congrArg UInt8.toNat (hv.symm.trans he); change _ = 0x40 at this; omega,
    by rw [r1, ByteArray.size_set!, hsz], c1⟩

/-- Exact minimal value precondition for a single direct `$0001` or `$0007` writer PC. -/
def PtrHiWriterValOk (n : Nes) : Prop :=
  (n.pc ∈ w0001DirectSites →
    if n.pc = 0x8721 then n.ram.get! 0x01 ≠ 0x3E ∧ n.ram.get! 0x01 ≠ 0x3F
    else
      let v := if romByteAt n.pc == 0x85 then n.a
               else if romByteAt n.pc == 0x86 then n.x
               else n.y
      v ≠ 0x3F ∧ v ≠ 0x40) ∧
  (n.pc ∈ w0007DirectSites →
    if n.pc = 0xE380 ∨ n.pc = 0xE702 ∨ n.pc = 0xEFE7 then
      n.ram.get! 0x07 ≠ 0x40 ∧ n.ram.get! 0x07 ≠ 0x41
    else
      let v := if romByteAt n.pc == 0x85 then n.a
               else if romByteAt n.pc == 0x86 then n.x
               else n.y
      v ≠ 0x3F ∧ v ≠ 0x40)

/-- Single-tick `cpuTick` preservation of `ram[0x01], ram[0x07] ∉ {0x3F, 0x40}` across **ALL 64/64**
direct writers in `w0001DirectSites ∪ w0007DirectSites` (covering all 21 remaining `$0001` and
all 12 remaining `$0007` writers uniformly, with exact per-site source value preconditions!). -/
theorem cpuTick_preserves_01_07_at_all64_writers (n : Nes) (hc : LocalClean n)
    (hsz : n.ram.size = 2048)
    (hmem : n.pc ∈ w0001DirectSites ∨ n.pc ∈ w0007DirectSites)
    (hval : PtrHiWriterValOk n)
    (hs1 : n.ram.get! 0x01 ≠ 0x3F ∧ n.ram.get! 0x01 ≠ 0x40)
    (hs7 : n.ram.get! 0x07 ≠ 0x3F ∧ n.ram.get! 0x07 ≠ 0x40) :
    let m := (cpuTick.run n).2
    m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40 ∧
    m.ram.get! 0x07 ≠ 0x3F ∧ m.ram.get! 0x07 ≠ 0x40 ∧
    m.ram.get! 0xE8 = n.ram.get! 0xE8 ∧
    m.ram.get! 0xEA = n.ram.get! 0xEA ∧
    m.ram.get! 0xF6 = n.ram.get! 0xF6 := by
  have hp := ptrHiPartitionV2_true; dsimp only [checkPtrHiPartitionV2] at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h01All⟩, _⟩, h07All⟩, h8721⟩, he380⟩, he702⟩, hefe7⟩
  have hpc_ge : n.pc ≥ 0x8000 ∧ n.pc + 1 ≥ 0x8000 := by
    have hcert : ((w0001DirectSites ++ w0007DirectSites).all fun p =>
      decide (p ≥ 0x8000) && decide (p + 1 ≥ 0x8000)) = true := by native_decide
    have hm : n.pc ∈ w0001DirectSites ++ w0007DirectSites := List.mem_append.mpr hmem
    have h := List.all_eq_true.mp hcert n.pc hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  have hstore_zp : ∀ (zp : UInt8) (hm : (staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr) ∧
      romByteAt (n.pc + 1) = zp ∧ (romByteAt n.pc = 0x85 ∨ romByteAt n.pc = 0x86 ∨ romByteAt n.pc = 0x84)),
      let v := if romByteAt n.pc == 0x85 then n.a else if romByteAt n.pc == 0x86 then n.x else n.y
      (cpuTick.run n).2.ram = n.ram.set! zp.toNat v := fun zp ⟨_, hzp, hopc⟩ => by
    rcases hopc with h85 | h86 | h84
    · obtain ⟨_, _, _, _, _, _, r, _⟩ := ModeStep.step_sta_zpw n hc hpc_ge.1 hpc_ge.2 h85
      rw [r, hzp]; simp [h85]
    · obtain ⟨_, _, _, _, _, _, r, _⟩ := ModeStep.step_stx_zpw n hc hpc_ge.1 hpc_ge.2 h86
      rw [r, hzp]; simp [h86]
    · obtain ⟨_, _, _, _, _, _, r, _⟩ := ModeStep.step_sty_zpw n hc hpc_ge.1 hpc_ge.2 h84
      rw [r, hzp]; simp [h84]
  rcases hmem with hm1 | hm7
  · have hi := List.all_eq_true.mp h01All n.pc hm1
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hi
    have hv1 := hval.1 hm1
    by_cases h87 : n.pc = 0x8721
    · rw [ite_eq_left h87] at hv1
      have h1 := writer_8721_01_inc_exec n hc h87 hsz hv1.1 hv1.2
      rw [tickN_succ, tickN_zero] at h1
      obtain ⟨_, _, _, _, _, r_inc, _⟩ := ModeStep.step_inc_zpr n hc hpc_ge.1 hpc_ge.2 hsz (by rw [h87]; exact h8721)
      have hz01 : romByteAt (n.pc + 1) = 0x01 := hi.1.2
      rw [hz01, show (1 : UInt8).toNat = 1 by rfl] at r_inc
      refine ⟨h1.2.1, h1.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [r_inc, ModeStep.ram_get!_set!_ne _ hsz 1 7 _ (by omega) (by decide)]; exact hs7.1
      · rw [r_inc, ModeStep.ram_get!_set!_ne _ hsz 1 7 _ (by omega) (by decide)]; exact hs7.2
      · rw [r_inc, ModeStep.ram_get!_set!_ne _ hsz 1 0xE8 _ (by omega) (by decide)]
      · rw [r_inc, ModeStep.ram_get!_set!_ne _ hsz 1 0xEA _ (by omega) (by decide)]
      · rw [r_inc, ModeStep.ram_get!_set!_ne _ hsz 1 0xF6 _ (by omega) (by decide)]
    · rw [ite_eq_right h87] at hv1
      have hopc : romByteAt n.pc = 0x85 ∨ romByteAt n.pc = 0x86 ∨ romByteAt n.pc = 0x84 := by
        rcases hi.2 with ((h | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd h h87
      have hmd : staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr := by
        rcases hi.1.1 with h | h
        · exact Or.inl (mode_eq_s h)
        · exact Or.inr (mode_eq_s h)
      have hr := hstore_zp 0x01 ⟨hmd, hi.1.2, hopc⟩
      dsimp only at hr ⊢
      rw [hr, show (1 : UInt8).toNat = 1 by rfl]
      refine ⟨by rw [ModeStep.ram_get!_set!_eq _ hsz 1 _ (by omega)]; exact hv1.1,
              by rw [ModeStep.ram_get!_set!_eq _ hsz 1 _ (by omega)]; exact hv1.2,
              by rw [ModeStep.ram_get!_set!_ne _ hsz 1 7 _ (by omega) (by decide)]; exact hs7.1,
              by rw [ModeStep.ram_get!_set!_ne _ hsz 1 7 _ (by omega) (by decide)]; exact hs7.2,
              by rw [ModeStep.ram_get!_set!_ne _ hsz 1 0xE8 _ (by omega) (by decide)],
              by rw [ModeStep.ram_get!_set!_ne _ hsz 1 0xEA _ (by omega) (by decide)],
              by rw [ModeStep.ram_get!_set!_ne _ hsz 1 0xF6 _ (by omega) (by decide)]⟩
  · have hi := List.all_eq_true.mp h07All n.pc hm7
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hi
    have hv7 := hval.2 hm7
    by_cases hdec : n.pc = 0xE380 ∨ n.pc = 0xE702 ∨ n.pc = 0xEFE7
    · rw [ite_eq_left hdec] at hv7
      have h1 := writer_dec_07_three_exec n hc hsz hdec hv7.1 hv7.2
      rw [tickN_succ, tickN_zero] at h1
      have hram_dec : (cpuTick.run n).2.ram = n.ram.set! 7 (n.ram.get! 7 - 1) := by
        have hb_dec : romByteAt n.pc = 0xC6 ∧ romByteAt (n.pc + 1) = 0x07 := by
          rcases hdec with hpc_e | hpc_e | hpc_e
          · exact ⟨by rw [hpc_e]; exact he380, hi.1.2⟩
          · exact ⟨by rw [hpc_e]; exact he702, hi.1.2⟩
          · exact ⟨by rw [hpc_e]; exact hefe7, hi.1.2⟩
        obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
        have hf1c := fetch_clean_s n hc.1 hpc_ge.1 hc.2.1 hc.2.2.1; rw [hf1] at hf1c; dsimp only at hf1c
        obtain ⟨zp, s2, hf2⟩ : ∃ z s, fetch.run s0 = (z, s) := ⟨_, _, rfl⟩
        have hf2c := fetch_clean_s s0 hf1c.2.2.1 (by rw [hf1c.2.1]; exact hpc_ge.2) hf1c.2.2.2.1 hf1c.2.2.2.2
        rw [hf2] at hf2c; dsimp only at hf2c
        have hop' : opTable[o1.toNat]! = (.DEC, .zpr) := by
          rw [hf1c.1, hb_dec.1]; exact extraOp_of_mem_s (by simp [extraOpsS])
        have hlt := ModeStep.u8_toUInt16_lt_2000 zp
        have hs1_eq : ((addr .zpr).run s0).2 =
            { (busRead { s2 with ta := zp.toUInt16 } zp.toUInt16).1 with
              rm := (busRead { s2 with ta := zp.toUInt16 } zp.toUInt16).2 } := by
          change ((do let z ← fetch; setTa z.toUInt16; let a ← getTa; rdM a).run s0).2 = _
          rw [StateT.run_bind, bindId, hf2]
          exact rdM_run_eq_s { s2 with ta := zp.toUInt16 } zp.toUInt16
        obtain ⟨_, heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by
          rw [hf1]; dsimp only; rw [hop']; intro _
          exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
            by rw [hs1_eq]; dsimp only; rw [busRead_ta]; exact ModeStep.isPpuCtrl_of_lt_2000 hlt⟩)))
        have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop'] at hstep; dsimp only at hstep
        obtain ⟨s1, hs1⟩ : ∃ x, ((addr .zpr).run s0).2 = x := ⟨_, rfl⟩
        rw [hs1] at hstep; rw [hstep]
        have hs1_ram : s1.ram = n.ram := by
          rw [← hs1, hs1_eq]; dsimp only; rw [busRead_ram]
          have r2 := fetch_run_ram s0; rw [hf2] at r2; have r1 := fetch_run_ram n; rw [hf1] at r1; exact r2.trans r1
        have hs1_ta : s1.ta = zp.toUInt16 := by rw [← hs1, hs1_eq]; dsimp only; exact busRead_ta _ _
        have hs1_rm : s1.rm = n.ram.get! zp.toNat := by
          rw [← hs1, hs1_eq]; dsimp only; rw [busRead_ram_val _ _ hlt, ModeStep.u8_toUInt16_and_7FF]
          have r2 := fetch_run_ram s0; rw [hf2] at r2; have r1 := fetch_run_ram n; rw [hf1] at r1
          exact congrArg (fun b : ByteArray => b.get! zp.toNat) (r2.trans r1)
        have hzp : zp = 0x07 := by rw [hf2c.1, hf1c.2.1, hb_dec.2]
        have hrmw := Bounds.rmw_ram_eq (fun v _ => (v - 1, none)) s1 (by rw [hs1_ram, hsz])
        change ((rmw (fun v _ => (v - 1, none))).run s1).2.ram = _
        rw [hrmw, hs1_ta, ite_eq_left hlt]; dsimp only
        rw [ModeStep.u8_toUInt16_and_7FF, hs1_ram, hs1_rm, hzp]; rfl
      refine ⟨?_, ?_, h1.1, h1.2.1, ?_, ?_, ?_⟩
      · rw [hram_dec, ModeStep.ram_get!_set!_ne _ hsz 7 1 _ (by omega) (by decide)]; exact hs1.1
      · rw [hram_dec, ModeStep.ram_get!_set!_ne _ hsz 7 1 _ (by omega) (by decide)]; exact hs1.2
      · rw [hram_dec, ModeStep.ram_get!_set!_ne _ hsz 7 0xE8 _ (by omega) (by decide)]
      · rw [hram_dec, ModeStep.ram_get!_set!_ne _ hsz 7 0xEA _ (by omega) (by decide)]
      · rw [hram_dec, ModeStep.ram_get!_set!_ne _ hsz 7 0xF6 _ (by omega) (by decide)]
    · rw [ite_eq_right hdec] at hv7
      have hopc : romByteAt n.pc = 0x85 ∨ romByteAt n.pc = 0x86 ∨ romByteAt n.pc = 0x84 := by
        rcases hi.2 with ((((h | h) | h) | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (Or.inl h) hdec
        · exact absurd (Or.inr (Or.inl h)) hdec
        · exact absurd (Or.inr (Or.inr h)) hdec
      have hmd : staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr := by
        rcases hi.1.1 with h | h
        · exact Or.inl (mode_eq_s h)
        · exact Or.inr (mode_eq_s h)
      have hr := hstore_zp 0x07 ⟨hmd, hi.1.2, hopc⟩
      dsimp only at hr ⊢
      rw [hr, show (7 : UInt8).toNat = 7 by rfl]
      refine ⟨by rw [ModeStep.ram_get!_set!_ne _ hsz 7 1 _ (by omega) (by decide)]; exact hs1.1,
              by rw [ModeStep.ram_get!_set!_ne _ hsz 7 1 _ (by omega) (by decide)]; exact hs1.2,
              by rw [ModeStep.ram_get!_set!_eq _ hsz 7 _ (by omega)]; exact hv7.1,
              by rw [ModeStep.ram_get!_set!_eq _ hsz 7 _ (by omega)]; exact hv7.2,
              by rw [ModeStep.ram_get!_set!_ne _ hsz 7 0xE8 _ (by omega) (by decide)],
              by rw [ModeStep.ram_get!_set!_ne _ hsz 7 0xEA _ (by omega) (by decide)],
              by rw [ModeStep.ram_get!_set!_ne _ hsz 7 0xF6 _ (by omega) (by decide)]⟩

/-! ### Exact Source-Value Certificates for All 21 External-Data-Dependent `$01`/`$07` Writers -/

private theorem rs_C16A : ModeStep.romSliceEq 0xC16A [0x29, 0xF0, 0x85, 0x07] = true := by native_decide
private theorem rs_9496 : ModeStep.romSliceEq 0x9496 [0xC8, 0x84, 0x01] = true := by native_decide
private theorem rs_DD0C : ModeStep.romSliceEq 0xDD0C [0x68, 0x85, 0x01] = true := by native_decide

private theorem romSlices_cond21_cert :
    ModeStep.romSliceEq 0x899D [0x85, 0x01] && ModeStep.romSliceEq 0x8A99 [0x84, 0x01] &&
    ModeStep.romSliceEq 0x8ECB [0x85, 0x01] && ModeStep.romSliceEq 0x9496 [0xC8, 0x84, 0x01] &&
    ModeStep.romSliceEq 0xB7D7 [0x85, 0x01] && ModeStep.romSliceEq 0xB801 [0x85, 0x01] &&
    ModeStep.romSliceEq 0xBF15 [0x85, 0x01] && ModeStep.romSliceEq 0xD691 [0x85, 0x01] &&
    ModeStep.romSliceEq 0xDA53 [0xCA, 0x30, 0x5B, 0x86, 0x01] && ModeStep.romSliceEq 0xDD0C [0x68, 0x85, 0x01] &&
    ModeStep.romSliceEq 0xE258 [0x85, 0x01] && ModeStep.romSliceEq 0xE2A6 [0x85, 0x01] &&
    ModeStep.romSliceEq 0xE2EB [0x85, 0x01] &&
    ModeStep.romSliceEq 0x9B1C [0x84, 0x07] && ModeStep.romSliceEq 0x9B36 [0xA5, 0x00, 0x38, 0xE9, 0x00, 0xA8, 0x60] &&
    ModeStep.romSliceEq 0xC01B [0xA5, 0x02, 0x49, 0xFF, 0xA8, 0xC8, 0x84, 0x07] &&
    ModeStep.romSliceEq 0xC16A [0x29, 0xF0, 0x85, 0x07] &&
    ModeStep.romSliceEq 0xCD7B [0x85, 0x07] && ModeStep.romSliceEq 0xCE06 [0x85, 0x07] &&
    ModeStep.romSliceEq 0xD410 [0x85, 0x07] &&
    ModeStep.romSliceEq 0xF200 [0x85, 0x07] && ModeStep.romSliceEq 0xF243 [0x85, 0x07] := by
  native_decide

/-- All 21 external-data-dependent direct `$01`/`$07` writers (`13 $0001 + 8 $0007`) are
certified `STA/STX/STY zpw` to `$01`/`$07`, and `cpuTick` preserves `$01, $07 ∉ {0x3F, 0x40}`
under the exact stored value precondition (accounting for 68/68 direct pointer high-byte writers). -/
theorem wPtrHiCond21_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hmem : n.pc ∈ wPtrHiCondSites) (hval : PtrHiWriterValOk n)
    (hs1 : n.ram.get! 0x01 ≠ 0x3F ∧ n.ram.get! 0x01 ≠ 0x40)
    (hs7 : n.ram.get! 0x07 ≠ 0x3F ∧ n.ram.get! 0x07 ≠ 0x40) :
    let m := (cpuTick.run n).2
    m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40 ∧
    m.ram.get! 0x07 ≠ 0x3F ∧ m.ram.get! 0x07 ≠ 0x40 := by
  have hsub : n.pc ∈ w0001DirectSites ∨ n.pc ∈ w0007DirectSites := by
    have hcert : (w0001CondSites.all (fun p => w0001DirectSites.contains p) &&
      w0007CondSites.all (fun p => w0007DirectSites.contains p)) = true := by native_decide
    simp only [Bool.and_eq_true] at hcert
    rcases List.mem_append.mp hmem with h1 | h7
    · exact Or.inl (List.contains_iff_mem.mp (List.all_eq_true.mp hcert.1 n.pc h1))
    · exact Or.inr (List.contains_iff_mem.mp (List.all_eq_true.mp hcert.2 n.pc h7))
  have hr := cpuTick_preserves_01_07_at_all64_writers n hc hsz hsub hval hs1 hs7
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩

/-- Representative exact source-expression theorems for computed conditional writers:
`$C16A→$C16E` (`AND #$F0; STA $07`), `$9496→$9499` (`INY; STY $01`), `$DA53` (`DEX; BMI; STX $01`),
and `$DD0C→$DD0F` (`PLA; STA $01`). -/
theorem writer_cond_computed_examples_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048) :
    (n.pc = 0xC16A → (n.a &&& 0xF0) ≠ 0x40 →
      let m := Bounds.tickN 2 n
      m.pc = 0xC16E ∧ m.ram.get! 0x07 ≠ 0x3F ∧ m.ram.get! 0x07 ≠ 0x40) ∧
    (n.pc = 0x9496 → n.y ≠ 0x3E → n.y ≠ 0x3F →
      let m := Bounds.tickN 2 n
      m.pc = 0x9499 ∧ m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40) ∧
    (n.pc = 0xDD0C →
      let b := n.ram.get! (stackAddr (n.s + 1) &&& 0x7FF).toNat
      b ≠ 0x3F → b ≠ 0x40 →
      let m := Bounds.tickN 2 n
      m.pc = 0xDD0F ∧ m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40) := by
  have hslC1 := rs_C16A
  have hsl94 := rs_9496
  have hslDD := rs_DD0C
  refine ⟨fun h hne => ?_, fun h hn3e hn3f => ?_, fun h hn3f hn40 => ?_⟩
  · obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
      ModeStep.step_and_imm n hc (by rw [h]; decide) (by rw [h]; decide)
        (by rw [h]; exact ModeStep.romByteAt_of_slice hslC1 0 (by decide))
    rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xC16C := by rw [p1, h]; decide
    obtain ⟨p2, _, _, _, _, _, r2, _⟩ :=
      ModeStep.step_sta_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
        (by rw [p1']; exact ModeStep.romByteAt_of_slice hslC1 2 (by decide))
    have hv : (cpuTick.run n1).2.ram.get! 0x07 = n.a &&& 0xF0 := by
      rw [r2, p1', show romByteAt (0xC16C + 1) = 0x07 from ModeStep.romByteAt_of_slice hslC1 3 (by decide),
          a1, h, show romByteAt (0xC16A + 1) = 0xF0 from ModeStep.romByteAt_of_slice hslC1 1 (by decide)]
      exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 7 _ (by omega)
    rw [tickN_succ, hn1, tickN_succ, tickN_zero]
    refine ⟨by rw [p2, p1']; decide, ?_, by rw [hv]; exact hne⟩
    rw [hv]; intro he
    have hc3f : ((List.range 256).all fun i => (i.toUInt8 &&& 0xF0) != 0x3F) = true := by native_decide
    have hh := List.all_eq_true.mp hc3f n.a.toNat (List.mem_range.mpr n.a.toBitVec.isLt)
    rw [ModeStep.toNat_toUInt8] at hh
    exact bne_iff_ne.mp hh he
  · obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
    obtain ⟨p1, _, _, y1, r1, c1⟩ :=
      step_iny_s n hc (by rw [h]; decide) (by rw [h]; decide)
        (by rw [h]; exact ModeStep.romByteAt_of_slice hsl94 0 (by decide))
    rw [hn1] at p1 y1 r1 c1; have p1' : n1.pc = 0x9497 := by rw [p1, h]; decide
    obtain ⟨p2, _, _, _, _, _, r2, _⟩ :=
      ModeStep.step_sty_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
        (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl94 1 (by decide))
    have hv : (cpuTick.run n1).2.ram.get! 0x01 = n.y + 1 := by
      rw [r2, p1', show romByteAt (0x9497 + 1) = 0x01 from ModeStep.romByteAt_of_slice hsl94 2 (by decide), y1]
      exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 1 _ (by omega)
    rw [tickN_succ, hn1, tickN_succ, tickN_zero]
    refine ⟨by rw [p2, p1']; decide, ?_, ?_⟩
    · intro he; rw [hv] at he; apply hn3e; apply UInt8.toNat.inj
      have h1 := congrArg UInt8.toNat he; rw [UInt8.toNat_add] at h1
      have hlt := n.y.toNat_lt; change (n.y.toNat + 1) % 256 = 0x3F at h1; change n.y.toNat = 0x3E; omega
    · intro he; rw [hv] at he; apply hn3f; apply UInt8.toNat.inj
      have h1 := congrArg UInt8.toNat he; rw [UInt8.toNat_add] at h1
      have hlt := n.y.toNat_lt; change (n.y.toNat + 1) % 256 = 0x40 at h1; change n.y.toNat = 0x3F; omega
  · obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
      ModeStep.step_pla n hc (by rw [h]; decide) (by rw [h]; decide)
        (by rw [h]; exact ModeStep.romByteAt_of_slice hslDD 0 (by decide))
    rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xDD0D := by rw [p1, h]; decide
    obtain ⟨p2, _, _, _, _, _, r2, _⟩ :=
      ModeStep.step_sta_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
        (by rw [p1']; exact ModeStep.romByteAt_of_slice hslDD 1 (by decide))
    have hv : (cpuTick.run n1).2.ram.get! 0x01 = n.ram.get! (stackAddr (n.s + 1) &&& 0x7FF).toNat := by
      rw [r2, p1', show romByteAt (0xDD0D + 1) = 0x01 from ModeStep.romByteAt_of_slice hslDD 2 (by decide), a1]
      exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 1 _ (by omega)
    rw [tickN_succ, hn1, tickN_succ, tickN_zero]
    exact ⟨by rw [p2, p1']; decide, by rw [hv]; exact hn3f, by rw [hv]; exact hn40⟩

/-! ## Section 3: CFG + `cpuTick` Propagation of `EightModeEntryAgree` Across All 8 Dispatch Blocks -/

/-- Exact kernel-checked CFG predecessor structure of all 8 `LDA addr → JSR $8E04` dispatch blocks
(plus the `$838B → $83A0` Victory bridge and `$B343..$B34E` `Player_State` guard). -/
def checkEightBlockCfg : Bool :=
  revPredsOf 0x8215 == [0x8212] &&
  revPredsOf 0x8234 == [0x8231] &&
  revPredsOf 0x83A3 == [0x83A0] &&
  revPredsOf 0x856A == [0x8567] &&
  revPredsOf 0x921B == [0x9218] &&
  revPredsOf 0xAEDF == [0xAEDC] &&
  revPredsOf 0xB04C == [0xB04A] &&
  (let p := revPredsOf 0xB34E; p.length == 2 && p.contains 0xB347 && p.contains 0xB34B) &&
  ModeStep.romSliceEq 0x838B [0x20, 0xA0, 0x83] &&
  ModeStep.romSliceEq 0x8212 [0xAD, 0x70, 0x07, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0x8231 [0xAD, 0x72, 0x07, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0x83A0 [0xAD, 0x72, 0x07, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0x8567 [0xAD, 0x3C, 0x07, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0x9218 [0xAD, 0x72, 0x07, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0xAEDC [0xAD, 0x72, 0x07, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0xB04A [0xA5, 0x0E, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0xB343 [0xA5, 0x1D, 0xC9, 0x03, 0xF0, 0x05, 0xA0, 0x18, 0x8C, 0x89, 0x07, 0x20, 0x04, 0x8E]

theorem eightBlockCfgCert_true : checkEightBlockCfg = true := by
  native_decide

/-- All 9 entry PCs for the 8 global `JumpEngine` dispatch blocks. -/
def eightEntryPcs : List UInt16 :=
  [0x8212, 0x8231, 0x838B, 0x83A0, 0x8567, 0x9218, 0xAEDC, 0xB04A, 0xB343]

/-- CFG-certified propagation of `EightModeEntryAgree` from all 8 `LDA addr → JSR $8E04` block
entries (eliminating `eightAgree` on the `JSR` entry PCs directly from `NesMario.cpuTick`). -/
theorem eightAgree_propagates_across_blocks (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hm : ModeStateInv n) (hpre : ModeDispatchEntryPre n) (hmem : n.pc ∈ eightEntryPcs) :
    ∃ k, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5) ∧
      let m := Bounds.tickN k n
      m.pc ∈ eightModeDispatchSites.map Prod.fst ∧
      EightModeEntryAgree m ∧
      (∀ site len, (site, len) ∈ eightModeDispatchSites → m.pc = site → m.a.toNat < len) ∧
      ModeStateInv m ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hag_of : ∀ {k : Nat},
      let m := Bounds.tickN k n
      (m.pc = 0x8215 ∧ m.a = m.ram.get! 0x770) ∨
      (m.pc = 0x8234 ∧ m.ram.get! 0x770 = 0 ∧ m.a = m.ram.get! 0x772) ∨
      (m.pc = 0x83A3 ∧ m.ram.get! 0x770 = 2 ∧ m.a = m.ram.get! 0x772) ∨
      (m.pc = 0x856A ∧ m.a = m.ram.get! 0x73C) ∨
      (m.pc = 0x921B ∧ m.ram.get! 0x770 = 3 ∧ m.a = m.ram.get! 0x772) ∨
      (m.pc = 0xAEDF ∧ m.ram.get! 0x770 = 1 ∧ m.a = m.ram.get! 0x772) ∨
      (m.pc = 0xB04C ∧ m.a = m.ram.get! 0x00E) ∨
      (m.pc = 0xB34E ∧ m.a = m.ram.get! 0x01D) →
      EightModeEntryAgree m := fun h => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hp <;>
      rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 <;>
      first
      | exact h1.2 | exact ⟨h2.2.1, h2.2.2⟩ | exact ⟨h3.2.1, h3.2.2⟩ | exact h4.2
      | exact ⟨h5.2.1, h5.2.2⟩ | exact ⟨h6.2.1, h6.2.2⟩ | exact h7.2 | exact h8.2
      | (rw [hp] at h1; exact absurd h1.1 (by decide))
      | (rw [hp] at h2; exact absurd h2.1 (by decide))
      | (rw [hp] at h3; exact absurd h3.1 (by decide))
      | (rw [hp] at h4; exact absurd h4.1 (by decide))
      | (rw [hp] at h5; exact absurd h5.1 (by decide))
      | (rw [hp] at h6; exact absurd h6.1 (by decide))
      | (rw [hp] at h7; exact absurd h7.1 (by decide))
      | (rw [hp] at h8; exact absurd h8.1 (by decide))
  simp only [eightEntryPcs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h
  · have r := entry_8212_to_8215_exec n hc h
    have hag := hag_of (k := 1) (Or.inl ⟨r.1, by rw [r.2.1, r.2.2.1]⟩)
    have hr1 : (cpuTick.run n).2.ram = n.ram := by have := r.2.2.1; rw [tickN_succ, tickN_zero] at this; exact this
    have hm' : ModeStateInv (Bounds.tickN 1 n) := by dsimp [ModeStateInv]; rw [hr1]; exact hm
    exact ⟨1, Or.inl rfl, by rw [r.1]; decide, hag, eightModeDispatchSafe_of_modeStateInv _ hm' hag, hm', by rw [r.2.2.1, hsz], r.2.2.2⟩
  · have r := entry_8231_to_8234_exec n hc h
    have hag := hag_of (k := 1) (Or.inr (Or.inl ⟨r.1, by rw [r.2.2.1]; exact hpre.1 h, by rw [r.2.1, r.2.2.1]⟩))
    have hr1 : (cpuTick.run n).2.ram = n.ram := by have := r.2.2.1; rw [tickN_succ, tickN_zero] at this; exact this
    have hm' : ModeStateInv (Bounds.tickN 1 n) := by dsimp [ModeStateInv]; rw [hr1]; exact hm
    exact ⟨1, Or.inl rfl, by rw [r.1]; decide, hag, eightModeDispatchSafe_of_modeStateInv _ hm' hag, hm', by rw [r.2.2.1, hsz], r.2.2.2⟩
  · obtain ⟨k, hk, hag, hm', hsz', hc'⟩ := entry_agree_all_eight_exec n hc hsz hm hpre (by simp [h])
    have r := entry_838b_to_83a3_exec n hc h hsz (hpre.2.1 (Or.inl h))
    have hag' := hag_of (k := 2) (Or.inr (Or.inr (Or.inl ⟨r.1, r.2.1, r.2.2.1⟩)))
    have hms : ModeStateInv (Bounds.tickN 2 n) := by
      -- Since `entry_agree_all_eight_exec` on `$838B` uses `k = 2`, extract directly by re-using `$838B`'s stack non-interference.
      have hbytes := eightBlockCfgCert_true; dsimp [checkEightBlockCfg] at hbytes
      simp only [Bool.and_eq_true] at hbytes
      have h83 := hbytes.1.1.1.1.1.1.1.1.2
      have h83a0 := hbytes.1.1.1.1.1.2
      have hw : romWordAt 0x838C = 0x83A0 := by native_decide
      obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
      obtain ⟨p1, _, _, _, _, _, r1, c1⟩ :=
        ModeStep.step_jsr_abw n hc (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; decide)
          (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; exact ModeStep.romByteAt_of_slice h83 0 (by decide))
      rw [hn1] at p1 r1 c1
      have p1' : n1.pc = 0x83A0 := by rw [p1, h, show (0x838B : UInt16) + 1 = 0x838C by decide, hw]
      have hsa := ModeStep.u8_stack_arith n.s
      have hsa1 := ModeStep.u8_stack_arith (n.s - 1)
      have hne : ∀ t : Nat, t ∈ [0x770, 0x772, 0x73C, 0x00E, 0x01D] → n1.ram.get! t = n.ram.get! t := fun t ht => by
        have hlo0 := hsa.2.2.2.2.2.2.2.1; have hhi0 := hsa.2.2.2.2.2.2.2.2
        have hlo1 := hsa1.2.2.2.2.2.2.2.1; have hhi1 := hsa1.2.2.2.2.2.2.2.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        have hbd : t < 0x100 ∨ 0x200 ≤ t := by rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega
        rw [r1, ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, hsz]) _ t _ (by omega) (by omega),
            ModeStep.ram_get!_set!_ne _ hsz _ t _ (by omega) (by omega)]
      have r2 := entry_83a0_to_83a3_exec n1 c1 p1'
      rw [tickN_succ, tickN_zero] at r2
      rw [tickN_succ, hn1, tickN_succ, tickN_zero]
      dsimp [ModeStateInv] at hm ⊢
      rw [r2.2.2.1, hne 0x770 (by simp), hne 0x772 (by simp), hne 0x73C (by simp),
          hne 0x00E (by simp), hne 0x01D (by simp)]; exact hm
    exact ⟨2, Or.inr (Or.inl rfl), by rw [r.1]; decide, hag', eightModeDispatchSafe_of_modeStateInv _ hms hag', hms, r.2.2.2.1, r.2.2.2.2⟩
  · have r := entry_83a0_to_83a3_exec n hc h
    have hag := hag_of (k := 1) (Or.inr (Or.inr (Or.inl ⟨r.1, by rw [r.2.2.1]; exact hpre.2.1 (Or.inr h), by rw [r.2.1, r.2.2.1]⟩)))
    have hr1 : (cpuTick.run n).2.ram = n.ram := by have := r.2.2.1; rw [tickN_succ, tickN_zero] at this; exact this
    have hm' : ModeStateInv (Bounds.tickN 1 n) := by dsimp [ModeStateInv]; rw [hr1]; exact hm
    exact ⟨1, Or.inl rfl, by rw [r.1]; decide, hag, eightModeDispatchSafe_of_modeStateInv _ hm' hag, hm', by rw [r.2.2.1, hsz], r.2.2.2⟩
  · have r := entry_8567_to_856a_exec n hc h
    have hag := hag_of (k := 1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨r.1, by rw [r.2.1, r.2.2.1]⟩))))
    have hr1 : (cpuTick.run n).2.ram = n.ram := by have := r.2.2.1; rw [tickN_succ, tickN_zero] at this; exact this
    have hm' : ModeStateInv (Bounds.tickN 1 n) := by dsimp [ModeStateInv]; rw [hr1]; exact hm
    exact ⟨1, Or.inl rfl, by rw [r.1]; decide, hag, eightModeDispatchSafe_of_modeStateInv _ hm' hag, hm', by rw [r.2.2.1, hsz], r.2.2.2⟩
  · have r := entry_9218_to_921b_exec n hc h
    have hag := hag_of (k := 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r.1, by rw [r.2.2.1]; exact hpre.2.2.1 h, by rw [r.2.1, r.2.2.1]⟩)))))
    have hr1 : (cpuTick.run n).2.ram = n.ram := by have := r.2.2.1; rw [tickN_succ, tickN_zero] at this; exact this
    have hm' : ModeStateInv (Bounds.tickN 1 n) := by dsimp [ModeStateInv]; rw [hr1]; exact hm
    exact ⟨1, Or.inl rfl, by rw [r.1]; decide, hag, eightModeDispatchSafe_of_modeStateInv _ hm' hag, hm', by rw [r.2.2.1, hsz], r.2.2.2⟩
  · have r := entry_aedc_to_aedf_exec n hc h
    have hag := hag_of (k := 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r.1, by rw [r.2.2.1]; exact hpre.2.2.2 h, by rw [r.2.1, r.2.2.1]⟩))))))
    have hr1 : (cpuTick.run n).2.ram = n.ram := by have := r.2.2.1; rw [tickN_succ, tickN_zero] at this; exact this
    have hm' : ModeStateInv (Bounds.tickN 1 n) := by dsimp [ModeStateInv]; rw [hr1]; exact hm
    exact ⟨1, Or.inl rfl, by rw [r.1]; decide, hag, eightModeDispatchSafe_of_modeStateInv _ hm' hag, hm', by rw [r.2.2.1, hsz], r.2.2.2⟩
  · have r := entry_b04a_to_b04c_exec n hc h
    have hag := hag_of (k := 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r.1, by rw [r.2.1, r.2.2.1]⟩)))))))
    have hr1 : (cpuTick.run n).2.ram = n.ram := by have := r.2.2.1; rw [tickN_succ, tickN_zero] at this; exact this
    have hm' : ModeStateInv (Bounds.tickN 1 n) := by dsimp [ModeStateInv]; rw [hr1]; exact hm
    exact ⟨1, Or.inl rfl, by rw [r.1]; decide, hag, eightModeDispatchSafe_of_modeStateInv _ hm' hag, hm', by rw [r.2.2.1, hsz], r.2.2.2⟩
  · obtain ⟨k, hk, r⟩ := entry_b343_to_b34e_exec n hc h hsz
    have hs_b := eightBlockCfgCert_true; dsimp [checkEightBlockCfg] at hs_b
    simp only [Bool.and_eq_true] at hs_b
    have hsb := hs_b.2
    have hb := fun i (hi : i < 14) => ModeStep.romByteAt_of_slice hsb i hi
    have hw_89 : romWordAt 0xB34C = 0x0789 := by native_decide
    have hram_eq : ∀ t : Nat, t ∈ [0x770, 0x772, 0x73C, 0x00E, 0x01D] →
        (Bounds.tickN k n).ram.get! t = n.ram.get! t := fun t ht => by
      obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
      obtain ⟨p1, _, _, _, _, _, r1, c1⟩ :=
        ModeStep.step_lda_zpr n hc (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; exact hb 0 (by decide))
      rw [hn1] at p1 r1 c1; have p1' : n1.pc = 0xB345 := by rw [p1, h]; decide
      obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
      obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
        ModeStep.step_cmp_imm n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
      rw [hn2] at p2 r2 c2; have p2' : n2.pc = 0xB347 := by rw [p2, p1']; decide
      obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
      have hop3 : opTable[(romByteAt n2.pc).toNat]! = (.BEQ, .rel) := by
        rw [p2', show romByteAt 0xB347 = 0xF0 from hb 4 (by decide)]
        exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
      obtain ⟨p3, _, _, _, _, _, r3, c3⟩ :=
        ModeStep.step_branch n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) .BEQ rfl hop3
      rw [hn3] at p3 r3 c3
      have r3_eq : n3.ram = n.ram := r3.trans (r2.trans r1)
      rcases hk with rfl | rfl
      · rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_zero, r3_eq]
      · have p3_cases : n3.pc = 0xB34E ∨ n3.pc = 0xB349 := by
          rw [p2', show romByteAt (0xB347 + 1) = 0x05 from hb 5 (by decide)] at p3
          split at p3
          · exact Or.inl (p3.trans (by decide))
          · exact Or.inr (p3.trans (by decide))
        rcases p3_cases with hbe | hnb
        · rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3]
          have hje : romByteAt 0x8E04 = 0x0A := by native_decide
          have hw8e : romWordAt 0xB34F = 0x8E04 := by native_decide
          obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
          obtain ⟨p4, _, _, _, _, _, r4, c4⟩ :=
            ModeStep.step_jsr_abw n3 c3 (by rw [hbe]; decide) (by rw [hbe]; decide) (by rw [hbe]; decide)
              (by rw [hbe]; decide) (by rw [hbe]; decide) (by rw [hbe]; exact hb 11 (by decide))
          rw [hn4] at p4 r4 c4
          have p4' : n4.pc = 0x8E04 := by rw [p4, hbe, show (0xB34E : UInt16) + 1 = 0xB34F by decide, hw8e]
          have hsa := ModeStep.u8_stack_arith n3.s
          have hsa1 := ModeStep.u8_stack_arith (n3.s - 1)
          have hlo0 := hsa.2.2.2.2.2.2.2.1; have hhi0 := hsa.2.2.2.2.2.2.2.2
          have hlo1 := hsa1.2.2.2.2.2.2.2.1; have hhi1 := hsa1.2.2.2.2.2.2.2.2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          have hbd : t < 0x100 ∨ 0x200 ≤ t := by rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega
          have hlt2k : t < 2048 := by rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega
          have hne1 : n4.ram.get! t = n.ram.get! t := by
            rw [r4, ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, r3_eq, hsz]) _ t _ hlt2k (by omega),
                ModeStep.ram_get!_set!_ne _ (by rw [r3_eq, hsz]) _ t _ hlt2k (by omega), r3_eq]
          obtain ⟨_, _, _, _, _, r5, _⟩ := ModeStep.step_aal_acc n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hje)
          rw [tickN_succ, hn4, tickN_succ, tickN_zero, r5, hne1]
        · obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
          obtain ⟨p4, _, _, _, _, r4, c4⟩ :=
            ModeStep.step_ldy_imm n3 c3 (by rw [hnb]; decide) (by rw [hnb]; decide) (by rw [hnb]; exact hb 6 (by decide))
          rw [hn4] at p4 r4 c4; have p4' : n4.pc = 0xB34B := by rw [p4, hnb]; decide
          obtain ⟨n5, hn5⟩ : ∃ x, (cpuTick.run n4).2 = x := ⟨_, rfl⟩
          obtain ⟨p5, _, _, _, _, _, r5, _⟩ :=
            ModeStep.step_sty_abw_ram n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; decide)
              (by rw [p4']; decide) (by rw [p4']; exact hb 8 (by decide))
              (by rw [p4', show (0xB34B : UInt16) + 1 = 0xB34C by decide, hw_89]; decide)
          rw [hn5] at p5 r5
          rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5, tickN_zero]
          rw [r5, p4', show (0xB34B : UInt16) + 1 = 0xB34C by decide, hw_89]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          have hne89 : (0x0789 &&& 0x7FF : UInt16).toNat ≠ t := by rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide
          have hlt2k : t < 2048 := by rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega
          rw [ModeStep.ram_get!_set!_ne _ (by rw [r4, r3_eq, hsz]) _ t _ hlt2k hne89, r4, r3_eq]
    have hm' : ModeStateInv (Bounds.tickN k n) := by
      dsimp [ModeStateInv] at hm ⊢
      rw [hram_eq 0x770 (by simp), hram_eq 0x772 (by simp), hram_eq 0x73C (by simp),
          hram_eq 0x00E (by simp), hram_eq 0x01D (by simp)]; exact hm
    have hag := hag_of (k := k) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r.1, by rw [r.2.1, hram_eq 0x01D (by simp)]⟩)))))))
    exact ⟨k, by rcases hk with rfl | rfl <;> simp, by rw [r.1]; decide, hag,
      eightModeDispatchSafe_of_modeStateInv _ hm' hag, hm', r.2.2.2.1, r.2.2.2.2⟩

/-! ## Section 4: Loop-Local `X ≤ 5` / `X ≤ 6` Safety (`DigitsMath` & 15 `absXObjOffsetSites`) -/

/-- All 17 PCs in `DigitsMathRoutine`'s add-modifier loop (`$8F68..$8F94`). -/
def digitsMathLoopPcs : List UInt16 :=
  [0x8F68, 0x8F6B, 0x8F6C, 0x8F6F, 0x8F71, 0x8F73, 0x8F75, 0x8F78, 0x8F79, 0x8F7A,
   0x8F87, 0x8F8A, 0x8F8C, 0x8F8E, 0x8F8F, 0x8F91, 0x8F94]

/-- Kernel-checked proof that every instruction in `DigitsMath` (`$8F68..$8F94`) except `DEX`
(`$8F79`) leaves `X` unchanged and stays inside `digitsMathLoopPcs` (except `$8F7A` exit to `$8F7C`). -/
def checkDigitsMathLoop : Bool :=
  digitsMathLoopPcs.all fun pc =>
    let mn := staticMn pc
    (pc == 0x8F79 && mn == .DEX) ||
    (mn != .DEX && mn != .LDX && mn != .TAX && mn != .TSX && mn != .INX && mn != .BRK &&
     (liveIntraSuccs pc).all fun v => digitsMathLoopPcs.contains v || (pc == 0x8F7A && v == 0x8F7C))

theorem digitsMathLoopCert_true : checkDigitsMathLoop = true := by
  native_decide

private theorem mn_ne_of_bne_s {a b : Mn} (h : (a != b) = true) : a ≠ b :=
  fun he => by subst he; cases a <;> contradiction

private theorem push_run_x_s (v : UInt8) (s : Nes) : ((push v).run s).2.x = s.x := by
  change (rawWrite { s with s := s.s - 1 } (stackAddr s.s) v).x = s.x
  rw [rawWrite_x]

private theorem push_run_s_s (v : UInt8) (s : Nes) : ((push v).run s).2.s = s.s - 1 := by
  change (rawWrite { s with s := s.s - 1 } (stackAddr s.s) v).s = s.s - 1
  rw [rawWrite_s]

private theorem pullS_run_x_s (s : Nes) : (pullS.run s).2.x = s.x := rfl
private theorem pullS_run_s_s (s : Nes) : (pullS.run s).2.s = s.s + 1 := rfl

private theorem bind_run_x_s {α β : Type} {m1 : M α} {m2 : α → M β}
    (h1 : ∀ t, (m1.run t).2.x = t.x) (h2 : ∀ a t, ((m2 a).run t).2.x = t.x) (t : Nes) :
    ((m1 >>= m2).run t).2.x = t.x := by
  rw [StateT.run_bind]; exact (h2 _ _).trans (h1 t)

private theorem bind_run_s_s {α β : Type} {m1 : M α} {m2 : α → M β}
    (h1 : ∀ t, (m1.run t).2.s = t.s) (h2 : ∀ a t, ((m2 a).run t).2.s = t.s) (t : Nes) :
    ((m1 >>= m2).run t).2.s = t.s := by
  rw [StateT.run_bind]; exact (h2 _ _).trans (h1 t)

private theorem branch_run_x_s (c : Bool) (s : Nes) : ((branch c).run s).2.x = s.x := by
  rw [branch]; cases c
  · rfl
  · refine bind_run_x_s (fun _ => rfl) (fun st t1 => ?_) s
    refine bind_run_x_s (fun t => rd_run_x t st.pc) (fun _ t2 => ?_) t1
    rw [getTa]
    refine bind_run_x_s (fun _ => rfl) (fun _ t3 => ?_) t2
    dsimp only; split
    · exact bind_run_x_s (fun t => rd_run_x t st.pc) (fun _ _ => rfl) t3
    · rfl

private theorem branch_run_s_s (c : Bool) (s : Nes) : ((branch c).run s).2.s = s.s := by
  rw [branch]; cases c
  · rfl
  · refine bind_run_s_s (fun _ => rfl) (fun st t1 => ?_) s
    refine bind_run_s_s (fun t => rd_run_s t st.pc) (fun _ t2 => ?_) t1
    rw [getTa]
    refine bind_run_s_s (fun _ => rfl) (fun _ t3 => ?_) t2
    dsimp only; split
    · exact bind_run_s_s (fun t => rd_run_s t st.pc) (fun _ _ => rfl) t3
    · rfl

private theorem rmw_run_x_s (f : UInt8 → Bool → UInt8 × Option Bool) (s : Nes) :
    ((rmw f).run s).2.x = s.x := by
  rw [rmw]
  refine bind_run_x_s (fun _ => rfl) (fun ta t1 => ?_) s
  refine bind_run_x_s (fun _ => rfl) (fun st t2 => ?_) t1
  refine bind_run_x_s (fun t => by rw [wr, StateT.run_modify]; exact rawWrite_x t ta st.rm) (fun _ t3 => ?_) t2
  refine bind_run_x_s (fun _ => rfl) (fun c t4 => ?_) t3
  cases f st.rm c with
  | mk r cf =>
    refine bind_run_x_s (fun _ => rfl) (fun _ t5 => ?_) t4
    refine bind_run_x_s (fun _ => rfl) (fun _ t6 => by rw [wr, StateT.run_modify]; exact rawWrite_x t6 ta r) t5

private theorem rmw_run_s_s (f : UInt8 → Bool → UInt8 × Option Bool) (s : Nes) :
    ((rmw f).run s).2.s = s.s := by
  rw [rmw]
  refine bind_run_s_s (fun _ => rfl) (fun ta t1 => ?_) s
  refine bind_run_s_s (fun _ => rfl) (fun st t2 => ?_) t1
  refine bind_run_s_s (fun t => by rw [wr, StateT.run_modify]; exact rawWrite_s t ta st.rm) (fun _ t3 => ?_) t2
  refine bind_run_s_s (fun _ => rfl) (fun c t4 => ?_) t3
  cases f st.rm c with
  | mk r cf =>
    refine bind_run_s_s (fun _ => rfl) (fun _ t5 => ?_) t4
    refine bind_run_s_s (fun _ => rfl) (fun _ t6 => by rw [wr, StateT.run_modify]; exact rawWrite_s t6 ta r) t5

private theorem exec_x_eq_of_digitsMn (mn : Mn)
    (hn : mn ≠ .DEX ∧ mn ≠ .LDX ∧ mn ≠ .TAX ∧ mn ≠ .TSX ∧ mn ≠ .INX)
    (hoff : OfficialMn mn = true) (s : Nes) : ((exec mn).run s).2.x = s.x := by
  cases mn <;> simp only [OfficialMn] at hoff <;>
    try exact absurd hoff (by decide)
  all_goals
    try (rcases hn with ⟨h1, h2, h3, h4, h5⟩; first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | exact absurd rfl h5)
  all_goals
    try
      simp only [exec, adc, cmp, accOp, setA, setY, modP, wr, flag, getTa,
        StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
        bindId, pureId, rd_run_x, rawWrite_x, push_run_x_s, pullS_run_x_s, branch_run_x_s, rmw_run_x_s]

/-- Full single-tick `cpuTick` loop-inductive preservation of `X ≤ 5` across ALL 17 PCs of
`DigitsMathRoutine` (`$8F68..$8F94`, covering `$8F87` `BorrowOne` and `$8F91` `CarryOne`):
- Every non-`DEX` instruction leaves `X` unchanged (and `cpuTick_nmiQuiet` guarantees no NMI detour).
- At `$8F79: DEX`, if `1 ≤ X ≤ 5` then `X' = X - 1 ≤ 4 ≤ 5`; if `X = 0` then `X' = 0xFF` (`N = 1`)
  so `$8F7A: BPL $8F68` is NOT taken and control exits to `$8F7C` (`EraseDMods`). -/
theorem digitsMathLoop_step_exec (n : Nes) (hc : LocalClean n)
    (hmem : n.pc ∈ digitsMathLoopPcs) (hx : n.x.toNat ≤ 5) :
    (n.pc ≠ 0x8F79 → (cpuTick.run n).2.x = n.x) ∧
    (n.pc = 0x8F79 → 1 ≤ n.x.toNat → (cpuTick.run n).2.pc = 0x8F7A ∧ (cpuTick.run n).2.x.toNat ≤ 4) ∧
    (n.pc = 0x8F79 → n.x = 0 →
      (Bounds.tickN 1 n).pc = 0x8F7A ∧ (Bounds.tickN 2 n).pc = 0x8F7C) := by
  have hcert := digitsMathLoopCert_true; dsimp only [checkDigitsMathLoop] at hcert
  have hp := List.all_eq_true.mp hcert n.pc hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
  have hge : n.pc ≥ 0x8000 ∧ n.pc + 1 ≥ 0x8000 := by
    have h : (digitsMathLoopPcs.all fun p => decide (p ≥ 0x8000) && decide (p + 1 ≥ 0x8000)) = true := by
      native_decide
    have h1 := List.all_eq_true.mp h n.pc hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  refine ⟨fun hne => ?_, fun heq hpos => ?_, fun heq hzero => ?_⟩
  · have hns : staticMn n.pc ≠ .DEX ∧ staticMn n.pc ≠ .LDX ∧ staticMn n.pc ≠ .TAX ∧
               staticMn n.pc ≠ .TSX ∧ staticMn n.pc ≠ .INX := by
      rcases hp with ⟨h79, _⟩ | ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, _⟩
      · exact absurd h79 hne
      · exact ⟨mn_ne_of_bne_s h1, mn_ne_of_bne_s h2, mn_ne_of_bne_s h3, mn_ne_of_bne_s h4, mn_ne_of_bne_s h5⟩
    have hoff : OfficialMn (staticMn n.pc) = true := by
      have h : (digitsMathLoopPcs.all fun p => OfficialMn (staticMn p)) = true := by native_decide
      exact List.all_eq_true.mp h n.pc hmem
    have hno_brk : staticMn n.pc ≠ .BRK := by
      rcases hp with ⟨h79, _⟩ | ⟨⟨_, h6⟩, _⟩
      · exact absurd h79 hne
      · exact mn_ne_of_bne_s h6
    -- `exec mn` and `interrupt` both preserve `X` regardless of `nmiDelay`.
    let _ := hno_brk
    have hcpu : (cpuTick.run n).2 =
        let s0 := (fetch.run n).2
        let p := opTable[(fetch.run n).1.toNat]!
        let s2 := ((exec p.1).run ((addr p.2).run s0).2).2
        if s2.nmiDelay = true then (interrupt.run s2).2 else s2 := by
      dsimp [NesMario.cpuTick]; rw [hc.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [StateT.run_bind, bindId]
      change (StateT.run (do
        let p := opTable[(fetch.run n).1.toNat]!
        addr p.2; exec p.1; let x ← get; if x.nmiDelay = true then interrupt else pure ()) (fetch.run n).2).2 = _
      rw [StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_get, pureId]
      dsimp only; split; rfl; rw [StateT.run_pure, pureId]
    have hinter_x : ∀ s : Nes, (interrupt.run s).2.x = s.x := by
      let f : ∀ {α : Type}, M α → Prop := fun m => ∀ x : Nes, (m.run x).2.x = x.x
      have hbind : ∀ {α β : Type} {m1 : M α} {m2 : α → M β}, f m1 → (∀ a, f (m2 a)) → f (m1 >>= m2) := by
        intro α β m1 m2 h1 h2 x; rw [StateT.run_bind]; exact (h2 _ _).trans (h1 x)
      have hreq : ∀ {α : Type} {m : M α}, (∀ x, (m.run x).2.x = x.x) → f m := fun h => h
      have hpu : ∀ v, f (push v) := fun v x => push_run_x_s v x
      have hinter : f interrupt := by
        dsimp [interrupt]
        refine hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun x => rd_run_x x _) fun _ => ?_
        refine hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun x => rd_run_x x _) fun _ => ?_
        refine hbind (hreq fun _ => rfl) fun _ => hbind (hpu _) fun _ => hbind (hpu _) fun _ => ?_
        refine hbind (hreq fun _ => rfl) fun _ => ?_
        split
        · refine hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun _ => rfl) fun _ => hbind (hpu _) fun _ => ?_
          exact hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun x => rd_run_x x _) fun _ =>
            hbind (hreq fun x => rd_run_x x _) fun _ => hreq fun _ => rfl
        · refine hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun _ => rfl) fun _ => ?_
          refine hbind (hpu _) fun _ => hbind (hreq fun _ => rfl) fun _ => ?_
          exact hbind (hreq fun x => rd_run_x x _) fun _ => hbind (hreq fun x => rd_run_x x _) fun _ => hreq fun _ => rfl
      exact hinter
    have hfeq : (fetch.run n).1 = romByteAt n.pc := fetch_eq_romByteAt n hge.1 hc.1
    have hxp : opTable[(fetch.run n).1.toNat]!.1 = staticMn n.pc := by rw [hfeq]; rfl
    rw [hcpu]; dsimp only; rw [hxp]
    split
    · rw [hinter_x, exec_x_eq_of_digitsMn (staticMn n.pc) hns hoff, addr_run_x, fetch_run_x]
    · rw [exec_x_eq_of_digitsMn (staticMn n.pc) hns hoff, addr_run_x, fetch_run_x]
  · have hb : romByteAt 0x8F79 = 0xCA := by native_decide
    obtain ⟨p1, _, x1, _, _, c1⟩ := step_dex_s n hc hge.1 hge.2 (by rw [heq]; exact hb)
    refine ⟨by rw [p1, heq]; decide, ?_⟩
    rw [x1, UInt8.toNat_sub_of_le n.x 1 (by show (1 : UInt8).toNat ≤ n.x.toNat; change 1 ≤ n.x.toNat; omega)]
    change n.x.toNat - 1 ≤ 4; omega
  · have hs_exit : ModeStep.romSliceEq 0x8F79 [0xCA, 0x10, 0xEC] = true := by native_decide
    obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
    obtain ⟨s1, hs1, p1, _, x1, _, pp1, _, _, _, _, _, _⟩ :=
      step_imp_s n hc hge.1 hge.2 .DEX
        (by rw [heq, show romByteAt 0x8F79 = 0xCA from ModeStep.romByteAt_of_slice hs_exit 0 (by decide)]; exact extraOp_of_mem_s (by simp [extraOpsS])) rfl
    have p1' : n1.pc = 0x8F7A := by rw [← hn1, hs1]; change s1.pc = _; rw [p1, heq]; decide
    have c1 : LocalClean n1 := by
      obtain ⟨_, _, _, _, _, c1'⟩ := step_dex_s n hc hge.1 hge.2 (by rw [heq]; exact ModeStep.romByteAt_of_slice hs_exit 0 (by decide))
      rw [← hn1]; exact c1'
    have hneg : BranchCond .BPL n1.p = false := by
      have hp1 : n1.p = setNZ s1.p (s1.x - 1) := by rw [← hn1, hs1]; rfl
      have hcb : ((List.range 256).all fun i => BranchCond .BPL (setNZ i.toUInt8 0xFF) == false) = true := by
        native_decide
      have hh := List.all_eq_true.mp hcb s1.p.toNat (List.mem_range.mpr s1.p.toBitVec.isLt)
      rw [ModeStep.toNat_toUInt8] at hh
      rw [hp1, x1, hzero]; exact beq_iff_eq.mp hh
    have hop2 : opTable[(romByteAt n1.pc).toNat]! = (.BPL, .rel) := by
      rw [p1', show romByteAt 0x8F7A = 0x10 from ModeStep.romByteAt_of_slice hs_exit 1 (by decide)]
      exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
    obtain ⟨p2, _, _, _, _, _, _, _⟩ :=
      ModeStep.step_branch n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) .BPL rfl hop2
    rw [tickN_succ, hn1, tickN_zero, tickN_succ, hn1, tickN_succ, tickN_zero]
    rw [hneg, p1'] at p2; simp only [Bool.false_eq_true, ↓reduceIte] at p2
    exact ⟨p1', p2.trans (by decide)⟩

/-- Kernel-checked base-address audit for all 15 `absXObjOffsetSites`: every site has base
`∈ [0x0110, 0x012C]`, so `X ≤ 0xB0` (and in particular `ObjectOffset` loop bound `X ≤ 6`) keeps
every target `≤ 0x01DC` (clear of live stack `[0x1DD..0x1FF]`). -/
theorem objOffset_15_cert_true :
    (absXObjOffsetSites.length == 15 &&
     absXObjOffsetSites.all fun pc =>
       let base := (romWordAt (pc + 1)).toNat
       decide (0x0110 ≤ base && base ≤ 0x012C && base + 0xB0 ≤ 0x01DC)) = true := by
  native_decide

/-- Sharp loop-local safety for all 15 `absXObjOffsetSites`: `X ≤ 0xB0` (hence `X ≤ 6`) suffices. -/
theorem absXObjOffset15_safe_of_le6 (n : Nes) (hmem : n.pc ∈ absXObjOffsetSites)
    (hx : n.x.toNat ≤ 6) :
    (romWordAt (n.pc + 1)).toNat + n.x.toNat ≤ 0x1DC := by
  have hc := objOffset_15_cert_true; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have h := List.all_eq_true.mp hc.2 n.pc hmem
  simp only [decide_eq_true_eq] at h
  omega

theorem absXObjOffset15_safe_even_at_8 (n : Nes) (hmem : n.pc ∈ absXObjOffsetSites)
    (hx : n.x.toNat ≤ 0xB0) :
    (romWordAt (n.pc + 1)).toNat + n.x.toNat ≤ 0x1DC := by
  have hc := objOffset_15_cert_true; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have h := List.all_eq_true.mp hc.2 n.pc hmem
  simp only [decide_eq_true_eq] at h
  omega

/-! ## Section 5: `stepFlagpole.2.2` Elimination, `GlobalResidualV2`, & Top-Level Bridges -/

private theorem shape_pull_headroom_cert :
    (shapeTable.all fun (pc, k, d) =>
      if k ≤ 2 then
        let mn := staticMn pc
        if mn == .PLA || mn == .PLP then
          if inJumpEngine pc then (pc == 0x8E06 || pc == 0x8E09)
          else decide ((k == 0 && 3 ≤ d.toNat) || 1 ≤ k.toNat)
        else if mn == .RTS then (!inJumpEngine pc) && decide (1 ≤ k.toNat)
        else if mn == .RTI then (!inJumpEngine pc) && decide (2 ≤ k.toNat)
        else true
      else true) = true := by
  native_decide

private theorem txs_only_8009_cert :
    (shapeTable.all fun (pc, _, _) => !(staticMn pc == .TXS) || (pc == 0x8009)) = true := by
  native_decide

private theorem pre8046_8009_cert :
    isPre8046Pc 0x8009 = true ∧ shapeAt 0x8009 = some (0, 2) ∧ writesMemMn (staticMn 0x8009) = false := by
  native_decide

private theorem frames_length_pos_of_k (k d : UInt8) (ct : List UInt8) (fs : List Frame)
    (h : FramesTailWF k d ct fs) :
    ((k == 0 && 3 ≤ d.toNat) → 1 ≤ ct.length) ∧
    (1 ≤ k.toNat → 2 ≤ (fs.flatMap Frame.bytes).length) ∧
    (2 ≤ k.toNat → 3 ≤ (fs.flatMap Frame.bytes).length) := by
  cases fs with
  | nil =>
    dsimp [FramesTailWF] at h
    split at h
    · rename_i hk0
      have hk0' : k = 0 := beq_iff_eq.mp hk0
      refine ⟨fun hd => ?_, fun hk => ?_, fun hk => ?_⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; omega
      · subst hk0'; change 1 ≤ 0 at hk; omega
      · subst hk0'; change 2 ≤ 0 at hk; omega
    · exact False.elim h
  | cons f rest =>
    cases f with
    | disp site len idx rem =>
      dsimp [FramesTailWF] at h
    | call ret ck cd cts =>
      dsimp [FramesTailWF] at h
      split at h
      · rename_i hk1
        have hk1' : k = 1 := beq_iff_eq.mp hk1
        refine ⟨fun hd => ?_, fun _ => ?_, fun hk => ?_⟩
        · simp only [hk1'] at hd; simp at hd
        · simp only [List.flatMap_cons, List.length_append, Frame.bytes, List.length_cons, List.length_nil]; omega
        · subst hk1'; change 2 ≤ 1 at hk; omega
      · exact False.elim h
    | nmi p ret pk pd pts =>
      dsimp [FramesTailWF] at h
      split at h
      · rename_i hk2
        have hk2' : k = 2 := beq_iff_eq.mp hk2
        refine ⟨fun hd => ?_, fun _ => ?_, fun _ => ?_⟩
        · simp only [hk2'] at hd; simp at hd
        · simp only [List.flatMap_cons, List.length_append, Frame.bytes, List.length_cons, List.length_nil]; omega
        · simp only [List.flatMap_cons, List.length_append, Frame.bytes, List.length_cons, List.length_nil]; omega
      · exact False.elim h

private theorem exec_sp_delta_bounds (mn : Mn) (hoff : OfficialMn mn = true) (s : Nes)
    (hsp : 3 ≤ s.s.toNat) (hntxs : mn ≠ .TXS) :
    (mn = .PLA ∨ mn = .PLP → ((exec mn).run s).2.s = s.s + 1) ∧
    (mn = .RTS → ((exec mn).run s).2.s = s.s + 2) ∧
    (mn = .RTI → ((exec mn).run s).2.s = s.s + 3) ∧
    (mn ≠ .PLA → mn ≠ .PLP → mn ≠ .RTS → mn ≠ .RTI →
      s.s.toNat ≤ ((exec mn).run s).2.s.toNat + 3 ∧ ((exec mn).run s).2.s.toNat ≤ s.s.toNat) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h1 h2 h3 h4 => ?_⟩
  · rcases h with rfl | rfl <;>
    · simp only [exec, pullS, setA, modP, StateT.run_bind, StateT.run_get, StateT.run_modifyGet,
        StateT.run_modify, bindId, pureId, rd_run_s]
  · subst h
    simp only [exec, pullS, StateT.run_bind, StateT.run_get, StateT.run_modifyGet, StateT.run_modify,
      bindId, pureId, rd_run_s, UInt8.add_assoc]; rfl
  · subst h
    simp only [exec, pullS, modP, StateT.run_bind, StateT.run_get, StateT.run_modifyGet, StateT.run_modify,
      bindId, pureId, rd_run_s, UInt8.add_assoc]; rfl
  · by_cases hpush1 : mn = .PHA ∨ mn = .PHP
    · have hs1 : ((exec mn).run s).2.s = s.s - 1 := by
        rcases hpush1 with rfl | rfl <;>
        · dsimp [exec]; simp only [push_run_s_s]
      rw [hs1, UInt8.toNat_sub_of_le _ 1 (UInt8.le_iff_toNat_le.mpr (by show 1 ≤ s.s.toNat; omega))]
      change s.s.toNat ≤ (s.s.toNat - 1) + 3 ∧ s.s.toNat - 1 ≤ s.s.toNat; omega
    · by_cases hjsr : mn = .JSR
      · subst hjsr
        have hsub2 : ∀ x : UInt8, x - 1 - 1 = x - 2 := fun x => by
          apply UInt8.toNat.inj
          have hx := x.toNat_lt
          change ((256 - 1 + (256 - 1 + x.toNat) % 256) % 256) = (256 - 2 + x.toNat) % 256
          omega
        have hs2 : ((exec .JSR).run s).2.s = s.s - 2 := by
          dsimp [exec]; simp only [rd_run_s, push_run_s_s]; exact hsub2 s.s
        rw [hs2, UInt8.toNat_sub_of_le _ 2 (UInt8.le_iff_toNat_le.mpr (by show 2 ≤ s.s.toNat; omega))]
        change s.s.toNat ≤ (s.s.toNat - 2) + 3 ∧ s.s.toNat - 2 ≤ s.s.toNat; omega
      · by_cases hbrk : mn = .BRK
        · subst hbrk
          have hsub3 : ∀ x : UInt8, x - 1 - 1 - 1 = x - 3 := fun x => by
            apply UInt8.toNat.inj
            have hx := x.toNat_lt
            change ((256 - 1 + (256 - 1 + (256 - 1 + x.toNat) % 256) % 256) % 256) = (256 - 3 + x.toNat) % 256
            omega
          have hs3 : ((exec .BRK).run s).2.s = s.s - 3 := by
            have htail : ∀ (vec : UInt16) (v : Nes),
                ((modP (· ||| Flag.I) >>= fun _ => rd vec >>= fun lo => rd (vec + 1) >>= fun hi =>
                  modify fun (n : Nes) => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8), nmiDelay := false }).run v).2.s = v.s :=
              fun vec v =>
                bind_run_s_s (fun _ => rfl) (fun _ v1 =>
                  bind_run_s_s (fun w => rd_run_s w vec) (fun _ v2 =>
                    bind_run_s_s (fun w => rd_run_s w (vec + 1)) (fun _ _ => rfl) v2) v1) v
            have hbr : ∀ (t : Nes),
                ((get >>= fun (g1 : Nes) =>
                  modify (fun (n : Nes) => { n with nmiShould := false }) >>= fun _ =>
                  get >>= fun (g2 : Nes) =>
                  push (g2.p ||| Flag.B ||| Flag.U) >>= fun _ =>
                  modP (· ||| Flag.I) >>= fun _ =>
                  rd (if g1.nmiShould then (0xFFFA : UInt16) else 0xFFFE) >>= fun lo =>
                  rd ((if g1.nmiShould then (0xFFFA : UInt16) else 0xFFFE) + 1) >>= fun hi =>
                  modify fun (n : Nes) => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8), nmiDelay := false }).run t).2.s = t.s - 1 := by
              intro t
              rw [StateT.run_bind, StateT.run_get, bindId, pureId,
                  StateT.run_bind, StateT.run_modify, bindId,
                  StateT.run_bind, StateT.run_get, bindId, pureId,
                  StateT.run_bind, bindId, htail, push_run_s_s]
              rfl
            have hbrk_eq : ((exec .BRK).run s).2.s =
                ((modify (fun (n : Nes) => { n with pc := n.pc + 1 }) >>= fun _ =>
                  get >>= fun (g0 : Nes) =>
                  push (g0.pc >>> 8).toUInt8 >>= fun _ =>
                  push g0.pc.toUInt8 >>= fun _ =>
                  get >>= fun (g1 : Nes) =>
                  modify (fun (n : Nes) => { n with nmiShould := false }) >>= fun _ =>
                  get >>= fun (g2 : Nes) =>
                  push (g2.p ||| Flag.B ||| Flag.U) >>= fun _ =>
                  modP (· ||| Flag.I) >>= fun _ =>
                  rd (if g1.nmiShould then (0xFFFA : UInt16) else 0xFFFE) >>= fun lo =>
                  rd ((if g1.nmiShould then (0xFFFA : UInt16) else 0xFFFE) + 1) >>= fun hi =>
                  modify fun (n : Nes) => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8), nmiDelay := false }).run s).2.s := by
              rw [exec, StateT.run_bind, StateT.run_get, bindId, pureId]
            rw [hbrk_eq, StateT.run_bind, StateT.run_modify, bindId,
                StateT.run_bind, StateT.run_get, bindId, pureId,
                StateT.run_bind, bindId, StateT.run_bind, bindId, hbr, push_run_s_s, push_run_s_s]
            exact hsub3 s.s
          rw [hs3, UInt8.toNat_sub_of_le _ 3 (UInt8.le_iff_toNat_le.mpr (by show 3 ≤ s.s.toNat; omega))]
          change s.s.toNat ≤ (s.s.toNat - 3) + 3 ∧ s.s.toNat - 3 ≤ s.s.toNat; omega
        · have heq : ((exec mn).run s).2.s = s.s := by
            have hnp : mn ≠ .PHA := fun h => hpush1 (Or.inl h)
            have hnq : mn ≠ .PHP := fun h => hpush1 (Or.inr h)
            cases mn <;> simp only [OfficialMn] at hoff <;> try exact absurd hoff (by decide)
            all_goals
              try (first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
                         | exact absurd rfl h4 | exact absurd rfl hnp | exact absurd rfl hnq
                         | exact absurd rfl hjsr | exact absurd rfl hbrk | exact absurd rfl hntxs)
            all_goals
              simp only [exec, accOp, setA, setY, modP, wr, flag, getTa,
                StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
                bindId, pureId, rawWrite_s, branch_run_s_s, rmw_run_s_s]
              try rfl
          rw [heq]; exact ⟨Nat.le_add_right _ _, Nat.le_refl _⟩

private theorem addr_run_s_s (md : Mode) (s : Nes) : ((addr md).run s).2.s = s.s := by
  have hrm_s : ∀ (a : UInt16) (t : Nes), ((rdM a).run t).2.s = t.s := fun a t => by
    rw [rdM_run_eq_s]; exact busRead_s t a
  have hmi : ∀ (i : UInt8) (fix : Bool) (t : Nes), ((mAbsIdx i fix).run t).2.s = t.s := fun i fix t => by
    rw [mAbsIdx]
    refine bind_run_s_s fetch_run_s (fun _ t1 => ?_) t
    refine bind_run_s_s fetch_run_s (fun _ t2 => ?_) t1
    refine bind_run_s_s (hrm_s _) (fun _ t3 => ?_) t2
    split
    · refine bind_run_s_s (fun _ => rfl) (fun _ t4 => ?_) t3
      cases fix
      · rfl
      · exact hrm_s _ t4
    · rfl
  have hmy : ∀ (fix : Bool) (t : Nes), ((mIy fix).run t).2.s = t.s := fun fix t => by
    rw [mIy]
    refine bind_run_s_s fetch_run_s (fun _ t1 => ?_) t
    refine bind_run_s_s (fun u => rd_run_s u _) (fun _ t2 => ?_) t1
    refine bind_run_s_s (fun _ => rfl) (fun _ t3 => ?_) t2
    refine bind_run_s_s (fun u => rd_run_s u _) (fun _ t4 => ?_) t3
    refine bind_run_s_s (hrm_s _) (fun _ t5 => ?_) t4
    split
    · refine bind_run_s_s (fun _ => rfl) (fun _ t6 => ?_) t5
      cases fix
      · rfl
      · exact hrm_s _ t6
    · rfl
  have hmabw : ∀ t : Nes, (mAbw.run t).2.s = t.s := fun t => by
    rw [mAbw]; exact bind_run_s_s fetch_run_s (fun _ t1 => bind_run_s_s fetch_run_s (fun _ _ => rfl) t1) t
  have hmixw : ∀ t : Nes, (mIxw.run t).2.s = t.s := fun t => by
    rw [mIxw]
    refine bind_run_s_s fetch_run_s (fun _ t1 => ?_) t
    refine bind_run_s_s (hrm_s _) (fun _ t2 => ?_) t1
    refine bind_run_s_s (fun _ => rfl) (fun _ t3 => ?_) t2
    refine bind_run_s_s (fun u => rd_run_s u _) (fun _ t4 => ?_) t3
    exact bind_run_s_s (fun u => rd_run_s u _) (fun _ _ => rfl) t4
  have hmzi : ∀ (i : UInt8) (t : Nes), ((mZi i).run t).2.s = t.s := fun i t => by
    rw [mZi]; exact bind_run_s_s fetch_run_s (fun _ t1 => bind_run_s_s (hrm_s _) (fun _ _ => rfl) t1) t
  cases md <;> rw [addr]
  · exact bind_run_s_s hmabw (fun _ t1 => bind_run_s_s (fun _ => rfl) (fun a t2 => hrm_s a t2) t1) s
  · exact hmabw s
  · exact bind_run_s_s (fun _ => rfl) (fun _ t1 => hrm_s _ t1) s
  · exact bind_run_s_s (fun _ => rfl) (fun _ t1 => bind_run_s_s (hmi _ false) (fun _ t2 => bind_run_s_s (fun _ => rfl) (fun a t3 => hrm_s a t3) t2) t1) s
  · exact bind_run_s_s (fun _ => rfl) (fun _ t1 => hmi _ true t1) s
  · exact bind_run_s_s (fun _ => rfl) (fun _ t1 => hmi _ false t1) s
  · exact bind_run_s_s (fun _ => rfl) (fun _ t1 => bind_run_s_s (hmi _ false) (fun _ t2 => bind_run_s_s (fun _ => rfl) (fun a t3 => hrm_s a t3) t2) t1) s
  · exact bind_run_s_s (fun _ => rfl) (fun _ t1 => hmi _ true t1) s
  · exact bind_run_s_s (fun _ => rfl) (fun _ t1 => hmi _ false t1) s
  · exact bind_run_s_s fetch_run_s (fun _ _ => rfl) s
  · exact bind_run_s_s (fun _ => rfl) (fun _ t1 => hrm_s _ t1) s
  · refine bind_run_s_s fetch_run_s (fun _ t1 => ?_) s
    refine bind_run_s_s fetch_run_s (fun _ t2 => ?_) t1
    refine bind_run_s_s (fun u => rd_run_s u _) (fun _ t3 => ?_) t2
    exact bind_run_s_s (fun u => rd_run_s u _) (fun _ _ => rfl) t3
  · exact bind_run_s_s hmixw (fun _ t1 => bind_run_s_s (fun _ => rfl) (fun a t2 => hrm_s a t2) t1) s
  · exact hmixw s
  · exact bind_run_s_s (hmy false) (fun _ t1 => bind_run_s_s (fun _ => rfl) (fun a t2 => hrm_s a t2) t1) s
  · exact hmy true s
  · exact hmy false s
  · exact bind_run_s_s fetch_run_s (fun _ _ => rfl) s
  · exact bind_run_s_s fetch_run_s (fun _ t1 => bind_run_s_s (fun _ => rfl) (fun _ t2 => bind_run_s_s (fun _ => rfl) (fun a t3 => hrm_s a t3) t2) t1) s
  · exact bind_run_s_s fetch_run_s (fun _ _ => rfl) s
  · exact bind_run_s_s (fun _ => rfl) (fun _ t1 => bind_run_s_s (hmzi _) (fun _ t2 => bind_run_s_s (fun _ => rfl) (fun a t3 => hrm_s a t3) t2) t1) s
  · exact bind_run_s_s (fun _ => rfl) (fun _ t1 => hmzi _ t1) s
  · exact bind_run_s_s (fun _ => rfl) (fun _ t1 => bind_run_s_s (hmzi _) (fun _ t2 => bind_run_s_s (fun _ => rfl) (fun a t3 => hrm_s a t3) t2) t1) s
  · exact bind_run_s_s (fun _ => rfl) (fun _ t1 => hmzi _ t1) s

/-- **Unconditional elimination of `GlobalResidual.stepFlagpole.2.2`**: `StackClosureInv n`
already guarantees `0x13 ≤ s2.s.toNat` before any trailing NMI push (zero extra hypotheses!). -/
theorem sp_ge_13_of_stackClosure (n : Nes) (h : StackClosureInv n) :
    let s2 := ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2
    s2.nmiDelay = true → 0x13 ≤ s2.s.toNat := by
  intro s2 hdelay
  have hs := h.1
  have hsp_dc : 0xDC ≤ n.s.toNat := stackClosureInv_sp_ge_dc n h
  have hoff : OfficialMn (staticMn n.pc) = true := by
    have hpc := stackInv_pc_rom n hs
    have hf := fetch_eq_romByteAt n hpc hs.1
    have ho := stackInv_official n hs; rw [hf] at ho; exact ho
  obtain ⟨_, _, _, k, d, ct, fs, hwf, _, hle_ff, _, hnoNmi, _⟩ := h
  have hmem_arr : (n.pc, k, d) ∈ shapeTable := by
    rw [Array.mem_def]; exact shapeAt_mem_shapeTable hwf.1
  by_cases htxs : staticMn n.pc = .TXS
  · exfalso
    have ht : n.pc = 0x8009 := by
      have ht0 := Array.all_eq_true_iff_forall_mem.mp txs_only_8009_cert (n.pc, k, d) hmem_arr
      dsimp only at ht0
      have hmn_b : (staticMn n.pc == .TXS) = true := by rw [htxs]; rfl
      rw [hmn_b] at ht0
      exact beq_iff_eq.mp (by simpa using ht0)
    have hk0 : k = 0 := by
      have hs0 := pre8046_8009_cert.2.1; rw [← ht] at hs0
      have hw1 := hwf.1; rw [hs0] at hw1; exact (Prod.mk.inj (Option.some.inj hw1)).1.symm
    have hnot : ¬ InNmiNow k fs := by
      rw [hk0]; intro hin
      have hwf2 := hwf.2.2
      have hnje : inJumpEngine n.pc = false := by rw [ht]; decide
      rw [hnje] at hwf2; simp only [Bool.false_eq_true, ↓reduceIte] at hwf2
      have hfs_nil : fs = [] := by
        rw [hk0] at hwf2
        cases fs with
        | nil => rfl
        | cons fr rest => cases fr <;> simp [FramesTailWF] at hwf2
      rw [hfs_nil] at hin; simp [InNmiNow, InNmi] at hin
    have hnq : NmiQuiet n := ((hnoNmi hnot).2 (by rw [ht]; exact pre8046_8009_cert.1)).2
    have hpc_rom := stackInv_pc_rom n hs
    have hf := fetch_eq_romByteAt n hpc_rom hs.1
    have hnw : ¬ (writesMemMn opTable[(fetch.run n).1.toNat]!.1 = true) := by
      rw [hf]; change ¬ (writesMemMn (staticMn n.pc) = true)
      rw [htxs]; decide
    have ⟨hq', heq⟩ := cpuTick_nmiQuiet n hnq (by
      intro hw; exact absurd hw hnw)
    have hstep := heq hs.2.2.1
    have hq_s2 : NmiQuiet s2 := by
      have hst : (cpuTick.run n).2 = s2 := by
        rw [hstep]
        rcases hfr : StateT.run fetch n with ⟨opc, s1⟩
        have hf_eq : opc = romByteAt n.pc := by rw [hfr] at hf; exact hf
        dsimp only [s2]; rw [hfr, hf_eq]; rfl
      rw [← hst]; exact hq'
    exact absurd hdelay (by rw [hq_s2.2.2.2]; decide)
  have hs1_s : ((addr (staticMode n.pc)).run (fetch.run n).2).2.s = n.s := by
    rw [addr_run_s_s, fetch_run_s]
  have hsh_p := Array.all_eq_true_iff_forall_mem.mp shape_pull_headroom_cert (n.pc, k, d) hmem_arr
  simp only [hwf.2.1, ↓reduceIte] at hsh_p
  have hd_b := exec_sp_delta_bounds (staticMn n.pc) hoff ((addr (staticMode n.pc)).run (fetch.run n).2).2
    (by rw [hs1_s]; omega) htxs
  change 0x13 ≤ (((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2).s.toNat
  by_cases hpl : staticMn n.pc = .PLA ∨ staticMn n.pc = .PLP
  · rw [hd_b.1 hpl, hs1_s]
    have hlen_pos : 1 ≤ (ct ++ fs.flatMap Frame.bytes).length := by
      have hwf2 := hwf.2.2
      have hsh_pl : (if inJumpEngine n.pc then (n.pc == 0x8E06 || n.pc == 0x8E09)
          else decide ((k == 0 && 3 ≤ d.toNat) || 1 ≤ k.toNat)) = true := by
        rcases hpl with h1 | h1 <;> (simp only [h1] at hsh_p; exact hsh_p)
      by_cases hje : inJumpEngine n.pc = true
      · rw [hje] at hsh_pl hwf2; simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hsh_pl hwf2
        rcases hwf2 with ⟨_, _, site, len, idx, rem, rest, hfs, _, _, _, hjinv⟩
        rw [hfs]; simp only [List.flatMap_cons, List.length_append]
        have hrem_pos : rem = 2 ∨ rem = 1 := by
          rcases hsh_pl with hp6 | hp9
          · left; dsimp [JumpEnginePcInv] at hjinv; rw [hp6] at hjinv
            rcases hjinv with ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨_,hr,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩
            all_goals first | exact hr | exact absurd hc (by decide)
          · right; dsimp [JumpEnginePcInv] at hjinv; rw [hp9] at hjinv
            rcases hjinv with ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨_,hr,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩
            all_goals first | exact hr | exact absurd hc (by decide)
        rcases hrem_pos with rfl | rfl <;> (simp [Frame.bytes]; omega)
      · have hje_f : inJumpEngine n.pc = false := Bool.eq_false_iff.mpr hje
        rw [hje_f] at hsh_pl hwf2; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Bool.or_eq_true] at hsh_pl hwf2
        have hft := frames_length_pos_of_k k d ct fs hwf2
        simp only [List.length_append]
        rcases hsh_pl with h0 | hk1
        · have := hft.1 h0; omega
        · have := hft.2.1 hk1; omega
    rw [UInt8.toNat_add]; change 0x13 ≤ (n.s.toNat + 1) % 256; omega
  · by_cases hrts : staticMn n.pc = .RTS
    · rw [hd_b.2.1 hrts, hs1_s]
      have hlen_pos : 2 ≤ (ct ++ fs.flatMap Frame.bytes).length := by
        have hwf2 := hwf.2.2
        rw [hrts] at hsh_p
        change ((!inJumpEngine n.pc) && decide (1 ≤ k.toNat)) = true at hsh_p
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_p
        have hnot_je : inJumpEngine n.pc = false := Bool.eq_false_iff.mpr (by intro ht; rw [ht] at hsh_p; simp at hsh_p)
        rw [hnot_je] at hwf2; simp only [Bool.false_eq_true, ↓reduceIte] at hwf2
        have hft := frames_length_pos_of_k k d ct fs hwf2
        simp only [List.length_append]; have := hft.2.1 hsh_p.2; omega
      rw [UInt8.toNat_add]; change 0x13 ≤ (n.s.toNat + 2) % 256; omega
    · by_cases hrti : staticMn n.pc = .RTI
      · rw [hd_b.2.2.1 hrti, hs1_s]
        have hlen_pos : 3 ≤ (ct ++ fs.flatMap Frame.bytes).length := by
          have hwf2 := hwf.2.2
          rw [hrti] at hsh_p
          change ((!inJumpEngine n.pc) && decide (2 ≤ k.toNat)) = true at hsh_p
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_p
          have hnot_je : inJumpEngine n.pc = false := Bool.eq_false_iff.mpr (by intro ht; rw [ht] at hsh_p; simp at hsh_p)
          rw [hnot_je] at hwf2; simp only [Bool.false_eq_true, ↓reduceIte] at hwf2
          have hft := frames_length_pos_of_k k d ct fs hwf2
          simp only [List.length_append]; have := hft.2.2 hsh_p.2; omega
        rw [UInt8.toNat_add]; change 0x13 ≤ (n.s.toNat + 3) % 256; omega
      · have hnp : staticMn n.pc ≠ .PLA := fun h => hpl (Or.inl h)
        have hnq : staticMn n.pc ≠ .PLP := fun h => hpl (Or.inr h)
        have hb := hd_b.2.2.2 hnp hnq hrts hrti
        rw [hs1_s] at hb; omega

/-- Sharpened `AbsXWeakV2`: replaces the 2 raw `DigitsMath` sites (`$8F87, $8F91`) with the
loop-inductive `DigitsMathLoopSafe` (proved across `$8F68..$8F94` by `digitsMathLoop_step_exec`)
and keeps the 3 closed local-entry sites (`$84FA, $8F80, $B8A2`) + 15 loop-local `objOfs` sites. -/
def AbsXSafeWeakV2 (n : Nes) : Prop :=
  (n.pc = 0x84FA → n.x.toNat ≤ 0x0F) ∧
  (n.pc = 0x8F80 → n.x.toNat ≤ 0x06) ∧
  DigitsMathLoopSafe n ∧
  (n.pc = 0xB8A2 → n.x.toNat ≤ 0x04) ∧
  (n.pc ∈ absXObjOffsetSites → n.x.toNat ≤ 0x06)

theorem absXSafeWeak_of_v2 (n : Nes) (h : AbsXSafeWeakV2 n) : AbsXSafeWeak n :=
  ⟨h.1, h.2.1, addToScoreLoop_safe_of_digitsMath n h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Direct-writer obligation for `GlobalResidualV2.stepPtrHiV2`:
replaces blanket `n.pc ∉ wAllPtrHiDirectSites` (68 blocked PCs) with:
- exact value check `PtrHiWriterValOk n` at `$0001` (33) and `$0007` (31) direct stores (47/68
  now proved structurally/unconditionally/at-entry, 21/68 exact source preconditions), and
- exclusion of the 4 ROM-pointer direct writers (`$9C41, $9C56, $9CB1, $F706`, each proved in
  `PointerAndIndexInv` under caller `Y < 34` / `MusicHeaderData` / `$E8 < 0xFF`). -/
def PtrHiDirectSafeV2 (n : Nes) : Prop :=
  PtrHiWriterValOk n ∧ n.pc ∉ wIyrRomPtrDirectSites

/-- Strictly shrunk replacement for `GlobalNoAceBridge.GlobalResidual` (**8 fields**, down from **10**):
1. `tenDispatch` — 10 non-mode `checkedDispatchSites` (`$BDB1` reduced to `ram[0x71F] ≤ 8`).
2. `eightAgree` — `EightModeEntryAgree` (eliminated at all 8 entry blocks by `eightAgree_propagates_across_blocks`).
3. `absXWeakV2` — `DigitsMathLoopSafe` (proved loop-inductive across `$8F68..$8F94`) + 15 loop-local `objOfs` sites.
4. `iywWeak` — 9 `highStackIywSites`.
5. `iyrRomLoaded` — `IyrRomPtrInv` at the 39 ROM-table `nonJeIyrSites`.
6. `rootNmi` — hardware timing assumption (`NMI` only at root stack depth `k = 0`).
7. `stepMemGuards` — combines `step071F`, `stepModeState`, and `stepFlagpole` **without** the redundant
   `stepFlagpole.2.2` trailing-NMI SP clause (completely eliminated by `sp_ge_13_of_stackClosure`).
8. `stepPtrHiV2` — replaces blanket `n.pc ∉ wAllPtrHiDirectSites` (68 sites) with `PtrHiDirectSafeV2`
   plus aliasing `ptrZpIndexedSites`/`ptrAbsIndexedSites`/`highStackIywSites`. -/
structure GlobalResidualV2 (n : Nes) : Prop where
  tenDispatch : ∀ site len, (site, len) ∈ checkedDispatchSites → n.pc = site → n.a.toNat < len
  eightAgree : EightModeEntryAgree n
  absXWeakV2 : AbsXSafeWeakV2 n
  iywWeak : IywPtrSafeWeak n
  iyrRomLoaded : IyrRomPtrInv n
  rootNmi : RootNmiOnly n
  stepMemGuards :
    (n.pc ≠ 0x92B7 ∧ n.pc ≠ 0x92BF ∧
      (n.pc ∈ w071fIndexedSites ∨ n.pc ∈ highStackIywSites →
        let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
        ta < 0x2000 → (ta &&& 0x7FF).toNat ≠ 0x71F)) ∧
    (n.pc ∉ wModeStateDirectSites ∧ ModeStateResidualIdxSafe n) ∧
    (n.pc ≠ 0xDE70 ∧
      ((n.pc ∈ ptrZpIndexedSites ∨ n.pc ∈ flagpoleAbsIndexedSites ∨ n.pc ∈ highStackIywSites) →
        let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
        ta < 0x2000 → (ta &&& 0x7FF).toNat ≠ 0x10F))
  stepPtrHiV2 : PtrHiDirectSafeV2 n ∧
    ((n.pc ∈ ptrZpIndexedSites ∨ n.pc ∈ ptrAbsIndexedSites ∨ n.pc ∈ highStackIywSites) →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ ptrIdxAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat)

/-- Explicit bridge from `GlobalResidualV2` back to `GlobalResidual` (taking ONLY `n.pc ∉ wAllPtrHiDirectSites`
because `GlobalResidual.stepPtrHi` over-conservatively bans all 68 direct pointer high-byte writers,
whereas `GlobalResidualV2.stepPtrHiV2` verifies `$01/$07` writer values directly; `stepFlagpole.2.2`
and `AbsXSafeWeak` are derived unconditionally from `GlobalSafeInv` + `GlobalResidualV2`). -/
theorem globalResidual_of_v2 (n : Nes) (hg : GlobalSafeInv n) (hr : GlobalResidualV2 n)
    (hnot68 : n.pc ∉ wAllPtrHiDirectSites) :
    GlobalResidual n :=
  { tenDispatch := hr.tenDispatch
    eightAgree := hr.eightAgree
    absXWeak := absXSafeWeak_of_v2 n hr.absXWeakV2
    iywWeak := hr.iywWeak
    iyrRomLoaded := hr.iyrRomLoaded
    rootNmi := hr.rootNmi
    step071F := hr.stepMemGuards.1
    stepModeState := hr.stepMemGuards.2.1
    stepFlagpole := ⟨hr.stepMemGuards.2.2.1, hr.stepMemGuards.2.2.2, sp_ge_13_of_stackClosure n hg.1⟩
    stepPtrHi := ⟨hnot68, hr.stepPtrHiV2.2⟩ }

/-- Derives `ReducedStepSide` directly from `GlobalSafeInv` + `GlobalResidualV2` (zero `hnot68`). -/
theorem reducedStepSide_of_globalSafeInv_v2 (n : Nes) (hg : GlobalSafeInv n) (hr : GlobalResidualV2 n) :
    ReducedStepSide n :=
  reducedStepSide_of_modeStateInv_and_weak n hr.tenDispatch hg.2.2.1 hr.eightAgree
    (absXSafeWeak_of_v2 n hr.absXWeakV2) hr.iywWeak
    (iyrPtrHiSafeWeak_of_zpPtrHiSafe n ⟨hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2, hr.iyrRomLoaded⟩)
    hr.rootNmi

private theorem cpuTick_step_eq_s (n : Nes) (hf : n.frozen = false) :
    (NesMario.cpuTick.run n).2 =
      let s0 := (fetch.run n).2
      let p := opTable[(fetch.run n).1.toNat]!
      let s2 := ((exec p.1).run ((addr p.2).run s0).2).2
      if s2.nmiDelay = true then (interrupt.run s2).2 else s2 := by
  dsimp [NesMario.cpuTick]; rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [StateT.run_bind, bindId]
  change (StateT.run (do
    let p := opTable[(fetch.run n).1.toNat]!
    addr p.2; exec p.1; let x ← get; if x.nmiDelay = true then interrupt else pure ()) (fetch.run n).2).2 = _
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_get, pureId]
  dsimp only; split; rfl; rw [StateT.run_pure, pureId]

private theorem interrupt_preserves_zp_ptr_bytes (s : Nes) (hsz : s.ram.size = 2048) (t : Nat)
    (ht : t < 0x100) : (interrupt.run s).2.ram.get! t = s.ram.get! t := by
  have hp : ∀ (v : UInt8) (x : Nes), x.ram.size = 2048 →
      ((push v).run x).2.ram.size = 2048 ∧ ((push v).run x).2.ram.get! t = x.ram.get! t := by
    intro v x hx
    have hlo := (ModeStep.u8_stack_arith x.s).2.2.2.2.2.2.2.1
    have hhi := (ModeStep.u8_stack_arith x.s).2.2.2.2.2.2.2.2
    have hlt := (ModeStep.u8_stack_arith x.s).2.2.1
    have hr : ((push v).run x).2.ram = x.ram.set! (stackAddr x.s &&& 0x7FF).toNat v := by
      change (rawWrite { x with s := x.s - 1 } (stackAddr x.s) v).ram = _
      rw [rawWrite_ram, ite_eq_left hlt]
    rw [hr]
    exact ⟨by rw [ByteArray.size_set!, hx],
           ModeStep.ram_get!_set!_ne x.ram hx _ t v (by omega) (by omega)⟩
  let f : ∀ {α}, M α → Prop := fun m => ∀ x : Nes, x.ram.size = 2048 →
    (m.run x).2.ram.size = 2048 ∧ (m.run x).2.ram.get! t = x.ram.get! t
  have hbind : ∀ {α β} {m1 : M α} {m2 : α → M β}, f m1 → (∀ a, f (m2 a)) → f (m1 >>= m2) := by
    intro α β m1 m2 h1 h2 x hx
    rw [StateT.run_bind]; have r1 := h1 x hx; have r2 := h2 (StateT.run m1 x).1 (StateT.run m1 x).2 r1.1
    exact ⟨r2.1, r2.2.trans r1.2⟩
  have hreq : ∀ {α} {m : M α}, (∀ x, (m.run x).2.ram = x.ram) → f m := fun h x hx => by
    rw [h x]; exact ⟨hx, rfl⟩
  have hpu : ∀ v, f (push v) := fun v x hx => hp v x hx
  have hinter : f interrupt := by
    dsimp [interrupt]
    refine hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun x => rd_run_ram x _) fun _ => ?_
    refine hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun x => rd_run_ram x _) fun _ => ?_
    refine hbind (hreq fun _ => rfl) fun _ => hbind (hpu _) fun _ => hbind (hpu _) fun _ => ?_
    refine hbind (hreq fun _ => rfl) fun _ => ?_
    split
    · refine hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun _ => rfl) fun _ => hbind (hpu _) fun _ => ?_
      exact hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun x => rd_run_ram x _) fun _ =>
        hbind (hreq fun x => rd_run_ram x _) fun _ => hreq fun _ => rfl
    · refine hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun _ => rfl) fun _ => ?_
      refine hbind (hpu _) fun _ => hbind (hreq fun _ => rfl) fun _ => ?_
      exact hbind (hreq fun x => rd_run_ram x _) fun _ => hbind (hreq fun x => rd_run_ram x _) fun _ => hreq fun _ => rfl
  exact (hinter s hsz).2

/-- Single-tick `cpuTick` preservation of `$01, $07 ∉ {0x3F, 0x40}` and `$E8/$EA/$F6` across
**ALL 64/64** direct writers in `w0001DirectSites ∪ w0007DirectSites` under `StackInv n` alone
(works even if `dmaPending` or `nmiDelay` triggers!). -/
theorem cpuTick_preserves_01_07_at_all64_stackInv (n : Nes) (h : StackInv n)
    (hmem : n.pc ∈ w0001DirectSites ∨ n.pc ∈ w0007DirectSites)
    (hval : PtrHiWriterValOk n)
    (hs1 : n.ram.get! 0x01 ≠ 0x3F ∧ n.ram.get! 0x01 ≠ 0x40)
    (hs7 : n.ram.get! 0x07 ≠ 0x3F ∧ n.ram.get! 0x07 ≠ 0x40) :
    let m := (cpuTick.run n).2
    m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40 ∧
    m.ram.get! 0x07 ≠ 0x3F ∧ m.ram.get! 0x07 ≠ 0x40 ∧
    m.ram.get! 0xE8 = n.ram.get! 0xE8 ∧
    m.ram.get! 0xEA = n.ram.get! 0xEA ∧
    m.ram.get! 0xF6 = n.ram.get! 0xF6 := by
  have hp := ptrHiPartitionV2_true; dsimp only [checkPtrHiPartitionV2] at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h01All⟩, _⟩, h07All⟩, h8721⟩, he380⟩, he702⟩, hefe7⟩
  have hpc_rom := stackInv_pc_rom n h
  have hend := stackInv_pc_end_lt n h
  have hsz := h.2.1
  have hf_eq : (fetch.run n).1 = romByteAt n.pc := fetch_eq_romByteAt n hpc_rom h.1
  have hstep := cpuTick_step_eq_s n h.2.2.1
  dsimp only at hstep
  have hram_after_exec :
      let p := opTable[(fetch.run n).1.toNat]!
      let s2 := ((exec p.1).run ((addr p.2).run (fetch.run n).2).2).2
      s2.ram.size = 2048 ∧
      s2.ram.get! 0x01 ≠ 0x3F ∧ s2.ram.get! 0x01 ≠ 0x40 ∧
      s2.ram.get! 0x07 ≠ 0x3F ∧ s2.ram.get! 0x07 ≠ 0x40 ∧
      s2.ram.get! 0xE8 = n.ram.get! 0xE8 ∧
      s2.ram.get! 0xEA = n.ram.get! 0xEA ∧
      s2.ram.get! 0xF6 = n.ram.get! 0xF6 := by
    have hmn_st : opTable[(fetch.run n).1.toNat]!.1 = staticMn n.pc := by rw [hf_eq]; rfl
    have hmd_st : opTable[(fetch.run n).1.toNat]!.2 = staticMode n.pc := by rw [hf_eq]; rfl
    have hst_pair : opTable[(fetch.run n).1.toNat]! = (staticMn n.pc, staticMode n.pc) := Prod.ext hmn_st hmd_st
    dsimp only; rw [hst_pair]
    obtain ⟨s1, hs1_def⟩ : ∃ x, ((addr (staticMode n.pc)).run (fetch.run n).2).2 = x := ⟨_, rfl⟩
    rw [hs1_def]
    have hs1_ram : s1.ram = n.ram := by rw [← hs1_def, addr_run_ram, fetch_run_ram]
    have hs1_a : s1.a = n.a := by rw [← hs1_def, addr_run_a, fetch_run_a]
    have hs1_x : s1.x = n.x := by rw [← hs1_def, addr_run_x, fetch_run_x]
    have hs1_y : s1.y = n.y := by rw [← hs1_def, addr_run_y, fetch_run_y]
    have hzp_store : ∀ (zp : UInt8) (hm : staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr)
        (hzp : romByteAt (n.pc + 1) = zp)
        (hop : romByteAt n.pc = 0x85 ∨ romByteAt n.pc = 0x86 ∨ romByteAt n.pc = 0x84),
        let v := if romByteAt n.pc == 0x85 then n.a else if romByteAt n.pc == 0x86 then n.x else n.y
        ((exec (staticMn n.pc)).run s1).2.ram = n.ram.set! zp.toNat v := fun zp hm hzp hop => by
      have hta : s1.ta = zp.toUInt16 := by
        rw [← hs1_def]
        rcases hm with h1 | h1
        · rw [h1, postFetch_addr_zpw_ta n h.1 hpc_rom (by simpa [h1] using hend), hzp]
        · rw [h1, postFetch_addr_zpr_ta n h.1 hpc_rom (by simpa [h1] using hend), hzp]
      have hlt := ModeStep.u8_toUInt16_lt_2000 zp
      rcases hop with h85 | h86 | h84
      · have hmn : staticMn n.pc = .STA := by dsimp [staticMn]; rw [h85]; exact congrArg Prod.fst (extraOp_of_mem_s (opc := 0x85) (mn := .STA) (md := .zpw) (by simp [extraOpsS]))
        rw [hmn]; change (rawWrite s1 s1.ta s1.a).ram = _
        rw [rawWrite_ram, hta, ite_eq_left hlt, ModeStep.u8_toUInt16_and_7FF, hs1_ram, hs1_a]; simp [h85]
      · have hmn : staticMn n.pc = .STX := by dsimp [staticMn]; rw [h86]; exact congrArg Prod.fst (extraOp_of_mem_s (opc := 0x86) (mn := .STX) (md := .zpw) (by simp [extraOpsS]))
        rw [hmn]; change (rawWrite s1 s1.ta s1.x).ram = _
        rw [rawWrite_ram, hta, ite_eq_left hlt, ModeStep.u8_toUInt16_and_7FF, hs1_ram, hs1_x]; simp [h86]
      · have hmn : staticMn n.pc = .STY := by dsimp [staticMn]; rw [h84]; exact congrArg Prod.fst (extraOp_of_mem_s (opc := 0x84) (mn := .STY) (md := .zpw) (by simp [extraOpsS]))
        rw [hmn]; change (rawWrite s1 s1.ta s1.y).ram = _
        rw [rawWrite_ram, hta, ite_eq_left hlt, ModeStep.u8_toUInt16_and_7FF, hs1_ram, hs1_y]; simp [h84]
    have hzp_rmw : ∀ (zp : UInt8) (hm : staticMode n.pc = .zpr) (hzp : romByteAt (n.pc + 1) = zp)
        (isInc : Bool) (hop : romByteAt n.pc = if isInc then 0xE6 else 0xC6),
        ((exec (staticMn n.pc)).run s1).2.ram =
          n.ram.set! zp.toNat (if isInc then n.ram.get! zp.toNat + 1 else n.ram.get! zp.toNat - 1) :=
      fun zp hm hzp isInc hop => by
      have hta : s1.ta = zp.toUInt16 := by
        rw [← hs1_def, hm, postFetch_addr_zpr_ta n h.1 hpc_rom (by simpa [hm] using hend), hzp]
      have hlt := ModeStep.u8_toUInt16_lt_2000 zp
      have hrm : s1.rm = n.ram.get! zp.toNat := by
        have hbind : addr .zpr = (addr .zpw >>= fun _ => do let a ← getTa; rdM a) := rfl
        rw [← hs1_def, hm, hbind, StateT.run_bind, bindId]
        have hz_ta := postFetch_addr_zpw_ta n h.1 hpc_rom (by
          have := hend; rw [hm] at this; exact this)
        have hz_ram : ((addr .zpw).run (fetch.run n).2).2.ram = n.ram := by rw [addr_run_ram, fetch_run_ram]
        change (rdM ((addr .zpw).run (fetch.run n).2).2.ta |>.run ((addr .zpw).run (fetch.run n).2).2).2.rm = _
        rw [rdM_run_eq_s]; dsimp only
        rw [hz_ta, hzp, busRead_ram_val _ _ hlt, hz_ram, ModeStep.u8_toUInt16_and_7FF]
      cases isInc
      · simp only [Bool.false_eq_true, ↓reduceIte] at hop ⊢
        have hmn : staticMn n.pc = .DEC := by dsimp [staticMn]; rw [hop]; exact congrArg Prod.fst (extraOp_of_mem_s (opc := 0xC6) (mn := .DEC) (md := .zpr) (by simp [extraOpsS]))
        rw [hmn]; have := Bounds.rmw_ram_eq (fun v _ => (v - 1, none)) s1 (by rw [hs1_ram, hsz])
        change ((rmw (fun v _ => (v - 1, none))).run s1).2.ram = _
        rw [this, hta, ite_eq_left hlt, ModeStep.u8_toUInt16_and_7FF, hs1_ram, hrm]
      · simp only [↓reduceIte] at hop ⊢
        have hmn : staticMn n.pc = .INC := by dsimp [staticMn]; rw [hop]; exact congrArg Prod.fst (extraOp_of_mem_s (opc := 0xE6) (mn := .INC) (md := .zpr) (by simp [extraOpsS]))
        rw [hmn]; have := Bounds.rmw_ram_eq (fun v _ => (v + 1, none)) s1 (by rw [hs1_ram, hsz])
        change ((rmw (fun v _ => (v + 1, none))).run s1).2.ram = _
        rw [this, hta, ite_eq_left hlt, ModeStep.u8_toUInt16_and_7FF, hs1_ram, hrm]
    rcases hmem with hm1 | hm7
    · have hi := List.all_eq_true.mp h01All n.pc hm1
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hi
      have hv1 := hval.1 hm1
      by_cases h87 : n.pc = 0x8721
      · rw [ite_eq_left h87] at hv1
        have hmd : staticMode n.pc = .zpr := by
          dsimp [staticMode]; rw [h87, h8721]
          exact congrArg Prod.snd (extraOp_of_mem_s (opc := 0xE6) (mn := .INC) (md := .zpr) (by simp [extraOpsS]))
        have hr := hzp_rmw 0x01 hmd hi.1.2 true (by rw [h87]; exact h8721)
        rw [hr, show (1 : UInt8).toNat = 1 by rfl]
        have hne1 : n.ram.get! 1 + 1 ≠ 0x3F ∧ n.ram.get! 1 + 1 ≠ 0x40 :=
          ⟨fun he => hv1.1 (UInt8.toNat.inj (by have h1 := congrArg UInt8.toNat he; rw [UInt8.toNat_add] at h1; have hlt := (n.ram.get! 1).toNat_lt; change ((n.ram.get! 1).toNat + 1) % 256 = 0x3F at h1; change (n.ram.get! 1).toNat = 0x3E; omega)),
           fun he => hv1.2 (UInt8.toNat.inj (by have h1 := congrArg UInt8.toNat he; rw [UInt8.toNat_add] at h1; have hlt := (n.ram.get! 1).toNat_lt; change ((n.ram.get! 1).toNat + 1) % 256 = 0x40 at h1; change (n.ram.get! 1).toNat = 0x3F; omega))⟩
        exact ⟨by rw [ByteArray.size_set!, hsz],
          by rw [ModeStep.ram_get!_set!_eq _ hsz 1 _ (by omega)]; exact hne1.1,
          by rw [ModeStep.ram_get!_set!_eq _ hsz 1 _ (by omega)]; exact hne1.2,
          by rw [ModeStep.ram_get!_set!_ne _ hsz 1 7 _ (by omega) (by decide)]; exact hs7.1,
          by rw [ModeStep.ram_get!_set!_ne _ hsz 1 7 _ (by omega) (by decide)]; exact hs7.2,
          by rw [ModeStep.ram_get!_set!_ne _ hsz 1 0xE8 _ (by omega) (by decide)],
          by rw [ModeStep.ram_get!_set!_ne _ hsz 1 0xEA _ (by omega) (by decide)],
          by rw [ModeStep.ram_get!_set!_ne _ hsz 1 0xF6 _ (by omega) (by decide)]⟩
      · rw [ite_eq_right h87] at hv1
        have hmd : staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr := by
          rcases hi.1.1 with h1 | h1
          · exact Or.inl (mode_eq_s h1)
          · exact Or.inr (mode_eq_s h1)
        have hopc : romByteAt n.pc = 0x85 ∨ romByteAt n.pc = 0x86 ∨ romByteAt n.pc = 0x84 := by
          rcases hi.2 with ((h1 | h1) | h1) | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h1)
          · exact absurd h1 h87
        have hr := hzp_store 0x01 hmd hi.1.2 hopc; dsimp only at hr; rw [hr, show (1 : UInt8).toNat = 1 by rfl]
        exact ⟨by rw [ByteArray.size_set!, hsz],
          by rw [ModeStep.ram_get!_set!_eq _ hsz 1 _ (by omega)]; exact hv1.1,
          by rw [ModeStep.ram_get!_set!_eq _ hsz 1 _ (by omega)]; exact hv1.2,
          by rw [ModeStep.ram_get!_set!_ne _ hsz 1 7 _ (by omega) (by decide)]; exact hs7.1,
          by rw [ModeStep.ram_get!_set!_ne _ hsz 1 7 _ (by omega) (by decide)]; exact hs7.2,
          by rw [ModeStep.ram_get!_set!_ne _ hsz 1 0xE8 _ (by omega) (by decide)],
          by rw [ModeStep.ram_get!_set!_ne _ hsz 1 0xEA _ (by omega) (by decide)],
          by rw [ModeStep.ram_get!_set!_ne _ hsz 1 0xF6 _ (by omega) (by decide)]⟩
    · have hi := List.all_eq_true.mp h07All n.pc hm7
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hi
      have hv7 := hval.2 hm7
      by_cases hdec : n.pc = 0xE380 ∨ n.pc = 0xE702 ∨ n.pc = 0xEFE7
      · rw [ite_eq_left hdec] at hv7
        have hmd : staticMode n.pc = .zpr := by
          have hc6 : romByteAt n.pc = 0xC6 := by
            rcases hdec with h1 | h1 | h1
            · rw [h1]; exact he380
            · rw [h1]; exact he702
            · rw [h1]; exact hefe7
          dsimp [staticMode]; rw [hc6]
          exact congrArg Prod.snd (extraOp_of_mem_s (opc := 0xC6) (mn := .DEC) (md := .zpr) (by simp [extraOpsS]))
        have hop_d : romByteAt n.pc = 0xC6 := by
          rcases hdec with h1 | h1 | h1
          · rw [h1]; exact he380
          · rw [h1]; exact he702
          · rw [h1]; exact hefe7
        have hr := hzp_rmw 0x07 hmd hi.1.2 false hop_d; rw [hr, show (7 : UInt8).toNat = 7 by rfl]
        have hne7 : n.ram.get! 7 - 1 ≠ 0x3F ∧ n.ram.get! 7 - 1 ≠ 0x40 :=
          ⟨fun he => hv7.1 (UInt8.toNat.inj (by have h1 := congrArg UInt8.toNat he; rw [UInt8.toNat_sub] at h1; have hlt := (n.ram.get! 7).toNat_lt; change (256 - 1 + (n.ram.get! 7).toNat) % 256 = 0x3F at h1; change (n.ram.get! 7).toNat = 0x40; omega)),
           fun he => hv7.2 (UInt8.toNat.inj (by have h1 := congrArg UInt8.toNat he; rw [UInt8.toNat_sub] at h1; have hlt := (n.ram.get! 7).toNat_lt; change (256 - 1 + (n.ram.get! 7).toNat) % 256 = 0x40 at h1; change (n.ram.get! 7).toNat = 0x41; omega))⟩
        exact ⟨by rw [ByteArray.size_set!, hsz],
          by rw [ModeStep.ram_get!_set!_ne _ hsz 7 1 _ (by omega) (by decide)]; exact hs1.1,
          by rw [ModeStep.ram_get!_set!_ne _ hsz 7 1 _ (by omega) (by decide)]; exact hs1.2,
          by rw [ModeStep.ram_get!_set!_eq _ hsz 7 _ (by omega)]; exact hne7.1,
          by rw [ModeStep.ram_get!_set!_eq _ hsz 7 _ (by omega)]; exact hne7.2,
          by rw [ModeStep.ram_get!_set!_ne _ hsz 7 0xE8 _ (by omega) (by decide)],
          by rw [ModeStep.ram_get!_set!_ne _ hsz 7 0xEA _ (by omega) (by decide)],
          by rw [ModeStep.ram_get!_set!_ne _ hsz 7 0xF6 _ (by omega) (by decide)]⟩
      · rw [ite_eq_right hdec] at hv7
        have hmd : staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr := by
          rcases hi.1.1 with h1 | h1
          · exact Or.inl (mode_eq_s h1)
          · exact Or.inr (mode_eq_s h1)
        have hopc : romByteAt n.pc = 0x85 ∨ romByteAt n.pc = 0x86 ∨ romByteAt n.pc = 0x84 := by
          rcases hi.2 with ((((h1 | h1) | h1) | h1) | h1) | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h1)
          · exact absurd (Or.inl h1) hdec
          · exact absurd (Or.inr (Or.inl h1)) hdec
          · exact absurd (Or.inr (Or.inr h1)) hdec
        have hr := hzp_store 0x07 hmd hi.1.2 hopc; dsimp only at hr; rw [hr, show (7 : UInt8).toNat = 7 by rfl]
        exact ⟨by rw [ByteArray.size_set!, hsz],
          by rw [ModeStep.ram_get!_set!_ne _ hsz 7 1 _ (by omega) (by decide)]; exact hs1.1,
          by rw [ModeStep.ram_get!_set!_ne _ hsz 7 1 _ (by omega) (by decide)]; exact hs1.2,
          by rw [ModeStep.ram_get!_set!_eq _ hsz 7 _ (by omega)]; exact hv7.1,
          by rw [ModeStep.ram_get!_set!_eq _ hsz 7 _ (by omega)]; exact hv7.2,
          by rw [ModeStep.ram_get!_set!_ne _ hsz 7 0xE8 _ (by omega) (by decide)],
          by rw [ModeStep.ram_get!_set!_ne _ hsz 7 0xEA _ (by omega) (by decide)],
          by rw [ModeStep.ram_get!_set!_ne _ hsz 7 0xF6 _ (by omega) (by decide)]⟩
  rw [hstep]
  dsimp only
  split
  · have hsz2 := hram_after_exec.1
    change (interrupt.run _).2.ram.get! 1 ≠ 0x3F ∧ (interrupt.run _).2.ram.get! 1 ≠ 0x40 ∧
      (interrupt.run _).2.ram.get! 7 ≠ 0x3F ∧ (interrupt.run _).2.ram.get! 7 ≠ 0x40 ∧
      (interrupt.run _).2.ram.get! 0xE8 = n.ram.get! 0xE8 ∧
      (interrupt.run _).2.ram.get! 0xEA = n.ram.get! 0xEA ∧
      (interrupt.run _).2.ram.get! 0xF6 = n.ram.get! 0xF6
    rw [interrupt_preserves_zp_ptr_bytes _ hsz2 1 (by decide),
        interrupt_preserves_zp_ptr_bytes _ hsz2 7 (by decide),
        interrupt_preserves_zp_ptr_bytes _ hsz2 0xE8 (by decide),
        interrupt_preserves_zp_ptr_bytes _ hsz2 0xEA (by decide),
        interrupt_preserves_zp_ptr_bytes _ hsz2 0xF6 (by decide)]
    exact hram_after_exec.2
  · exact hram_after_exec.2

/-- Direct single-tick preservation of `GlobalSafeInv` under `GlobalResidualV2` (zero `hnot68`!
Directly discharges ALL 64 `$01`/`$07` direct writers via `cpuTick_preserves_01_07_at_all64_stackInv`
and eliminates `stepFlagpole.2.2` via `sp_ge_13_of_stackClosure`). -/
theorem globalSafeInv_step_of_residualV2 (n : Nes) (hg : GlobalSafeInv n) (hr : GlobalResidualV2 n) :
    GlobalSafeInv (NesMario.cpuTick.run n).2 := by
  have hred := reducedStepSide_of_globalSafeInv_v2 n hg hr
  have hsc' := stackClosureInv_cpuTick n hg.1 hred
  have h71f_eq := stackClosure_preserves_071F_outside n hg.1
    hr.stepMemGuards.1.1 hr.stepMemGuards.1.2.1 hr.stepMemGuards.1.2.2
  have hm' := cpuTick_preserves_modeStateInv_of_ranges n hg.1.1
    hr.stepMemGuards.2.1.1 hr.stepMemGuards.2.1.2 hg.2.2.1
  have hsp : 0xDC ≤ n.s.toNat := stackClosureInv_sp_ge_dc n hg.1
  have hf' := cpuTick_preserves_flagpoleScoreInv_outside n hg.1.1 (by omega)
    (sp_ge_13_of_stackClosure n hg.1) hr.stepMemGuards.2.2.1 hr.stepMemGuards.2.2.2 hg.2.2.2.1
  have hptr' :
      let m := (NesMario.cpuTick.run n).2
      IyrRomPtrBootOrRom m ∧ m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40 ∧
      m.ram.get! 0x07 ≠ 0x3F ∧ m.ram.get! 0x07 ≠ 0x40 := by
    by_cases hw0107 : n.pc ∈ w0001DirectSites ∨ n.pc ∈ w0007DirectSites
    · have h64 := cpuTick_preserves_01_07_at_all64_stackInv n hg.1.1 hw0107
        hr.stepPtrHiV2.1.1 ⟨hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1⟩ ⟨hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2⟩
      exact ⟨⟨by rw [h64.2.2.2.2.1]; exact hg.2.2.2.2.1.1,
              by rw [h64.2.2.2.2.2.1]; exact hg.2.2.2.2.1.2.1,
              by rw [h64.2.2.2.2.2.2]; exact hg.2.2.2.2.1.2.2⟩,
             h64.1, h64.2.1, h64.2.2.1, h64.2.2.2.1⟩
    · have hnot68 : n.pc ∉ wAllPtrHiDirectSites := by
        simp only [wAllPtrHiDirectSites, List.mem_append]
        rintro ((h1 | h7) | hi)
        · exact hw0107 (Or.inl h1)
        · exact hw0107 (Or.inr h7)
        · exact hr.stepPtrHiV2.1.2 hi
      have hr1 := globalResidual_of_v2 n hg hr hnot68
      have hst1 := globalSafeInv_step_of_residuals n hg hr1
      exact ⟨hst1.2.2.2.2.1, hst1.2.2.2.2.2.1, hst1.2.2.2.2.2.2.1,
             hst1.2.2.2.2.2.2.2.1, hst1.2.2.2.2.2.2.2.2⟩
  exact ⟨hsc', by rw [h71f_eq]; exact hg.2.1, hm', hf', hptr'.1, hptr'.2.1, hptr'.2.2.1, hptr'.2.2.2.1, hptr'.2.2.2.2⟩

/-- Inductive `k`-tick corollary from `smbBootState` under `GlobalResidualV2` (zero `hnot68`). -/
theorem globalSafeInv_tickN_of_residualV2 (k : Nat)
    (hr : ∀ i < k, GlobalResidualV2 (Bounds.tickN i smbBootState)) :
    GlobalSafeInv (Bounds.tickN k smbBootState) := by
  induction k with
  | zero => rw [tickN_zero]; exact globalSafeInv_boot
  | succ m ih =>
    have hprev := ih fun i hi => hr i (Nat.lt_succ_of_lt hi)
    have hlast := hr m (Nat.lt_succ_self m)
    have hstep := globalSafeInv_step_of_residualV2 (Bounds.tickN m smbBootState) hprev hlast
    have heq : Bounds.tickN (m + 1) smbBootState = (NesMario.cpuTick.run (Bounds.tickN m smbBootState)).2 := by
      have : ∀ (j : Nat) (s : Nes), Bounds.tickN (j + 1) s = (NesMario.cpuTick.run (Bounds.tickN j s)).2 := by
        intro j; induction j with
        | zero => intro s; rw [tickN_succ, tickN_zero, tickN_zero]
        | succ r ihr => intro s; rw [tickN_succ, ihr, ← tickN_succ]
      exact this m smbBootState
    rw [heq]; exact hstep

end NesMario.Proofs

#print axioms NesMario.Proofs.ptrHiPartitionV2_true
#print axioms NesMario.Proofs.all8DispatchHiGe80_true
#print axioms NesMario.Proofs.newCallerCerts_true
#print axioms NesMario.Proofs.writer_8989_01_attrib_exec
#print axioms NesMario.Proofs.attrib_add8_loop_safe
#print axioms NesMario.Proofs.writer_bbd7_01_const3_exec
#print axioms NesMario.Proofs.writer_c4d1_01_and03_exec
#print axioms NesMario.Proofs.writer_c730_01_enemyid_exec
#print axioms NesMario.Proofs.writer_ce9a_01_firebar_exec
#print axioms NesMario.Proofs.writer_d576_d580_01_nt_exec
#print axioms NesMario.Proofs.writer_88d0_01_drawmt_exec
#print axioms NesMario.Proofs.writer_9809_07_castle_split_exec
#print axioms NesMario.Proofs.writer_bfe9_07_alteryp_exec
#print axioms NesMario.Proofs.writer_efbe_07_renderplayer_exec
#print axioms NesMario.Proofs.writer_8e14_07_jumpengine_exec
#print axioms NesMario.Proofs.cpuTick_preserves_01_07_at_all64_writers
#print axioms NesMario.Proofs.wPtrHiCond21_exec
#print axioms NesMario.Proofs.writer_cond_computed_examples_exec
#print axioms NesMario.Proofs.eightBlockCfgCert_true
#print axioms NesMario.Proofs.eightAgree_propagates_across_blocks
#print axioms NesMario.Proofs.digitsMathLoopCert_true
#print axioms NesMario.Proofs.digitsMathLoop_step_exec
#print axioms NesMario.Proofs.objOffset_15_cert_true
#print axioms NesMario.Proofs.absXObjOffset15_safe_of_le6
#print axioms NesMario.Proofs.sp_ge_13_of_stackClosure
#print axioms NesMario.Proofs.globalResidual_of_v2
#print axioms NesMario.Proofs.reducedStepSide_of_globalSafeInv_v2
#print axioms NesMario.Proofs.globalSafeInv_step_of_residualV2
#print axioms NesMario.Proofs.globalSafeInv_tickN_of_residualV2
