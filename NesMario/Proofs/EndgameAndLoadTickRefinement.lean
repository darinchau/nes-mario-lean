import NesMario.Proofs.PhysicsTickRefinement
import NesMario.Bounds.FrameRuleGrid
import NesMario.Endgame.EndLevelCoupling

/-!
# Direct `NesMario.cpuTick` Refinement of Endgame & Load Subroutines (`EndgameAndLoadTickRefinement`)

Proves exact 6502 execution theorems directly from `NesMario.cpuTick` + `NesMario.smbPrg` (under
explicit `LocalClean`, i.e., `prg = smbPrg`, `frozen = false`, `dmaPending = false`, `NmiQuiet`):

1. **`ResetSpritesAndScreenTimer` / `ResetScreenTimer` (`$889D..$88AD`) + `MoveAllSpritesOffscreen` (`$8220..$8230`)**:
   - `resetScreenTimer_exec` (`$88A5 → $88AD`, called by `ScreenRoutines` Subtask 6 `DisplayIntermediate`
     at `$86CA`): arms `ScreenTimer ($07A0) := 7` and increments `ScreenRoutineTask ($073C)` by `1`.
   - `resetSpritesAndScreenTimer_wait_exec` (`$889D → $88AD`, `ScreenRoutines` Subtasks 5 & 7):
     when `ScreenTimer ($07A0) ≠ 0`, holds both `$07A0` and `$073C` unchanged.
   - `moveAllSpritesOffscreen_exec` (`$8220 → $8230`) and `resetSpritesAndScreenTimer_fire_exec`
     (`$889D → $88AD` when `ScreenTimer = 0`): hides all 64 OAM sprites (`$0200, $0204, …, $02FC := 0xF8`),
     arms `ScreenTimer ($07A0) := 7`, and advances `ScreenRoutineTask ($073C)` by `1`.
   - `screenTimerLoadT1_bridge`: bridges `ResetScreenTimer` (`$07A0 := 7`) + `PhysicsTickRefinement.decTimers_*`
     to `FrameRuleGrid.screenTimerLoadT1` (`c1 + sArm + 143`).
2. **`StarFlagTaskControl` (`0 → 1 → 2 → 3 → 4`)**:
   - `starFlag_task0_to_1_exec` (`$B2E9 → $B2F1`): `PlayerEndLevel` increments `StarFlagTaskControl` `0 → 1`
     (and leaves it unchanged if already nonzero).
   - `gameTimerFireworks_exec` (`$D2F2 → $D311`): Task 1 sets `FireworksCounter ($06D7)` (`1 / 3 / 6 / 0xFF`),
     `Enemy_State,X ($1E + X)` (`5 / 3 / 0`), and increments `StarFlagTaskControl ($0746)` (`1 → 2`).
   - `awardGameTimerPoints_zero_exec` / `awardGameTimerPoints_nonzero_exec` (`$D312 → $D311` / `$D31D`):
     Task 2 branches to `IncrementSFTask1` (`$D30E`, `2 → 3`) iff all three `GameTimerDisplay` digits
     (`$07F8, $07F9, $07FA`) are zero.
   - `raiseFlagSetoffFworks_dec_exec` / `raiseFlagSetoffFworks_setoff_exec` (`$D34E → $D365` / `$D359`),
     `setoffF_exec` (`$D359 → $D396` / `$D365`), `drawFlagSetTimer_inc_exec` (`$D399 → $D3A1`), and
     `raiseFlag_32frames_bridge`: Task 3 decrements `Enemy_Y_Position,X ($CF + X)` by `1`/frame while
     `≥ 0x72`, branches to `SetoffF` once `< 0x72`, and advances `StarFlagTaskControl` `3 → 4` while
     setting `EnemyIntervalTimer,X ($0796 + X) := 6`, refining `EndLevelCoupling.flagRaiseStep` (`32`
     frames from `0x90` to `0x71` plus transition).

*(Task 4 `DelayToAreaEnd` `$D3A5..$D3AF` / `$D39E..$D3A1` is already refined in
`PhysicsTickRefinement.delayToAreaEnd_exec`.)*
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option Elab.async false

namespace NesMario.Proofs.EndgameLoadTick

open NesMario NesMario.Static NesMario.Bounds

/-! ## Section 1: Minimal `LocalClean` Opcode Helpers -/

private theorem ppu3pre_frozen_e (n : Nes) : (ppu3pre n).frozen = n.frozen := by
  rw [ppu3pre, Ppu_tick_frozen, Ppu_tick_frozen]
private theorem ppu3pre_dmaPending_e (n : Nes) : (ppu3pre n).dmaPending = n.dmaPending := by
  rw [ppu3pre, Ppu_tick_dmaPending, Ppu_tick_dmaPending]

private theorem busRead_frozen_ne_e (n : Nes) (hd : n.dmaPending = false) (a : UInt16) (ha : a ≠ 0x4015) :
    (busRead n a).1.frozen = n.frozen := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_frozen]
    have h1 := readCpu_frozen_ne (ppu3pre (apuTick n)) a ha; rw [hrc] at h1
    simpa [ppu3pre_frozen_e, apuTick] using h1

private theorem busRead_dmaPending_pres_e (n : Nes) (hd : n.dmaPending = false) (a : UInt16) :
    (busRead n a).1.dmaPending = false := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_dmaPending]
    have h1 := readCpu_dmaPending (ppu3pre (apuTick n)) a; rw [hrc] at h1
    simpa [ppu3pre_dmaPending_e, apuTick, hd] using h1

private theorem fetch_clean_e (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hf : n.frozen = false) (hd : n.dmaPending = false) :
    (fetch.run n).1 = romByteAt n.pc ∧ (fetch.run n).2.pc = n.pc + 1 ∧
    (fetch.run n).2.prg = smbPrg ∧ (fetch.run n).2.frozen = false ∧
    (fetch.run n).2.dmaPending = false := by
  refine ⟨fetch_eq_romByteAt n hpc hprg, fetch_run_pc n, (fetch_run_prg n).trans hprg, ?_, ?_⟩
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.frozen = false
    rw [busRead_frozen_ne_e { n with pc := n.pc + 1 } hd n.pc (ModeStep.ne_4015_of_ge_8000 hpc)]; exact hf
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.dmaPending = false
    exact busRead_dmaPending_pres_e { n with pc := n.pc + 1 } hd n.pc

private theorem rawWrite_frozen_ne_e (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4015) :
    (rawWrite n a v).frozen = n.frozen := by
  rw [rawWrite]; dsimp [poll]; rw [Ppu_tick_frozen, writeCpu_frozen_ne _ a v ha, ppu3pre_frozen_e]; rfl

private theorem rawWrite_dmaPending_ne_e (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4014) :
    (rawWrite n a v).dmaPending = n.dmaPending := by
  rw [rawWrite]; dsimp [poll]; rw [Ppu_tick_dmaPending, writeCpu_dmaPending_ne _ a v ha, ppu3pre_dmaPending_e]; rfl

private theorem rawWrite_ram_lt_e (n : Nes) (a : UInt16) (v : UInt8) (ha : a < 0x2000) :
    (rawWrite n a v).ram = n.ram.set! (a &&& 0x7FF).toNat v := by
  rw [rawWrite_ram, ite_eq_left ha]

private theorem mode_eq_e {a b : Mode} (h : (a == b) = true) : a = b := by
  cases b <;> cases a <;> first | rfl | contradiction

private theorem op_pair_eq_e {a b : Mn} {c d : Mode}
    (ha : (a == b) = true) (hc : (c == d) = true) : (a, c) = (b, d) := by
  have h1 : a = b := by cases b <;> cases a <;> first | rfl | contradiction
  exact Prod.ext h1 (mode_eq_e hc)

private def extraOpsE : List (UInt8 × Mn × Mode) :=
  [(0x0D, .ORA, .abr), (0x2C, .BIT, .abr), (0x30, .BMI, .rel),
   (0x94, .STY, .zxw), (0x99, .STA, .ayw), (0x9D, .STA, .axw),
   (0xB5, .LDA, .zxr), (0xC8, .INY, .imp), (0xD6, .DEC, .zxr)]

private theorem extraOpsE_check :
    (extraOpsE.all fun (opc, mn, md) =>
      opTable[opc.toNat]!.fst == mn && opTable[opc.toNat]!.snd == md) = true := by
  native_decide

private theorem extraOp_of_mem_e {opc : UInt8} {mn : Mn} {md : Mode}
    (hm : (opc, mn, md) ∈ extraOpsE) : opTable[opc.toNat]! = (mn, md) := by
  have h := List.all_eq_true.mp extraOpsE_check (opc, mn, md) hm
  simp only [Bool.and_eq_true] at h
  rcases hp : opTable[opc.toNat]! with ⟨x, y⟩
  rw [hp] at h
  exact op_pair_eq_e h.1 h.2

private theorem setNZ_Z_iff_e (p v : UInt8) : (setNZ p v &&& Flag.Z != 0) = (v == 0) := by
  have hc : ((List.range 256).all fun i => (List.range 256).all fun j =>
    ((setNZ i.toUInt8 j.toUInt8 &&& Flag.Z != 0) == (j.toUInt8 == 0))) = true := by native_decide
  have h1 := List.all_eq_true.mp hc p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  have h2 := List.all_eq_true.mp h1 v.toNat (List.mem_range.mpr v.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8, ModeStep.toNat_toUInt8] at h2; exact beq_iff_eq.mp h2

private theorem setNZ_N_iff_e (p v : UInt8) : (setNZ p v &&& Flag.N != 0) = decide (0x80 ≤ v.toNat) := by
  have hc : ((List.range 256).all fun i => (List.range 256).all fun j =>
    ((setNZ i.toUInt8 j.toUInt8 &&& Flag.N != 0) == decide (0x80 ≤ j.toUInt8.toNat))) = true := by native_decide
  have h1 := List.all_eq_true.mp hc p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  have h2 := List.all_eq_true.mp h1 v.toNat (List.mem_range.mpr v.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8, ModeStep.toNat_toUInt8] at h2; exact beq_iff_eq.mp h2

private theorem cmpP_Z_iff_e (p a c : UInt8) : (cmpP p a c &&& Flag.Z != 0) = (a == c) := by
  have hc : ((List.range 256).all fun i => (List.range 256).all fun j =>
    ((i.toUInt8 - j.toUInt8 == 0) == (i.toUInt8 == j.toUInt8))) = true := by native_decide
  dsimp [cmpP]; rw [setNZ_Z_iff_e]
  have h1 := List.all_eq_true.mp hc a.toNat (List.mem_range.mpr a.toBitVec.isLt)
  have h2 := List.all_eq_true.mp h1 c.toNat (List.mem_range.mpr c.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8, ModeStep.toNat_toUInt8] at h2; exact beq_iff_eq.mp h2

private theorem cmpP_C_iff_e (p a c : UInt8) : (cmpP p a c &&& Flag.C != 0) = decide (c.toNat ≤ a.toNat) := by
  have hpres : ((List.range 256).all fun i => (List.range 256).all fun j =>
    let q := i.toUInt8; let r := j.toUInt8
    ((setNZ (setFlag q Flag.C true) r &&& Flag.C != 0) == true) &&
    ((setNZ (setFlag q Flag.C false) r &&& Flag.C != 0) == false)) = true := by native_decide
  have h1 := List.all_eq_true.mp hpres p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  have h2 := List.all_eq_true.mp h1 (a - c).toNat (List.mem_range.mpr (a - c).toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8, ModeStep.toNat_toUInt8] at h2
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  dsimp [cmpP]
  by_cases hge : c.toNat ≤ a.toNat
  · rw [show (decide (a ≥ c)) = true from decide_eq_true (show c.toNat ≤ a.toNat from hge), h2.1]
    simp [hge]
  · rw [show (decide (a ≥ c)) = false from decide_eq_false (show ¬ c.toNat ≤ a.toNat from hge), h2.2]
    simp [hge]

private theorem u16_hi_ne_zero_iff_e (x : UInt16) (hx : x.toNat < 512) :
    (x &&& (0xFF00 : UInt16) != 0) = decide (256 ≤ x.toNat) := by
  have hc : ((List.range 512).all fun i =>
    ((i.toUInt16 &&& (0xFF00 : UInt16) != 0) == decide (256 ≤ i))) = true := by native_decide
  have h := List.all_eq_true.mp hc x.toNat (List.mem_range.mpr hx)
  have hx_eq : x.toNat.toUInt16 = x := UInt16.toNat.inj (Nat.mod_eq_of_lt (by omega))
  rw [hx_eq] at h; exact beq_iff_eq.mp h

private theorem rdM_run_eq_e (s : Nes) (a : UInt16) :
    ((rdM a).run s).2 = { (busRead s a).1 with rm := (busRead s a).2 } := by
  rw [rdM, StateT.run_bind, bindId, rd, StateT.run_modifyGet, setRm, StateT.run_modify]; rfl

private theorem rdM_clean_e (x : Nes) (a : UInt16) (hp : x.prg = smbPrg) (hf : x.frozen = false)
    (hd : x.dmaPending = false) (ha : a < 0x2000) :
    let z := ((rdM a).run x).2
    z.pc = x.pc ∧ z.a = x.a ∧ z.x = x.x ∧ z.y = x.y ∧ z.p = x.p ∧ z.s = x.s ∧
    z.ram = x.ram ∧ z.prg = smbPrg ∧ z.frozen = false ∧ z.dmaPending = false ∧
    z.rm = x.ram.get! (a &&& 0x7FF).toNat := by
  rw [rdM_run_eq_e]
  exact ⟨busRead_pc x a, busRead_a x a, busRead_x x a, busRead_y x a, busRead_p x a, busRead_s x a,
    busRead_ram x a, by change (busRead x a).1.prg = _; rw [busRead_prg, hp],
    by change (busRead x a).1.frozen = false; rw [busRead_frozen_ne_e x hd a (ModeStep.ne_4015_of_lt_2000 ha)]; exact hf,
    busRead_dmaPending_pres_e x hd a, by change (busRead x a).2 = _; exact busRead_ram_val x a ha⟩

private theorem mAbsIdx_run_e (i : UInt8) (fix : Bool) (s0 : Nes) (lo hi : UInt8) (s2 s3 : Nes)
    (hf2 : fetch.run s0 = (lo, s2)) (hf3 : fetch.run s2 = (hi, s3))
    (tr : UInt16) (htr : tr = lo.toUInt16 + i.toUInt16)
    (ta0 : UInt16) (hta0 : ta0 = (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8))
    (s4 : Nes) (hs4 : ((rdM ta0).run s3).2 = s4) :
    ((mAbsIdx i fix).run s0).2 =
      if tr &&& (0xFF00 : UInt16) != 0 then
        if fix then ((rdM (ta0 + 0x100)).run { s4 with ta := ta0 + 0x100 }).2
        else { s4 with ta := ta0 + 0x100 }
      else { s4 with ta := ta0 } := by
  subst htr hta0 hs4
  dsimp [mAbsIdx, setTa]; simp only [hf2, hf3]
  cases ((lo.toUInt16 + i.toUInt16) &&& (0xFF00 : UInt16) != 0) <;> cases fix <;>
    simp [StateT.run_bind, bindId, pureId]

private theorem u8_lt_2000_e (v : UInt8) : v.toUInt16 < 0x2000 :=
  ModeStep.u8_toUInt16_lt_2000 v

private theorem fetch3_abw_e (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536) :
    ∃ (o1 lo hi : UInt8) (s0 s2 s3 : Nes),
      fetch.run n = (o1, s0) ∧ fetch.run s0 = (lo, s2) ∧ fetch.run s2 = (hi, s3) ∧
      o1 = romByteAt n.pc ∧
      (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) = romWordAt (n.pc + 1) ∧
      s3.pc = n.pc + 3 ∧ s3.a = n.a ∧ s3.x = n.x ∧ s3.y = n.y ∧ s3.p = n.p ∧
      s3.s = n.s ∧ s3.ram = n.ram ∧ s3.prg = smbPrg ∧
      s3.frozen = false ∧ s3.dmaPending = false := by
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_e n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  obtain ⟨lo, s2, hf2⟩ : ∃ l s, fetch.run s0 = (l, s) := ⟨_, _, rfl⟩
  have h2 := fetch_clean_e s0 h1.2.2.1 (by rw [h1.2.1]; exact hpc1) h1.2.2.2.1 h1.2.2.2.2; rw [hf2] at h2; dsimp only at h2
  obtain ⟨hi, s3, hf3⟩ : ∃ h s, fetch.run s2 = (h, s) := ⟨_, _, rfl⟩
  have h3 := fetch_clean_e s2 h2.2.2.1
    (by rw [h2.2.1, h1.2.1, show n.pc + 1 + 1 = n.pc + 2 by rw [UInt16.add_assoc]; rfl]; exact hpc2)
    h2.2.2.2.1 h2.2.2.2.2; rw [hf3] at h3; dsimp only at h3
  have hw : (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) = romWordAt (n.pc + 1) := by
    have := postFetch_addr_abw_ta n hc.1 hpc0 (by simpa [modeLength] using hlt)
    rw [hf1] at this
    change ((do let l ← fetch; let h ← fetch; setTa (l.toUInt16 ||| (h.toUInt16 <<< 8))).run s0).2.ta = _ at this
    rw [StateT.run_bind, bindId, hf2] at this; dsimp only at this
    rw [StateT.run_bind, bindId, hf3] at this; dsimp only at this; exact this
  refine ⟨o1, lo, hi, s0, s2, s3, hf1, hf2, hf3, h1.1, hw,
    by rw [h3.2.1, h2.2.1, h1.2.1, UInt16.add_assoc, UInt16.add_assoc]; rfl,
    by have r3 := fetch_run_a s2; rw [hf3] at r3; have r2 := fetch_run_a s0; rw [hf2] at r2; have r1 := fetch_run_a n; rw [hf1] at r1; exact r3.trans (r2.trans r1),
    by have r3 := fetch_run_x s2; rw [hf3] at r3; have r2 := fetch_run_x s0; rw [hf2] at r2; have r1 := fetch_run_x n; rw [hf1] at r1; exact r3.trans (r2.trans r1),
    by have r3 := fetch_run_y s2; rw [hf3] at r3; have r2 := fetch_run_y s0; rw [hf2] at r2; have r1 := fetch_run_y n; rw [hf1] at r1; exact r3.trans (r2.trans r1),
    by have r3 := fetch_run_p s2; rw [hf3] at r3; have r2 := fetch_run_p s0; rw [hf2] at r2; have r1 := fetch_run_p n; rw [hf1] at r1; exact r3.trans (r2.trans r1),
    by have r3 := fetch_run_s s2; rw [hf3] at r3; have r2 := fetch_run_s s0; rw [hf2] at r2; have r1 := fetch_run_s n; rw [hf1] at r1; exact r3.trans (r2.trans r1),
    by have r3 := fetch_run_ram s2; rw [hf3] at r3; have r2 := fetch_run_ram s0; rw [hf2] at r2; have r1 := fetch_run_ram n; rw [hf1] at r1; exact r3.trans (r2.trans r1),
    h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2⟩

private theorem fetch2_zp_e (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) :
    ∃ (o1 z : UInt8) (s0 s2 : Nes),
      fetch.run n = (o1, s0) ∧ fetch.run s0 = (z, s2) ∧
      o1 = romByteAt n.pc ∧ z = romByteAt (n.pc + 1) ∧
      s2.pc = n.pc + 2 ∧ s2.a = n.a ∧ s2.x = n.x ∧ s2.y = n.y ∧ s2.p = n.p ∧
      s2.s = n.s ∧ s2.ram = n.ram ∧ s2.prg = smbPrg ∧
      s2.frozen = false ∧ s2.dmaPending = false := by
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_e n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  obtain ⟨z, s2, hf2⟩ : ∃ l s, fetch.run s0 = (l, s) := ⟨_, _, rfl⟩
  have h2 := fetch_clean_e s0 h1.2.2.1 (by rw [h1.2.1]; exact hpc1) h1.2.2.2.1 h1.2.2.2.2; rw [hf2] at h2; dsimp only at h2
  refine ⟨o1, z, s0, s2, hf1, hf2, h1.1, by rw [h2.1, h1.2.1],
    by rw [h2.2.1, h1.2.1, UInt16.add_assoc]; rfl,
    by have r2 := fetch_run_a s0; rw [hf2] at r2; have r1 := fetch_run_a n; rw [hf1] at r1; exact r2.trans r1,
    by have r2 := fetch_run_x s0; rw [hf2] at r2; have r1 := fetch_run_x n; rw [hf1] at r1; exact r2.trans r1,
    by have r2 := fetch_run_y s0; rw [hf2] at r2; have r1 := fetch_run_y n; rw [hf1] at r1; exact r2.trans r1,
    by have r2 := fetch_run_p s0; rw [hf2] at r2; have r1 := fetch_run_p n; rw [hf1] at r1; exact r2.trans r1,
    by have r2 := fetch_run_s s0; rw [hf2] at r2; have r1 := fetch_run_s n; rw [hf1] at r1; exact r2.trans r1,
    by have r2 := fetch_run_ram s0; rw [hf2] at r2; have r1 := fetch_run_ram n; rw [hf1] at r1; exact r2.trans r1,
    h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩

private theorem step_lda_abr_p_e (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0xAD) (hram : romWordAt (n.pc + 1) < 0x2000) :
    let m := (cpuTick.run n).2
    let v := n.ram.get! (romWordAt (n.pc + 1) &&& 0x7FF).toNat
    m.pc = n.pc + 3 ∧ m.a = v ∧ m.x = n.x ∧ m.y = n.y ∧
    m.p = setNZ n.p v ∧ m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, lo, hi, s0, s2, s3, hf1, hf2, hf3, ho1, hw, hpc3, ha3, hx3, hy3, hp3, hs3, hr3, hprg3, hfz3, hdp3⟩ :=
    fetch3_abw_e n hc hpc0 hpc1 hpc2 hlt
  have hop : opTable[o1.toNat]! = (.LDA, .abr) := by rw [ho1, hb]; exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw'; cases hw')
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have haddr : ((addr .abr).run s0).2 = ((rdM (romWordAt (n.pc + 1))).run { s3 with ta := romWordAt (n.pc + 1) }).2 := by
    change ((do let l ← fetch; let h ← fetch; setTa (l.toUInt16 ||| (h.toUInt16 <<< 8)); let t ← getTa; rdM t).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; dsimp only; rw [StateT.run_bind, bindId, hf3]; dsimp only; rw [hw]; rfl
  obtain ⟨z, hz⟩ : ∃ z, ((rdM (romWordAt (n.pc + 1))).run { s3 with ta := romWordAt (n.pc + 1) }).2 = z := ⟨_, rfl⟩
  have hm := rdM_clean_e { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1)) hprg3 hfz3 hdp3 hram
  rw [hz] at hm
  rcases hm with ⟨zpc, _, zx, zy, zp, zs, zram, _, zfz, zdp, zrm⟩
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, haddr, hz] at hprg' hq' ⊢
  dsimp [exec, setA]
  exact ⟨zpc.trans hpc3, by rw [zrm, hr3], zx.trans hx3, zy.trans hy3,
    by rw [zp, hp3, zrm, hr3], zs.trans hs3, zram.trans hr3, hprg', zfz, zdp, hq'⟩

private theorem step_ora_abr_e (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0x0D) (hram : romWordAt (n.pc + 1) < 0x2000) :
    let m := (cpuTick.run n).2
    let v := n.a ||| n.ram.get! (romWordAt (n.pc + 1) &&& 0x7FF).toNat
    m.pc = n.pc + 3 ∧ m.a = v ∧ m.x = n.x ∧ m.y = n.y ∧
    m.p = setNZ n.p v ∧ m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, lo, hi, s0, s2, s3, hf1, hf2, hf3, ho1, hw, hpc3, ha3, hx3, hy3, hp3, hs3, hr3, hprg3, hfz3, hdp3⟩ :=
    fetch3_abw_e n hc hpc0 hpc1 hpc2 hlt
  have hop : opTable[o1.toNat]! = (.ORA, .abr) := by rw [ho1, hb]; exact extraOp_of_mem_e (by simp [extraOpsE])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw'; cases hw')
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have haddr : ((addr .abr).run s0).2 = ((rdM (romWordAt (n.pc + 1))).run { s3 with ta := romWordAt (n.pc + 1) }).2 := by
    change ((do let l ← fetch; let h ← fetch; setTa (l.toUInt16 ||| (h.toUInt16 <<< 8)); let t ← getTa; rdM t).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; dsimp only; rw [StateT.run_bind, bindId, hf3]; dsimp only; rw [hw]; rfl
  obtain ⟨z, hz⟩ : ∃ z, ((rdM (romWordAt (n.pc + 1))).run { s3 with ta := romWordAt (n.pc + 1) }).2 = z := ⟨_, rfl⟩
  have hm := rdM_clean_e { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1)) hprg3 hfz3 hdp3 hram
  rw [hz] at hm
  rcases hm with ⟨zpc, za, zx, zy, zp, zs, zram, _, zfz, zdp, zrm⟩
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, haddr, hz] at hprg' hq' ⊢
  dsimp [exec, setA]
  exact ⟨zpc.trans hpc3, by rw [za, ha3, zrm, hr3], zx.trans hx3, zy.trans hy3,
    by rw [zp, hp3, za, ha3, zrm, hr3], zs.trans hs3, zram.trans hr3, hprg', zfz, zdp, hq'⟩

private theorem step_bit_abr_e (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0x2C) (hram : romWordAt (n.pc + 1) < 0x2000) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 3 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y ∧ m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, lo, hi, s0, s2, s3, hf1, hf2, hf3, ho1, hw, hpc3, ha3, hx3, hy3, _, hs3, hr3, hprg3, hfz3, hdp3⟩ :=
    fetch3_abw_e n hc hpc0 hpc1 hpc2 hlt
  have hop : opTable[o1.toNat]! = (.BIT, .abr) := by rw [ho1, hb]; exact extraOp_of_mem_e (by simp [extraOpsE])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw'; cases hw')
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have haddr : ((addr .abr).run s0).2 = ((rdM (romWordAt (n.pc + 1))).run { s3 with ta := romWordAt (n.pc + 1) }).2 := by
    change ((do let l ← fetch; let h ← fetch; setTa (l.toUInt16 ||| (h.toUInt16 <<< 8)); let t ← getTa; rdM t).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; dsimp only; rw [StateT.run_bind, bindId, hf3]; dsimp only; rw [hw]; rfl
  rcases rdM_clean_e { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1)) hprg3 hfz3 hdp3 hram
    with ⟨zpc, za, zx, zy, _, zs, zram, _, zfz, zdp, _⟩
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, haddr] at hprg' hq' ⊢
  exact ⟨zpc.trans hpc3, za.trans ha3, zx.trans hx3, zy.trans hy3,
    zs.trans hs3, zram.trans hr3, hprg', zfz, zdp, hq'⟩

private theorem step_lda_zxr_e (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xB5) :
    let m := (cpuTick.run n).2
    let idx := (romByteAt (n.pc + 1) + n.x).toNat
    let v := n.ram.get! idx
    m.pc = n.pc + 2 ∧ m.a = v ∧ m.x = n.x ∧ m.y = n.y ∧
    m.p = setNZ n.p v ∧ m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, z, s0, s2, hf1, hf2, ho1, hz, hpc2, _, hx2, hy2, hp2, hs2, hr2, hprg2, hfz2, hdp2⟩ :=
    fetch2_zp_e n hc hpc0 hpc1
  have hop : opTable[o1.toNat]! = (.LDA, .zxr) := by rw [ho1, hb]; exact extraOp_of_mem_e (by simp [extraOpsE])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw'; cases hw')
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have hx0 : s0.x = n.x := by have := fetch_run_x n; rw [hf1] at this; exact this
  have haddr : ((addr .zxr).run s0).2 = ((rdM (z + n.x).toUInt16).run { ((rdM z.toUInt16).run s2).2 with ta := (z + n.x).toUInt16 }).2 := by
    change ((do let zz ← fetch; rdM zz.toUInt16; setTa (zz + s0.x).toUInt16; let t ← getTa; rdM t).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; dsimp only; rw [hx0]; rfl
  rcases rdM_clean_e s2 z.toUInt16 hprg2 hfz2 hdp2 (u8_lt_2000_e z)
    with ⟨p1, _, x1, y1, f1, s1, r1, prg1, fz1, dp1, _⟩
  rcases rdM_clean_e { ((rdM z.toUInt16).run s2).2 with ta := (z + n.x).toUInt16 } (z + n.x).toUInt16
    prg1 fz1 dp1 (u8_lt_2000_e (z + n.x))
    with ⟨p2, _, x2, y2, f2, s2', r2, _, fz2, dp2, rm2⟩
  have hrm_eq : (((rdM (z + n.x).toUInt16).run { ((rdM z.toUInt16).run s2).2 with ta := (z + n.x).toUInt16 }).2).rm =
      n.ram.get! (romByteAt (n.pc + 1) + n.x).toNat := by
    rw [rm2, ModeStep.u8_toUInt16_and_7FF, r1, hr2, hz]
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, haddr] at hprg' hq' ⊢
  exact ⟨p2.trans (p1.trans hpc2), hrm_eq, x2.trans (x1.trans hx2), y2.trans (y1.trans hy2),
    by change setNZ _ _ = _; rw [f2, f1, hp2, hrm_eq],
    s2'.trans (s1.trans hs2), r2.trans (r1.trans hr2), hprg', fz2, dp2, hq'⟩

private theorem step_dec_zxr_e (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hsz : n.ram.size = 2048) (hb : romByteAt n.pc = 0xD6) :
    let m := (cpuTick.run n).2
    let idx := (romByteAt (n.pc + 1) + n.x).toNat
    let nv := n.ram.get! idx - 1
    m.pc = n.pc + 2 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y ∧
    m.p = setNZ n.p nv ∧ m.s = n.s ∧ m.ram = n.ram.set! idx nv ∧ LocalClean m := by
  obtain ⟨o1, z, s0, s2, hf1, hf2, ho1, hz, hpc2, ha2, hx2, hy2, hp2, hs2, hr2, hprg2, hfz2, hdp2⟩ :=
    fetch2_zp_e n hc hpc0 hpc1
  have hop : opTable[o1.toNat]! = (.DEC, .zxr) := by rw [ho1, hb]; exact extraOp_of_mem_e (by simp [extraOpsE])
  have hx0 : s0.x = n.x := by have := fetch_run_x n; rw [hf1] at this; exact this
  have haddr : ((addr .zxr).run s0).2 = ((rdM (z + n.x).toUInt16).run { ((rdM z.toUInt16).run s2).2 with ta := (z + n.x).toUInt16 }).2 := by
    change ((do let zz ← fetch; rdM zz.toUInt16; setTa (zz + s0.x).toUInt16; let t ← getTa; rdM t).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; dsimp only; rw [hx0]; rfl
  obtain ⟨s1, hs1⟩ : ∃ x, ((addr .zxr).run s0).2 = x := ⟨_, rfl⟩
  rcases rdM_clean_e s2 z.toUInt16 hprg2 hfz2 hdp2 (u8_lt_2000_e z)
    with ⟨p1, a1, x1, y1, f1, st1, r1, prg1, fz1, dp1, _⟩
  rcases rdM_clean_e { ((rdM z.toUInt16).run s2).2 with ta := (z + n.x).toUInt16 } (z + n.x).toUInt16
    prg1 fz1 dp1 (u8_lt_2000_e (z + n.x))
    with ⟨p2, a2, x2, y2, f2, st2, r2, _, fz2, dp2, rm2⟩
  have hs1_ta : s1.ta = (z + n.x).toUInt16 := by rw [← hs1, haddr, rdM_run_eq_e]; exact busRead_ta _ _
  have hs1_lt : s1.ta < 0x2000 := by rw [hs1_ta]; exact u8_lt_2000_e (z + n.x)
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by
    rw [hf1]; dsimp only; rw [hop]; intro _
    exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
      by rw [hs1]; exact ModeStep.isPpuCtrl_of_lt_2000 hs1_lt⟩)))
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hs1] at hstep; rw [hstep] at hprg' hq' ⊢
  let w1 := rawWrite s1 s1.ta s1.rm
  let w2 := { w1 with p := setNZ w1.p (s1.rm - 1), rm := s1.rm - 1 }
  have hrmw_eq : ((exec .DEC).run s1).2 = rawWrite w2 s1.ta (s1.rm - 1) := by dsimp [exec, rmw, wr, modP, getTa, flag, setRm]
  have hs1_ram : s1.ram = n.ram := by rw [← hs1, haddr]; exact r2.trans (r1.trans hr2)
  have hs1_rm : s1.rm = n.ram.get! (romByteAt (n.pc + 1) + n.x).toNat := by
    rw [← hs1, haddr, rm2, ModeStep.u8_toUInt16_and_7FF, r1, hr2, hz]
  have hrmw_ram := Bounds.rmw_ram_eq (fun v _ => (v - 1, none)) s1 (by rw [hs1_ram, hsz])
  refine ⟨by rw [hrmw_eq, rawWrite_pc]; dsimp [w2, w1]; rw [rawWrite_pc, ← hs1, haddr]; exact p2.trans (p1.trans hpc2),
    by rw [hrmw_eq, rawWrite_a]; dsimp [w2, w1]; rw [rawWrite_a, ← hs1, haddr]; exact a2.trans (a1.trans ha2),
    by rw [hrmw_eq, rawWrite_x]; dsimp [w2, w1]; rw [rawWrite_x, ← hs1, haddr]; exact x2.trans (x1.trans hx2),
    by rw [hrmw_eq, rawWrite_y]; dsimp [w2, w1]; rw [rawWrite_y, ← hs1, haddr]; exact y2.trans (y1.trans hy2),
    by rw [hrmw_eq, rawWrite_p]; dsimp [w2, w1]; rw [rawWrite_p, ← hs1, haddr, f2, f1, hp2]; rw [← haddr, hs1, hs1_rm],
    by rw [hrmw_eq, rawWrite_s]; dsimp [w2, w1]; rw [rawWrite_s, ← hs1, haddr]; exact st2.trans (st1.trans hs2),
    by change ((rmw (fun v _ => (v - 1, none))).run s1).2.ram = _
       rw [hrmw_ram, hs1_ta, ite_eq_left (u8_lt_2000_e _)]; dsimp only
       rw [ModeStep.u8_toUInt16_and_7FF, hs1_ram, hs1_rm, hz],
    hprg',
    by rw [hrmw_eq, rawWrite_frozen_ne_e _ _ _ (ModeStep.ne_4015_of_lt_2000 hs1_lt)]
       dsimp [w2, w1]; rw [rawWrite_frozen_ne_e _ _ _ (ModeStep.ne_4015_of_lt_2000 hs1_lt), ← hs1, haddr]; exact fz2,
    by rw [hrmw_eq, rawWrite_dmaPending_ne_e _ _ _ (ModeStep.ne_4014_of_lt_2000 hs1_lt)]
       dsimp [w2, w1]; rw [rawWrite_dmaPending_ne_e _ _ _ (ModeStep.ne_4014_of_lt_2000 hs1_lt), ← hs1, haddr]; exact dp2,
    hq'⟩

private theorem step_sty_zxw_e (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x94) :
    let m := (cpuTick.run n).2
    let idx := (romByteAt (n.pc + 1) + n.x).toNat
    m.pc = n.pc + 2 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y ∧ m.p = n.p ∧ m.s = n.s ∧
    m.ram = n.ram.set! idx n.y ∧ LocalClean m := by
  obtain ⟨o1, z, s0, s2, hf1, hf2, ho1, hz, hpc2, ha2, hx2, hy2, hp2, hs2, hr2, hprg2, hfz2, hdp2⟩ :=
    fetch2_zp_e n hc hpc0 hpc1
  have hop : opTable[o1.toNat]! = (.STY, .zxw) := by rw [ho1, hb]; exact extraOp_of_mem_e (by simp [extraOpsE])
  have hx0 : s0.x = n.x := by have := fetch_run_x n; rw [hf1] at this; exact this
  have haddr : ((addr .zxw).run s0).2 = { ((rdM z.toUInt16).run s2).2 with ta := (z + n.x).toUInt16 } := by
    change ((do let zz ← fetch; rdM zz.toUInt16; setTa (zz + s0.x).toUInt16).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; dsimp only; rw [hx0]; rfl
  rcases rdM_clean_e s2 z.toUInt16 hprg2 hfz2 hdp2 (u8_lt_2000_e z)
    with ⟨p1, a1, x1, y1, f1, st1, r1, _, fz1, dp1, _⟩
  have hlt := u8_lt_2000_e (z + n.x)
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by
    rw [hf1]; dsimp only; rw [hop]; intro _
    exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by rw [haddr]; exact ModeStep.isPpuCtrl_of_lt_2000 hlt)⟩)))
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, haddr] at hprg' hq' ⊢
  dsimp [exec, wr, getTa]
  refine ⟨by rw [rawWrite_pc]; exact p1.trans hpc2,
    by rw [rawWrite_a]; exact a1.trans ha2,
    by rw [rawWrite_x]; exact x1.trans hx2,
    by rw [rawWrite_y]; exact y1.trans hy2,
    by rw [rawWrite_p]; exact f1.trans hp2,
    by rw [rawWrite_s]; exact st1.trans hs2,
    by rw [rawWrite_ram_lt_e _ _ _ hlt, ModeStep.u8_toUInt16_and_7FF, r1, hr2, y1, hy2, hz],
    hprg',
    by rw [rawWrite_frozen_ne_e _ _ _ (ModeStep.ne_4015_of_lt_2000 hlt)]; exact fz1,
    by rw [rawWrite_dmaPending_ne_e _ _ _ (ModeStep.ne_4014_of_lt_2000 hlt)]; exact dp1,
    hq'⟩

private theorem step_sta_absIdx_e (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (useX : Bool) (hb : romByteAt n.pc = if useX then 0x9D else 0x99)
    (hlo2000 : (romWordAt (n.pc + 1)).toNat + 0x100 < 0x2000) :
    let m := (cpuTick.run n).2
    let idxV := if useX then n.x else n.y
    let idx := ((romWordAt (n.pc + 1) + idxV.toUInt16) &&& 0x7FF).toNat
    m.pc = n.pc + 3 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y ∧ m.p = n.p ∧ m.s = n.s ∧
    m.ram = n.ram.set! idx n.a ∧ LocalClean m := by
  obtain ⟨o1, lo, hi, s0, s2, s3, hf1, hf2, hf3, ho1, hw, hpc3, ha3, hx3, hy3, hp3, hs3, hr3, hprg3, hfz3, hdp3⟩ :=
    fetch3_abw_e n hc hpc0 hpc1 hpc2 hlt
  let idxV := if useX then n.x else n.y
  let md : Mode := if useX then .axw else .ayw
  have hop : opTable[o1.toNat]! = (.STA, md) := by
    rw [ho1, hb]; cases useX
    · exact extraOp_of_mem_e (opc := 0x99) (mn := .STA) (md := .ayw) (by simp [extraOpsE])
    · exact extraOp_of_mem_e (opc := 0x9D) (mn := .STA) (md := .axw) (by simp [extraOpsE])
  have hidx0 : (if useX then s0.x else s0.y) = idxV := by
    cases useX
    · have := fetch_run_y n; rw [hf1] at this; exact this
    · have := fetch_run_x n; rw [hf1] at this; exact this
  let tr : UInt16 := lo.toUInt16 + idxV.toUInt16
  let ta0 : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
  have hw_n : (romWordAt (n.pc + 1)).toNat = lo.toNat + hi.toNat * 256 := by
    rw [← hw]; exact ModeStep.u16_lo_hi_toNat lo hi
  have hlo_eq : (tr &&& (0xFF : UInt16)) = (lo + idxV).toUInt16 := by
    apply UInt16.toNat.inj; rw [UInt16.toNat_and, UInt8.toNat_toUInt16, UInt8.toNat_add, UInt16.toNat_add, UInt8.toNat_toUInt16]
    change ((lo.toNat + idxV.toNat) % 65536) &&& (2 ^ 8 - 1) = (lo.toNat + idxV.toNat) % 256
    rw [Nat.and_two_pow_sub_one_eq_mod _ 8]; have := lo.toNat_lt; have := idxV.toNat_lt; omega
  have hta0_lt : ta0 < 0x2000 := UInt16.lt_iff_toNat_lt.mpr (by
    have htn : ta0.toNat = (lo + idxV).toNat + hi.toNat * 256 := by
      dsimp [ta0]; rw [hlo_eq]; exact ModeStep.u16_lo_hi_toNat (lo + idxV) hi
    have := (lo + idxV).toNat_lt; change ta0.toNat < 0x2000; omega)
  have hta_eq : (if tr &&& (0xFF00 : UInt16) != 0 then ta0 + 0x100 else ta0) = romWordAt (n.pc + 1) + idxV.toUInt16 := by
    have htn : ta0.toNat = (lo + idxV).toNat + hi.toNat * 256 := by
      dsimp [ta0]; rw [hlo_eq]; exact ModeStep.u16_lo_hi_toNat (lo + idxV) hi
    have hl := lo.toNat_lt; have hv := idxV.toNat_lt
    have htr_n : tr.toNat = lo.toNat + idxV.toNat := by
      dsimp [tr]; rw [UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]; omega
    rw [u16_hi_ne_zero_iff_e tr (by omega), htr_n]
    by_cases hc_b : lo.toNat + idxV.toNat < 256
    · simp only [show ¬ 256 ≤ lo.toNat + idxV.toNat by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply UInt16.toNat.inj; rw [htn, UInt16.toNat_add, UInt8.toNat_toUInt16, hw_n, UInt8.toNat_add]; omega
    · simp only [show 256 ≤ lo.toNat + idxV.toNat by omega, decide_true, ↓reduceIte]
      apply UInt16.toNat.inj
      rw [UInt16.toNat_add, htn, show (0x100 : UInt16).toNat = 256 from rfl,
          UInt16.toNat_add, UInt8.toNat_toUInt16, hw_n, UInt8.toNat_add]; omega
  have hta_lt : romWordAt (n.pc + 1) + idxV.toUInt16 < 0x2000 := UInt16.lt_iff_toNat_lt.mpr (by
    rw [UInt16.toNat_add, UInt8.toNat_toUInt16]; have := idxV.toNat_lt; change _ < 0x2000; omega)
  have haddr_run : ((addr md).run s0).2 = { ((rdM ta0).run s3).2 with ta := romWordAt (n.pc + 1) + idxV.toUInt16 } := by
    have hm_eq : ((mAbsIdx idxV false).run s0).2 = { ((rdM ta0).run s3).2 with ta := romWordAt (n.pc + 1) + idxV.toUInt16 } := by
      have hm := mAbsIdx_run_e idxV false s0 lo hi s2 s3 hf2 hf3 tr rfl ta0 rfl ((rdM ta0).run s3).2 rfl
      rw [hm]; rw [← hta_eq]; cases (tr &&& (0xFF00 : UInt16) != 0) <;> rfl
    cases useX
    · change ((mAbsIdx s0.y false).run s0).2 = _
      have hy0 : s0.y = idxV := hidx0; rw [hy0]; exact hm_eq
    · change ((mAbsIdx s0.x false).run s0).2 = _
      have hx0 : s0.x = idxV := hidx0; rw [hx0]; exact hm_eq
  obtain ⟨z1, hz1⟩ : ∃ z, ((rdM ta0).run s3).2 = z := ⟨_, rfl⟩
  have hm1 := rdM_clean_e s3 ta0 hprg3 hfz3 hdp3 hta0_lt; rw [hz1] at hm1
  rcases hm1 with ⟨p1, a1, x1, y1, f1, st1, r1, _, fz1, dp1, _⟩
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by
    rw [hf1]; dsimp only; rw [hop]; intro _
    exact Or.inl ⟨rfl, Or.inl (by rw [haddr_run, hz1]; exact ModeStep.isPpuCtrl_of_lt_2000 hta_lt)⟩)
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, haddr_run, hz1] at hprg' hq' ⊢
  dsimp [exec, wr, getTa]
  refine ⟨by rw [rawWrite_pc]; exact p1.trans hpc3,
    by rw [rawWrite_a]; exact a1.trans ha3,
    by rw [rawWrite_x]; exact x1.trans hx3,
    by rw [rawWrite_y]; exact y1.trans hy3,
    by rw [rawWrite_p]; exact f1.trans hp3,
    by rw [rawWrite_s]; exact st1.trans hs3,
    by rw [rawWrite_ram_lt_e _ _ _ hta_lt, r1, hr3, a1, ha3],
    hprg',
    by rw [rawWrite_frozen_ne_e _ _ _ (ModeStep.ne_4015_of_lt_2000 hta_lt)]; exact fz1,
    by rw [rawWrite_dmaPending_ne_e _ _ _ (ModeStep.ne_4014_of_lt_2000 hta_lt)]; exact dp1,
    hq'⟩

private theorem step_iny_e (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xC8) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 1 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y + 1 ∧
    m.p = setNZ n.p (n.y + 1) ∧ m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_e n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  have hop : opTable[o1.toNat]! = (.INY, .imp) := by rw [h1.1, hb]; exact extraOp_of_mem_e (by simp [extraOpsE])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw; cases hw)
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have hs1_eq : ((addr .imp).run s0).2 = { (busRead s0 s0.pc).1 with rm := (busRead s0 s0.pc).2 } :=
    rdM_run_eq_e s0 s0.pc
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, hs1_eq] at hprg' hq' ⊢
  refine ⟨by change (busRead s0 s0.pc).1.pc = _; rw [busRead_pc, h1.2.1],
    by change (busRead s0 s0.pc).1.a = _; rw [busRead_a]; have := fetch_run_a n; rw [hf1] at this; exact this,
    by change (busRead s0 s0.pc).1.x = _; rw [busRead_x]; have := fetch_run_x n; rw [hf1] at this; exact this,
    by change (busRead s0 s0.pc).1.y + 1 = _; rw [busRead_y]; have := fetch_run_y n; rw [hf1] at this; rw [this],
    by change setNZ (busRead s0 s0.pc).1.p ((busRead s0 s0.pc).1.y + 1) = _
       rw [busRead_p, busRead_y]; have fp := fetch_run_p n; have fy := fetch_run_y n; rw [hf1] at fp fy; rw [fp, fy],
    by change (busRead s0 s0.pc).1.s = _; rw [busRead_s]; have := fetch_run_s n; rw [hf1] at this; exact this,
    by change (busRead s0 s0.pc).1.ram = _; rw [busRead_ram]; have := fetch_run_ram n; rw [hf1] at this; exact this,
    hprg',
    by change (busRead s0 s0.pc).1.frozen = false
       rw [busRead_frozen_ne_e s0 h1.2.2.2.2 s0.pc (by rw [h1.2.1]; exact ModeStep.ne_4015_of_ge_8000 hpc1)]; exact h1.2.2.2.1,
    busRead_dmaPending_pres_e s0 h1.2.2.2.2 s0.pc, hq'⟩

private theorem step_ldy_imm_s (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xA0) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 2 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = romByteAt (n.pc + 1) ∧
    m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, z, s0, s2, hf1, hf2, ho1, hz, hpc2, ha2, hx2, _, _, hs2, hr2, hprg2, hfz2, hdp2⟩ :=
    fetch2_zp_e n hc hpc0 hpc1
  have hop : opTable[o1.toNat]! = (.LDY, .imm) := by rw [ho1, hb]; exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw; cases hw)
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have haddr : ((addr .imm).run s0).2 = { s2 with rm := z } := by
    change ((do let v ← fetch; setRm v).run s0).2 = _; rw [StateT.run_bind, bindId, hf2]; rfl
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, haddr] at hprg' hq' ⊢
  exact ⟨hpc2, ha2, hx2, hz, hs2, hr2, hprg', hfz2, hdp2, hq'⟩

/-! ## Section 2: `ResetSpritesAndScreenTimer` (`$889D..$88AD`) & `MoveAllSpritesOffscreen` (`$8220..$8230`) -/

private theorem romSlice_screenTimer_cert :
    ModeStep.romSliceEq 0x889D
      [0xAD, 0xA0, 0x07, 0xD0, 0x0B, 0x20, 0x20, 0x82,
       0xA9, 0x07, 0x8D, 0xA0, 0x07, 0xEE, 0x3C, 0x07, 0x60] &&
    ModeStep.romSliceEq 0x8220
      [0xA0, 0x00, 0x2C, 0xA0, 0x04, 0xA9, 0xF8, 0x99, 0x00, 0x02,
       0xC8, 0xC8, 0xC8, 0xC8, 0xD0, 0xF7, 0x60] &&
    (romWordAt 0x889E == 0x07A0) && (romWordAt 0x88A3 == 0x8220) &&
    (romWordAt 0x88A8 == 0x07A0) && (romWordAt 0x88AB == 0x073C) &&
    (romWordAt 0x8223 == 0x04A0) && (romWordAt 0x8228 == 0x0200) := by
  native_decide

/-- **`ResetScreenTimer` (`$88A5 → $88AD`)** — called by `ScreenRoutines` Subtask 6 (`DisplayIntermediate`
`$86CA`) and reached after `MoveAllSpritesOffscreen` in Subtasks 5 & 7: arms `ScreenTimer ($07A0) := 7`,
increments `ScreenRoutineTask ($073C)` by `1`, and exits at `$88AD` (`RTS`). -/
theorem resetScreenTimer_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x88A5)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 3 n
    m.pc = 0x88AD ∧
    m.ram = (n.ram.set! 0x7A0 7).set! 0x73C (n.ram.get! 0x73C + 1) ∧
    m.ram.get! 0x7A0 = 7 ∧
    m.ram.get! 0x73C = n.ram.get! 0x73C + 1 ∧
    m.s = n.s ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_screenTimer_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨hsl, _⟩, _⟩, _⟩, hwA0⟩, hw3C⟩, _⟩, _⟩
  have hb := fun i (hi : i < 17) => ModeStep.romByteAt_of_slice hsl i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, s1, r1, c1⟩ :=
    ModeStep.step_lda_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 8 (by decide))
  rw [hn1] at p1 a1 s1 r1 c1; have p1' : n1.pc = 0x88A7 := by rw [p1, hpc]; decide
  have ha1 : n1.a = 7 := by rw [a1, hpc]; exact hb 9 (by decide)
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, s2, r2, c2⟩ :=
    ModeStep.step_sta_abw_ram n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; decide) (by rw [p1']; exact hb 10 (by decide))
      (by rw [p1', show (0x88A7 : UInt16) + 1 = 0x88A8 by decide, hwA0]; decide)
  rw [hn2] at p2 s2 r2 c2; have p2' : n2.pc = 0x88AA := by rw [p2, p1']; decide
  have hr2 : n2.ram = n.ram.set! 0x7A0 7 := by
    rw [r2, p1', show (0x88A7 : UInt16) + 1 = 0x88A8 by decide, hwA0, ha1, r1]; rfl
  have hsz2 : n2.ram.size = 2048 := by rw [hr2, ByteArray.size_set!, hsz]
  obtain ⟨p3, _, _, _, s3, r3, c3⟩ :=
    ModeStep.step_inc_abr_ram n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
      (by rw [p2']; decide) hsz2 (by rw [p2']; exact hb 13 (by decide))
      (by rw [p2', show (0x88AA : UInt16) + 1 = 0x88AB by decide, hw3C]; decide)
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, tickN_zero]
  have hr3 : (cpuTick.run n2).2.ram = (n.ram.set! 0x7A0 7).set! 0x73C (n.ram.get! 0x73C + 1) := by
    rw [r3, p2', show (0x88AA : UInt16) + 1 = 0x88AB by decide, hw3C, hr2]
    change (n.ram.set! 0x7A0 7).set! 0x73C ((n.ram.set! 0x7A0 7).get! 0x73C + 1) = _
    rw [ModeStep.ram_get!_set!_ne n.ram hsz 0x7A0 0x73C 7 (by omega) (by decide)]
  refine ⟨by rw [p3, p2']; decide, hr3, ?_, ?_, s3.trans (s2.trans s1),
    by rw [hr3, ByteArray.size_set!, ByteArray.size_set!, hsz], c3⟩
  · rw [hr3, ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, hsz]) 0x73C 0x7A0 _ (by omega) (by decide),
        ModeStep.ram_get!_set!_eq n.ram hsz 0x7A0 7 (by omega)]
  · rw [hr3, ModeStep.ram_get!_set!_eq _ (by rw [ByteArray.size_set!, hsz]) 0x73C _ (by omega)]

/-- **`ResetSpritesAndScreenTimer` wait branch (`$889D → $88AD`)** — `ScreenRoutines` Subtasks 5 & 7:
when `ScreenTimer ($07A0) ≠ 0`, holds `ScreenTimer`, `ScreenRoutineTask`, and all RAM untouched. -/
theorem resetSpritesAndScreenTimer_wait_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x889D)
    (hwait : n.ram.get! 0x7A0 ≠ 0) :
    let m := Bounds.tickN 2 n
    m.pc = 0x88AD ∧ m.ram = n.ram ∧ m.s = n.s ∧ LocalClean m := by
  have hs := romSlice_screenTimer_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨hsl, _⟩, hwA0⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hb := fun i (hi : i < 17) => ModeStep.romByteAt_of_slice hsl i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, _, _, _, pp1, s1, r1, c1⟩ :=
    step_lda_abr_p_e n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
      (by rw [hpc, show (0x889D : UInt16) + 1 = 0x889E by decide, hwA0]; decide)
  rw [hn1] at p1 pp1 s1 r1 c1; have p1' : n1.pc = 0x88A0 := by rw [p1, hpc]; decide
  have hop2 : opTable[(romByteAt n1.pc).toNat]! = (.BNE, .rel) := by
    rw [p1', show romByteAt 0x88A0 = 0xD0 from hb 3 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨p2, _, _, _, _, s2, r2, c2⟩ :=
    ModeStep.step_branch n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) .BNE rfl hop2
  have hbc : BranchCond .BNE n1.p = true := by
    dsimp [BranchCond]
    rw [pp1, hpc, show (0x889D : UInt16) + 1 = 0x889E by decide, hwA0, setNZ_Z_iff_e]
    change !(n.ram.get! 0x7A0 == 0) = true; rw [beq_false_of_ne hwait]; rfl
  rw [hbc, p1', show romByteAt (0x88A0 + 1) = 0x0B from hb 4 (by decide)] at p2
  rw [tickN_succ, hn1, tickN_succ, tickN_zero]
  exact ⟨p2.trans (by decide), r2.trans r1, s2.trans s1, c2⟩

/-- Pure inductive specification of `MoveAllSpritesOffscreen`'s `SprInitLoop` (`$8227..$822F`):
writes `0xF8` to `ram[0x200 + (y + 4*j)]` for `j = 0, …, k - 1`. -/
def hideSpritesIter : Nat → UInt8 → ByteArray → ByteArray
  | 0, _, ram => ram
  | k + 1, y, ram => hideSpritesIter k (y + 4) (ram.set! (0x200 + y.toNat) 0xF8)

private theorem sprInitLoop_exec (k : Nat) (hk : 1 ≤ k) (n : Nes) (hc : LocalClean n)
    (hpc : n.pc = 0x8227) (ha : n.a = 0xF8) (hsz : n.ram.size = 2048)
    (hy_end : n.y + (4 * k).toUInt8 = 0)
    (hy_mid : ∀ j, 1 ≤ j → j < k → n.y + (4 * j).toUInt8 ≠ 0) :
    let m := Bounds.tickN (6 * k) n
    m.pc = 0x8230 ∧ m.ram = hideSpritesIter k n.y n.ram ∧ m.s = n.s ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_screenTimer_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨_, hslM⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hw200⟩
  have hb := fun i (hi : i < 17) => ModeStep.romByteAt_of_slice hslM i hi
  induction k generalizing n with
  | zero => omega
  | succ m ih =>
    obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, y1, _, s1, r1, c1⟩ :=
      step_sta_absIdx_e n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
        (by rw [hpc]; decide) false (by rw [hpc]; exact hb 7 (by decide))
        (by rw [hpc, show (0x8227 : UInt16) + 1 = 0x8228 by decide, hw200]; decide)
    rw [hn1] at p1 a1 y1 s1 r1 c1; simp only [Bool.false_eq_true, ↓reduceIte] at r1
    have p1' : n1.pc = 0x822A := by rw [p1, hpc]; decide
    have hidx : ((romWordAt (n.pc + 1) + n.y.toUInt16) &&& 0x7FF).toNat = 0x200 + n.y.toNat := by
      rw [hpc, show (0x8227 : UInt16) + 1 = 0x8228 by decide, hw200,
          UInt16.toNat_and, UInt16.toNat_add, UInt8.toNat_toUInt16]
      have hy_lt := n.y.toNat_lt
      change ((0x200 + n.y.toNat) % 65536) &&& (2 ^ 11 - 1) = 0x200 + n.y.toNat
      rw [Nat.and_two_pow_sub_one_eq_mod _ 11]; omega
    have hr1 : n1.ram = n.ram.set! (0x200 + n.y.toNat) 0xF8 := by rw [r1, hidx, ha]
    have hsz1 : n1.ram.size = 2048 := by rw [hr1, ByteArray.size_set!, hsz]
    -- 4 × INY ($822A..$822D)
    obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
    obtain ⟨p2, a2, _, y2, _, s2, r2, c2⟩ := step_iny_e n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 10 (by decide))
    rw [hn2] at p2 a2 y2 s2 r2 c2; have p2' : n2.pc = 0x822B := by rw [p2, p1']; decide
    obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
    obtain ⟨p3, a3, _, y3, _, s3, r3, c3⟩ := step_iny_e n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hb 11 (by decide))
    rw [hn3] at p3 a3 y3 s3 r3 c3; have p3' : n3.pc = 0x822C := by rw [p3, p2']; decide
    obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
    obtain ⟨p4, a4, _, y4, _, s4, r4, c4⟩ := step_iny_e n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 12 (by decide))
    rw [hn4] at p4 a4 y4 s4 r4 c4; have p4' : n4.pc = 0x822D := by rw [p4, p3']; decide
    obtain ⟨n5, hn5⟩ : ∃ x, (cpuTick.run n4).2 = x := ⟨_, rfl⟩
    obtain ⟨p5, a5, _, y5, pp5, s5, r5, c5⟩ := step_iny_e n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hb 13 (by decide))
    rw [hn5] at p5 a5 y5 pp5 s5 r5 c5; have p5' : n5.pc = 0x822E := by rw [p5, p4']; decide
    have hy5 : n5.y = n.y + 4 := by
      rw [y5, y4, y3, y2, y1, UInt8.add_assoc, UInt8.add_assoc, UInt8.add_assoc]; rfl
    have h4_eq : n4.y + 1 = n.y + 4 := by rw [← y5, hy5]
    have hop6 : opTable[(romByteAt n5.pc).toNat]! = (.BNE, .rel) := by
      rw [p5', show romByteAt 0x822E = 0xD0 from hb 14 (by decide)]
      exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
    obtain ⟨n6, hn6⟩ : ∃ x, (cpuTick.run n5).2 = x := ⟨_, rfl⟩
    obtain ⟨p6, a6, _, y6, _, s6, r6, c6⟩ :=
      ModeStep.step_branch n5 c5 (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; decide) .BNE rfl hop6
    rw [hn6] at p6 a6 y6 s6 r6 c6
    have htk6 : Bounds.tickN 6 n = n6 := by
      rw [show (6 : Nat) = 1 + 1 + 1 + 1 + 1 + 1 by rfl, tickN_succ, hn1, tickN_succ, hn2,
          tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5, tickN_succ, hn6, tickN_zero]
    cases m with
    | zero =>
      have hy_z : n.y + 4 = 0 := by simpa using hy_end
      have hbc : BranchCond .BNE n5.p = false := by
        dsimp [BranchCond]; rw [pp5, h4_eq, setNZ_Z_iff_e, hy_z]; rfl
      rw [hbc, p5'] at p6; simp only [Bool.false_eq_true, ↓reduceIte] at p6
      have : 6 * (0 + 1) = 6 := rfl
      rw [this, htk6]
      exact ⟨p6.trans (by decide), by rw [r6, r5, r4, r3, r2, hr1]; rfl,
        s6.trans (s5.trans (s4.trans (s3.trans (s2.trans s1)))),
        by rw [r6, r5, r4, r3, r2]; exact hsz1, c6⟩
    | succ m' =>
      have hy_nz : n.y + 4 ≠ 0 := by simpa using hy_mid 1 (by omega) (by omega)
      have hbc : BranchCond .BNE n5.p = true := by
        dsimp [BranchCond]; rw [pp5, h4_eq, setNZ_Z_iff_e, beq_false_of_ne hy_nz]; rfl
      rw [hbc, p5', show romByteAt (0x822E + 1) = 0xF7 from hb 15 (by decide)] at p6
      have p6' : n6.pc = 0x8227 := p6.trans (by decide)
      have hy6 : n6.y = n.y + 4 := by rw [y6, hy5]
      have ha6 : n6.a = 0xF8 := by rw [a6, a5, a4, a3, a2, a1, ha]
      have hr6 : n6.ram = n.ram.set! (0x200 + n.y.toNat) 0xF8 := by rw [r6, r5, r4, r3, r2, hr1]
      have hadd_u8 : ∀ a b : Nat, ((4 * a).toUInt8 + (4 * b).toUInt8) = (4 * (a + b)).toUInt8 := fun a b => by
        apply UInt8.toNat.inj
        simp only [UInt8.toNat_add, show ∀ x : Nat, x.toUInt8.toNat = x % 256 from fun _ => rfl]
        omega
      have hih := ih (by omega) n6 c6 p6' ha6 (by rw [hr6, ByteArray.size_set!, hsz])
        (by rw [hy6, UInt8.add_assoc]; show n.y + ((4 * 1).toUInt8 + (4 * (m' + 1)).toUInt8) = 0
            rw [hadd_u8]; simpa [Nat.add_comm] using hy_end)
        (fun j hj1 hjl => by
          rw [hy6, UInt8.add_assoc]; show n.y + ((4 * 1).toUInt8 + (4 * j).toUInt8) ≠ 0
          rw [hadd_u8]; simpa [Nat.add_comm] using hy_mid (j + 1) (by omega) (by omega))
      have htk : Bounds.tickN (6 * (m' + 1 + 1)) n = Bounds.tickN (6 * (m' + 1)) n6 := by
        have hadd : 6 * (m' + 1 + 1) = 6 + 6 * (m' + 1) := by omega
        rw [hadd, tickN_add, htk6]
      rw [htk]
      exact ⟨hih.1, by rw [hih.2.1, hy6, hr6]; rfl,
        hih.2.2.1.trans (s6.trans (s5.trans (s4.trans (s3.trans (s2.trans s1))))),
        hih.2.2.2.1, hih.2.2.2.2⟩

private theorem hideSpritesIter_outside (k : Nat) (y : UInt8) (ram : ByteArray) (hsz : ram.size = 2048)
    (a : Nat) (ha : a < 2048) (hout : a < 0x200 ∨ 0x300 ≤ a) :
    (hideSpritesIter k y ram).get! a = ram.get! a := by
  induction k generalizing y ram with
  | zero => rfl
  | succ m ih =>
    dsimp [hideSpritesIter]
    have hsz' : (ram.set! (0x200 + y.toNat) 0xF8).size = 2048 := by rw [ByteArray.size_set!, hsz]
    rw [ih (y + 4) _ hsz']
    have := y.toNat_lt
    exact ModeStep.ram_get!_set!_ne ram hsz (0x200 + y.toNat) a 0xF8 ha (by omega)

private theorem hideSpritesIter_size (k : Nat) (y : UInt8) (ram : ByteArray) (hsz : ram.size = 2048) :
    (hideSpritesIter k y ram).size = 2048 := by
  induction k generalizing y ram with
  | zero => exact hsz
  | succ m ih => exact ih (y + 4) _ (by rw [ByteArray.size_set!, hsz])

/-- **`MoveAllSpritesOffscreen` (`$8220 → $8230`)**: writes `0xF8` into all 64 OAM Y-bytes
(`$0200, $0204, …, $02FC`), preserves all bytes outside `$0200..$02FF`, and stops at `$8230` (`RTS`). -/
theorem moveAllSpritesOffscreen_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8220)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 387 n
    m.pc = 0x8230 ∧ m.ram = hideSpritesIter 64 0 n.ram ∧ m.s = n.s ∧
    (∀ a, a < 2048 → (a < 0x200 ∨ 0x300 ≤ a) → m.ram.get! a = n.ram.get! a) ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_screenTimer_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨_, hslM⟩, _⟩, _⟩, _⟩, _⟩, hw4A0⟩, _⟩
  have hb := fun i (hi : i < 17) => ModeStep.romByteAt_of_slice hslM i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, _, _, y1, s1, r1, c1⟩ :=
    step_ldy_imm_s n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 y1 s1 r1 c1; have p1' : n1.pc = 0x8222 := by rw [p1, hpc]; decide
  have hy1 : n1.y = 0 := by rw [y1, hpc]; exact hb 1 (by decide)
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, _, _, y2, s2, r2, c2⟩ :=
    step_bit_abr_e n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
      (by rw [p1', show (0x8222 : UInt16) + 1 = 0x8223 by decide, hw4A0]; decide)
  rw [hn2] at p2 y2 s2 r2 c2; have p2' : n2.pc = 0x8225 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  obtain ⟨p3, a3, _, y3, s3, r3, c3⟩ :=
    ModeStep.step_lda_imm n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hb 5 (by decide))
  rw [hn3] at p3 a3 y3 s3 r3 c3; have p3' : n3.pc = 0x8227 := by rw [p3, p2']; decide
  have ha3 : n3.a = 0xF8 := by rw [a3, p2']; exact hb 6 (by decide)
  have hy3 : n3.y = 0 := by rw [y3, y2, hy1]
  have hloop := sprInitLoop_exec 64 (by decide) n3 c3 p3' ha3 (by rw [r3, r2, r1, hsz])
    (by rw [hy3]; decide) (fun j hj1 hjl => by
      rw [hy3]; intro he
      have := congrArg UInt8.toNat he
      change (0 + (4 * j) % 256) % 256 = 0 at this; omega)
  have htk : Bounds.tickN 387 n = Bounds.tickN (6 * 64) n3 := by
    have heq387 : (387 : Nat) = 3 + 6 * 64 := by decide
    have h3 : Bounds.tickN 3 n = n3 := by
      rw [show (3 : Nat) = 1 + 1 + 1 by rfl, tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_zero]
    rw [heq387, tickN_add, h3]
  rw [htk]
  exact ⟨hloop.1, by rw [hloop.2.1, hy3, r3, r2, r1],
    hloop.2.2.1.trans (s3.trans (s2.trans s1)),
    fun a ha hout => by rw [hloop.2.1, hy3, r3, r2, r1]; exact hideSpritesIter_outside 64 0 n.ram hsz a ha hout,
    hloop.2.2.2.1, hloop.2.2.2.2⟩

/-- **Full `ResetSpritesAndScreenTimer` fire branch (`$889D → $88AD`, 394 CPU ticks)**:
when `ScreenTimer ($07A0) = 0`, calls `MoveAllSpritesOffscreen ($8220)` (clearing all 64 OAM Y-bytes
to `0xF8`), returns via `RTS`, arms `ScreenTimer ($07A0) := 7`, and increments `ScreenRoutineTask ($073C)`. -/
theorem resetSpritesAndScreenTimer_fire_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x889D)
    (hsz : n.ram.size = 2048) (hzero : n.ram.get! 0x7A0 = 0) :
    let m := Bounds.tickN 394 n
    m.pc = 0x88AD ∧
    m.ram.get! 0x7A0 = 7 ∧
    m.ram.get! 0x73C = n.ram.get! 0x73C + 1 ∧
    m.s = n.s ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_screenTimer_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨hsl, hslM⟩, hwA0⟩, hw8220⟩, _⟩, _⟩, _⟩, _⟩
  have hb := fun i (hi : i < 17) => ModeStep.romByteAt_of_slice hsl i hi
  have hbM := fun i (hi : i < 17) => ModeStep.romByteAt_of_slice hslM i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, _, _, _, pp1, s1, r1, c1⟩ :=
    step_lda_abr_p_e n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
      (by rw [hpc, show (0x889D : UInt16) + 1 = 0x889E by decide, hwA0]; decide)
  rw [hn1] at p1 pp1 s1 r1 c1; have p1' : n1.pc = 0x88A0 := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  have hop2 : opTable[(romByteAt n1.pc).toNat]! = (.BNE, .rel) := by
    rw [p1', show romByteAt 0x88A0 = 0xD0 from hb 3 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨p2, _, _, _, _, s2, r2, c2⟩ :=
    ModeStep.step_branch n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) .BNE rfl hop2
  rw [hn2] at p2 s2 r2 c2
  have hbc : BranchCond .BNE n1.p = false := by
    dsimp [BranchCond]
    rw [pp1, hpc, show (0x889D : UInt16) + 1 = 0x889E by decide, hwA0, setNZ_Z_iff_e,
        show (0x07A0 &&& 0x7FF : UInt16).toNat = 0x7A0 from rfl, hzero]; decide
  rw [hbc, p1'] at p2; simp only [Bool.false_eq_true, ↓reduceIte] at p2
  have p2' : n2.pc = 0x88A2 := p2.trans (by decide)
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  obtain ⟨p3, _, _, _, _, s3, r3, c3⟩ :=
    ModeStep.step_jsr_abw n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
      (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hb 5 (by decide))
  rw [hn3] at p3 s3 r3 c3
  have p3' : n3.pc = 0x8220 := by
    rw [p3, p2', show (0x88A2 : UInt16) + 1 = 0x88A3 by decide, hw8220]
  have hsz3 : n3.ram.size = 2048 := by rw [r3, ByteArray.size_set!, ByteArray.size_set!, r2, r1, hsz]
  have hmo := moveAllSpritesOffscreen_exec n3 c3 p3' hsz3
  obtain ⟨n4, hn4⟩ : ∃ x, Bounds.tickN 387 n3 = x := ⟨_, rfl⟩
  rw [hn4] at hmo
  have hs_arith := ModeStep.u8_stack_arith n.s
  have hs_st1 := ModeStep.u8_stack_arith (n.s - 1)
  have hsp_sub2 : n4.s = n.s - 2 := by rw [hmo.2.2.1, s3, s2, s1]
  have hsp_p1 : n4.s + 1 = n.s - 1 := by rw [hsp_sub2]; exact hs_arith.1
  have hsp_p2 : n4.s + 2 = n.s := by rw [hsp_sub2]; exact hs_arith.2.1
  have hst_out : ∀ u : UInt8, (stackAddr u &&& 0x7FF).toNat < 0x200 := fun u => (ModeStep.u8_stack_arith u).2.2.2.2.2.2.2.2
  have hst_lo : n4.ram.get! (stackAddr (n4.s + 1) &&& 0x7FF).toNat = 0xA4 := by
    rw [hsp_p1, hmo.2.2.2.1 _ hs_st1.2.2.2.2.2.2.1 (Or.inl (hst_out (n.s - 1))), r3, s2, s1,
        ModeStep.ram_get!_set!_eq _ (by rw [ByteArray.size_set!, r2, r1, hsz]) _ _ hs_st1.2.2.2.2.2.2.1, p2']
    decide
  have hst_hi : n4.ram.get! (stackAddr (n4.s + 2) &&& 0x7FF).toNat = 0x88 := by
    rw [hsp_p2, hmo.2.2.2.1 _ hs_arith.2.2.2.2.2.2.1 (Or.inl (hst_out n.s)), r3, s2, s1,
        ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, r2, r1, hsz]) _ _ _
          hs_arith.2.2.2.2.2.2.1 hs_arith.2.2.2.2.2.1,
        ModeStep.ram_get!_set!_eq _ (by rw [r2, r1, hsz]) _ _ hs_arith.2.2.2.2.2.2.1, p2']
    decide
  have h3c_eq : n4.ram.get! 0x73C = n.ram.get! 0x73C := by
    rw [hmo.2.2.2.1 0x73C (by omega) (Or.inr (by omega)), r3,
        ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, r2, r1, hsz]) _ 0x73C _ (by omega)
          (by have := hst_out (n2.s - 1); omega),
        ModeStep.ram_get!_set!_ne _ (by rw [r2, r1, hsz]) _ 0x73C _ (by omega)
          (by have := hst_out n2.s; omega),
        r2, r1]
  obtain ⟨n5, hn5⟩ : ∃ x, (cpuTick.run n4).2 = x := ⟨_, rfl⟩
  obtain ⟨p5, _, _, _, _, s5, r5, c5⟩ :=
    ModeStep.step_rts_imp n4 hmo.2.2.2.2.2 (by rw [hmo.1]; decide) (by rw [hmo.1]; decide)
      (by rw [hmo.1]; exact hbM 16 (by decide))
  rw [hn5] at p5 s5 r5 c5
  have p5' : n5.pc = 0x88A5 := by rw [p5, hst_lo, hst_hi]; decide
  have hrt := resetScreenTimer_exec n5 c5 p5' (by rw [r5, hmo.2.2.2.2.1])
  have htk : Bounds.tickN 394 n = Bounds.tickN 3 n5 := by
    have h12 : Bounds.tickN 3 n = n3 := by
      rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_zero]
    have h14 : Bounds.tickN 1 n4 = n5 := by
      rw [tickN_succ, hn5, tickN_zero]
    rw [show (394 : Nat) = ((3 + 387) + 1) + 3 by decide, tickN_add, tickN_add, tickN_add, h12, hn4, h14]
  rw [htk]
  exact ⟨hrt.1, hrt.2.2.1, by rw [hrt.2.2.2.1, r5, h3c_eq],
    hrt.2.2.2.2.1.trans (s5.trans hsp_p2), hrt.2.2.2.2.2.1, hrt.2.2.2.2.2.2⟩

/-- **Pure bridge to `FrameRuleGrid.screenTimerLoadT1`**:
once `ResetScreenTimer` (`$88A5`) arms `ScreenTimer := 7` at frame offset `sArm` into `OperMode_Task = 1`
(with `IntervalTimerControl = itcAfter c1 sArm`), `ScreenTimer` ticks `7 → 6` at the next reload
(`itcAfter c1 sArm + 1` frames), ticks `6 → 0` over `6 * 21 = 126` frames (`PhysicsTickRefinement.itc_21frame_period`),
and subtasks `8..12` take `16` frames (`sArm + itcAfter c1 sArm + 1 + 126 + 16 = screenTimerLoadT1 c1 sArm`). -/
theorem screenTimerLoadT1_bridge (c1 sArm : Nat) :
    let st7 := (7 : UInt8)
    sArm + NesMario.Bounds.FrameRuleGrid.itcAfter c1 sArm + 1 + 6 * 21 + 16 =
      NesMario.Bounds.FrameRuleGrid.screenTimerLoadT1 c1 sArm ∧
    iterN itcStep 21 0x14 = 0x14 ∧
    (st7.toNat - 1) * 21 = 126 := by
  refine ⟨?_, itc_21frame_period.1, by decide⟩
  unfold NesMario.Bounds.FrameRuleGrid.screenTimerLoadT1; omega

/-! ## Section 3: `StarFlagTaskControl` (`0 → 1 → 2 → 3 → 4`) Refinement -/

private theorem romSlice_starFlag_cert :
    ModeStep.romSliceEq 0xB2E9 [0xAD, 0x46, 0x07, 0xD0, 0x03, 0xEE, 0x46, 0x07] &&
    ModeStep.romSliceEq 0xD2F2
      [0xA0, 0x05, 0xAD, 0xFA, 0x07, 0xC9, 0x01, 0xF0, 0x0E,
       0xA0, 0x03, 0xC9, 0x03, 0xF0, 0x08, 0xA0, 0x00, 0xC9, 0x06, 0xF0, 0x02,
       0xA9, 0xFF, 0x8D, 0xD7, 0x06, 0x94, 0x1E, 0xEE, 0x46, 0x07, 0x60] &&
    ModeStep.romSliceEq 0xD312
      [0xAD, 0xF8, 0x07, 0x0D, 0xF9, 0x07, 0x0D, 0xFA, 0x07, 0xF0, 0xF1] &&
    ModeStep.romSliceEq 0xD34E
      [0xB5, 0xCF, 0xC9, 0x72, 0x90, 0x05, 0xD6, 0xCF, 0x4C, 0x65, 0xD3,
       0xAD, 0xD7, 0x06, 0xF0, 0x38, 0x30, 0x36, 0xA9, 0x16, 0x8D, 0xCB, 0x06] &&
    ModeStep.romSliceEq 0xD399
      [0xA9, 0x06, 0x9D, 0x96, 0x07, 0xEE, 0x46, 0x07, 0x60] &&
    (romWordAt 0xB2EA == 0x0746) && (romWordAt 0xB2EF == 0x0746) &&
    (romWordAt 0xD2F5 == 0x07FA) && (romWordAt 0xD30A == 0x06D7) &&
    (romWordAt 0xD30F == 0x0746) && (romWordAt 0xD313 == 0x07F8) &&
    (romWordAt 0xD316 == 0x07F9) && (romWordAt 0xD319 == 0x07FA) &&
    (romWordAt 0xD357 == 0xD365) && (romWordAt 0xD35A == 0x06D7) &&
    (romWordAt 0xD363 == 0x06CB) && (romWordAt 0xD39C == 0x0796) &&
    (romWordAt 0xD39F == 0x0746) := by
  native_decide

/-- **`PlayerEndLevel` `StarFlagTaskControl` `0 → 1` trigger (`$B2E9 → $B2F1`)**. -/
theorem starFlag_task0_to_1_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xB2E9)
    (hsz : n.ram.size = 2048) :
    (n.ram.get! 0x746 = 0 →
      let m := Bounds.tickN 3 n
      m.pc = 0xB2F1 ∧ m.ram = n.ram.set! 0x746 1 ∧ m.ram.size = 2048 ∧ LocalClean m) ∧
    (n.ram.get! 0x746 ≠ 0 →
      let m := Bounds.tickN 2 n
      m.pc = 0xB2F1 ∧ m.ram = n.ram ∧ LocalClean m) := by
  have hs := romSlice_starFlag_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsl0, _⟩, _⟩, _⟩, _⟩, hw46a⟩, hw46b⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hb := fun i (hi : i < 8) => ModeStep.romByteAt_of_slice hsl0 i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, _, _, _, pp1, _, r1, c1⟩ :=
    step_lda_abr_p_e n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
      (by rw [hpc, show (0xB2E9 : UInt16) + 1 = 0xB2EA by decide, hw46a]; decide)
  rw [hn1] at p1 pp1 r1 c1; have p1' : n1.pc = 0xB2EC := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  have hop2 : opTable[(romByteAt n1.pc).toNat]! = (.BNE, .rel) := by
    rw [p1', show romByteAt 0xB2EC = 0xD0 from hb 3 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_branch n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) .BNE rfl hop2
  rw [hn2] at p2 r2 c2
  refine ⟨fun hz => ?_, fun hnz => ?_⟩
  · have hbc : BranchCond .BNE n1.p = false := by
      dsimp [BranchCond]; rw [pp1, hpc, show (0xB2E9 : UInt16) + 1 = 0xB2EA by decide, hw46a, setNZ_Z_iff_e,
        show (0x0746 &&& 0x7FF : UInt16).toNat = 0x746 from rfl, hz]; decide
    rw [hbc, p1'] at p2; simp only [Bool.false_eq_true, ↓reduceIte] at p2
    have p2' : n2.pc = 0xB2EE := p2.trans (by decide)
    obtain ⟨p3, _, _, _, _, r3, c3⟩ :=
      ModeStep.step_inc_abr_ram n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
        (by rw [p2']; decide) (by rw [r2, r1, hsz]) (by rw [p2']; exact hb 5 (by decide))
        (by rw [p2', show (0xB2EE : UInt16) + 1 = 0xB2EF by decide, hw46b]; decide)
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, tickN_zero]
    rw [p2', show (0xB2EE : UInt16) + 1 = 0xB2EF by decide, hw46b, r2, r1] at r3
    change (cpuTick.run n2).2.ram = n.ram.set! 0x746 (n.ram.get! 0x746 + 1) at r3
    rw [hz] at r3
    exact ⟨by rw [p3, p2']; decide, r3, by rw [r3, ByteArray.size_set!, hsz], c3⟩
  · have hbc : BranchCond .BNE n1.p = true := by
      dsimp [BranchCond]; rw [pp1, hpc, show (0xB2E9 : UInt16) + 1 = 0xB2EA by decide, hw46a, setNZ_Z_iff_e]
      change !(n.ram.get! 0x746 == 0) = true; rw [beq_false_of_ne hnz]; rfl
    rw [hbc, p1', show romByteAt (0xB2EC + 1) = 0x03 from hb 4 (by decide)] at p2
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
    exact ⟨p2.trans (by decide), r2.trans r1, c2⟩

private theorem setFWC_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD309)
    (hsz : n.ram.size = 2048) (hx : n.x.toNat ≤ 6) :
    let m := Bounds.tickN 3 n
    let r1 := (n.ram.set! 0x6D7 n.a).set! (0x1E + n.x.toNat) n.y
    m.pc = 0xD311 ∧
    m.ram = r1.set! 0x746 (n.ram.get! 0x746 + 1) ∧
    m.ram.get! 0x6D7 = n.a ∧
    m.ram.get! (0x1E + n.x.toNat) = n.y ∧
    m.ram.get! 0x746 = n.ram.get! 0x746 + 1 ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_starFlag_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hsl1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hwD7⟩, hw46⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hb := fun i (hi : i < 32) => ModeStep.romByteAt_of_slice hsl1 i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, _, x1, y1, _, _, r1, c1⟩ :=
    ModeStep.step_sta_abw_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; exact hb 23 (by decide))
      (by rw [hpc, show (0xD309 : UInt16) + 1 = 0xD30A by decide, hwD7]; decide)
  rw [hn1] at p1 x1 y1 r1 c1; have p1' : n1.pc = 0xD30C := by rw [p1, hpc]; decide
  have hr1 : n1.ram = n.ram.set! 0x6D7 n.a := by
    rw [r1, hpc, show (0xD309 : UInt16) + 1 = 0xD30A by decide, hwD7]; rfl
  have hsz1 : n1.ram.size = 2048 := by rw [hr1, ByteArray.size_set!, hsz]
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    step_sty_zxw_e n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 26 (by decide))
  rw [hn2] at p2 r2 c2; have p2' : n2.pc = 0xD30E := by rw [p2, p1']; decide
  have hidx1E : (romByteAt (n1.pc + 1) + n1.x).toNat = 0x1E + n.x.toNat := by
    rw [p1', show romByteAt (0xD30C + 1) = 0x1E from hb 27 (by decide), x1]
    change (0x1E + n.x.toNat) % 256 = 0x1E + n.x.toNat; omega
  have hr2 : n2.ram = (n.ram.set! 0x6D7 n.a).set! (0x1E + n.x.toNat) n.y := by
    rw [r2, hidx1E, y1, hr1]
  have hsz2 : n2.ram.size = 2048 := by rw [hr2, ByteArray.size_set!, ByteArray.size_set!, hsz]
  obtain ⟨p3, _, _, _, _, r3, c3⟩ :=
    ModeStep.step_inc_abr_ram n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
      (by rw [p2']; decide) hsz2 (by rw [p2']; exact hb 28 (by decide))
      (by rw [p2', show (0xD30E : UInt16) + 1 = 0xD30F by decide, hw46]; decide)
  have hr3_get : n2.ram.get! 0x746 = n.ram.get! 0x746 := by
    rw [hr2, ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, hsz]) _ 0x746 _ (by omega) (by omega),
        ModeStep.ram_get!_set!_ne _ hsz 0x6D7 0x746 _ (by omega) (by decide)]
  have hr3 : (cpuTick.run n2).2.ram =
      ((n.ram.set! 0x6D7 n.a).set! (0x1E + n.x.toNat) n.y).set! 0x746 (n.ram.get! 0x746 + 1) := by
    rw [r3, p2', show (0xD30E : UInt16) + 1 = 0xD30F by decide, hw46]
    change n2.ram.set! 0x746 (n2.ram.get! 0x746 + 1) = _; rw [hr3_get, hr2]
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, tickN_zero]
  refine ⟨by rw [p3, p2']; decide, hr3, ?_, ?_, ?_,
    by rw [hr3, ByteArray.size_set!, ByteArray.size_set!, ByteArray.size_set!, hsz], c3⟩
  · rw [hr3, ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, ByteArray.size_set!, hsz]) 0x746 0x6D7 _ (by omega) (by decide),
        ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, hsz]) (0x1E + n.x.toNat) 0x6D7 _ (by omega) (by omega),
        ModeStep.ram_get!_set!_eq _ hsz 0x6D7 _ (by omega)]
  · rw [hr3, ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, ByteArray.size_set!, hsz]) 0x746 (0x1E + n.x.toNat) _ (by omega) (by omega),
        ModeStep.ram_get!_set!_eq _ (by rw [ByteArray.size_set!, hsz]) (0x1E + n.x.toNat) _ (by omega)]
  · rw [hr3, ModeStep.ram_get!_set!_eq _ (by rw [ByteArray.size_set!, ByteArray.size_set!, hsz]) 0x746 _ (by omega)]

/-- **`StarFlagTaskControl = 1` (`GameTimerFireworks`, `$D2F2 → $D311`)**:
for ANY `GameTimerDisplay+2` (`$07FA`), sets `FireworksCounter ($06D7)` (`1 / 3 / 6 / 0xFF`),
`Enemy_State,X ($1E + X)` (`5 / 3 / 0`), and increments `StarFlagTaskControl ($0746)` by `1` (`1 → 2`). -/
theorem gameTimerFireworks_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD2F2)
    (hsz : n.ram.size = 2048) (hx : n.x.toNat ≤ 6) :
    let d := n.ram.get! 0x7FA
    let fw : UInt8 := if d = 1 ∨ d = 3 ∨ d = 6 then d else 0xFF
    let st : UInt8 := if d = 1 then 5 else if d = 3 then 3 else 0
    ∃ k, (k = 7 ∨ k = 10 ∨ k = 13 ∨ k = 14) ∧
      let m := Bounds.tickN k n
      m.pc = 0xD311 ∧
      m.ram.get! 0x6D7 = fw ∧
      m.ram.get! (0x1E + n.x.toNat) = st ∧
      m.ram.get! 0x746 = n.ram.get! 0x746 + 1 ∧
      m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_starFlag_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hsl1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hwFA⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hb := fun i (hi : i < 32) => ModeStep.romByteAt_of_slice hsl1 i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, _, x1, y1, _, r1, c1⟩ := step_ldy_imm_s n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 x1 y1 r1 c1; have p1' : n1.pc = 0xD2F4 := by rw [p1, hpc]; decide
  have hy1 : n1.y = 5 := by rw [y1, hpc]; exact hb 1 (by decide)
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, a2, x2, y2, _, _, r2, c2⟩ :=
    step_lda_abr_p_e n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
      (by rw [p1', show (0xD2F4 : UInt16) + 1 = 0xD2F5 by decide, hwFA]; decide)
  rw [hn2] at p2 a2 x2 y2 r2 c2; have p2' : n2.pc = 0xD2F7 := by rw [p2, p1']; decide
  have ha2 : n2.a = n.ram.get! 0x7FA := by rw [a2, p1', show (0xD2F4 : UInt16) + 1 = 0xD2F5 by decide, hwFA, r1]; rfl
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  obtain ⟨p3, a3, x3, y3, pp3, _, r3, c3⟩ := ModeStep.step_cmp_imm n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hb 5 (by decide))
  rw [hn3] at p3 a3 x3 y3 pp3 r3 c3; have p3' : n3.pc = 0xD2F9 := by rw [p3, p2']; decide
  obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
  have hop4 : opTable[(romByteAt n3.pc).toNat]! = (.BEQ, .rel) := by
    rw [p3', show romByteAt 0xD2F9 = 0xF0 from hb 7 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨p4, a4, x4, y4, _, _, r4, c4⟩ :=
    ModeStep.step_branch n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide) .BEQ rfl hop4
  rw [hn4] at p4 a4 x4 y4 r4 c4
  by_cases hd1 : n.ram.get! 0x7FA = 1
  · have hbc : BranchCond .BEQ n3.p = true := by
      dsimp [BranchCond]; rw [pp3, p2', show romByteAt (0xD2F7 + 1) = 0x01 from hb 6 (by decide), cmpP_Z_iff_e, ha2, hd1]; rfl
    have p4' : n4.pc = 0xD309 := by rw [hbc, p3', show romByteAt (0xD2F9 + 1) = 0x0E from hb 8 (by decide)] at p4; exact p4.trans (by decide)
    have hsf := setFWC_exec n4 c4 p4' (by rw [r4, r3, r2, r1, hsz]) (by rw [x4, x3, x2, x1]; exact hx)
    refine ⟨7, Or.inl rfl, ?_⟩
    have htk4 : Bounds.tickN 4 n = n4 := by
      rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_zero]
    have htk7 : Bounds.tickN 7 n = Bounds.tickN 3 n4 := by
      rw [show (7 : Nat) = 4 + 3 by rfl, tickN_add, htk4]
    rw [htk7]
    have ha4 : n4.a = 1 := by rw [a4, a3, ha2, hd1]
    have hy4 : n4.y = 5 := by rw [y4, y3, y2, hy1]
    have hx4 : n4.x = n.x := by rw [x4, x3, x2, x1]
    have hr4 : n4.ram = n.ram := by rw [r4, r3, r2, r1]
    refine ⟨hsf.1, ?_, ?_, ?_, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2⟩
    · rw [hsf.2.2.1, ha4]; simp [hd1]
    · rw [← hx4, hsf.2.2.2.1, hy4]; simp [hd1]
    · rw [hsf.2.2.2.2.1, hr4]
  · have hbc4 : BranchCond .BEQ n3.p = false := by
      dsimp [BranchCond]; rw [pp3, p2', show romByteAt (0xD2F7 + 1) = 0x01 from hb 6 (by decide), cmpP_Z_iff_e, ha2]
      exact beq_false_of_ne hd1
    have p4' : n4.pc = 0xD2FB := by rw [hbc4, p3'] at p4; simp only [Bool.false_eq_true, ↓reduceIte] at p4; exact p4.trans (by decide)
    obtain ⟨n5, hn5⟩ : ∃ x, (cpuTick.run n4).2 = x := ⟨_, rfl⟩
    obtain ⟨p5, a5, x5, y5, _, r5, c5⟩ := step_ldy_imm_s n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hb 9 (by decide))
    rw [hn5] at p5 a5 x5 y5 r5 c5; have p5' : n5.pc = 0xD2FD := by rw [p5, p4']; decide
    have hy5 : n5.y = 3 := by rw [y5, p4']; exact hb 10 (by decide)
    obtain ⟨n6, hn6⟩ : ∃ x, (cpuTick.run n5).2 = x := ⟨_, rfl⟩
    obtain ⟨p6, a6, x6, y6, pp6, _, r6, c6⟩ := ModeStep.step_cmp_imm n5 c5 (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; exact hb 11 (by decide))
    rw [hn6] at p6 a6 x6 y6 pp6 r6 c6; have p6' : n6.pc = 0xD2FF := by rw [p6, p5']; decide
    obtain ⟨n7, hn7⟩ : ∃ x, (cpuTick.run n6).2 = x := ⟨_, rfl⟩
    have hop7 : opTable[(romByteAt n6.pc).toNat]! = (.BEQ, .rel) := by
      rw [p6', show romByteAt 0xD2FF = 0xF0 from hb 13 (by decide)]
      exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
    obtain ⟨p7, a7, x7, y7, _, _, r7, c7⟩ :=
      ModeStep.step_branch n6 c6 (by rw [p6']; decide) (by rw [p6']; decide) (by rw [p6']; decide) .BEQ rfl hop7
    rw [hn7] at p7 a7 x7 y7 r7 c7
    have ha5 : n5.a = n.ram.get! 0x7FA := by rw [a5, a4, a3, ha2]
    by_cases hd3 : n.ram.get! 0x7FA = 3
    · have hbc : BranchCond .BEQ n6.p = true := by
        dsimp [BranchCond]; rw [pp6, p5', show romByteAt (0xD2FD + 1) = 0x03 from hb 12 (by decide), cmpP_Z_iff_e, ha5, hd3]; rfl
      have p7' : n7.pc = 0xD309 := by rw [hbc, p6', show romByteAt (0xD2FF + 1) = 0x08 from hb 14 (by decide)] at p7; exact p7.trans (by decide)
      have hsf := setFWC_exec n7 c7 p7' (by rw [r7, r6, r5, r4, r3, r2, r1, hsz]) (by rw [x7, x6, x5, x4, x3, x2, x1]; exact hx)
      refine ⟨10, Or.inr (Or.inl rfl), ?_⟩
      have htk7' : Bounds.tickN 7 n = n7 := by
        rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5, tickN_succ, hn6, tickN_succ, hn7, tickN_zero]
      have htk10 : Bounds.tickN 10 n = Bounds.tickN 3 n7 := by
        rw [show (10 : Nat) = 7 + 3 by rfl, tickN_add, htk7']
      rw [htk10]
      have ha7 : n7.a = 3 := by rw [a7, a6, ha5, hd3]
      have hy7 : n7.y = 3 := by rw [y7, y6, hy5]
      have hx7 : n7.x = n.x := by rw [x7, x6, x5, x4, x3, x2, x1]
      have hr7 : n7.ram = n.ram := by rw [r7, r6, r5, r4, r3, r2, r1]
      refine ⟨hsf.1, ?_, ?_, ?_, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2⟩
      · rw [hsf.2.2.1, ha7]; simp [hd3]
      · rw [← hx7, hsf.2.2.2.1, hy7]; simp [hd3]
      · rw [hsf.2.2.2.2.1, hr7]
    · have hbc7 : BranchCond .BEQ n6.p = false := by
        dsimp [BranchCond]; rw [pp6, p5', show romByteAt (0xD2FD + 1) = 0x03 from hb 12 (by decide), cmpP_Z_iff_e, ha5]
        exact beq_false_of_ne hd3
      have p7' : n7.pc = 0xD301 := by rw [hbc7, p6'] at p7; simp only [Bool.false_eq_true, ↓reduceIte] at p7; exact p7.trans (by decide)
      obtain ⟨n8, hn8⟩ : ∃ x, (cpuTick.run n7).2 = x := ⟨_, rfl⟩
      obtain ⟨p8, a8, x8, y8, _, r8, c8⟩ := step_ldy_imm_s n7 c7 (by rw [p7']; decide) (by rw [p7']; decide) (by rw [p7']; exact hb 15 (by decide))
      rw [hn8] at p8 a8 x8 y8 r8 c8; have p8' : n8.pc = 0xD303 := by rw [p8, p7']; decide
      have hy8 : n8.y = 0 := by rw [y8, p7']; exact hb 16 (by decide)
      obtain ⟨n9, hn9⟩ : ∃ x, (cpuTick.run n8).2 = x := ⟨_, rfl⟩
      obtain ⟨p9, a9, x9, y9, pp9, _, r9, c9⟩ := ModeStep.step_cmp_imm n8 c8 (by rw [p8']; decide) (by rw [p8']; decide) (by rw [p8']; exact hb 17 (by decide))
      rw [hn9] at p9 a9 x9 y9 pp9 r9 c9; have p9' : n9.pc = 0xD305 := by rw [p9, p8']; decide
      obtain ⟨n10, hn10⟩ : ∃ x, (cpuTick.run n9).2 = x := ⟨_, rfl⟩
      have hop10 : opTable[(romByteAt n9.pc).toNat]! = (.BEQ, .rel) := by
        rw [p9', show romByteAt 0xD305 = 0xF0 from hb 19 (by decide)]
        exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
      obtain ⟨p10, a10, x10, y10, _, _, r10, c10⟩ :=
        ModeStep.step_branch n9 c9 (by rw [p9']; decide) (by rw [p9']; decide) (by rw [p9']; decide) .BEQ rfl hop10
      rw [hn10] at p10 a10 x10 y10 r10 c10
      have ha8 : n8.a = n.ram.get! 0x7FA := by rw [a8, a7, a6, ha5]
      have hx10 : n10.x = n.x := by rw [x10, x9, x8, x7, x6, x5, x4, x3, x2, x1]
      have hy10 : n10.y = 0 := by rw [y10, y9, hy8]
      have hr10 : n10.ram = n.ram := by rw [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
      by_cases hd6 : n.ram.get! 0x7FA = 6
      · have hbc : BranchCond .BEQ n9.p = true := by
          dsimp [BranchCond]; rw [pp9, p8', show romByteAt (0xD303 + 1) = 0x06 from hb 18 (by decide), cmpP_Z_iff_e, ha8, hd6]; rfl
        have p10' : n10.pc = 0xD309 := by rw [hbc, p9', show romByteAt (0xD305 + 1) = 0x02 from hb 20 (by decide)] at p10; exact p10.trans (by decide)
        have hsf := setFWC_exec n10 c10 p10' (by rw [hr10, hsz]) (by rw [hx10]; exact hx)
        refine ⟨13, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        have htk10' : Bounds.tickN 10 n = n10 := by
          rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5,
              tickN_succ, hn6, tickN_succ, hn7, tickN_succ, hn8, tickN_succ, hn9, tickN_succ, hn10, tickN_zero]
        have htk13 : Bounds.tickN 13 n = Bounds.tickN 3 n10 := by
          rw [show (13 : Nat) = 10 + 3 by rfl, tickN_add, htk10']
        rw [htk13]
        have ha10 : n10.a = 6 := by rw [a10, a9, ha8, hd6]
        refine ⟨hsf.1, ?_, ?_, ?_, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2⟩
        · rw [hsf.2.2.1, ha10]; simp [hd6]
        · rw [← hx10, hsf.2.2.2.1, hy10]; simp [hd6]
        · rw [hsf.2.2.2.2.1, hr10]
      · have hbc10 : BranchCond .BEQ n9.p = false := by
          dsimp [BranchCond]; rw [pp9, p8', show romByteAt (0xD303 + 1) = 0x06 from hb 18 (by decide), cmpP_Z_iff_e, ha8]
          exact beq_false_of_ne hd6
        have p10' : n10.pc = 0xD307 := by rw [hbc10, p9'] at p10; simp only [Bool.false_eq_true, ↓reduceIte] at p10; exact p10.trans (by decide)
        obtain ⟨n11, hn11⟩ : ∃ x, (cpuTick.run n10).2 = x := ⟨_, rfl⟩
        obtain ⟨p11, a11, x11, y11, _, r11, c11⟩ :=
          ModeStep.step_lda_imm n10 c10 (by rw [p10']; decide) (by rw [p10']; decide) (by rw [p10']; exact hb 21 (by decide))
        rw [hn11] at p11 a11 x11 y11 r11 c11
        have p11' : n11.pc = 0xD309 := by rw [p11, p10']; decide
        have ha11 : n11.a = 0xFF := by rw [a11, p10']; exact hb 22 (by decide)
        have hsf := setFWC_exec n11 c11 p11' (by rw [r11, hr10, hsz]) (by rw [x11, hx10]; exact hx)
        refine ⟨14, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
        have htk11' : Bounds.tickN 11 n = n11 := by
          rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5,
              tickN_succ, hn6, tickN_succ, hn7, tickN_succ, hn8, tickN_succ, hn9, tickN_succ, hn10, tickN_succ, hn11, tickN_zero]
        have htk14 : Bounds.tickN 14 n = Bounds.tickN 3 n11 := by
          rw [show (14 : Nat) = 11 + 3 by rfl, tickN_add, htk11']
        rw [htk14]
        have hx11 : n11.x = n.x := by rw [x11, hx10]
        have hy11 : n11.y = 0 := by rw [y11, hy10]
        have hr11 : n11.ram = n.ram := by rw [r11, hr10]
        refine ⟨hsf.1, ?_, ?_, ?_, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2⟩
        · rw [hsf.2.2.1, ha11]; simp [hd1, hd3, hd6]
        · rw [← hx11, hsf.2.2.2.1, hy11]; simp [hd1, hd3]
        · rw [hsf.2.2.2.2.1, hr11]

/-- **`AwardGameTimerPoints` Task 2 zero-check (`$D312 → $D311` / `$D31D`)**:
`StarFlagTaskControl ($0746)` increments (`2 → 3`) iff all three `GameTimerDisplay` digits
(`$07F8, $07F9, $07FA`) are `0`. -/
theorem awardGameTimerPoints_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD312)
    (hsz : n.ram.size = 2048) :
    let dAll := n.ram.get! 0x7F8 ||| n.ram.get! 0x7F9 ||| n.ram.get! 0x7FA
    (dAll = 0 →
      let m := Bounds.tickN 5 n
      m.pc = 0xD311 ∧ m.ram = n.ram.set! 0x746 (n.ram.get! 0x746 + 1) ∧
      m.ram.size = 2048 ∧ LocalClean m) ∧
    (dAll ≠ 0 →
      let m := Bounds.tickN 4 n
      m.pc = 0xD31D ∧ m.ram = n.ram ∧ LocalClean m) := by
  have hs := romSlice_starFlag_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hsl1⟩, hsl2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hw46⟩, hwF8⟩, hwF9⟩, hwFA⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hb := fun i (hi : i < 11) => ModeStep.romByteAt_of_slice hsl2 i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, _, r1, c1⟩ :=
    step_lda_abr_p_e n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
      (by rw [hpc, show (0xD312 : UInt16) + 1 = 0xD313 by decide, hwF8]; decide)
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xD315 := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, _, _, r2, c2⟩ :=
    step_ora_abr_e n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; decide) (by rw [p1']; exact hb 3 (by decide))
      (by rw [p1', show (0xD315 : UInt16) + 1 = 0xD316 by decide, hwF9]; decide)
  rw [hn2] at p2 a2 r2 c2; have p2' : n2.pc = 0xD318 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  obtain ⟨p3, _, _, _, pp3, _, r3, c3⟩ :=
    step_ora_abr_e n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
      (by rw [p2']; decide) (by rw [p2']; exact hb 6 (by decide))
      (by rw [p2', show (0xD318 : UInt16) + 1 = 0xD319 by decide, hwFA]; decide)
  rw [hn3] at p3 pp3 r3 c3; have p3' : n3.pc = 0xD31B := by rw [p3, p2']; decide
  have hval : n2.a ||| n2.ram.get! (romWordAt (n2.pc + 1) &&& 0x7FF).toNat =
      n.ram.get! 0x7F8 ||| n.ram.get! 0x7F9 ||| n.ram.get! 0x7FA := by
    rw [a2, a1, hpc, show (0xD312 : UInt16) + 1 = 0xD313 by decide, hwF8,
        p1', show (0xD315 : UInt16) + 1 = 0xD316 by decide, hwF9,
        p2', show (0xD318 : UInt16) + 1 = 0xD319 by decide, hwFA, r2, r1]; rfl
  obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
  have hop4 : opTable[(romByteAt n3.pc).toNat]! = (.BEQ, .rel) := by
    rw [p3', show romByteAt 0xD31B = 0xF0 from hb 9 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨p4, _, _, _, _, _, r4, c4⟩ :=
    ModeStep.step_branch n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide) .BEQ rfl hop4
  rw [hn4] at p4 r4 c4
  refine ⟨fun hz => ?_, fun hnz => ?_⟩
  · have hbc : BranchCond .BEQ n3.p = true := by
      dsimp [BranchCond]; rw [pp3, hval, setNZ_Z_iff_e, beq_iff_eq.mpr hz]
    have p4' : n4.pc = 0xD30E := by
      rw [hbc, p3', show romByteAt (0xD31B + 1) = 0xF1 from hb 10 (by decide)] at p4; exact p4.trans (by decide)
    obtain ⟨p5, _, _, _, _, r5, c5⟩ :=
      ModeStep.step_inc_abr_ram n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; decide)
        (by rw [p4']; decide) (by rw [r4, r3, r2, r1, hsz])
        (by rw [p4']; exact ModeStep.romByteAt_of_slice hsl1 28 (by decide))
        (by rw [p4', show (0xD30E : UInt16) + 1 = 0xD30F by decide, hw46]; decide)
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, tickN_zero]
    rw [p4', show (0xD30E : UInt16) + 1 = 0xD30F by decide, hw46, r4, r3, r2, r1] at r5
    exact ⟨by rw [p5, p4']; decide, r5, by rw [r5, ByteArray.size_set!, hsz], c5⟩
  · have hbc : BranchCond .BEQ n3.p = false := by
      dsimp [BranchCond]; rw [pp3, hval, setNZ_Z_iff_e, beq_false_of_ne hnz]
    rw [hbc, p3'] at p4; simp only [Bool.false_eq_true, ↓reduceIte] at p4
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_zero]
    exact ⟨p4.trans (by decide), r4.trans (r3.trans (r2.trans r1)), c4⟩

/-- **`RaiseFlagSetoffFworks` Task 3 (`$D34E → $D365` / `$D359`)**:
decrements `Enemy_Y_Position,X ($CF + X)` by `1` per frame while `≥ 0x72`, and branches to `SetoffF`
(`$D359`) without modifying `$CF + X` once `< 0x72` — exact `cpuTick` refinement of
`EndLevelCoupling.flagRaiseStep`. -/
theorem raiseFlagSetoffFworks_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD34E)
    (hsz : n.ram.size = 2048) (hx : n.x.toNat ≤ 6) :
    let idx := 0xCF + n.x.toNat
    let y := n.ram.get! idx
    (y.toNat ≥ 0x72 →
      let m := Bounds.tickN 5 n
      m.pc = 0xD365 ∧ m.ram = n.ram.set! idx (y - 1) ∧
      m.ram.get! idx = y - 1 ∧ m.ram.get! 0x746 = n.ram.get! 0x746 ∧
      m.ram.size = 2048 ∧ LocalClean m) ∧
    (y.toNat < 0x72 →
      let m := Bounds.tickN 3 n
      m.pc = 0xD359 ∧ m.ram = n.ram ∧ LocalClean m) := by
  have hs := romSlice_starFlag_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hsl3⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hw65⟩, _⟩, _⟩, _⟩, _⟩
  have hb := fun i (hi : i < 23) => ModeStep.romByteAt_of_slice hsl3 i hi
  have hidx_cf : ∀ x : UInt8, x.toNat ≤ 6 → (0xCF + x).toNat = 0xCF + x.toNat := fun x hxl => by
    change (0xCF + x.toNat) % 256 = 0xCF + x.toNat; omega
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, x1, _, _, _, r1, c1⟩ :=
    step_lda_zxr_e n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 a1 x1 r1 c1; have p1' : n1.pc = 0xD350 := by rw [p1, hpc]; decide
  have ha1 : n1.a = n.ram.get! (0xCF + n.x.toNat) := by
    rw [a1, hpc, show romByteAt (0xD34E + 1) = 0xCF from hb 1 (by decide), hidx_cf n.x hx]
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, _, x2, _, pp2, _, r2, c2⟩ :=
    ModeStep.step_cmp_imm n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
  rw [hn2] at p2 x2 pp2 r2 c2; have p2' : n2.pc = 0xD352 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  have hop3 : opTable[(romByteAt n2.pc).toNat]! = (.BCC, .rel) := by
    rw [p2', show romByteAt 0xD352 = 0x90 from hb 4 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨p3, _, x3, _, _, _, r3, c3⟩ :=
    ModeStep.step_branch n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) .BCC rfl hop3
  rw [hn3] at p3 x3 r3 c3
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · have hbc : BranchCond .BCC n2.p = false := by
      dsimp [BranchCond]; rw [pp2, p1', show romByteAt (0xD350 + 1) = 0x72 from hb 3 (by decide), cmpP_C_iff_e, ha1]
      rw [show (0x72 : UInt8).toNat = 0x72 from rfl, decide_eq_true hge]; rfl
    rw [hbc, p2'] at p3; simp only [Bool.false_eq_true, ↓reduceIte] at p3
    have p3' : n3.pc = 0xD354 := p3.trans (by decide)
    obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
    obtain ⟨p4, _, _, _, _, _, r4, c4⟩ :=
      step_dec_zxr_e n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [r3, r2, r1, hsz]) (by rw [p3']; exact hb 6 (by decide))
    rw [hn4] at p4 r4 c4; have p4' : n4.pc = 0xD356 := by rw [p4, p3']; decide
    have hr4 : n4.ram = n.ram.set! (0xCF + n.x.toNat) (n.ram.get! (0xCF + n.x.toNat) - 1) := by
      rw [r4, p3', show romByteAt (0xD354 + 1) = 0xCF from hb 7 (by decide), x3, x2, x1, hidx_cf n.x hx, r3, r2, r1]
    obtain ⟨p5, _, _, _, _, _, r5, c5⟩ :=
      ModeStep.step_jmp_abw n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; decide)
        (by rw [p4']; decide) (by rw [p4']; exact hb 8 (by decide))
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, tickN_zero]
    refine ⟨by rw [p5, p4', show (0xD356 : UInt16) + 1 = 0xD357 by decide, hw65],
      by rw [r5, hr4],
      by rw [r5, hr4, ModeStep.ram_get!_set!_eq n.ram hsz (0xCF + n.x.toNat) _ (by omega)],
      by rw [r5, hr4, ModeStep.ram_get!_set!_ne n.ram hsz (0xCF + n.x.toNat) 0x746 _ (by omega) (by omega)],
      by rw [r5, hr4, ByteArray.size_set!, hsz], c5⟩
  · have hbc : BranchCond .BCC n2.p = true := by
      dsimp [BranchCond]; rw [pp2, p1', show romByteAt (0xD350 + 1) = 0x72 from hb 3 (by decide), cmpP_C_iff_e, ha1,
        show (0x72 : UInt8).toNat = 0x72 from rfl, decide_eq_false (Nat.not_le_of_lt hlt)]; rfl
    rw [hbc, p2', show romByteAt (0xD352 + 1) = 0x05 from hb 5 (by decide)] at p3
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_zero]
    exact ⟨p3.trans (by decide), r3.trans (r2.trans r1), c3⟩

/-- **`SetoffF` (`$D359 → $D396` / `$D365`)**: branches to `DrawFlagSetTimer ($D396)` when
`FireworksCounter ($06D7) = 0` or negative (`≥ 0x80`), otherwise queues fireworks
`EnemyFrenzyBuffer ($06CB) := 0x16` and jumps to `DrawStarFlag ($D365)`. -/
theorem setoffF_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD359)
    (hsz : n.ram.size = 2048) :
    let fw := n.ram.get! 0x6D7
    (fw = 0 →
      let m := Bounds.tickN 2 n
      m.pc = 0xD396 ∧ m.ram = n.ram ∧ LocalClean m) ∧
    (0x80 ≤ fw.toNat →
      let m := Bounds.tickN 3 n
      m.pc = 0xD396 ∧ m.ram = n.ram ∧ LocalClean m) ∧
    (fw ≠ 0 → fw.toNat < 0x80 →
      let m := Bounds.tickN 5 n
      m.pc = 0xD365 ∧ m.ram = n.ram.set! 0x6CB 0x16 ∧ m.ram.size = 2048 ∧ LocalClean m) := by
  have hs := romSlice_starFlag_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hsl3⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hwD7⟩, hwCB⟩, _⟩, _⟩
  have hb := fun i (hi : i < 23) => ModeStep.romByteAt_of_slice hsl3 i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, _, _, _, pp1, _, r1, c1⟩ :=
    step_lda_abr_p_e n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; exact hb 11 (by decide))
      (by rw [hpc, show (0xD359 : UInt16) + 1 = 0xD35A by decide, hwD7]; decide)
  rw [hn1] at p1 pp1 r1 c1; have p1' : n1.pc = 0xD35C := by rw [p1, hpc]; decide
  have hop2 : opTable[(romByteAt n1.pc).toNat]! = (.BEQ, .rel) := by
    rw [p1', show romByteAt 0xD35C = 0xF0 from hb 14 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, pp2, _, r2, c2⟩ :=
    ModeStep.step_branch n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) .BEQ rfl hop2
  rw [hn2] at p2 pp2 r2 c2
  have hop3 : opTable[(romByteAt 0xD35E).toNat]! = (.BMI, .rel) := by
    have hb16 : romByteAt 0xD35E = 0x30 := hb 16 (by decide)
    rw [hb16]; exact extraOp_of_mem_e (by simp [extraOpsE])
  refine ⟨fun hz => ?_, fun hneg => ?_, fun hnz hpos => ?_⟩
  · have hbc : BranchCond .BEQ n1.p = true := by
      dsimp [BranchCond]; rw [pp1, hpc, show (0xD359 : UInt16) + 1 = 0xD35A by decide, hwD7, setNZ_Z_iff_e]
      change (n.ram.get! 0x6D7 == 0) = true; exact beq_iff_eq.mpr hz
    rw [hbc, p1', show romByteAt (0xD35C + 1) = 0x38 from hb 15 (by decide)] at p2
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
    exact ⟨p2.trans (by decide), r2.trans r1, c2⟩
  · have hnz : n.ram.get! 0x6D7 ≠ 0 := by intro he; rw [he] at hneg; simp at hneg
    have hbc2 : BranchCond .BEQ n1.p = false := by
      dsimp [BranchCond]; rw [pp1, hpc, show (0xD359 : UInt16) + 1 = 0xD35A by decide, hwD7, setNZ_Z_iff_e]
      change (n.ram.get! 0x6D7 == 0) = false; exact beq_false_of_ne hnz
    have p2' : n2.pc = 0xD35E := by rw [hbc2, p1'] at p2; simp only [Bool.false_eq_true, ↓reduceIte] at p2; exact p2.trans (by decide)
    obtain ⟨p3, _, _, _, _, _, r3, c3⟩ :=
      ModeStep.step_branch n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) .BMI rfl (by rw [p2']; exact hop3)
    have hbc3 : BranchCond .BMI n2.p = true := by
      dsimp [BranchCond]; rw [pp2, pp1, hpc, show (0xD359 : UInt16) + 1 = 0xD35A by decide, hwD7, setNZ_N_iff_e]
      change decide (0x80 ≤ (n.ram.get! 0x6D7).toNat) = true; simp [hneg]
    rw [hbc3, p2', show romByteAt (0xD35E + 1) = 0x36 from hb 17 (by decide)] at p3
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, tickN_zero]
    exact ⟨p3.trans (by decide), r3.trans (r2.trans r1), c3⟩
  · have hbc2 : BranchCond .BEQ n1.p = false := by
      dsimp [BranchCond]; rw [pp1, hpc, show (0xD359 : UInt16) + 1 = 0xD35A by decide, hwD7, setNZ_Z_iff_e]
      change (n.ram.get! 0x6D7 == 0) = false; exact beq_false_of_ne hnz
    have p2' : n2.pc = 0xD35E := by rw [hbc2, p1'] at p2; simp only [Bool.false_eq_true, ↓reduceIte] at p2; exact p2.trans (by decide)
    obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
    obtain ⟨p3, _, _, _, _, _, r3, c3⟩ :=
      ModeStep.step_branch n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) .BMI rfl (by rw [p2']; exact hop3)
    rw [hn3] at p3 r3 c3
    have hbc3 : BranchCond .BMI n2.p = false := by
      dsimp [BranchCond]; rw [pp2, pp1, hpc, show (0xD359 : UInt16) + 1 = 0xD35A by decide, hwD7, setNZ_N_iff_e]
      change decide (0x80 ≤ (n.ram.get! 0x6D7).toNat) = false; simp [Nat.not_le_of_lt hpos]
    have p3' : n3.pc = 0xD360 := by rw [hbc3, p2'] at p3; simp only [Bool.false_eq_true, ↓reduceIte] at p3; exact p3.trans (by decide)
    obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
    obtain ⟨p4, a4, _, _, _, r4, c4⟩ :=
      ModeStep.step_lda_imm n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 18 (by decide))
    rw [hn4] at p4 a4 r4 c4; have p4' : n4.pc = 0xD362 := by rw [p4, p3']; decide
    have ha4 : n4.a = 0x16 := by rw [a4, p3']; exact hb 19 (by decide)
    obtain ⟨p5, _, _, _, _, _, r5, c5⟩ :=
      ModeStep.step_sta_abw_ram n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; decide)
        (by rw [p4']; decide) (by rw [p4']; exact hb 20 (by decide))
        (by rw [p4', show (0xD362 : UInt16) + 1 = 0xD363 by decide, hwCB]; decide)
    have htk5 : Bounds.tickN 5 n = (cpuTick.run n4).2 := by
      rw [show (5 : Nat) = 1 + 1 + 1 + 1 + 1 by rfl, tickN_add, tickN_add, tickN_add, tickN_add]
      simp only [tickN_succ, tickN_zero, hn1, hn2, hn3, hn4]
    rw [htk5]
    have hr5 : (cpuTick.run n4).2.ram = n.ram.set! 0x6CB 0x16 := by
      rw [r5, p4', show (0xD362 : UInt16) + 1 = 0xD363 by decide, hwCB, ha4, r4, r3, r2, r1]; rfl
    exact ⟨by rw [p5, p4']; decide, hr5, by rw [hr5, ByteArray.size_set!, hsz], c5⟩

/-- **`DrawFlagSetTimer` (`$D399 → $D3A1`)**: sets `EnemyIntervalTimer,X ($0796 + X) := 6` and
increments `StarFlagTaskControl ($0746)` by `1` (`3 → 4`). -/
theorem drawFlagSetTimer_inc_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD399)
    (hsz : n.ram.size = 2048) (hx : n.x.toNat ≤ 6) :
    let m := Bounds.tickN 3 n
    m.pc = 0xD3A1 ∧
    m.ram.get! (0x796 + n.x.toNat) = 6 ∧
    m.ram.get! 0x746 = n.ram.get! 0x746 + 1 ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_starFlag_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hsl4⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hw96⟩, hw46⟩
  have hb := fun i (hi : i < 9) => ModeStep.romByteAt_of_slice hsl4 i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, x1, _, _, r1, c1⟩ :=
    ModeStep.step_lda_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 a1 x1 r1 c1; have p1' : n1.pc = 0xD39B := by rw [p1, hpc]; decide
  have ha1 : n1.a = 6 := by rw [a1, hpc]; exact hb 1 (by decide)
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    step_sta_absIdx_e n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; decide) true (by rw [p1']; exact hb 2 (by decide))
      (by rw [p1', show (0xD39B : UInt16) + 1 = 0xD39C by decide, hw96]; decide)
  rw [hn2] at p2 r2 c2; simp only [↓reduceIte] at r2
  have p2' : n2.pc = 0xD39E := by rw [p2, p1']; decide
  have hidx : ((romWordAt (n1.pc + 1) + n1.x.toUInt16) &&& 0x7FF).toNat = 0x796 + n.x.toNat := by
    rw [p1', show (0xD39B : UInt16) + 1 = 0xD39C by decide, hw96, x1,
        UInt16.toNat_and, UInt16.toNat_add, UInt8.toNat_toUInt16]
    change ((0x796 + n.x.toNat) % 65536) &&& (2 ^ 11 - 1) = 0x796 + n.x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod _ 11]; omega
  have hr2 : n2.ram = n.ram.set! (0x796 + n.x.toNat) 6 := by rw [r2, hidx, ha1, r1]
  have hsz2 : n2.ram.size = 2048 := by rw [hr2, ByteArray.size_set!, hsz]
  obtain ⟨p3, _, _, _, _, r3, c3⟩ :=
    ModeStep.step_inc_abr_ram n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
      (by rw [p2']; decide) hsz2 (by rw [p2']; exact hb 5 (by decide))
      (by rw [p2', show (0xD39E : UInt16) + 1 = 0xD39F by decide, hw46]; decide)
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, tickN_zero]
  have hr3 : (cpuTick.run n2).2.ram =
      (n.ram.set! (0x796 + n.x.toNat) 6).set! 0x746 (n.ram.get! 0x746 + 1) := by
    rw [r3, p2', show (0xD39E : UInt16) + 1 = 0xD39F by decide, hw46, hr2]
    change (n.ram.set! (0x796 + n.x.toNat) 6).set! 0x746 ((n.ram.set! (0x796 + n.x.toNat) 6).get! 0x746 + 1) = _
    rw [ModeStep.ram_get!_set!_ne n.ram hsz (0x796 + n.x.toNat) 0x746 6 (by omega) (by omega)]
  refine ⟨by rw [p3, p2']; decide, ?_, ?_,
    by rw [hr3, ByteArray.size_set!, ByteArray.size_set!, hsz], c3⟩
  · rw [hr3, ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, hsz]) 0x746 (0x796 + n.x.toNat) _ (by omega) (by omega),
        ModeStep.ram_get!_set!_eq n.ram hsz (0x796 + n.x.toNat) 6 (by omega)]
  · rw [hr3, ModeStep.ram_get!_set!_eq _ (by rw [ByteArray.size_set!, hsz]) 0x746 _ (by omega)]

/-- **Direct bridge to `EndLevelCoupling.flagRaiseStep` (`32` frames `0x90 → 0x71` + transition)**:
every `cpuTick` execution of `RaiseFlagSetoffFworks` (`$D34E`) matches `EndLevelCoupling.flagRaiseStep`
bit-for-bit on `Enemy_Y_Position,X ($CF + X)` and matches `31` decrements (`0x90 → 0x71`) plus the
`32`nd transition frame into `SetoffF` (`$D359`). -/
theorem raiseFlag_32frames_bridge (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD34E)
    (hsz : n.ram.size = 2048) (hx : n.x.toNat ≤ 6) :
    let y := n.ram.get! (0xCF + n.x.toNat)
    (match NesMario.Endgame.EndLevelCoupling.flagRaiseStep y.toNat with
      | some y' =>
        let m := Bounds.tickN 5 n
        m.pc = 0xD365 ∧ (m.ram.get! (0xCF + n.x.toNat)).toNat = y'
      | none =>
        let m := Bounds.tickN 3 n
        m.pc = 0xD359 ∧ m.ram = n.ram) ∧
    NesMario.Endgame.EndLevelCoupling.flagRaiseIter 31 NesMario.Endgame.EndLevelCoupling.starFlagInitY = some 0x71 ∧
    NesMario.Endgame.EndLevelCoupling.flagRaiseIter 32 NesMario.Endgame.EndLevelCoupling.starFlagInitY = none ∧
    NesMario.Endgame.EndLevelCoupling.flagRaiseFrames NesMario.Endgame.EndLevelCoupling.starFlagInitY = 32 := by
  have hex := raiseFlagSetoffFworks_exec n hc hpc hsz hx
  refine ⟨?_, NesMario.Endgame.EndLevelCoupling.flagRaiseIter_31, NesMario.Endgame.EndLevelCoupling.flagRaiseIter_32,
    NesMario.Endgame.EndLevelCoupling.flagRaiseFrames_init⟩
  dsimp only [NesMario.Endgame.EndLevelCoupling.flagRaiseStep, NesMario.Endgame.EndLevelCoupling.starFlagStopY]
  by_cases hlt : (n.ram.get! (0xCF + n.x.toNat)).toNat < 0x72
  · simp only [hlt, ↓reduceIte]
    have h := hex.2 hlt; exact ⟨h.1, h.2.1⟩
  · simp only [hlt, ↓reduceIte]
    have hge : 0x72 ≤ (n.ram.get! (0xCF + n.x.toNat)).toNat := Nat.le_of_not_lt hlt
    have h := hex.1 hge
    refine ⟨h.1, ?_⟩
    rw [h.2.2.1, UInt8.toNat_sub_of_le _ 1 (by
      show (1 : UInt8).toNat ≤ (n.ram.get! (0xCF + n.x.toNat)).toNat; change 1 ≤ _; omega)]
    rfl

end NesMario.Proofs.EndgameLoadTick

#print axioms NesMario.Proofs.EndgameLoadTick.resetScreenTimer_exec
#print axioms NesMario.Proofs.EndgameLoadTick.resetSpritesAndScreenTimer_wait_exec
#print axioms NesMario.Proofs.EndgameLoadTick.moveAllSpritesOffscreen_exec
#print axioms NesMario.Proofs.EndgameLoadTick.resetSpritesAndScreenTimer_fire_exec
#print axioms NesMario.Proofs.EndgameLoadTick.screenTimerLoadT1_bridge
#print axioms NesMario.Proofs.EndgameLoadTick.starFlag_task0_to_1_exec
#print axioms NesMario.Proofs.EndgameLoadTick.gameTimerFireworks_exec
#print axioms NesMario.Proofs.EndgameLoadTick.awardGameTimerPoints_exec
#print axioms NesMario.Proofs.EndgameLoadTick.raiseFlagSetoffFworks_exec
#print axioms NesMario.Proofs.EndgameLoadTick.setoffF_exec
#print axioms NesMario.Proofs.EndgameLoadTick.drawFlagSetTimer_inc_exec
#print axioms NesMario.Proofs.EndgameLoadTick.raiseFlag_32frames_bridge
