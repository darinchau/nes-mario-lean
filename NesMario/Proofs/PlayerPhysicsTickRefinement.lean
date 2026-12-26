import NesMario.Proofs.PhysicsTickRefinement
import NesMario.Bounds.FrameRuleGrid
import NesMario.Endgame.Room84R3And83Cert
import NesMario.Endgame.Rooms11And12Cert

/-!
# Direct `NesMario.cpuTick` Refinement of Player Movement, Skid & Flagpole X-Window (`PlayerPhysicsTickRefinement`)

Proves exact 6502 execution theorems directly from `NesMario.cpuTick` + `NesMario.smbPrg` (under
explicit `LocalClean`, i.e., `prg = smbPrg`, `frozen = false`, `dmaPending = false`, `NmiQuiet`):

1. **`AutoControlPlayer` (`$B0E6..$B0E8 → $B0E9`)**:
   - `autoControlPlayer_exec`: executes `STA $06FC`, overwriting `SavedJoypad1Bits` with `A` before
     falling directly into `PlayerCtrlRoutine` (`$B0E9`).
   - `autoControlPlayer_right_bridge`: for `A = 0x01`, sets `$06FC := 0x01` (right-button input
     modeled by `FrameRuleGrid.stepAutoRight` / `Task0CastleWalk`).
2. **`ProcSkid` (`$B5B3..$B5C5`)**:
   - `procSkid_exec`: exact both-branch proof showing that when `Player_XSpeedAbsolute ($0700) < 0x0B`
     (`11`), `Player_MovingDir ($45) := PlayerFacingDir ($33)`, `Player_X_Speed ($57) := 0`, and
     `Player_X_MoveForce ($0705) := 0`; when `≥ 0x0B`, skips straight to `SetAnimSpd ($B5C5)` with
     `$45`, `$57`, and `$0705` untouched — refining the `$b5b6` skid-stop used across
     `Room84R3And83Cert`, `Rooms11And12Cert`, and `Room42ExactCert`!
3. **`MoveObjectHorizontally` (`$BF0F..$BF4C`) & `MovePlayerHorizontally` (`$BF09..$BF4C`)**:
   - `moveObjectHorizontally_exec`: full `cpuTick` proof for ANY object slot `X ≤ 0x0F`, proving the
     exact 24-bit subpixel position update on `(PageLoc $6D+X, X_Pos $86+X, X_MoveForce $0400+X)`
     by `16 * s8(vx)` (modulo `2^24`), returning signed pixel delta `(vx_hi + carry)` in `A`!
   - `movePlayerHorizontally_exec`: covers both `JumpspringAnimCtrl ($070E) ≠ 0` (early return) and
     `JumpspringAnimCtrl = 0` (`X := 0`, player update `x24' ≡ x24 + 16 * s8(vx) (mod 2^24)`).
4. **`RetXC` (`$E429..$E431`) & `HandleClimbing` X-window (`$DE2E..$DE39`)**:
   - `retXC_exec`: stores `SprObject_X_Position,X ($86 + X) &&& 0x0F` into `$04` and restores `A := $03`.
   - `handleClimbing_window_exec`: enters `ChkForFlagpole ($DE39)` iff `6 ≤ ram[0x04].toNat < 10`,
     otherwise exits at `ExHC ($DE38)`.
   - `retXC_then_handleClimbing_iff` + `w83_handleClimbing_cpuTick_iff` + `w11_handleClimbing_cpuTick_iff`:
     bridges `Room84R3And83Cert.w83_handleClimbing_px_iff` (`3414..3417`) and
     `Rooms11And12Cert.w11_handleClimbing_px_iff` (`3158..3161`) directly to `NesMario.cpuTick`!
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option Elab.async false

namespace NesMario.Proofs.PlayerPhysicsTick

open NesMario NesMario.Static NesMario.Bounds

/-! ## Section 1: Minimal `LocalClean` Opcode Helpers -/

private theorem ppu3pre_frozen_p (n : Nes) : (ppu3pre n).frozen = n.frozen := by
  rw [ppu3pre, Ppu_tick_frozen, Ppu_tick_frozen]
private theorem ppu3pre_dmaPending_p (n : Nes) : (ppu3pre n).dmaPending = n.dmaPending := by
  rw [ppu3pre, Ppu_tick_dmaPending, Ppu_tick_dmaPending]

private theorem busRead_frozen_ne_p (n : Nes) (hd : n.dmaPending = false) (a : UInt16) (ha : a ≠ 0x4015) :
    (busRead n a).1.frozen = n.frozen := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_frozen]
    have h1 := readCpu_frozen_ne (ppu3pre (apuTick n)) a ha; rw [hrc] at h1
    simpa [ppu3pre_frozen_p, apuTick] using h1

private theorem busRead_dmaPending_pres_p (n : Nes) (hd : n.dmaPending = false) (a : UInt16) :
    (busRead n a).1.dmaPending = false := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_dmaPending]
    have h1 := readCpu_dmaPending (ppu3pre (apuTick n)) a; rw [hrc] at h1
    simpa [ppu3pre_dmaPending_p, apuTick, hd] using h1

private theorem fetch_clean_p (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hf : n.frozen = false) (hd : n.dmaPending = false) :
    (fetch.run n).1 = romByteAt n.pc ∧ (fetch.run n).2.pc = n.pc + 1 ∧
    (fetch.run n).2.prg = smbPrg ∧ (fetch.run n).2.frozen = false ∧
    (fetch.run n).2.dmaPending = false := by
  refine ⟨fetch_eq_romByteAt n hpc hprg, fetch_run_pc n, (fetch_run_prg n).trans hprg, ?_, ?_⟩
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.frozen = false
    rw [busRead_frozen_ne_p { n with pc := n.pc + 1 } hd n.pc (ModeStep.ne_4015_of_ge_8000 hpc)]; exact hf
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.dmaPending = false
    exact busRead_dmaPending_pres_p { n with pc := n.pc + 1 } hd n.pc

private theorem rawWrite_frozen_ne_p (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4015) :
    (rawWrite n a v).frozen = n.frozen := by
  rw [rawWrite]; dsimp [poll]; rw [Ppu_tick_frozen, writeCpu_frozen_ne _ a v ha, ppu3pre_frozen_p]; rfl

private theorem rawWrite_dmaPending_ne_p (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4014) :
    (rawWrite n a v).dmaPending = n.dmaPending := by
  rw [rawWrite]; dsimp [poll]; rw [Ppu_tick_dmaPending, writeCpu_dmaPending_ne _ a v ha, ppu3pre_dmaPending_p]; rfl

private theorem rawWrite_ram_lt_p (n : Nes) (a : UInt16) (v : UInt8) (ha : a < 0x2000) :
    (rawWrite n a v).ram = n.ram.set! (a &&& 0x7FF).toNat v := by
  rw [rawWrite_ram, ite_eq_left ha]

private theorem mode_eq_p {a b : Mode} (h : (a == b) = true) : a = b := by
  cases b <;> cases a <;> first | rfl | contradiction

private theorem op_pair_eq_p {a b : Mn} {c d : Mode}
    (ha : (a == b) = true) (hc : (c == d) = true) : (a, c) = (b, d) := by
  have h1 : a = b := by cases b <;> cases a <;> first | rfl | contradiction
  exact Prod.ext h1 (mode_eq_p hc)

private def extraOpsP : List (UInt8 × Mn × Mode) :=
  [(0x09, .ORA, .imm), (0x65, .ADC, .zpr), (0x6A, .RAR, .acc),
   (0x95, .STA, .zxw), (0x9D, .STA, .axw), (0xB5, .LDA, .zxr), (0xBD, .LDA, .axr)]

private theorem extraOpsP_check :
    (extraOpsP.all fun (opc, mn, md) =>
      opTable[opc.toNat]!.fst == mn && opTable[opc.toNat]!.snd == md) = true := by
  native_decide

private theorem extraOp_of_mem_p {opc : UInt8} {mn : Mn} {md : Mode}
    (hm : (opc, mn, md) ∈ extraOpsP) : opTable[opc.toNat]! = (mn, md) := by
  have h := List.all_eq_true.mp extraOpsP_check (opc, mn, md) hm
  simp only [Bool.and_eq_true] at h
  rcases hp : opTable[opc.toNat]! with ⟨x, y⟩
  rw [hp] at h
  exact op_pair_eq_p h.1 h.2

private theorem setNZ_Z_iff_p (p v : UInt8) : (setNZ p v &&& Flag.Z != 0) = (v == 0) := by
  have hc : ((List.range 256).all fun i => (List.range 256).all fun j =>
    ((setNZ i.toUInt8 j.toUInt8 &&& Flag.Z != 0) == (j.toUInt8 == 0))) = true := by native_decide
  have h1 := List.all_eq_true.mp hc p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  have h2 := List.all_eq_true.mp h1 v.toNat (List.mem_range.mpr v.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8, ModeStep.toNat_toUInt8] at h2; exact beq_iff_eq.mp h2

private theorem setNZ_N_iff_p (p v : UInt8) : (setNZ p v &&& Flag.N != 0) = decide (0x80 ≤ v.toNat) := by
  have hc : ((List.range 256).all fun i => (List.range 256).all fun j =>
    ((setNZ i.toUInt8 j.toUInt8 &&& Flag.N != 0) == decide (0x80 ≤ j.toUInt8.toNat))) = true := by native_decide
  have h1 := List.all_eq_true.mp hc p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  have h2 := List.all_eq_true.mp h1 v.toNat (List.mem_range.mpr v.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8, ModeStep.toNat_toUInt8] at h2; exact beq_iff_eq.mp h2

private theorem setNZ_C_pres_p (p v : UInt8) : (setNZ p v &&& Flag.C != 0) = (p &&& Flag.C != 0) := by
  have hc : ((List.range 256).all fun i => (List.range 256).all fun j =>
    ((setNZ i.toUInt8 j.toUInt8 &&& Flag.C != 0) == (i.toUInt8 &&& Flag.C != 0))) = true := by native_decide
  have h1 := List.all_eq_true.mp hc p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  have h2 := List.all_eq_true.mp h1 v.toNat (List.mem_range.mpr v.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8, ModeStep.toNat_toUInt8] at h2; exact beq_iff_eq.mp h2

private theorem setFlag_C_eq_p (p : UInt8) (b : Bool) : (setFlag p Flag.C b &&& Flag.C != 0) = b := by
  have hc : ((List.range 256).all fun i =>
    ((setFlag i.toUInt8 Flag.C true &&& Flag.C != 0) == true) &&
    ((setFlag i.toUInt8 Flag.C false &&& Flag.C != 0) == false)) = true := by native_decide
  have h1 := List.all_eq_true.mp hc p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8] at h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  cases b
  · exact h1.2
  · exact h1.1

private theorem setFlag_V_C_pres_p (p : UInt8) (b : Bool) : (setFlag p Flag.V b &&& Flag.C != 0) = (p &&& Flag.C != 0) := by
  have hc : ((List.range 256).all fun i =>
    ((setFlag i.toUInt8 Flag.V true &&& Flag.C != 0) == (i.toUInt8 &&& Flag.C != 0)) &&
    ((setFlag i.toUInt8 Flag.V false &&& Flag.C != 0) == (i.toUInt8 &&& Flag.C != 0))) = true := by native_decide
  have h1 := List.all_eq_true.mp hc p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8] at h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  cases b
  · exact h1.2
  · exact h1.1

private theorem cmpP_C_iff_p (p a c : UInt8) : (cmpP p a c &&& Flag.C != 0) = decide (c.toNat ≤ a.toNat) := by
  dsimp [cmpP]; rw [setNZ_C_pres_p, setFlag_C_eq_p]
  by_cases hge : c.toNat ≤ a.toNat
  · rw [show decide (a ≥ c) = true from decide_eq_true (show c.toNat ≤ a.toNat from hge)]; simp [hge]
  · rw [show decide (a ≥ c) = false from decide_eq_false (show ¬ c.toNat ≤ a.toNat from hge)]; simp [hge]

private theorem u16_hi_ne_zero_iff_p (x : UInt16) (hx : x.toNat < 512) :
    (x &&& (0xFF00 : UInt16) != 0) = decide (256 ≤ x.toNat) := by
  have hc : ((List.range 512).all fun i =>
    ((i.toUInt16 &&& (0xFF00 : UInt16) != 0) == decide (256 ≤ i))) = true := by native_decide
  have h := List.all_eq_true.mp hc x.toNat (List.mem_range.mpr hx)
  have hx_eq : x.toNat.toUInt16 = x := UInt16.toNat.inj (Nat.mod_eq_of_lt (by omega))
  rw [hx_eq] at h; exact beq_iff_eq.mp h

private theorem rdM_run_eq_p (s : Nes) (a : UInt16) :
    ((rdM a).run s).2 = { (busRead s a).1 with rm := (busRead s a).2 } := by
  rw [rdM, StateT.run_bind, bindId, rd, StateT.run_modifyGet, setRm, StateT.run_modify]; rfl

private theorem rdM_clean_p (x : Nes) (a : UInt16) (hp : x.prg = smbPrg) (hf : x.frozen = false)
    (hd : x.dmaPending = false) (ha : a < 0x2000) :
    let z := ((rdM a).run x).2
    z.pc = x.pc ∧ z.a = x.a ∧ z.x = x.x ∧ z.y = x.y ∧ z.p = x.p ∧ z.s = x.s ∧
    z.ram = x.ram ∧ z.prg = smbPrg ∧ z.frozen = false ∧ z.dmaPending = false ∧
    z.rm = x.ram.get! (a &&& 0x7FF).toNat := by
  rw [rdM_run_eq_p]
  exact ⟨busRead_pc x a, busRead_a x a, busRead_x x a, busRead_y x a, busRead_p x a, busRead_s x a,
    busRead_ram x a, by change (busRead x a).1.prg = _; rw [busRead_prg, hp],
    by change (busRead x a).1.frozen = false; rw [busRead_frozen_ne_p x hd a (ModeStep.ne_4015_of_lt_2000 ha)]; exact hf,
    busRead_dmaPending_pres_p x hd a, by change (busRead x a).2 = _; exact busRead_ram_val x a ha⟩

private theorem mAbsIdx_run_p (i : UInt8) (fix : Bool) (s0 : Nes) (lo hi : UInt8) (s2 s3 : Nes)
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

private theorem u8_lt_2000_p (v : UInt8) : v.toUInt16 < 0x2000 :=
  ModeStep.u8_toUInt16_lt_2000 v

private theorem fetch3_abw_p (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536) :
    ∃ (o1 lo hi : UInt8) (s0 s2 s3 : Nes),
      fetch.run n = (o1, s0) ∧ fetch.run s0 = (lo, s2) ∧ fetch.run s2 = (hi, s3) ∧
      o1 = romByteAt n.pc ∧
      (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) = romWordAt (n.pc + 1) ∧
      s3.pc = n.pc + 3 ∧ s3.a = n.a ∧ s3.x = n.x ∧ s3.y = n.y ∧ s3.p = n.p ∧
      s3.s = n.s ∧ s3.ram = n.ram ∧ s3.prg = smbPrg ∧
      s3.frozen = false ∧ s3.dmaPending = false := by
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_p n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  obtain ⟨lo, s2, hf2⟩ : ∃ l s, fetch.run s0 = (l, s) := ⟨_, _, rfl⟩
  have h2 := fetch_clean_p s0 h1.2.2.1 (by rw [h1.2.1]; exact hpc1) h1.2.2.2.1 h1.2.2.2.2; rw [hf2] at h2; dsimp only at h2
  obtain ⟨hi, s3, hf3⟩ : ∃ h s, fetch.run s2 = (h, s) := ⟨_, _, rfl⟩
  have h3 := fetch_clean_p s2 h2.2.2.1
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

private theorem fetch2_zp_p (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) :
    ∃ (o1 z : UInt8) (s0 s2 : Nes),
      fetch.run n = (o1, s0) ∧ fetch.run s0 = (z, s2) ∧
      o1 = romByteAt n.pc ∧ z = romByteAt (n.pc + 1) ∧
      s2.pc = n.pc + 2 ∧ s2.a = n.a ∧ s2.x = n.x ∧ s2.y = n.y ∧ s2.p = n.p ∧
      s2.s = n.s ∧ s2.ram = n.ram ∧ s2.prg = smbPrg ∧
      s2.frozen = false ∧ s2.dmaPending = false := by
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_p n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  obtain ⟨z, s2, hf2⟩ : ∃ l s, fetch.run s0 = (l, s) := ⟨_, _, rfl⟩
  have h2 := fetch_clean_p s0 h1.2.2.1 (by rw [h1.2.1]; exact hpc1) h1.2.2.2.1 h1.2.2.2.2; rw [hf2] at h2; dsimp only at h2
  refine ⟨o1, z, s0, s2, hf1, hf2, h1.1, by rw [h2.1, h1.2.1],
    by rw [h2.2.1, h1.2.1, UInt16.add_assoc]; rfl,
    by have r2 := fetch_run_a s0; rw [hf2] at r2; have r1 := fetch_run_a n; rw [hf1] at r1; exact r2.trans r1,
    by have r2 := fetch_run_x s0; rw [hf2] at r2; have r1 := fetch_run_x n; rw [hf1] at r1; exact r2.trans r1,
    by have r2 := fetch_run_y s0; rw [hf2] at r2; have r1 := fetch_run_y n; rw [hf1] at r1; exact r2.trans r1,
    by have r2 := fetch_run_p s0; rw [hf2] at r2; have r1 := fetch_run_p n; rw [hf1] at r1; exact r2.trans r1,
    by have r2 := fetch_run_s s0; rw [hf2] at r2; have r1 := fetch_run_s n; rw [hf1] at r1; exact r2.trans r1,
    by have r2 := fetch_run_ram s0; rw [hf2] at r2; have r1 := fetch_run_ram n; rw [hf1] at r1; exact r2.trans r1,
    h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩

private theorem step_imp_acc_p (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (mn : Mn) (md : Mode) (hmd : md = .imp ∨ md = .acc) (hop : opTable[(romByteAt n.pc).toNat]! = (mn, md))
    (hnw : writesMemMn mn = false) :
    ∃ s1 : Nes, (cpuTick.run n).2 = ((exec mn).run s1).2 ∧
      (cpuTick.run n).2.prg = smbPrg ∧ NmiQuiet (cpuTick.run n).2 ∧
      s1.pc = n.pc + 1 ∧ s1.a = n.a ∧ s1.x = n.x ∧ s1.y = n.y ∧ s1.p = n.p ∧
      s1.s = n.s ∧ s1.ram = n.ram ∧ s1.frozen = false ∧ s1.dmaPending = false := by
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_p n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  have hop' : opTable[o1.toNat]! = (mn, md) := by rw [h1.1]; exact hop
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop']; intro hw; rw [hnw] at hw; cases hw)
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop'] at hstep; dsimp only at hstep
  have hs1_eq : ((addr md).run s0).2 = ((rdM s0.pc).run s0).2 := by rcases hmd with rfl | rfl <;> rfl
  have hrd := rdM_run_eq_p s0 s0.pc
  have hne : s0.pc ≠ 0x4015 := by rw [h1.2.1]; exact ModeStep.ne_4015_of_ge_8000 hpc1
  refine ⟨((rdM s0.pc).run s0).2, by rw [hstep, hs1_eq], by rw [cpuTick_prg, hc.1], hq',
    by rw [hrd]; dsimp only; rw [busRead_pc, h1.2.1],
    by rw [hrd]; dsimp only; rw [busRead_a]; have := fetch_run_a n; rw [hf1] at this; exact this,
    by rw [hrd]; dsimp only; rw [busRead_x]; have := fetch_run_x n; rw [hf1] at this; exact this,
    by rw [hrd]; dsimp only; rw [busRead_y]; have := fetch_run_y n; rw [hf1] at this; exact this,
    by rw [hrd]; dsimp only; rw [busRead_p]; have := fetch_run_p n; rw [hf1] at this; exact this,
    by rw [hrd]; dsimp only; rw [busRead_s]; have := fetch_run_s n; rw [hf1] at this; exact this,
    by rw [hrd]; dsimp only; rw [busRead_ram]; have := fetch_run_ram n; rw [hf1] at this; exact this,
    by rw [hrd]; dsimp only; rw [busRead_frozen_ne_p s0 h1.2.2.2.2 s0.pc hne]; exact h1.2.2.2.1,
    by rw [hrd]; dsimp only; exact busRead_dmaPending_pres_p s0 h1.2.2.2.2 s0.pc⟩

private theorem step_accOp_p (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (mn : Mn) (f : UInt8 → Bool → UInt8 × Bool)
    (hop : opTable[(romByteAt n.pc).toNat]! = (mn, .acc))
    (hex : ∀ s, ((exec mn).run s).2 = ((accOp f).run s).2)
    (hnw : writesMemMn mn = false) :
    let rc := f n.a (n.p &&& Flag.C != 0)
    let m := (cpuTick.run n).2
    m.pc = n.pc + 1 ∧ m.a = rc.1 ∧ m.x = n.x ∧ m.y = n.y ∧
    m.p = setNZ (setFlag n.p Flag.C rc.2) rc.1 ∧ m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨s1, hst, hprg, hq, p1, a1, x1, y1, f1, st1, r1, fz1, dp1⟩ :=
    step_imp_acc_p n hc hpc0 hpc1 mn .acc (Or.inr rfl) hop hnw
  rw [hst, hex] at hprg hq ⊢
  dsimp [accOp, flag]
  exact ⟨p1, by rw [a1, f1], x1, y1, by rw [a1, f1], st1, r1, hprg, fz1, dp1, hq⟩

private theorem step_dey_p (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x88) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 1 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y - 1 ∧
    m.p = setNZ n.p (n.y - 1) ∧ m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨s1, hst, hprg, hq, p1, a1, x1, y1, f1, st1, r1, fz1, dp1⟩ :=
    step_imp_acc_p n hc hpc0 hpc1 .DEY .imp (Or.inl rfl)
      (by rw [hb]; exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])) rfl
  rw [hst] at hprg hq ⊢
  dsimp [exec, setY]
  exact ⟨p1, a1, x1, by rw [y1], by rw [f1, y1], st1, r1, hprg, fz1, dp1, hq⟩

private theorem step_lda_imm_p (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xA9) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 2 ∧ m.a = romByteAt (n.pc + 1) ∧ m.x = n.x ∧ m.y = n.y ∧
    m.p = setNZ n.p (romByteAt (n.pc + 1)) ∧ m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, z, s0, s2, hf1, hf2, ho1, hz, hpc2, _, hx2, hy2, hp2, hs2, hr2, _, hfz2, hdp2⟩ :=
    fetch2_zp_p n hc hpc0 hpc1
  have hop : opTable[o1.toNat]! = (.LDA, .imm) := by rw [ho1, hb]; exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw; cases hw)
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have haddr : ((addr .imm).run s0).2 = { s2 with rm := z } := by
    change ((do let v ← fetch; setRm v).run s0).2 = _; rw [StateT.run_bind, bindId, hf2]; rfl
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, haddr] at hprg' hq' ⊢
  dsimp [exec, setA]
  exact ⟨hpc2, hz, hx2, hy2, by rw [hp2, hz], hs2, hr2, hprg', hfz2, hdp2, hq'⟩

private theorem step_ora_imm_p (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x09) :
    let m := (cpuTick.run n).2
    let v := n.a ||| romByteAt (n.pc + 1)
    m.pc = n.pc + 2 ∧ m.a = v ∧ m.x = n.x ∧ m.y = n.y ∧
    m.p = setNZ n.p v ∧ m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, z, s0, s2, hf1, hf2, ho1, hz, hpc2, ha2, hx2, hy2, hp2, hs2, hr2, _, hfz2, hdp2⟩ :=
    fetch2_zp_p n hc hpc0 hpc1
  have hop : opTable[o1.toNat]! = (.ORA, .imm) := by rw [ho1, hb]; exact extraOp_of_mem_p (by simp [extraOpsP])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw; cases hw)
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have haddr : ((addr .imm).run s0).2 = { s2 with rm := z } := by
    change ((do let v ← fetch; setRm v).run s0).2 = _; rw [StateT.run_bind, bindId, hf2]; rfl
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, haddr] at hprg' hq' ⊢
  dsimp [exec, setA]
  exact ⟨hpc2, by rw [ha2, hz], hx2, hy2, by rw [hp2, ha2, hz], hs2, hr2, hprg', hfz2, hdp2, hq'⟩

private theorem step_lda_abr_p (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0xAD) (hram : romWordAt (n.pc + 1) < 0x2000) :
    let m := (cpuTick.run n).2
    let v := n.ram.get! (romWordAt (n.pc + 1) &&& 0x7FF).toNat
    m.pc = n.pc + 3 ∧ m.a = v ∧ m.x = n.x ∧ m.y = n.y ∧
    m.p = setNZ n.p v ∧ m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, lo, hi, s0, s2, s3, hf1, hf2, hf3, ho1, hw, hpc3, _, hx3, hy3, hp3, hs3, hr3, hprg3, hfz3, hdp3⟩ :=
    fetch3_abw_p n hc hpc0 hpc1 hpc2 hlt
  have hop : opTable[o1.toNat]! = (.LDA, .abr) := by rw [ho1, hb]; exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw'; cases hw')
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have haddr : ((addr .abr).run s0).2 = ((rdM (romWordAt (n.pc + 1))).run { s3 with ta := romWordAt (n.pc + 1) }).2 := by
    change ((do let l ← fetch; let h ← fetch; setTa (l.toUInt16 ||| (h.toUInt16 <<< 8)); let t ← getTa; rdM t).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; dsimp only; rw [StateT.run_bind, bindId, hf3]; dsimp only; rw [hw]; rfl
  obtain ⟨z, hz⟩ : ∃ z, ((rdM (romWordAt (n.pc + 1))).run { s3 with ta := romWordAt (n.pc + 1) }).2 = z := ⟨_, rfl⟩
  have hm := rdM_clean_p { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1)) hprg3 hfz3 hdp3 hram
  rw [hz] at hm
  rcases hm with ⟨zpc, _, zx, zy, zp, zs, zram, _, zfz, zdp, zrm⟩
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, haddr, hz] at hprg' hq' ⊢
  dsimp [exec, setA]
  exact ⟨zpc.trans hpc3, by rw [zrm, hr3], zx.trans hx3, zy.trans hy3,
    by rw [zp, hp3, zrm, hr3], zs.trans hs3, zram.trans hr3, hprg', zfz, zdp, hq'⟩

private theorem step_lda_zxr_p (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xB5) :
    let m := (cpuTick.run n).2
    let idx := (romByteAt (n.pc + 1) + n.x).toNat
    let v := n.ram.get! idx
    m.pc = n.pc + 2 ∧ m.a = v ∧ m.x = n.x ∧ m.y = n.y ∧
    m.p = setNZ n.p v ∧ m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, z, s0, s2, hf1, hf2, ho1, hz, hpc2, _, hx2, hy2, hp2, hs2, hr2, hprg2, hfz2, hdp2⟩ :=
    fetch2_zp_p n hc hpc0 hpc1
  have hop : opTable[o1.toNat]! = (.LDA, .zxr) := by rw [ho1, hb]; exact extraOp_of_mem_p (by simp [extraOpsP])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw'; cases hw')
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have hx0 : s0.x = n.x := by have := fetch_run_x n; rw [hf1] at this; exact this
  have haddr : ((addr .zxr).run s0).2 = ((rdM (z + n.x).toUInt16).run { ((rdM z.toUInt16).run s2).2 with ta := (z + n.x).toUInt16 }).2 := by
    change ((do let zz ← fetch; rdM zz.toUInt16; setTa (zz + s0.x).toUInt16; let t ← getTa; rdM t).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; dsimp only; rw [hx0]; rfl
  rcases rdM_clean_p s2 z.toUInt16 hprg2 hfz2 hdp2 (u8_lt_2000_p z)
    with ⟨p1, _, x1, y1, f1, st1, r1, prg1, fz1, dp1, _⟩
  rcases rdM_clean_p { ((rdM z.toUInt16).run s2).2 with ta := (z + n.x).toUInt16 } (z + n.x).toUInt16
    prg1 fz1 dp1 (u8_lt_2000_p (z + n.x))
    with ⟨p2, _, x2, y2, f2, st2, r2, _, fz2, dp2, rm2⟩
  have hrm_eq : (((rdM (z + n.x).toUInt16).run { ((rdM z.toUInt16).run s2).2 with ta := (z + n.x).toUInt16 }).2).rm =
      n.ram.get! (romByteAt (n.pc + 1) + n.x).toNat := by
    rw [rm2, ModeStep.u8_toUInt16_and_7FF, r1, hr2, hz]
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, haddr] at hprg' hq' ⊢
  exact ⟨p2.trans (p1.trans hpc2), hrm_eq, x2.trans (x1.trans hx2), y2.trans (y1.trans hy2),
    by change setNZ _ _ = _; rw [f2, f1, hp2, hrm_eq],
    st2.trans (st1.trans hs2), r2.trans (r1.trans hr2), hprg', fz2, dp2, hq'⟩

private theorem step_sta_zxw_p (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x95) :
    let m := (cpuTick.run n).2
    let idx := (romByteAt (n.pc + 1) + n.x).toNat
    m.pc = n.pc + 2 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y ∧ m.p = n.p ∧ m.s = n.s ∧
    m.ram = n.ram.set! idx n.a ∧ LocalClean m := by
  obtain ⟨o1, z, s0, s2, hf1, hf2, ho1, hz, hpc2, ha2, hx2, hy2, hp2, hs2, hr2, hprg2, hfz2, hdp2⟩ :=
    fetch2_zp_p n hc hpc0 hpc1
  have hop : opTable[o1.toNat]! = (.STA, .zxw) := by rw [ho1, hb]; exact extraOp_of_mem_p (by simp [extraOpsP])
  have hx0 : s0.x = n.x := by have := fetch_run_x n; rw [hf1] at this; exact this
  have haddr : ((addr .zxw).run s0).2 = { ((rdM z.toUInt16).run s2).2 with ta := (z + n.x).toUInt16 } := by
    change ((do let zz ← fetch; rdM zz.toUInt16; setTa (zz + s0.x).toUInt16).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; dsimp only; rw [hx0]; rfl
  rcases rdM_clean_p s2 z.toUInt16 hprg2 hfz2 hdp2 (u8_lt_2000_p z)
    with ⟨p1, a1, x1, y1, f1, st1, r1, _, fz1, dp1, _⟩
  have hlt := u8_lt_2000_p (z + n.x)
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by
    rw [hf1]; dsimp only; rw [hop]; intro _
    exact Or.inl ⟨rfl, Or.inl (by rw [haddr]; exact ModeStep.isPpuCtrl_of_lt_2000 hlt)⟩)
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
    by rw [rawWrite_ram_lt_p _ _ _ hlt, ModeStep.u8_toUInt16_and_7FF, r1, hr2, a1, ha2, hz],
    hprg',
    by rw [rawWrite_frozen_ne_p _ _ _ (ModeStep.ne_4015_of_lt_2000 hlt)]; exact fz1,
    by rw [rawWrite_dmaPending_ne_p _ _ _ (ModeStep.ne_4014_of_lt_2000 hlt)]; exact dp1,
    hq'⟩

private theorem step_adc_zpr_p (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x65) :
    let m := (cpuTick.run n).2
    let v := n.ram.get! (romByteAt (n.pc + 1)).toNat
    let r : UInt16 := n.a.toUInt16 + v.toUInt16 + (if n.p &&& Flag.C != 0 then 1 else 0)
    m.pc = n.pc + 2 ∧ m.a = r.toUInt8 ∧ m.x = n.x ∧ m.y = n.y ∧
    (m.p &&& Flag.C != 0) = (r &&& 0xFF00 != 0) ∧
    m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, z, s0, s2, hf1, hf2, ho1, hz, hpc2, ha2, hx2, hy2, hp2, hs2, hr2, hprg2, hfz2, hdp2⟩ :=
    fetch2_zp_p n hc hpc0 hpc1
  have hop : opTable[o1.toNat]! = (.ADC, .zpr) := by rw [ho1, hb]; exact extraOp_of_mem_p (by simp [extraOpsP])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw'; cases hw')
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have haddr : ((addr .zpr).run s0).2 = ((rdM z.toUInt16).run { s2 with ta := z.toUInt16 }).2 := by
    change ((do let zz ← fetch; setTa zz.toUInt16; let t ← getTa; rdM t).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; rfl
  obtain ⟨z1, hz1⟩ : ∃ z1, ((rdM z.toUInt16).run { s2 with ta := z.toUInt16 }).2 = z1 := ⟨_, rfl⟩
  have hm := rdM_clean_p { s2 with ta := z.toUInt16 } z.toUInt16 hprg2 hfz2 hdp2 (u8_lt_2000_p z)
  rw [hz1] at hm
  rcases hm with ⟨p1, a1, x1, y1, f1, st1, r1, _, fz1, dp1, rm1⟩
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, haddr, hz1] at hprg' hq' ⊢
  dsimp [exec, adc]
  have hrm_eq : z1.rm = n.ram.get! (romByteAt (n.pc + 1)).toNat := by
    rw [rm1, ModeStep.u8_toUInt16_and_7FF, hr2, hz]
  refine ⟨p1.trans hpc2, by rw [a1, ha2, hrm_eq, f1, hp2], x1.trans hx2, y1.trans hy2, ?_,
    st1.trans hs2, r1.trans hr2, hprg', fz1, dp1, hq'⟩
  rw [setNZ_C_pres_p, setFlag_V_C_pres_p, setFlag_C_eq_p, a1, ha2, hrm_eq, f1, hp2]

private theorem absIdx_ta_eq_p (lo hi idxV : UInt8) (hlo2000 : lo.toNat + hi.toNat * 256 + 0x100 < 0x2000) :
    let tr : UInt16 := lo.toUInt16 + idxV.toUInt16
    let ta0 : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
    let w : UInt16 := lo.toUInt16 ||| (hi.toUInt16 <<< 8)
    ta0 < 0x2000 ∧ w + idxV.toUInt16 < 0x2000 ∧
    (if tr &&& (0xFF00 : UInt16) != 0 then ta0 + 0x100 else ta0) = w + idxV.toUInt16 := by
  have hw_n : (lo.toUInt16 ||| (hi.toUInt16 <<< 8)).toNat = lo.toNat + hi.toNat * 256 :=
    ModeStep.u16_lo_hi_toNat lo hi
  have hlo_eq : ((lo.toUInt16 + idxV.toUInt16) &&& (0xFF : UInt16)) = (lo + idxV).toUInt16 := by
    apply UInt16.toNat.inj; rw [UInt16.toNat_and, UInt8.toNat_toUInt16, UInt8.toNat_add, UInt16.toNat_add, UInt8.toNat_toUInt16]
    change ((lo.toNat + idxV.toNat) % 65536) &&& (2 ^ 8 - 1) = (lo.toNat + idxV.toNat) % 256
    rw [Nat.and_two_pow_sub_one_eq_mod _ 8]; have := lo.toNat_lt; have := idxV.toNat_lt; omega
  have htn : (((lo.toUInt16 + idxV.toUInt16) &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)).toNat =
      (lo + idxV).toNat + hi.toNat * 256 := by
    rw [hlo_eq]; exact ModeStep.u16_lo_hi_toNat (lo + idxV) hi
  have hl := lo.toNat_lt; have hv := idxV.toNat_lt
  refine ⟨UInt16.lt_iff_toNat_lt.mpr (by rw [htn]; have := (lo + idxV).toNat_lt; change _ < 0x2000; omega),
    UInt16.lt_iff_toNat_lt.mpr (by rw [UInt16.toNat_add, UInt8.toNat_toUInt16, hw_n]; change _ < 0x2000; omega), ?_⟩
  have htr_n : (lo.toUInt16 + idxV.toUInt16).toNat = lo.toNat + idxV.toNat := by
    rw [UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]; omega
  rw [u16_hi_ne_zero_iff_p _ (by omega), htr_n]
  by_cases hc_b : lo.toNat + idxV.toNat < 256
  · simp only [show ¬ 256 ≤ lo.toNat + idxV.toNat by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply UInt16.toNat.inj; rw [htn, UInt16.toNat_add, UInt8.toNat_toUInt16, hw_n, UInt8.toNat_add]; omega
  · simp only [show 256 ≤ lo.toNat + idxV.toNat by omega, decide_true, ↓reduceIte]
    apply UInt16.toNat.inj
    rw [UInt16.toNat_add, htn, show (0x100 : UInt16).toNat = 256 from rfl,
        UInt16.toNat_add, UInt8.toNat_toUInt16, hw_n, UInt8.toNat_add]; omega

private theorem step_lda_axr_p (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0xBD) (hlo2000 : (romWordAt (n.pc + 1)).toNat + 0x100 < 0x2000) :
    let m := (cpuTick.run n).2
    let idx := ((romWordAt (n.pc + 1) + n.x.toUInt16) &&& 0x7FF).toNat
    m.pc = n.pc + 3 ∧ m.a = n.ram.get! idx ∧ m.x = n.x ∧ m.y = n.y ∧
    m.p = setNZ n.p (n.ram.get! idx) ∧ m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, lo, hi, s0, s2, s3, hf1, hf2, hf3, ho1, hw, hpc3, _, hx3, hy3, hp3, hs3, hr3, hprg3, hfz3, hdp3⟩ :=
    fetch3_abw_p n hc hpc0 hpc1 hpc2 hlt
  have hop : opTable[o1.toNat]! = (.LDA, .axr) := by rw [ho1, hb]; exact extraOp_of_mem_p (by simp [extraOpsP])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw'; cases hw')
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have hx0 : s0.x = n.x := by have := fetch_run_x n; rw [hf1] at this; exact this
  have hw_n : (romWordAt (n.pc + 1)).toNat = lo.toNat + hi.toNat * 256 := by
    rw [← hw]; exact ModeStep.u16_lo_hi_toNat lo hi
  obtain ⟨hta0_lt, hta_lt, hta_eq⟩ := absIdx_ta_eq_p lo hi n.x (by rw [← hw_n]; exact hlo2000)
  rw [hw] at hta_lt hta_eq
  let tr : UInt16 := lo.toUInt16 + n.x.toUInt16
  let ta0 : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
  obtain ⟨z1, hz1⟩ : ∃ z1, ((rdM ta0).run s3).2 = z1 := ⟨_, rfl⟩
  have hm_run : ((addr .axr).run s0).2 =
      if tr &&& (0xFF00 : UInt16) != 0 then
        ((rdM (ta0 + 0x100)).run { z1 with ta := ta0 + 0x100 }).2
      else { z1 with ta := ta0 } := by
    change ((mAbsIdx s0.x true).run s0).2 = _; rw [hx0]
    exact mAbsIdx_run_p n.x true s0 lo hi s2 s3 hf2 hf3 tr rfl ta0 rfl z1 hz1
  have hm1 := rdM_clean_p s3 ta0 hprg3 hfz3 hdp3 hta0_lt; rw [hz1] at hm1
  rcases hm1 with ⟨p1, _, x1, y1, f1, st1, r1, prg1, fz1, dp1, rm1⟩
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, hm_run] at hprg' hq' ⊢
  dsimp only at hprg' hq' ⊢
  change (if tr &&& (0xFF00 : UInt16) != 0 then ta0 + 0x100 else ta0) = romWordAt (n.pc + 1) + n.x.toUInt16 at hta_eq
  cases hc_b : (tr &&& (0xFF00 : UInt16) != 0)
  · simp only [hc_b, Bool.false_eq_true, ↓reduceIte] at hprg' hq' hta_eq ⊢
    dsimp [exec, setA]
    exact ⟨p1.trans hpc3, by rw [rm1, hr3, hta_eq], x1.trans hx3, y1.trans hy3,
      by rw [f1, hp3, rm1, hr3, hta_eq], st1.trans hs3, r1.trans hr3, hprg', fz1, dp1, hq'⟩
  · simp only [hc_b, ↓reduceIte] at hprg' hq' hta_eq ⊢
    obtain ⟨z2, hz2⟩ : ∃ z2, ((rdM (ta0 + 0x100)).run { z1 with ta := ta0 + 0x100 }).2 = z2 := ⟨_, rfl⟩
    have hm2 := rdM_clean_p { z1 with ta := ta0 + 0x100 } (ta0 + 0x100) prg1 fz1 dp1
      (by rw [hta_eq]; exact hta_lt)
    rw [hz2] at hm2
    rcases hm2 with ⟨p2, _, x2, y2, f2, st2, r2, _, fz2, dp2, rm2⟩
    rw [hz2] at hprg' hq' ⊢; dsimp [exec, setA]
    exact ⟨p2.trans (p1.trans hpc3), by rw [rm2, r1, hr3, hta_eq],
      x2.trans (x1.trans hx3), y2.trans (y1.trans hy3),
      by rw [f2, f1, hp3, rm2, r1, hr3, hta_eq],
      st2.trans (st1.trans hs3), r2.trans (r1.trans hr3), hprg', fz2, dp2, hq'⟩

private theorem step_sta_axw_p (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0x9D) (hlo2000 : (romWordAt (n.pc + 1)).toNat + 0x100 < 0x2000) :
    let m := (cpuTick.run n).2
    let idx := ((romWordAt (n.pc + 1) + n.x.toUInt16) &&& 0x7FF).toNat
    m.pc = n.pc + 3 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y ∧ m.p = n.p ∧ m.s = n.s ∧
    m.ram = n.ram.set! idx n.a ∧ LocalClean m := by
  obtain ⟨o1, lo, hi, s0, s2, s3, hf1, hf2, hf3, ho1, hw, hpc3, ha3, hx3, hy3, hp3, hs3, hr3, hprg3, hfz3, hdp3⟩ :=
    fetch3_abw_p n hc hpc0 hpc1 hpc2 hlt
  have hop : opTable[o1.toNat]! = (.STA, .axw) := by rw [ho1, hb]; exact extraOp_of_mem_p (by simp [extraOpsP])
  have hx0 : s0.x = n.x := by have := fetch_run_x n; rw [hf1] at this; exact this
  have hw_n : (romWordAt (n.pc + 1)).toNat = lo.toNat + hi.toNat * 256 := by
    rw [← hw]; exact ModeStep.u16_lo_hi_toNat lo hi
  obtain ⟨hta0_lt, hta_lt, hta_eq⟩ := absIdx_ta_eq_p lo hi n.x (by rw [← hw_n]; exact hlo2000)
  rw [hw] at hta_lt hta_eq
  let tr : UInt16 := lo.toUInt16 + n.x.toUInt16
  let ta0 : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
  obtain ⟨z1, hz1⟩ : ∃ z1, ((rdM ta0).run s3).2 = z1 := ⟨_, rfl⟩
  have haddr_run : ((addr .axw).run s0).2 = { z1 with ta := romWordAt (n.pc + 1) + n.x.toUInt16 } := by
    change ((mAbsIdx s0.x false).run s0).2 = _; rw [hx0]
    have hm := mAbsIdx_run_p n.x false s0 lo hi s2 s3 hf2 hf3 tr rfl ta0 rfl z1 hz1
    rw [hm, ← hta_eq]; cases (tr &&& (0xFF00 : UInt16) != 0) <;> rfl
  have hm1 := rdM_clean_p s3 ta0 hprg3 hfz3 hdp3 hta0_lt; rw [hz1] at hm1
  rcases hm1 with ⟨p1, a1, x1, y1, f1, st1, r1, _, fz1, dp1, _⟩
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by
    rw [hf1]; dsimp only; rw [hop]; intro _
    exact Or.inl ⟨rfl, Or.inl (by rw [haddr_run]; exact ModeStep.isPpuCtrl_of_lt_2000 hta_lt)⟩)
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, haddr_run] at hprg' hq' ⊢
  dsimp [exec, wr, getTa]
  refine ⟨by rw [rawWrite_pc]; exact p1.trans hpc3,
    by rw [rawWrite_a]; exact a1.trans ha3,
    by rw [rawWrite_x]; exact x1.trans hx3,
    by rw [rawWrite_y]; exact y1.trans hy3,
    by rw [rawWrite_p]; exact f1.trans hp3,
    by rw [rawWrite_s]; exact st1.trans hs3,
    by rw [rawWrite_ram_lt_p _ _ _ hta_lt, r1, hr3, a1, ha3],
    hprg',
    by rw [rawWrite_frozen_ne_p _ _ _ (ModeStep.ne_4015_of_lt_2000 hta_lt)]; exact fz1,
    by rw [rawWrite_dmaPending_ne_p _ _ _ (ModeStep.ne_4014_of_lt_2000 hta_lt)]; exact dp1,
    hq'⟩

private theorem step_ldy_zpr_p (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xA4) :
    let m := (cpuTick.run n).2
    let v := n.ram.get! (romByteAt (n.pc + 1)).toNat
    m.pc = n.pc + 2 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = v ∧
    m.p = setNZ n.p v ∧ m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, z, s0, s2, hf1, hf2, ho1, hz, hpc2, ha2, hx2, _, hp2, hs2, hr2, hprg2, hfz2, hdp2⟩ :=
    fetch2_zp_p n hc hpc0 hpc1
  have hop : opTable[o1.toNat]! = (.LDY, .zpr) := by rw [ho1, hb]; exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw'; cases hw')
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have haddr : ((addr .zpr).run s0).2 = ((rdM z.toUInt16).run { s2 with ta := z.toUInt16 }).2 := by
    change ((do let zz ← fetch; setTa zz.toUInt16; let t ← getTa; rdM t).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; rfl
  obtain ⟨z1, hz1⟩ : ∃ z1, ((rdM z.toUInt16).run { s2 with ta := z.toUInt16 }).2 = z1 := ⟨_, rfl⟩
  have hm := rdM_clean_p { s2 with ta := z.toUInt16 } z.toUInt16 hprg2 hfz2 hdp2 (u8_lt_2000_p z)
  rw [hz1] at hm
  rcases hm with ⟨p1, a1, x1, _, f1, st1, r1, _, fz1, dp1, rm1⟩
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, haddr, hz1] at hprg' hq' ⊢
  dsimp [exec, setY]
  exact ⟨p1.trans hpc2, a1.trans ha2, x1.trans hx2, by rw [rm1, ModeStep.u8_toUInt16_and_7FF, hr2, hz],
    by rw [f1, hp2, rm1, ModeStep.u8_toUInt16_and_7FF, hr2, hz],
    st1.trans hs2, r1.trans hr2, hprg', fz1, dp1, hq'⟩

private theorem step_cpy_imm_p (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xC0) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 2 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y ∧
    m.p = cmpP n.p n.y (romByteAt (n.pc + 1)) ∧
    m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, z, s0, s2, hf1, hf2, ho1, hz, hpc2, ha2, hx2, hy2, hp2, hs2, hr2, _, hfz2, hdp2⟩ :=
    fetch2_zp_p n hc hpc0 hpc1
  have hop : opTable[o1.toNat]! = (.CPY, .imm) := by rw [ho1, hb]; exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw'; cases hw')
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have haddr : ((addr .imm).run s0).2 = { s2 with rm := z } := by
    change ((do let v ← fetch; setRm v).run s0).2 = _; rw [StateT.run_bind, bindId, hf2]; rfl
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, haddr] at hprg' hq' ⊢
  exact ⟨hpc2, ha2, hx2, hy2, by change cmpP s2.p s2.y z = _; rw [hp2, hy2, hz],
    hs2, hr2, hprg', hfz2, hdp2, hq'⟩

/-! ## Section 2: `AutoControlPlayer` (`$B0E6..$B0E8 → $B0E9`) -/

private theorem romSlice_autoControl_cert :
    ModeStep.romSliceEq 0xB0E6 [0x8D, 0xFC, 0x06] && (romWordAt 0xB0E7 == 0x06FC) := by
  native_decide

/-- **`AutoControlPlayer` (`$B0E6 → $B0E9`)**: overwrites `SavedJoypad1Bits ($06FC)` with `A`
before falling directly into `PlayerCtrlRoutine` (`$B0E9`). -/
theorem autoControlPlayer_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xB0E6)
    (hsz : n.ram.size = 2048) :
    let m := (cpuTick.run n).2
    m.pc = 0xB0E9 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y ∧
    m.ram = n.ram.set! 0x6FC n.a ∧ m.ram.get! 0x6FC = n.a ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_autoControl_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨hsl, hwFC⟩
  obtain ⟨p1, a1, x1, y1, _, _, r1, c1⟩ :=
    ModeStep.step_sta_abw_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
      (by rw [hpc, show (0xB0E6 : UInt16) + 1 = 0xB0E7 by decide, hwFC]; decide)
  have hr1 : (cpuTick.run n).2.ram = n.ram.set! 0x6FC n.a := by
    rw [r1, hpc, show (0xB0E6 : UInt16) + 1 = 0xB0E7 by decide, hwFC]; rfl
  exact ⟨by rw [p1, hpc]; decide, a1, x1, y1, hr1,
    by rw [hr1, ModeStep.ram_get!_set!_eq n.ram hsz 0x6FC n.a (by omega)],
    by rw [hr1, ByteArray.size_set!, hsz], c1⟩

/-- **`AutoControlPlayer(A = 0x01)` bridge to `FrameRuleGrid.stepAutoRight` / `Task0CastleWalk`**:
when called with `A = 0x01` (Right button held), forces `SavedJoypad1Bits ($06FC) := 0x01`. -/
theorem autoControlPlayer_right_bridge (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xB0E6)
    (hsz : n.ram.size = 2048) (ha : n.a = 0x01) :
    let m := (cpuTick.run n).2
    m.pc = 0xB0E9 ∧ m.ram.get! 0x6FC = 0x01 ∧ m.ram.get! 0x6FC &&& 0x03 = 0x01 ∧
    NesMario.Bounds.FrameRuleGrid.stepAutoRight ⟨0, 1, 1, false⟩ = ⟨152, 1, 1, false⟩ := by
  have h := autoControlPlayer_exec n hc hpc hsz
  exact ⟨h.1, by rw [h.2.2.2.2.2.1, ha], by rw [h.2.2.2.2.2.1, ha]; decide, by decide⟩

/-! ## Section 3: `ProcSkid` (`$B5B3..$B5C5`) -/

private theorem romSlice_procSkid_cert :
    ModeStep.romSliceEq 0xB5B3
      [0xAD, 0x00, 0x07, 0xC9, 0x0B, 0xB0, 0x0B,
       0xA5, 0x33, 0x85, 0x45, 0xA9, 0x00, 0x85, 0x57, 0x8D, 0x05, 0x07] &&
    (romWordAt 0xB5B4 == 0x0700) && (romWordAt 0xB5C3 == 0x0705) := by
  native_decide

/-- **`ProcSkid` (`$B5B3 → $B5C5`)**: exact both-branch `cpuTick` proof refining the `$b5b6`
skid-stop rule used across `Room84R3And83Cert`, `Rooms11And12Cert`, and `Room42ExactCert`:
- If `Player_XSpeedAbsolute ($0700) < 0x0B` (`11`), sets `Player_MovingDir ($45) := PlayerFacingDir ($33)`,
  `Player_X_Speed ($57) := 0`, and `Player_X_MoveForce ($0705) := 0` (8 ticks).
- If `Player_XSpeedAbsolute ($0700) ≥ 0x0B`, branches straight to `SetAnimSpd ($B5C5)` with all RAM
  unchanged (3 ticks). -/
theorem procSkid_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xB5B3)
    (hsz : n.ram.size = 2048) :
    ((n.ram.get! 0x700).toNat < 0x0B →
      let m := Bounds.tickN 8 n
      m.pc = 0xB5C5 ∧
      m.ram.get! 0x45 = n.ram.get! 0x33 ∧
      m.ram.get! 0x57 = 0 ∧
      m.ram.get! 0x705 = 0 ∧
      m.ram.size = 2048 ∧ LocalClean m) ∧
    (0x0B ≤ (n.ram.get! 0x700).toNat →
      let m := Bounds.tickN 3 n
      m.pc = 0xB5C5 ∧ m.ram = n.ram ∧ LocalClean m) := by
  have hs := romSlice_procSkid_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨hsl, hw700⟩, hw705⟩
  have hb := fun i (hi : i < 18) => ModeStep.romByteAt_of_slice hsl i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, _, r1, c1⟩ :=
    step_lda_abr_p n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
      (by rw [hpc, show (0xB5B3 : UInt16) + 1 = 0xB5B4 by decide, hw700]; decide)
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xB5B6 := by rw [p1, hpc]; decide
  have ha1 : n1.a = n.ram.get! 0x700 := by
    rw [a1, hpc, show (0xB5B3 : UInt16) + 1 = 0xB5B4 by decide, hw700]; rfl
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, pp2, _, r2, c2⟩ :=
    ModeStep.step_cmp_imm n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 3 (by decide))
  rw [hn2] at p2 pp2 r2 c2; have p2' : n2.pc = 0xB5B8 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  have hop3 : opTable[(romByteAt n2.pc).toNat]! = (.BCS, .rel) := by
    rw [p2', show romByteAt 0xB5B8 = 0xB0 from hb 5 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨p3, _, _, _, _, _, r3, c3⟩ :=
    ModeStep.step_branch n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) .BCS rfl hop3
  rw [hn3] at p3 r3 c3
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hbc : BranchCond .BCS n2.p = false := by
      dsimp [BranchCond]; rw [pp2, p1', show romByteAt (0xB5B6 + 1) = 0x0B from hb 4 (by decide),
        cmpP_C_iff_p, ha1]
      change decide (0x0B ≤ (n.ram.get! 0x700).toNat) = false; simp [Nat.not_le_of_lt hlt]
    rw [hbc, p2'] at p3; simp only [Bool.false_eq_true, ↓reduceIte] at p3
    have p3' : n3.pc = 0xB5BA := p3.trans (by decide)
    obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
    obtain ⟨p4, a4, _, _, _, _, r4, c4⟩ :=
      ModeStep.step_lda_zpr n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 7 (by decide))
    rw [hn4] at p4 a4 r4 c4; have p4' : n4.pc = 0xB5BC := by rw [p4, p3']; decide
    have ha4 : n4.a = n.ram.get! 0x33 := by
      rw [a4, p3', show romByteAt (0xB5BA + 1) = 0x33 from hb 8 (by decide), show (0x33 : UInt8).toNat = 0x33 from rfl, r3, r2, r1]
    obtain ⟨n5, hn5⟩ : ∃ x, (cpuTick.run n4).2 = x := ⟨_, rfl⟩
    obtain ⟨p5, _, _, _, _, _, r5, c5⟩ :=
      ModeStep.step_sta_zpw n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hb 9 (by decide))
    rw [hn5] at p5 r5 c5; have p5' : n5.pc = 0xB5BE := by rw [p5, p4']; decide
    have hr5 : n5.ram = n.ram.set! 0x45 (n.ram.get! 0x33) := by
      rw [r5, p4', show romByteAt (0xB5BC + 1) = 0x45 from hb 10 (by decide), show (0x45 : UInt8).toNat = 0x45 from rfl, ha4, r4, r3, r2, r1]
    obtain ⟨n6, hn6⟩ : ∃ x, (cpuTick.run n5).2 = x := ⟨_, rfl⟩
    obtain ⟨p6, a6, _, _, _, r6, c6⟩ :=
      ModeStep.step_lda_imm n5 c5 (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; exact hb 11 (by decide))
    rw [hn6] at p6 a6 r6 c6; have p6' : n6.pc = 0xB5C0 := by rw [p6, p5']; decide
    have ha6 : n6.a = 0 := by rw [a6, p5']; exact hb 12 (by decide)
    obtain ⟨n7, hn7⟩ : ∃ x, (cpuTick.run n6).2 = x := ⟨_, rfl⟩
    obtain ⟨p7, a7, _, _, _, _, r7, c7⟩ :=
      ModeStep.step_sta_zpw n6 c6 (by rw [p6']; decide) (by rw [p6']; decide) (by rw [p6']; exact hb 13 (by decide))
    rw [hn7] at p7 a7 r7 c7; have p7' : n7.pc = 0xB5C2 := by rw [p7, p6']; decide
    have hr7 : n7.ram = (n.ram.set! 0x45 (n.ram.get! 0x33)).set! 0x57 0 := by
      rw [r7, p6', show romByteAt (0xB5C0 + 1) = 0x57 from hb 14 (by decide), show (0x57 : UInt8).toNat = 0x57 from rfl, ha6, r6, hr5]
    obtain ⟨p8, _, _, _, _, _, r8, c8⟩ :=
      ModeStep.step_sta_abw_ram n7 c7 (by rw [p7']; decide) (by rw [p7']; decide) (by rw [p7']; decide)
        (by rw [p7']; decide) (by rw [p7']; exact hb 15 (by decide))
        (by rw [p7', show (0xB5C2 : UInt16) + 1 = 0xB5C3 by decide, hw705]; decide)
    have hr8 : (cpuTick.run n7).2.ram = ((n.ram.set! 0x45 (n.ram.get! 0x33)).set! 0x57 0).set! 0x705 0 := by
      rw [r8, p7', show (0xB5C2 : UInt16) + 1 = 0xB5C3 by decide, hw705, show (0x705 &&& 0x7FF : UInt16).toNat = 0x705 from rfl, a7, ha6, hr7]
    rw [show (8 : Nat) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by rfl, tickN_succ, hn1, tickN_succ, hn2,
        tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5, tickN_succ, hn6, tickN_succ, hn7, tickN_succ, tickN_zero]
    have hsz1 : (n.ram.set! 0x45 (n.ram.get! 0x33)).size = 2048 := by rw [ByteArray.size_set!, hsz]
    have hsz2 : ((n.ram.set! 0x45 (n.ram.get! 0x33)).set! 0x57 0).size = 2048 := by rw [ByteArray.size_set!, hsz1]
    refine ⟨by rw [p8, p7']; decide, ?_, ?_, ?_, by rw [hr8, ByteArray.size_set!, hsz2], c8⟩
    · rw [hr8, ModeStep.ram_get!_set!_ne _ hsz2 0x705 0x45 0 (by omega) (by decide),
          ModeStep.ram_get!_set!_ne _ hsz1 0x57 0x45 0 (by omega) (by decide),
          ModeStep.ram_get!_set!_eq _ hsz 0x45 _ (by omega)]
    · rw [hr8, ModeStep.ram_get!_set!_ne _ hsz2 0x705 0x57 0 (by omega) (by decide),
          ModeStep.ram_get!_set!_eq _ hsz1 0x57 0 (by omega)]
    · rw [hr8, ModeStep.ram_get!_set!_eq _ hsz2 0x705 0 (by omega)]
  · have hbc : BranchCond .BCS n2.p = true := by
      dsimp [BranchCond]; rw [pp2, p1', show romByteAt (0xB5B6 + 1) = 0x0B from hb 4 (by decide),
        cmpP_C_iff_p, ha1]
      change decide (0x0B ≤ (n.ram.get! 0x700).toNat) = true; simp [hge]
    rw [hbc, p2', show romByteAt (0xB5B8 + 1) = 0x0B from hb 6 (by decide)] at p3
    rw [show (3 : Nat) = 1 + 1 + 1 by rfl, tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_zero]
    exact ⟨p3.trans (by decide), r3.trans (r2.trans r1), c3⟩

/-! ## Section 4: `MoveObjectHorizontally` (`$BF0F..$BF4C`) & `MovePlayerHorizontally` (`$BF09..$BF4C`) -/

private theorem romSlice_moveHoriz_cert :
    ModeStep.romSliceEq 0xBF09
      [0xAD, 0x0E, 0x07, 0xD0, 0x3E, 0xAA,
       0xB5, 0x57, 0x0A, 0x0A, 0x0A, 0x0A, 0x85, 0x01,
       0xB5, 0x57, 0x4A, 0x4A, 0x4A, 0x4A, 0xC9, 0x08, 0x90, 0x02, 0x09, 0xF0, 0x85, 0x00,
       0xA0, 0x00, 0xC9, 0x00, 0x10, 0x01, 0x88, 0x84, 0x02,
       0xBD, 0x00, 0x04, 0x18, 0x65, 0x01, 0x9D, 0x00, 0x04,
       0xA9, 0x00, 0x2A, 0x48, 0x6A,
       0xB5, 0x86, 0x65, 0x00, 0x95, 0x86,
       0xB5, 0x6D, 0x65, 0x02, 0x95, 0x6D,
       0x68, 0x18, 0x65, 0x00, 0x60] &&
    (romWordAt 0xBF0A == 0x070E) && (romWordAt 0xBF2F == 0x0400) && (romWordAt 0xBF35 == 0x0400) := by
  native_decide

/-- Signed 8-bit interpretation of a 6502 byte (`[-128, 127]`). -/
def s8 (v : UInt8) : Int :=
  if v.toNat < 0x80 then (v.toNat : Int) else (v.toNat : Int) - 256

/-- Pure 24-bit subpixel position `page * 65536 + xpos * 256 + xmf` (`mod 2^24`). -/
def packX24 (page xpos xmf : UInt8) : Nat :=
  page.toNat * 65536 + xpos.toNat * 256 + xmf.toNat

/-- Pure 24-bit horizontal step spec matching `MoveObjectHorizontally` (`$BF0F..$BF4C`):
splits `vx` into `lo = (vx <<< 4)`, `hi = sext4(vx >>> 4)`, `pg = (0xFF if vx ≥ 0x80 else 0x00)`,
adds `(pg, hi, lo)` to `(page, xpos, xmf)`, and returns signed pixel delta `hi + carry`. -/
def moveHorizSpec (page xpos xmf vx : UInt8) : UInt8 × UInt8 × UInt8 × UInt8 :=
  let lo : UInt8 := vx <<< 4
  let hi0 : UInt8 := vx >>> 4
  let hi : UInt8 := if hi0.toNat < 8 then hi0 else hi0 ||| 0xF0
  let pg : UInt8 := if hi.toNat < 0x80 then 0 else 0xFF
  let s0 : UInt16 := xmf.toUInt16 + lo.toUInt16
  let xmf' : UInt8 := s0.toUInt8
  let c0 : UInt16 := if s0 &&& 0xFF00 != 0 then 1 else 0
  let s1 : UInt16 := xpos.toUInt16 + hi.toUInt16 + c0
  let xpos' : UInt8 := s1.toUInt8
  let c1 : UInt16 := if s1 &&& 0xFF00 != 0 then 1 else 0
  let page' : UInt8 := (page.toUInt16 + pg.toUInt16 + c1).toUInt8
  let retA : UInt8 := (c0.toUInt8) + hi
  (page', xpos', xmf', retA)

/-- Exact signed 24-bit arithmetic identity: `moveHorizSpec` computes `x24' ≡ x24 + 16 * s8(vx) (mod 2^24)`! -/
theorem moveHorizSpec_x24_eq (page xpos xmf vx : UInt8) :
    let (page', xpos', xmf', _) := moveHorizSpec page xpos xmf vx
    ((packX24 page' xpos' xmf' : Int) % 16777216) =
      ((packX24 page xpos xmf : Int) + 16 * s8 vx) % 16777216 := by
  have hbyte : ((List.range 256).all fun v =>
    let vx := v.toUInt8
    let lo : UInt8 := vx <<< 4
    let hi0 : UInt8 := vx >>> 4
    let hi : UInt8 := if hi0.toNat < 8 then hi0 else hi0 ||| 0xF0
    let pg : UInt8 := if hi.toNat < 0x80 then 0 else 0xFF
    ((pg.toNat * 65536 + hi.toNat * 256 + lo.toNat : Int) % 16777216) ==
      ((16 * s8 vx) % 16777216)) = true := by native_decide
  have hv := List.all_eq_true.mp hbyte vx.toNat (List.mem_range.mpr vx.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8] at hv
  have hv_eq := beq_iff_eq.mp hv
  dsimp only [moveHorizSpec, packX24]
  let lo : UInt8 := vx <<< 4
  let hi0 : UInt8 := vx >>> 4
  let hi : UInt8 := if hi0.toNat < 8 then hi0 else hi0 ||| 0xF0
  let pg : UInt8 := if hi.toNat < 0x80 then 0 else 0xFF
  let s0 : UInt16 := xmf.toUInt16 + lo.toUInt16
  let c0 : UInt16 := if s0 &&& 0xFF00 != 0 then 1 else 0
  let s1 : UInt16 := xpos.toUInt16 + hi.toUInt16 + c0
  let c1 : UInt16 := if s1 &&& 0xFF00 != 0 then 1 else 0
  have hv_eq' : ((pg.toNat * 65536 + hi.toNat * 256 + lo.toNat : Int) % 16777216) =
      (16 * s8 vx) % 16777216 := by simpa [lo, hi0, hi, pg] using hv_eq
  have hs0_n : s0.toNat = xmf.toNat + lo.toNat := by
    dsimp [s0]; rw [UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]
    have := xmf.toNat_lt; have := lo.toNat_lt; omega
  have hc0_eq : s0.toUInt8.toNat + c0.toNat * 256 = xmf.toNat + lo.toNat := by
    have hlo_lt := xmf.toNat_lt; have hhi_lt := lo.toNat_lt
    have hs0_u8 : s0.toUInt8.toNat = (xmf.toNat + lo.toNat) % 256 := by
      change s0.toNat % 256 = _; rw [hs0_n]
    have hfl : (s0 &&& (0xFF00 : UInt16) != 0) = decide (256 ≤ xmf.toNat + lo.toNat) := by
      rw [u16_hi_ne_zero_iff_p s0 (by omega), hs0_n]
    dsimp [c0]; rw [hfl]
    by_cases h : xmf.toNat + lo.toNat < 256
    · simp only [show ¬ 256 ≤ xmf.toNat + lo.toNat by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
      change s0.toUInt8.toNat + 0 * 256 = _; rw [hs0_u8]; omega
    · simp only [show 256 ≤ xmf.toNat + lo.toNat by omega, decide_true, ↓reduceIte]
      change s0.toUInt8.toNat + 1 * 256 = _; rw [hs0_u8]; omega
  have hc0_le : c0.toNat ≤ 1 := by dsimp [c0]; split <;> decide
  have hs1_n : s1.toNat = xpos.toNat + hi.toNat + c0.toNat := by
    dsimp [s1]; rw [UInt16.toNat_add, UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]
    have := xpos.toNat_lt; have := hi.toNat_lt; omega
  have hc1_eq : s1.toUInt8.toNat + c1.toNat * 256 = xpos.toNat + hi.toNat + c0.toNat := by
    have h1 := xpos.toNat_lt; have h2 := hi.toNat_lt
    have hs1_u8 : s1.toUInt8.toNat = (xpos.toNat + hi.toNat + c0.toNat) % 256 := by
      change s1.toNat % 256 = _; rw [hs1_n]
    have hfl : (s1 &&& (0xFF00 : UInt16) != 0) = decide (256 ≤ xpos.toNat + hi.toNat + c0.toNat) := by
      rw [u16_hi_ne_zero_iff_p s1 (by omega), hs1_n]
    dsimp [c1]; rw [hfl]
    by_cases h : xpos.toNat + hi.toNat + c0.toNat < 256
    · simp only [show ¬ 256 ≤ xpos.toNat + hi.toNat + c0.toNat by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
      change s1.toUInt8.toNat + 0 * 256 = _; rw [hs1_u8]; omega
    · simp only [show 256 ≤ xpos.toNat + hi.toNat + c0.toNat by omega, decide_true, ↓reduceIte]
      change s1.toUInt8.toNat + 1 * 256 = _; rw [hs1_u8]; omega
  have hpg_u8 : (page.toUInt16 + pg.toUInt16 + c1).toUInt8.toNat = (page.toNat + pg.toNat + c1.toNat) % 256 := by
    have hc1_le : c1.toNat ≤ 1 := by dsimp [c1]; split <;> decide
    have := page.toNat_lt; have := pg.toNat_lt
    change (page.toUInt16 + pg.toUInt16 + c1).toNat % 256 = _
    rw [UInt16.toNat_add, UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]; omega
  have hfinal : ((page.toUInt16 + pg.toUInt16 + c1).toUInt8.toNat * 65536 +
      s1.toUInt8.toNat * 256 + s0.toUInt8.toNat : Int) % 16777216 =
      ((page.toNat * 65536 + xpos.toNat * 256 + xmf.toNat : Int) +
       (pg.toNat * 65536 + hi.toNat * 256 + lo.toNat : Int)) % 16777216 := by
    have hsum : (page.toUInt16 + pg.toUInt16 + c1).toUInt8.toNat * 65536 +
        s1.toUInt8.toNat * 256 + s0.toUInt8.toNat =
        (page.toNat * 65536 + xpos.toNat * 256 + xmf.toNat +
          (pg.toNat * 65536 + hi.toNat * 256 + lo.toNat)) % 16777216 := by
      have := s0.toUInt8.toNat_lt; have := s1.toUInt8.toNat_lt
      rw [hpg_u8]; omega
    omega
  change ((page.toUInt16 + pg.toUInt16 + c1).toUInt8.toNat * 65536 +
      s1.toUInt8.toNat * 256 + s0.toUInt8.toNat : Int) % 16777216 =
      ((page.toNat * 65536 + xpos.toNat * 256 + xmf.toNat : Int) + 16 * s8 vx) % 16777216
  rw [hfinal, Int.add_emod, hv_eq', ← Int.add_emod]

/-- Helper: 4× `ASL A` equals `vx <<< 4`. -/
private theorem asl4_eq (v : UInt8) :
    ((((v <<< 1) <<< 1) <<< 1) <<< 1) = v <<< 4 := by
  have hc : ((List.range 256).all fun i =>
    let x := i.toUInt8
    (((((x <<< 1) <<< 1) <<< 1) <<< 1) == (x <<< 4))) = true := by native_decide
  have h := List.all_eq_true.mp hc v.toNat (List.mem_range.mpr v.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8] at h; exact beq_iff_eq.mp h

/-- Helper: 4× `LSR A` equals `vx >>> 4`, and is `< 16`. -/
private theorem lsr4_eq (v : UInt8) :
    ((((v >>> 1) >>> 1) >>> 1) >>> 1) = v >>> 4 ∧ (v >>> 4).toNat < 16 := by
  have hc : ((List.range 256).all fun i =>
    let x := i.toUInt8
    (((((x >>> 1) >>> 1) >>> 1) >>> 1) == (x >>> 4)) && decide ((x >>> 4).toNat < 16)) = true := by native_decide
  have h := List.all_eq_true.mp hc v.toNat (List.mem_range.mpr v.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; exact h

/-- **`MoveObjectHorizontally` (`$BF0F → $BF4C`, 35 or 37 instructions)**:
for ANY object slot `X ≤ 0x0F`, proves exact `cpuTick` execution updating
`(PageLoc $6D+X, X_Pos $86+X, X_MoveForce $0400+X)` according to `moveHorizSpec`
(so `x24' ≡ x24 + 16 * s8(vx) (mod 2^24)`) and returning the signed pixel delta in `A`! -/
theorem moveObjectHorizontally_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xBF0F)
    (hsz : n.ram.size = 2048) (hx : n.x.toNat ≤ 0x0F) :
    let xi := n.x.toNat
    let spec := moveHorizSpec (n.ram.get! (0x6D + xi)) (n.ram.get! (0x86 + xi))
                              (n.ram.get! (0x400 + xi)) (n.ram.get! (0x57 + xi))
    ∃ k, (k = 35 ∨ k = 37) ∧
      let m := Bounds.tickN k n
      m.pc = 0xBF4C ∧
      m.ram.get! (0x6D + xi) = spec.1 ∧
      m.ram.get! (0x86 + xi) = spec.2.1 ∧
      m.ram.get! (0x400 + xi) = spec.2.2.1 ∧
      m.a = spec.2.2.2 ∧
      ((packX24 (m.ram.get! (0x6D + xi)) (m.ram.get! (0x86 + xi)) (m.ram.get! (0x400 + xi)) : Int) % 16777216 =
        ((packX24 (n.ram.get! (0x6D + xi)) (n.ram.get! (0x86 + xi)) (n.ram.get! (0x400 + xi)) : Int) +
         16 * s8 (n.ram.get! (0x57 + xi))) % 16777216) ∧
      m.s = n.s ∧ m.x = n.x ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_moveHoriz_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨hsl, _⟩, hw400a⟩, hw400b⟩
  have hb := fun i (hi : i < 68) => ModeStep.romByteAt_of_slice hsl i hi
  let xi := n.x.toNat
  let vx := n.ram.get! (0x57 + xi)
  let xmf := n.ram.get! (0x400 + xi)
  let xpos := n.ram.get! (0x86 + xi)
  let page := n.ram.get! (0x6D + xi)
  let lo : UInt8 := vx <<< 4
  let hi0 : UInt8 := vx >>> 4
  let hi : UInt8 := if hi0.toNat < 8 then hi0 else hi0 ||| 0xF0
  let pg : UInt8 := if hi.toNat < 0x80 then 0 else 0xFF
  let s0 : UInt16 := xmf.toUInt16 + lo.toUInt16
  let xmf' : UInt8 := s0.toUInt8
  let c0 : UInt16 := if s0 &&& 0xFF00 != 0 then 1 else 0
  let s1 : UInt16 := xpos.toUInt16 + hi.toUInt16 + c0
  let xpos' : UInt8 := s1.toUInt8
  let c1 : UInt16 := if s1 &&& 0xFF00 != 0 then 1 else 0
  let page' : UInt8 := (page.toUInt16 + pg.toUInt16 + c1).toUInt8
  let retA : UInt8 := c0.toUInt8 + hi
  have hidx_zp : ∀ b : UInt8, b.toNat + xi < 256 → (b + n.x).toNat = b.toNat + xi := fun b hlt => by
    change (b.toNat + xi) % 256 = b.toNat + xi; omega
  have hidx_400 : ((0x0400 + n.x.toUInt16) &&& 0x7FF).toNat = 0x400 + xi := by
    rw [UInt16.toNat_and, UInt16.toNat_add, UInt8.toNat_toUInt16]
    change ((0x400 + xi) % 65536) &&& (2 ^ 11 - 1) = 0x400 + xi
    rw [Nat.and_two_pow_sub_one_eq_mod _ 11]; omega
  -- Helper: finish tail from `$BF23` (`STA $00`) given `a = hi`, `ram[0x01] = lo`
  have htail : ∀ (q : Nes), LocalClean q → q.pc = 0xBF23 → q.a = hi → q.x = n.x → q.s = n.s →
      q.ram.size = 2048 →
      q.ram.get! 0x01 = lo → q.ram.get! (0x400 + xi) = xmf →
      q.ram.get! (0x86 + xi) = xpos → q.ram.get! (0x6D + xi) = page →
      let kt := if hi.toNat < 0x80 then 22 else 23
      let m := Bounds.tickN kt q
      m.pc = 0xBF4C ∧ m.ram.get! (0x6D + xi) = page' ∧ m.ram.get! (0x86 + xi) = xpos' ∧
      m.ram.get! (0x400 + xi) = xmf' ∧ m.a = retA ∧
      m.s = n.s ∧ m.x = n.x ∧ m.ram.size = 2048 ∧ LocalClean m := by
    intro q hcq hpq haq hxq hsq hszq h01 h400 h86 h6d
    -- `$BF23: STA $00`
    obtain ⟨q1, hq1⟩ : ∃ z, (cpuTick.run q).2 = z := ⟨_, rfl⟩
    obtain ⟨pq1, aq1, xq1, _, _, sq1, rq1, cq1⟩ :=
      ModeStep.step_sta_zpw q hcq (by rw [hpq]; decide) (by rw [hpq]; decide) (by rw [hpq]; exact hb 26 (by decide))
    rw [hq1] at pq1 aq1 xq1 sq1 rq1 cq1; have pq1' : q1.pc = 0xBF25 := by rw [pq1, hpq]; decide
    have hrq1 : q1.ram = q.ram.set! 0x00 hi := by rw [rq1, hpq, show romByteAt (0xBF23 + 1) = 0x00 from hb 27 (by decide), show (0x00 : UInt8).toNat = 0x00 from rfl, haq]
    have hszq1 : q1.ram.size = 2048 := by rw [hrq1, ByteArray.size_set!, hszq]
    -- `$BF25: LDY #$00`
    obtain ⟨q2, hq2⟩ : ∃ z, (cpuTick.run q1).2 = z := ⟨_, rfl⟩
    obtain ⟨pq2, aq2, xq2, yq2, sq2, rq2, cq2⟩ :=
      ModeStep.step_ldy_imm q1 cq1 (by rw [pq1']; decide) (by rw [pq1']; decide) (by rw [pq1']; exact hb 28 (by decide))
    rw [hq2] at pq2 aq2 xq2 yq2 sq2 rq2 cq2; have pq2' : q2.pc = 0xBF27 := by rw [pq2, pq1']; decide
    have hyq2 : q2.y = 0 := by rw [yq2, pq1']; exact hb 29 (by decide)
    -- `$BF27: CMP #$00`
    obtain ⟨q3, hq3⟩ : ∃ z, (cpuTick.run q2).2 = z := ⟨_, rfl⟩
    obtain ⟨pq3, _, xq3, yq3, ppq3, sq3, rq3, cq3⟩ :=
      ModeStep.step_cmp_imm q2 cq2 (by rw [pq2']; decide) (by rw [pq2']; decide) (by rw [pq2']; exact hb 30 (by decide))
    rw [hq3] at pq3 xq3 yq3 ppq3 sq3 rq3 cq3; have pq3' : q3.pc = 0xBF29 := by rw [pq3, pq2']; decide
    -- `$BF29: BPL $BF2C`
    obtain ⟨q4, hq4⟩ : ∃ z, (cpuTick.run q3).2 = z := ⟨_, rfl⟩
    have hop4 : opTable[(romByteAt q3.pc).toNat]! = (.BPL, .rel) := by
      rw [pq3', show romByteAt 0xBF29 = 0x10 from hb 32 (by decide)]
      exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
    obtain ⟨pq4, _, xq4, yq4, _, sq4, rq4, cq4⟩ :=
      ModeStep.step_branch q3 cq3 (by rw [pq3']; decide) (by rw [pq3']; decide) (by rw [pq3']; decide) .BPL rfl hop4
    rw [hq4] at pq4 xq4 yq4 sq4 rq4 cq4
    -- Common continuation from `$BF2C: STY $02` (18 ticks to `$BF4C`)
    have hcont : ∀ (u : Nes), LocalClean u → u.pc = 0xBF2C → u.y = pg → u.x = n.x → u.s = n.s →
        u.ram = q1.ram →
        let m := Bounds.tickN 18 u
        m.pc = 0xBF4C ∧ m.ram.get! (0x6D + xi) = page' ∧ m.ram.get! (0x86 + xi) = xpos' ∧
        m.ram.get! (0x400 + xi) = xmf' ∧ m.a = retA ∧
        m.s = n.s ∧ m.x = n.x ∧ m.ram.size = 2048 ∧ LocalClean m := by
      intro u hcu hpu hyu hxu hsu hru
      -- `$BF2C: STY $02` (1)
      obtain ⟨u1, hu1⟩ : ∃ z, (cpuTick.run u).2 = z := ⟨_, rfl⟩
      obtain ⟨pu1, _, xu1, _, _, su1, ru1, cu1⟩ :=
        ModeStep.step_sty_zpw u hcu (by rw [hpu]; decide) (by rw [hpu]; decide) (by rw [hpu]; exact hb 35 (by decide))
      rw [hu1] at pu1 xu1 su1 ru1 cu1; have pu1' : u1.pc = 0xBF2E := by rw [pu1, hpu]; decide
      have hru1 : u1.ram = q1.ram.set! 0x02 pg := by
        rw [ru1, hpu, show romByteAt (0xBF2C + 1) = 0x02 from hb 36 (by decide), show (0x02 : UInt8).toNat = 0x02 from rfl, hyu, hru]
      have hszu1 : u1.ram.size = 2048 := by rw [hru1, ByteArray.size_set!, hszq1]
      have hu1_00 : u1.ram.get! 0x00 = hi := by
        rw [hru1, ModeStep.ram_get!_set!_ne _ hszq1 0x02 0x00 _ (by omega) (by decide),
            hrq1, ModeStep.ram_get!_set!_eq _ hszq 0x00 hi (by omega)]
      have hu1_01 : u1.ram.get! 0x01 = lo := by
        rw [hru1, ModeStep.ram_get!_set!_ne _ hszq1 0x02 0x01 _ (by omega) (by decide),
            hrq1, ModeStep.ram_get!_set!_ne _ hszq 0x00 0x01 _ (by omega) (by decide), h01]
      have hu1_02 : u1.ram.get! 0x02 = pg := by
        rw [hru1, ModeStep.ram_get!_set!_eq _ hszq1 0x02 pg (by omega)]
      have hu1_400 : u1.ram.get! (0x400 + xi) = xmf := by
        rw [hru1, ModeStep.ram_get!_set!_ne _ hszq1 0x02 (0x400 + xi) _ (by omega) (by omega),
            hrq1, ModeStep.ram_get!_set!_ne _ hszq 0x00 (0x400 + xi) _ (by omega) (by omega), h400]
      have hu1_86 : u1.ram.get! (0x86 + xi) = xpos := by
        rw [hru1, ModeStep.ram_get!_set!_ne _ hszq1 0x02 (0x86 + xi) _ (by omega) (by omega),
            hrq1, ModeStep.ram_get!_set!_ne _ hszq 0x00 (0x86 + xi) _ (by omega) (by omega), h86]
      have hu1_6d : u1.ram.get! (0x6D + xi) = page := by
        rw [hru1, ModeStep.ram_get!_set!_ne _ hszq1 0x02 (0x6D + xi) _ (by omega) (by omega),
            hrq1, ModeStep.ram_get!_set!_ne _ hszq 0x00 (0x6D + xi) _ (by omega) (by omega), h6d]
      -- `$BF2E: LDA $0400,X` (2)
      obtain ⟨u2, hu2⟩ : ∃ z, (cpuTick.run u1).2 = z := ⟨_, rfl⟩
      obtain ⟨pu2, au2, xu2, _, _, su2, ru2, cu2⟩ :=
        step_lda_axr_p u1 cu1 (by rw [pu1']; decide) (by rw [pu1']; decide) (by rw [pu1']; decide)
          (by rw [pu1']; decide) (by rw [pu1']; exact hb 37 (by decide))
          (by rw [pu1', show (0xBF2E : UInt16) + 1 = 0xBF2F by decide, hw400a]; decide)
      rw [hu2] at pu2 au2 xu2 su2 ru2 cu2; have pu2' : u2.pc = 0xBF31 := by rw [pu2, pu1']; decide
      have hau2 : u2.a = xmf := by
        rw [au2, pu1', show (0xBF2E : UInt16) + 1 = 0xBF2F by decide, hw400a, xu1, hxu, hidx_400, hu1_400]
      -- `$BF31: CLC` (3)
      obtain ⟨u3, hu3⟩ : ∃ z, (cpuTick.run u2).2 = z := ⟨_, rfl⟩
      have hcu3_clc := ModeStep.step_clc u2 cu2 (by rw [pu2']; decide) (by rw [pu2']; decide)
        (by rw [pu2']; exact hb 40 (by decide))
      rw [hu3] at hcu3_clc
      have pu3' : u3.pc = 0xBF32 := by rw [hcu3_clc.1, pu2']; decide
      have hc_u3 : (u3.p &&& Flag.C != 0) = false := by
        rw [hcu3_clc.2.2.2.2.1]; exact setFlag_C_eq_p u2.p false
      -- `$BF32: ADC $01` (4)
      obtain ⟨u4, hu4⟩ : ∃ z, (cpuTick.run u3).2 = z := ⟨_, rfl⟩
      obtain ⟨pu4, au4, xu4, _, ppu4, su4, ru4, cu4⟩ :=
        step_adc_zpr_p u3 hcu3_clc.2.2.2.2.2.2.2 (by rw [pu3']; decide) (by rw [pu3']; decide)
          (by rw [pu3']; exact hb 41 (by decide))
      rw [hu4] at pu4 au4 xu4 ppu4 su4 ru4 cu4; have pu4' : u4.pc = 0xBF34 := by rw [pu4, pu3']; decide
      have hau3_v : u3.a = xmf := hcu3_clc.2.1.trans hau2
      have hru3_v : u3.ram = u1.ram := hcu3_clc.2.2.2.2.2.2.1.trans ru2
      have hxu3_v : u3.x = n.x := hcu3_clc.2.2.1.trans (xu2.trans (xu1.trans hxu))
      have hsu3_v : u3.s = n.s := hcu3_clc.2.2.2.2.2.1.trans (su2.trans (su1.trans hsu))
      have hau4 : u4.a = xmf' := by
        rw [au4, pu3', show romByteAt (0xBF32 + 1) = 0x01 from hb 42 (by decide), show (0x01 : UInt8).toNat = 0x01 from rfl, hau3_v, hru3_v, hu1_01, hc_u3]
        simp only [Bool.false_eq_true, ↓reduceIte, UInt16.add_zero]; rfl
      have hcu4 : (u4.p &&& Flag.C != 0) = (s0 &&& 0xFF00 != 0) := by
        rw [ppu4, pu3', show romByteAt (0xBF32 + 1) = 0x01 from hb 42 (by decide), show (0x01 : UInt8).toNat = 0x01 from rfl, hau3_v, hru3_v, hu1_01, hc_u3]
        simp only [Bool.false_eq_true, ↓reduceIte, UInt16.add_zero]; rfl
      -- `$BF34: STA $0400,X` (5)
      obtain ⟨u5, hu5⟩ : ∃ z, (cpuTick.run u4).2 = z := ⟨_, rfl⟩
      obtain ⟨pu5, _, xu5, _, ppu5, su5, ru5, cu5⟩ :=
        step_sta_axw_p u4 cu4 (by rw [pu4']; decide) (by rw [pu4']; decide) (by rw [pu4']; decide)
          (by rw [pu4']; decide) (by rw [pu4']; exact hb 43 (by decide))
          (by rw [pu4', show (0xBF34 : UInt16) + 1 = 0xBF35 by decide, hw400b]; decide)
      rw [hu5] at pu5 xu5 ppu5 su5 ru5 cu5; have pu5' : u5.pc = 0xBF37 := by rw [pu5, pu4']; decide
      have hru5 : u5.ram = u1.ram.set! (0x400 + xi) xmf' := by
        rw [ru5, pu4', show (0xBF34 : UInt16) + 1 = 0xBF35 by decide, hw400b, xu4, hxu3_v, hidx_400, hau4, ru4, hru3_v]
      have hszu5 : u5.ram.size = 2048 := by rw [hru5, ByteArray.size_set!, hszu1]
      -- `$BF37: LDA #$00` (6)
      obtain ⟨u6, hu6⟩ : ∃ z, (cpuTick.run u5).2 = z := ⟨_, rfl⟩
      obtain ⟨pu6, au6, xu6, _, ppu6, su6, ru6, cu6⟩ :=
        step_lda_imm_p u5 cu5 (by rw [pu5']; decide) (by rw [pu5']; decide) (by rw [pu5']; exact hb 46 (by decide))
      rw [hu6] at pu6 au6 xu6 ppu6 su6 ru6 cu6; have pu6' : u6.pc = 0xBF39 := by rw [pu6, pu5']; decide
      have hau6 : u6.a = 0 := by rw [au6, pu5']; exact hb 47 (by decide)
      have hcu6 : (u6.p &&& Flag.C != 0) = (s0 &&& 0xFF00 != 0) := by
        rw [ppu6, setNZ_C_pres_p, ppu5, hcu4]
      -- `$BF39: ROL A` (7)
      obtain ⟨u7, hu7⟩ : ∃ z, (cpuTick.run u6).2 = z := ⟨_, rfl⟩
      obtain ⟨pu7, au7, xu7, _, _, su7, ru7, cu7⟩ :=
        step_accOp_p u6 cu6 (by rw [pu6']; decide) (by rw [pu6']; decide) .RAL rolF
          (by rw [pu6', show romByteAt 0xBF39 = 0x2A from hb 48 (by decide)]
              exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])) (fun _ => rfl) rfl
      rw [hu7] at pu7 au7 xu7 su7 ru7 cu7; have pu7' : u7.pc = 0xBF3A := by rw [pu7, pu6']; decide
      have hau7 : u7.a = c0.toUInt8 := by
        rw [au7, hau6, hcu6]; dsimp [rolF, c0]; cases (s0 &&& 0xFF00 != 0) <;> decide
      -- `$BF3A: PHA` (8)
      obtain ⟨u8, hu8⟩ : ∃ z, (cpuTick.run u7).2 = z := ⟨_, rfl⟩
      obtain ⟨pu8, au8, xu8, _, _, su8, ru8, cu8⟩ :=
        ModeStep.step_pha u7 cu7 (by rw [pu7']; decide) (by rw [pu7']; decide) (by rw [pu7']; exact hb 49 (by decide))
      rw [hu8] at pu8 au8 xu8 su8 ru8 cu8; have pu8' : u8.pc = 0xBF3B := by rw [pu8, pu7']; decide
      have hst_arith := ModeStep.u8_stack_arith n.s
      have hst_lo_b : 0x100 ≤ (stackAddr n.s &&& 0x7FF).toNat := hst_arith.2.2.2.2.2.2.2.1
      have hst_hi_b : (stackAddr n.s &&& 0x7FF).toNat < 0x200 := hst_arith.2.2.2.2.2.2.2.2
      have hsu7_v : u7.s = n.s := su7.trans (su6.trans (su5.trans (su4.trans hsu3_v)))
      have hru8 : u8.ram = u5.ram.set! (stackAddr n.s &&& 0x7FF).toNat c0.toUInt8 := by
        rw [ru8, hsu7_v, hau7, ru7, ru6]
      have hszu8 : u8.ram.size = 2048 := by rw [hru8, ByteArray.size_set!, hszu5]
      -- `$BF3B: ROR A` (9)
      obtain ⟨u9, hu9⟩ : ∃ z, (cpuTick.run u8).2 = z := ⟨_, rfl⟩
      obtain ⟨pu9, _, xu9, _, ppu9, su9, ru9, cu9⟩ :=
        step_accOp_p u8 cu8 (by rw [pu8']; decide) (by rw [pu8']; decide) .RAR rorF
          (by rw [pu8', show romByteAt 0xBF3B = 0x6A from hb 50 (by decide)]
              exact extraOp_of_mem_p (by simp [extraOpsP])) (fun _ => rfl) rfl
      rw [hu9] at pu9 xu9 ppu9 su9 ru9 cu9; have pu9' : u9.pc = 0xBF3C := by rw [pu9, pu8']; decide
      have hcu9 : (u9.p &&& Flag.C != 0) = (s0 &&& 0xFF00 != 0) := by
        rw [ppu9, setNZ_C_pres_p, setFlag_C_eq_p, au8, hau7]
        dsimp [rorF, c0]; cases (s0 &&& 0xFF00 != 0) <;> decide
      have hxu9_v : u9.x = n.x := xu9.trans (xu8.trans (xu7.trans (xu6.trans (xu5.trans (xu4.trans hxu3_v)))))
      have hru9_v : u9.ram = u8.ram := ru9
      have hru9_86 : u9.ram.get! (0x86 + xi) = xpos := by
        rw [hru9_v, hru8, ModeStep.ram_get!_set!_ne _ hszu5 _ (0x86 + xi) _ (by omega) (by omega),
            hru5, ModeStep.ram_get!_set!_ne _ hszu1 (0x400 + xi) (0x86 + xi) _ (by omega) (by omega), hu1_86]
      have hru9_00 : u9.ram.get! 0x00 = hi := by
        rw [hru9_v, hru8, ModeStep.ram_get!_set!_ne _ hszu5 _ 0x00 _ (by omega) (by omega),
            hru5, ModeStep.ram_get!_set!_ne _ hszu1 (0x400 + xi) 0x00 _ (by omega) (by omega), hu1_00]
      have hru9_02 : u9.ram.get! 0x02 = pg := by
        rw [hru9_v, hru8, ModeStep.ram_get!_set!_ne _ hszu5 _ 0x02 _ (by omega) (by omega),
            hru5, ModeStep.ram_get!_set!_ne _ hszu1 (0x400 + xi) 0x02 _ (by omega) (by omega), hu1_02]
      have hru9_6d : u9.ram.get! (0x6D + xi) = page := by
        rw [hru9_v, hru8, ModeStep.ram_get!_set!_ne _ hszu5 _ (0x6D + xi) _ (by omega) (by omega),
            hru5, ModeStep.ram_get!_set!_ne _ hszu1 (0x400 + xi) (0x6D + xi) _ (by omega) (by omega), hu1_6d]
      -- `$BF3C: LDA $86,X` (10)
      obtain ⟨u10, hu10⟩ : ∃ z, (cpuTick.run u9).2 = z := ⟨_, rfl⟩
      obtain ⟨pu10, au10, xu10, _, ppu10, su10, ru10, cu10⟩ :=
        step_lda_zxr_p u9 cu9 (by rw [pu9']; decide) (by rw [pu9']; decide) (by rw [pu9']; exact hb 51 (by decide))
      rw [hu10] at pu10 au10 xu10 ppu10 su10 ru10 cu10; have pu10' : u10.pc = 0xBF3E := by rw [pu10, pu9']; decide
      have hau10 : u10.a = xpos := by
        rw [au10, pu9', show romByteAt (0xBF3C + 1) = 0x86 from hb 52 (by decide), hxu9_v,
            hidx_zp 0x86 (by rw [show (0x86 : UInt8).toNat = 0x86 from rfl]; omega),
            show (0x86 : UInt8).toNat = 0x86 from rfl, hru9_86]
      have hcu10 : (u10.p &&& Flag.C != 0) = (s0 &&& 0xFF00 != 0) := by rw [ppu10, setNZ_C_pres_p, hcu9]
      -- `$BF3E: ADC $00` (11)
      obtain ⟨u11, hu11⟩ : ∃ z, (cpuTick.run u10).2 = z := ⟨_, rfl⟩
      obtain ⟨pu11, au11, xu11, _, ppu11, su11, ru11, cu11⟩ :=
        step_adc_zpr_p u10 cu10 (by rw [pu10']; decide) (by rw [pu10']; decide) (by rw [pu10']; exact hb 53 (by decide))
      rw [hu11] at pu11 au11 xu11 ppu11 su11 ru11 cu11; have pu11' : u11.pc = 0xBF40 := by rw [pu11, pu10']; decide
      have hau11 : u11.a = xpos' := by
        rw [au11, pu10', show romByteAt (0xBF3E + 1) = 0x00 from hb 54 (by decide), show (0x00 : UInt8).toNat = 0x00 from rfl, hau10, ru10, hru9_00, hcu10]
      have hcu11 : (u11.p &&& Flag.C != 0) = (s1 &&& 0xFF00 != 0) := by
        rw [ppu11, pu10', show romByteAt (0xBF3E + 1) = 0x00 from hb 54 (by decide), show (0x00 : UInt8).toNat = 0x00 from rfl, hau10, ru10, hru9_00, hcu10]
      -- `$BF40: STA $86,X` (12)
      obtain ⟨u12, hu12⟩ : ∃ z, (cpuTick.run u11).2 = z := ⟨_, rfl⟩
      obtain ⟨pu12, _, xu12, _, ppu12, su12, ru12, cu12⟩ :=
        step_sta_zxw_p u11 cu11 (by rw [pu11']; decide) (by rw [pu11']; decide) (by rw [pu11']; exact hb 55 (by decide))
      rw [hu12] at pu12 xu12 ppu12 su12 ru12 cu12; have pu12' : u12.pc = 0xBF42 := by rw [pu12, pu11']; decide
      have hru12 : u12.ram = u8.ram.set! (0x86 + xi) xpos' := by
        rw [ru12, pu11', show romByteAt (0xBF40 + 1) = 0x86 from hb 56 (by decide),
            xu11, xu10, hxu9_v, hidx_zp 0x86 (by rw [show (0x86 : UInt8).toNat = 0x86 from rfl]; omega),
            show (0x86 : UInt8).toNat = 0x86 from rfl, hau11, ru11, ru10, hru9_v]
      have hszu12 : u12.ram.size = 2048 := by rw [hru12, ByteArray.size_set!, hszu8]
      -- `$BF42: LDA $6D,X` (13)
      obtain ⟨u13, hu13⟩ : ∃ z, (cpuTick.run u12).2 = z := ⟨_, rfl⟩
      obtain ⟨pu13, au13, xu13, _, ppu13, su13, ru13, cu13⟩ :=
        step_lda_zxr_p u12 cu12 (by rw [pu12']; decide) (by rw [pu12']; decide) (by rw [pu12']; exact hb 57 (by decide))
      rw [hu13] at pu13 au13 xu13 ppu13 su13 ru13 cu13; have pu13' : u13.pc = 0xBF44 := by rw [pu13, pu12']; decide
      have hxu12_v : u12.x = n.x := xu12.trans (xu11.trans (xu10.trans hxu9_v))
      have hau13 : u13.a = page := by
        rw [au13, pu12', show romByteAt (0xBF42 + 1) = 0x6D from hb 58 (by decide), hxu12_v,
            hidx_zp 0x6D (by rw [show (0x6D : UInt8).toNat = 0x6D from rfl]; omega),
            show (0x6D : UInt8).toNat = 0x6D from rfl,
            hru12, ModeStep.ram_get!_set!_ne _ hszu8 (0x86 + xi) (0x6D + xi) _ (by omega) (by omega), ← hru9_v, hru9_6d]
      have hcu13 : (u13.p &&& Flag.C != 0) = (s1 &&& 0xFF00 != 0) := by rw [ppu13, setNZ_C_pres_p, ppu12, hcu11]
      -- `$BF44: ADC $02` (14)
      obtain ⟨u14, hu14⟩ : ∃ z, (cpuTick.run u13).2 = z := ⟨_, rfl⟩
      obtain ⟨pu14, au14, xu14, _, _, su14, ru14, cu14⟩ :=
        step_adc_zpr_p u13 cu13 (by rw [pu13']; decide) (by rw [pu13']; decide) (by rw [pu13']; exact hb 59 (by decide))
      rw [hu14] at pu14 au14 xu14 su14 ru14 cu14; have pu14' : u14.pc = 0xBF46 := by rw [pu14, pu13']; decide
      have hru13_02 : u13.ram.get! 0x02 = pg := by
        rw [ru13, hru12, ModeStep.ram_get!_set!_ne _ hszu8 (0x86 + xi) 0x02 _ (by omega) (by omega), ← hru9_v, hru9_02]
      have hau14 : u14.a = page' := by
        rw [au14, pu13', show romByteAt (0xBF44 + 1) = 0x02 from hb 60 (by decide), show (0x02 : UInt8).toNat = 0x02 from rfl, hau13, hru13_02, hcu13]
      -- `$BF46: STA $6D,X` (15)
      obtain ⟨u15, hu15⟩ : ∃ z, (cpuTick.run u14).2 = z := ⟨_, rfl⟩
      obtain ⟨pu15, _, xu15, _, _, su15, ru15, cu15⟩ :=
        step_sta_zxw_p u14 cu14 (by rw [pu14']; decide) (by rw [pu14']; decide) (by rw [pu14']; exact hb 61 (by decide))
      rw [hu15] at pu15 xu15 su15 ru15 cu15; have pu15' : u15.pc = 0xBF48 := by rw [pu15, pu14']; decide
      have hru15 : u15.ram = u12.ram.set! (0x6D + xi) page' := by
        rw [ru15, pu14', show romByteAt (0xBF46 + 1) = 0x6D from hb 62 (by decide),
            xu14, xu13, hxu12_v, hidx_zp 0x6D (by rw [show (0x6D : UInt8).toNat = 0x6D from rfl]; omega),
            show (0x6D : UInt8).toNat = 0x6D from rfl, hau14, ru14, ru13]
      have hszu15 : u15.ram.size = 2048 := by rw [hru15, ByteArray.size_set!, hszu12]
      -- `$BF48: PLA` (16)
      obtain ⟨u16, hu16⟩ : ∃ z, (cpuTick.run u15).2 = z := ⟨_, rfl⟩
      obtain ⟨pu16, au16, xu16, _, su16, ru16, cu16⟩ :=
        ModeStep.step_pla u15 cu15 (by rw [pu15']; decide) (by rw [pu15']; decide) (by rw [pu15']; exact hb 63 (by decide))
      rw [hu16] at pu16 au16 xu16 su16 ru16 cu16; have pu16' : u16.pc = 0xBF49 := by rw [pu16, pu15']; decide
      have hsu15_v : u15.s = n.s - 1 := by
        rw [su15, su14, su13, su12, su11, su10, su9, su8, hsu7_v]
      have hsp_rec : u15.s + 1 = n.s := by rw [hsu15_v]; exact UInt8.sub_add_cancel n.s 1
      have hau16 : u16.a = c0.toUInt8 := by
        rw [au16, hsp_rec, hru15,
            ModeStep.ram_get!_set!_ne _ hszu12 (0x6D + xi) _ _ hst_arith.2.2.2.2.2.2.1 (by omega),
            hru12, ModeStep.ram_get!_set!_ne _ hszu8 (0x86 + xi) _ _ hst_arith.2.2.2.2.2.2.1 (by omega),
            hru8, ModeStep.ram_get!_set!_eq _ hszu5 _ _ hst_arith.2.2.2.2.2.2.1]
      -- `$BF49: CLC` (17)
      obtain ⟨u17, hu17⟩ : ∃ z, (cpuTick.run u16).2 = z := ⟨_, rfl⟩
      have hclc17 := ModeStep.step_clc u16 cu16 (by rw [pu16']; decide) (by rw [pu16']; decide)
        (by rw [pu16']; exact hb 64 (by decide))
      rw [hu17] at hclc17; have pu17' : u17.pc = 0xBF4A := by rw [hclc17.1, pu16']; decide
      have hc_u17 : (u17.p &&& Flag.C != 0) = false := by rw [hclc17.2.2.2.2.1]; exact setFlag_C_eq_p u16.p false
      -- `$BF4A: ADC $00` (18)
      obtain ⟨pu18, au18, xu18, _, _, su18, ru18, cu18⟩ :=
        step_adc_zpr_p u17 hclc17.2.2.2.2.2.2.2 (by rw [pu17']; decide) (by rw [pu17']; decide)
          (by rw [pu17']; exact hb 65 (by decide))
      have htk : Bounds.tickN 18 u = (cpuTick.run u17).2 := by
        rw [show (18 : Nat) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by rfl,
            tickN_succ, hu1, tickN_succ, hu2, tickN_succ, hu3, tickN_succ, hu4, tickN_succ, hu5,
            tickN_succ, hu6, tickN_succ, hu7, tickN_succ, hu8, tickN_succ, hu9, tickN_succ, hu10,
            tickN_succ, hu11, tickN_succ, hu12, tickN_succ, hu13, tickN_succ, hu14, tickN_succ, hu15,
            tickN_succ, hu16, tickN_succ, hu17, tickN_succ, tickN_zero]
      have hru17_v : u17.ram = u15.ram := hclc17.2.2.2.2.2.2.1.trans ru16
      have hru17_00 : u17.ram.get! 0x00 = hi := by
        rw [hru17_v, hru15, ModeStep.ram_get!_set!_ne _ hszu12 (0x6D + xi) 0x00 _ (by omega) (by omega),
            hru12, ModeStep.ram_get!_set!_ne _ hszu8 (0x86 + xi) 0x00 _ (by omega) (by omega), ← hru9_v, hru9_00]
      rw [htk]
      refine ⟨by rw [pu18, pu17']; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cu18⟩
      · rw [ru18, hru17_v, hru15, ModeStep.ram_get!_set!_eq _ hszu12 (0x6D + xi) _ (by omega)]
      · rw [ru18, hru17_v, hru15, ModeStep.ram_get!_set!_ne _ hszu12 (0x6D + xi) (0x86 + xi) _ (by omega) (by omega),
            hru12, ModeStep.ram_get!_set!_eq _ hszu8 (0x86 + xi) _ (by omega)]
      · rw [ru18, hru17_v, hru15, ModeStep.ram_get!_set!_ne _ hszu12 (0x6D + xi) (0x400 + xi) _ (by omega) (by omega),
            hru12, ModeStep.ram_get!_set!_ne _ hszu8 (0x86 + xi) (0x400 + xi) _ (by omega) (by omega),
            hru8, ModeStep.ram_get!_set!_ne _ hszu5 _ (0x400 + xi) _ (by omega) (by omega),
            hru5, ModeStep.ram_get!_set!_eq _ hszu1 (0x400 + xi) _ (by omega)]
      · rw [au18, pu17', show romByteAt (0xBF4A + 1) = 0x00 from hb 66 (by decide), show (0x00 : UInt8).toNat = 0x00 from rfl,
            hclc17.2.1, hau16, hru17_00, hc_u17]
        simp only [Bool.false_eq_true, ↓reduceIte, UInt16.add_zero]
        change (c0.toUInt8.toUInt16 + hi.toUInt16).toUInt8 = c0.toUInt8 + hi
        apply UInt8.toNat.inj; rw [UInt8.toNat_add]
        change (c0.toUInt8.toUInt16 + hi.toUInt16).toNat % 256 = _
        rw [UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]
        have := c0.toUInt8.toNat_lt; have := hi.toNat_lt; omega
      · rw [su18, hclc17.2.2.2.2.2.1, su16, hsp_rec]
      · rw [xu18, hclc17.2.2.1, xu16, xu15, xu14, xu13, hxu12_v]
      · rw [ru18, hru17_v, hszu15]
    -- Branch on sign of `hi`
    by_cases hhi_pos : hi.toNat < 0x80
    · have hbc : BranchCond .BPL q3.p = true := by
        dsimp [BranchCond]; rw [ppq3, pq2', show romByteAt (0xBF27 + 1) = 0x00 from hb 31 (by decide)]
        dsimp [cmpP]; rw [setNZ_N_iff_p, aq2, aq1, haq, UInt8.sub_zero]; simp [Nat.not_le_of_lt hhi_pos]
      have pq4' : q4.pc = 0xBF2C := by
        rw [hbc, pq3', show romByteAt (0xBF29 + 1) = 0x01 from hb 33 (by decide)] at pq4; exact pq4.trans (by decide)
      have hpg_e : pg = 0 := by dsimp [pg]; simp [hhi_pos]
      have h := hcont q4 cq4 pq4' (by rw [yq4, yq3, hyq2, hpg_e]) (xq4.trans (xq3.trans (xq2.trans (xq1.trans hxq))))
        (sq4.trans (sq3.trans (sq2.trans (sq1.trans hsq)))) (rq4.trans (rq3.trans rq2))
      dsimp only; simp only [hhi_pos, ↓reduceIte]
      have htk4 : Bounds.tickN 4 q = q4 := by
        rw [tickN_succ, hq1, tickN_succ, hq2, tickN_succ, hq3, tickN_succ, hq4, tickN_zero]
      rw [show (22 : Nat) = 4 + 18 by rfl, tickN_add, htk4]
      exact h
    · have hbc : BranchCond .BPL q3.p = false := by
        dsimp [BranchCond]; rw [ppq3, pq2', show romByteAt (0xBF27 + 1) = 0x00 from hb 31 (by decide)]
        dsimp [cmpP]; rw [setNZ_N_iff_p, aq2, aq1, haq, UInt8.sub_zero]
        simp [Nat.le_of_not_lt hhi_pos]
      have pq4' : q4.pc = 0xBF2B := by
        rw [hbc, pq3'] at pq4; simp only [Bool.false_eq_true, ↓reduceIte] at pq4; exact pq4.trans (by decide)
      obtain ⟨q5, hq5⟩ : ∃ z, (cpuTick.run q4).2 = z := ⟨_, rfl⟩
      obtain ⟨pq5, _, xq5, yq5, _, sq5, rq5, cq5⟩ :=
        step_dey_p q4 cq4 (by rw [pq4']; decide) (by rw [pq4']; decide) (by rw [pq4']; exact hb 34 (by decide))
      rw [hq5] at pq5 xq5 yq5 sq5 rq5 cq5
      have pq5' : q5.pc = 0xBF2C := by rw [pq5, pq4']; decide
      have hpg_e : pg = 0xFF := by dsimp [pg]; simp [hhi_pos]
      have h := hcont q5 cq5 pq5' (by rw [yq5, yq4, yq3, hyq2, hpg_e]; decide)
        (xq5.trans (xq4.trans (xq3.trans (xq2.trans (xq1.trans hxq)))))
        (sq5.trans (sq4.trans (sq3.trans (sq2.trans (sq1.trans hsq)))))
        (rq5.trans (rq4.trans (rq3.trans rq2)))
      dsimp only; simp only [hhi_pos, ↓reduceIte]
      have htk5 : Bounds.tickN 5 q = q5 := by
        rw [tickN_succ, hq1, tickN_succ, hq2, tickN_succ, hq3, tickN_succ, hq4, tickN_succ, hq5, tickN_zero]
      rw [show (23 : Nat) = 5 + 18 by rfl, tickN_add, htk5]
      exact h
  -- Execute head `$BF0F..$BF23`:
  -- `$BF0F: LDA $57,X` (1)
  obtain ⟨n1, hn1⟩ : ∃ z, (cpuTick.run n).2 = z := ⟨_, rfl⟩
  obtain ⟨p1, a1, x1, _, _, st1, r1, c1⟩ :=
    step_lda_zxr_p n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 6 (by decide))
  rw [hn1] at p1 a1 x1 st1 r1 c1; have p1' : n1.pc = 0xBF11 := by rw [p1, hpc]; decide
  have ha1 : n1.a = vx := by
    rw [a1, hpc, show romByteAt (0xBF0F + 1) = 0x57 from hb 7 (by decide),
        hidx_zp 0x57 (by rw [show (0x57 : UInt8).toNat = 0x57 from rfl]; omega),
        show (0x57 : UInt8).toNat = 0x57 from rfl]
  -- 4× `ASL A` (`$BF11..$BF14`) (2..5)
  obtain ⟨n2, hn2⟩ : ∃ z, (cpuTick.run n1).2 = z := ⟨_, rfl⟩
  obtain ⟨p2, a2, x2, _, _, st2, r2, c2⟩ :=
    step_accOp_p n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) .AAL aslF
      (by rw [p1', show romByteAt 0xBF11 = 0x0A from hb 8 (by decide)]
          exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])) (fun _ => rfl) rfl
  rw [hn2] at p2 a2 x2 st2 r2 c2; have p2' : n2.pc = 0xBF12 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ z, (cpuTick.run n2).2 = z := ⟨_, rfl⟩
  obtain ⟨p3, a3, x3, _, _, st3, r3, c3⟩ :=
    step_accOp_p n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) .AAL aslF
      (by rw [p2', show romByteAt 0xBF12 = 0x0A from hb 9 (by decide)]
          exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])) (fun _ => rfl) rfl
  rw [hn3] at p3 a3 x3 st3 r3 c3; have p3' : n3.pc = 0xBF13 := by rw [p3, p2']; decide
  obtain ⟨n4, hn4⟩ : ∃ z, (cpuTick.run n3).2 = z := ⟨_, rfl⟩
  obtain ⟨p4, a4, x4, _, _, st4, r4, c4⟩ :=
    step_accOp_p n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) .AAL aslF
      (by rw [p3', show romByteAt 0xBF13 = 0x0A from hb 10 (by decide)]
          exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])) (fun _ => rfl) rfl
  rw [hn4] at p4 a4 x4 st4 r4 c4; have p4' : n4.pc = 0xBF14 := by rw [p4, p3']; decide
  obtain ⟨n5, hn5⟩ : ∃ z, (cpuTick.run n4).2 = z := ⟨_, rfl⟩
  obtain ⟨p5, a5, x5, _, _, st5, r5, c5⟩ :=
    step_accOp_p n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) .AAL aslF
      (by rw [p4', show romByteAt 0xBF14 = 0x0A from hb 11 (by decide)]
          exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])) (fun _ => rfl) rfl
  rw [hn5] at p5 a5 x5 st5 r5 c5; have p5' : n5.pc = 0xBF15 := by rw [p5, p4']; decide
  have ha5 : n5.a = lo := by rw [a5, a4, a3, a2, ha1]; exact asl4_eq vx
  -- `$BF15: STA $01` (6)
  obtain ⟨n6, hn6⟩ : ∃ z, (cpuTick.run n5).2 = z := ⟨_, rfl⟩
  obtain ⟨p6, _, x6, _, _, st6, r6, c6⟩ :=
    ModeStep.step_sta_zpw n5 c5 (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; exact hb 12 (by decide))
  rw [hn6] at p6 x6 st6 r6 c6; have p6' : n6.pc = 0xBF17 := by rw [p6, p5']; decide
  have hr6 : n6.ram = n.ram.set! 0x01 lo := by
    rw [r6, p5', show romByteAt (0xBF15 + 1) = 0x01 from hb 13 (by decide), show (0x01 : UInt8).toNat = 0x01 from rfl, ha5, r5, r4, r3, r2, r1]
  have hsz6 : n6.ram.size = 2048 := by rw [hr6, ByteArray.size_set!, hsz]
  have hx6 : n6.x = n.x := x6.trans (x5.trans (x4.trans (x3.trans (x2.trans x1))))
  have h6_57 : n6.ram.get! (0x57 + xi) = vx := by
    rw [hr6, ModeStep.ram_get!_set!_ne n.ram hsz 0x01 (0x57 + xi) lo (by omega) (by omega)]
  have h6_400 : n6.ram.get! (0x400 + xi) = xmf := by
    rw [hr6, ModeStep.ram_get!_set!_ne n.ram hsz 0x01 (0x400 + xi) lo (by omega) (by omega)]
  have h6_86 : n6.ram.get! (0x86 + xi) = xpos := by
    rw [hr6, ModeStep.ram_get!_set!_ne n.ram hsz 0x01 (0x86 + xi) lo (by omega) (by omega)]
  have h6_6d : n6.ram.get! (0x6D + xi) = page := by
    rw [hr6, ModeStep.ram_get!_set!_ne n.ram hsz 0x01 (0x6D + xi) lo (by omega) (by omega)]
  have h6_01 : n6.ram.get! 0x01 = lo := by
    rw [hr6, ModeStep.ram_get!_set!_eq n.ram hsz 0x01 lo (by omega)]
  -- `$BF17: LDA $57,X` (7)
  obtain ⟨n7, hn7⟩ : ∃ z, (cpuTick.run n6).2 = z := ⟨_, rfl⟩
  obtain ⟨p7, a7, x7, _, _, st7, r7, c7⟩ :=
    step_lda_zxr_p n6 c6 (by rw [p6']; decide) (by rw [p6']; decide) (by rw [p6']; exact hb 14 (by decide))
  rw [hn7] at p7 a7 x7 st7 r7 c7; have p7' : n7.pc = 0xBF19 := by rw [p7, p6']; decide
  have ha7 : n7.a = vx := by
    rw [a7, p6', show romByteAt (0xBF17 + 1) = 0x57 from hb 15 (by decide), hx6,
        hidx_zp 0x57 (by rw [show (0x57 : UInt8).toNat = 0x57 from rfl]; omega),
        show (0x57 : UInt8).toNat = 0x57 from rfl, h6_57]
  -- 4× `LSR A` (`$BF19..$BF1C`) (8..11)
  obtain ⟨n8, hn8⟩ : ∃ z, (cpuTick.run n7).2 = z := ⟨_, rfl⟩
  obtain ⟨p8, a8, x8, _, _, st8, r8, c8⟩ :=
    step_accOp_p n7 c7 (by rw [p7']; decide) (by rw [p7']; decide) .LAR lsrF
      (by rw [p7', show romByteAt 0xBF19 = 0x4A from hb 16 (by decide)]
          exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])) (fun _ => rfl) rfl
  rw [hn8] at p8 a8 x8 st8 r8 c8; have p8' : n8.pc = 0xBF1A := by rw [p8, p7']; decide
  obtain ⟨n9, hn9⟩ : ∃ z, (cpuTick.run n8).2 = z := ⟨_, rfl⟩
  obtain ⟨p9, a9, x9, _, _, st9, r9, c9⟩ :=
    step_accOp_p n8 c8 (by rw [p8']; decide) (by rw [p8']; decide) .LAR lsrF
      (by rw [p8', show romByteAt 0xBF1A = 0x4A from hb 17 (by decide)]
          exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])) (fun _ => rfl) rfl
  rw [hn9] at p9 a9 x9 st9 r9 c9; have p9' : n9.pc = 0xBF1B := by rw [p9, p8']; decide
  obtain ⟨n10, hn10⟩ : ∃ z, (cpuTick.run n9).2 = z := ⟨_, rfl⟩
  obtain ⟨p10, a10, x10, _, _, st10, r10, c10⟩ :=
    step_accOp_p n9 c9 (by rw [p9']; decide) (by rw [p9']; decide) .LAR lsrF
      (by rw [p9', show romByteAt 0xBF1B = 0x4A from hb 18 (by decide)]
          exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])) (fun _ => rfl) rfl
  rw [hn10] at p10 a10 x10 st10 r10 c10; have p10' : n10.pc = 0xBF1C := by rw [p10, p9']; decide
  obtain ⟨n11, hn11⟩ : ∃ z, (cpuTick.run n10).2 = z := ⟨_, rfl⟩
  obtain ⟨p11, a11, x11, _, _, st11, r11, c11⟩ :=
    step_accOp_p n10 c10 (by rw [p10']; decide) (by rw [p10']; decide) .LAR lsrF
      (by rw [p10', show romByteAt 0xBF1C = 0x4A from hb 19 (by decide)]
          exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])) (fun _ => rfl) rfl
  rw [hn11] at p11 a11 x11 st11 r11 c11; have p11' : n11.pc = 0xBF1D := by rw [p11, p10']; decide
  have ha11 : n11.a = hi0 := by rw [a11, a10, a9, a8, ha7]; exact (lsr4_eq vx).1
  have hhi0_lt : hi0.toNat < 16 := (lsr4_eq vx).2
  -- `$BF1D: CMP #$08` (12)
  obtain ⟨n12, hn12⟩ : ∃ z, (cpuTick.run n11).2 = z := ⟨_, rfl⟩
  obtain ⟨p12, a12, x12, _, pp12, st12, r12, c12⟩ :=
    ModeStep.step_cmp_imm n11 c11 (by rw [p11']; decide) (by rw [p11']; decide) (by rw [p11']; exact hb 20 (by decide))
  rw [hn12] at p12 a12 x12 pp12 st12 r12 c12; have p12' : n12.pc = 0xBF1F := by rw [p12, p11']; decide
  -- `$BF1F: BCC $BF23` (13)
  obtain ⟨n13, hn13⟩ : ∃ z, (cpuTick.run n12).2 = z := ⟨_, rfl⟩
  have hop13 : opTable[(romByteAt n12.pc).toNat]! = (.BCC, .rel) := by
    rw [p12', show romByteAt 0xBF1F = 0x90 from hb 22 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨p13, a13, x13, _, _, st13, r13, c13⟩ :=
    ModeStep.step_branch n12 c12 (by rw [p12']; decide) (by rw [p12']; decide) (by rw [p12']; decide) .BCC rfl hop13
  rw [hn13] at p13 a13 x13 st13 r13 c13
  have hx13 : n13.x = n.x := x13.trans (x12.trans (x11.trans (x10.trans (x9.trans (x8.trans (x7.trans hx6))))))
  have hs13 : n13.s = n.s := st13.trans (st12.trans (st11.trans (st10.trans (st9.trans (st8.trans (st7.trans (st6.trans (st5.trans (st4.trans (st3.trans (st2.trans st1)))))))))))
  have hr13 : n13.ram = n6.ram := r13.trans (r12.trans (r11.trans (r10.trans (r9.trans (r8.trans r7)))))
  have htk13 : Bounds.tickN 13 n = n13 := by
    rw [show (13 : Nat) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by rfl,
        tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5,
        tickN_succ, hn6, tickN_succ, hn7, tickN_succ, hn8, tickN_succ, hn9, tickN_succ, hn10,
        tickN_succ, hn11, tickN_succ, hn12, tickN_succ, hn13, tickN_zero]
  have hx24_eq := moveHorizSpec_x24_eq page xpos xmf vx
  by_cases hlt8 : hi0.toNat < 8
  · have hbc : BranchCond .BCC n12.p = true := by
      dsimp [BranchCond]; rw [pp12, p11', show romByteAt (0xBF1D + 1) = 0x08 from hb 21 (by decide), cmpP_C_iff_p, ha11]
      rw [show (8 : UInt8).toNat = 8 from rfl, decide_eq_false (Nat.not_le_of_lt hlt8)]; rfl
    have p13' : n13.pc = 0xBF23 := by
      rw [hbc, p12', show romByteAt (0xBF1F + 1) = 0x02 from hb 23 (by decide)] at p13; exact p13.trans (by decide)
    have hhi_e : hi = hi0 := by dsimp [hi]; simp [hlt8]
    have hhi_pos : hi.toNat < 0x80 := by rw [hhi_e]; omega
    have ht := htail n13 c13 p13' (by rw [a13, a12, ha11, hhi_e]) hx13 hs13 (by rw [hr13, hsz6])
      (by rw [hr13, h6_01]) (by rw [hr13, h6_400]) (by rw [hr13, h6_86]) (by rw [hr13, h6_6d])
    dsimp only at ht; simp only [hhi_pos, ↓reduceIte] at ht
    refine ⟨35, Or.inl rfl, ?_⟩
    rw [show (35 : Nat) = 13 + 22 by rfl, tickN_add, htk13]
    exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, by rw [ht.2.1, ht.2.2.1, ht.2.2.2.1]; exact hx24_eq,
      ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩
  · have hbc : BranchCond .BCC n12.p = false := by
      dsimp [BranchCond]; rw [pp12, p11', show romByteAt (0xBF1D + 1) = 0x08 from hb 21 (by decide), cmpP_C_iff_p, ha11]
      rw [show (8 : UInt8).toNat = 8 from rfl, decide_eq_true (Nat.le_of_not_lt hlt8)]; rfl
    have p13' : n13.pc = 0xBF21 := by
      rw [hbc, p12'] at p13; simp only [Bool.false_eq_true, ↓reduceIte] at p13; exact p13.trans (by decide)
    obtain ⟨n14, hn14⟩ : ∃ z, (cpuTick.run n13).2 = z := ⟨_, rfl⟩
    obtain ⟨p14, a14, x14, _, _, st14, r14, c14⟩ :=
      step_ora_imm_p n13 c13 (by rw [p13']; decide) (by rw [p13']; decide) (by rw [p13']; exact hb 24 (by decide))
    rw [hn14] at p14 a14 x14 st14 r14 c14
    have p14' : n14.pc = 0xBF23 := by rw [p14, p13']; decide
    have hhi_e : hi = hi0 ||| 0xF0 := by dsimp [hi]; simp [hlt8]
    have hhi_neg : ¬ hi.toNat < 0x80 := by
      rw [hhi_e]
      have hor : ∀ v : UInt8, 0x80 ≤ (v ||| 0xF0).toNat := by
        have hc : ((List.range 256).all fun i => decide (0x80 ≤ (i.toUInt8 ||| 0xF0).toNat)) = true := by native_decide
        intro v
        have h := List.all_eq_true.mp hc v.toNat (List.mem_range.mpr v.toBitVec.isLt)
        rw [ModeStep.toNat_toUInt8] at h; exact of_decide_eq_true h
      have := hor hi0; omega
    have ha14 : n14.a = hi := by
      rw [a14, p13', show romByteAt (0xBF21 + 1) = 0xF0 from hb 25 (by decide), a13, a12, ha11, hhi_e]
    have ht := htail n14 c14 p14' ha14 (x14.trans hx13) (st14.trans hs13) (by rw [r14, hr13, hsz6])
      (by rw [r14, hr13, h6_01]) (by rw [r14, hr13, h6_400]) (by rw [r14, hr13, h6_86]) (by rw [r14, hr13, h6_6d])
    dsimp only at ht; simp only [hhi_neg, ↓reduceIte] at ht
    refine ⟨37, Or.inr rfl, ?_⟩
    have htk14 : Bounds.tickN 14 n = n14 := by
      rw [show (14 : Nat) = 13 + 1 by rfl, tickN_add, htk13, tickN_succ, hn14, tickN_zero]
    rw [show (37 : Nat) = 14 + 23 by rfl, tickN_add, htk14]
    exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, by rw [ht.2.1, ht.2.2.1, ht.2.2.2.1]; exact hx24_eq,
      ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩

/-- **`MovePlayerHorizontally` (`$BF09 → $BF4C`)**:
- When `JumpspringAnimCtrl ($070E) ≠ 0`, exits in 2 ticks leaving position untouched.
- When `JumpspringAnimCtrl ($070E) = 0`, sets `X := 0` and runs `MoveObjectHorizontally`,
  updating `(PageLoc $6D, X_Pos $86, X_MoveForce $0400)` by `16 * s8(Player_X_Speed $57) (mod 2^24)`. -/
theorem movePlayerHorizontally_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xBF09)
    (hsz : n.ram.size = 2048) :
    (n.ram.get! 0x70E ≠ 0 →
      let m := Bounds.tickN 2 n
      m.pc = 0xBF4C ∧ m.ram = n.ram ∧ LocalClean m) ∧
    (n.ram.get! 0x70E = 0 →
      let spec := moveHorizSpec (n.ram.get! 0x6D) (n.ram.get! 0x86)
                                (n.ram.get! 0x400) (n.ram.get! 0x57)
      ∃ k, (k = 38 ∨ k = 40) ∧
        let m := Bounds.tickN k n
        m.pc = 0xBF4C ∧
        m.ram.get! 0x6D = spec.1 ∧ m.ram.get! 0x86 = spec.2.1 ∧ m.ram.get! 0x400 = spec.2.2.1 ∧
        m.a = spec.2.2.2 ∧
        ((packX24 (m.ram.get! 0x6D) (m.ram.get! 0x86) (m.ram.get! 0x400) : Int) % 16777216 =
          ((packX24 (n.ram.get! 0x6D) (n.ram.get! 0x86) (n.ram.get! 0x400) : Int) +
           16 * s8 (n.ram.get! 0x57)) % 16777216) ∧
        m.s = n.s ∧ m.x = 0 ∧ m.ram.size = 2048 ∧ LocalClean m) := by
  have hs := romSlice_moveHoriz_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨hsl, hw0E⟩, _⟩, _⟩
  have hb := fun i (hi : i < 68) => ModeStep.romByteAt_of_slice hsl i hi
  obtain ⟨n1, hn1⟩ : ∃ z, (cpuTick.run n).2 = z := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, pp1, s1, r1, c1⟩ :=
    step_lda_abr_p n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
      (by rw [hpc, show (0xBF09 : UInt16) + 1 = 0xBF0A by decide, hw0E]; decide)
  rw [hn1] at p1 a1 pp1 s1 r1 c1; have p1' : n1.pc = 0xBF0C := by rw [p1, hpc]; decide
  have ha1 : n1.a = n.ram.get! 0x70E := by
    rw [a1, hpc, show (0xBF09 : UInt16) + 1 = 0xBF0A by decide, hw0E]; rfl
  obtain ⟨n2, hn2⟩ : ∃ z, (cpuTick.run n1).2 = z := ⟨_, rfl⟩
  have hop2 : opTable[(romByteAt n1.pc).toNat]! = (.BNE, .rel) := by
    rw [p1', show romByteAt 0xBF0C = 0xD0 from hb 3 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨p2, a2, _, _, _, s2, r2, c2⟩ :=
    ModeStep.step_branch n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) .BNE rfl hop2
  rw [hn2] at p2 a2 s2 r2 c2
  refine ⟨fun hnz => ?_, fun hz => ?_⟩
  · have hbc : BranchCond .BNE n1.p = true := by
      dsimp [BranchCond]; rw [pp1, hpc, show (0xBF09 : UInt16) + 1 = 0xBF0A by decide, hw0E,
        show (0x070E &&& 0x7FF : UInt16).toNat = 0x70E from rfl,
        setNZ_Z_iff_p, beq_false_of_ne hnz]; rfl
    rw [hbc, p1', show romByteAt (0xBF0C + 1) = 0x3E from hb 4 (by decide)] at p2
    rw [show (2 : Nat) = 1 + 1 by rfl, tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
    exact ⟨p2.trans (by decide), r2.trans r1, c2⟩
  · have hbc : BranchCond .BNE n1.p = false := by
      dsimp [BranchCond]; rw [pp1, hpc, show (0xBF09 : UInt16) + 1 = 0xBF0A by decide, hw0E,
        show (0x070E &&& 0x7FF : UInt16).toNat = 0x70E from rfl,
        setNZ_Z_iff_p, beq_iff_eq.mpr hz]; rfl
    have p2' : n2.pc = 0xBF0E := by
      rw [hbc, p1'] at p2; simp only [Bool.false_eq_true, ↓reduceIte] at p2; exact p2.trans (by decide)
    obtain ⟨n3, hn3⟩ : ∃ z, (cpuTick.run n2).2 = z := ⟨_, rfl⟩
    obtain ⟨p3, _, x3, _, s3, r3, c3⟩ :=
      ModeStep.step_tax n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hb 5 (by decide))
    rw [hn3] at p3 x3 s3 r3 c3
    have p3' : n3.pc = 0xBF0F := by rw [p3, p2']; decide
    have hx3 : n3.x = 0 := by rw [x3, a2, ha1, hz]
    have hr3 : n3.ram = n.ram := r3.trans (r2.trans r1)
    have hs3 : n3.s = n.s := s3.trans (s2.trans s1)
    have hmo := moveObjectHorizontally_exec n3 c3 p3' (by rw [hr3, hsz]) (by rw [hx3]; decide)
    obtain ⟨km, hkm, hm⟩ := hmo
    refine ⟨3 + km, by rcases hkm with rfl | rfl <;> omega, ?_⟩
    rw [tickN_add, show (3 : Nat) = 1 + 1 + 1 by rfl, tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_zero]
    rw [hx3, hr3, hs3] at hm
    simpa only [UInt8.toNat_zero, Nat.add_zero] using hm

/-! ## Section 5: `RetXC` (`$E429..$E431`) & `HandleClimbing` X-Window (`$DE2E..$DE39`) -/

private theorem romSlice_climb_cert :
    ModeStep.romSliceEq 0xE429 [0xB5, 0x86, 0x29, 0x0F, 0x85, 0x04, 0xA5, 0x03, 0x60] &&
    ModeStep.romSliceEq 0xDE2E [0xA4, 0x04, 0xC0, 0x06, 0x90, 0x04, 0xC0, 0x0A, 0x90, 0x01, 0x60] := by
  native_decide

/-- **`RetXC` (`$E429 → $E431`)**: stores `SprObject_X_Position,X ($86 + X) &&& 0x0F` into `$04`
and restores saved metatile `A := $03` (the exact reason `8-3` / `1-1` flagpole triggers use `px % 16`
rather than `(px + 13) % 16`!). -/
theorem retXC_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xE429)
    (hsz : n.ram.size = 2048) (hx : n.x.toNat ≤ 0x0F) :
    let m := Bounds.tickN 4 n
    m.pc = 0xE431 ∧
    m.ram.get! 0x04 = (n.ram.get! (0x86 + n.x.toNat) &&& 0x0F) ∧
    m.a = n.ram.get! 0x03 ∧
    m.x = n.x ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_climb_cert; simp only [Bool.and_eq_true] at hs
  rcases hs with ⟨hslR, _⟩
  have hb := fun i (hi : i < 9) => ModeStep.romByteAt_of_slice hslR i hi
  have hidx86 : (0x86 + n.x).toNat = 0x86 + n.x.toNat := by
    change (0x86 + n.x.toNat) % 256 = 0x86 + n.x.toNat; omega
  obtain ⟨n1, hn1⟩ : ∃ z, (cpuTick.run n).2 = z := ⟨_, rfl⟩
  obtain ⟨p1, a1, x1, _, _, _, r1, c1⟩ :=
    step_lda_zxr_p n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 a1 x1 r1 c1; have p1' : n1.pc = 0xE42B := by rw [p1, hpc]; decide
  have ha1 : n1.a = n.ram.get! (0x86 + n.x.toNat) := by
    rw [a1, hpc, show romByteAt (0xE429 + 1) = 0x86 from hb 1 (by decide), hidx86]
  obtain ⟨n2, hn2⟩ : ∃ z, (cpuTick.run n1).2 = z := ⟨_, rfl⟩
  obtain ⟨p2, a2, x2, _, _, r2, c2⟩ :=
    ModeStep.step_and_imm n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
  rw [hn2] at p2 a2 x2 r2 c2; have p2' : n2.pc = 0xE42D := by rw [p2, p1']; decide
  have ha2 : n2.a = (n.ram.get! (0x86 + n.x.toNat) &&& 0x0F) := by
    rw [a2, p1', show romByteAt (0xE42B + 1) = 0x0F from hb 3 (by decide), ha1]
  obtain ⟨n3, hn3⟩ : ∃ z, (cpuTick.run n2).2 = z := ⟨_, rfl⟩
  obtain ⟨p3, _, x3, _, _, _, r3, c3⟩ :=
    ModeStep.step_sta_zpw n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hb 4 (by decide))
  rw [hn3] at p3 x3 r3 c3; have p3' : n3.pc = 0xE42F := by rw [p3, p2']; decide
  have hr3 : n3.ram = n.ram.set! 0x04 (n.ram.get! (0x86 + n.x.toNat) &&& 0x0F) := by
    rw [r3, p2', show romByteAt (0xE42D + 1) = 0x04 from hb 5 (by decide), show (0x04 : UInt8).toNat = 0x04 from rfl, ha2, r2, r1]
  obtain ⟨p4, a4, x4, _, _, _, r4, c4⟩ :=
    ModeStep.step_lda_zpr n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 6 (by decide))
  rw [show (4 : Nat) = 1 + 1 + 1 + 1 by rfl, tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, tickN_zero]
  refine ⟨by rw [p4, p3']; decide, ?_, ?_, x4.trans (x3.trans (x2.trans x1)),
    by rw [r4, hr3, ByteArray.size_set!, hsz], c4⟩
  · rw [r4, hr3, ModeStep.ram_get!_set!_eq n.ram hsz 0x04 _ (by omega)]
  · rw [a4, p3', show romByteAt (0xE42F + 1) = 0x03 from hb 7 (by decide), show (0x03 : UInt8).toNat = 0x03 from rfl, hr3,
        ModeStep.ram_get!_set!_ne n.ram hsz 0x04 0x03 _ (by omega) (by decide)]

/-- **`HandleClimbing` X-offset window (`$DE2E → $DE39` / `$DE38`)**:
enters `ChkForFlagpole ($DE39)` iff `6 ≤ ram[0x04].toNat ∧ ram[0x04].toNat < 10`, otherwise exits
at `ExHC ($DE38)` (`RTS`), preserving `A` and all RAM. -/
theorem handleClimbing_window_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xDE2E) :
    let off := (n.ram.get! 0x04).toNat
    (6 ≤ off → off < 10 →
      let m := Bounds.tickN 5 n
      m.pc = 0xDE39 ∧ m.a = n.a ∧ m.ram = n.ram ∧ LocalClean m) ∧
    (off < 6 →
      let m := Bounds.tickN 3 n
      m.pc = 0xDE38 ∧ m.a = n.a ∧ m.ram = n.ram ∧ LocalClean m) ∧
    (10 ≤ off →
      let m := Bounds.tickN 5 n
      m.pc = 0xDE38 ∧ m.a = n.a ∧ m.ram = n.ram ∧ LocalClean m) := by
  have hs := romSlice_climb_cert; simp only [Bool.and_eq_true] at hs
  rcases hs with ⟨_, hslH⟩
  have hb := fun i (hi : i < 11) => ModeStep.romByteAt_of_slice hslH i hi
  obtain ⟨n1, hn1⟩ : ∃ z, (cpuTick.run n).2 = z := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, y1, _, _, r1, c1⟩ :=
    step_ldy_zpr_p n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 a1 y1 r1 c1; have p1' : n1.pc = 0xDE30 := by rw [p1, hpc]; decide
  have hy1 : n1.y = n.ram.get! 0x04 := by rw [y1, hpc, show romByteAt (0xDE2E + 1) = 0x04 from hb 1 (by decide), show (0x04 : UInt8).toNat = 0x04 from rfl]
  obtain ⟨n2, hn2⟩ : ∃ z, (cpuTick.run n1).2 = z := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, y2, pp2, _, r2, c2⟩ :=
    step_cpy_imm_p n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
  rw [hn2] at p2 a2 y2 pp2 r2 c2; have p2' : n2.pc = 0xDE32 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ z, (cpuTick.run n2).2 = z := ⟨_, rfl⟩
  have hop3 : opTable[(romByteAt n2.pc).toNat]! = (.BCC, .rel) := by
    rw [p2', show romByteAt 0xDE32 = 0x90 from hb 4 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨p3, a3, _, y3, _, _, r3, c3⟩ :=
    ModeStep.step_branch n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) .BCC rfl hop3
  rw [hn3] at p3 a3 y3 r3 c3
  have hge6_step : ∀ (hge6 : 6 ≤ (n.ram.get! 0x04).toNat),
      n3.pc = 0xDE34 := fun hge6 => by
    have hbc : BranchCond .BCC n2.p = false := by
      dsimp [BranchCond]; rw [pp2, p1', show romByteAt (0xDE30 + 1) = 0x06 from hb 3 (by decide),
        cmpP_C_iff_p, hy1]
      rw [show (6 : UInt8).toNat = 6 from rfl, decide_eq_true hge6]; rfl
    rw [hbc, p2'] at p3; simp only [Bool.false_eq_true, ↓reduceIte] at p3; exact p3.trans (by decide)
  refine ⟨fun hge6 hlt10 => ?_, fun hlt6 => ?_, fun hge10 => ?_⟩
  · have p3' := hge6_step hge6
    obtain ⟨n4, hn4⟩ : ∃ z, (cpuTick.run n3).2 = z := ⟨_, rfl⟩
    obtain ⟨p4, a4, _, _, pp4, _, r4, c4⟩ :=
      step_cpy_imm_p n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 6 (by decide))
    rw [hn4] at p4 a4 pp4 r4 c4; have p4' : n4.pc = 0xDE36 := by rw [p4, p3']; decide
    have hop5 : opTable[(romByteAt n4.pc).toNat]! = (.BCC, .rel) := by
      rw [p4', show romByteAt 0xDE36 = 0x90 from hb 8 (by decide)]
      exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
    obtain ⟨p5, a5, _, _, _, _, r5, c5⟩ :=
      ModeStep.step_branch n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; decide) .BCC rfl hop5
    have hbc5 : BranchCond .BCC n4.p = true := by
      dsimp [BranchCond]; rw [pp4, p3', show romByteAt (0xDE34 + 1) = 0x0A from hb 7 (by decide),
        cmpP_C_iff_p, y3, y2, hy1]
      rw [show (10 : UInt8).toNat = 10 from rfl, decide_eq_false (Nat.not_le_of_lt hlt10)]; rfl
    rw [hbc5, p4', show romByteAt (0xDE36 + 1) = 0x01 from hb 9 (by decide)] at p5
    rw [show (5 : Nat) = 1 + 1 + 1 + 1 + 1 by rfl, tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3,
        tickN_succ, hn4, tickN_succ, tickN_zero]
    exact ⟨p5.trans (by decide), a5.trans (a4.trans (a3.trans (a2.trans a1))),
      r5.trans (r4.trans (r3.trans (r2.trans r1))), c5⟩
  · have hbc : BranchCond .BCC n2.p = true := by
      dsimp [BranchCond]; rw [pp2, p1', show romByteAt (0xDE30 + 1) = 0x06 from hb 3 (by decide),
        cmpP_C_iff_p, hy1]
      rw [show (6 : UInt8).toNat = 6 from rfl, decide_eq_false (Nat.not_le_of_lt hlt6)]; rfl
    rw [hbc, p2', show romByteAt (0xDE32 + 1) = 0x04 from hb 5 (by decide)] at p3
    rw [show (3 : Nat) = 1 + 1 + 1 by rfl, tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_zero]
    exact ⟨p3.trans (by decide), a3.trans (a2.trans a1), r3.trans (r2.trans r1), c3⟩
  · have p3' := hge6_step (by omega)
    obtain ⟨n4, hn4⟩ : ∃ z, (cpuTick.run n3).2 = z := ⟨_, rfl⟩
    obtain ⟨p4, a4, _, _, pp4, _, r4, c4⟩ :=
      step_cpy_imm_p n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 6 (by decide))
    rw [hn4] at p4 a4 pp4 r4 c4; have p4' : n4.pc = 0xDE36 := by rw [p4, p3']; decide
    have hop5 : opTable[(romByteAt n4.pc).toNat]! = (.BCC, .rel) := by
      rw [p4', show romByteAt 0xDE36 = 0x90 from hb 8 (by decide)]
      exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
    obtain ⟨p5, a5, _, _, _, _, r5, c5⟩ :=
      ModeStep.step_branch n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; decide) .BCC rfl hop5
    have hbc5 : BranchCond .BCC n4.p = false := by
      dsimp [BranchCond]; rw [pp4, p3', show romByteAt (0xDE34 + 1) = 0x0A from hb 7 (by decide),
        cmpP_C_iff_p, y3, y2, hy1]
      rw [show (10 : UInt8).toNat = 10 from rfl, decide_eq_true hge10]; rfl
    rw [hbc5, p4'] at p5; simp only [Bool.false_eq_true, ↓reduceIte] at p5
    rw [show (5 : Nat) = 1 + 1 + 1 + 1 + 1 by rfl, tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3,
        tickN_succ, hn4, tickN_succ, tickN_zero]
    exact ⟨p5.trans (by decide), a5.trans (a4.trans (a3.trans (a2.trans a1))),
      r5.trans (r4.trans (r3.trans (r2.trans r1))), c5⟩

/-- **Composition of `RetXC` (`$E429`) and `HandleClimbing` (`$DE2E`) for the player (`X = 0`)**:
enters `ChkForFlagpole ($DE39)` iff `6 ≤ (ram[0x86]).toNat % 16 < 10`, preserving `A = ram[0x03]`. -/
theorem retXC_then_handleClimbing_iff (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xE429)
    (hsz : n.ram.size = 2048) (hx : n.x = 0) :
    let m1 := Bounds.tickN 4 n
    let off := (n.ram.get! 0x86).toNat % 16
    m1.pc = 0xE431 ∧ m1.a = n.ram.get! 0x03 ∧ (m1.ram.get! 0x04).toNat = off ∧
    (6 ≤ off ∧ off < 10 ↔
      (if off < 6 then (Bounds.tickN 3 { m1 with pc := 0xDE2E }).pc
       else (Bounds.tickN 5 { m1 with pc := 0xDE2E }).pc) = 0xDE39) := by
  have hr := retXC_exec n hc hpc hsz (by rw [hx]; decide)
  rw [hx] at hr
  have hoff : (n.ram.get! 0x86 &&& 0x0F).toNat = (n.ram.get! 0x86).toNat % 16 := by
    rw [UInt8.toNat_and]; change _ &&& (2 ^ 4 - 1) = _; exact Nat.and_two_pow_sub_one_eq_mod _ 4
  have h04 : ((Bounds.tickN 4 n).ram.get! 0x04).toNat = (n.ram.get! 0x86).toNat % 16 := by
    rw [hr.2.1]; simpa using hoff
  have hcm : LocalClean { Bounds.tickN 4 n with pc := 0xDE2E } := hr.2.2.2.2.2
  have hh := handleClimbing_window_exec { Bounds.tickN 4 n with pc := 0xDE2E } hcm rfl
  dsimp only at hh
  refine ⟨hr.1, hr.2.2.1, h04, ?_⟩
  constructor
  · rintro ⟨h6, h10⟩
    rw [ite_eq_right (by omega)]
    exact (hh.1 (by rw [h04]; exact h6) (by rw [h04]; exact h10)).1
  · intro heq
    by_cases hlt6 : (n.ram.get! 0x86).toNat % 16 < 6
    · rw [ite_eq_left hlt6] at heq
      have h := hh.2.1 (by rw [h04]; exact hlt6); rw [h.1] at heq; cases heq
    · rw [ite_eq_right hlt6] at heq
      by_cases h10 : (n.ram.get! 0x86).toNat % 16 < 10
      · exact ⟨by omega, h10⟩
      · have h := hh.2.2 (by rw [h04]; omega); rw [h.1] at heq; cases heq

/-- **Exact `cpuTick` bridge for World `8-3` flagpole (`col 214`, `px ∈ 3414..3417`)**:
composes `RetXC` (`$E429`, `X = 0`) and `HandleClimbing` (`$DE2E`) directly with
`Room84R3And83Cert.w83_handleClimbing_px_iff`. -/
theorem w83_handleClimbing_cpuTick_iff (n m : Nes) (hcn : LocalClean n) (hcm : LocalClean m)
    (hpcn : n.pc = 0xE429) (hpcm : m.pc = 0xDE2E) (hsz : n.ram.size = 2048) (hx : n.x = 0)
    (h04 : m.ram.get! 0x04 = (Bounds.tickN 4 n).ram.get! 0x04)
    (px : Nat) (hpx : n.ram.get! 0x86 = (px % 256).toUInt8) (hcol : (px + 13) / 16 = 214) :
    (if px % 16 < 6 then (Bounds.tickN 3 m).pc else (Bounds.tickN 5 m).pc) = 0xDE39 ↔
      (3414 ≤ px ∧ px ≤ 3417) := by
  have hr := retXC_exec n hcn hpcn hsz (by rw [hx]; decide)
  rw [hx] at hr
  have hm04 : (m.ram.get! 0x04).toNat = px % 16 := by
    rw [h04, hr.2.1]; simp only [UInt8.toNat_zero, Nat.add_zero]
    rw [hpx, UInt8.toNat_and]; change ((px % 256) % 256) &&& (2 ^ 4 - 1) = px % 16
    rw [Nat.and_two_pow_sub_one_eq_mod _ 4]; omega
  have hh := handleClimbing_window_exec m hcm hpcm
  rw [← NesMario.Endgame.Room84R3And83Cert.w83_handleClimbing_px_iff px]
  constructor
  · intro heq
    refine ⟨hcol, ?_, ?_⟩
    · by_cases h : px % 16 < 6
      · rw [ite_eq_left h] at heq; have h' := hh.2.1 (by rw [hm04]; exact h); rw [h'.1] at heq; cases heq
      · omega
    · by_cases h : px % 16 < 10
      · exact h
      · rw [ite_eq_right (by omega)] at heq; have h' := hh.2.2 (by rw [hm04]; omega); rw [h'.1] at heq; cases heq
  · rintro ⟨_, h6, h10⟩
    rw [ite_eq_right (by omega)]
    exact (hh.1 (by rw [hm04]; exact h6) (by rw [hm04]; exact h10)).1

/-- **Exact `cpuTick` bridge for World `1-1(2)` flagpole (`col 198`, `px ∈ 3158..3161`)**:
composes `RetXC` (`$E429`, `X = 0`) and `HandleClimbing` (`$DE2E`) directly with
`Rooms11And12Cert.w11_handleClimbing_px_iff`. -/
theorem w11_handleClimbing_cpuTick_iff (n m : Nes) (hcn : LocalClean n) (hcm : LocalClean m)
    (hpcn : n.pc = 0xE429) (hpcm : m.pc = 0xDE2E) (hsz : n.ram.size = 2048) (hx : n.x = 0)
    (h04 : m.ram.get! 0x04 = (Bounds.tickN 4 n).ram.get! 0x04)
    (px : Nat) (hpx : n.ram.get! 0x86 = (px % 256).toUInt8) (hcol : (px + 13) / 16 = 198) :
    (if px % 16 < 6 then (Bounds.tickN 3 m).pc else (Bounds.tickN 5 m).pc) = 0xDE39 ↔
      (3158 ≤ px ∧ px ≤ 3161) := by
  have hr := retXC_exec n hcn hpcn hsz (by rw [hx]; decide)
  rw [hx] at hr
  have hm04 : (m.ram.get! 0x04).toNat = px % 16 := by
    rw [h04, hr.2.1]; simp only [UInt8.toNat_zero, Nat.add_zero]
    rw [hpx, UInt8.toNat_and]; change ((px % 256) % 256) &&& (2 ^ 4 - 1) = px % 16
    rw [Nat.and_two_pow_sub_one_eq_mod _ 4]; omega
  have hh := handleClimbing_window_exec m hcm hpcm
  rw [← NesMario.Endgame.Rooms11And12Cert.w11_handleClimbing_px_iff px]
  constructor
  · intro heq
    refine ⟨hcol, ?_, ?_⟩
    · by_cases h : px % 16 < 6
      · rw [ite_eq_left h] at heq; have h' := hh.2.1 (by rw [hm04]; exact h); rw [h'.1] at heq; cases heq
      · omega
    · by_cases h : px % 16 < 10
      · exact h
      · rw [ite_eq_right (by omega)] at heq; have h' := hh.2.2 (by rw [hm04]; omega); rw [h'.1] at heq; cases heq
  · rintro ⟨_, h6, h10⟩
    rw [ite_eq_right (by omega)]
    exact (hh.1 (by rw [hm04]; exact h6) (by rw [hm04]; exact h10)).1

end NesMario.Proofs.PlayerPhysicsTick

#print axioms NesMario.Proofs.PlayerPhysicsTick.autoControlPlayer_exec
#print axioms NesMario.Proofs.PlayerPhysicsTick.autoControlPlayer_right_bridge
#print axioms NesMario.Proofs.PlayerPhysicsTick.procSkid_exec
#print axioms NesMario.Proofs.PlayerPhysicsTick.moveHorizSpec_x24_eq
#print axioms NesMario.Proofs.PlayerPhysicsTick.moveObjectHorizontally_exec
#print axioms NesMario.Proofs.PlayerPhysicsTick.movePlayerHorizontally_exec
#print axioms NesMario.Proofs.PlayerPhysicsTick.retXC_exec
#print axioms NesMario.Proofs.PlayerPhysicsTick.handleClimbing_window_exec
#print axioms NesMario.Proofs.PlayerPhysicsTick.retXC_then_handleClimbing_iff
#print axioms NesMario.Proofs.PlayerPhysicsTick.w83_handleClimbing_cpuTick_iff
#print axioms NesMario.Proofs.PlayerPhysicsTick.w11_handleClimbing_cpuTick_iff
