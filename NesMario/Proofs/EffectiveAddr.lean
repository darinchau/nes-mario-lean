import NesMario.Static.RouteStoreCensus
import NesMario.Proofs.StackInv
import NesMario.Bounds.RouteOnePlayer
import NesMario.Proofs.CpuRegs

set_option Elab.async false

namespace NesMario.Proofs

open NesMario NesMario.Static NesMario.Bounds

/-! ## Arithmetic & Monadic Helpers -/

private theorem u16_lo_hi_toNat (a b : UInt8) :
    (a.toUInt16 ||| (b.toUInt16 <<< 8)).toNat = a.toNat + b.toNat * 256 := by
  have h1 : (a.toUInt16 ||| (b.toUInt16 <<< 8)) = a.toUInt16 + (b.toUInt16 <<< 8) := by
    apply UInt16.eq_of_toBitVec_eq
    have hdisj : a.toUInt16.toBitVec &&& (b.toUInt16 <<< 8).toBitVec = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, UInt16.toBitVec_shiftLeft,
        UInt8.toBitVec_toUInt16, BitVec.getLsbD_setWidth]
      by_cases h : i < 8
      · simp [h]
      · have h0 : a.toBitVec.getLsbD i = false := by
          rw [BitVec.getLsbD, UInt8.toNat_toBitVec]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        simp [h, h0]
    have hor := BitVec.add_eq_or_of_and_eq_zero _ _ hdisj
    simpa [UInt16.toBitVec_or, UInt16.toBitVec_add] using hor.symm
  rw [h1, UInt16.toNat_add, UInt16.toNat_shiftLeft]
  have ha := a.toNat_lt; have hb := b.toNat_lt
  change (a.toNat + (b.toNat <<< 8) % 65536) % 65536 = a.toNat + b.toNat * 256
  have hsh : b.toNat <<< 8 = b.toNat * 256 := Nat.shiftLeft_eq b.toNat 8
  omega

private theorem mAbsIdx_ta_math (lo hi idx : UInt8) :
    (let tr : UInt16 := lo.toUInt16 + idx.toUInt16
     let ta : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
     if tr &&& (0xFF00 : UInt16) != 0 then ta + 0x100 else ta) =
    (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + idx.toUInt16 := by
  dsimp only
  have hlo := lo.toNat_lt; have hhi := hi.toNat_lt; have hidx := idx.toNat_lt
  have htr : (lo.toUInt16 + idx.toUInt16).toNat = lo.toNat + idx.toNat := by
    rw [UInt16.toNat_add]; change (lo.toNat + idx.toNat) % 65536 = _; omega
  have hlow : ((lo.toUInt16 + idx.toUInt16) &&& 0xFF) = (lo + idx).toUInt16 := by
    apply UInt16.toNat.inj
    rw [UInt16.toNat_and, htr]
    change (lo.toNat + idx.toNat) &&& 255 = (lo.toNat + idx.toNat) % 256
    rw [Nat.and_two_pow_sub_one_eq_mod _ 8]
  rw [hlow]
  have hta_nat : ((lo + idx).toUInt16 ||| (hi.toUInt16 <<< 8)).toNat =
      (lo.toNat + idx.toNat) % 256 + hi.toNat * 256 := by
    rw [u16_lo_hi_toNat]; rfl
  have hrhs_nat : ((lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + idx.toUInt16).toNat =
      (lo.toNat + hi.toNat * 256 + idx.toNat) % 65536 := by
    rw [UInt16.toNat_add, u16_lo_hi_toNat]; rfl
  by_cases hc : lo.toNat + idx.toNat < 256
  · have hhi0 : ((lo.toUInt16 + idx.toUInt16) &&& (0xFF00 : UInt16)) = 0 := by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi'
      simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]
      have hmask : ∀ j : Nat, j < 8 → ((0xFF00 : UInt16).toBitVec).getLsbD j = false := by decide
      by_cases h8 : i < 8
      · rw [hmask i h8]; simp
      · have hzero : (lo.toUInt16 + idx.toUInt16).toBitVec.getLsbD i = false := by
          rw [BitVec.getLsbD, UInt16.toNat_toBitVec, htr]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show lo.toNat + idx.toNat < 2 ^ 8 by omega)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ i by omega)))
        rw [hzero]; simp
    simp only [hhi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    apply UInt16.toNat.inj; rw [hta_nat, hrhs_nat]; omega
  · have hhi1 : ((lo.toUInt16 + idx.toUInt16) &&& (0xFF00 : UInt16) != 0) = true := by
      have hne : ((lo.toUInt16 + idx.toUInt16) &&& (0xFF00 : UInt16)) ≠ 0 := by
        intro h0
        have hb := congrArg (fun x : UInt16 => x.toBitVec.getLsbD 8) h0
        simp only [UInt16.toBitVec_and, BitVec.getLsbD_and] at hb
        have h1 : (0xFF00 : UInt16).toBitVec.getLsbD 8 = true := by decide
        have h2 : (lo.toUInt16 + idx.toUInt16).toBitVec.getLsbD 8 = true := by
          rw [BitVec.getLsbD, UInt16.toNat_toBitVec, htr]
          have : (lo.toNat + idx.toNat) / 256 = 1 := by omega
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, this]
        rw [h1, h2] at hb; cases hb
      exact bne_iff_ne.mpr hne
    simp only [hhi1, ↓reduceIte]
    apply UInt16.toNat.inj; rw [UInt16.toNat_add, hta_nat, hrhs_nat]
    change ((lo.toNat + idx.toNat) % 256 + hi.toNat * 256 + 256) % 65536 = _
    omega

private theorem u8_toUInt16_lt_2000 (x : UInt8) : x.toUInt16 < 0x2000 := by
  have := x.toNat_lt
  exact UInt16.lt_iff_toNat_lt.mpr (by rw [UInt8.toNat_toUInt16]; change x.toNat < 8192; omega)

private theorem u8_toUInt16_and_7FF (x : UInt8) : (x.toUInt16 &&& 0x7FF).toNat = x.toNat := by
  have hx := x.toNat_lt
  rw [UInt16.toNat_and, UInt8.toNat_toUInt16]
  change (x.toNat &&& (2 ^ 11 - 1)) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod _ 11]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u8_toNat_toUInt16_eq (x : UInt8) : x.toNat.toUInt16 = x.toUInt16 := by
  apply UInt16.toNat.inj
  simp [UInt8.toNat_toUInt16]

private theorem pc_succ_rom {pc : UInt16} (hpc : pc ≥ 0x8000) (h2 : pc.toNat + 2 < 0x10000) :
    pc + 1 ≥ 0x8000 := by
  have hp : 32768 ≤ pc.toNat := UInt16.le_iff_toNat_le.mp hpc
  rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]
  change 32768 ≤ (pc.toNat + 1) % 65536
  omega

private theorem pc_succ2_rom {pc : UInt16} (hpc : pc ≥ 0x8000) (h3 : pc.toNat + 3 < 0x10000) :
    pc + 1 + 1 ≥ 0x8000 := by
  have hp : 32768 ≤ pc.toNat := UInt16.le_iff_toNat_le.mp hpc
  rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add, UInt16.toNat_add]
  change 32768 ≤ ((pc.toNat + 1) % 65536 + 1) % 65536
  omega

private theorem setRm_run_ta (s : Nes) (v : UInt8) : ((setRm v).run s).2.ta = s.ta := rfl
private theorem setRm_run_ram (s : Nes) (v : UInt8) : ((setRm v).run s).2.ram = s.ram := rfl
private theorem setTa_run_ta (s : Nes) (a : UInt16) : ((setTa a).run s).2.ta = a := rfl
private theorem setA_run_ram (s : Nes) (v : UInt8) : ((setA v).run s).2.ram = s.ram := rfl
private theorem modP_run_ram (s : Nes) (f : UInt8 → UInt8) : ((modP f).run s).2.ram = s.ram := rfl
private theorem pullS_run_ram (s : Nes) : (pullS.run s).2.ram = s.ram := rfl
private theorem fault_run_ram (s : Nes) (msg : String) : ((fault msg).run s).2.ram = s.ram := rfl
private theorem modify_pc_ram (s : Nes) (v : UInt16) :
    ((modify fun n => { n with pc := v } : M Unit).run s).2.ram = s.ram := rfl
private theorem rd_run_ta (s : Nes) (a : UInt16) : ((rd a).run s).2.ta = s.ta := by
  simp [rd, StateT.run_modifyGet, busRead_ta]
private theorem rdM_run_ta (s : Nes) (a : UInt16) : ((rdM a).run s).2.ta = s.ta := by
  simp [rdM, StateT.run_bind, setRm_run_ta, rd_run_ta]

private theorem tail_getTa_rdM_ta (s : Nes) :
    ((do let a ← getTa; rdM a : M Unit).run s).2.ta = s.ta := by
  dsimp [getTa, rdM, rd, setRm]
  simp only [StateT.run_modifyGet]
  exact busRead_ta s s.ta

/-! ## Part A: Symbolic Effective-Address (`ta`) Lemmas -/

private theorem mAbsIdx_step_ta (s : Nes) (i : UInt8) (fix : Bool) :
    ((mAbsIdx i fix).run s).2.ta =
      let lo := (fetch.run s).1
      let s1 := (fetch.run s).2
      let tr := lo.toUInt16 + i.toUInt16
      let hi := (fetch.run s1).1
      let ta := (tr &&& (255 : UInt16)) ||| (hi.toUInt16 <<< 8)
      if (tr &&& (65280 : UInt16) != 0) = true then ta + 256 else ta := by
  dsimp [mAbsIdx]
  split
  · rw [StateT.run_bind, bindId]
    cases fix
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pureId, setTa_run_ta]
    · simp only [↓reduceIte, rdM_run_ta, setTa_run_ta]
  · exact setTa_run_ta _ _

private theorem mAbsIdx_ta_gen (s : Nes) (i : UInt8) (fix : Bool)
    (hprg : s.prg = smbPrg) (hpc0 : s.pc ≥ 0x8000) (hpc1 : s.pc + 1 ≥ 0x8000) :
    ((mAbsIdx i fix).run s).2.ta = romWordAt s.pc + i.toUInt16 := by
  rw [mAbsIdx_step_ta]
  have hlo : (fetch.run s).1 = romByteAt s.pc := fetch_eq_romByteAt s hpc0 hprg
  have h1pc : (fetch.run s).2.pc = s.pc + 1 := fetch_run_pc s
  have h1prg : (fetch.run s).2.prg = smbPrg := by rw [fetch_run_prg, hprg]
  have hhi : (fetch.run (fetch.run s).2).1 = romByteAt (s.pc + 1) := by
    rw [fetch_eq_romByteAt _ (by rw [h1pc]; exact hpc1) h1prg, h1pc]
  dsimp only
  rw [hlo, hhi]
  exact mAbsIdx_ta_math (romByteAt s.pc) (romByteAt (s.pc + 1)) i

private theorem mIy_step_ta (s : Nes) (fix : Bool) :
    ((mIy fix).run s).2.ta =
      let p := (fetch.run s).1
      let s1 := (fetch.run s).2
      let lo := ((rd p.toUInt16).run s1).1
      let s2 := ((rd p.toUInt16).run s1).2
      let tr := lo.toUInt16 + s2.y.toUInt16
      let hi := ((rd (p + 1).toUInt16).run s2).1
      let ta := (tr &&& (255 : UInt16)) ||| (hi.toUInt16 <<< 8)
      if (tr &&& (65280 : UInt16) != 0) = true then ta + 256 else ta := by
  dsimp [mIy]
  split
  · rw [StateT.run_bind, bindId]
    cases fix
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pureId, setTa_run_ta]
    · simp only [↓reduceIte, rdM_run_ta, setTa_run_ta]
  · exact setTa_run_ta _ _

private theorem mIy_ta_gen (s : Nes) (fix : Bool)
    (hprg : s.prg = smbPrg) (_hsz : s.ram.size = 2048) (hpc0 : s.pc ≥ 0x8000) :
    ((mIy fix).run s).2.ta =
      ((s.ram.get! (romByteAt s.pc).toNat).toUInt16 |||
       ((s.ram.get! (romByteAt s.pc + 1).toNat).toUInt16 <<< 8)) + s.y.toUInt16 := by
  rw [mIy_step_ta]
  have hp : (fetch.run s).1 = romByteAt s.pc := fetch_eq_romByteAt s hpc0 hprg
  have h1ram : (fetch.run s).2.ram = s.ram := fetch_run_ram s
  have h1y : (fetch.run s).2.y = s.y := fetch_run_y s
  have hlo : (rd (fetch.run s).1.toUInt16 |>.run (fetch.run s).2).1 = s.ram.get! (romByteAt s.pc).toNat := by
    rw [rd_ram_val _ _ (u8_toUInt16_lt_2000 _), h1ram, hp, u8_toUInt16_and_7FF]
  have h2ram : ((rd (fetch.run s).1.toUInt16).run (fetch.run s).2).2.ram = s.ram := by
    rw [rd_run_ram, h1ram]
  have h2y : ((rd (fetch.run s).1.toUInt16).run (fetch.run s).2).2.y = s.y := by
    rw [rd_run_y, h1y]
  have hhi : ((rd ((fetch.run s).1 + 1).toUInt16).run ((rd (fetch.run s).1.toUInt16).run (fetch.run s).2).2).1 =
      s.ram.get! (romByteAt s.pc + 1).toNat := by
    rw [rd_ram_val _ _ (u8_toUInt16_lt_2000 _), h2ram, hp, u8_toUInt16_and_7FF]
  dsimp only
  rw [h2y, hlo, hhi]
  exact mAbsIdx_ta_math (s.ram.get! (romByteAt s.pc).toNat)
    (s.ram.get! (romByteAt s.pc + 1).toNat) s.y

private theorem mZi_ta_gen (s : Nes) (i : UInt8)
    (hprg : s.prg = smbPrg) (hpc0 : s.pc ≥ 0x8000) :
    ((mZi i).run s).2.ta = (romByteAt s.pc + i).toUInt16 := by
  dsimp [mZi]
  rw [setTa_run_ta, fetch_eq_romByteAt s hpc0 hprg]

theorem postFetch_addr_zpw_ta (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hend : n.pc.toNat + (modeLength .zpw).toNat < 0x10000) :
    ((addr .zpw).run (fetch.run n).2).2.ta = (romByteAt (n.pc + 1)).toUInt16 := by
  have hpc1 : n.pc + 1 ≥ 0x8000 := pc_succ_rom hpc (by simpa [modeLength] using hend)
  simpa [fetch_run_pc] using addr_zpw_ta (fetch.run n).2 (by rw [fetch_run_prg, hprg]) (by rw [fetch_run_pc]; exact hpc1)

theorem postFetch_addr_zpr_ta (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hend : n.pc.toNat + (modeLength .zpr).toNat < 0x10000) :
    ((addr .zpr).run (fetch.run n).2).2.ta = (romByteAt (n.pc + 1)).toUInt16 := by
  have h0 := postFetch_addr_zpw_ta n hprg hpc (by simpa [modeLength] using hend)
  have hbind : addr .zpr = (addr .zpw >>= fun _ => do let a ← getTa; rdM a) := rfl
  rw [hbind, StateT.run_bind]
  change ((do let a ← getTa; rdM a).run ((addr .zpw).run (fetch.run n).2).2).2.ta = _
  rw [tail_getTa_rdM_ta]
  exact h0

theorem postFetch_addr_zxw_ta (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hend : n.pc.toNat + (modeLength .zxw).toNat < 0x10000) :
    ((addr .zxw).run (fetch.run n).2).2.ta = (romByteAt (n.pc + 1) + n.x).toUInt16 := by
  have hpc1 : n.pc + 1 ≥ 0x8000 := pc_succ_rom hpc (by simpa [modeLength] using hend)
  have hbind : addr .zxw = (do let s ← get; mZi s.x) := rfl
  rw [hbind, StateT.run_bind, bindId, StateT.run_get, pureId, fetch_run_x]
  simpa [fetch_run_pc] using mZi_ta_gen (fetch.run n).2 n.x (by rw [fetch_run_prg, hprg]) (by rw [fetch_run_pc]; exact hpc1)

theorem postFetch_addr_zxr_ta (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hend : n.pc.toNat + (modeLength .zxr).toNat < 0x10000) :
    ((addr .zxr).run (fetch.run n).2).2.ta = (romByteAt (n.pc + 1) + n.x).toUInt16 := by
  have h0 := postFetch_addr_zxw_ta n hprg hpc (by simpa [modeLength] using hend)
  have hbind : addr .zxr = (addr .zxw >>= fun _ => do let a ← getTa; rdM a) := rfl
  rw [hbind, StateT.run_bind]
  change ((do let a ← getTa; rdM a).run ((addr .zxw).run (fetch.run n).2).2).2.ta = _
  rw [tail_getTa_rdM_ta]
  exact h0

theorem postFetch_addr_zyw_ta (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hend : n.pc.toNat + (modeLength .zyw).toNat < 0x10000) :
    ((addr .zyw).run (fetch.run n).2).2.ta = (romByteAt (n.pc + 1) + n.y).toUInt16 := by
  have hpc1 : n.pc + 1 ≥ 0x8000 := pc_succ_rom hpc (by simpa [modeLength] using hend)
  have hbind : addr .zyw = (do let s ← get; mZi s.y) := rfl
  rw [hbind, StateT.run_bind, bindId, StateT.run_get, pureId, fetch_run_y]
  simpa [fetch_run_pc] using mZi_ta_gen (fetch.run n).2 n.y (by rw [fetch_run_prg, hprg]) (by rw [fetch_run_pc]; exact hpc1)

theorem postFetch_addr_zyr_ta (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hend : n.pc.toNat + (modeLength .zyr).toNat < 0x10000) :
    ((addr .zyr).run (fetch.run n).2).2.ta = (romByteAt (n.pc + 1) + n.y).toUInt16 := by
  have h0 := postFetch_addr_zyw_ta n hprg hpc (by simpa [modeLength] using hend)
  have hbind : addr .zyr = (addr .zyw >>= fun _ => do let a ← getTa; rdM a) := rfl
  rw [hbind, StateT.run_bind]
  change ((do let a ← getTa; rdM a).run ((addr .zyw).run (fetch.run n).2).2).2.ta = _
  rw [tail_getTa_rdM_ta]
  exact h0

theorem postFetch_addr_abw_ta (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hend : n.pc.toNat + (modeLength .abw).toNat < 0x10000) :
    ((addr .abw).run (fetch.run n).2).2.ta = romWordAt (n.pc + 1) := by
  have hpc1 : n.pc + 1 ≥ 0x8000 := pc_succ_rom hpc (by simp [modeLength] at hend; omega)
  have hpc2 : n.pc + 1 + 1 ≥ 0x8000 := pc_succ2_rom hpc (by simp [modeLength] at hend; omega)
  simpa [fetch_run_pc] using
    addr_abw_ta_rom (fetch.run n).2 (by rw [fetch_run_prg, hprg]) (by rw [fetch_run_pc]; exact hpc1)
      (by rw [fetch_run_pc]; exact hpc2)

theorem postFetch_addr_abr_ta (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hend : n.pc.toNat + (modeLength .abr).toNat < 0x10000) :
    ((addr .abr).run (fetch.run n).2).2.ta = romWordAt (n.pc + 1) := by
  have hpc1 : n.pc + 1 ≥ 0x8000 := pc_succ_rom hpc (by simp [modeLength] at hend; omega)
  have hpc2 : n.pc + 1 + 1 ≥ 0x8000 := pc_succ2_rom hpc (by simp [modeLength] at hend; omega)
  simpa [fetch_run_pc] using
    addr_abr_ta_rom (fetch.run n).2 (by rw [fetch_run_prg, hprg]) (by rw [fetch_run_pc]; exact hpc1)
      (by rw [fetch_run_pc]; exact hpc2)

theorem postFetch_addr_absX_ta (n : Nes) (md : Mode)
    (hmd : md = .axw ∨ md = .axr ∨ md = .axm)
    (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hend : n.pc.toNat + (modeLength md).toNat < 0x10000) :
    ((addr md).run (fetch.run n).2).2.ta = romWordAt (n.pc + 1) + n.x.toUInt16 := by
  have h3 : n.pc.toNat + 3 < 0x10000 := by
    rcases hmd with rfl | rfl | rfl <;> simpa [modeLength] using hend
  have hpc1 : n.pc + 1 ≥ 0x8000 := pc_succ_rom hpc (by omega)
  have hpc2 : n.pc + 1 + 1 ≥ 0x8000 := pc_succ2_rom hpc h3
  rcases hmd with rfl | rfl | rfl
  · have hbind : addr .axw = (do let s ← get; mAbsIdx s.x false) := rfl
    rw [hbind, StateT.run_bind, bindId, StateT.run_get, pureId, fetch_run_x]
    simpa [fetch_run_pc] using mAbsIdx_ta_gen (fetch.run n).2 n.x false (by rw [fetch_run_prg, hprg])
      (by rw [fetch_run_pc]; exact hpc1) (by rw [fetch_run_pc]; exact hpc2)
  · have hbind : addr .axr = (do let s ← get; mAbsIdx s.x true) := rfl
    rw [hbind, StateT.run_bind, bindId, StateT.run_get, pureId, fetch_run_x]
    simpa [fetch_run_pc] using mAbsIdx_ta_gen (fetch.run n).2 n.x true (by rw [fetch_run_prg, hprg])
      (by rw [fetch_run_pc]; exact hpc1) (by rw [fetch_run_pc]; exact hpc2)
  · have hbind : addr .axm = (addr .axw >>= fun _ => do let a ← getTa; rdM a) := rfl
    rw [hbind, StateT.run_bind]
    change ((do let a ← getTa; rdM a).run ((addr .axw).run (fetch.run n).2).2).2.ta = _
    rw [tail_getTa_rdM_ta]
    have haxw : addr .axw = (do let s ← get; mAbsIdx s.x false) := rfl
    rw [haxw, StateT.run_bind, bindId, StateT.run_get, pureId, fetch_run_x]
    simpa [fetch_run_pc] using mAbsIdx_ta_gen (fetch.run n).2 n.x false (by rw [fetch_run_prg, hprg])
      (by rw [fetch_run_pc]; exact hpc1) (by rw [fetch_run_pc]; exact hpc2)

theorem postFetch_addr_absY_ta (n : Nes) (md : Mode)
    (hmd : md = .ayw ∨ md = .ayr ∨ md = .aym)
    (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hend : n.pc.toNat + (modeLength md).toNat < 0x10000) :
    ((addr md).run (fetch.run n).2).2.ta = romWordAt (n.pc + 1) + n.y.toUInt16 := by
  have h3 : n.pc.toNat + 3 < 0x10000 := by
    rcases hmd with rfl | rfl | rfl <;> simpa [modeLength] using hend
  have hpc1 : n.pc + 1 ≥ 0x8000 := pc_succ_rom hpc (by omega)
  have hpc2 : n.pc + 1 + 1 ≥ 0x8000 := pc_succ2_rom hpc h3
  rcases hmd with rfl | rfl | rfl
  · have hbind : addr .ayw = (do let s ← get; mAbsIdx s.y false) := rfl
    rw [hbind, StateT.run_bind, bindId, StateT.run_get, pureId, fetch_run_y]
    simpa [fetch_run_pc] using mAbsIdx_ta_gen (fetch.run n).2 n.y false (by rw [fetch_run_prg, hprg])
      (by rw [fetch_run_pc]; exact hpc1) (by rw [fetch_run_pc]; exact hpc2)
  · have hbind : addr .ayr = (do let s ← get; mAbsIdx s.y true) := rfl
    rw [hbind, StateT.run_bind, bindId, StateT.run_get, pureId, fetch_run_y]
    simpa [fetch_run_pc] using mAbsIdx_ta_gen (fetch.run n).2 n.y true (by rw [fetch_run_prg, hprg])
      (by rw [fetch_run_pc]; exact hpc1) (by rw [fetch_run_pc]; exact hpc2)
  · have hbind : addr .aym = (addr .ayw >>= fun _ => do let a ← getTa; rdM a) := rfl
    rw [hbind, StateT.run_bind]
    change ((do let a ← getTa; rdM a).run ((addr .ayw).run (fetch.run n).2).2).2.ta = _
    rw [tail_getTa_rdM_ta]
    have hayw : addr .ayw = (do let s ← get; mAbsIdx s.y false) := rfl
    rw [hayw, StateT.run_bind, bindId, StateT.run_get, pureId, fetch_run_y]
    simpa [fetch_run_pc] using mAbsIdx_ta_gen (fetch.run n).2 n.y false (by rw [fetch_run_prg, hprg])
      (by rw [fetch_run_pc]; exact hpc1) (by rw [fetch_run_pc]; exact hpc2)

theorem postFetch_addr_iy_ta (n : Nes) (md : Mode)
    (hmd : md = .iyw ∨ md = .iyr ∨ md = .iym)
    (hprg : n.prg = smbPrg) (hsz : n.ram.size = 2048) (hpc : n.pc ≥ 0x8000)
    (hend : n.pc.toNat + (modeLength md).toNat < 0x10000) :
    ((addr md).run (fetch.run n).2).2.ta =
      ((n.ram.get! (romByteAt (n.pc + 1)).toNat).toUInt16 |||
       ((n.ram.get! (romByteAt (n.pc + 1) + 1).toNat).toUInt16 <<< 8)) + n.y.toUInt16 := by
  have h2 : n.pc.toNat + 2 < 0x10000 := by
    rcases hmd with rfl | rfl | rfl <;> simpa [modeLength] using hend
  have hpc1 : n.pc + 1 ≥ 0x8000 := pc_succ_rom hpc h2
  rcases hmd with rfl | rfl | rfl
  · simpa [addr, fetch_run_pc, fetch_run_ram, fetch_run_y] using
      mIy_ta_gen (fetch.run n).2 false (by rw [fetch_run_prg, hprg]) (by rw [fetch_run_ram]; exact hsz)
        (by rw [fetch_run_pc]; exact hpc1)
  · simpa [addr, fetch_run_pc, fetch_run_ram, fetch_run_y] using
      mIy_ta_gen (fetch.run n).2 true (by rw [fetch_run_prg, hprg]) (by rw [fetch_run_ram]; exact hsz)
        (by rw [fetch_run_pc]; exact hpc1)
  · have hbind : addr .iym = (mIy false >>= fun _ => do let a ← getTa; rdM a) := rfl
    rw [hbind, StateT.run_bind]
    change ((do let a ← getTa; rdM a).run ((mIy false).run (fetch.run n).2).2).2.ta = _
    rw [tail_getTa_rdM_ta]
    simpa [fetch_run_pc, fetch_run_ram, fetch_run_y] using
      mIy_ta_gen (fetch.run n).2 false (by rw [fetch_run_prg, hprg]) (by rw [fetch_run_ram]; exact hsz)
        (by rw [fetch_run_pc]; exact hpc1)

/-! ## Part B: Watched-Byte Preservation Outside `routeStoreSites` -/

theorem opTable_writesMem_modes :
    (List.range 256).all (fun i =>
      let p := opTable[i]!
      if OfficialMn p.1 && writesMemMn p.1 then
        p.2 == .zpw || p.2 == .zpr || p.2 == .zxw || p.2 == .zxr || p.2 == .zyw ||
        p.2 == .abw || p.2 == .abr || p.2 == .axw || p.2 == .axm ||
        p.2 == .ayw || p.2 == .iyw || p.2 == .ixw
      else true) = true := by
  native_decide

theorem opTable_official_partition :
    (List.range 256).all (fun i =>
      let mn := opTable[i]!.1
      if OfficialMn mn then
        RoutePureMn mn || RouteStoreMn mn || RouteRmwMn mn ||
        mn == .PHA || mn == .PHP || mn == .PLA || mn == .PLP ||
        mn == .JMP || mn == .JSR || mn == .RTS || mn == .RTI || mn == .BRK ||
        BranchMn mn
      else true) = true := by
  native_decide

private theorem watchedAddr_lt_1884_false (a : UInt16) (ha : a.toNat < 1884) :
    watchedAddr a = false := by
  have hand : (a &&& (0x7FF : UInt16)).toNat ≤ a.toNat := by
    rw [UInt16.toNat_and]; exact Nat.and_le_left
  have h0 : (a &&& 0x7FF == 1884) = false := Bool.eq_false_iff.mpr fun h => by
    have : (a &&& 0x7FF).toNat = 1884 := congrArg UInt16.toNat (beq_iff_eq.mp h)
    omega
  have h1 : (a &&& 0x7FF == 1887) = false := Bool.eq_false_iff.mpr fun h => by
    have : (a &&& 0x7FF).toNat = 1887 := congrArg UInt16.toNat (beq_iff_eq.mp h)
    omega
  have h2 : (a &&& 0x7FF == 1888) = false := Bool.eq_false_iff.mpr fun h => by
    have : (a &&& 0x7FF).toNat = 1888 := congrArg UInt16.toNat (beq_iff_eq.mp h)
    omega
  have h3 : (a &&& 0x7FF == 1914) = false := Bool.eq_false_iff.mpr fun h => by
    have : (a &&& 0x7FF).toNat = 1914 := congrArg UInt16.toNat (beq_iff_eq.mp h)
    omega
  dsimp only [watchedAddr]
  rw [h0, h1, h2, h3]
  simp

private theorem static_writesMem_mode_cases (n : Nes) (h : StackInv n)
    (hw : writesMemMn (staticMn n.pc) = true) :
    staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr ∨ staticMode n.pc = .zxw ∨
    staticMode n.pc = .zxr ∨ staticMode n.pc = .zyw ∨ staticMode n.pc = .abw ∨
    staticMode n.pc = .abr ∨ staticMode n.pc = .axw ∨ staticMode n.pc = .axm ∨
    staticMode n.pc = .ayw ∨ staticMode n.pc = .iyw ∨ staticMode n.pc = .ixw := by
  have hoff : OfficialMn (staticMn n.pc) = true := by
    have ho := stackInv_official n h
    rwa [fetch_eq_romByteAt n (stackInv_pc_rom n h) h.1] at ho
  have hi := List.all_eq_true.mp opTable_writesMem_modes (romByteAt n.pc).toNat
    (List.mem_range.mpr (romByteAt n.pc).toNat_lt)
  have hcond : (OfficialMn (staticMn n.pc) && writesMemMn (staticMn n.pc)) = true := by
    simp [hoff, hw]
  dsimp only [staticMn, staticMode] at *
  simp only [hcond, ↓reduceIte] at hi
  cases hm : opTable[(romByteAt n.pc).toNat]!.2 with
  | zpw => left; rfl
  | zpr => right; left; rfl
  | zxw => right; right; left; rfl
  | zxr => right; right; right; left; rfl
  | zyw => right; right; right; right; left; rfl
  | abw => right; right; right; right; right; left; rfl
  | abr => right; right; right; right; right; right; left; rfl
  | axw => right; right; right; right; right; right; right; left; rfl
  | axm => right; right; right; right; right; right; right; right; left; rfl
  | ayw => right; right; right; right; right; right; right; right; right; left; rfl
  | iyw => right; right; right; right; right; right; right; right; right; right; left; rfl
  | ixw => right; right; right; right; right; right; right; right; right; right; right; rfl
  | _ => rw [hm] at hi; exact absurd hi (by decide)

theorem mayHitWatched_of_watchedAddr (n : Nes) (h : StackInv n)
    (hw : writesMemMn (staticMn n.pc) = true)
    (hwat : watchedAddr (((addr (staticMode n.pc)).run (fetch.run n).2).2.ta) = true) :
    mayHitWatched n.pc = true := by
  have hprg := h.1
  have hpc := stackInv_pc_rom n h
  have hend := stackInv_pc_end_lt n h
  rcases static_writesMem_mode_cases n h hw with
    hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
  · have hta := postFetch_addr_zpw_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta] at hwat
    have hlt : (romByteAt (n.pc + 1)).toUInt16.toNat < 1884 := by
      have := (romByteAt (n.pc + 1)).toNat_lt; rw [UInt8.toNat_toUInt16]; omega
    exact absurd hwat (by rw [watchedAddr_lt_1884_false _ hlt]; decide)
  · have hta := postFetch_addr_zpr_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta] at hwat
    have hlt : (romByteAt (n.pc + 1)).toUInt16.toNat < 1884 := by
      have := (romByteAt (n.pc + 1)).toNat_lt; rw [UInt8.toNat_toUInt16]; omega
    exact absurd hwat (by rw [watchedAddr_lt_1884_false _ hlt]; decide)
  · have hta := postFetch_addr_zxw_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta] at hwat
    have hlt : (romByteAt (n.pc + 1) + n.x).toUInt16.toNat < 1884 := by
      have := (romByteAt (n.pc + 1) + n.x).toNat_lt; rw [UInt8.toNat_toUInt16]; omega
    exact absurd hwat (by rw [watchedAddr_lt_1884_false _ hlt]; decide)
  · have hta := postFetch_addr_zxr_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta] at hwat
    have hlt : (romByteAt (n.pc + 1) + n.x).toUInt16.toNat < 1884 := by
      have := (romByteAt (n.pc + 1) + n.x).toNat_lt; rw [UInt8.toNat_toUInt16]; omega
    exact absurd hwat (by rw [watchedAddr_lt_1884_false _ hlt]; decide)
  · have hta := postFetch_addr_zyw_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta] at hwat
    have hlt : (romByteAt (n.pc + 1) + n.y).toUInt16.toNat < 1884 := by
      have := (romByteAt (n.pc + 1) + n.y).toNat_lt; rw [UInt8.toNat_toUInt16]; omega
    exact absurd hwat (by rw [watchedAddr_lt_1884_false _ hlt]; decide)
  · have hta := postFetch_addr_abw_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta] at hwat
    dsimp [mayHitWatched]; rw [hm]; exact hwat
  · have hta := postFetch_addr_abr_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta] at hwat
    dsimp [mayHitWatched]; rw [hm]; exact hwat
  · have hta := postFetch_addr_absX_ta n .axw (Or.inl rfl) hprg hpc (by simpa [hm] using hend)
    rw [hm, hta] at hwat
    dsimp [mayHitWatched]; rw [hm]
    exact List.any_eq_true.mpr ⟨n.x.toNat, List.mem_range.mpr n.x.toNat_lt,
      by show watchedAddr (romWordAt (n.pc + 1) + n.x.toNat.toUInt16) = true; rw [u8_toNat_toUInt16_eq]; exact hwat⟩
  · have hta := postFetch_addr_absX_ta n .axm (Or.inr (Or.inr rfl)) hprg hpc (by simpa [hm] using hend)
    rw [hm, hta] at hwat
    dsimp [mayHitWatched]; rw [hm]
    exact List.any_eq_true.mpr ⟨n.x.toNat, List.mem_range.mpr n.x.toNat_lt,
      by show watchedAddr (romWordAt (n.pc + 1) + n.x.toNat.toUInt16) = true; rw [u8_toNat_toUInt16_eq]; exact hwat⟩
  · have hta := postFetch_addr_absY_ta n .ayw (Or.inl rfl) hprg hpc (by simpa [hm] using hend)
    rw [hm, hta] at hwat
    dsimp [mayHitWatched]; rw [hm]
    exact List.any_eq_true.mpr ⟨n.y.toNat, List.mem_range.mpr n.y.toNat_lt,
      by show watchedAddr (romWordAt (n.pc + 1) + n.y.toNat.toUInt16) = true; rw [u8_toNat_toUInt16_eq]; exact hwat⟩
  · dsimp [mayHitWatched]; rw [hm]
  · dsimp [mayHitWatched]; rw [hm]

theorem mem_routeStoreSites_of_watchedAddr (n : Nes) (h : StackInv n)
    (hw : writesMemMn (staticMn n.pc) = true)
    (hwat : watchedAddr (((addr (staticMode n.pc)).run (fetch.run n).2).2.ta) = true) :
    n.pc ∈ routeStoreSites :=
  route_store_census n.pc (stackInv_pc_mem_cfgNodes n h) hw
    (mayHitWatched_of_watchedAddr n h hw hwat)

theorem ta_not_watched_of_not_routeStoreSite (n : Nes) (h : StackInv n)
    (hw : writesMemMn (staticMn n.pc) = true) (hnot : n.pc ∉ routeStoreSites) :
    watchedAddr (((addr (staticMode n.pc)).run (fetch.run n).2).2.ta) = false :=
  Bool.eq_false_iff.mpr fun hwat => hnot (mem_routeStoreSites_of_watchedAddr n h hw hwat)

theorem routeAddressSafe_of_watchedAddr_false (a : UInt16) (hf : watchedAddr a = false) :
    Bounds.RouteAddressSafe a := by
  intro ⟨hlt, hdisj⟩
  have ha : decide (a < 8192) = true := decide_eq_true hlt
  rcases hdisj with h1 | h2 | h3
  · have hb : (a &&& 2047 == 1884) = true := beq_iff_eq.mpr (UInt16.toNat.inj h1)
    simp [watchedAddr, ha, hb] at hf
  · have hb : (a &&& 2047 == 1887) = true := beq_iff_eq.mpr (UInt16.toNat.inj h2)
    simp [watchedAddr, ha, hb] at hf
  · have hb : (a &&& 2047 == 1888) = true := beq_iff_eq.mpr (UInt16.toNat.inj h3)
    simp [watchedAddr, ha, hb] at hf

theorem nonRouteStoreAddr_of_not_routeStoreSite (n : Nes) (h : StackInv n)
    (hw : writesMemMn (staticMn n.pc) = true) (hnot : n.pc ∉ routeStoreSites) :
    Bounds.NonRouteStoreAddr ((addr (staticMode n.pc)).run (fetch.run n).2).2 :=
  routeAddressSafe_of_watchedAddr_false _
    (ta_not_watched_of_not_routeStoreSite n h hw hnot)

/-- Two RAM arrays agree on size (`2048`) and on all four watched route/player bytes
    (`$075C`, `$075F`, `$0760`, `$077A`). -/
def WatchedEq (r1 r2 : ByteArray) : Prop :=
  r1.size = 2048 ∧ r2.size = 2048 ∧
    r2.get! 0x75C = r1.get! 0x75C ∧
    r2.get! 0x75F = r1.get! 0x75F ∧
    r2.get! 0x760 = r1.get! 0x760 ∧
    r2.get! 0x77A = r1.get! 0x77A

private theorem watchedEq_of_eq {r1 r2 : ByteArray} (h1 : r1.size = 2048) (heq : r2 = r1) :
    WatchedEq r1 r2 := by
  subst heq; exact ⟨h1, h1, rfl, rfl, rfl, rfl⟩

private theorem watchedEq_trans {r1 r2 r3 : ByteArray} (h12 : WatchedEq r1 r2) (h23 : WatchedEq r2 r3) :
    WatchedEq r1 r3 :=
  ⟨h12.1, h23.2.1,
   h23.2.2.1.trans h12.2.2.1,
   h23.2.2.2.1.trans h12.2.2.2.1,
   h23.2.2.2.2.1.trans h12.2.2.2.2.1,
   h23.2.2.2.2.2.trans h12.2.2.2.2.2⟩

private theorem watchedAddr_false_ne_indices (a : UInt16) (ha : a < 0x2000) (hf : watchedAddr a = false) :
    (a &&& 0x7FF).toNat < 2048 ∧
    (a &&& 0x7FF).toNat ≠ 0x75C ∧ (a &&& 0x7FF).toNat ≠ 0x75F ∧
    (a &&& 0x7FF).toNat ≠ 0x760 ∧ (a &&& 0x7FF).toNat ≠ 0x77A := by
  have hlt : (a &&& 0x7FF).toNat < 2048 := by
    rw [UInt16.toNat_and]
    change (a.toNat &&& (2 ^ 11 - 1)) < 2048
    rw [Nat.and_two_pow_sub_one_eq_mod _ 11]
    exact Nat.mod_lt _ (by omega)
  have hdec : decide (a < 8192) = true := decide_eq_true ha
  simp only [watchedAddr, hdec, Bool.true_and, Bool.or_eq_false_iff] at hf
  refine ⟨hlt, ?_, ?_, ?_, ?_⟩
  · intro heq; have : (a &&& 2047 == 1884) = true := beq_iff_eq.mpr (UInt16.toNat.inj heq); rw [this] at hf; simp at hf
  · intro heq; have : (a &&& 2047 == 1887) = true := beq_iff_eq.mpr (UInt16.toNat.inj heq); rw [this] at hf; simp at hf
  · intro heq; have : (a &&& 2047 == 1888) = true := beq_iff_eq.mpr (UInt16.toNat.inj heq); rw [this] at hf; simp at hf
  · intro heq; have : (a &&& 2047 == 1914) = true := beq_iff_eq.mpr (UInt16.toNat.inj heq); rw [this] at hf; simp at hf

private theorem set!_watchedEq (ram : ByteArray) (hsz : ram.size = 2048) (a : UInt16)
    (v : UInt8) (ha : a < 0x2000) (hf : watchedAddr a = false) :
    WatchedEq ram (ram.set! (a &&& 0x7FF).toNat v) := by
  obtain ⟨hi, h0, h1, h2, h3⟩ := watchedAddr_false_ne_indices a ha hf
  have hsz' : (ram.set! (a &&& 0x7FF).toNat v).size = 2048 := by rw [ByteArray.size_set!, hsz]
  have g! : ∀ j : Nat, j < 2048 → (a &&& 0x7FF).toNat ≠ j →
      (ram.set! (a &&& 0x7FF).toNat v).get! j = ram.get! j := fun j hj hne => by
    have hj_sz : j < ram.size := by rw [hsz]; exact hj
    have hj' : j < (ram.set! (a &&& 0x7FF).toNat v).size := by rw [hsz']; exact hj
    change (ram.set! (a &&& 0x7FF).toNat v).data[j]! = ram.data[j]!
    rw [getElem!_pos (ram.set! (a &&& 0x7FF).toNat v).data j hj',
        getElem!_pos ram.data j (by exact hj_sz)]
    exact ByteArray.getElem_set!_ne ram (a &&& 0x7FF).toNat j v hne hj_sz
  exact ⟨hsz, hsz', g! 0x75C (by omega) h0, g! 0x75F (by omega) h1,
    g! 0x760 (by omega) h2, g! 0x77A (by omega) h3⟩

private theorem rawWrite_watchedEq (s : Nes) (hsz : s.ram.size = 2048) (a : UInt16) (v : UInt8)
    (hf : watchedAddr a = false) : WatchedEq s.ram (rawWrite s a v).ram := by
  rw [rawWrite_ram]
  split
  · exact set!_watchedEq s.ram hsz a v ‹_› hf
  · exact watchedEq_of_eq hsz rfl

private theorem stackSlot_lt_512 (sp : UInt8) : ((256 : UInt16) ||| sp.toUInt16).toNat < 512 := by
  have h256 : (256 : UInt16) = (1 : UInt8).toUInt16 <<< 8 := rfl
  have hcomm : ((256 : UInt16) ||| sp.toUInt16) = (sp.toUInt16 ||| ((1 : UInt8).toUInt16 <<< 8)) := by
    apply UInt16.eq_of_toBitVec_eq
    rw [h256, UInt16.toBitVec_or, UInt16.toBitVec_or, BitVec.or_comm]
  rw [hcomm, u16_lo_hi_toNat]
  have h1 : (1 : UInt8).toNat = 1 := rfl
  rw [h1]
  have := sp.toNat_lt
  omega

/-- Monadic preservation predicate for `WatchedEq` on `Nes.ram`. -/
private def InvW {α} (m : M α) : Prop :=
  ∀ s : Nes, s.ram.size = 2048 → WatchedEq s.ram (m.run s).2.ram

private theorem invW_of_ram_eq {α} {m : M α} (h : ∀ s : Nes, (m.run s).2.ram = s.ram) : InvW m :=
  fun s hsz => watchedEq_of_eq hsz (h s)

private theorem invW_get : InvW (get : M Nes) :=
  invW_of_ram_eq (fun _ => rfl)

private theorem invW_bind {α β} {m1 : M α} {m2 : α → M β} (h1 : InvW m1) (h2 : ∀ a, InvW (m2 a)) :
    InvW (m1 >>= m2) := fun s hsz => by
  rw [StateT.run_bind]
  have w1 := h1 s hsz
  have w2 := h2 (m1.run s).1 (m1.run s).2 w1.2.1
  exact watchedEq_trans w1 w2

private theorem invW_rd (a : UInt16) : InvW (rd a) :=
  invW_of_ram_eq (fun s => rd_run_ram s a)

private theorem invW_modP (f : UInt8 → UInt8) : InvW (modP f) :=
  invW_of_ram_eq (fun _ => rfl)

private theorem invW_fault (msg : String) : InvW (fault msg) :=
  invW_of_ram_eq (fun _ => rfl)

private theorem invW_push (v : UInt8) : InvW (push v) := fun s hsz => by
  have hpush : ((push v).run s).2.ram = (rawWrite { s with s := s.s - 1 } (256 ||| s.s.toUInt16) v).ram := rfl
  rw [hpush]
  exact rawWrite_watchedEq { s with s := s.s - 1 } hsz _ v
    (watchedAddr_lt_1884_false _ (by have := stackSlot_lt_512 s.s; omega))

private theorem invW_interrupt : InvW interrupt := by
  dsimp [interrupt]
  refine invW_bind invW_get fun _ => invW_bind (invW_rd _) fun _ => invW_bind invW_get fun _ => ?_
  refine invW_bind (invW_rd _) fun _ => invW_bind invW_get fun _ => invW_bind (invW_push _) fun _ => ?_
  refine invW_bind (invW_push _) fun _ => invW_bind invW_get fun _ => ?_
  split
  · refine invW_bind (invW_of_ram_eq (fun _ => rfl)) fun _ => invW_bind invW_get fun _ => ?_
    refine invW_bind (invW_push _) fun _ => invW_bind (invW_modP _) fun _ => invW_bind (invW_rd _) fun _ => ?_
    exact invW_bind (invW_rd _) fun _ => invW_of_ram_eq (fun _ => rfl)
  · refine invW_bind (invW_fault _) fun _ => invW_bind (invW_of_ram_eq (fun _ => rfl)) fun _ => invW_bind invW_get fun _ => ?_
    refine invW_bind (invW_push _) fun _ => invW_bind (invW_modP _) fun _ => invW_bind (invW_rd _) fun _ => ?_
    exact invW_bind (invW_rd _) fun _ => invW_of_ram_eq (fun _ => rfl)

private theorem invW_brk : InvW (exec .BRK) := by
  dsimp [exec]
  refine invW_bind invW_get fun _ => invW_bind (invW_of_ram_eq (fun _ => rfl)) fun _ => invW_bind invW_get fun _ => ?_
  refine invW_bind (invW_push _) fun _ => invW_bind (invW_push _) fun _ => invW_bind invW_get fun _ => ?_
  refine invW_bind (invW_of_ram_eq (fun _ => rfl)) fun _ => invW_bind invW_get fun _ => ?_
  refine invW_bind (invW_push _) fun _ => invW_bind (invW_modP _) fun _ => invW_bind (invW_rd _) fun _ => ?_
  exact invW_bind (invW_rd _) fun _ => invW_of_ram_eq (fun _ => rfl)

private theorem invW_jsr : InvW (exec .JSR) := by
  dsimp [exec]
  refine invW_bind invW_get fun _ => invW_bind invW_get fun _ => invW_bind (invW_rd _) fun _ => ?_
  refine invW_bind invW_get fun _ => invW_bind (invW_push _) fun _ => invW_bind (invW_push _) fun _ => ?_
  exact invW_of_ram_eq (fun _ => rfl)

private theorem exec_ram_pla (s : Nes) : ((exec .PLA).run s).2.ram = s.ram := by
  simp [exec, StateT.run_bind, StateT.run_get, pullS_run_ram, rd_run_ram, setA_run_ram]

private theorem exec_ram_plp (s : Nes) : ((exec .PLP).run s).2.ram = s.ram := by
  simp [exec, StateT.run_bind, StateT.run_get, pullS_run_ram, rd_run_ram, modP_run_ram]

private theorem exec_ram_jmp (s : Nes) : ((exec .JMP).run s).2.ram = s.ram := by
  simp [exec, StateT.run_bind, StateT.run_get]

private theorem exec_ram_rts (s : Nes) : ((exec .RTS).run s).2.ram = s.ram := by
  simp [exec, StateT.run_bind, StateT.run_get, pullS_run_ram, rd_run_ram]

private theorem exec_ram_rti (s : Nes) : ((exec .RTI).run s).2.ram = s.ram := by
  simp [exec, StateT.run_bind, StateT.run_get, pullS_run_ram, rd_run_ram, modP_run_ram]

private theorem rmw_watchedEq (s : Nes) (hsz : s.ram.size = 2048) (f : UInt8 → Bool → UInt8 × Option Bool)
    (hf : watchedAddr s.ta = false) : WatchedEq s.ram ((rmw f).run s).2.ram := by
  rw [Bounds.rmw_ram_eq f s hsz]
  split
  · exact set!_watchedEq s.ram hsz s.ta _ ‹_› hf
  · exact watchedEq_of_eq hsz rfl

private theorem writesMemMn_of_routeStore (mn : Mn) (hoff : OfficialMn mn = true) (hs : RouteStoreMn mn = true) :
    writesMemMn mn = true := by
  cases mn <;> first | rfl | exact absurd hs (by decide) | exact absurd hoff (by decide)

private theorem writesMemMn_of_routeRmw (mn : Mn) (hs : RouteRmwMn mn = true) :
    writesMemMn mn = true := by
  cases mn <;> first | rfl | exact absurd hs (by decide)

private theorem ramRouteKey_of_watchedEq {r1 r2 : ByteArray} (h : WatchedEq r1 r2) :
    ramRouteKey r2 = ramRouteKey r1 := by
  have gr : ∀ a : Nat, a < 2048 → r2.get! a = r1.get! a → Smb.r8 r2 a = Smb.r8 r1 a := by
    intro a ha hget
    have ha1 : a < r1.size := by rw [h.1]; exact ha
    have ha2 : a < r2.size := by rw [h.2.1]; exact ha
    simp only [Smb.r8, ha1, ha2, ↓reduceDIte]
    have e1 : r1[a] = r1.get! a := (getElem!_pos r1.data a ha1).symm
    have e2 : r2[a] = r2.get! a := (getElem!_pos r2.data a ha2).symm
    rw [e1, e2, hget]
  dsimp [ramRouteKey, Smb.worldNumber, Smb.levelNumber, Smb.areaNumber]
  rw [gr 1887 (by omega) h.2.2.2.1, gr 1884 (by omega) h.2.2.1, gr 1888 (by omega) h.2.2.2.2.1]

private theorem numPlayers_of_watchedEq {r1 r2 : ByteArray} (h : WatchedEq r1 r2) :
    numPlayers r2 = numPlayers r1 := by
  have ha1 : 1914 < r1.size := by rw [h.1]; omega
  have ha2 : 1914 < r2.size := by rw [h.2.1]; omega
  simp only [numPlayers, Smb.r8, ha1, ha2, ↓reduceDIte]
  have e1 : r1[1914] = r1.get! 1914 := (getElem!_pos r1.data 1914 ha1).symm
  have e2 : r2[1914] = r2.get! 1914 := (getElem!_pos r2.data 1914 ha2).symm
  rw [e1, e2]; exact congrArg UInt8.toNat h.2.2.2.2.2

private theorem official_mn_partition (mn : Mn) (hoff : OfficialMn mn = true) :
    RoutePureMn mn = true ∨ RouteStoreMn mn = true ∨ RouteRmwMn mn = true ∨
    mn = .PHA ∨ mn = .PHP ∨ mn = .PLA ∨ mn = .PLP ∨
    mn = .JMP ∨ mn = .JSR ∨ mn = .RTS ∨ mn = .RTI ∨ mn = .BRK ∨ BranchMn mn = true := by
  cases mn <;> first
    | exact absurd hoff (by decide)
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))

private theorem invW_rmw_of_not_watched (mn : Mn) (h3 : RouteRmwMn mn = true) (s : Nes)
    (hsz : s.ram.size = 2048) (hta : watchedAddr s.ta = false) :
    WatchedEq s.ram ((exec mn).run s).2.ram := by
  cases mn with
  | ASL => simpa [exec, StateT.run_bind, StateT.run_get, bindId, pureId] using rmw_watchedEq s hsz _ hta
  | LSR => simpa [exec, StateT.run_bind, StateT.run_get, bindId, pureId] using rmw_watchedEq s hsz _ hta
  | ROL => simpa [exec, StateT.run_bind, StateT.run_get, bindId, pureId] using rmw_watchedEq s hsz _ hta
  | ROR => simpa [exec, StateT.run_bind, StateT.run_get, bindId, pureId] using rmw_watchedEq s hsz _ hta
  | INC => simpa [exec, StateT.run_bind, StateT.run_get, bindId, pureId] using rmw_watchedEq s hsz _ hta
  | DEC => simpa [exec, StateT.run_bind, StateT.run_get, bindId, pureId] using rmw_watchedEq s hsz _ hta
  | _ => exact absurd h3 (by decide)

private theorem cpuTick_step_eq (n : Nes) (hf : n.frozen = false) :
    (NesMario.cpuTick.run n).2 =
      let s0 := (fetch.run n).2
      let p := opTable[(fetch.run n).1.toNat]!
      let s2 := ((exec p.1).run ((addr p.2).run s0).2).2
      if s2.nmiDelay = true then (interrupt.run s2).2 else s2 := by
  dsimp [NesMario.cpuTick]
  rw [hf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [StateT.run_bind, bindId]
  change (StateT.run (do
    let p := opTable[(fetch.run n).1.toNat]!
    addr p.2; exec p.1
    let x ← get
    if x.nmiDelay = true then interrupt else pure ()) (fetch.run n).2).2 = _
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_get, pureId]
  dsimp only
  split
  · rfl
  · rw [StateT.run_pure, pureId]

theorem cpuTick_watchedEq_of_not_routeStoreSite (n : Nes) (h : StackInv n)
    (hnot : n.pc ∉ routeStoreSites) :
    WatchedEq n.ram (NesMario.cpuTick.run n).2.ram := by
  have hf : n.frozen = false := h.2.2.1
  have hsz : n.ram.size = 2048 := h.2.1
  have hprg : n.prg = smbPrg := h.1
  have hpc : n.pc ≥ 0x8000 := stackInv_pc_rom n h
  obtain ⟨mn, hmn⟩ : ∃ mn, opTable[(fetch.run n).1.toNat]!.1 = mn := ⟨_, rfl⟩
  obtain ⟨md, hmd⟩ : ∃ md, opTable[(fetch.run n).1.toNat]!.2 = md := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr md).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, ((exec mn).run s1).2 = s2 := ⟨_, rfl⟩
  have hopc : (fetch.run n).1 = romByteAt n.pc := fetch_eq_romByteAt n hpc hprg
  have hmn_st : mn = staticMn n.pc := by rw [← hmn, hopc]; rfl
  have hmd_st : md = staticMode n.pc := by rw [← hmd, hopc]; rfl
  have hs1_ram : s1.ram = n.ram := by rw [← hs1, addr_run_ram, fetch_run_ram]
  have hs1_sz : s1.ram.size = 2048 := by rw [hs1_ram, hsz]
  have hoff : OfficialMn mn = true := by rw [← hmn]; exact stackInv_official n h
  have hexec_weq : WatchedEq n.ram s2.ram := by
    rw [← hs2]
    rcases official_mn_partition mn hoff with
      h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
    · exact watchedEq_of_eq hsz (by rw [exec_ram_of_routePure mn h1, hs1_ram])
    · have hw : writesMemMn (staticMn n.pc) = true := by
        rw [← hmn_st]; exact writesMemMn_of_routeStore mn hoff h2
      have hta_nw : watchedAddr s1.ta = false := by
        rw [← hs1, hmd_st]; exact ta_not_watched_of_not_routeStoreSite n h hw hnot
      rw [exec_ram_store_of_routeStore s1 mn h2]
      simpa [hs1_ram] using rawWrite_watchedEq s1 hs1_sz s1.ta (storeRouteValue mn s1) hta_nw
    · have hw : writesMemMn (staticMn n.pc) = true := by
        rw [← hmn_st]; exact writesMemMn_of_routeRmw mn h3
      have hta_nw : watchedAddr s1.ta = false := by
        rw [← hs1, hmd_st]; exact ta_not_watched_of_not_routeStoreSite n h hw hnot
      have hweq := invW_rmw_of_not_watched mn h3 s1 hs1_sz hta_nw
      simpa [hs1_ram] using hweq
    · rw [h4]
      have hpha : exec .PHA = (do push (← get).a) := rfl
      have : ((exec .PHA).run s1).2.ram = ((push s1.a).run s1).2.ram := by
        rw [hpha, StateT.run_bind, bindId, StateT.run_get, pureId]
      rw [this]; simpa [hs1_ram] using invW_push s1.a s1 hs1_sz
    · rw [h5]
      have hphp : exec .PHP = (do push ((← get).p ||| Flag.B ||| Flag.U)) := rfl
      have : ((exec .PHP).run s1).2.ram = ((push (s1.p ||| Flag.B ||| Flag.U)).run s1).2.ram := by
        rw [hphp, StateT.run_bind, bindId, StateT.run_get, pureId]
      rw [this]; simpa [hs1_ram] using invW_push (s1.p ||| Flag.B ||| Flag.U) s1 hs1_sz
    · rw [h6]; exact watchedEq_of_eq hsz (by rw [exec_ram_pla, hs1_ram])
    · rw [h7]; exact watchedEq_of_eq hsz (by rw [exec_ram_plp, hs1_ram])
    · rw [h8]; exact watchedEq_of_eq hsz (by rw [exec_ram_jmp, hs1_ram])
    · rw [h9]; simpa [hs1_ram] using invW_jsr s1 hs1_sz
    · rw [h10]; exact watchedEq_of_eq hsz (by rw [exec_ram_rts, hs1_ram])
    · rw [h11]; exact watchedEq_of_eq hsz (by rw [exec_ram_rti, hs1_ram])
    · rw [h12]; simpa [hs1_ram] using invW_brk s1 hs1_sz
    · exact watchedEq_of_eq hsz (by rw [exec_ram_of_branch mn h13, hs1_ram])
  rw [cpuTick_step_eq n hf]
  dsimp only
  rw [hmn, hmd, hs1, hs2]
  split
  · exact watchedEq_trans hexec_weq (invW_interrupt _ hexec_weq.2.1)
  · exact hexec_weq

theorem cpuTick_watched_preserved_of_not_routeStoreSite (n : Nes) (h : StackInv n)
    (hnot : n.pc ∉ routeStoreSites) :
    (NesMario.cpuTick.run n).2.ram.size = 2048 ∧
    Bounds.machineRouteKey (NesMario.cpuTick.run n).2 = Bounds.machineRouteKey n ∧
    Bounds.numPlayers (NesMario.cpuTick.run n).2.ram = Bounds.numPlayers n.ram := by
  have hw := cpuTick_watchedEq_of_not_routeStoreSite n h hnot
  exact ⟨hw.2.1, ramRouteKey_of_watchedEq hw, numPlayers_of_watchedEq hw⟩

theorem cpuTick_isOnePlayer_iff_of_not_routeStoreSite (n : Nes) (h : StackInv n)
    (hnot : n.pc ∉ routeStoreSites) :
    Bounds.IsOnePlayer (NesMario.cpuTick.run n).2 ↔ Bounds.IsOnePlayer n := by
  have hnp := (cpuTick_watched_preserved_of_not_routeStoreSite n h hnot).2.2
  simp only [Bounds.IsOnePlayer, hnp]

/-! ## Part C: High-Stack (`>$01DC`) & `$4014/$4015` Static Censuses + `NotLiveStackAddr` Reduction -/

def nonIrqShapePcs : List UInt16 :=
  shapeTable.toList.filterMap fun (pc, k, _) => if k ≤ 2 then some pc else none

def isHighStackAddr (a : UInt16) : Bool :=
  decide (a < 0x2000) && decide (0x1DC < (a &&& 0x7FF).toNat) && decide ((a &&& 0x7FF).toNat < 0x200)

def mayHitHighDirect (pc : UInt16) : Bool :=
  writesMemMn (staticMn pc) &&
    match staticMode pc with
    | .abr | .abw => isHighStackAddr (romWordAt (pc + 1))
    | _ => false

def mayHitHighAbsX (pc : UInt16) : Bool :=
  writesMemMn (staticMn pc) &&
    match staticMode pc with
    | .axm | .axr | .axw => (List.range 256).any fun i => isHighStackAddr (romWordAt (pc + 1) + i.toUInt16)
    | _ => false

def mayHitHighAbsY (pc : UInt16) : Bool :=
  writesMemMn (staticMn pc) &&
    match staticMode pc with
    | .aym | .ayr | .ayw => (List.range 256).any fun i => isHighStackAddr (romWordAt (pc + 1) + i.toUInt16)
    | _ => false

def isIndirectWrite (pc : UInt16) : Bool :=
  writesMemMn (staticMn pc) &&
    match staticMode pc with
    | .ixr | .ixw | .iym | .iyr | .iyw => true
    | _ => false

def highStackAbsXSites : List UInt16 :=
  [0x84ce, 0x84d7, 0x84db, 0x84fa, 0x8534, 0x8f80, 0x8f87, 0x8f91, 0xb8a2, 0xc9a0,
   0xc9a6, 0xd5a5, 0xd5aa, 0xd83c, 0xda11, 0xda16, 0xda1b, 0xda21, 0xdaed, 0xdb11]

def highStackIywSites : List UInt16 :=
  [0x871c, 0x90dc, 0x94f7, 0xb9b5, 0xbd4b, 0xbe35, 0xbef4, 0xde20, 0xe007]

def w4015DirectSites : List UInt16 :=
  [0x803e, 0xf2d5, 0xf2e0, 0xf2ff, 0xf30a, 0xf335, 0xf4ad, 0xf4b2, 0xf573, 0xf578, 0xf732, 0xf737]

def mayHitDirectTarget (target pc : UInt16) : Bool :=
  match staticMode pc with
  | .abr | .abw => romWordAt (pc + 1) == target
  | _ => false

def mayHitIndexedTarget (target pc : UInt16) : Bool :=
  match staticMode pc with
  | .axm | .axr | .axw | .aym | .ayr | .ayw =>
      (List.range 256).any fun i => romWordAt (pc + 1) + i.toUInt16 == target
  | _ => false

def readsMemMn (mn : Mn) : Bool :=
  !writesMemMn mn ||
    match mn with
    | .ASL | .LSR | .ROL | .ROR | .INC | .DEC | .SLO | .RLA | .SRE | .RRA | .DCP | .ISC => true
    | _ => false

theorem highStack_direct_empty : nonIrqShapePcs.filter mayHitHighDirect = [] := by native_decide
theorem highStack_absX_exact : nonIrqShapePcs.filter mayHitHighAbsX = highStackAbsXSites := by native_decide
theorem highStack_absY_empty : nonIrqShapePcs.filter mayHitHighAbsY = [] := by native_decide
theorem highStack_iyw_exact : nonIrqShapePcs.filter isIndirectWrite = highStackIywSites := by native_decide

theorem highStack_absX_props :
    highStackAbsXSites.all (fun pc => (staticMode pc == .axw || staticMode pc == .axm) &&
      0x110 ≤ (romWordAt (pc + 1)).toNat && (romWordAt (pc + 1)).toNat ≤ 0x134) = true := by
  native_decide

theorem highStack_iyw_props :
    highStackIywSites.all (fun pc => staticMode pc == .iyw &&
      (romByteAt (pc + 1) == 0x00 || romByteAt (pc + 1) == 0x06) &&
      (pc == 0x871C) == (romByteAt (pc + 1) == 0x00)) = true := by
  native_decide

theorem r4014_direct_empty :
    cfgNodes.toList.filter (fun pc => readsMemMn (staticMn pc) && mayHitDirectTarget 0x4014 pc) = [] := by
  native_decide

theorem r4014_indexed_empty :
    cfgNodes.toList.filter (fun pc => readsMemMn (staticMn pc) && mayHitIndexedTarget 0x4014 pc) = [] := by
  native_decide

theorem r4015_direct_empty :
    cfgNodes.toList.filter (fun pc => readsMemMn (staticMn pc) && mayHitDirectTarget 0x4015 pc) = [] := by
  native_decide

theorem r4015_indexed_empty :
    cfgNodes.toList.filter (fun pc => readsMemMn (staticMn pc) && mayHitIndexedTarget 0x4015 pc) = [] := by
  native_decide

theorem w4014_direct_exact :
    cfgNodes.toList.filter (fun pc => writesMemMn (staticMn pc) && mayHitDirectTarget 0x4014 pc) = [0x80B3] := by
  native_decide

theorem w4014_indexed_exact :
    cfgNodes.toList.filter (fun pc => writesMemMn (staticMn pc) && mayHitIndexedTarget 0x4014 pc) = [0xF393, 0xF39B] := by
  native_decide

theorem w4015_direct_exact :
    cfgNodes.toList.filter (fun pc => writesMemMn (staticMn pc) && mayHitDirectTarget 0x4015 pc) = w4015DirectSites := by
  native_decide

theorem w4015_indexed_exact :
    cfgNodes.toList.filter (fun pc => writesMemMn (staticMn pc) && mayHitIndexedTarget 0x4015 pc) = [0xF393, 0xF39B] := by
  native_decide

theorem w4014_pred_exact :
    cfgEdges.toList.filter (fun e => e.2 == 0x80B3) = [(0x80B1, 0x80B3)] ∧
    staticMn 0x80B1 = .LDA ∧ staticMode 0x80B1 = .imm ∧ romByteAt 0x80B2 = 0x02 ∧
    staticMn 0x80B3 = .STA ∧ staticMode 0x80B3 = .abw ∧ romWordAt 0x80B4 = 0x4014 := by
  refine ⟨by native_decide, ?_, ?_, by native_decide, ?_, ?_, by native_decide⟩
  · have hb : (staticMn 0x80B1 == .LDA) = true := by native_decide
    cases h : staticMn 0x80B1 <;> first | rfl | (rw [h] at hb; exact absurd hb (by decide))
  · have hb : (staticMode 0x80B1 == .imm) = true := by native_decide
    cases h : staticMode 0x80B1 <;> first | rfl | (rw [h] at hb; exact absurd hb (by decide))
  · have hb : (staticMn 0x80B3 == .STA) = true := by native_decide
    cases h : staticMn 0x80B3 <;> first | rfl | (rw [h] at hb; exact absurd hb (by decide))
  · have hb : (staticMode 0x80B3 == .abw) = true := by native_decide
    cases h : staticMode 0x80B3 <;> first | rfl | (rw [h] at hb; exact absurd hb (by decide))

theorem cfgNode_shapeAt_highStack_sound :
    cfgNodes.toList.all (fun pc =>
      match shapeAt pc with
      | some (k, _) =>
          !decide (k ≤ 2) ||
            (!mayHitHighDirect pc &&
             (!mayHitHighAbsX pc || decide (pc ∈ highStackAbsXSites)) &&
             !mayHitHighAbsY pc &&
             (!isIndirectWrite pc || decide (pc ∈ highStackIywSites)))
      | none => true) = true := by
  native_decide

private theorem isHighStackAddr_lt_1DC_false (a : UInt16) (ha : a.toNat ≤ 0x1DC) :
    isHighStackAddr a = false := by
  have hand : (a &&& (0x7FF : UInt16)).toNat ≤ a.toNat := by
    rw [UInt16.toNat_and]; exact Nat.and_le_left
  have h0 : decide (0x1DC < (a &&& 0x7FF).toNat) = false := decide_eq_false (by omega)
  dsimp only [isHighStackAddr]
  rw [h0]
  simp

theorem notLiveStackAddr_of_isHighStackAddr_false (sp : UInt8) (a : UInt16)
    (hs : 0xDC < sp.toNat) (hf : isHighStackAddr a = false) :
    NotLiveStackAddr sp a := by
  intro ha ⟨hlo, hhi⟩
  have h1 : decide (a < 0x2000) = true := decide_eq_true ha
  have h2 : decide (0x1DC < (a &&& 0x7FF).toNat) = true := decide_eq_true (by omega)
  have h3 : decide ((a &&& 0x7FF).toNat < 0x200) = true := decide_eq_true (by omega)
  dsimp only [isHighStackAddr] at hf
  rw [h1, h2, h3] at hf
  cases hf

theorem notLiveStackAddr_of_highStack_safe (n : Nes) (h : StackInv n)
    (hs : 0xDC < n.s.toNat) (hw : writesMemMn (staticMn n.pc) = true)
    (hax : n.pc ∈ highStackAbsXSites → n.x.toNat ≤ 0xA8)
    (hiy : n.pc ∈ highStackIywSites →
      isHighStackAddr (((n.ram.get! (romByteAt (n.pc + 1)).toNat).toUInt16 |||
        ((n.ram.get! (romByteAt (n.pc + 1) + 1).toNat).toUInt16 <<< 8)) + n.y.toUInt16) = false) :
    NotLiveStackAddr n.s (((addr (staticMode n.pc)).run (fetch.run n).2).2.ta) := by
  rcases h.2.2.2.2.2 with ⟨k, d, curTemps, fs, ⟨hsh, hk2, _⟩, _, _⟩
  have hcert := List.all_eq_true.mp cfgNode_shapeAt_highStack_sound n.pc (stackInv_pc_mem_cfgNodes n h)
  rw [hsh] at hcert
  dsimp only at hcert
  have hnotk : (!decide (k ≤ 2)) = false := by simp [hk2]
  rw [hnotk, Bool.false_or] at hcert
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨hdir, hax_mem⟩, hay⟩, hiy_mem⟩
  have hprg := h.1
  have hsz := h.2.1
  have hpc := stackInv_pc_rom n h
  have hend := stackInv_pc_end_lt n h
  apply notLiveStackAddr_of_isHighStackAddr_false n.s _ hs
  rcases static_writesMem_mode_cases n h hw with
    hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
  · have hta := postFetch_addr_zpw_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    exact isHighStackAddr_lt_1DC_false _ (by have := (romByteAt (n.pc + 1)).toNat_lt; rw [UInt8.toNat_toUInt16]; omega)
  · have hta := postFetch_addr_zpr_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    exact isHighStackAddr_lt_1DC_false _ (by have := (romByteAt (n.pc + 1)).toNat_lt; rw [UInt8.toNat_toUInt16]; omega)
  · have hta := postFetch_addr_zxw_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    exact isHighStackAddr_lt_1DC_false _ (by have := (romByteAt (n.pc + 1) + n.x).toNat_lt; rw [UInt8.toNat_toUInt16]; omega)
  · have hta := postFetch_addr_zxr_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    exact isHighStackAddr_lt_1DC_false _ (by have := (romByteAt (n.pc + 1) + n.x).toNat_lt; rw [UInt8.toNat_toUInt16]; omega)
  · have hta := postFetch_addr_zyw_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    exact isHighStackAddr_lt_1DC_false _ (by have := (romByteAt (n.pc + 1) + n.y).toNat_lt; rw [UInt8.toNat_toUInt16]; omega)
  · have hta := postFetch_addr_abw_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    dsimp [mayHitHighDirect] at hdir; rw [hw, hm] at hdir; exact Bool.eq_false_iff.mpr (by simpa using hdir)
  · have hta := postFetch_addr_abr_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    dsimp [mayHitHighDirect] at hdir; rw [hw, hm] at hdir; exact Bool.eq_false_iff.mpr (by simpa using hdir)
  · have hta := postFetch_addr_absX_ta n .axw (Or.inl rfl) hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    rcases hax_mem with hf | hmem
    · dsimp [mayHitHighAbsX] at hf
      rw [hw, hm] at hf
      have hfalse : (List.range 256).any (fun i => isHighStackAddr (romWordAt (n.pc + 1) + i.toUInt16)) = false := by
        simpa using hf
      exact Bool.eq_false_iff.mpr fun ht =>
        have htrue : (List.range 256).any (fun i => isHighStackAddr (romWordAt (n.pc + 1) + i.toUInt16)) = true :=
          List.any_eq_true.mpr ⟨n.x.toNat, List.mem_range.mpr n.x.toNat_lt,
            by rw [u8_toNat_toUInt16_eq]; exact ht⟩
        by rw [htrue] at hfalse; cases hfalse
    · have hp := List.all_eq_true.mp highStack_absX_props n.pc hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      have hx := hax hmem
      have hhi := hp.2
      have hsum : (romWordAt (n.pc + 1) + n.x.toUInt16).toNat ≤ 0x1DC := by
        rw [UInt16.toNat_add, UInt8.toNat_toUInt16]
        omega
      exact isHighStackAddr_lt_1DC_false _ hsum
  · have hta := postFetch_addr_absX_ta n .axm (Or.inr (Or.inr rfl)) hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    rcases hax_mem with hf | hmem
    · dsimp [mayHitHighAbsX] at hf
      rw [hw, hm] at hf
      have hfalse : (List.range 256).any (fun i => isHighStackAddr (romWordAt (n.pc + 1) + i.toUInt16)) = false := by
        simpa using hf
      exact Bool.eq_false_iff.mpr fun ht =>
        have htrue : (List.range 256).any (fun i => isHighStackAddr (romWordAt (n.pc + 1) + i.toUInt16)) = true :=
          List.any_eq_true.mpr ⟨n.x.toNat, List.mem_range.mpr n.x.toNat_lt,
            by rw [u8_toNat_toUInt16_eq]; exact ht⟩
        by rw [htrue] at hfalse; cases hfalse
    · have hp := List.all_eq_true.mp highStack_absX_props n.pc hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      have hx := hax hmem
      have hhi := hp.2
      have hsum : (romWordAt (n.pc + 1) + n.x.toUInt16).toNat ≤ 0x1DC := by
        rw [UInt16.toNat_add, UInt8.toNat_toUInt16]
        omega
      exact isHighStackAddr_lt_1DC_false _ hsum
  · have hta := postFetch_addr_absY_ta n .ayw (Or.inl rfl) hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    dsimp [mayHitHighAbsY] at hay
    rw [hw, hm] at hay
    have hfalse : (List.range 256).any (fun i => isHighStackAddr (romWordAt (n.pc + 1) + i.toUInt16)) = false := by
      simpa using hay
    exact Bool.eq_false_iff.mpr fun ht =>
      have htrue : (List.range 256).any (fun i => isHighStackAddr (romWordAt (n.pc + 1) + i.toUInt16)) = true :=
        List.any_eq_true.mpr ⟨n.y.toNat, List.mem_range.mpr n.y.toNat_lt,
          by rw [u8_toNat_toUInt16_eq]; exact ht⟩
      by rw [htrue] at hfalse; cases hfalse
  · have hmem : n.pc ∈ highStackIywSites := by
      rcases hiy_mem with hf | hmem
      · dsimp [isIndirectWrite] at hf; simp [hw, hm] at hf
      · exact hmem
    have hta := postFetch_addr_iy_ta n .iyw (Or.inl rfl) hprg hsz hpc (by simpa [hm] using hend)
    rw [hm, hta]
    exact hiy hmem
  · have hmem : n.pc ∈ highStackIywSites := by
      rcases hiy_mem with hf | hmem
      · dsimp [isIndirectWrite] at hf; simp [hw, hm] at hf
      · exact hmem
    have hp := List.all_eq_true.mp highStack_iyw_props n.pc hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rw [hm] at hp
    cases hp.1.1

#print axioms mayHitWatched_of_watchedAddr
#print axioms cpuTick_watched_preserved_of_not_routeStoreSite
#print axioms notLiveStackAddr_of_highStack_safe
#print axioms highStack_absX_exact
#print axioms highStack_iyw_exact
#print axioms w4014_pred_exact

end NesMario.Proofs
