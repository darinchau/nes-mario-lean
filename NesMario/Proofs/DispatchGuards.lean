import NesMario.Static.DispatchCert
import NesMario.Proofs.StackInv
import NesMario.Proofs.EffectiveAddr

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
set_option Elab.async false

/-!
# Dispatch Guards & `$071F` Invariance (`DispatchGuards`)

Proves execution-bound and preservation theorems closing the remaining dynamic dispatch
obligations for SMB.
-/

namespace NesMario.Proofs

open NesMario NesMario.Static NesMario.Bounds

/-! ## Section 1: Static ROM Byte, Opcode, and Bit-Arithmetic Certificates -/

private def guardOpSpecs : List (UInt8 × Mn × Mode) :=
  [(0x10, .BPL, .rel), (0x18, .CLC, .imp), (0x20, .JSR, .abw), (0x29, .AND, .imm),
   (0x2A, .RAL, .acc), (0x38, .SEC, .imp), (0x60, .RTS, .imp), (0x65, .ADC, .zpr),
   (0x69, .ADC, .imm), (0x88, .DEY, .imp), (0x8C, .STY, .abw), (0x8D, .STA, .abw),
   (0x90, .BCC, .rel), (0x95, .STA, .zxw), (0x98, .TYA, .imp), (0x9D, .STA, .axw),
   (0xA0, .LDY, .imm), (0xA5, .LDA, .zpr), (0xA6, .LDX, .zpr), (0xA8, .TAY, .imp),
   (0xA9, .LDA, .imm), (0xAC, .LDY, .abr), (0xAD, .LDA, .abr), (0xB0, .BCS, .rel),
   (0xB4, .LDY, .zxr), (0xB5, .LDA, .zxr), (0xC0, .CPY, .imm), (0xC9, .CMP, .imm),
   (0xCE, .DEC, .abr), (0xD0, .BNE, .rel), (0xD9, .CMP, .ayr), (0xE9, .SBC, .imm),
   (0xF0, .BEQ, .rel)]

private theorem guardOpSpecs_cert :
    (guardOpSpecs.all fun (opc, mn, md) =>
      opTable[opc.toNat]!.fst == mn && opTable[opc.toNat]!.snd == md) = true := by
  native_decide

private theorem op_pair_eq {a b : Mn} {c d : Mode}
    (ha : (a == b) = true) (hc : (c == d) = true) : (a, c) = (b, d) := by
  have h1 : a = b := by cases b <;> cases a <;> first | rfl | contradiction
  have h2 : c = d := by cases d <;> cases c <;> first | rfl | contradiction
  exact Prod.ext h1 h2

private theorem opTable_of_mem {opc : UInt8} {mn : Mn} {md : Mode}
    (hm : (opc, mn, md) ∈ guardOpSpecs) :
    opTable[opc.toNat]! = (mn, md) := by
  have h := List.all_eq_true.mp guardOpSpecs_cert (opc, mn, md) hm
  simp only [Bool.and_eq_true] at h
  rcases hp : opTable[opc.toNat]! with ⟨x, y⟩
  rw [hp] at h
  exact op_pair_eq h.1 h.2

private theorem opTable_0x10 : opTable[(0x10 : UInt8).toNat]! = (.BPL, .rel) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0x18 : opTable[(0x18 : UInt8).toNat]! = (.CLC, .imp) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0x20 : opTable[(0x20 : UInt8).toNat]! = (.JSR, .abw) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0x29 : opTable[(0x29 : UInt8).toNat]! = (.AND, .imm) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0x2A : opTable[(0x2A : UInt8).toNat]! = (.RAL, .acc) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0x38 : opTable[(0x38 : UInt8).toNat]! = (.SEC, .imp) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0x60 : opTable[(0x60 : UInt8).toNat]! = (.RTS, .imp) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0x65 : opTable[(0x65 : UInt8).toNat]! = (.ADC, .zpr) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0x69 : opTable[(0x69 : UInt8).toNat]! = (.ADC, .imm) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0x88 : opTable[(0x88 : UInt8).toNat]! = (.DEY, .imp) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0x8C : opTable[(0x8C : UInt8).toNat]! = (.STY, .abw) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0x8D : opTable[(0x8D : UInt8).toNat]! = (.STA, .abw) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0x90 : opTable[(0x90 : UInt8).toNat]! = (.BCC, .rel) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0x95 : opTable[(0x95 : UInt8).toNat]! = (.STA, .zxw) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0x98 : opTable[(0x98 : UInt8).toNat]! = (.TYA, .imp) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0x9D : opTable[(0x9D : UInt8).toNat]! = (.STA, .axw) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xA0 : opTable[(0xA0 : UInt8).toNat]! = (.LDY, .imm) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xA5 : opTable[(0xA5 : UInt8).toNat]! = (.LDA, .zpr) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xA6 : opTable[(0xA6 : UInt8).toNat]! = (.LDX, .zpr) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xA8 : opTable[(0xA8 : UInt8).toNat]! = (.TAY, .imp) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xA9 : opTable[(0xA9 : UInt8).toNat]! = (.LDA, .imm) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xAC : opTable[(0xAC : UInt8).toNat]! = (.LDY, .abr) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xAD : opTable[(0xAD : UInt8).toNat]! = (.LDA, .abr) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xB0 : opTable[(0xB0 : UInt8).toNat]! = (.BCS, .rel) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xB4 : opTable[(0xB4 : UInt8).toNat]! = (.LDY, .zxr) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xB5 : opTable[(0xB5 : UInt8).toNat]! = (.LDA, .zxr) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xC0 : opTable[(0xC0 : UInt8).toNat]! = (.CPY, .imm) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xC9 : opTable[(0xC9 : UInt8).toNat]! = (.CMP, .imm) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xCE : opTable[(0xCE : UInt8).toNat]! = (.DEC, .abr) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xD0 : opTable[(0xD0 : UInt8).toNat]! = (.BNE, .rel) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xD9 : opTable[(0xD9 : UInt8).toNat]! = (.CMP, .ayr) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xE9 : opTable[(0xE9 : UInt8).toNat]! = (.SBC, .imm) := opTable_of_mem (by simp [guardOpSpecs])
private theorem opTable_0xF0 : opTable[(0xF0 : UInt8).toNat]! = (.BEQ, .rel) := opTable_of_mem (by simp [guardOpSpecs])

private def romSliceEq (base : UInt16) (bytes : List UInt8) : Bool :=
  (List.range bytes.length).all fun i => romByteAt (base + i.toUInt16) == bytes[i]!

private theorem romByteAt_of_slice {base : UInt16} {bytes : List UInt8}
    (h : romSliceEq base bytes = true) (i : Nat) (hi : i < bytes.length) :
    romByteAt (base + i.toUInt16) = bytes[i]! :=
  beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))

private theorem romSlice_partA_cert :
    romSliceEq 0xBDB1 [0x20, 0xF6, 0xBD, 0x90, 0x31, 0x98, 0xC9, 0x09, 0x90, 0x02, 0xE9, 0x05] &&
    romSliceEq 0xBDF6 [0xA0, 0x0D, 0xD9, 0xE8, 0xBD, 0xF0, 0x04, 0x88, 0x10, 0xF8, 0x18, 0x60] &&
    (romWordAt 0xBDB2 == 0xBDF6) && (romWordAt 0xBDF9 == 0xBDE8) &&
    romByteAt 0xBDBD == 0x20 && romWordAt 0xBDBE == 0x8E04 := by
  native_decide

private theorem romSlice_partB_cert :
    romSliceEq 0x92B0
      [0xAC, 0x1F, 0x07, 0xD0, 0x05, 0xA0, 0x08, 0x8C, 0x1F, 0x07, 0x88, 0x98, 0x20, 0xC8, 0x92,
       0xCE, 0x1F, 0x07] := by
  native_decide

private theorem romSlice_partC1_cert :
    romSliceEq 0xC7A0 [0xB5, 0x16, 0x8D, 0xCB, 0x06, 0x38, 0xE9, 0x12] &&
    romSliceEq 0xC882 [0xA6, 0x08, 0xA9, 0x00, 0xB4, 0x16, 0xC0, 0x15, 0x90, 0x03, 0x98, 0xE9, 0x14] &&
    romSliceEq 0xC905 [0xB5, 0x16] &&
    romSliceEq 0xC998 [0xA9, 0x00, 0x95, 0x0F, 0x95, 0x16] &&
    romSliceEq 0xD9B7 [0x29, 0x01, 0x95, 0x16] &&
    romSliceEq 0xE02B [0x29, 0x01, 0x95, 0x16] := by
  native_decide

private theorem romSlice_partC2_cert :
    romSliceEq 0xC982 [0xB5, 0x16, 0x38, 0xE9, 0x24] &&
    romSliceEq 0xC26C [0xB5, 0x16, 0xC9, 0x15, 0xB0, 0x0D, 0xA8, 0xB5, 0xCF, 0x69, 0x08, 0x95, 0xCF,
                       0xA9, 0x01, 0x9D, 0xD8, 0x03, 0x98] &&
    romSliceEq 0x9740 [0xAD, 0x33, 0x07] &&
    romSliceEq 0x9C94 [0x29, 0xC0, 0x18, 0x2A, 0x2A, 0x2A, 0xC9, 0x03, 0xD0, 0x05, 0x8D, 0x43, 0x07,
                       0xA9, 0x00, 0x8D, 0x33, 0x07] &&
    romSliceEq 0x965F [0xA5, 0x00, 0x18, 0x65, 0x07] := by
  native_decide

private theorem toNat_toUInt8 (y : UInt8) : y.toNat.toUInt8 = y := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp [Nat.toUInt8, UInt8.ofNat]

private theorem u16_lo_hi_toNat (a b : UInt8) :
    (a.toUInt16 ||| (b.toUInt16 <<< 8)).toNat = a.toNat + b.toNat * 256 := by
  have h1 : (a.toUInt16 ||| (b.toUInt16 <<< 8)) = a.toUInt16 + (b.toUInt16 <<< 8) := by
    apply UInt16.eq_of_toBitVec_eq
    have hdisj : a.toUInt16.toBitVec &&& (b.toUInt16 <<< 8).toBitVec = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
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

private theorem u16_and_ff (tr : UInt16) : (tr &&& (0xFF : UInt16)) = tr.toUInt8.toUInt16 := by
  apply UInt16.toNat.inj
  rw [UInt16.toNat_and, UInt8.toNat_toUInt16, UInt16.toNat_toUInt8]
  change tr.toNat &&& 255 = tr.toNat % 256
  rw [Nat.and_two_pow_sub_one_eq_mod _ 8]

private theorem rol3_le_3_cert :
    ((List.range 256).all fun i =>
      let u := i.toUInt8
      let r1 := rolF (u &&& 0xC0) false
      let r2 := rolF r1.1 r1.2
      (rolF r2.1 r2.2).1.toNat ≤ 3) = true := by
  native_decide

private theorem rol3_le_3 (u : UInt8) :
    (let r1 := rolF (u &&& 0xC0) false; let r2 := rolF r1.1 r1.2; (rolF r2.1 r2.2).1.toNat ≤ 3) := by
  have h := List.all_eq_true.mp rol3_le_3_cert u.toNat (List.mem_range.mpr u.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  exact decide_eq_true_eq.mp h

private theorem and1_le_1_cert :
    ((List.range 256).all fun i => (i.toUInt8 &&& 1).toNat ≤ 1) = true := by
  native_decide

private theorem and1_le_1 (u : UInt8) : (u &&& 1).toNat ≤ 1 := by
  have h := List.all_eq_true.mp and1_le_1_cert u.toNat (List.mem_range.mpr u.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  exact decide_eq_true_eq.mp h

private theorem u8_stack_arith_cert :
    ((List.range 256).all fun i =>
      let u := i.toUInt8
      ((u - 2) + 1 == u - 1) && ((u - 2) + 2 == u) &&
      decide (stackAddr u < 0x2000) && decide (stackAddr u ≠ 0x4014) &&
      decide (stackAddr u ≠ 0x4015) && decide ((stackAddr u &&& 0x7FF).toNat ≠ 0x71F) &&
      decide ((stackAddr (u - 1) &&& 0x7FF).toNat ≠ (stackAddr u &&& 0x7FF).toNat) &&
      decide ((stackAddr u &&& 0x7FF).toNat < 2048)) = true := by
  native_decide

private theorem u8_stack_arith (u : UInt8) :
    (u - 2) + 1 = u - 1 ∧ (u - 2) + 2 = u ∧
    stackAddr u < 0x2000 ∧ stackAddr u ≠ 0x4014 ∧ stackAddr u ≠ 0x4015 ∧
    (stackAddr u &&& 0x7FF).toNat ≠ 0x71F ∧
    (stackAddr (u - 1) &&& 0x7FF).toNat ≠ (stackAddr u &&& 0x7FF).toNat ∧
    (stackAddr u &&& 0x7FF).toNat < 2048 := by
  have h := List.all_eq_true.mp u8_stack_arith_cert u.toNat (List.mem_range.mpr u.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem c27f_addr_cert :
    ((List.range 256).all fun i =>
      let u := i.toUInt8
      decide ((0xCF + u) ≠ (0x16 + u)) &&
      decide ((0x03D8 + u.toUInt16) < 0x2000) &&
      decide (((0x03D8 + u.toUInt16) &&& 0x7FF).toNat ≠ (0x16 + u).toNat)) = true := by
  native_decide

private theorem c27f_addr_props (u : UInt8) :
    (0xCF + u) ≠ (0x16 + u) ∧ (0x03D8 + u.toUInt16) < 0x2000 ∧
    ((0x03D8 + u.toUInt16) &&& 0x7FF).toNat ≠ (0x16 + u).toNat := by
  have h := List.all_eq_true.mp c27f_addr_cert u.toNat (List.mem_range.mpr u.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem sbc12_lt_6_cert :
    ((List.range 256).all fun i =>
      let u := i.toUInt8
      if 0x12 ≤ u.toNat ∧ u.toNat ≤ 0x17 then
        (u.toUInt16 + ((0x12 : UInt8) ^^^ 255).toUInt16 + 1).toUInt8.toNat < 6
      else true) = true := by
  native_decide

private theorem sbc12_lt_6 (u : UInt8) (h1 : 0x12 ≤ u.toNat) (h2 : u.toNat ≤ 0x17) :
    (u.toUInt16 + ((0x12 : UInt8) ^^^ 255).toUInt16 + 1).toUInt8.toNat < 6 := by
  have h := List.all_eq_true.mp sbc12_lt_6_cert u.toNat (List.mem_range.mpr u.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  simpa [h1, h2] using h

private theorem sbc14_bounds_cert :
    ((List.range 256).all fun i =>
      let u := i.toUInt8
      if 0x15 ≤ u.toNat ∧ u.toNat ≤ 0x35 then
        let s := (u.toUInt16 + ((0x14 : UInt8) ^^^ 255).toUInt16 + 1).toUInt8.toNat
        (1 ≤ s) && (s < 34) && (s == u.toNat - 20)
      else true) = true := by
  native_decide

private theorem sbc14_bounds (u : UInt8) (h1 : 0x15 ≤ u.toNat) (h2 : u.toNat ≤ 0x35) :
    let s := (u.toUInt16 + ((0x14 : UInt8) ^^^ 255).toUInt16 + 1).toUInt8.toNat
    1 ≤ s ∧ s < 34 ∧ s = u.toNat - 20 := by
  have h := List.all_eq_true.mp sbc14_bounds_cert u.toNat (List.mem_range.mpr u.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  have h' : (let s := (u.toUInt16 + ((0x14 : UInt8) ^^^ 255).toUInt16 + 1).toUInt8.toNat
      (decide (1 ≤ s) && decide (s < 34) && (s == u.toNat - 20)) = true) := by
    simpa [h1, h2] using h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  exact ⟨h'.1.1, h'.1.2, h'.2⟩

private theorem sbc24_lt_7_cert :
    ((List.range 256).all fun i =>
      let u := i.toUInt8
      if 0x24 ≤ u.toNat ∧ u.toNat ≤ 0x2A then
        (u.toUInt16 + ((0x24 : UInt8) ^^^ 255).toUInt16 + 1).toUInt8.toNat < 7
      else true) = true := by
  native_decide

private theorem sbc24_lt_7 (u : UInt8) (h1 : 0x24 ≤ u.toNat) (h2 : u.toNat ≤ 0x2A) :
    (u.toUInt16 + ((0x24 : UInt8) ^^^ 255).toUInt16 + 1).toUInt8.toNat < 7 := by
  have h := List.all_eq_true.mp sbc24_lt_7_cert u.toNat (List.mem_range.mpr u.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  simpa [h1, h2] using h

private theorem pred_le_7_cert :
    ((List.range 256).all fun i =>
      let u := i.toUInt8
      if 1 ≤ u.toNat ∧ u.toNat ≤ 8 then (u - 1).toNat ≤ 7 else true) = true := by
  native_decide

private theorem u8_pred_le_7 (u : UInt8) (h1 : 1 ≤ u.toNat) (h2 : u.toNat ≤ 8) :
    (u - 1).toNat ≤ 7 := by
  have h := List.all_eq_true.mp pred_le_7_cert u.toNat (List.mem_range.mpr u.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  simpa [h1, h2] using h

private theorem flag_ops_cert :
    ((List.range 256).all fun i =>
      let p := i.toUInt8
      ([false, true].all fun bz => [false, true].all fun bn =>
        ((setFlag (setFlag p Flag.Z bz) Flag.N bn &&& Flag.C != 0) == (p &&& Flag.C != 0)) &&
        ((setFlag p Flag.C bz &&& Flag.C != 0) == bz) &&
        ((setFlag (setFlag p Flag.Z bn) Flag.N bz &&& Flag.N != 0) == bz))) = true := by
  native_decide

private theorem c88f_target_0xC8E0_cert :
    ((List.range 34).all fun i => if siteTarget 0xC88F i = 0xC8E0 then i = 0 else true) = true := by
  native_decide

private theorem c88f_target_0xC965_cert :
    ((List.range 34).all fun i =>
      if siteTarget 0xC88F i = 0xC965 then 16 ≤ i ∧ i ≤ 22 else true) = true := by
  native_decide

private theorem c27f_target_0xC7A0_cert :
    ((List.range 55).all fun i =>
      if siteTarget 0xC27F i = 0xC7A0 then 0x12 ≤ i ∧ i ≤ 0x17 else true) = true := by
  native_decide

private theorem c88f_target_0xC8E0 (i : Nat) (hi : i < 34) (ht : siteTarget 0xC88F i = 0xC8E0) :
    i = 0 := by
  have h := List.all_eq_true.mp c88f_target_0xC8E0_cert i (List.mem_range.mpr hi)
  simpa [ht] using h

private theorem c88f_target_0xC965 (i : Nat) (hi : i < 34) (ht : siteTarget 0xC88F i = 0xC965) :
    16 ≤ i ∧ i ≤ 22 := by
  have h := List.all_eq_true.mp c88f_target_0xC965_cert i (List.mem_range.mpr hi)
  simpa [ht] using h

private theorem c27f_target_0xC7A0 (i : Nat) (hi : i < 55) (ht : siteTarget 0xC27F i = 0xC7A0) :
    0x12 ≤ i ∧ i ≤ 0x17 := by
  have h := List.all_eq_true.mp c27f_target_0xC7A0_cert i (List.mem_range.mpr hi)
  simpa [ht] using h

private theorem setNZ_C_pres (p v : UInt8) : (setNZ p v &&& Flag.C != 0) = (p &&& Flag.C != 0) := by
  have h := List.all_eq_true.mp flag_ops_cert p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  have hbz := List.all_eq_true.mp h (v == 0) (by cases (v == 0) <;> simp)
  have hbn := List.all_eq_true.mp hbz (v &&& 128 != 0) (by cases (v &&& 128 != 0) <;> simp)
  simp only [Bool.and_eq_true, beq_iff_eq] at hbn
  exact hbn.1.1

private theorem setFlag_C_test (p : UInt8) (b : Bool) : (setFlag p Flag.C b &&& Flag.C != 0) = b := by
  have h := List.all_eq_true.mp flag_ops_cert p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  have hbz := List.all_eq_true.mp h b (by cases b <;> simp)
  have hbn := List.all_eq_true.mp hbz false (by simp)
  simp only [Bool.and_eq_true, beq_iff_eq] at hbn
  exact hbn.1.2

private theorem setNZ_N_test (p v : UInt8) : (setNZ p v &&& Flag.N != 0) = (v &&& 0x80 != 0) := by
  have h := List.all_eq_true.mp flag_ops_cert p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  have hbz := List.all_eq_true.mp h (v &&& 0x80 != 0) (by cases (v &&& 0x80 != 0) <;> simp)
  have hbn := List.all_eq_true.mp hbz (v == 0) (by cases (v == 0) <;> simp)
  simp only [Bool.and_eq_true, beq_iff_eq] at hbn
  exact hbn.2

private theorem ne_4015_of_ge_8000 {a : UInt16} (ha : a ≥ 0x8000) : a ≠ 0x4015 := by
  intro h; subst h; contradiction

private theorem ne_4015_of_lt_2000 {a : UInt16} (ha : a < 0x2000) : a ≠ 0x4015 := by
  intro h; subst h; contradiction

private theorem ne_4014_of_lt_2000 {a : UInt16} (ha : a < 0x2000) : a ≠ 0x4014 := by
  intro h; subst h; contradiction

private theorem isPpuCtrl_of_lt_2000 {a : UInt16} (ha : a < 0x2000) : isPpuCtrl a = false := by
  have h1 : ¬ (0x2000 ≤ a ∧ a < 0x4000) := by
    intro ⟨hge, _⟩
    have := UInt16.le_iff_toNat_le.mp hge
    have := UInt16.lt_iff_toNat_lt.mp ha
    omega
  simp [isPpuCtrl, decide_eq_false h1]

private theorem u8_toUInt16_lt_2000 (x : UInt8) : x.toUInt16 < 0x2000 := by
  have := x.toNat_lt
  exact UInt16.lt_iff_toNat_lt.mpr (by rw [UInt8.toNat_toUInt16]; change x.toNat < 8192; omega)

private theorem u8_toUInt16_and_7FF (x : UInt8) : (x.toUInt16 &&& 0x7FF).toNat = x.toNat := by
  have hx := x.toNat_lt
  rw [UInt16.toNat_and, UInt8.toNat_toUInt16]
  change (x.toNat &&& (2 ^ 11 - 1)) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod _ 11]
  exact Nat.mod_eq_of_lt (by omega)

private theorem ram_get!_set!_ne (ram : ByteArray) (hsz : ram.size = 2048) (i j : Nat)
    (v : UInt8) (hj : j < 2048) (hne : i ≠ j) :
    (ram.set! i v).get! j = ram.get! j := by
  have hj_sz : j < ram.size := by rw [hsz]; exact hj
  have hj' : j < (ram.set! i v).size := by rw [ByteArray.size_set!]; exact hj_sz
  change (ram.set! i v).data[j]! = ram.data[j]!
  rw [getElem!_pos (ram.set! i v).data j hj', getElem!_pos ram.data j hj_sz]
  exact ByteArray.getElem_set!_ne ram i j v hne hj_sz

private theorem ram_get!_set!_eq (ram : ByteArray) (hsz : ram.size = 2048) (i : Nat)
    (v : UInt8) (hi : i < 2048) :
    (ram.set! i v).get! i = v := by
  have hi_sz : i < ram.size := by rw [hsz]; exact hi
  have hi' : i < (ram.set! i v).size := by rw [ByteArray.size_set!]; exact hi_sz
  have h : (ram.set! i v)[i]'hi' = v := by
    simpa using ByteArray.getElem_set! ram i i v hi_sz hi_sz
  change (ram.set! i v).data[i]! = v
  rw [getElem!_pos (ram.set! i v).data i hi']
  exact h

/-! ## Section 2: Clean Single-Tick `LocalClean` Infrastructure -/

private theorem ppu3pre_frozen (n : Nes) : (ppu3pre n).frozen = n.frozen := by
  rw [ppu3pre, Ppu_tick_frozen, Ppu_tick_frozen]

private theorem ppu3pre_dmaPending (n : Nes) : (ppu3pre n).dmaPending = n.dmaPending := by
  rw [ppu3pre, Ppu_tick_dmaPending, Ppu_tick_dmaPending]

private theorem rawRead_frozen_ne (n : Nes) (a : UInt16) (ha : a ≠ 0x4015) :
    (rawRead n a).fst.frozen = n.frozen := by
  dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_frozen]
    have h1 := readCpu_frozen_ne (ppu3pre (apuTick n)) a ha; rw [hrc] at h1
    simpa [ppu3pre_frozen, apuTick] using h1

private theorem rawRead_dmaPending (n : Nes) (a : UInt16) :
    (rawRead n a).fst.dmaPending = n.dmaPending := by
  dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_dmaPending]
    have h1 := readCpu_dmaPending (ppu3pre (apuTick n)) a; rw [hrc] at h1
    simpa [ppu3pre_dmaPending, apuTick] using h1

private theorem busRead_frozen_ne (n : Nes) (hd : n.dmaPending = false) (a : UInt16) (ha : a ≠ 0x4015) :
    (busRead n a).fst.frozen = n.frozen := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]
  exact rawRead_frozen_ne n a ha

private theorem busRead_dmaPending_pres (n : Nes) (hd : n.dmaPending = false) (a : UInt16) :
    (busRead n a).fst.dmaPending = false := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]
  rw [rawRead_dmaPending, hd]

private theorem rawWrite_frozen_ne (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4015) :
    (rawWrite n a v).frozen = n.frozen := by
  rw [rawWrite]; dsimp [poll]
  rw [Ppu_tick_frozen, writeCpu_frozen_ne _ a v ha, ppu3pre_frozen]; rfl

private theorem rawWrite_dmaPending_ne (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4014) :
    (rawWrite n a v).dmaPending = n.dmaPending := by
  rw [rawWrite]; dsimp [poll]
  rw [Ppu_tick_dmaPending, writeCpu_dmaPending_ne _ a v ha, ppu3pre_dmaPending]; rfl

private def SpM {α : Type} (f : M α) : Prop := ∀ n : Nes, (f.run n).2.s = n.s
private theorem SpM.pure {α} (a : α) : SpM (Pure.pure a : M α) := fun _ => rfl
private theorem SpM.get : SpM (MonadState.get : M Nes) := fun _ => rfl
private theorem SpM.bind {α β} {f : M α} {g : α → M β} (hf : SpM f) (hg : ∀ a, SpM (g a)) :
    SpM (f >>= g) := fun n => by rw [StateT.run_bind]; exact (hg _ _).trans (hf n)
private theorem SpM.modify {f : Nes → Nes} (hf : ∀ n, (f n).s = n.s) : SpM (modify f) := hf
private theorem SpM.ite {α} {c : Prop} [Decidable c] {f g : M α} (hf : SpM f) (hg : SpM g) :
    SpM (if c then f else g) := fun n => by split; exact hf n; exact hg n

private theorem addr_spM (md : Mode) : SpM (addr md) := by
  have hrd : ∀ a, SpM (rd a) := fun a n => busRead_s n a
  have hfetch : SpM fetch := fun n => fetch_run_s n
  have hsetTa : ∀ a, SpM (setTa a) := fun _ => SpM.modify fun _ => rfl
  have hsetRm : ∀ v, SpM (setRm v) := fun _ => SpM.modify fun _ => rfl
  have hrdM : ∀ a, SpM (rdM a) := fun a => SpM.bind (hrd a) fun v => hsetRm v
  have hgetTa : SpM getTa := SpM.bind SpM.get fun _ => SpM.pure _
  have hmAbw : SpM mAbw := SpM.bind hfetch fun _ => SpM.bind hfetch fun _ => hsetTa _
  have hmAbsIdx : ∀ i fix, SpM (mAbsIdx i fix) := fun i fix => by
    unfold mAbsIdx
    exact SpM.bind hfetch fun _ => SpM.bind hfetch fun _ => SpM.bind (hrdM _) fun _ =>
      SpM.ite (SpM.bind (hsetTa _) fun _ => SpM.ite (hrdM _) (SpM.pure ())) (hsetTa _)
  have hmIxw : SpM mIxw := by
    unfold mIxw
    exact SpM.bind hfetch fun _ => SpM.bind (hrdM _) fun _ => SpM.bind SpM.get fun _ =>
      SpM.bind (hrd _) fun _ => SpM.bind (hrd _) fun _ => hsetTa _
  have hmIy : ∀ fix, SpM (mIy fix) := fun fix => by
    unfold mIy
    exact SpM.bind hfetch fun _ => SpM.bind (hrd _) fun _ => SpM.bind SpM.get fun _ =>
      SpM.bind (hrd _) fun _ => SpM.bind (hrdM _) fun _ =>
      SpM.ite (SpM.bind (hsetTa _) fun _ => SpM.ite (hrdM _) (SpM.pure ())) (hsetTa _)
  have hmZi : ∀ i, SpM (mZi i) := fun i =>
    SpM.bind hfetch fun _ => SpM.bind (hrdM _) fun _ => hsetTa _
  cases md <;> unfold addr
  · exact SpM.bind hmAbw fun _ => SpM.bind hgetTa hrdM
  · exact hmAbw
  · exact SpM.bind SpM.get fun _ => hrdM _
  · exact SpM.bind SpM.get fun _ => SpM.bind (hmAbsIdx _ false) fun _ => SpM.bind hgetTa hrdM
  · exact SpM.bind SpM.get fun _ => hmAbsIdx _ true
  · exact SpM.bind SpM.get fun _ => hmAbsIdx _ false
  · exact SpM.bind SpM.get fun _ => SpM.bind (hmAbsIdx _ false) fun _ => SpM.bind hgetTa hrdM
  · exact SpM.bind SpM.get fun _ => hmAbsIdx _ true
  · exact SpM.bind SpM.get fun _ => hmAbsIdx _ false
  · exact SpM.bind hfetch hsetRm
  · exact SpM.bind SpM.get fun _ => hrdM _
  · exact SpM.bind hfetch fun _ => SpM.bind hfetch fun _ => SpM.bind (hrd _) fun _ =>
      SpM.bind (hrd _) fun _ => hsetTa _
  · exact SpM.bind hmIxw fun _ => SpM.bind hgetTa hrdM
  · exact hmIxw
  · exact SpM.bind (hmIy false) fun _ => SpM.bind hgetTa hrdM
  · exact hmIy true
  · exact hmIy false
  · exact SpM.bind hfetch fun _ => hsetTa _
  · exact SpM.bind hfetch fun _ => SpM.bind (hsetTa _) fun _ => SpM.bind hgetTa hrdM
  · exact SpM.bind hfetch fun _ => hsetTa _
  · exact SpM.bind SpM.get fun _ => SpM.bind (hmZi _) fun _ => SpM.bind hgetTa hrdM
  · exact SpM.bind SpM.get fun _ => hmZi _
  · exact SpM.bind SpM.get fun _ => SpM.bind (hmZi _) fun _ => SpM.bind hgetTa hrdM
  · exact SpM.bind SpM.get fun _ => hmZi _

private def DmaFalseM {α : Type} (f : M α) : Prop :=
  ∀ n : Nes, n.dmaPending = false → (f.run n).2.dmaPending = false
private theorem DmaFalseM.pure {α} (a : α) : DmaFalseM (Pure.pure a : M α) := fun _ h => h
private theorem DmaFalseM.get : DmaFalseM (MonadState.get : M Nes) := fun _ h => h
private theorem DmaFalseM.bind {α β} {f : M α} {g : α → M β} (hf : DmaFalseM f) (hg : ∀ a, DmaFalseM (g a)) :
    DmaFalseM (f >>= g) := fun n hn => by rw [StateT.run_bind]; exact hg _ _ (hf n hn)
private theorem DmaFalseM.modify {f : Nes → Nes} (hf : ∀ n, n.dmaPending = false → (f n).dmaPending = false) :
    DmaFalseM (modify f) := hf
private theorem DmaFalseM.ite {α} {c : Prop} [Decidable c] {f g : M α} (hf : DmaFalseM f) (hg : DmaFalseM g) :
    DmaFalseM (if c then f else g) := fun n hn => by split; exact hf n hn; exact hg n hn

private theorem addr_dmaPending_false (md : Mode) : DmaFalseM (addr md) := by
  have hrd : ∀ a, DmaFalseM (rd a) := fun a n hd => busRead_dmaPending_pres n hd a
  have hfetch : DmaFalseM fetch := fun n hd => busRead_dmaPending_pres { n with pc := n.pc + 1 } hd n.pc
  have hsetTa : ∀ a, DmaFalseM (setTa a) := fun _ => DmaFalseM.modify fun _ h => h
  have hsetRm : ∀ v, DmaFalseM (setRm v) := fun _ => DmaFalseM.modify fun _ h => h
  have hrdM : ∀ a, DmaFalseM (rdM a) := fun a => DmaFalseM.bind (hrd a) fun v => hsetRm v
  have hgetTa : DmaFalseM getTa := DmaFalseM.bind DmaFalseM.get fun _ => DmaFalseM.pure _
  have hmAbw : DmaFalseM mAbw := DmaFalseM.bind hfetch fun _ => DmaFalseM.bind hfetch fun _ => hsetTa _
  have hmAbsIdx : ∀ i fix, DmaFalseM (mAbsIdx i fix) := fun i fix => by
    unfold mAbsIdx
    exact DmaFalseM.bind hfetch fun _ => DmaFalseM.bind hfetch fun _ => DmaFalseM.bind (hrdM _) fun _ =>
      DmaFalseM.ite (DmaFalseM.bind (hsetTa _) fun _ => DmaFalseM.ite (hrdM _) (DmaFalseM.pure ())) (hsetTa _)
  have hmIxw : DmaFalseM mIxw := by
    unfold mIxw
    exact DmaFalseM.bind hfetch fun _ => DmaFalseM.bind (hrdM _) fun _ => DmaFalseM.bind DmaFalseM.get fun _ =>
      DmaFalseM.bind (hrd _) fun _ => DmaFalseM.bind (hrd _) fun _ => hsetTa _
  have hmIy : ∀ fix, DmaFalseM (mIy fix) := fun fix => by
    unfold mIy
    exact DmaFalseM.bind hfetch fun _ => DmaFalseM.bind (hrd _) fun _ => DmaFalseM.bind DmaFalseM.get fun _ =>
      DmaFalseM.bind (hrd _) fun _ => DmaFalseM.bind (hrdM _) fun _ =>
      DmaFalseM.ite (DmaFalseM.bind (hsetTa _) fun _ => DmaFalseM.ite (hrdM _) (DmaFalseM.pure ())) (hsetTa _)
  have hmZi : ∀ i, DmaFalseM (mZi i) := fun i =>
    DmaFalseM.bind hfetch fun _ => DmaFalseM.bind (hrdM _) fun _ => hsetTa _
  cases md <;> unfold addr
  · exact DmaFalseM.bind hmAbw fun _ => DmaFalseM.bind hgetTa hrdM
  · exact hmAbw
  · exact DmaFalseM.bind DmaFalseM.get fun _ => hrdM _
  · exact DmaFalseM.bind DmaFalseM.get fun _ => DmaFalseM.bind (hmAbsIdx _ false) fun _ => DmaFalseM.bind hgetTa hrdM
  · exact DmaFalseM.bind DmaFalseM.get fun _ => hmAbsIdx _ true
  · exact DmaFalseM.bind DmaFalseM.get fun _ => hmAbsIdx _ false
  · exact DmaFalseM.bind DmaFalseM.get fun _ => DmaFalseM.bind (hmAbsIdx _ false) fun _ => DmaFalseM.bind hgetTa hrdM
  · exact DmaFalseM.bind DmaFalseM.get fun _ => hmAbsIdx _ true
  · exact DmaFalseM.bind DmaFalseM.get fun _ => hmAbsIdx _ false
  · exact DmaFalseM.bind hfetch hsetRm
  · exact DmaFalseM.bind DmaFalseM.get fun _ => hrdM _
  · exact DmaFalseM.bind hfetch fun _ => DmaFalseM.bind hfetch fun _ => DmaFalseM.bind (hrd _) fun _ =>
      DmaFalseM.bind (hrd _) fun _ => hsetTa _
  · exact DmaFalseM.bind hmIxw fun _ => DmaFalseM.bind hgetTa hrdM
  · exact hmIxw
  · exact DmaFalseM.bind (hmIy false) fun _ => DmaFalseM.bind hgetTa hrdM
  · exact hmIy true
  · exact hmIy false
  · exact DmaFalseM.bind hfetch fun _ => hsetTa _
  · exact DmaFalseM.bind hfetch fun _ => DmaFalseM.bind (hsetTa _) fun _ => DmaFalseM.bind hgetTa hrdM
  · exact DmaFalseM.bind hfetch fun _ => hsetTa _
  · exact DmaFalseM.bind DmaFalseM.get fun _ => DmaFalseM.bind (hmZi _) fun _ => DmaFalseM.bind hgetTa hrdM
  · exact DmaFalseM.bind DmaFalseM.get fun _ => hmZi _
  · exact DmaFalseM.bind DmaFalseM.get fun _ => DmaFalseM.bind (hmZi _) fun _ => DmaFalseM.bind hgetTa hrdM
  · exact DmaFalseM.bind DmaFalseM.get fun _ => hmZi _

private theorem setTa_frozen (a : UInt16) (s : Nes) : ((setTa a).run s).2.frozen = s.frozen := rfl
private theorem setTa_dma (a : UInt16) (s : Nes) : ((setTa a).run s).2.dmaPending = s.dmaPending := rfl
private theorem setTa_prg (a : UInt16) (s : Nes) : ((setTa a).run s).2.prg = s.prg := rfl
private theorem setTa_ta (a : UInt16) (s : Nes) : ((setTa a).run s).2.ta = a := rfl
private theorem setTa_rm (a : UInt16) (s : Nes) : ((setTa a).run s).2.rm = s.rm := rfl
private theorem setTa_ram (a : UInt16) (s : Nes) : ((setTa a).run s).2.ram = s.ram := rfl
private theorem setRm_frozen (v : UInt8) (s : Nes) : ((setRm v).run s).2.frozen = s.frozen := rfl
private theorem setRm_rm (v : UInt8) (s : Nes) : ((setRm v).run s).2.rm = v := rfl
private theorem setRm_ta (v : UInt8) (s : Nes) : ((setRm v).run s).2.ta = s.ta := rfl
private theorem getTa_run (s : Nes) : getTa.run s = (s.ta, s) := rfl

private theorem fetch_clean (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hf : n.frozen = false) (hd : n.dmaPending = false) :
    (fetch.run n).1 = romByteAt n.pc ∧
    (fetch.run n).2.pc = n.pc + 1 ∧
    (fetch.run n).2.prg = smbPrg ∧
    (fetch.run n).2.frozen = false ∧
    (fetch.run n).2.dmaPending = false := by
  refine ⟨fetch_eq_romByteAt n hpc hprg, fetch_run_pc n, (fetch_run_prg n).trans hprg, ?_, ?_⟩
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.frozen = false
    rw [busRead_frozen_ne { n with pc := n.pc + 1 } hd n.pc (ne_4015_of_ge_8000 hpc)]; exact hf
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.dmaPending = false
    exact busRead_dmaPending_pres { n with pc := n.pc + 1 } hd n.pc

private theorem rdM_frozen_ne (n : Nes) (hd : n.dmaPending = false) (hf : n.frozen = false)
    (a : UInt16) (ha : a ≠ 0x4015) : ((rdM a).run n).2.frozen = false := by
  change (busRead n a).1.frozen = false
  rw [busRead_frozen_ne n hd a ha]; exact hf

private theorem postFetch_mode_base (n : Nes) (md : Mode) (hprg : n.prg = smbPrg) (hd : n.dmaPending = false) :
    let s1 := ((addr md).run (fetch.run n).2).2
    s1.pc = n.pc + modeLength md ∧ s1.a = n.a ∧ s1.x = n.x ∧ s1.y = n.y ∧
    s1.p = n.p ∧ s1.s = n.s ∧ s1.ram = n.ram ∧ s1.prg = smbPrg ∧ s1.dmaPending = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [addr_pcM, fetch_run_pc, UInt16.add_assoc]
    have hdm : 1 + modePcDelta md = modeLength md := by cases md <;> rfl
    rw [hdm]
  · rw [addr_run_a, fetch_run_a]
  · rw [addr_run_x, fetch_run_x]
  · rw [addr_run_y, fetch_run_y]
  · rw [addr_run_p, fetch_run_p]
  · rw [addr_spM, fetch_run_s]
  · rw [addr_run_ram, fetch_run_ram]
  · rw [addr_prg, fetch_run_prg, hprg]
  · exact addr_dmaPending_false md _ (busRead_dmaPending_pres { n with pc := n.pc + 1 } hd n.pc)

private theorem postFetch_imp_frozen (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) :
    ((addr .imp).run (fetch.run n).2).2.frozen = false ∧
    ((addr .acc).run (fetch.run n).2).2.frozen = false := by
  rcases hft : fetch.run n with ⟨_, s1⟩
  have hf1 := fetch_clean n hc.1 hpc0 hc.2.1 hc.2.2.1
  rw [hft] at hf1
  have hfz : ((addr .imp).run s1).2.frozen = false := by
    rw [addr, StateT.run_bind, bindId, StateT.run_get, pureId]
    exact rdM_frozen_ne s1 hf1.2.2.2.2 hf1.2.2.2.1 s1.pc (by rw [hf1.2.1]; exact ne_4015_of_ge_8000 hpc1)
  exact ⟨hfz, hfz⟩

private theorem postFetch_imm_rel_frozen (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) :
    ((addr .imm).run (fetch.run n).2).2.frozen = false ∧
    ((addr .imm).run (fetch.run n).2).2.rm = romByteAt (n.pc + 1) ∧
    ((addr .rel).run (fetch.run n).2).2.frozen = false ∧
    ((addr .rel).run (fetch.run n).2).2.ta = signExtend (romByteAt (n.pc + 1)) := by
  rcases hft1 : fetch.run n with ⟨_, s1⟩
  have hf1 := fetch_clean n hc.1 hpc0 hc.2.1 hc.2.2.1
  rw [hft1] at hf1
  rcases hft2 : fetch.run s1 with ⟨o2, s2⟩
  have hf2 := fetch_clean s1 hf1.2.2.1 (by rw [hf1.2.1]; exact hpc1) hf1.2.2.2.1 hf1.2.2.2.2
  rw [hft2] at hf2
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((setRm (fetch.run s1).1).run (fetch.run s1).2).2.frozen = false
    rw [hft2, setRm_frozen]; exact hf2.2.2.2.1
  · change ((setRm (fetch.run s1).1).run (fetch.run s1).2).2.rm = _
    rw [hft2, setRm_rm, hf2.1, hf1.2.1]
  · change ((setTa _).run (fetch.run s1).2).2.frozen = false
    rw [hft2, setTa_frozen]; exact hf2.2.2.2.1
  · have hrel := addr_rel_ta s1
    rw [hft2, hf2.1, hf1.2.1] at hrel
    exact hrel

private theorem postFetch_abw_frozen (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) :
    ((addr .abw).run (fetch.run n).2).2.frozen = false := by
  obtain ⟨_, s1, hft1⟩ : ∃ o1 s1, fetch.run n = (o1, s1) := ⟨_, _, rfl⟩
  have h1_snd : (fetch.run n).2 = s1 := by rw [hft1]
  have hf1 := fetch_clean n hc.1 hpc0 hc.2.1 hc.2.2.1
  rw [hft1] at hf1
  obtain ⟨_, s2, hft2⟩ : ∃ o2 s2, fetch.run s1 = (o2, s2) := ⟨_, _, rfl⟩
  have hf2 := fetch_clean s1 hf1.2.2.1 (by rw [hf1.2.1]; exact hpc1) hf1.2.2.2.1 hf1.2.2.2.2
  rw [hft2] at hf2
  obtain ⟨_, s3, hft3⟩ : ∃ o3 s3, fetch.run s2 = (o3, s3) := ⟨_, _, rfl⟩
  have hf3 := fetch_clean s2 hf2.2.2.1 (by rw [hf2.2.1, hf1.2.1, UInt16.add_assoc]; exact hpc2)
    hf2.2.2.2.1 hf2.2.2.2.2
  rw [hft3] at hf3
  change (mAbw.run (fetch.run n).2).2.frozen = false
  rw [h1_snd]
  unfold mAbw
  rw [StateT.run_bind, bindId, hft2]; dsimp only
  rw [StateT.run_bind, bindId, hft3]; dsimp only
  rw [setTa_frozen]
  exact hf3.2.2.2.1

private theorem postFetch_abr_ram_clean (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hram : romWordAt (n.pc + 1) < 0x2000) :
    let s1 := ((addr .abr).run (fetch.run n).2).2
    s1.ta = romWordAt (n.pc + 1) ∧
    s1.rm = n.ram.get! (romWordAt (n.pc + 1) &&& 0x7FF).toNat ∧
    s1.frozen = false := by
  have hta := postFetch_addr_abr_ta n hc.1 hpc0 (by simpa [modeLength] using hlt)
  have hf1 := fetch_clean n hc.1 hpc0 hc.2.1 hc.2.2.1
  have hrm : ((addr .abr).run (fetch.run n).2).2.rm = n.ram.get! (romWordAt (n.pc + 1) &&& 0x7FF).toNat := by
    simpa [fetch_run_pc, fetch_run_ram] using
      addr_abr_rm_ram (fetch.run n).2 hf1.2.2.1 (by rw [hf1.2.1]; exact hpc1)
        (by rw [hf1.2.1, UInt16.add_assoc]; exact hpc2) (by rw [hf1.2.1]; exact hram)
  have hfz_abw : ((addr .abw).run (fetch.run n).2).2.frozen = false :=
    postFetch_abw_frozen n hc hpc0 hpc1 hpc2
  have hd_abw : ((addr .abw).run (fetch.run n).2).2.dmaPending = false :=
    addr_dmaPending_false .abw _ hf1.2.2.2.2
  have hta_abw : ((addr .abw).run (fetch.run n).2).2.ta = romWordAt (n.pc + 1) :=
    postFetch_addr_abw_ta n hc.1 hpc0 (by simpa [modeLength] using hlt)
  obtain ⟨m1, hm1⟩ : ∃ m1, (addr .abw).run (fetch.run n).2 = m1 := ⟨_, rfl⟩
  have hfz : ((addr .abr).run (fetch.run n).2).2.frozen = false := by
    have hbind : addr .abr = (addr .abw >>= fun _ => do let a ← getTa; rdM a) := rfl
    rw [hbind, StateT.run_bind, bindId, hm1]
    rw [StateT.run_bind, bindId, getTa_run]
    exact rdM_frozen_ne m1.2 (by rw [← hm1]; exact hd_abw) (by rw [← hm1]; exact hfz_abw) m1.2.ta
      (by rw [← hm1, hta_abw]; exact ne_4015_of_lt_2000 hram)
  exact ⟨hta, hrm, hfz⟩

private theorem postFetch_zpr_clean (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) :
    let s1 := ((addr .zpr).run (fetch.run n).2).2
    s1.rm = n.ram.get! (romByteAt (n.pc + 1)).toNat ∧ s1.frozen = false := by
  obtain ⟨_, s1, hft1⟩ : ∃ o1 s1, fetch.run n = (o1, s1) := ⟨_, _, rfl⟩
  have h1_snd : (fetch.run n).2 = s1 := by rw [hft1]
  have hf1 := fetch_clean n hc.1 hpc0 hc.2.1 hc.2.2.1
  rw [hft1] at hf1
  obtain ⟨z, s2, hft2⟩ : ∃ z s2, fetch.run s1 = (z, s2) := ⟨_, _, rfl⟩
  have hf2 := fetch_clean s1 hf1.2.2.1 (by rw [hf1.2.1]; exact hpc1) hf1.2.2.2.1 hf1.2.2.2.2
  rw [hft2] at hf2
  have h1ram : s1.ram = n.ram := by rw [← h1_snd, fetch_run_ram]
  have h2ram : s2.ram = n.ram := by
    calc s2.ram = (fetch.run s1).2.ram := by rw [hft2]
    _ = s1.ram := fetch_run_ram s1
    _ = n.ram := h1ram
  have hz : z = romByteAt (n.pc + 1) := hf2.1.trans (congrArg romByteAt hf1.2.1)
  have hlt2 : z.toUInt16 < 0x2000 := u8_toUInt16_lt_2000 z
  have hfz_set : ((setTa z.toUInt16).run s2).2.frozen = false := by rw [setTa_frozen]; exact hf2.2.2.2.1
  have hd_set : ((setTa z.toUInt16).run s2).2.dmaPending = false := by rw [setTa_dma]; exact hf2.2.2.2.2
  have hram_set : ((setTa z.toUInt16).run s2).2.ram = n.ram := by rw [setTa_ram, h2ram]
  obtain ⟨m, hm⟩ : ∃ m, (setTa z.toUInt16).run s2 = m := ⟨_, rfl⟩
  have hbind : addr .zpr = (do let z ← fetch; setTa z.toUInt16; let a ← getTa; rdM a) := rfl
  change ((addr .zpr).run (fetch.run n).2).2.rm = _ ∧ ((addr .zpr).run (fetch.run n).2).2.frozen = false
  rw [h1_snd, hbind, StateT.run_bind, bindId, hft2]; dsimp only
  rw [StateT.run_bind, bindId, hm]
  rw [StateT.run_bind, bindId, getTa_run]
  have hm_ta : m.2.ta = z.toUInt16 := by rw [← hm]; rfl
  have hm_ram : m.2.ram = n.ram := by rw [← hm]; exact hram_set
  refine ⟨?_, ?_⟩
  · change (busRead m.2 m.2.ta).2 = _
    rw [hm_ta, busRead_ram_val _ _ hlt2, hm_ram, hz, u8_toUInt16_and_7FF]
  · exact rdM_frozen_ne m.2 (by rw [← hm]; exact hd_set) (by rw [← hm]; exact hfz_set) m.2.ta
      (by rw [hm_ta]; exact ne_4015_of_lt_2000 hlt2)

private theorem postFetch_zxw_clean (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hlt : n.pc.toNat + 2 < 65536) :
    let s1 := ((addr .zxw).run (fetch.run n).2).2
    s1.ta = (romByteAt (n.pc + 1) + n.x).toUInt16 ∧ s1.frozen = false := by
  have hta : ((addr .zxw).run (fetch.run n).2).2.ta = (romByteAt (n.pc + 1) + n.x).toUInt16 :=
    postFetch_addr_zxw_ta n hc.1 hpc0 (by simpa [modeLength] using hlt)
  obtain ⟨_, s1, hft1⟩ : ∃ o1 s1, fetch.run n = (o1, s1) := ⟨_, _, rfl⟩
  have h1_snd : (fetch.run n).2 = s1 := by rw [hft1]
  have hf1 := fetch_clean n hc.1 hpc0 hc.2.1 hc.2.2.1
  rw [hft1] at hf1
  obtain ⟨z, s2, hft2⟩ : ∃ z s2, fetch.run s1 = (z, s2) := ⟨_, _, rfl⟩
  have hf2 := fetch_clean s1 hf1.2.2.1 (by rw [hf1.2.1]; exact hpc1) hf1.2.2.2.1 hf1.2.2.2.2
  rw [hft2] at hf2
  obtain ⟨m, hm⟩ : ∃ m, (rdM z.toUInt16).run s2 = m := ⟨_, rfl⟩
  have hm_fz : m.2.frozen = false := by
    rw [← hm]; exact rdM_frozen_ne s2 hf2.2.2.2.2 hf2.2.2.2.1 z.toUInt16
      (ne_4015_of_lt_2000 (u8_toUInt16_lt_2000 z))
  have hfz : ((addr .zxw).run (fetch.run n).2).2.frozen = false := by
    have hbind : addr .zxw = (do let s ← get; mZi s.x) := rfl
    rw [h1_snd, hbind, StateT.run_bind, bindId, StateT.run_get, pureId]
    unfold mZi
    rw [StateT.run_bind, bindId, hft2]; dsimp only
    rw [StateT.run_bind, bindId, hm]
    rw [setTa_frozen]
    exact hm_fz
  exact ⟨hta, hfz⟩

private theorem postFetch_zxr_clean (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hlt : n.pc.toNat + 2 < 65536) :
    let s1 := ((addr .zxr).run (fetch.run n).2).2
    s1.rm = n.ram.get! (romByteAt (n.pc + 1) + n.x).toNat ∧ s1.frozen = false := by
  have hzx := postFetch_zxw_clean n hc hpc0 hpc1 hlt
  have hbm := postFetch_mode_base n .zxw hc.1 hc.2.2.1
  obtain ⟨m, hm⟩ : ∃ m, (addr .zxw).run (fetch.run n).2 = m := ⟨_, rfl⟩
  rw [hm] at hzx hbm
  have hlt2 : (romByteAt (n.pc + 1) + n.x).toUInt16 < 0x2000 := u8_toUInt16_lt_2000 _
  have hbind : addr .zxr = (addr .zxw >>= fun _ => do let a ← getTa; rdM a) := rfl
  change ((addr .zxr).run (fetch.run n).2).2.rm = _ ∧ ((addr .zxr).run (fetch.run n).2).2.frozen = false
  rw [hbind, StateT.run_bind, bindId, hm]
  rw [StateT.run_bind, bindId, getTa_run]
  refine ⟨?_, ?_⟩
  · change (busRead m.2 m.2.ta).2 = _
    rw [hzx.1, busRead_ram_val _ _ hlt2, hbm.2.2.2.2.2.2.1, u8_toUInt16_and_7FF]
  · exact rdM_frozen_ne m.2 hbm.2.2.2.2.2.2.2.2 hzx.2 m.2.ta
      (by rw [hzx.1]; exact ne_4015_of_lt_2000 hlt2)

private theorem postFetch_axw_ram_clean (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hhi : (romByteAt (n.pc + 2)).toNat < 0x1F) :
    let s1 := ((addr .axw).run (fetch.run n).2).2
    s1.ta = romWordAt (n.pc + 1) + n.x.toUInt16 ∧ s1.frozen = false := by
  have hta := postFetch_addr_absX_ta n .axw (Or.inl rfl) hc.1 hpc0 (by simpa [modeLength] using hlt)
  obtain ⟨_, s1, hft1⟩ : ∃ o1 s1, fetch.run n = (o1, s1) := ⟨_, _, rfl⟩
  have h1_snd : (fetch.run n).2 = s1 := by rw [hft1]
  have hf1 := fetch_clean n hc.1 hpc0 hc.2.1 hc.2.2.1
  rw [hft1] at hf1
  obtain ⟨lo, s2, hft2⟩ : ∃ lo s2, fetch.run s1 = (lo, s2) := ⟨_, _, rfl⟩
  have hf2 := fetch_clean s1 hf1.2.2.1 (by rw [hf1.2.1]; exact hpc1) hf1.2.2.2.1 hf1.2.2.2.2
  rw [hft2] at hf2
  obtain ⟨hi, s3, hft3⟩ : ∃ hi s3, fetch.run s2 = (hi, s3) := ⟨_, _, rfl⟩
  have hf3 := fetch_clean s2 hf2.2.2.1 (by rw [hf2.2.1, hf1.2.1, UInt16.add_assoc]; exact hpc2)
    hf2.2.2.2.1 hf2.2.2.2.2
  rw [hft3] at hf3
  have h1x : s1.x = n.x := by rw [← h1_snd, fetch_run_x]
  have hhi_eq : hi = romByteAt (n.pc + 2) :=
    hf3.1.trans (congrArg romByteAt (hf2.2.1.trans (by rw [hf1.2.1, UInt16.add_assoc]; rfl)))
  let tr : UInt16 := lo.toUInt16 + n.x.toUInt16
  let ta1 : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
  have hlt2000 : ta1 < 0x2000 := by
    dsimp only [ta1]
    rw [hhi_eq, u16_and_ff, UInt16.lt_iff_toNat_lt, u16_lo_hi_toNat]
    have := tr.toUInt8.toNat_lt
    change _ < 8192
    omega
  obtain ⟨m4, hm4⟩ : ∃ m4, (rdM ta1).run s3 = m4 := ⟨_, rfl⟩
  have hm4_fz : m4.2.frozen = false := by
    rw [← hm4]; exact rdM_frozen_ne s3 hf3.2.2.2.2 hf3.2.2.2.1 ta1 (ne_4015_of_lt_2000 hlt2000)
  have hfz : ((addr .axw).run (fetch.run n).2).2.frozen = false := by
    have haxw : addr .axw = (do let s ← get; mAbsIdx s.x false) := rfl
    rw [h1_snd, haxw, StateT.run_bind, bindId, StateT.run_get, pureId, h1x]
    unfold mAbsIdx
    rw [StateT.run_bind, bindId, hft2]; dsimp only
    rw [StateT.run_bind, bindId, hft3]; dsimp only
    rw [StateT.run_bind, bindId, hm4]
    split
    · rw [StateT.run_bind, bindId]; simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pureId]
      rw [setTa_frozen]; exact hm4_fz
    · rw [setTa_frozen]; exact hm4_fz
  exact ⟨hta, hfz⟩

private theorem postFetch_ayr_rom_clean (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hhi_lo : 0x80 ≤ (romByteAt (n.pc + 2)).toNat) (hhi_hi : (romByteAt (n.pc + 2)).toNat < 0xFF) :
    let s1 := ((addr .ayr).run (fetch.run n).2).2
    s1.ta = romWordAt (n.pc + 1) + n.y.toUInt16 ∧
    s1.rm = romByteAt (romWordAt (n.pc + 1) + n.y.toUInt16) ∧
    s1.frozen = false := by
  have hta := postFetch_addr_absY_ta n .ayr (Or.inr (Or.inl rfl)) hc.1 hpc0 (by simpa [modeLength] using hlt)
  obtain ⟨_, s1, hft1⟩ : ∃ o1 s1, fetch.run n = (o1, s1) := ⟨_, _, rfl⟩
  have h1_snd : (fetch.run n).2 = s1 := by rw [hft1]
  have hf1 := fetch_clean n hc.1 hpc0 hc.2.1 hc.2.2.1
  rw [hft1] at hf1
  obtain ⟨lo, s2, hft2⟩ : ∃ lo s2, fetch.run s1 = (lo, s2) := ⟨_, _, rfl⟩
  have hf2 := fetch_clean s1 hf1.2.2.1 (by rw [hf1.2.1]; exact hpc1) hf1.2.2.2.1 hf1.2.2.2.2
  rw [hft2] at hf2
  obtain ⟨hi, s3, hft3⟩ : ∃ hi s3, fetch.run s2 = (hi, s3) := ⟨_, _, rfl⟩
  have hf3 := fetch_clean s2 hf2.2.2.1 (by rw [hf2.2.1, hf1.2.1, UInt16.add_assoc]; exact hpc2)
    hf2.2.2.2.1 hf2.2.2.2.2
  rw [hft3] at hf3
  have h1y : s1.y = n.y := by rw [← h1_snd, fetch_run_y]
  have hhi_eq : hi = romByteAt (n.pc + 2) :=
    hf3.1.trans (congrArg romByteAt (hf2.2.1.trans (by rw [hf1.2.1, UInt16.add_assoc]; rfl)))
  let tr : UInt16 := lo.toUInt16 + n.y.toUInt16
  let ta1 : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
  have hta1_bounds : 0x8000 ≤ ta1.toNat ∧ ta1.toNat < 0xFF00 := by
    dsimp only [ta1]
    rw [hhi_eq, u16_and_ff, u16_lo_hi_toNat]
    have := tr.toUInt8.toNat_lt
    omega
  have hta1_ge : ta1 ≥ 0x8000 := UInt16.le_iff_toNat_le.mpr hta1_bounds.1
  have hta1p_ge : ta1 + 0x100 ≥ 0x8000 := by
    apply UInt16.le_iff_toNat_le.mpr
    rw [UInt16.toNat_add]
    change (ta1.toNat + 256) % 65536 ≥ 0x8000
    omega
  obtain ⟨m4, hm4⟩ : ∃ m4, (rdM ta1).run s3 = m4 := ⟨_, rfl⟩
  have hm4_prg : m4.2.prg = smbPrg := by
    rw [← hm4]; change (busRead s3 ta1).1.prg = _; rw [busRead_prg]; exact hf3.2.2.1
  have hm4_fz : m4.2.frozen = false := by
    rw [← hm4]; exact rdM_frozen_ne s3 hf3.2.2.2.2 hf3.2.2.2.1 ta1 (ne_4015_of_ge_8000 hta1_ge)
  have hm4_dma : m4.2.dmaPending = false := by
    rw [← hm4]; exact busRead_dmaPending_pres s3 hf3.2.2.2.2 ta1
  have hm4_rm : m4.2.rm = romByteAt ta1 := by
    rw [← hm4]; change (busRead s3 ta1).2 = _
    rw [busRead_rom s3 ta1 hta1_ge, hf3.2.2.1, ← cfgPrg_eq_smbPrg]
    have hnot : ¬ ta1 < 0x8000 := UInt16.not_lt.mpr hta1_ge
    simp [romByteAt, hnot]
  have hayr : addr .ayr = (do let s ← get; mAbsIdx s.y true) := rfl
  have hstep_ayr : ((addr .ayr).run s1).2 =
      if (tr &&& (0xFF00 : UInt16) != 0) = true then
        ((rdM (ta1 + 0x100)).run ((setTa (ta1 + 0x100)).run m4.2).2).2
      else ((setTa ta1).run m4.2).2 := by
    rw [hayr, StateT.run_bind, bindId, StateT.run_get, pureId, h1y]
    unfold mAbsIdx
    rw [StateT.run_bind, bindId, hft2]; dsimp only
    rw [StateT.run_bind, bindId, hft3]; dsimp only
    rw [StateT.run_bind, bindId, hm4]
    split
    · rw [StateT.run_bind, bindId]; rfl
    · rfl
  have hta' : ((addr .ayr).run s1).2.ta = romWordAt (n.pc + 1) + n.y.toUInt16 := by
    rw [← h1_snd]; exact hta
  have h_rom_eq : romWordAt (n.pc + 1) + n.y.toUInt16 =
      if (tr &&& (0xFF00 : UInt16) != 0) = true then ta1 + 0x100 else ta1 := by
    rw [← hta', hstep_ayr]
    by_cases hcr : (tr &&& (0xFF00 : UInt16) != 0) = true
    · simp only [hcr, ↓reduceIte]
      have hrd_ta : ∀ m a, ((rdM a).run m).2.ta = m.ta := fun _ _ => busRead_ta _ _
      rw [hrd_ta, setTa_ta]
    · simp only [hcr, Bool.false_eq_true, ↓reduceIte, setTa_ta]
  have hfz_rm : ((addr .ayr).run s1).2.rm = romByteAt (romWordAt (n.pc + 1) + n.y.toUInt16) ∧
      ((addr .ayr).run s1).2.frozen = false := by
    rw [hstep_ayr, h_rom_eq]
    by_cases hcr : (tr &&& (0xFF00 : UInt16) != 0) = true
    · simp only [hcr, ↓reduceIte]
      obtain ⟨m5, hm5⟩ : ∃ m5, (setTa (ta1 + 0x100)).run m4.2 = m5 := ⟨_, rfl⟩
      have hm5_prg : m5.2.prg = smbPrg := by rw [← hm5, setTa_prg]; exact hm4_prg
      have hm5_fz : m5.2.frozen = false := by rw [← hm5, setTa_frozen]; exact hm4_fz
      have hm5_dma : m5.2.dmaPending = false := by rw [← hm5, setTa_dma]; exact hm4_dma
      rw [hm5]
      refine ⟨?_, ?_⟩
      · change (busRead m5.2 (ta1 + 0x100)).2 = _
        rw [busRead_rom m5.2 _ hta1p_ge, hm5_prg, ← cfgPrg_eq_smbPrg]
        have hnot : ¬ (ta1 + 0x100) < 0x8000 := UInt16.not_lt.mpr hta1p_ge
        simp [romByteAt, hnot]
      · exact rdM_frozen_ne m5.2 hm5_dma hm5_fz _ (ne_4015_of_ge_8000 hta1p_ge)
    · simp only [hcr, Bool.false_eq_true, ↓reduceIte, setTa_rm, setTa_frozen]
      exact ⟨hm4_rm, hm4_fz⟩
  change ((addr .ayr).run (fetch.run n).2).2.ta = _ ∧
    ((addr .ayr).run (fetch.run n).2).2.rm = _ ∧
    ((addr .ayr).run (fetch.run n).2).2.frozen = false
  rw [h1_snd]
  exact ⟨hta', hfz_rm.1, hfz_rm.2⟩

private theorem tickClean_of_nmiQuiet_safe (n : Nes) (hf : n.frozen = false) (hq : NmiQuiet n)
    (mn : Mn) (md : Mode) (hop : opTable[(fetch.run n).1.toNat]! = (mn, md))
    (hsafe : NmiWriteSafe ((addr md).run (fetch.run n).2).2 mn) :
    TickClean n := by
  refine ⟨hf, ?_⟩
  obtain ⟨opc, s1, hft⟩ : ∃ opc s1, fetch.run n = (opc, s1) := ⟨_, _, rfl⟩
  have hft1 : (fetch.run n).fst = opc := by rw [hft]
  have hft2 : (fetch.run n).snd = s1 := by rw [hft]
  have hop' : opTable[opc.toNat]! = (mn, md) := by rw [← hft1]; exact hop
  have hsafe' : NmiWriteSafe ((addr md).run s1).snd mn := by rw [← hft2]; exact hsafe
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hq (by rw [hft]; dsimp only; rw [hop']; exact hsafe')
  have hnd : (cpuTick.run n).snd.nmiDelay = false := hq'.2.2.2
  rw [heq hf, hft] at hnd; dsimp only at hnd; rw [hop'] at hnd; dsimp only at hnd
  dsimp only; rw [hop, StateT.run_bind, bindId, hft]; dsimp only; rw [StateT.run_bind, bindId]
  exact hnd

private theorem localClean_step_core (n : Nes) (hc : LocalClean n) (hpc : n.pc ≥ 0x8000)
    (mn : Mn) (md : Mode) (hop : opTable[(romByteAt n.pc).toNat]! = (mn, md))
    (hsafe : NmiWriteSafe ((addr md).run (fetch.run n).2).2 mn) :
    TickClean n ∧
    (cpuTick.run n).snd = ((exec mn).run ((addr md).run (fetch.run n).2).2).2 ∧
    (cpuTick.run n).snd.prg = smbPrg ∧
    NmiQuiet (cpuTick.run n).snd := by
  rcases hc with ⟨hprg, hf, hd, hq⟩
  have hfc := fetch_clean n hprg hpc hf hd
  have hop_ft : opTable[(fetch.run n).1.toNat]! = (mn, md) := by rw [hfc.1]; exact hop
  have htc := tickClean_of_nmiQuiet_safe n hf hq mn md hop_ft hsafe
  obtain ⟨opc, s1, hft⟩ : ∃ opc s1, fetch.run n = (opc, s1) := ⟨_, _, rfl⟩
  have hft1 : (fetch.run n).1 = opc := by rw [hft]
  have hft2 : (fetch.run n).2 = s1 := by rw [hft]
  have hop' : opTable[opc.toNat]! = (mn, md) := by rw [← hft1]; exact hop_ft
  have hsafe' : NmiWriteSafe ((addr md).run s1).2 mn := by rw [← hft2]; exact hsafe
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hq (by rw [hft]; dsimp only; rw [hop']; exact hsafe')
  have hstep := heq hf
  rw [hft] at hstep; dsimp only at hstep; rw [hop'] at hstep; dsimp only at hstep; rw [← hft2] at hstep
  exact ⟨htc, hstep, by rw [cpuTick_prg, hprg], hq'⟩

private theorem localClean_step_nonWrite (n : Nes) (hc : LocalClean n) (hpc : n.pc ≥ 0x8000)
    (mn : Mn) (md : Mode) (hop : opTable[(romByteAt n.pc).toNat]! = (mn, md))
    (hnowr : writesMemMn mn = false) :
    TickClean n ∧
    (cpuTick.run n).snd = ((exec mn).run ((addr md).run (fetch.run n).2).2).2 ∧
    (cpuTick.run n).snd.prg = smbPrg ∧
    NmiQuiet (cpuTick.run n).snd :=
  localClean_step_core n hc hpc mn md hop (fun hw => by rw [hnowr] at hw; cases hw)

private def SimplePureMn : Mn → Bool
  | .LDA | .LDX | .LDY | .ADC | .SBC | .AND | .CMP | .CPY
  | .RAL | .CLC | .SEC | .TYA | .TAY | .DEY => true
  | _ => false

private theorem exec_simplePure_pres (mn : Mn) (h : SimplePureMn mn = true) (s : Nes) :
    let s' := ((exec mn).run s).2
    s'.pc = s.pc ∧ s'.s = s.s ∧ s'.ram = s.ram ∧ s'.prg = s.prg ∧
    s'.frozen = s.frozen ∧ s'.dmaPending = s.dmaPending := by
  cases mn <;> simp only [SimplePureMn] at h
  all_goals try cases h
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_simplePure (n : Nes) (hc : LocalClean n) (hpc : n.pc ≥ 0x8000)
    (mn : Mn) (md : Mode) (hsp : SimplePureMn mn = true)
    (hop : opTable[(romByteAt n.pc).toNat]! = (mn, md))
    (hfz : ((addr md).run (fetch.run n).2).2.frozen = false) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + modeLength md ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' ∧
    n' = ((exec mn).run ((addr md).run (fetch.run n).2).2).2 := by
  have hnw : writesMemMn mn = false := by cases mn <;> first | exact absurd hsp (by decide) | rfl
  obtain ⟨_, hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc mn md hop hnw
  have hbase := postFetch_mode_base n md hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr md).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hbase hfz
  have hex := exec_simplePure_pres mn hsp s1
  refine ⟨?_, ?_, ?_, ⟨hprg', ?_, ?_, hq'⟩, by rw [hstep, hs1]⟩
  · rw [hstep, hex.1, hbase.1]
  · rw [hstep, hex.2.1, hbase.2.2.2.2.2.1]
  · rw [hstep, hex.2.2.1, hbase.2.2.2.2.2.2.1]
  · rw [hstep, hex.2.2.2.2.1, hfz]
  · rw [hstep, hex.2.2.2.2.2, hbase.2.2.2.2.2.2.2.2]

private theorem step_branch (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000)
    (mn : Mn) (hbr : BranchMn mn = true)
    (hop : opTable[(romByteAt n.pc).toNat]! = (mn, .rel)) :
    let n' := (cpuTick.run n).2
    n'.pc = (if BranchCond mn n.p = true then n.pc + 2 + signExtend (romByteAt (n.pc + 1)) else n.pc + 2) ∧
    n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = n.p ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hnw : writesMemMn mn = false := by cases mn <;> first | exact absurd hbr (by decide) | rfl
  obtain ⟨htc, hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 mn .rel hop hnw
  have hex := cpuTick_branch_exact n hc.1 hpc0 hpc1 htc mn hbr hop
  have hbase := postFetch_mode_base n .rel hc.1 hc.2.2.1
  have hfz := (postFetch_imm_rel_frozen n hc hpc0 hpc1).2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .rel).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hbase hfz
  have hbp : ∀ (b : Bool) (s : Nes), s.pc ≥ 0x8000 → s.dmaPending = false →
      let s' := (branch b).run s |>.2
      s'.a = s.a ∧ s'.x = s.x ∧ s'.y = s.y ∧ s'.p = s.p ∧ s'.s = s.s ∧ s'.ram = s.ram ∧
      s'.frozen = s.frozen ∧ s'.dmaPending = false := by
    intro b s hsp hsd
    have hne := ne_4015_of_ge_8000 hsp
    by_cases hb : b = true
    · obtain ⟨m1, hm1⟩ : ∃ m1, (rd s.pc).run s = m1 := ⟨_, rfl⟩
      have hm1_a : m1.2.a = s.a := by rw [← hm1, rd_run_a]
      have hm1_x : m1.2.x = s.x := by rw [← hm1, rd_run_x]
      have hm1_y : m1.2.y = s.y := by rw [← hm1, rd_run_y]
      have hm1_p : m1.2.p = s.p := by rw [← hm1, rd_run_p]
      have hm1_s : m1.2.s = s.s := by rw [← hm1, rd_run]; exact busRead_s s s.pc
      have hm1_ram : m1.2.ram = s.ram := by rw [← hm1, rd_run]; exact busRead_ram s s.pc
      have hm1_fz : m1.2.frozen = s.frozen := by
        rw [← hm1, rd_run]; dsimp only; exact busRead_frozen_ne s hsd s.pc hne
      have hm1_dma : m1.2.dmaPending = false := by
        rw [← hm1, rd_run]; exact busRead_dmaPending_pres s hsd s.pc
      have hbr_rw : ((branch b).run s).2 =
          if m1.2.ta + s.pc &&& 0xFF00 != s.pc &&& 0xFF00 then
            { ((rd s.pc).run m1.2).2 with pc := m1.2.ta + s.pc }
          else { m1.2 with pc := m1.2.ta + s.pc } := by
        simp only [branch, hb, ↓reduceIte, StateT.run_bind, StateT.run_get, bindId, pureId, hm1,
          getTa_run]
        split <;> simp only [StateT.run_bind, StateT.run_modify, bindId] <;> rfl
      rw [hbr_rw]
      split
      · obtain ⟨m2, hm2⟩ : ∃ m2, (rd s.pc).run m1.2 = m2 := ⟨_, rfl⟩
        rw [hm2]
        exact ⟨by rw [← hm2, rd_run_a, hm1_a], by rw [← hm2, rd_run_x, hm1_x],
          by rw [← hm2, rd_run_y, hm1_y], by rw [← hm2, rd_run_p, hm1_p],
          by rw [← hm2, rd_run]; exact (busRead_s _ _).trans hm1_s,
          by rw [← hm2, rd_run]; exact (busRead_ram _ _).trans hm1_ram,
          by rw [← hm2, rd_run]; dsimp only; rw [busRead_frozen_ne _ hm1_dma s.pc hne, hm1_fz],
          by rw [← hm2, rd_run]; exact busRead_dmaPending_pres _ hm1_dma s.pc⟩
      · exact ⟨hm1_a, hm1_x, hm1_y, hm1_p, hm1_s, hm1_ram, hm1_fz, hm1_dma⟩
    · have hbf := Bool.eq_false_iff.mpr hb
      simp [branch, hbf, hsd]
  have hp := hbp (BranchCond mn s1.p) s1 (by rw [hbase.1]; exact hpc2) hbase.2.2.2.2.2.2.2.2
  have heq := congrArg Prod.snd (exec_branch mn hbr s1)
  refine ⟨hex.1, ?_, ?_, ?_, ?_, ?_, hex.2.1, hprg', ?_, ?_, hq'⟩
  · rw [hstep, heq, hp.1, hbase.2.1]
  · rw [hstep, heq, hp.2.1, hbase.2.2.1]
  · rw [hstep, heq, hp.2.2.1, hbase.2.2.2.1]
  · rw [hstep, heq, hp.2.2.2.1, hbase.2.2.2.2.1]
  · rw [hstep, heq, hp.2.2.2.2.1, hbase.2.2.2.2.2.1]
  · rw [hstep, heq, hp.2.2.2.2.2.2.1, hfz]
  · rw [hstep, heq, hp.2.2.2.2.2.2.2]

private theorem step_sta_lt_2000 (n : Nes) (hc : LocalClean n) (hpc : n.pc ≥ 0x8000)
    (md : Mode) (hop : opTable[(romByteAt n.pc).toNat]! = (.STA, md))
    (hfz : ((addr md).run (fetch.run n).2).2.frozen = false)
    (hlt : ((addr md).run (fetch.run n).2).2.ta < 0x2000) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + modeLength md ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.p = n.p ∧ n'.s = n.s ∧
    n'.ram = n.ram.set! (((addr md).run (fetch.run n).2).2.ta &&& 0x7FF).toNat n.a ∧
    LocalClean n' := by
  have hbase := postFetch_mode_base n md hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr md).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hfz hlt hbase
  have hsafe : NmiWriteSafe ((addr md).run (fetch.run n).2).2 .STA := fun _ =>
    Or.inl ⟨rfl, Or.inl (by rw [hs1]; exact isPpuCtrl_of_lt_2000 hlt)⟩
  obtain ⟨_, hstep, hprg', hq'⟩ := localClean_step_core n hc hpc .STA md hop hsafe
  rw [hs1] at hstep
  have hex : ((exec .STA).run s1).2 = rawWrite s1 s1.ta s1.a := rfl
  rw [hstep, hex] at hprg' hq'
  rw [hs1]
  change (cpuTick.run n).2.pc = _ ∧ _
  rw [hstep, hex]
  refine ⟨by rw [rawWrite_pc, hbase.1], by rw [rawWrite_a, hbase.2.1], by rw [rawWrite_x, hbase.2.2.1],
    by rw [rawWrite_y, hbase.2.2.2.1], by rw [rawWrite_p, hbase.2.2.2.2.1],
    by rw [rawWrite_s, hbase.2.2.2.2.2.1], ?_, hprg', ?_, ?_, hq'⟩
  · rw [rawWrite_ram, hbase.2.2.2.2.2.2.1, hbase.2.1]; split; rfl; contradiction
  · rw [rawWrite_frozen_ne _ _ _ (ne_4015_of_lt_2000 hlt), hfz]
  · rw [rawWrite_dmaPending_ne _ _ _ (ne_4014_of_lt_2000 hlt), hbase.2.2.2.2.2.2.2.2]

private theorem step_sty_abw_ram (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt3 : n.pc.toNat + 3 < 65536)
    (hbyte : romByteAt n.pc = 0x8C) (hlt : romWordAt (n.pc + 1) < 0x2000) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.s = n.s ∧
    n'.ram = n.ram.set! (romWordAt (n.pc + 1) &&& 0x7FF).toNat n.y ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.STY, .abw) := by rw [hbyte]; exact opTable_0x8C
  have hta := postFetch_addr_abw_ta n hc.1 hpc0 (by simpa [modeLength] using hlt3)
  have hfz := postFetch_abw_frozen n hc hpc0 hpc1 hpc2
  have hbase := postFetch_mode_base n .abw hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .abw).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hta hfz hbase
  have hlt_ta : s1.ta < 0x2000 := by rw [hta]; exact hlt
  have hsafe : NmiWriteSafe ((addr .abw).run (fetch.run n).2).2 .STY := fun _ =>
    Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by rw [hs1]; exact isPpuCtrl_of_lt_2000 hlt_ta)⟩))
  obtain ⟨_, hstep, hprg', hq'⟩ := localClean_step_core n hc hpc0 .STY .abw hop hsafe
  rw [hs1] at hstep
  have hex : ((exec .STY).run s1).2 = rawWrite s1 s1.ta s1.y := rfl
  rw [hstep, hex] at hprg' hq'
  change (cpuTick.run n).2.pc = _ ∧ _
  rw [hstep, hex]
  refine ⟨by rw [rawWrite_pc, hbase.1]; rfl, by rw [rawWrite_a, hbase.2.1], by rw [rawWrite_x, hbase.2.2.1],
    by rw [rawWrite_y, hbase.2.2.2.1], by rw [rawWrite_s, hbase.2.2.2.2.2.1], ?_, hprg', ?_, ?_, hq'⟩
  · rw [rawWrite_ram, hta, hbase.2.2.2.2.2.2.1, hbase.2.2.2.1]; split; rfl; contradiction
  · rw [rawWrite_frozen_ne _ _ _ (ne_4015_of_lt_2000 hlt_ta), hfz]
  · rw [rawWrite_dmaPending_ne _ _ _ (ne_4014_of_lt_2000 hlt_ta), hbase.2.2.2.2.2.2.2.2]

private theorem exec_dec_step (s : Nes) :
    ((exec .DEC).run s).2 =
      let s2 := rawWrite s s.ta s.rm
      rawWrite { s2 with p := setNZ s2.p (s.rm - 1), rm := s.rm - 1 } s.ta (s.rm - 1) := rfl

private theorem step_dec_abr_ram (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt3 : n.pc.toNat + 3 < 65536)
    (hsz : n.ram.size = 2048) (hbyte : romByteAt n.pc = 0xCE) (hlt : romWordAt (n.pc + 1) < 0x2000) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧
    n'.ram = n.ram.set! (romWordAt (n.pc + 1) &&& 0x7FF).toNat
      (n.ram.get! (romWordAt (n.pc + 1) &&& 0x7FF).toNat - 1) ∧
    LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.DEC, .abr) := by rw [hbyte]; exact opTable_0xCE
  obtain ⟨hta, hrm, hfz⟩ := postFetch_abr_ram_clean n hc hpc0 hpc1 hpc2 hlt3 hlt
  have hbase := postFetch_mode_base n .abr hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .abr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hta hrm hfz hbase
  have hlt_ta : s1.ta < 0x2000 := by rw [hta]; exact hlt
  have hsafe : NmiWriteSafe ((addr .abr).run (fetch.run n).2).2 .DEC := fun _ =>
    Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
      by rw [hs1]; exact isPpuCtrl_of_lt_2000 hlt_ta⟩))
  obtain ⟨_, hstep, hprg', hq'⟩ := localClean_step_core n hc hpc0 .DEC .abr hop hsafe
  rw [hs1] at hstep
  have hram_eq : ((exec .DEC).run s1).2.ram =
      n.ram.set! (romWordAt (n.pc + 1) &&& 0x7FF).toNat
        (n.ram.get! (romWordAt (n.pc + 1) &&& 0x7FF).toNat - 1) := by
    have hrmw := Bounds.rmw_ram_eq (fun m _ => (m - 1, none)) s1 (by rw [hbase.2.2.2.2.2.2.1, hsz])
    have hex_eq : ((exec .DEC).run s1).2.ram = ((rmw fun m _ => (m - 1, none)).run s1).2.ram := rfl
    rw [hex_eq, hrmw]
    change (if s1.ta < 0x2000 then s1.ram.set! (s1.ta &&& 0x7FF).toNat (s1.rm - 1) else s1.ram) = _
    rw [hta, hrm, hbase.2.2.2.2.2.2.1]; split; rfl; contradiction
  have hne15 := ne_4015_of_lt_2000 hlt_ta
  have hne14 := ne_4014_of_lt_2000 hlt_ta
  rw [hstep] at hprg' hq'
  rw [hstep]
  refine ⟨?_, hram_eq, hprg', ?_, ?_, hq'⟩
  · rw [exec_dec_step, rawWrite_pc]; exact (rawWrite_pc s1 s1.ta s1.rm).trans (by rw [hbase.1]; rfl)
  · rw [exec_dec_step, rawWrite_frozen_ne _ _ _ hne15]
    exact (rawWrite_frozen_ne s1 s1.ta s1.rm hne15).trans hfz
  · rw [exec_dec_step, rawWrite_dmaPending_ne _ _ _ hne14]
    exact (rawWrite_dmaPending_ne s1 s1.ta s1.rm hne14).trans hbase.2.2.2.2.2.2.2.2

private theorem u8_sub_1_1_cert :
    ((List.range 256).all fun i => ((i.toUInt8 - 1) - 1) == (i.toUInt8 - 2)) = true := by
  native_decide

private theorem u8_sub_1_1 (u : UInt8) : (u - 1) - 1 = u - 2 := by
  have h := List.all_eq_true.mp u8_sub_1_1_cert u.toNat (List.mem_range.mpr u.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  exact beq_iff_eq.mp h

private theorem push_step_props (v : UInt8) (s : Nes) (hd : s.dmaPending = false) (hf : s.frozen = false) :
    ((push v).run s).2.pc = s.pc ∧ ((push v).run s).2.a = s.a ∧ ((push v).run s).2.x = s.x ∧
    ((push v).run s).2.y = s.y ∧ ((push v).run s).2.p = s.p ∧ ((push v).run s).2.s = s.s - 1 ∧
    ((push v).run s).2.ta = s.ta ∧
    ((push v).run s).2.ram = s.ram.set! (stackAddr s.s &&& 0x7FF).toNat v ∧
    ((push v).run s).2.frozen = false ∧ ((push v).run s).2.dmaPending = false := by
  have hstack := u8_stack_arith s.s
  have hlt : stackAddr s.s < 0x2000 := hstack.2.2.1
  have hne15 : stackAddr s.s ≠ 0x4015 := hstack.2.2.2.2.1
  have hne14 : stackAddr s.s ≠ 0x4014 := hstack.2.2.2.1
  change (rawWrite { s with s := s.s - 1 } (0x100 ||| s.s.toUInt16) v).pc = s.pc ∧ _
  have hrw_ram : (rawWrite { s with s := s.s - 1 } (0x100 ||| s.s.toUInt16) v).ram =
      s.ram.set! (stackAddr s.s &&& 0x7FF).toNat v := by
    rw [rawWrite_ram]
    change (if stackAddr s.s < 0x2000 then s.ram.set! (stackAddr s.s &&& 0x7FF).toNat v else s.ram) = _
    split; rfl; contradiction
  exact ⟨rawWrite_pc _ _ _, rawWrite_a _ _ _, rawWrite_x _ _ _, rawWrite_y _ _ _, rawWrite_p _ _ _,
    rawWrite_s _ _ _, rawWrite_ta _ _ _, hrw_ram,
    (rawWrite_frozen_ne _ _ _ hne15).trans hf,
    (rawWrite_dmaPending_ne _ _ _ hne14).trans hd⟩

private theorem exec_jsr_props (s : Nes) (hpc : s.pc ≥ 0x8000) (hd : s.dmaPending = false) (hf : s.frozen = false) :
    let s' := ((exec .JSR).run s).2
    s'.pc = s.ta ∧ s'.a = s.a ∧ s'.x = s.x ∧ s'.y = s.y ∧ s'.p = s.p ∧ s'.s = s.s - 2 ∧
    s'.ram = ((s.ram.set! (stackAddr s.s &&& 0x7FF).toNat ((s.pc - 1) >>> 8).toUInt8).set!
      (stackAddr (s.s - 1) &&& 0x7FF).toNat (s.pc - 1).toUInt8) ∧
    s'.frozen = false ∧ s'.dmaPending = false := by
  simp only [exec, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId, pureId]
  obtain ⟨m1, hm1⟩ : ∃ m1, (rd s.pc).run s = m1 := ⟨_, rfl⟩
  have hm1_pc : m1.2.pc = s.pc := by rw [← hm1, rd_run]; exact busRead_pc s s.pc
  have hm1_a : m1.2.a = s.a := by rw [← hm1, rd_run_a]
  have hm1_x : m1.2.x = s.x := by rw [← hm1, rd_run_x]
  have hm1_y : m1.2.y = s.y := by rw [← hm1, rd_run_y]
  have hm1_p : m1.2.p = s.p := by rw [← hm1, rd_run_p]
  have hm1_s : m1.2.s = s.s := by rw [← hm1, rd_run]; exact busRead_s s s.pc
  have hm1_ta : m1.2.ta = s.ta := by rw [← hm1, rd_run]; exact busRead_ta s s.pc
  have hm1_ram : m1.2.ram = s.ram := by rw [← hm1, rd_run]; exact busRead_ram s s.pc
  have hm1_fz : m1.2.frozen = false := by
    rw [← hm1, rd_run]; dsimp only
    rw [busRead_frozen_ne s hd s.pc (ne_4015_of_ge_8000 hpc), hf]
  have hm1_dma : m1.2.dmaPending = false := by
    rw [← hm1, rd_run]; exact busRead_dmaPending_pres s hd s.pc
  rw [hm1]
  obtain ⟨m2, hm2⟩ : ∃ m2, (push ((m1.2.pc - 1) >>> 8).toUInt8).run m1.2 = m2 := ⟨_, rfl⟩
  obtain ⟨_, hp2_a, hp2_x, hp2_y, hp2_p, hp2_s, hp2_ta, hp2_ram, hp2_fz, hp2_dma⟩ :=
    push_step_props ((m1.2.pc - 1) >>> 8).toUInt8 m1.2 hm1_dma hm1_fz
  rw [hm2] at hp2_a hp2_x hp2_y hp2_p hp2_s hp2_ta hp2_ram hp2_fz hp2_dma
  rw [hm2]
  obtain ⟨m3, hm3⟩ : ∃ m3, (push (m1.2.pc - 1).toUInt8).run m2.2 = m3 := ⟨_, rfl⟩
  obtain ⟨_, hp3_a, hp3_x, hp3_y, hp3_p, hp3_s, hp3_ta, hp3_ram, hp3_fz, hp3_dma⟩ :=
    push_step_props (m1.2.pc - 1).toUInt8 m2.2 hp2_dma hp2_fz
  rw [hm3] at hp3_a hp3_x hp3_y hp3_p hp3_s hp3_ta hp3_ram hp3_fz hp3_dma
  rw [hm3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hp3_fz, hp3_dma⟩
  · rw [hp3_ta, hp2_ta, hm1_ta]
  · rw [hp3_a, hp2_a, hm1_a]
  · rw [hp3_x, hp2_x, hm1_x]
  · rw [hp3_y, hp2_y, hm1_y]
  · rw [hp3_p, hp2_p, hm1_p]
  · rw [hp3_s, hp2_s, hm1_s, u8_sub_1_1]
  · rw [hp3_ram, hp2_ram, hm1_ram, hm1_s, hp2_s, hm1_s, hm1_pc]

private theorem step_jsr_abw (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hpc3 : n.pc + 3 ≥ 0x8000)
    (hlt3 : n.pc.toNat + 3 < 65536) (hsz : n.ram.size = 2048) (hbyte : romByteAt n.pc = 0x20) :
    let n' := (cpuTick.run n).2
    n'.pc = romWordAt (n.pc + 1) ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = n.p ∧
    n'.s = n.s - 2 ∧
    n'.ram = ((n.ram.set! (stackAddr n.s &&& 0x7FF).toNat ((n.pc + 2) >>> 8).toUInt8).set!
      (stackAddr (n.s - 1) &&& 0x7FF).toNat (n.pc + 2).toUInt8) ∧
    n'.ram.size = 2048 ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.JSR, .abw) := by rw [hbyte]; exact opTable_0x20
  obtain ⟨_, hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 .JSR .abw hop rfl
  have hta := postFetch_addr_abw_ta n hc.1 hpc0 (by simpa [modeLength] using hlt3)
  have hfz := postFetch_abw_frozen n hc hpc0 hpc1 hpc2
  have hbase := postFetch_mode_base n .abw hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .abw).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hta hfz hbase
  have hex := exec_jsr_props s1 (by rw [hbase.1]; exact hpc3) hbase.2.2.2.2.2.2.2.2 hfz
  have hpc_sub : s1.pc - 1 = n.pc + 2 := by
    rw [hbase.1]
    dsimp only [modeLength]
    apply UInt16.toNat.inj
    have hlt' : n.pc.toNat + 3 < 65536 := by simpa [modeLength] using hlt3
    have ha3 : (n.pc + (3 : UInt16)).toNat = n.pc.toNat + 3 := by
      rw [UInt16.toNat_add]
      have h3 : (3 : UInt16).toNat = 3 := rfl
      rw [h3]; exact Nat.mod_eq_of_lt hlt'
    have ha2 : (n.pc + (2 : UInt16)).toNat = n.pc.toNat + 2 := by
      rw [UInt16.toNat_add]
      have h2 : (2 : UInt16).toNat = 2 := rfl
      rw [h2]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt16.toNat_sub, ha3, ha2]
    have h1 : (1 : UInt16).toNat = 1 := rfl
    rw [h1]
    change (65535 + (n.pc.toNat + 3)) % 65536 = n.pc.toNat + 2
    omega
  rw [hstep] at hprg' hq'
  rw [hstep]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hprg', hex.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2, hq'⟩
  · rw [hex.1, hta]
  · rw [hex.2.1, hbase.2.1]
  · rw [hex.2.2.1, hbase.2.2.1]
  · rw [hex.2.2.2.1, hbase.2.2.2.1]
  · rw [hex.2.2.2.2.1, hbase.2.2.2.2.1]
  · rw [hex.2.2.2.2.2.1, hbase.2.2.2.2.2.1]
  · rw [hex.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.1, hpc_sub]
  · rw [hex.2.2.2.2.2.2.1, ByteArray.size_set!, ByteArray.size_set!, hbase.2.2.2.2.2.2.1, hsz]

private theorem exec_rts_props (s : Nes) (hpc : s.pc ≥ 0x8000) (hd : s.dmaPending = false) (hf : s.frozen = false) :
    let lo := s.ram.get! (stackAddr (s.s + 1) &&& 0x7FF).toNat
    let hi := s.ram.get! (stackAddr (s.s + 2) &&& 0x7FF).toNat
    let s' := ((exec .RTS).run s).2
    s'.pc = (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + 1 ∧
    s'.a = s.a ∧ s'.x = s.x ∧ s'.y = s.y ∧ s'.p = s.p ∧ s'.s = s.s + 2 ∧ s'.ram = s.ram ∧
    s'.frozen = false ∧ s'.dmaPending = false := by
  simp only [exec, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId, pureId]
  have hne_pc : s.pc ≠ 0x4015 := ne_4015_of_ge_8000 hpc
  have hs1_stack1 := u8_stack_arith (s.s + 1)
  have hs1_stack2 := u8_stack_arith (s.s + 2)
  obtain ⟨m1, hm1⟩ : ∃ m1, pullS.run s = m1 := ⟨_, rfl⟩
  have hm1_1 : m1.1 = stackAddr (s.s + 1) := by rw [← hm1]; rfl
  have hm1_pc : m1.2.pc = s.pc := by rw [← hm1]; rfl
  have hm1_a : m1.2.a = s.a := by rw [← hm1]; rfl
  have hm1_x : m1.2.x = s.x := by rw [← hm1]; rfl
  have hm1_y : m1.2.y = s.y := by rw [← hm1]; rfl
  have hm1_p : m1.2.p = s.p := by rw [← hm1]; rfl
  have hm1_s : m1.2.s = s.s + 1 := by rw [← hm1]; rfl
  have hm1_ram : m1.2.ram = s.ram := by rw [← hm1]; rfl
  have hm1_fz : m1.2.frozen = false := by rw [← hm1]; exact hf
  have hm1_dma : m1.2.dmaPending = false := by rw [← hm1]; exact hd
  rw [hm1]
  obtain ⟨m2, hm2⟩ : ∃ m2, (rd m1.2.pc).run m1.2 = m2 := ⟨_, rfl⟩
  have hm2_pc : m2.2.pc = s.pc := by rw [← hm2, rd_run]; exact (busRead_pc m1.2 m1.2.pc).trans hm1_pc
  have hm2_a : m2.2.a = s.a := by rw [← hm2, rd_run_a, hm1_a]
  have hm2_x : m2.2.x = s.x := by rw [← hm2, rd_run_x, hm1_x]
  have hm2_y : m2.2.y = s.y := by rw [← hm2, rd_run_y, hm1_y]
  have hm2_p : m2.2.p = s.p := by rw [← hm2, rd_run_p, hm1_p]
  have hm2_s : m2.2.s = s.s + 1 := by rw [← hm2, rd_run]; exact (busRead_s m1.2 m1.2.pc).trans hm1_s
  have hm2_ram : m2.2.ram = s.ram := by rw [← hm2, rd_run]; exact (busRead_ram m1.2 m1.2.pc).trans hm1_ram
  have hm2_fz : m2.2.frozen = false := by
    rw [← hm2, rd_run]; dsimp only
    rw [busRead_frozen_ne _ hm1_dma _ (by rw [hm1_pc]; exact hne_pc), hm1_fz]
  have hm2_dma : m2.2.dmaPending = false := by
    rw [← hm2, rd_run]; exact busRead_dmaPending_pres _ hm1_dma _
  rw [hm2]
  obtain ⟨m3, hm3⟩ : ∃ m3, (rd m2.2.pc).run m2.2 = m3 := ⟨_, rfl⟩
  have hm3_a : m3.2.a = s.a := by rw [← hm3, rd_run_a, hm2_a]
  have hm3_x : m3.2.x = s.x := by rw [← hm3, rd_run_x, hm2_x]
  have hm3_y : m3.2.y = s.y := by rw [← hm3, rd_run_y, hm2_y]
  have hm3_p : m3.2.p = s.p := by rw [← hm3, rd_run_p, hm2_p]
  have hm3_s : m3.2.s = s.s + 1 := by rw [← hm3, rd_run]; exact (busRead_s m2.2 m2.2.pc).trans hm2_s
  have hm3_ram : m3.2.ram = s.ram := by rw [← hm3, rd_run]; exact (busRead_ram m2.2 m2.2.pc).trans hm2_ram
  have hm3_fz : m3.2.frozen = false := by
    rw [← hm3, rd_run]; dsimp only
    rw [busRead_frozen_ne _ hm2_dma _ (by rw [hm2_pc]; exact hne_pc), hm2_fz]
  have hm3_dma : m3.2.dmaPending = false := by
    rw [← hm3, rd_run]; exact busRead_dmaPending_pres _ hm2_dma _
  rw [hm3]
  obtain ⟨m4, hm4⟩ : ∃ m4, (rd m1.1).run m3.2 = m4 := ⟨_, rfl⟩
  have hm4_1 : m4.1 = s.ram.get! (stackAddr (s.s + 1) &&& 0x7FF).toNat := by
    rw [← hm4, hm1_1, rd_run]; dsimp only
    rw [busRead_ram_val _ _ hs1_stack1.2.2.1, hm3_ram]
  have hm4_a : m4.2.a = s.a := by rw [← hm4, rd_run_a, hm3_a]
  have hm4_x : m4.2.x = s.x := by rw [← hm4, rd_run_x, hm3_x]
  have hm4_y : m4.2.y = s.y := by rw [← hm4, rd_run_y, hm3_y]
  have hm4_p : m4.2.p = s.p := by rw [← hm4, rd_run_p, hm3_p]
  have hm4_s : m4.2.s = s.s + 1 := by rw [← hm4, rd_run]; exact (busRead_s m3.2 m1.1).trans hm3_s
  have hm4_ram : m4.2.ram = s.ram := by rw [← hm4, rd_run]; exact (busRead_ram m3.2 m1.1).trans hm3_ram
  have hm4_fz : m4.2.frozen = false := by
    rw [← hm4, rd_run]; dsimp only
    rw [busRead_frozen_ne _ hm3_dma _ (by rw [hm1_1]; exact hs1_stack1.2.2.2.2.1), hm3_fz]
  have hm4_dma : m4.2.dmaPending = false := by
    rw [← hm4, rd_run]; exact busRead_dmaPending_pres _ hm3_dma _
  rw [hm4]
  obtain ⟨m5, hm5⟩ : ∃ m5, pullS.run m4.2 = m5 := ⟨_, rfl⟩
  have hs_add11 : s.s + 1 + 1 = s.s + 2 := by rw [UInt8.add_assoc]; rfl
  have hm5_1 : m5.1 = stackAddr (s.s + 2) := by
    rw [← hm5]; change stackAddr (m4.2.s + 1) = _; rw [hm4_s, hs_add11]
  have hm5_a : m5.2.a = s.a := by rw [← hm5]; exact hm4_a
  have hm5_x : m5.2.x = s.x := by rw [← hm5]; exact hm4_x
  have hm5_y : m5.2.y = s.y := by rw [← hm5]; exact hm4_y
  have hm5_p : m5.2.p = s.p := by rw [← hm5]; exact hm4_p
  have hm5_s : m5.2.s = s.s + 2 := by rw [← hm5]; change m4.2.s + 1 = _; rw [hm4_s, hs_add11]
  have hm5_ram : m5.2.ram = s.ram := by rw [← hm5]; exact hm4_ram
  have hm5_fz : m5.2.frozen = false := by rw [← hm5]; exact hm4_fz
  have hm5_dma : m5.2.dmaPending = false := by rw [← hm5]; exact hm4_dma
  rw [hm5]
  obtain ⟨m6, hm6⟩ : ∃ m6, (rd m5.1).run m5.2 = m6 := ⟨_, rfl⟩
  have hm6_1 : m6.1 = s.ram.get! (stackAddr (s.s + 2) &&& 0x7FF).toNat := by
    rw [← hm6, hm5_1, rd_run]; dsimp only
    rw [busRead_ram_val _ _ hs1_stack2.2.2.1, hm5_ram]
  have hm6_a : m6.2.a = s.a := by rw [← hm6, rd_run_a, hm5_a]
  have hm6_x : m6.2.x = s.x := by rw [← hm6, rd_run_x, hm5_x]
  have hm6_y : m6.2.y = s.y := by rw [← hm6, rd_run_y, hm5_y]
  have hm6_p : m6.2.p = s.p := by rw [← hm6, rd_run_p, hm5_p]
  have hm6_s : m6.2.s = s.s + 2 := by rw [← hm6, rd_run]; exact (busRead_s m5.2 m5.1).trans hm5_s
  have hm6_ram : m6.2.ram = s.ram := by rw [← hm6, rd_run]; exact (busRead_ram m5.2 m5.1).trans hm5_ram
  have hm6_fz : m6.2.frozen = false := by
    rw [← hm6, rd_run]; dsimp only
    rw [busRead_frozen_ne _ hm5_dma _ (by rw [hm5_1]; exact hs1_stack2.2.2.2.2.1), hm5_fz]
  have hm6_dma : m6.2.dmaPending = false := by
    rw [← hm6, rd_run]; exact busRead_dmaPending_pres _ hm5_dma _
  rw [hm6]
  refine ⟨?_, hm6_a, hm6_x, hm6_y, hm6_p, hm6_s, hm6_ram, hm6_fz, hm6_dma⟩
  rw [hm4_1, hm6_1]

private theorem step_rts_imp (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0x60) :
    let lo := n.ram.get! (stackAddr (n.s + 1) &&& 0x7FF).toNat
    let hi := n.ram.get! (stackAddr (n.s + 2) &&& 0x7FF).toNat
    let n' := (cpuTick.run n).2
    n'.pc = (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + 1 ∧
    n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = n.p ∧
    n'.s = n.s + 2 ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.RTS, .imp) := by rw [hbyte]; exact opTable_0x60
  obtain ⟨_, hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 .RTS .imp hop rfl
  have hfz := (postFetch_imp_frozen n hc hpc0 hpc1).1
  have hbase := postFetch_mode_base n .imp hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imp).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hfz hbase
  have hex := exec_rts_props s1 (by rw [hbase.1]; exact hpc1) hbase.2.2.2.2.2.2.2.2 hfz
  rw [hstep] at hprg' hq'
  rw [hstep]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hprg', hex.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2, hq'⟩
  · rw [hex.1, hbase.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1]
  · rw [hex.2.1, hbase.2.1]
  · rw [hex.2.2.1, hbase.2.2.1]
  · rw [hex.2.2.2.1, hbase.2.2.2.1]
  · rw [hex.2.2.2.2.1, hbase.2.2.2.2.1]
  · rw [hex.2.2.2.2.2.1, hbase.2.2.2.2.2.1]
  · rw [hex.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1]

private theorem step_imp_pure (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (mn : Mn) (hsp : SimplePureMn mn = true) (hop : opTable[(romByteAt n.pc).toNat]! = (mn, .imp)) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 1 ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' ∧
    n' = ((exec mn).run ((addr .imp).run (fetch.run n).2).2).2 :=
  step_simplePure n hc hpc0 mn .imp hsp hop (postFetch_imp_frozen n hc hpc0 hpc1).1

private theorem step_tya (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0x98) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 1 ∧ n'.a = n.y ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = setNZ n.p n.y ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.TYA, .imp) := by rw [hbyte]; exact opTable_0x98
  have hs := step_imp_pure n hc hpc0 hpc1 .TYA rfl hop
  have hb := postFetch_mode_base n .imp hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imp).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hs hb
  have hex : ((exec .TYA).run s1).2 = { s1 with a := s1.y, p := setNZ s1.p s1.y } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.2.1
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.2.2.2.1, hb.2.2.2.1]

private theorem step_tay (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0xA8) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 1 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.a ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.TAY, .imp) := by rw [hbyte]; exact opTable_0xA8
  have hs := step_imp_pure n hc hpc0 hpc1 .TAY rfl hop
  have hb := postFetch_mode_base n .imp hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imp).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hs hb
  have hex : ((exec .TAY).run s1).2 = { s1 with y := s1.a, p := setNZ s1.p s1.a } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact hb.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.1

private theorem step_dey (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0x88) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 1 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y - 1 ∧
    n'.p = setNZ n.p (n.y - 1) ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.DEY, .imp) := by rw [hbyte]; exact opTable_0x88
  have hs := step_imp_pure n hc hpc0 hpc1 .DEY rfl hop
  have hb := postFetch_mode_base n .imp hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imp).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hs hb
  have hex : ((exec .DEY).run s1).2 = { s1 with y := s1.y - 1, p := setNZ s1.p (s1.y - 1) } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact hb.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.2.2.1]
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.2.2.2.1, hb.2.2.2.1]

private theorem step_clc (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0x18) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 1 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.p = setFlag n.p Flag.C false ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.CLC, .imp) := by rw [hbyte]; exact opTable_0x18
  have hs := step_imp_pure n hc hpc0 hpc1 .CLC rfl hop
  have hb := postFetch_mode_base n .imp hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imp).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hs hb
  have hex : ((exec .CLC).run s1).2 = { s1 with p := setFlag s1.p Flag.C false } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact hb.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.2.1
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.2.2.2.1]

private theorem step_sec (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0x38) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 1 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.p = setFlag n.p Flag.C true ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.SEC, .imp) := by rw [hbyte]; exact opTable_0x38
  have hs := step_imp_pure n hc hpc0 hpc1 .SEC rfl hop
  have hb := postFetch_mode_base n .imp hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imp).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hs hb
  have hex : ((exec .SEC).run s1).2 = { s1 with p := setFlag s1.p Flag.C true } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact hb.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.2.1
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.2.2.2.1]

private theorem step_ral_acc (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0x2A) :
    let rc := rolF n.a (n.p &&& Flag.C != 0)
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 1 ∧ n'.a = rc.1 ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.p = setNZ (setFlag n.p Flag.C rc.2) rc.1 ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.RAL, .acc) := by rw [hbyte]; exact opTable_0x2A
  have hs := step_simplePure n hc hpc0 .RAL .acc rfl hop (postFetch_imp_frozen n hc hpc0 hpc1).2
  have hb := postFetch_mode_base n .acc hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .acc).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hs hb
  have hex : ((exec .RAL).run s1).2 =
      let rc := rolF s1.a (s1.p &&& Flag.C != 0)
      { s1 with a := rc.1, p := setNZ (setFlag s1.p Flag.C rc.2) rc.1 } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.1, hb.2.2.2.2.1]
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.2.1
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.1, hb.2.2.2.2.1]

private theorem step_lda_imm (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0xA9) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = romByteAt (n.pc + 1) ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDA, .imm) := by rw [hbyte]; exact opTable_0xA9
  have him := postFetch_imm_rel_frozen n hc hpc0 hpc1
  have hs := step_simplePure n hc hpc0 .LDA .imm rfl hop him.1
  have hb := postFetch_mode_base n .imm hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imm).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at him hs hb
  have hex : ((exec .LDA).run s1).2 = { s1 with a := s1.rm, p := setNZ s1.p s1.rm } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact him.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.2.1

private theorem step_ldy_imm (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0xA0) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = romByteAt (n.pc + 1) ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDY, .imm) := by rw [hbyte]; exact opTable_0xA0
  have him := postFetch_imm_rel_frozen n hc hpc0 hpc1
  have hs := step_simplePure n hc hpc0 .LDY .imm rfl hop him.1
  have hb := postFetch_mode_base n .imm hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imm).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at him hs hb
  have hex : ((exec .LDY).run s1).2 = { s1 with y := s1.rm, p := setNZ s1.p s1.rm } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact hb.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact him.2.1

private theorem step_and_imm (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0x29) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = (n.a &&& romByteAt (n.pc + 1)) ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.p = setNZ n.p (n.a &&& romByteAt (n.pc + 1)) ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.AND, .imm) := by rw [hbyte]; exact opTable_0x29
  have him := postFetch_imm_rel_frozen n hc hpc0 hpc1
  have hs := step_simplePure n hc hpc0 .AND .imm rfl hop him.1
  have hb := postFetch_mode_base n .imm hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imm).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at him hs hb
  have hex : ((exec .AND).run s1).2 = { s1 with a := s1.a &&& s1.rm, p := setNZ s1.p (s1.a &&& s1.rm) } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.1, him.2.1]
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.2.1
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.2.2.2.1, hb.2.1, him.2.1]

private theorem step_cmp_imm (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0xC9) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.p = setNZ (setFlag n.p Flag.C (n.a ≥ romByteAt (n.pc + 1))) (n.a - romByteAt (n.pc + 1)) ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.CMP, .imm) := by rw [hbyte]; exact opTable_0xC9
  have him := postFetch_imm_rel_frozen n hc hpc0 hpc1
  have hs := step_simplePure n hc hpc0 .CMP .imm rfl hop him.1
  have hb := postFetch_mode_base n .imm hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imm).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at him hs hb
  have hex : ((exec .CMP).run s1).2 =
      { s1 with p := setNZ (setFlag s1.p Flag.C (s1.a ≥ s1.rm)) (s1.a - s1.rm) } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact hb.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.2.1
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.2.2.2.1, hb.2.1, him.2.1]

private theorem step_cpy_imm (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0xC0) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.p = setNZ (setFlag n.p Flag.C (n.y ≥ romByteAt (n.pc + 1))) (n.y - romByteAt (n.pc + 1)) ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.CPY, .imm) := by rw [hbyte]; exact opTable_0xC0
  have him := postFetch_imm_rel_frozen n hc hpc0 hpc1
  have hs := step_simplePure n hc hpc0 .CPY .imm rfl hop him.1
  have hb := postFetch_mode_base n .imm hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imm).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at him hs hb
  have hex : ((exec .CPY).run s1).2 =
      { s1 with p := setNZ (setFlag s1.p Flag.C (s1.y ≥ s1.rm)) (s1.y - s1.rm) } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact hb.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.2.1
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.2.2.2.1, hb.2.2.2.1, him.2.1]

private theorem step_adc_imm (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0x69) :
    let r : UInt16 := n.a.toUInt16 + (romByteAt (n.pc + 1)).toUInt16 + (if n.p &&& Flag.C != 0 then 1 else 0)
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = r.toUInt8 ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.ADC, .imm) := by rw [hbyte]; exact opTable_0x69
  have him := postFetch_imm_rel_frozen n hc hpc0 hpc1
  have hs := step_simplePure n hc hpc0 .ADC .imm rfl hop him.1
  have hb := postFetch_mode_base n .imm hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imm).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at him hs hb
  have hex : ((exec .ADC).run s1).2.a =
      (s1.a.toUInt16 + s1.rm.toUInt16 + (if s1.p &&& Flag.C != 0 then 1 else 0)).toUInt8 ∧
      ((exec .ADC).run s1).2.x = s1.x ∧ ((exec .ADC).run s1).2.y = s1.y := ⟨rfl, rfl, rfl⟩
  refine ⟨hs.1, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex.1, hb.2.1, him.2.1, hb.2.2.2.2.1]
  · rw [hs.2.2.2.2, hex.2.1]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex.2.2]; exact hb.2.2.2.1

private theorem step_sbc_imm (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0xE9) :
    let r : UInt16 := n.a.toUInt16 + (romByteAt (n.pc + 1) ^^^ 255).toUInt16 +
      (if n.p &&& Flag.C != 0 then 1 else 0)
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = r.toUInt8 ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.SBC, .imm) := by rw [hbyte]; exact opTable_0xE9
  have him := postFetch_imm_rel_frozen n hc hpc0 hpc1
  have hs := step_simplePure n hc hpc0 .SBC .imm rfl hop him.1
  have hb := postFetch_mode_base n .imm hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imm).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at him hs hb
  have hex : ((exec .SBC).run s1).2.a =
      (s1.a.toUInt16 + (s1.rm ^^^ 255).toUInt16 + (if s1.p &&& Flag.C != 0 then 1 else 0)).toUInt8 ∧
      ((exec .SBC).run s1).2.x = s1.x ∧ ((exec .SBC).run s1).2.y = s1.y := ⟨rfl, rfl, rfl⟩
  refine ⟨hs.1, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex.1, hb.2.1, him.2.1, hb.2.2.2.2.1]
  · rw [hs.2.2.2.2, hex.2.1]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex.2.2]; exact hb.2.2.2.1

private theorem step_lda_zpr (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0xA5) :
    let v := n.ram.get! (romByteAt (n.pc + 1)).toNat
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = v ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.p = setNZ n.p v ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDA, .zpr) := by rw [hbyte]; exact opTable_0xA5
  have hz := postFetch_zpr_clean n hc hpc0 hpc1
  have hs := step_simplePure n hc hpc0 .LDA .zpr rfl hop hz.2
  have hb := postFetch_mode_base n .zpr hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .zpr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hz hs hb
  have hex : ((exec .LDA).run s1).2 = { s1 with a := s1.rm, p := setNZ s1.p s1.rm } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact hz.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.2.1
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.2.2.2.1, hz.1]

private theorem step_ldx_zpr (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0xA6) :
    let v := n.ram.get! (romByteAt (n.pc + 1)).toNat
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = n.a ∧ n'.x = v ∧ n'.y = n.y ∧
    n'.p = setNZ n.p v ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDX, .zpr) := by rw [hbyte]; exact opTable_0xA6
  have hz := postFetch_zpr_clean n hc hpc0 hpc1
  have hs := step_simplePure n hc hpc0 .LDX .zpr rfl hop hz.2
  have hb := postFetch_mode_base n .zpr hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .zpr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hz hs hb
  have hex : ((exec .LDX).run s1).2 = { s1 with x := s1.rm, p := setNZ s1.p s1.rm } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact hb.2.1
  · rw [hs.2.2.2.2, hex]; exact hz.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.2.1
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.2.2.2.1, hz.1]

private theorem step_adc_zpr (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hbyte : romByteAt n.pc = 0x65) :
    let v := n.ram.get! (romByteAt (n.pc + 1)).toNat
    let r : UInt16 := n.a.toUInt16 + v.toUInt16 + (if n.p &&& Flag.C != 0 then 1 else 0)
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = r.toUInt8 ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.ADC, .zpr) := by rw [hbyte]; exact opTable_0x65
  have hz := postFetch_zpr_clean n hc hpc0 hpc1
  have hs := step_simplePure n hc hpc0 .ADC .zpr rfl hop hz.2
  have hb := postFetch_mode_base n .zpr hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .zpr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hz hs hb
  have hex : ((exec .ADC).run s1).2.a =
      (s1.a.toUInt16 + s1.rm.toUInt16 + (if s1.p &&& Flag.C != 0 then 1 else 0)).toUInt8 ∧
      ((exec .ADC).run s1).2.x = s1.x ∧ ((exec .ADC).run s1).2.y = s1.y := ⟨rfl, rfl, rfl⟩
  refine ⟨hs.1, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex.1, hb.2.1, hz.1, hb.2.2.2.2.1]
  · rw [hs.2.2.2.2, hex.2.1]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex.2.2]; exact hb.2.2.2.1

private theorem step_lda_zxr (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hlt : n.pc.toNat + 2 < 65536) (hbyte : romByteAt n.pc = 0xB5) :
    let v := n.ram.get! (romByteAt (n.pc + 1) + n.x).toNat
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = v ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.p = setNZ n.p v ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDA, .zxr) := by rw [hbyte]; exact opTable_0xB5
  have hz := postFetch_zxr_clean n hc hpc0 hpc1 hlt
  have hs := step_simplePure n hc hpc0 .LDA .zxr rfl hop hz.2
  have hb := postFetch_mode_base n .zxr hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .zxr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hz hs hb
  have hex : ((exec .LDA).run s1).2 = { s1 with a := s1.rm, p := setNZ s1.p s1.rm } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact hz.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.2.1
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.2.2.2.1, hz.1]

private theorem step_ldy_zxr (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hlt : n.pc.toNat + 2 < 65536) (hbyte : romByteAt n.pc = 0xB4) :
    let v := n.ram.get! (romByteAt (n.pc + 1) + n.x).toNat
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = v ∧
    n'.p = setNZ n.p v ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDY, .zxr) := by rw [hbyte]; exact opTable_0xB4
  have hz := postFetch_zxr_clean n hc hpc0 hpc1 hlt
  have hs := step_simplePure n hc hpc0 .LDY .zxr rfl hop hz.2
  have hb := postFetch_mode_base n .zxr hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .zxr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hz hs hb
  have hex : ((exec .LDY).run s1).2 = { s1 with y := s1.rm, p := setNZ s1.p s1.rm } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact hb.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact hz.1
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.2.2.2.1, hz.1]

private theorem step_lda_abr_ram (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt3 : n.pc.toNat + 3 < 65536)
    (hbyte : romByteAt n.pc = 0xAD) (hram : romWordAt (n.pc + 1) < 0x2000) :
    let v := n.ram.get! (romWordAt (n.pc + 1) &&& 0x7FF).toNat
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.a = v ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.p = setNZ n.p v ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDA, .abr) := by rw [hbyte]; exact opTable_0xAD
  have ha := postFetch_abr_ram_clean n hc hpc0 hpc1 hpc2 hlt3 hram
  have hs := step_simplePure n hc hpc0 .LDA .abr rfl hop ha.2.2
  have hb := postFetch_mode_base n .abr hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .abr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at ha hs hb
  have hex : ((exec .LDA).run s1).2 = { s1 with a := s1.rm, p := setNZ s1.p s1.rm } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact ha.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.2.1
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.2.2.2.1, ha.2.1]

private theorem step_ldy_abr_ram (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt3 : n.pc.toNat + 3 < 65536)
    (hbyte : romByteAt n.pc = 0xAC) (hram : romWordAt (n.pc + 1) < 0x2000) :
    let v := n.ram.get! (romWordAt (n.pc + 1) &&& 0x7FF).toNat
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = v ∧
    n'.p = setNZ n.p v ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDY, .abr) := by rw [hbyte]; exact opTable_0xAC
  have ha := postFetch_abr_ram_clean n hc hpc0 hpc1 hpc2 hlt3 hram
  have hs := step_simplePure n hc hpc0 .LDY .abr rfl hop ha.2.2
  have hb := postFetch_mode_base n .abr hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .abr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at ha hs hb
  have hex : ((exec .LDY).run s1).2 = { s1 with y := s1.rm, p := setNZ s1.p s1.rm } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact hb.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact ha.2.1
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.2.2.2.1, ha.2.1]

private theorem step_cmp_ayr_rom (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt3 : n.pc.toNat + 3 < 65536)
    (hbyte : romByteAt n.pc = 0xD9)
    (hhi_lo : 0x80 ≤ (romByteAt (n.pc + 2)).toNat) (hhi_hi : (romByteAt (n.pc + 2)).toNat < 0xFF) :
    let v := romByteAt (romWordAt (n.pc + 1) + n.y.toUInt16)
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.p = setNZ (setFlag n.p Flag.C (n.a ≥ v)) (n.a - v) ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.CMP, .ayr) := by rw [hbyte]; exact opTable_0xD9
  have ha := postFetch_ayr_rom_clean n hc hpc0 hpc1 hpc2 hlt3 hhi_lo hhi_hi
  have hs := step_simplePure n hc hpc0 .CMP .ayr rfl hop ha.2.2
  have hb := postFetch_mode_base n .ayr hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .ayr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at ha hs hb
  have hex : ((exec .CMP).run s1).2 =
      { s1 with p := setNZ (setFlag s1.p Flag.C (s1.a ≥ s1.rm)) (s1.a - s1.rm) } := rfl
  refine ⟨hs.1, ?_, ?_, ?_, ?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [hs.2.2.2.2, hex]; exact hb.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.1
  · rw [hs.2.2.2.2, hex]; exact hb.2.2.2.1
  · rw [hs.2.2.2.2, hex]; dsimp only; rw [hb.2.2.2.2.1, hb.2.1, ha.2.1]

private theorem step_sta_abw_ram (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt3 : n.pc.toNat + 3 < 65536)
    (hbyte : romByteAt n.pc = 0x8D) (hlt : romWordAt (n.pc + 1) < 0x2000) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = n.p ∧ n'.s = n.s ∧
    n'.ram = n.ram.set! (romWordAt (n.pc + 1) &&& 0x7FF).toNat n.a ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.STA, .abw) := by rw [hbyte]; exact opTable_0x8D
  have hta := postFetch_addr_abw_ta n hc.1 hpc0 (by simpa [modeLength] using hlt3)
  have hfz := postFetch_abw_frozen n hc hpc0 hpc1 hpc2
  have hs := step_sta_lt_2000 n hc hpc0 .abw hop hfz (by rw [hta]; exact hlt)
  rw [hta] at hs
  exact hs

private theorem step_sta_zxw_ram (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hlt2 : n.pc.toNat + 2 < 65536) (hbyte : romByteAt n.pc = 0x95) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = n.p ∧ n'.s = n.s ∧
    n'.ram = n.ram.set! (romByteAt (n.pc + 1) + n.x).toNat n.a ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.STA, .zxw) := by rw [hbyte]; exact opTable_0x95
  have hz := postFetch_zxw_clean n hc hpc0 hpc1 hlt2
  have hlt : ((addr .zxw).run (fetch.run n).2).2.ta < 0x2000 := by
    rw [hz.1]; exact u8_toUInt16_lt_2000 _
  have hs := step_sta_lt_2000 n hc hpc0 .zxw hop hz.2 hlt
  rw [hz.1, u8_toUInt16_and_7FF] at hs
  exact hs

private theorem step_sta_axw_ram (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt3 : n.pc.toNat + 3 < 65536)
    (hbyte : romByteAt n.pc = 0x9D) (hhi : (romByteAt (n.pc + 2)).toNat < 0x1F)
    (hlt : romWordAt (n.pc + 1) + n.x.toUInt16 < 0x2000) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = n.p ∧ n'.s = n.s ∧
    n'.ram = n.ram.set! ((romWordAt (n.pc + 1) + n.x.toUInt16) &&& 0x7FF).toNat n.a ∧
    LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.STA, .axw) := by rw [hbyte]; exact opTable_0x9D
  have ha := postFetch_axw_ram_clean n hc hpc0 hpc1 hpc2 hlt3 hhi
  have hs := step_sta_lt_2000 n hc hpc0 .axw hop ha.2 (by rw [ha.1]; exact hlt)
  rw [ha.1] at hs
  exact hs

/-! ## Section 3 (Part A): Unconditional `$BDB1` Block-Search Loop (`guard_bdb1_exec`) -/

private theorem cmp_z_iff_cert :
    ((List.range 256).all fun i => (List.range 256).all fun j =>
      (i.toUInt8 - j.toUInt8 == 0) == (i == j)) = true := by
  native_decide

private theorem cmp_z_iff (a b : UInt8) : (a - b == 0) = (a == b) := by
  have hi := List.all_eq_true.mp cmp_z_iff_cert a.toNat (List.mem_range.mpr a.toBitVec.isLt)
  have hj := List.all_eq_true.mp hi b.toNat (List.mem_range.mpr b.toBitVec.isLt)
  rw [toNat_toUInt8, toNat_toUInt8] at hj
  have h := beq_iff_eq.mp hj
  have hab : (a.toNat == b.toNat) = (a == b) := by
    by_cases he : a = b
    · subst he; simp
    · have hne : a.toNat ≠ b.toNat := fun hn => he (UInt8.toNat.inj hn)
      simp [beq_false_of_ne he, beq_false_of_ne hne]
  exact h.trans hab

private theorem bpl_idx_step_cert :
    ((List.range 13).all fun idx =>
      (UInt8.ofNat (idx + 1) - 1 == UInt8.ofNat idx) &&
      !(UInt8.ofNat idx &&& 0x80 != 0) &&
      decide ((UInt8.ofNat idx).toNat ≤ 13)) = true := by
  native_decide

private theorem bpl_idx_step (idx : Nat) (h : idx ≤ 12) :
    UInt8.ofNat (idx + 1) - 1 = UInt8.ofNat idx ∧
    (UInt8.ofNat idx &&& 0x80 != 0) = false ∧
    (UInt8.ofNat idx).toNat ≤ 13 := by
  have hi := List.all_eq_true.mp bpl_idx_step_cert idx (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hi
  exact ⟨hi.1.1, hi.1.2, hi.2⟩

private theorem rom_partA_bytes :
    romByteAt 0xBDB1 = 0x20 ∧ romWordAt 0xBDB2 = 0xBDF6 ∧
    romByteAt 0xBDB4 = 0x90 ∧ romByteAt 0xBDB5 = 0x31 ∧
    romByteAt 0xBDB6 = 0x98 ∧ romByteAt 0xBDB7 = 0xC9 ∧ romByteAt 0xBDB8 = 0x09 ∧
    romByteAt 0xBDB9 = 0x90 ∧ romByteAt 0xBDBA = 0x02 ∧ romByteAt 0xBDBB = 0xE9 ∧
    romByteAt 0xBDBC = 0x05 ∧ romByteAt 0xBDBD = 0x20 ∧
    romByteAt 0xBDF6 = 0xA0 ∧ romByteAt 0xBDF7 = 0x0D ∧
    romByteAt 0xBDF8 = 0xD9 ∧ romWordAt 0xBDF9 = 0xBDE8 ∧ romByteAt 0xBDFA = 0xBD ∧
    romByteAt 0xBDFB = 0xF0 ∧ romByteAt 0xBDFC = 0x04 ∧
    romByteAt 0xBDFD = 0x88 ∧
    romByteAt 0xBDFE = 0x10 ∧ romByteAt 0xBDFF = 0xF8 ∧
    romByteAt 0xBE00 = 0x18 ∧ romByteAt 0xBE01 = 0x60 ∧
    romWordAt 0xBDBE = 0x8E04 := by
  have hc := romSlice_partA_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hs1, hs2⟩, hw1⟩, hw2⟩, hbd⟩, hbe⟩
  exact ⟨romByteAt_of_slice hs1 0 (by decide), hw1,
    romByteAt_of_slice hs1 3 (by decide), romByteAt_of_slice hs1 4 (by decide),
    romByteAt_of_slice hs1 5 (by decide), romByteAt_of_slice hs1 6 (by decide),
    romByteAt_of_slice hs1 7 (by decide), romByteAt_of_slice hs1 8 (by decide),
    romByteAt_of_slice hs1 9 (by decide), romByteAt_of_slice hs1 10 (by decide),
    romByteAt_of_slice hs1 11 (by decide), hbd,
    romByteAt_of_slice hs2 0 (by decide), romByteAt_of_slice hs2 1 (by decide),
    romByteAt_of_slice hs2 2 (by decide), hw2, romByteAt_of_slice hs2 4 (by decide),
    romByteAt_of_slice hs2 5 (by decide), romByteAt_of_slice hs2 6 (by decide),
    romByteAt_of_slice hs2 7 (by decide),
    romByteAt_of_slice hs2 8 (by decide), romByteAt_of_slice hs2 9 (by decide),
    romByteAt_of_slice hs2 10 (by decide), romByteAt_of_slice hs2 11 (by decide), hbe⟩

theorem bdf8_loop_exec (idx : Nat) (hidx : idx ≤ 13) (m : Nes)
    (hc : LocalClean m) (hpc : m.pc = 0xBDF8) (hy : m.y = UInt8.ofNat idx) :
    ∃ k, 2 ≤ k ∧ k ≤ 4 * idx + 5 ∧
      let m' := Bounds.tickN k m
      m'.pc = 0xBE01 ∧ m'.s = m.s ∧ m'.ram = m.ram ∧ LocalClean m' ∧
      (((m'.p &&& Flag.C != 0) = true ∧ m'.y.toNat ≤ 13) ∨
       (m'.p &&& Flag.C != 0) = false) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hb8, hw9, hba, hbb, hbc, hbd, hbe, hbf, hc0, _, _⟩ :=
    rom_partA_bytes
  induction idx generalizing m with
  | zero =>
    obtain ⟨m1, hm1⟩ : ∃ m1, (cpuTick.run m).2 = m1 := ⟨_, rfl⟩
    have hrom2 : romByteAt (m.pc + 2) = 0xBD := by
      rw [hpc, show (0xBDF8 : UInt16) + 2 = 0xBDFA by decide]; exact hba
    obtain ⟨h1_pc_e, h1_a, h1_x, h1_y, h1_p, h1_s, h1_ram, h1_lc⟩ :=
      step_cmp_ayr_rom m hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
        (by rw [hpc]; decide) (by rw [hpc]; exact hb8)
        (by rw [hrom2]; decide) (by rw [hrom2]; decide)
    rw [hm1] at h1_pc_e h1_a h1_x h1_y h1_p h1_s h1_ram h1_lc
    have h1_pc : m1.pc = 0xBDFB := by rw [h1_pc_e, hpc]; decide
    have h1_w : romWordAt (m.pc + 1) = 0xBDE8 := by rw [hpc]; exact hw9
    rw [h1_w] at h1_p
    let rm := romByteAt (0xBDE8 + m.y.toUInt16)
    obtain ⟨m2, hm2⟩ : ∃ m2, (cpuTick.run m1).2 = m2 := ⟨_, rfl⟩
    have hop2 : opTable[(romByteAt m1.pc).toNat]! = (.BEQ, .rel) := by rw [h1_pc, hbb]; exact opTable_0xF0
    obtain ⟨h2_pc_e, h2_a, h2_x, h2_y, h2_p, h2_s, h2_ram, h2_lc⟩ :=
      step_branch m1 h1_lc (by rw [h1_pc]; decide) (by rw [h1_pc]; decide)
        (by rw [h1_pc]; decide) .BEQ rfl hop2
    rw [hm2] at h2_pc_e h2_a h2_x h2_y h2_p h2_s h2_ram h2_lc
    have h2_rel : romByteAt (0xBDFB + 1) = 0x04 := by
      rw [show (0xBDFB : UInt16) + 1 = 0xBDFC by decide]; exact hbc
    have h2_bc : BranchCond .BEQ m1.p = (m.a == rm) := by
      dsimp only [BranchCond]
      rw [h1_p, setNZ_Z_test, cmp_z_iff]
    by_cases hmatch : m.a = rm
    · have hbeq_t : (m.a == rm) = true := beq_iff_eq.mpr hmatch
      have hge_t : decide (m.a ≥ rm) = true := by
        rw [hmatch]; exact decide_eq_true (UInt8.le_refl rm)
      have h2_pc : m2.pc = 0xBE01 := by
        rw [h2_bc, hbeq_t, h1_pc, h2_rel] at h2_pc_e
        simp only [↓reduceIte] at h2_pc_e
        exact h2_pc_e.trans (by decide)
      have h2_c : (m2.p &&& Flag.C != 0) = true := by
        rw [h2_p, h1_p, setNZ_C_pres, setFlag_C_test, hge_t]
      have h2_y_le : m2.y.toNat ≤ 13 := by
        rw [h2_y, h1_y, hy]; decide
      refine ⟨2, by omega, by omega, ?_⟩
      have htk : tickN 2 m = m2 := by rw [tickN_succ, hm1, tickN_succ, hm2, tickN_zero]
      rw [htk]
      exact ⟨h2_pc, h2_s.trans h1_s, h2_ram.trans h1_ram, h2_lc, Or.inl ⟨h2_c, h2_y_le⟩⟩
    · have hbeq_f : (m.a == rm) = false := beq_false_of_ne hmatch
      have h2_pc : m2.pc = 0xBDFD := by
        rw [h2_bc, hbeq_f, h1_pc] at h2_pc_e
        simp only [Bool.false_eq_true, ↓reduceIte] at h2_pc_e
        exact h2_pc_e.trans (by decide)
      obtain ⟨m3, hm3⟩ : ∃ m3, (cpuTick.run m2).2 = m3 := ⟨_, rfl⟩
      obtain ⟨h3_pc_e, h3_a, h3_x, h3_y_e, h3_p, h3_s, h3_ram, h3_lc⟩ :=
        step_dey m2 h2_lc (by rw [h2_pc]; decide) (by rw [h2_pc]; decide) (by rw [h2_pc]; exact hbd)
      rw [hm3] at h3_pc_e h3_a h3_x h3_y_e h3_p h3_s h3_ram h3_lc
      have h3_pc : m3.pc = 0xBDFE := by rw [h3_pc_e, h2_pc]; decide
      obtain ⟨m4, hm4⟩ : ∃ m4, (cpuTick.run m3).2 = m4 := ⟨_, rfl⟩
      have hop4 : opTable[(romByteAt m3.pc).toNat]! = (.BPL, .rel) := by rw [h3_pc, hbe]; exact opTable_0x10
      obtain ⟨h4_pc_e, h4_a, h4_x, h4_y, h4_p, h4_s, h4_ram, h4_lc⟩ :=
        step_branch m3 h3_lc (by rw [h3_pc]; decide) (by rw [h3_pc]; decide)
          (by rw [h3_pc]; decide) .BPL rfl hop4
      rw [hm4] at h4_pc_e h4_a h4_x h4_y h4_p h4_s h4_ram h4_lc
      have h4_bc : BranchCond .BPL m3.p = false := by
        dsimp only [BranchCond]
        rw [h3_p, setNZ_N_test, h2_y, h1_y, hy]
        decide
      have h4_pc : m4.pc = 0xBE00 := by
        rw [h4_bc, h3_pc] at h4_pc_e
        simp only [Bool.false_eq_true, ↓reduceIte] at h4_pc_e
        exact h4_pc_e.trans (by decide)
      obtain ⟨m5, hm5⟩ : ∃ m5, (cpuTick.run m4).2 = m5 := ⟨_, rfl⟩
      obtain ⟨h5_pc_e, h5_a, h5_x, h5_y, h5_p, h5_s, h5_ram, h5_lc⟩ :=
        step_clc m4 h4_lc (by rw [h4_pc]; decide) (by rw [h4_pc]; decide) (by rw [h4_pc]; exact hc0)
      rw [hm5] at h5_pc_e h5_a h5_x h5_y h5_p h5_s h5_ram h5_lc
      have h5_pc : m5.pc = 0xBE01 := by rw [h5_pc_e, h4_pc]; decide
      have h5_c : (m5.p &&& Flag.C != 0) = false := by rw [h5_p, setFlag_C_test]
      refine ⟨5, by omega, by omega, ?_⟩
      have htk : tickN 5 m = m5 := by
        rw [tickN_succ, hm1, tickN_succ, hm2, tickN_succ, hm3, tickN_succ, hm4, tickN_succ, hm5, tickN_zero]
      rw [htk]
      exact ⟨h5_pc,
        h5_s.trans (h4_s.trans (h3_s.trans (h2_s.trans h1_s))),
        h5_ram.trans (h4_ram.trans (h3_ram.trans (h2_ram.trans h1_ram))),
        h5_lc, Or.inr h5_c⟩
  | succ idx' ih =>
    obtain ⟨m1, hm1⟩ : ∃ m1, (cpuTick.run m).2 = m1 := ⟨_, rfl⟩
    have hrom2 : romByteAt (m.pc + 2) = 0xBD := by
      rw [hpc, show (0xBDF8 : UInt16) + 2 = 0xBDFA by decide]; exact hba
    obtain ⟨h1_pc_e, h1_a, h1_x, h1_y, h1_p, h1_s, h1_ram, h1_lc⟩ :=
      step_cmp_ayr_rom m hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
        (by rw [hpc]; decide) (by rw [hpc]; exact hb8)
        (by rw [hrom2]; decide) (by rw [hrom2]; decide)
    rw [hm1] at h1_pc_e h1_a h1_x h1_y h1_p h1_s h1_ram h1_lc
    have h1_pc : m1.pc = 0xBDFB := by rw [h1_pc_e, hpc]; decide
    have h1_w : romWordAt (m.pc + 1) = 0xBDE8 := by rw [hpc]; exact hw9
    rw [h1_w] at h1_p
    let rm := romByteAt (0xBDE8 + m.y.toUInt16)
    obtain ⟨m2, hm2⟩ : ∃ m2, (cpuTick.run m1).2 = m2 := ⟨_, rfl⟩
    have hop2 : opTable[(romByteAt m1.pc).toNat]! = (.BEQ, .rel) := by rw [h1_pc, hbb]; exact opTable_0xF0
    obtain ⟨h2_pc_e, h2_a, h2_x, h2_y, h2_p, h2_s, h2_ram, h2_lc⟩ :=
      step_branch m1 h1_lc (by rw [h1_pc]; decide) (by rw [h1_pc]; decide)
        (by rw [h1_pc]; decide) .BEQ rfl hop2
    rw [hm2] at h2_pc_e h2_a h2_x h2_y h2_p h2_s h2_ram h2_lc
    have h2_rel : romByteAt (0xBDFB + 1) = 0x04 := by
      rw [show (0xBDFB : UInt16) + 1 = 0xBDFC by decide]; exact hbc
    have h2_bc : BranchCond .BEQ m1.p = (m.a == rm) := by
      dsimp only [BranchCond]
      rw [h1_p, setNZ_Z_test, cmp_z_iff]
    by_cases hmatch : m.a = rm
    · have hbeq_t : (m.a == rm) = true := beq_iff_eq.mpr hmatch
      have hge_t : decide (m.a ≥ rm) = true := by
        rw [hmatch]; exact decide_eq_true (UInt8.le_refl rm)
      have h2_pc : m2.pc = 0xBE01 := by
        rw [h2_bc, hbeq_t, h1_pc, h2_rel] at h2_pc_e
        simp only [↓reduceIte] at h2_pc_e
        exact h2_pc_e.trans (by decide)
      have h2_c : (m2.p &&& Flag.C != 0) = true := by
        rw [h2_p, h1_p, setNZ_C_pres, setFlag_C_test, hge_t]
      have h2_y_le : m2.y.toNat ≤ 13 := by
        have hmy : m2.y = UInt8.ofNat (idx' + 1) := by rw [h2_y, h1_y, hy]
        rw [hmy]
        have : (UInt8.ofNat (idx' + 1)).toNat = idx' + 1 := by
          change (idx' + 1) % 256 = idx' + 1; omega
        omega
      refine ⟨2, by omega, by omega, ?_⟩
      have htk : tickN 2 m = m2 := by rw [tickN_succ, hm1, tickN_succ, hm2, tickN_zero]
      rw [htk]
      exact ⟨h2_pc, h2_s.trans h1_s, h2_ram.trans h1_ram, h2_lc, Or.inl ⟨h2_c, h2_y_le⟩⟩
    · have hbeq_f : (m.a == rm) = false := beq_false_of_ne hmatch
      have h2_pc : m2.pc = 0xBDFD := by
        rw [h2_bc, hbeq_f, h1_pc] at h2_pc_e
        simp only [Bool.false_eq_true, ↓reduceIte] at h2_pc_e
        exact h2_pc_e.trans (by decide)
      obtain ⟨m3, hm3⟩ : ∃ m3, (cpuTick.run m2).2 = m3 := ⟨_, rfl⟩
      obtain ⟨h3_pc_e, h3_a, h3_x, h3_y_e, h3_p, h3_s, h3_ram, h3_lc⟩ :=
        step_dey m2 h2_lc (by rw [h2_pc]; decide) (by rw [h2_pc]; decide) (by rw [h2_pc]; exact hbd)
      rw [hm3] at h3_pc_e h3_a h3_x h3_y_e h3_p h3_s h3_ram h3_lc
      have h3_pc : m3.pc = 0xBDFE := by rw [h3_pc_e, h2_pc]; decide
      obtain ⟨hsub, hnn, _⟩ := bpl_idx_step idx' (by omega)
      have h3_y : m3.y = UInt8.ofNat idx' := by rw [h3_y_e, h2_y, h1_y, hy, hsub]
      obtain ⟨m4, hm4⟩ : ∃ m4, (cpuTick.run m3).2 = m4 := ⟨_, rfl⟩
      have hop4 : opTable[(romByteAt m3.pc).toNat]! = (.BPL, .rel) := by rw [h3_pc, hbe]; exact opTable_0x10
      obtain ⟨h4_pc_e, h4_a, h4_x, h4_y, h4_p, h4_s, h4_ram, h4_lc⟩ :=
        step_branch m3 h3_lc (by rw [h3_pc]; decide) (by rw [h3_pc]; decide)
          (by rw [h3_pc]; decide) .BPL rfl hop4
      rw [hm4] at h4_pc_e h4_a h4_x h4_y h4_p h4_s h4_ram h4_lc
      have h4_rel : romByteAt (0xBDFE + 1) = 0xF8 := by
        rw [show (0xBDFE : UInt16) + 1 = 0xBDFF by decide]; exact hbf
      have h4_bc : BranchCond .BPL m3.p = true := by
        dsimp only [BranchCond]
        rw [h3_p, setNZ_N_test, h2_y, h1_y, hy, hsub, hnn]
        decide
      have h4_pc : m4.pc = 0xBDF8 := by
        rw [h4_bc, h3_pc, h4_rel] at h4_pc_e
        simp only [↓reduceIte] at h4_pc_e
        exact h4_pc_e.trans (by decide)
      have h4_y' : m4.y = UInt8.ofNat idx' := h4_y.trans h3_y
      have h4_s' : m4.s = m.s := h4_s.trans (h3_s.trans (h2_s.trans h1_s))
      have h4_ram' : m4.ram = m.ram := h4_ram.trans (h3_ram.trans (h2_ram.trans h1_ram))
      obtain ⟨k', hk'1, hk'2, hk'p⟩ := ih (by omega) m4 h4_lc h4_pc h4_y'
      refine ⟨4 + k', by omega, by omega, ?_⟩
      have htk4 : tickN 4 m = m4 := by
        rw [tickN_succ, hm1, tickN_succ, hm2, tickN_succ, hm3, tickN_succ, hm4, tickN_zero]
      rw [tickN_add, htk4]
      exact ⟨hk'p.1, hk'p.2.1.trans h4_s', hk'p.2.2.1.trans h4_ram', hk'p.2.2.2⟩

private theorem bdb6_s_ram_pres (m : Nes) (hc : LocalClean m) (hpc : m.pc = 0xBDB6) :
    LocalClean (tickN 3 m) ∧ (tickN 3 m).s = m.s ∧ (tickN 3 m).ram = m.ram ∧
    ((tickN 3 m).pc = 0xBDBD ∨
      ((tickN 3 m).pc = 0xBDBB ∧ (tickN 4 m).s = m.s ∧ (tickN 4 m).ram = m.ram)) := by
  obtain ⟨_, _, _, _, hb6, hb7, _, hb9, hba, hbb, _, _, _⟩ := rom_partA_bytes
  obtain ⟨m1, hm1⟩ : ∃ m1, (cpuTick.run m).2 = m1 := ⟨_, rfl⟩
  obtain ⟨h1_pc_e, _, _, _, _, h1_s, h1_ram, h1_lc⟩ :=
    step_tya m hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb6)
  rw [hm1] at h1_pc_e h1_s h1_ram h1_lc
  have h1_pc : m1.pc = 0xBDB7 := by rw [h1_pc_e, hpc]; decide
  obtain ⟨m2, hm2⟩ : ∃ m2, (cpuTick.run m1).2 = m2 := ⟨_, rfl⟩
  obtain ⟨h2_pc_e, _, _, _, h2_p, h2_s, h2_ram, h2_lc⟩ :=
    step_cmp_imm m1 h1_lc (by rw [h1_pc]; decide) (by rw [h1_pc]; decide) (by rw [h1_pc]; exact hb7)
  rw [hm2] at h2_pc_e h2_p h2_s h2_ram h2_lc
  have h2_pc : m2.pc = 0xBDB9 := by rw [h2_pc_e, h1_pc]; decide
  obtain ⟨m3, hm3⟩ : ∃ m3, (cpuTick.run m2).2 = m3 := ⟨_, rfl⟩
  have hop3 : opTable[(romByteAt m2.pc).toNat]! = (.BCC, .rel) := by rw [h2_pc, hb9]; exact opTable_0x90
  obtain ⟨h3_pc_e, _, _, _, _, h3_s, h3_ram, h3_lc⟩ :=
    step_branch m2 h2_lc (by rw [h2_pc]; decide) (by rw [h2_pc]; decide)
      (by rw [h2_pc]; decide) .BCC rfl hop3
  rw [hm3] at h3_pc_e h3_s h3_ram h3_lc
  have htk3 : tickN 3 m = m3 := by rw [tickN_succ, hm1, tickN_succ, hm2, tickN_succ, hm3, tickN_zero]
  have hm3_s : m3.s = m.s := h3_s.trans (h2_s.trans h1_s)
  have hm3_ram : m3.ram = m.ram := h3_ram.trans (h2_ram.trans h1_ram)
  rw [htk3]
  refine ⟨h3_lc, hm3_s, hm3_ram, ?_⟩
  by_cases hbc : BranchCond .BCC m2.p = true
  · left
    rw [hbc, h2_pc, show romByteAt (0xBDB9 + 1) = 0x02 from hba] at h3_pc_e
    simp only [↓reduceIte] at h3_pc_e
    exact h3_pc_e.trans (by decide)
  · right
    have hbf := Bool.eq_false_iff.mpr hbc
    have h3_pc : m3.pc = 0xBDBB := by
      rw [hbf, h2_pc] at h3_pc_e
      simp only [Bool.false_eq_true, ↓reduceIte] at h3_pc_e
      exact h3_pc_e.trans (by decide)
    obtain ⟨m4, hm4⟩ : ∃ m4, (cpuTick.run m3).2 = m4 := ⟨_, rfl⟩
    obtain ⟨_, _, _, _, h4_s, h4_ram, _⟩ :=
      step_sbc_imm m3 h3_lc (by rw [h3_pc]; decide) (by rw [h3_pc]; decide) (by rw [h3_pc]; exact hbb)
    rw [hm4] at h4_s h4_ram
    have htk4 : tickN 4 m = m4 := by
      rw [show (4 : Nat) = 3 + 1 by rfl, tickN_add, htk3, tickN_succ, tickN_zero, hm4]
    rw [htk4]
    exact ⟨h3_pc, h4_s.trans hm3_s, h4_ram.trans hm3_ram⟩

theorem guard_bdb1_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xBDB1)
    (hsz : n.ram.size = 2048) (hsp : 2 ≤ n.s.toNat) :
    ∃ k, 1 ≤ k ∧ k ≤ 68 ∧
      let m := Bounds.tickN k n
      LocalClean m ∧ m.s = n.s ∧ m.ram.size = 2048 ∧
      (m.pc = 0xBDE7 ∨ (m.pc = 0xBDBD ∧ m.a.toNat < 9)) := by
  obtain ⟨hb1, hw2, hb4, hb5, _, _, _, _, _, _, _, hbd_b, hbf6, _, _, _, _, _, _, _, _, _, _, hbe1, hwbe⟩ :=
    rom_partA_bytes
  have _ := hsp
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨h1_pc_e, _, _, _, _, h1_s, h1_ram, h1_sz, h1_lc⟩ :=
    step_jsr_abw n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; decide) hsz (by rw [hpc]; exact hb1)
  rw [hn1] at h1_pc_e h1_s h1_ram h1_sz h1_lc
  have h1_pc : n1.pc = 0xBDF6 := by rw [h1_pc_e, hpc]; exact hw2
  have h1_pc2 : n.pc + 2 = 0xBDB3 := by rw [hpc]; decide
  rw [h1_pc2] at h1_ram
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨h2_pc_e, _, _, h2_y, h2_s, h2_ram, h2_lc⟩ :=
    step_ldy_imm n1 h1_lc (by rw [h1_pc]; decide) (by rw [h1_pc]; decide) (by rw [h1_pc]; exact hbf6)
  rw [hn2] at h2_pc_e h2_y h2_s h2_ram h2_lc
  have h2_pc : n2.pc = 0xBDF8 := by rw [h2_pc_e, h1_pc]; decide
  have h2_y' : n2.y = UInt8.ofNat 13 := by
    rw [h1_pc, show romByteAt (0xBDF6 + 1) = 0x0D from by decide] at h2_y
    exact h2_y
  obtain ⟨k1, hk1_ge, hk1_le, hk1_p⟩ := bdf8_loop_exec 13 (by omega) n2 h2_lc h2_pc h2_y'
  obtain ⟨n3, hn3⟩ : ∃ n3, tickN k1 n2 = n3 := ⟨_, rfl⟩
  rw [hn3] at hk1_p
  obtain ⟨h3_pc, h3_s, h3_ram, h3_lc, h3_cond⟩ := hk1_p
  have hn3_s : n3.s = n.s - 2 := h3_s.trans (h2_s.trans h1_s)
  have hn3_ram : n3.ram = n1.ram := h3_ram.trans h2_ram
  obtain ⟨n4, hn4⟩ : ∃ n4, (cpuTick.run n3).2 = n4 := ⟨_, rfl⟩
  obtain ⟨h4_pc_e, _, _, h4_y, h4_p, h4_s_e, h4_ram_e, h4_lc⟩ :=
    step_rts_imp n3 h3_lc (by rw [h3_pc]; decide) (by rw [h3_pc]; decide) (by rw [h3_pc]; exact hbe1)
  rw [hn4] at h4_pc_e h4_y h4_p h4_s_e h4_ram_e h4_lc
  have hstk := u8_stack_arith n.s
  have h4_s : n4.s = n.s := by rw [h4_s_e, hn3_s, hstk.2.1]
  have h4_ram : n4.ram = n1.ram := h4_ram_e.trans hn3_ram
  have hsz_mid : (n.ram.set! (stackAddr n.s &&& 0x7FF).toNat ((0xBDB3 : UInt16) >>> 8).toUInt8).size = 2048 := by
    rw [ByteArray.size_set!, hsz]
  have hlo : n3.ram.get! (stackAddr (n3.s + 1) &&& 0x7FF).toNat = (0xBDB3 : UInt16).toUInt8 := by
    rw [hn3_ram, h1_ram, hn3_s, hstk.1]
    exact ram_get!_set!_eq _ hsz_mid _ _ (u8_stack_arith (n.s - 1)).2.2.2.2.2.2.2
  have hhi : n3.ram.get! (stackAddr (n3.s + 2) &&& 0x7FF).toNat = ((0xBDB3 : UInt16) >>> 8).toUInt8 := by
    rw [hn3_ram, h1_ram, hn3_s, hstk.2.1]
    rw [ram_get!_set!_ne _ hsz_mid _ _ _ hstk.2.2.2.2.2.2.2 hstk.2.2.2.2.2.2.1]
    exact ram_get!_set!_eq _ hsz _ _ hstk.2.2.2.2.2.2.2
  have h4_pc : n4.pc = 0xBDB4 := by rw [hlo, hhi] at h4_pc_e; exact h4_pc_e.trans (by decide)
  obtain ⟨n5, hn5⟩ : ∃ n5, (cpuTick.run n4).2 = n5 := ⟨_, rfl⟩
  have hop5 : opTable[(romByteAt n4.pc).toNat]! = (.BCC, .rel) := by rw [h4_pc, hb4]; exact opTable_0x90
  obtain ⟨h5_pc_e, _, _, h5_y_e, _, h5_s_e, h5_ram_e, h5_lc⟩ :=
    step_branch n4 h4_lc (by rw [h4_pc]; decide) (by rw [h4_pc]; decide)
      (by rw [h4_pc]; decide) .BCC rfl hop5
  rw [hn5] at h5_pc_e h5_y_e h5_s_e h5_ram_e h5_lc
  have htk_n4 : tickN (2 + k1 + 1) n = n4 := by
    have h2n : tickN 2 n = n2 := by rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
    rw [tickN_add, tickN_add, h2n, hn3, tickN_succ, hn4, tickN_zero]
  have htk_n5 : tickN (2 + k1 + 2) n = n5 := by
    rw [show 2 + k1 + 2 = (2 + k1 + 1) + 1 by omega, tickN_add, htk_n4, tickN_succ, hn5, tickN_zero]
  have h5_s : n5.s = n.s := h5_s_e.trans h4_s
  have h5_ram_sz : n5.ram.size = 2048 := by rw [h5_ram_e, h4_ram, h1_sz]
  rcases h3_cond with ⟨hc_t, hy_le⟩ | hc_f
  · have h5_c : (n4.p &&& Flag.C != 0) = true := by rw [h4_p, hc_t]
    have h5_bc : BranchCond .BCC n4.p = false := by dsimp only [BranchCond]; rw [h5_c]; decide
    have h5_pc : n5.pc = 0xBDB6 := by
      rw [h5_bc, h4_pc] at h5_pc_e
      simp only [Bool.false_eq_true, ↓reduceIte] at h5_pc_e
      exact h5_pc_e.trans (by decide)
    have h5_y : n5.y.toNat ≤ 13 := by rw [h5_y_e, h4_y]; exact hy_le
    obtain ⟨k2, hk2_eq, h2_pc, h2_a, h2_lc⟩ := guard_bdbd_exec n5 h5_lc h5_pc h5_y
    have hpres := bdb6_s_ram_pres n5 h5_lc h5_pc
    refine ⟨(2 + k1 + 2) + k2, by omega, by omega, ?_⟩
    rw [tickN_add, htk_n5]
    refine ⟨h2_lc, ?_, ?_, Or.inr ⟨h2_pc, h2_a⟩⟩
    · rcases hk2_eq with rfl | rfl
      · exact hpres.2.1.trans h5_s
      · rcases hpres.2.2.2 with h3bd | ⟨_, h4s, _⟩
        · exfalso
          have h4tk : tickN 4 n5 = (cpuTick.run (tickN 3 n5)).2 := by
            rw [show (4 : Nat) = 3 + 1 by rfl, tickN_add, tickN_succ, tickN_zero]
          have hjs := step_jsr_abw (tickN 3 n5) hpres.1 (by rw [h3bd]; decide) (by rw [h3bd]; decide)
            (by rw [h3bd]; decide) (by rw [h3bd]; decide) (by rw [h3bd]; decide)
            (by rw [hpres.2.2.1, h5_ram_sz]) (by rw [h3bd]; exact hbd_b)
          have hpc8 : (tickN 4 n5).pc = 0x8E04 := by rw [h4tk, hjs.1, h3bd]; exact hwbe
          rw [hpc8] at h2_pc
          exact absurd h2_pc (by decide)
        · exact h4s.trans h5_s
    · rcases hk2_eq with rfl | rfl
      · rw [hpres.2.2.1, h5_ram_sz]
      · rcases hpres.2.2.2 with h3bd | ⟨_, _, h4r⟩
        · exfalso
          have h4tk : tickN 4 n5 = (cpuTick.run (tickN 3 n5)).2 := by
            rw [show (4 : Nat) = 3 + 1 by rfl, tickN_add, tickN_succ, tickN_zero]
          have hjs := step_jsr_abw (tickN 3 n5) hpres.1 (by rw [h3bd]; decide) (by rw [h3bd]; decide)
            (by rw [h3bd]; decide) (by rw [h3bd]; decide) (by rw [h3bd]; decide)
            (by rw [hpres.2.2.1, h5_ram_sz]) (by rw [h3bd]; exact hbd_b)
          have hpc8 : (tickN 4 n5).pc = 0x8E04 := by rw [h4tk, hjs.1, h3bd]; exact hwbe
          rw [hpc8] at h2_pc
          exact absurd h2_pc (by decide)
        · rw [h4r, h5_ram_sz]
  · have h5_c : (n4.p &&& Flag.C != 0) = false := by rw [h4_p, hc_f]
    have h5_bc : BranchCond .BCC n4.p = true := by dsimp only [BranchCond]; rw [h5_c]; decide
    have h5_pc : n5.pc = 0xBDE7 := by
      rw [h5_bc, h4_pc, show romByteAt (0xBDB4 + 1) = 0x31 from hb5] at h5_pc_e
      simp only [↓reduceIte] at h5_pc_e
      exact h5_pc_e.trans (by decide)
    refine ⟨2 + k1 + 2, by omega, by omega, ?_⟩
    rw [htk_n5]
    exact ⟨h5_lc, h5_s, h5_ram_sz, Or.inl h5_pc⟩

/-! ## Section 4 (Part B): `$071F` Global Invariance & `$92B0 / $92BF` Closure -/

theorem smbBootState_071F_le_8 : (smbBootState.ram.get! 0x71F).toNat ≤ 8 := by
  native_decide

def w071fIndexedSites : List UInt16 :=
  nonIrqShapePcs.filter fun pc => writesMemMn (staticMn pc) && mayHitIndexedTarget 0x071F pc

private def mayHitMirrorDirect (target pc : UInt16) : Bool :=
  match staticMode pc with
  | .abr | .abw =>
      let a := romWordAt (pc + 1)
      a < 0x2000 && (a &&& 0x7FF) == target
  | _ => false

private def mayHitMirrorIndexed (target pc : UInt16) : Bool :=
  match staticMode pc with
  | .axm | .axr | .axw | .aym | .ayr | .ayw =>
      (List.range 256).any fun i =>
        let a := romWordAt (pc + 1) + i.toUInt16
        a < 0x2000 && (a &&& 0x7FF) == target
  | _ => false

private def areaParserSuccs (u : UInt16) : List UInt16 :=
  let base := cfgSuccs u
  match dispatchSites.toList.find? fun p => p.1 == u with
  | some (site, len) =>
      (base.filter (· != 0x8E04)) ++ (List.range len).map (siteTarget site)
  | none => base

private def insertUnique16B (xs : List UInt16) (x : UInt16) : List UInt16 :=
  if xs.contains x then xs else xs ++ [x]

private def areaParserClosure : Option (List UInt16) :=
  let starts := (List.range 8).map (siteTarget 0x92C8)
  let init := starts.foldl insertUnique16B []
  let rec go (q vis : List UInt16) (fuel : Nat) : Option (List UInt16) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match q with
      | [] => some vis
      | u :: rest =>
        let nexts := (areaParserSuccs u).filter fun v => !vis.contains v
        go (rest ++ nexts) (vis ++ nexts) fuel
  go init init 4096

def checkAreaParser071F : Bool :=
  let directExact :=
    (nonIrqShapePcs.filter fun pc => writesMemMn (staticMn pc) && mayHitDirectTarget 0x071F pc) ==
      [0x92B7, 0x92BF]
  let mirrorDirectExact :=
    (nonIrqShapePcs.filter fun pc => writesMemMn (staticMn pc) && mayHitMirrorDirect 0x071F pc) ==
      [0x92B7, 0x92BF]
  let indexedLenOk := w071fIndexedSites.length == 31
  let indexedRangeOk := w071fIndexedSites.all fun pc =>
    0x06A1 ≤ (romWordAt (pc + 1)).toNat && (romWordAt (pc + 1)).toNat ≤ 0x06FC
  let mirrorIndexedExact :=
    (nonIrqShapePcs.filter fun pc => writesMemMn (staticMn pc) && mayHitMirrorIndexed 0x071F pc) ==
      w071fIndexedSites
  let closureOk :=
    match areaParserClosure with
    | none => false
    | some vis =>
      !vis.isEmpty &&
      !vis.contains 0x92B0 && !vis.contains 0x92B7 && !vis.contains 0x92BF &&
      vis.all fun u =>
        nonIrqShapePcs.contains u &&
        romByteAt u != 0x6C && romByteAt u != 0x40 &&
        (areaParserSuccs u).all fun v => vis.contains v
  directExact && mirrorDirectExact && indexedLenOk && indexedRangeOk &&
    mirrorIndexedExact && closureOk

theorem areaParser071FCert_true : checkAreaParser071F = true := by
  native_decide

private theorem areaParser071F_mirror_direct_exact :
    (nonIrqShapePcs.filter fun pc => writesMemMn (staticMn pc) && mayHitMirrorDirect 0x071F pc) =
      [0x92B7, 0x92BF] := by
  have h := areaParser071FCert_true
  dsimp only [checkAreaParser071F] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2

private theorem areaParser071F_mirror_indexed_exact :
    (nonIrqShapePcs.filter fun pc => writesMemMn (staticMn pc) && mayHitMirrorIndexed 0x071F pc) =
      w071fIndexedSites := by
  have h := areaParser071FCert_true
  dsimp only [checkAreaParser071F] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

private theorem romWords_partB_cert :
    (romWordAt 0x92B1 == 0x071F) && (romWordAt 0x92B8 == 0x071F) &&
    (romWordAt 0x92BD == 0x92C8) && (romWordAt 0x92C0 == 0x071F) := by
  native_decide

private theorem rom_partB_bytes :
    romByteAt 0x92B0 = 0xAC ∧ romWordAt 0x92B1 = 0x071F ∧
    romByteAt 0x92B3 = 0xD0 ∧ romByteAt 0x92B4 = 0x05 ∧
    romByteAt 0x92B5 = 0xA0 ∧ romByteAt 0x92B6 = 0x08 ∧
    romByteAt 0x92B7 = 0x8C ∧ romWordAt 0x92B8 = 0x071F ∧
    romByteAt 0x92BA = 0x88 ∧ romByteAt 0x92BB = 0x98 ∧
    romByteAt 0x92BC = 0x20 ∧ romWordAt 0x92BD = 0x92C8 ∧
    romByteAt 0x92BF = 0xCE ∧ romWordAt 0x92C0 = 0x071F := by
  have hs := romSlice_partB_cert
  have hw := romWords_partB_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact ⟨romByteAt_of_slice hs 0 (by decide), hw.1.1.1,
    romByteAt_of_slice hs 3 (by decide), romByteAt_of_slice hs 4 (by decide),
    romByteAt_of_slice hs 5 (by decide), romByteAt_of_slice hs 6 (by decide),
    romByteAt_of_slice hs 7 (by decide), hw.1.1.2,
    romByteAt_of_slice hs 10 (by decide), romByteAt_of_slice hs 11 (by decide),
    romByteAt_of_slice hs 12 (by decide), hw.1.2,
    romByteAt_of_slice hs 15 (by decide), hw.2⟩

theorem guard_92c8_exec_pos (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x92B0)
    (hsz : n.ram.size = 2048) (hy : (n.ram.get! 0x71F).toNat ≤ 8) :
    ∃ k, (k = 5 ∨ k = 7) ∧
      let m := Bounds.tickN k n
      m.pc = 0x92C8 ∧ m.a.toNat < 8 ∧
      1 ≤ (m.ram.get! 0x71F).toNat ∧ (m.ram.get! 0x71F).toNat ≤ 8 ∧
      m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨hb0, hw1, hb3, hb4, hb5, hb6, hb7, hw8, hba, hbb, hbc, hwd, _, _⟩ := rom_partB_bytes
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨h1_pc_e, _, _, h1_y, h1_p, _, h1_ram, h1_lc⟩ :=
    step_ldy_abr_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; exact hb0)
      (by rw [hpc, show (0x92B0 : UInt16) + 1 = 0x92B1 by decide, hw1]; decide)
  rw [hn1] at h1_pc_e h1_y h1_p h1_ram h1_lc
  have h1_pc : n1.pc = 0x92B3 := by rw [h1_pc_e, hpc]; decide
  have h1_w : (romWordAt (n.pc + 1) &&& 0x7FF).toNat = 0x71F := by
    rw [hpc, show (0x92B0 : UInt16) + 1 = 0x92B1 by decide, hw1]; decide
  rw [h1_w] at h1_y h1_p
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  have hop2 : opTable[(romByteAt n1.pc).toNat]! = (.BNE, .rel) := by rw [h1_pc, hb3]; exact opTable_0xD0
  obtain ⟨h2_pc_e, _, _, h2_y, _, _, h2_ram, h2_lc⟩ :=
    step_branch n1 h1_lc (by rw [h1_pc]; decide) (by rw [h1_pc]; decide)
      (by rw [h1_pc]; decide) .BNE rfl hop2
  rw [hn2] at h2_pc_e h2_y h2_ram h2_lc
  have h2_bc : BranchCond .BNE n1.p = !(n.ram.get! 0x71F == 0) := by
    dsimp only [BranchCond]
    rw [h1_p, setNZ_Z_test]
  by_cases hne0 : n.ram.get! 0x71F ≠ 0
  · have hpos0 : 1 ≤ (n.ram.get! 0x71F).toNat := by
      have : (n.ram.get! 0x71F).toNat ≠ 0 := fun hz => hne0 (UInt8.toNat.inj hz)
      omega
    have hbeqf : (n.ram.get! 0x71F == 0) = false := beq_false_of_ne hne0
    have h2_pc : n2.pc = 0x92BA := by
      rw [h2_bc, hbeqf, h1_pc, show romByteAt (0x92B3 + 1) = 0x05 from hb4] at h2_pc_e
      simp only [Bool.not_false, ↓reduceIte] at h2_pc_e
      exact h2_pc_e.trans (by decide)
    have h2_y' : n2.y = n.ram.get! 0x71F := h2_y.trans h1_y
    have h2_ram' : n2.ram = n.ram := h2_ram.trans h1_ram
    obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
    obtain ⟨h3_pc_e, _, _, h3_y_e, _, _, h3_ram, h3_lc⟩ :=
      step_dey n2 h2_lc (by rw [h2_pc]; decide) (by rw [h2_pc]; decide) (by rw [h2_pc]; exact hba)
    rw [hn3] at h3_pc_e h3_y_e h3_ram h3_lc
    have h3_pc : n3.pc = 0x92BB := by rw [h3_pc_e, h2_pc]; decide
    have h3_y : n3.y = n.ram.get! 0x71F - 1 := by rw [h3_y_e, h2_y']
    have h3_ram' : n3.ram = n.ram := h3_ram.trans h2_ram'
    obtain ⟨n4, hn4⟩ : ∃ n4, (cpuTick.run n3).2 = n4 := ⟨_, rfl⟩
    obtain ⟨h4_pc_e, h4_a_e, _, _, _, _, h4_ram, h4_lc⟩ :=
      step_tya n3 h3_lc (by rw [h3_pc]; decide) (by rw [h3_pc]; decide) (by rw [h3_pc]; exact hbb)
    rw [hn4] at h4_pc_e h4_a_e h4_ram h4_lc
    have h4_pc : n4.pc = 0x92BC := by rw [h4_pc_e, h3_pc]; decide
    have h4_a : n4.a = n.ram.get! 0x71F - 1 := h4_a_e.trans h3_y
    have h4_ram' : n4.ram = n.ram := h4_ram.trans h3_ram'
    obtain ⟨n5, hn5⟩ : ∃ n5, (cpuTick.run n4).2 = n5 := ⟨_, rfl⟩
    obtain ⟨h5_pc_e, h5_a_e, _, _, _, _, h5_ram_e, h5_sz, h5_lc⟩ :=
      step_jsr_abw n4 h4_lc (by rw [h4_pc]; decide) (by rw [h4_pc]; decide) (by rw [h4_pc]; decide)
        (by rw [h4_pc]; decide) (by rw [h4_pc]; decide) (by rw [h4_ram', hsz]) (by rw [h4_pc]; exact hbc)
    rw [hn5] at h5_pc_e h5_a_e h5_ram_e h5_sz h5_lc
    have h5_pc : n5.pc = 0x92C8 := by rw [h5_pc_e, h4_pc]; exact hwd
    have h5_a : n5.a.toNat < 8 := by
      rw [h5_a_e, h4_a]
      have h7 := u8_pred_le_7 (n.ram.get! 0x71F) hpos0 hy
      omega
    have h5_71f : n5.ram.get! 0x71F = n.ram.get! 0x71F := by
      obtain ⟨_, _, _, _, _, hst1_ne, _, hst1_lt⟩ := u8_stack_arith n4.s
      obtain ⟨_, _, _, _, _, hst2_ne, _, _⟩ := u8_stack_arith (n4.s - 1)
      have hsz_mid : (n4.ram.set! (stackAddr n4.s &&& 0x7FF).toNat ((n4.pc + 2) >>> 8).toUInt8).size = 2048 := by
        rw [ByteArray.size_set!, h4_ram', hsz]
      rw [h5_ram_e, ram_get!_set!_ne _ hsz_mid _ _ _ (by omega) hst2_ne,
          ram_get!_set!_ne _ (by rw [h4_ram', hsz]) _ _ _ (by omega) hst1_ne, h4_ram']
    have htk : tickN 5 n = n5 := by
      rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5, tickN_zero]
    refine ⟨5, Or.inl rfl, ?_⟩
    rw [htk]
    exact ⟨h5_pc, h5_a, by rw [h5_71f]; exact hpos0, by rw [h5_71f]; exact hy, h5_sz, h5_lc⟩
  · have hbeq0 : n.ram.get! 0x71F = 0 := Classical.not_not.mp hne0
    have hbeqt : (n.ram.get! 0x71F == 0) = true := beq_iff_eq.mpr hbeq0
    have h2_pc : n2.pc = 0x92B5 := by
      rw [h2_bc, hbeqt, h1_pc] at h2_pc_e
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2_pc_e
      exact h2_pc_e.trans (by decide)
    have h2_ram' : n2.ram = n.ram := h2_ram.trans h1_ram
    obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
    obtain ⟨h3_pc_e, _, _, h3_y_e, _, h3_ram, h3_lc⟩ :=
      step_ldy_imm n2 h2_lc (by rw [h2_pc]; decide) (by rw [h2_pc]; decide) (by rw [h2_pc]; exact hb5)
    rw [hn3] at h3_pc_e h3_y_e h3_ram h3_lc
    have h3_pc : n3.pc = 0x92B7 := by rw [h3_pc_e, h2_pc]; decide
    have h3_y : n3.y = 8 := by rw [h3_y_e, h2_pc]; exact hb6
    have h3_ram' : n3.ram = n.ram := h3_ram.trans h2_ram'
    obtain ⟨n4, hn4⟩ : ∃ n4, (cpuTick.run n3).2 = n4 := ⟨_, rfl⟩
    obtain ⟨h4_pc_e, _, _, h4_y_e, _, h4_ram_e, h4_lc⟩ :=
      step_sty_abw_ram n3 h3_lc (by rw [h3_pc]; decide) (by rw [h3_pc]; decide) (by rw [h3_pc]; decide)
        (by rw [h3_pc]; decide) (by rw [h3_pc]; exact hb7)
        (by rw [h3_pc, show (0x92B7 : UInt16) + 1 = 0x92B8 by decide, hw8]; decide)
    rw [hn4] at h4_pc_e h4_y_e h4_ram_e h4_lc
    have h4_pc : n4.pc = 0x92BA := by rw [h4_pc_e, h3_pc]; decide
    have h4_y : n4.y = 8 := h4_y_e.trans h3_y
    have h4_ram_sz : n4.ram.size = 2048 := by rw [h4_ram_e, ByteArray.size_set!, h3_ram', hsz]
    have h4_w : (romWordAt (n3.pc + 1) &&& 0x7FF).toNat = 0x71F := by
      rw [h3_pc, show (0x92B7 : UInt16) + 1 = 0x92B8 by decide, hw8]; decide
    rw [h4_w] at h4_ram_e
    have h4_71f : n4.ram.get! 0x71F = 8 := by
      rw [h4_ram_e, ram_get!_set!_eq _ (by rw [h3_ram', hsz]) _ _ (by omega), h3_y]
    obtain ⟨n5, hn5⟩ : ∃ n5, (cpuTick.run n4).2 = n5 := ⟨_, rfl⟩
    obtain ⟨h5_pc_e, _, _, h5_y_e, _, _, h5_ram_e, h5_lc⟩ :=
      step_dey n4 h4_lc (by rw [h4_pc]; decide) (by rw [h4_pc]; decide) (by rw [h4_pc]; exact hba)
    rw [hn5] at h5_pc_e h5_y_e h5_ram_e h5_lc
    have h5_pc : n5.pc = 0x92BB := by rw [h5_pc_e, h4_pc]; decide
    have h5_y : n5.y = 7 := by rw [h5_y_e, h4_y]; decide
    have h5_ram' : n5.ram = n4.ram := h5_ram_e
    obtain ⟨n6, hn6⟩ : ∃ n6, (cpuTick.run n5).2 = n6 := ⟨_, rfl⟩
    obtain ⟨h6_pc_e, h6_a_e, _, _, _, _, h6_ram_e, h6_lc⟩ :=
      step_tya n5 h5_lc (by rw [h5_pc]; decide) (by rw [h5_pc]; decide) (by rw [h5_pc]; exact hbb)
    rw [hn6] at h6_pc_e h6_a_e h6_ram_e h6_lc
    have h6_pc : n6.pc = 0x92BC := by rw [h6_pc_e, h5_pc]; decide
    have h6_a : n6.a = 7 := h6_a_e.trans h5_y
    have h6_ram' : n6.ram = n4.ram := h6_ram_e.trans h5_ram'
    obtain ⟨n7, hn7⟩ : ∃ n7, (cpuTick.run n6).2 = n7 := ⟨_, rfl⟩
    obtain ⟨h7_pc_e, h7_a_e, _, _, _, _, h7_ram_e, h7_sz, h7_lc⟩ :=
      step_jsr_abw n6 h6_lc (by rw [h6_pc]; decide) (by rw [h6_pc]; decide) (by rw [h6_pc]; decide)
        (by rw [h6_pc]; decide) (by rw [h6_pc]; decide) (by rw [h6_ram', h4_ram_sz]) (by rw [h6_pc]; exact hbc)
    rw [hn7] at h7_pc_e h7_a_e h7_ram_e h7_sz h7_lc
    have h7_pc : n7.pc = 0x92C8 := by rw [h7_pc_e, h6_pc]; exact hwd
    have h7_a : n7.a.toNat < 8 := by rw [h7_a_e, h6_a]; decide
    have h7_71f : n7.ram.get! 0x71F = 8 := by
      obtain ⟨_, _, _, _, _, hst1_ne, _, _⟩ := u8_stack_arith n6.s
      obtain ⟨_, _, _, _, _, hst2_ne, _, _⟩ := u8_stack_arith (n6.s - 1)
      have hsz_mid : (n6.ram.set! (stackAddr n6.s &&& 0x7FF).toNat ((n6.pc + 2) >>> 8).toUInt8).size = 2048 := by
        rw [ByteArray.size_set!, h6_ram', h4_ram_sz]
      rw [h7_ram_e, ram_get!_set!_ne _ hsz_mid _ _ _ (by omega) hst2_ne,
          ram_get!_set!_ne _ (by rw [h6_ram', h4_ram_sz]) _ _ _ (by omega) hst1_ne,
          h6_ram', h4_71f]
    have htk : tickN 7 n = n7 := by
      rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5,
          tickN_succ, hn6, tickN_succ, hn7, tickN_zero]
    refine ⟨7, Or.inr rfl, ?_⟩
    rw [htk]
    exact ⟨h7_pc, h7_a, by rw [h7_71f]; decide, by rw [h7_71f]; decide, h7_sz, h7_lc⟩

theorem step_92bf_dec_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x92BF)
    (hsz : n.ram.size = 2048)
    (hpos : 1 ≤ (n.ram.get! 0x71F).toNat ∧ (n.ram.get! 0x71F).toNat ≤ 8) :
    let m := (NesMario.cpuTick.run n).2
    m.pc = 0x92C2 ∧ (m.ram.get! 0x71F).toNat ≤ 7 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbf, hw0⟩ := rom_partB_bytes
  obtain ⟨h1_pc_e, h1_ram, h1_lc⟩ :=
    step_dec_abr_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) hsz (by rw [hpc]; exact hbf)
      (by rw [hpc, show (0x92BF : UInt16) + 1 = 0x92C0 by decide, hw0]; decide)
  have hw' : (romWordAt (n.pc + 1) &&& 0x7FF).toNat = 0x71F := by
    rw [hpc, show (0x92BF : UInt16) + 1 = 0x92C0 by decide, hw0]; decide
  rw [hw'] at h1_ram
  refine ⟨by rw [h1_pc_e, hpc]; decide, ?_, ?_, h1_lc⟩
  · rw [h1_ram, ram_get!_set!_eq _ hsz _ _ (by omega)]
    exact u8_pred_le_7 _ hpos.1 hpos.2
  · rw [h1_ram, ByteArray.size_set!, hsz]

private theorem cpuTick_step_eq' (n : Nes) (hf : n.frozen = false) :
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

private def Pres071F {α : Type} (m : M α) : Prop :=
  ∀ s : Nes, s.ram.size = 2048 → (m.run s).2.ram.size = 2048 ∧ (m.run s).2.ram.get! 0x71F = s.ram.get! 0x71F

private theorem pres071F_of_ram_eq {α} {m : M α} (h : ∀ s : Nes, (m.run s).2.ram = s.ram) : Pres071F m :=
  fun s hsz => ⟨by rw [h, hsz], by rw [h]⟩

private theorem pres071F_get : Pres071F (get : M Nes) := pres071F_of_ram_eq fun _ => rfl
private theorem pres071F_pure {α} (a : α) : Pres071F (pure a : M α) := pres071F_of_ram_eq fun _ => rfl
private theorem pres071F_rd (a : UInt16) : Pres071F (rd a) := pres071F_of_ram_eq fun s => rd_run_ram s a
private theorem pres071F_modP (f : UInt8 → UInt8) : Pres071F (modP f) := pres071F_of_ram_eq fun _ => rfl
private theorem pres071F_fault (msg : String) : Pres071F (fault msg) := pres071F_of_ram_eq fun _ => rfl
private theorem pres071F_bind {α β} {m1 : M α} {m2 : α → M β} (h1 : Pres071F m1) (h2 : ∀ a, Pres071F (m2 a)) :
    Pres071F (m1 >>= m2) := fun s hsz => by
  rw [StateT.run_bind]
  have p1 := h1 s hsz
  have p2 := h2 (m1.run s).1 (m1.run s).2 p1.1
  exact ⟨p2.1, p2.2.trans p1.2⟩

private theorem pres071F_rawWrite (s : Nes) (hsz : s.ram.size = 2048) (a : UInt16) (v : UInt8)
    (ha : a < 0x2000 → (a &&& 0x7FF).toNat ≠ 0x71F) :
    (rawWrite s a v).ram.size = 2048 ∧ (rawWrite s a v).ram.get! 0x71F = s.ram.get! 0x71F := by
  rw [rawWrite_ram]
  split
  · next hlt => exact ⟨by rw [ByteArray.size_set!, hsz], ram_get!_set!_ne s.ram hsz _ 0x71F v (by omega) (ha hlt)⟩
  · exact ⟨hsz, rfl⟩

private theorem pres071F_push (v : UInt8) : Pres071F (push v) := fun s hsz => by
  have hpush : ((push v).run s).2.ram = (rawWrite { s with s := s.s - 1 } (0x100 ||| s.s.toUInt16) v).ram := rfl
  rw [hpush]
  exact pres071F_rawWrite { s with s := s.s - 1 } hsz _ v (fun _ => (u8_stack_arith s.s).2.2.2.2.2.1)

private theorem pres071F_interrupt : Pres071F interrupt := by
  dsimp [interrupt]
  refine pres071F_bind pres071F_get fun _ => pres071F_bind (pres071F_rd _) fun _ => pres071F_bind pres071F_get fun _ => ?_
  refine pres071F_bind (pres071F_rd _) fun _ => pres071F_bind pres071F_get fun _ => pres071F_bind (pres071F_push _) fun _ => ?_
  refine pres071F_bind (pres071F_push _) fun _ => pres071F_bind pres071F_get fun _ => ?_
  split
  · refine pres071F_bind (pres071F_of_ram_eq fun _ => rfl) fun _ => pres071F_bind pres071F_get fun _ => ?_
    refine pres071F_bind (pres071F_push _) fun _ => pres071F_bind (pres071F_modP _) fun _ => pres071F_bind (pres071F_rd _) fun _ => ?_
    exact pres071F_bind (pres071F_rd _) fun _ => pres071F_of_ram_eq fun _ => rfl
  · refine pres071F_bind (pres071F_fault _) fun _ => pres071F_bind (pres071F_of_ram_eq fun _ => rfl) fun _ => pres071F_bind pres071F_get fun _ => ?_
    refine pres071F_bind (pres071F_push _) fun _ => pres071F_bind (pres071F_modP _) fun _ => pres071F_bind (pres071F_rd _) fun _ => ?_
    exact pres071F_bind (pres071F_rd _) fun _ => pres071F_of_ram_eq fun _ => rfl

private theorem pres071F_brk : Pres071F (exec .BRK) := by
  dsimp [exec]
  refine pres071F_bind pres071F_get fun _ => pres071F_bind (pres071F_of_ram_eq fun _ => rfl) fun _ => pres071F_bind pres071F_get fun _ => ?_
  refine pres071F_bind (pres071F_push _) fun _ => pres071F_bind (pres071F_push _) fun _ => pres071F_bind pres071F_get fun _ => ?_
  refine pres071F_bind (pres071F_of_ram_eq fun _ => rfl) fun _ => pres071F_bind pres071F_get fun _ => ?_
  refine pres071F_bind (pres071F_push _) fun _ => pres071F_bind (pres071F_modP _) fun _ => pres071F_bind (pres071F_rd _) fun _ => ?_
  exact pres071F_bind (pres071F_rd _) fun _ => pres071F_of_ram_eq fun _ => rfl

private theorem pres071F_jsr : Pres071F (exec .JSR) := fun s hsz => by
  have hjsr : exec .JSR = (do
      let _ ← rd (← get).pc
      let pc := (← get).pc - 1
      push (pc >>> 8).toUInt8; push pc.toUInt8
      modify fun n => { n with pc := n.ta }) := rfl
  simp only [hjsr, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId, pureId]
  obtain ⟨m1, hm1⟩ : ∃ m1, (rd s.pc).run s = m1 := ⟨_, rfl⟩
  have hm1_sz : m1.2.ram.size = 2048 := by rw [← hm1, rd_run]; exact (busRead_ram s s.pc).symm ▸ hsz
  have hm1_get : m1.2.ram.get! 0x71F = s.ram.get! 0x71F := by rw [← hm1, rd_run]; exact congrArg (·.get! 0x71F) (busRead_ram s s.pc)
  rw [hm1]
  have p2 := pres071F_push ((m1.2.pc - 1) >>> 8).toUInt8 m1.2 hm1_sz
  have p3 := pres071F_push (m1.2.pc - 1).toUInt8 ((push ((m1.2.pc - 1) >>> 8).toUInt8).run m1.2).2 p2.1
  exact ⟨p3.1, p3.2.trans (p2.2.trans hm1_get)⟩

private theorem pres071F_pha : Pres071F (exec .PHA) := fun s hsz => by
  have hpha : exec .PHA = (do push (← get).a) := rfl
  rw [hpha, StateT.run_bind, bindId, StateT.run_get, pureId]
  exact pres071F_push s.a s hsz

private theorem pres071F_php : Pres071F (exec .PHP) := fun s hsz => by
  have hphp : exec .PHP = (do push ((← get).p ||| Flag.B ||| Flag.U)) := rfl
  rw [hphp, StateT.run_bind, bindId, StateT.run_get, pureId]
  exact pres071F_push (s.p ||| Flag.B ||| Flag.U) s hsz

private theorem pres071F_ite {α} {c : Bool} {m1 m2 : M α}
    (h1 : Pres071F m1) (h2 : Pres071F m2) : Pres071F (if c then m1 else m2) := fun s hsz => by
  split
  · exact h1 s hsz
  · exact h2 s hsz

private theorem pres071F_getTa : Pres071F getTa := pres071F_of_ram_eq fun _ => rfl

private theorem pres071F_pla : Pres071F (exec .PLA) := by
  have hpla : exec .PLA = (do let s ← pullS; let _ ← rd (← get).pc; setA (← rd s)) := rfl
  rw [hpla]
  exact pres071F_bind (pres071F_of_ram_eq fun _ => rfl) fun s =>
    pres071F_bind pres071F_get fun st =>
      pres071F_bind (pres071F_rd st.pc) fun _ =>
        pres071F_bind (pres071F_rd s) fun _ => pres071F_of_ram_eq fun _ => rfl

private theorem pres071F_plp : Pres071F (exec .PLP) := by
  have hplp : exec .PLP = (do let s ← pullS; let _ ← rd (← get).pc; let p ← rd s; modP fun _ => p &&& 0xCF) := rfl
  rw [hplp]
  exact pres071F_bind (pres071F_of_ram_eq fun _ => rfl) fun s =>
    pres071F_bind pres071F_get fun st =>
      pres071F_bind (pres071F_rd st.pc) fun _ =>
        pres071F_bind (pres071F_rd s) fun p => pres071F_modP (fun _ => p &&& 0xCF)

private theorem pres071F_jmp : Pres071F (exec .JMP) := pres071F_of_ram_eq fun _ => rfl

private theorem pres071F_branch (mn : Mn) (h : BranchMn mn = true) : Pres071F (exec mn) := by
  have hbr : ∀ c : Bool, Pres071F (branch c) := fun c => by
    unfold branch
    exact pres071F_ite
      (pres071F_bind pres071F_get fun st =>
        pres071F_bind (pres071F_rd st.pc) fun _ =>
          pres071F_bind pres071F_getTa fun _ =>
            pres071F_ite
              (pres071F_bind (pres071F_rd st.pc) fun _ => pres071F_of_ram_eq fun _ => rfl)
              (pres071F_of_ram_eq fun _ => rfl))
      (pres071F_pure ())
  cases mn <;> simp only [BranchMn] at h <;> try exact absurd h (by decide)
  all_goals
    dsimp only [exec]
    exact pres071F_bind pres071F_get fun _ =>
      pres071F_bind (pres071F_of_ram_eq fun _ => rfl) fun _ => hbr _

private theorem pres071F_rmw (mn : Mn) (h : RouteRmwMn mn = true) (s : Nes) (hsz : s.ram.size = 2048)
    (ha : s.ta < 0x2000 → (s.ta &&& 0x7FF).toNat ≠ 0x71F) :
    ((exec mn).run s).2.ram.size = 2048 ∧ ((exec mn).run s).2.ram.get! 0x71F = s.ram.get! 0x71F := by
  have hrmw_get : ∀ f : UInt8 → Bool → UInt8 × Option Bool,
      ((do let _ := (← get).rm; rmw f : M Unit).run s).2.ram.size = 2048 ∧
      ((do let _ := (← get).rm; rmw f : M Unit).run s).2.ram.get! 0x71F = s.ram.get! 0x71F := fun f => by
    have hbind : ((do let _ := (← get).rm; rmw f : M Unit).run s).2 = ((rmw f).run s).2 := by
      rw [StateT.run_bind, StateT.run_get, bindId, pureId]
    rw [hbind, Bounds.rmw_ram_eq f s hsz]
    split
    · next hlt => exact ⟨by rw [ByteArray.size_set!, hsz], ram_get!_set!_ne s.ram hsz _ 0x71F _ (by omega) (ha hlt)⟩
    · exact ⟨hsz, rfl⟩
  cases mn <;> simp only [RouteRmwMn] at h <;> try exact absurd h (by decide)
  case ASL => exact hrmw_get fun m c => let (r, c) := aslF m c; (r, some c)
  case LSR => exact hrmw_get fun m c => let (r, c) := lsrF m c; (r, some c)
  case ROL => exact hrmw_get fun m c => let (r, c) := rolF m c; (r, some c)
  case ROR => exact hrmw_get fun m c => let (r, c) := rorF m c; (r, some c)
  case INC => exact hrmw_get fun m _ => (m + 1, none)
  case DEC => exact hrmw_get fun m _ => (m - 1, none)

private theorem official_mn_partition' (mn : Mn) (hoff : OfficialMn mn = true) :
    RoutePureMn mn = true ∨ RouteStoreMn mn = true ∨ RouteRmwMn mn = true ∨ BranchMn mn = true ∨
    mn = .PHA ∨ mn = .PHP ∨ mn = .PLA ∨ mn = .PLP ∨
    mn = .JMP ∨ mn = .JSR ∨ mn = .RTS ∨ mn = .RTI ∨ mn = .BRK := by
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

private theorem official_write_mode_cert :
    ((List.range 256).all fun i =>
      let (mn, md) := opTable[i]!
      !(OfficialMn mn && writesMemMn mn) ||
        ([Mode.zpw, .zpr, .zxw, .zxr, .zyw, .abw, .abr, .axw, .axm, .ayw, .aym, .ixw, .iyw].contains md)) = true := by
  native_decide

private theorem writesMem_of_store_or_rmw (mn : Mn) (hoff : OfficialMn mn = true)
    (hsr : RouteStoreMn mn = true ∨ RouteRmwMn mn = true) : writesMemMn mn = true := by
  cases mn <;> simp only [OfficialMn, RouteStoreMn, RouteRmwMn, writesMemMn] at hoff hsr ⊢ <;>
    first | rfl | exact absurd hsr (by decide) | exact absurd hoff (by decide)

private theorem official_write_mode_cases (n : Nes) (h : StackInv n) (hw : writesMemMn (staticMn n.pc) = true) :
    let md := staticMode n.pc
    md = .zpw ∨ md = .zpr ∨ md = .zxw ∨ md = .zxr ∨ md = .zyw ∨
    md = .abw ∨ md = .abr ∨ md = .axw ∨ md = .axm ∨ md = .ayw ∨ md = .aym ∨
    md = .ixw ∨ md = .iyw := by
  have hpc := stackInv_pc_rom n h
  have hopc : (fetch.run n).1 = romByteAt n.pc := fetch_eq_romByteAt n hpc h.1
  have hoff : OfficialMn (staticMn n.pc) = true := by
    dsimp only [staticMn]; rw [← hopc]; exact stackInv_official n h
  have hc := List.all_eq_true.mp official_write_mode_cert (romByteAt n.pc).toNat
    (List.mem_range.mpr (romByteAt n.pc).toBitVec.isLt)
  change (!(OfficialMn (staticMn n.pc) && writesMemMn (staticMn n.pc)) ||
    ([Mode.zpw, .zpr, .zxw, .zxr, .zyw, .abw, .abr, .axw, .axm, .ayw, .aym, .ixw, .iyw].contains (staticMode n.pc))) = true at hc
  rw [hoff, hw] at hc
  cases hm : staticMode n.pc <;> simp only [hm] at hc <;> first | exact absurd hc (by decide) | simp

private theorem stackInv_pc_mem_nonIrq (n : Nes) (h : StackInv n) : n.pc ∈ nonIrqShapePcs := by
  rcases h.2.2.2.2.2 with ⟨k, d, _, _, ⟨hsh, hk2, _⟩, _, _⟩
  exact List.mem_filterMap.mpr ⟨(n.pc, k, d), shapeAt_mem_shapeTable hsh, by simp [hk2]⟩

private theorem u8_ta_ne_071F (x : UInt8) : (x.toUInt16 &&& 0x7FF).toNat ≠ 0x71F := by
  rw [u8_toUInt16_and_7FF]; have := x.toNat_lt; omega

theorem cpuTick_preserves_071F_outside (n : Nes) (h : StackInv n)
    (hne1 : n.pc ≠ 0x92B7) (hne2 : n.pc ≠ 0x92BF)
    (hidx : n.pc ∈ w071fIndexedSites ∨ n.pc ∈ highStackIywSites →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → (ta &&& 0x7FF).toNat ≠ 0x71F) :
    (NesMario.cpuTick.run n).snd.ram.get! 0x71F = n.ram.get! 0x71F := by
  have hf : n.frozen = false := h.2.2.1
  have hsz : n.ram.size = 2048 := h.2.1
  have hprg : n.prg = smbPrg := h.1
  have hpc : n.pc ≥ 0x8000 := stackInv_pc_rom n h
  have hend : n.pc.toNat + (modeLength (staticMode n.pc)).toNat < 65536 := stackInv_pc_end_lt n h
  have hmem_ni : n.pc ∈ nonIrqShapePcs := stackInv_pc_mem_nonIrq n h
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
  have hta_safe : writesMemMn (staticMn n.pc) = true →
      s1.ta < 0x2000 → (s1.ta &&& 0x7FF).toNat ≠ 0x71F := fun hw hlt => by
    have hs1_ta : s1.ta = ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta := by rw [← hs1, hmd_st]
    have hdirect : ∀ (hm : staticMode n.pc = .abw ∨ staticMode n.pc = .abr),
        s1.ta = romWordAt (n.pc + 1) → (s1.ta &&& 0x7FF).toNat ≠ 0x71F := fun hm hta_w heq => by
      have heq16 : s1.ta &&& 0x7FF = (0x071F : UInt16) :=
        UInt16.toNat.inj (heq.trans (rfl : (0x71F : Nat) = (0x071F : UInt16).toNat))
      have hhit : mayHitMirrorDirect 0x071F n.pc = true := by
        dsimp only [mayHitMirrorDirect]
        rcases hm with hmd1 | hmd1 <;> rw [hmd1, ← hta_w] <;>
          simp [hlt, heq16]
      have hmem : n.pc ∈ [0x92B7, 0x92BF] := by
        rw [← areaParser071F_mirror_direct_exact]
        exact List.mem_filter.mpr ⟨hmem_ni, by simp [hw, hhit]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact hmem.elim hne1 hne2
    have hindexed : ∀ (hm : staticMode n.pc = .axw ∨ staticMode n.pc = .axm ∨
        staticMode n.pc = .ayw ∨ staticMode n.pc = .aym) (idx : UInt8),
        s1.ta = romWordAt (n.pc + 1) + idx.toUInt16 → (s1.ta &&& 0x7FF).toNat ≠ 0x71F := fun hm idx hta_w => by
      by_cases hmem : n.pc ∈ w071fIndexedSites
      · rw [hs1_ta]; exact hidx (Or.inl hmem) (by rw [← hs1_ta]; exact hlt)
      · intro heq
        have heq16 : s1.ta &&& 0x7FF = (0x071F : UInt16) :=
          UInt16.toNat.inj (heq.trans (rfl : (0x71F : Nat) = (0x071F : UInt16).toNat))
        have hu16 : idx.toNat.toUInt16 = idx.toUInt16 := by
          apply UInt16.toNat.inj; rw [UInt8.toNat_toUInt16]
          exact Nat.mod_eq_of_lt (by have := idx.toNat_lt; omega)
        have hhit : mayHitMirrorIndexed 0x071F n.pc = true := by
          dsimp only [mayHitMirrorIndexed]
          rcases hm with hmd1 | hmd1 | hmd1 | hmd1 <;> rw [hmd1] <;>
            exact List.any_eq_true.mpr ⟨idx.toNat, List.mem_range.mpr idx.toNat_lt, by
              simp [hu16, ← hta_w, hlt, heq16]⟩
        apply hmem
        rw [← areaParser071F_mirror_indexed_exact]
        exact List.mem_filter.mpr ⟨hmem_ni, by simp [hw, hhit]⟩
    have hindirect : staticMode n.pc = .ixw ∨ staticMode n.pc = .iyw →
        (s1.ta &&& 0x7FF).toNat ≠ 0x71F := fun hm => by
      have hind : isIndirectWrite n.pc = true := by
        dsimp only [isIndirectWrite]
        rcases hm with hmd1 | hmd1 <;> rw [hw, hmd1] <;> rfl
      have hmem : n.pc ∈ highStackIywSites := by
        rw [← highStack_iyw_exact]
        exact List.mem_filter.mpr ⟨hmem_ni, hind⟩
      rw [hs1_ta]; exact hidx (Or.inr hmem) (by rw [← hs1_ta]; exact hlt)
    rcases official_write_mode_cases n h hw with
      hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
    · rw [hs1_ta, hm, postFetch_addr_zpw_ta n hprg hpc (by simpa [hm] using hend)]; exact u8_ta_ne_071F _
    · rw [hs1_ta, hm, postFetch_addr_zpr_ta n hprg hpc (by simpa [hm] using hend)]; exact u8_ta_ne_071F _
    · rw [hs1_ta, hm, postFetch_addr_zxw_ta n hprg hpc (by simpa [hm] using hend)]; exact u8_ta_ne_071F _
    · rw [hs1_ta, hm, postFetch_addr_zxr_ta n hprg hpc (by simpa [hm] using hend)]; exact u8_ta_ne_071F _
    · rw [hs1_ta, hm, postFetch_addr_zyw_ta n hprg hpc (by simpa [hm] using hend)]; exact u8_ta_ne_071F _
    · exact hdirect (Or.inl hm) (by rw [hs1_ta, hm, postFetch_addr_abw_ta n hprg hpc (by simpa [hm] using hend)])
    · exact hdirect (Or.inr hm) (by rw [hs1_ta, hm, postFetch_addr_abr_ta n hprg hpc (by simpa [hm] using hend)])
    · exact hindexed (Or.inl hm) n.x
        (by rw [hs1_ta, hm, postFetch_addr_absX_ta n .axw (Or.inl rfl) hprg hpc (by simpa [hm] using hend)])
    · exact hindexed (Or.inr (Or.inl hm)) n.x
        (by rw [hs1_ta, hm, postFetch_addr_absX_ta n .axm (Or.inr (Or.inr rfl)) hprg hpc (by simpa [hm] using hend)])
    · exact hindexed (Or.inr (Or.inr (Or.inl hm))) n.y
        (by rw [hs1_ta, hm, postFetch_addr_absY_ta n .ayw (Or.inl rfl) hprg hpc (by simpa [hm] using hend)])
    · exact hindexed (Or.inr (Or.inr (Or.inr hm))) n.y
        (by rw [hs1_ta, hm, postFetch_addr_absY_ta n .aym (Or.inr (Or.inr rfl)) hprg hpc (by simpa [hm] using hend)])
    · exact hindirect (Or.inl hm)
    · exact hindirect (Or.inr hm)
  have hs2_ok : s2.ram.size = 2048 ∧ s2.ram.get! 0x71F = n.ram.get! 0x71F := by
    rw [← hs2]
    rcases official_mn_partition' mn hoff with
      h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
    · have heq := exec_ram_of_routePure mn h1 s1
      exact ⟨by rw [heq, hs1_sz], by rw [heq, hs1_ram]⟩
    · have hw : writesMemMn (staticMn n.pc) = true := by
        rw [← hmn_st]; exact writesMem_of_store_or_rmw mn hoff (Or.inl h2)
      rw [exec_ram_store_of_routeStore s1 mn h2]
      have pr := pres071F_rawWrite s1 hs1_sz s1.ta (storeRouteValue mn s1) (hta_safe hw)
      exact ⟨pr.1, pr.2.trans (by rw [hs1_ram])⟩
    · have hw : writesMemMn (staticMn n.pc) = true := by
        rw [← hmn_st]; exact writesMem_of_store_or_rmw mn hoff (Or.inr h3)
      have pr := pres071F_rmw mn h3 s1 hs1_sz (hta_safe hw)
      exact ⟨pr.1, pr.2.trans (by rw [hs1_ram])⟩
    · have pr := pres071F_branch mn h4 s1 hs1_sz
      exact ⟨pr.1, pr.2.trans (by rw [hs1_ram])⟩
    · rw [h5]; have pr := pres071F_pha s1 hs1_sz; exact ⟨pr.1, pr.2.trans (by rw [hs1_ram])⟩
    · rw [h6]; have pr := pres071F_php s1 hs1_sz; exact ⟨pr.1, pr.2.trans (by rw [hs1_ram])⟩
    · rw [h7]; have pr := pres071F_pla s1 hs1_sz; exact ⟨pr.1, pr.2.trans (by rw [hs1_ram])⟩
    · rw [h8]; have pr := pres071F_plp s1 hs1_sz; exact ⟨pr.1, pr.2.trans (by rw [hs1_ram])⟩
    · rw [h9]; have pr := pres071F_jmp s1 hs1_sz; exact ⟨pr.1, pr.2.trans (by rw [hs1_ram])⟩
    · rw [h10]; have pr := pres071F_jsr s1 hs1_sz; exact ⟨pr.1, pr.2.trans (by rw [hs1_ram])⟩
    · rw [h11]; have heq := exec_ram_RTS s1; exact ⟨by rw [heq, hs1_sz], by rw [heq, hs1_ram]⟩
    · rw [h12]; have heq := exec_ram_RTI s1; exact ⟨by rw [heq, hs1_sz], by rw [heq, hs1_ram]⟩
    · rw [h13]; have pr := pres071F_brk s1 hs1_sz; exact ⟨pr.1, pr.2.trans (by rw [hs1_ram])⟩
  have hp : opTable[(fetch.run n).1.toNat]! = (mn, md) := Prod.ext hmn hmd
  rw [cpuTick_step_eq' n hf]
  dsimp only
  rw [hp, hs1, hs2]
  split
  · exact (pres071F_interrupt s2 hs2_ok.1).2.trans hs2_ok.2
  · exact hs2_ok.2

/-! ## Section 5 (Part C): Enemy & Level Entry Guards -/

private theorem romWords_partC_cert :
    (romWordAt 0xC7A3 == 0x06CB) &&
    (romWordAt 0xC27C == 0x03D8) &&
    (romWordAt 0x9741 == 0x0733) &&
    (romWordAt 0x9C9F == 0x0743) &&
    (romWordAt 0x9CA4 == 0x0733) := by
  native_decide

private theorem romWords_partC :
    romWordAt 0xC7A3 = 0x06CB ∧ romWordAt 0xC27C = 0x03D8 ∧
    romWordAt 0x9741 = 0x0733 ∧ romWordAt 0x9C9F = 0x0743 ∧
    romWordAt 0x9CA4 = 0x0733 := by
  have h := romWords_partC_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem romSlices_partC1 :
    romSliceEq 0xC7A0 [0xB5, 0x16, 0x8D, 0xCB, 0x06, 0x38, 0xE9, 0x12] = true ∧
    romSliceEq 0xC882 [0xA6, 0x08, 0xA9, 0x00, 0xB4, 0x16, 0xC0, 0x15, 0x90, 0x03, 0x98, 0xE9, 0x14] = true ∧
    romSliceEq 0xC905 [0xB5, 0x16] = true ∧
    romSliceEq 0xC998 [0xA9, 0x00, 0x95, 0x0F, 0x95, 0x16] = true ∧
    romSliceEq 0xD9B7 [0x29, 0x01, 0x95, 0x16] = true ∧
    romSliceEq 0xE02B [0x29, 0x01, 0x95, 0x16] = true := by
  have h := romSlice_partC1_cert
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem romSlices_partC2 :
    romSliceEq 0xC982 [0xB5, 0x16, 0x38, 0xE9, 0x24] = true ∧
    romSliceEq 0xC26C [0xB5, 0x16, 0xC9, 0x15, 0xB0, 0x0D, 0xA8, 0xB5, 0xCF, 0x69, 0x08, 0x95, 0xCF,
                       0xA9, 0x01, 0x9D, 0xD8, 0x03, 0x98] = true ∧
    romSliceEq 0x9740 [0xAD, 0x33, 0x07] = true ∧
    romSliceEq 0x9C94 [0x29, 0xC0, 0x18, 0x2A, 0x2A, 0x2A, 0xC9, 0x03, 0xD0, 0x05, 0x8D, 0x43, 0x07,
                       0xA9, 0x00, 0x8D, 0x33, 0x07] = true ∧
    romSliceEq 0x965F [0xA5, 0x00, 0x18, 0x65, 0x07] = true := by
  have h := romSlice_partC2_cert
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem cpy15_ge_cert :
    ((List.range 256).all fun i =>
      let u := i.toUInt8
      decide (u ≥ (0x15 : UInt8)) == decide (21 ≤ u.toNat)) = true := by
  native_decide

private theorem cmp15_iff_ge21 (u : UInt8) :
    decide (u ≥ (0x15 : UInt8)) = decide (21 ≤ u.toNat) := by
  have h := List.all_eq_true.mp cpy15_ge_cert u.toNat (List.mem_range.mpr u.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  exact beq_iff_eq.mp h

private theorem romByteAt_slice_eq {base addr : UInt16} {bytes : List UInt8} {val : UInt8}
    (i : Nat) (h : romSliceEq base bytes = true) (hi : i < bytes.length)
    (heq : base + i.toUInt16 = addr) (hv : bytes[i]! = val) :
    romByteAt addr = val := by
  rw [← heq, ← hv]; exact romByteAt_of_slice h i hi

theorem guard_c7a0_to_c7a8_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xC7A0)
    (hsz : n.ram.size = 2048)
    (hv : 0x12 ≤ (n.ram.get! (0x16 + n.x).toNat).toNat ∧
          (n.ram.get! (0x16 + n.x).toNat).toNat ≤ 0x17) :
    let m := Bounds.tickN 4 n
    m.pc = 0xC7A8 ∧ m.a.toNat < 6 ∧ m.x = n.x ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨hs, _⟩ := romSlices_partC1
  obtain ⟨hw, _⟩ := romWords_partC
  have hb0 : romByteAt 0xC7A0 = 0xB5 := romByteAt_slice_eq 0 hs (by decide) (by decide) rfl
  have hb1 : romByteAt 0xC7A1 = 0x16 := romByteAt_slice_eq 1 hs (by decide) (by decide) rfl
  have hb2 : romByteAt 0xC7A2 = 0x8D := romByteAt_slice_eq 2 hs (by decide) (by decide) rfl
  have hb5 : romByteAt 0xC7A5 = 0x38 := romByteAt_slice_eq 5 hs (by decide) (by decide) rfl
  have hb6 : romByteAt 0xC7A6 = 0xE9 := romByteAt_slice_eq 6 hs (by decide) (by decide) rfl
  have hb7 : romByteAt 0xC7A7 = 0x12 := romByteAt_slice_eq 7 hs (by decide) (by decide) rfl
  let v := n.ram.get! (0x16 + n.x).toNat
  obtain ⟨m1, hm1⟩ : ∃ m1, (cpuTick.run n).2 = m1 := ⟨_, rfl⟩
  obtain ⟨h1_pc_e, h1_a_e, h1_x, _, _, _, h1_ram, h1_lc⟩ :=
    step_lda_zxr n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact hb0)
  rw [hm1] at h1_pc_e h1_a_e h1_x h1_ram h1_lc
  have h1_pc : m1.pc = 0xC7A2 := by rw [h1_pc_e, hpc]; decide
  have h1_a : m1.a = v := by
    rw [hpc, show (0xC7A0 : UInt16) + 1 = 0xC7A1 by decide, hb1] at h1_a_e
    exact h1_a_e
  obtain ⟨m2, hm2⟩ : ∃ m2, (cpuTick.run m1).2 = m2 := ⟨_, rfl⟩
  have hw2 : romWordAt (m1.pc + 1) = 0x06CB := by rw [h1_pc]; exact hw
  obtain ⟨h2_pc_e, h2_a, h2_x, _, _, _, h2_ram, h2_lc⟩ :=
    step_sta_abw_ram m1 h1_lc (by rw [h1_pc]; decide) (by rw [h1_pc]; decide)
      (by rw [h1_pc]; decide) (by rw [h1_pc]; decide)
      (by rw [h1_pc]; exact hb2) (by rw [hw2]; decide)
  rw [hm2] at h2_pc_e h2_a h2_x h2_ram h2_lc
  have h2_pc : m2.pc = 0xC7A5 := by rw [h2_pc_e, h1_pc]; decide
  have h2_sz : m2.ram.size = 2048 := by rw [h2_ram, ByteArray.size_set!, h1_ram, hsz]
  obtain ⟨m3, hm3⟩ : ∃ m3, (cpuTick.run m2).2 = m3 := ⟨_, rfl⟩
  obtain ⟨h3_pc_e, h3_a, h3_x, _, h3_p, _, h3_ram, h3_lc⟩ :=
    step_sec m2 h2_lc (by rw [h2_pc]; decide) (by rw [h2_pc]; decide) (by rw [h2_pc]; exact hb5)
  rw [hm3] at h3_pc_e h3_a h3_x h3_p h3_ram h3_lc
  have h3_pc : m3.pc = 0xC7A6 := by rw [h3_pc_e, h2_pc]; decide
  have h3_c : (m3.p &&& Flag.C != 0) = true := by rw [h3_p, setFlag_C_test]
  obtain ⟨m4, hm4⟩ : ∃ m4, (cpuTick.run m3).2 = m4 := ⟨_, rfl⟩
  obtain ⟨h4_pc_e, h4_a_e, h4_x, _, _, h4_ram, h4_lc⟩ :=
    step_sbc_imm m3 h3_lc (by rw [h3_pc]; decide) (by rw [h3_pc]; decide) (by rw [h3_pc]; exact hb6)
  rw [hm4] at h4_pc_e h4_a_e h4_x h4_ram h4_lc
  have h4_pc : m4.pc = 0xC7A8 := by rw [h4_pc_e, h3_pc]; decide
  have h4_op : romByteAt (m3.pc + 1) = 0x12 := by
    rw [h3_pc, show (0xC7A6 : UInt16) + 1 = 0xC7A7 by decide]; exact hb7
  have h4_a_val : m4.a = (v.toUInt16 + ((0x12 : UInt8) ^^^ 255).toUInt16 + 1).toUInt8 := by
    rw [h3_a, h2_a, h1_a, h4_op, h3_c] at h4_a_e
    exact h4_a_e
  have h4_lt : m4.a.toNat < 6 := by rw [h4_a_val]; exact sbc12_lt_6 v hv.1 hv.2
  have h4_sz : m4.ram.size = 2048 := by rw [h4_ram, h3_ram, h2_sz]
  have htk : tickN 4 n = m4 := by
    rw [tickN_succ, hm1, tickN_succ, hm2, tickN_succ, hm3, tickN_succ, hm4, tickN_zero]
  change (tickN 4 n).pc = 0xC7A8 ∧ _
  rw [htk]
  exact ⟨h4_pc, h4_lt, h4_x.trans (h3_x.trans (h2_x.trans h1_x)), h4_sz, h4_lc⟩

theorem guard_c882_to_c88f_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xC882)
    (hv : (n.ram.get! (0x16 + n.ram.get! 0x08).toNat).toNat ≤ 0x35) :
    let v := n.ram.get! (0x16 + n.ram.get! 0x08).toNat
    ∃ k, (k = 5 ∨ k = 7) ∧
      let m := Bounds.tickN k n
      m.pc = 0xC88F ∧ m.a.toNat < 34 ∧ m.x = n.ram.get! 0x08 ∧ m.ram = n.ram ∧ LocalClean m ∧
      (siteTarget 0xC88F m.a.toNat = 0xC8E0 → v.toNat < 21) ∧
      (siteTarget 0xC88F m.a.toNat = 0xC965 → 0x24 ≤ v.toNat ∧ v.toNat ≤ 0x2A) := by
  obtain ⟨_, hs, _⟩ := romSlices_partC1
  have hb0 : romByteAt 0xC882 = 0xA6 := romByteAt_slice_eq 0 hs (by decide) (by decide) rfl
  have hb1 : romByteAt 0xC883 = 0x08 := romByteAt_slice_eq 1 hs (by decide) (by decide) rfl
  have hb2 : romByteAt 0xC884 = 0xA9 := romByteAt_slice_eq 2 hs (by decide) (by decide) rfl
  have hb3 : romByteAt 0xC885 = 0x00 := romByteAt_slice_eq 3 hs (by decide) (by decide) rfl
  have hb4 : romByteAt 0xC886 = 0xB4 := romByteAt_slice_eq 4 hs (by decide) (by decide) rfl
  have hb5 : romByteAt 0xC887 = 0x16 := romByteAt_slice_eq 5 hs (by decide) (by decide) rfl
  have hb6 : romByteAt 0xC888 = 0xC0 := romByteAt_slice_eq 6 hs (by decide) (by decide) rfl
  have hb7 : romByteAt 0xC889 = 0x15 := romByteAt_slice_eq 7 hs (by decide) (by decide) rfl
  have hb8 : romByteAt 0xC88A = 0x90 := romByteAt_slice_eq 8 hs (by decide) (by decide) rfl
  have hb9 : romByteAt 0xC88B = 0x03 := romByteAt_slice_eq 9 hs (by decide) (by decide) rfl
  have hba : romByteAt 0xC88C = 0x98 := romByteAt_slice_eq 10 hs (by decide) (by decide) rfl
  have hbb : romByteAt 0xC88D = 0xE9 := romByteAt_slice_eq 11 hs (by decide) (by decide) rfl
  have hbc : romByteAt 0xC88E = 0x14 := romByteAt_slice_eq 12 hs (by decide) (by decide) rfl
  let v := n.ram.get! (0x16 + n.ram.get! 0x08).toNat
  obtain ⟨m1, hm1⟩ : ∃ m1, (cpuTick.run n).2 = m1 := ⟨_, rfl⟩
  obtain ⟨h1_pc_e, _, h1_x_e, _, _, _, h1_ram, h1_lc⟩ :=
    step_ldx_zpr n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb0)
  rw [hm1] at h1_pc_e h1_x_e h1_ram h1_lc
  have h1_pc : m1.pc = 0xC884 := by rw [h1_pc_e, hpc]; decide
  have h1_x : m1.x = n.ram.get! 0x08 := by
    rw [hpc, show (0xC882 : UInt16) + 1 = 0xC883 by decide, hb1] at h1_x_e
    exact h1_x_e
  obtain ⟨m2, hm2⟩ : ∃ m2, (cpuTick.run m1).2 = m2 := ⟨_, rfl⟩
  obtain ⟨h2_pc_e, h2_a_e, h2_x, _, _, h2_ram, h2_lc⟩ :=
    step_lda_imm m1 h1_lc (by rw [h1_pc]; decide) (by rw [h1_pc]; decide) (by rw [h1_pc]; exact hb2)
  rw [hm2] at h2_pc_e h2_a_e h2_x h2_ram h2_lc
  have h2_pc : m2.pc = 0xC886 := by rw [h2_pc_e, h1_pc]; decide
  have h2_a : m2.a = 0 := by
    rw [h1_pc, show (0xC884 : UInt16) + 1 = 0xC885 by decide, hb3] at h2_a_e; exact h2_a_e
  obtain ⟨m3, hm3⟩ : ∃ m3, (cpuTick.run m2).2 = m3 := ⟨_, rfl⟩
  obtain ⟨h3_pc_e, h3_a, h3_x, h3_y_e, _, _, h3_ram, h3_lc⟩ :=
    step_ldy_zxr m2 h2_lc (by rw [h2_pc]; decide) (by rw [h2_pc]; decide)
      (by rw [h2_pc]; decide) (by rw [h2_pc]; exact hb4)
  rw [hm3] at h3_pc_e h3_a h3_x h3_y_e h3_ram h3_lc
  have h3_pc : m3.pc = 0xC888 := by rw [h3_pc_e, h2_pc]; decide
  have h3_y : m3.y = v := by
    rw [h2_pc, show (0xC886 : UInt16) + 1 = 0xC887 by decide, hb5,
      h2_x, h1_x, h2_ram, h1_ram] at h3_y_e
    exact h3_y_e
  obtain ⟨m4, hm4⟩ : ∃ m4, (cpuTick.run m3).2 = m4 := ⟨_, rfl⟩
  obtain ⟨h4_pc_e, h4_a, h4_x, h4_y, h4_p, _, h4_ram, h4_lc⟩ :=
    step_cpy_imm m3 h3_lc (by rw [h3_pc]; decide) (by rw [h3_pc]; decide) (by rw [h3_pc]; exact hb6)
  rw [hm4] at h4_pc_e h4_a h4_x h4_y h4_p h4_ram h4_lc
  have h4_pc : m4.pc = 0xC88A := by rw [h4_pc_e, h3_pc]; decide
  have h4_op : romByteAt (m3.pc + 1) = 0x15 := by
    rw [h3_pc, show (0xC888 : UInt16) + 1 = 0xC889 by decide]; exact hb7
  have h4_c : (m4.p &&& Flag.C != 0) = decide (21 ≤ v.toNat) := by
    rw [h4_p, setNZ_C_pres, setFlag_C_test, h3_y, h4_op, cmp15_iff_ge21]
  obtain ⟨m5, hm5⟩ : ∃ m5, (cpuTick.run m4).2 = m5 := ⟨_, rfl⟩
  have hop5 : opTable[(romByteAt m4.pc).toNat]! = (.BCC, .rel) := by rw [h4_pc, hb8]; exact opTable_0x90
  obtain ⟨h5_pc_e, h5_a, h5_x, h5_y, h5_p, _, h5_ram, h5_lc⟩ :=
    step_branch m4 h4_lc (by rw [h4_pc]; decide) (by rw [h4_pc]; decide)
      (by rw [h4_pc]; decide) .BCC rfl hop5
  rw [hm5] at h5_pc_e h5_a h5_x h5_y h5_p h5_ram h5_lc
  have h5_rel : romByteAt (m4.pc + 1) = 0x03 := by
    rw [h4_pc, show (0xC88A : UInt16) + 1 = 0xC88B by decide]; exact hb9
  have h5_bc : BranchCond .BCC m4.p = !(decide (21 ≤ v.toNat)) := by
    dsimp only [BranchCond]; rw [h4_c]
  have htk5 : tickN 5 n = m5 := by
    rw [tickN_succ, hm1, tickN_succ, hm2, tickN_succ, hm3, tickN_succ, hm4, tickN_succ, hm5, tickN_zero]
  by_cases hlt21 : v.toNat < 21
  · have hdec : decide (21 ≤ v.toNat) = false := decide_eq_false (by omega)
    have h5_pc : m5.pc = 0xC88F := by
      rw [h5_bc, hdec, h5_rel, h4_pc] at h5_pc_e
      simp only [Bool.not_false, ↓reduceIte] at h5_pc_e
      exact h5_pc_e.trans (by decide)
    have h5_a0 : m5.a = 0 := h5_a.trans (h4_a.trans (h3_a.trans h2_a))
    have h5_x0 : m5.x = n.ram.get! 0x08 := h5_x.trans (h4_x.trans (h3_x.trans (h2_x.trans h1_x)))
    have h5_ram0 : m5.ram = n.ram := h5_ram.trans (h4_ram.trans (h3_ram.trans (h2_ram.trans h1_ram)))
    refine ⟨5, Or.inl rfl, ?_⟩
    change (tickN 5 n).pc = 0xC88F ∧ _
    rw [htk5]
    refine ⟨h5_pc, by rw [h5_a0]; decide, h5_x0, h5_ram0, h5_lc, fun _ => hlt21, fun htg => ?_⟩
    rw [h5_a0] at htg
    exact absurd htg (by decide)
  · have hge21 : 21 ≤ v.toNat := by omega
    have hdec : decide (21 ≤ v.toNat) = true := decide_eq_true hge21
    have h5_pc : m5.pc = 0xC88C := by
      rw [h5_bc, hdec, h4_pc] at h5_pc_e
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h5_pc_e
      exact h5_pc_e.trans (by decide)
    have h5_c : (m5.p &&& Flag.C != 0) = true := by rw [h5_p, h4_c, hdec]
    obtain ⟨m6, hm6⟩ : ∃ m6, (cpuTick.run m5).2 = m6 := ⟨_, rfl⟩
    obtain ⟨h6_pc_e, h6_a, h6_x, _, h6_p, _, h6_ram, h6_lc⟩ :=
      step_tya m5 h5_lc (by rw [h5_pc]; decide) (by rw [h5_pc]; decide) (by rw [h5_pc]; exact hba)
    rw [hm6] at h6_pc_e h6_a h6_x h6_p h6_ram h6_lc
    have h6_pc : m6.pc = 0xC88D := by rw [h6_pc_e, h5_pc]; decide
    have h6_c : (m6.p &&& Flag.C != 0) = true := by rw [h6_p, setNZ_C_pres, h5_c]
    have h6_av : m6.a = v := h6_a.trans (h5_y.trans (h4_y.trans h3_y))
    obtain ⟨m7, hm7⟩ : ∃ m7, (cpuTick.run m6).2 = m7 := ⟨_, rfl⟩
    obtain ⟨h7_pc_e, h7_a_e, h7_x, _, _, h7_ram, h7_lc⟩ :=
      step_sbc_imm m6 h6_lc (by rw [h6_pc]; decide) (by rw [h6_pc]; decide) (by rw [h6_pc]; exact hbb)
    rw [hm7] at h7_pc_e h7_a_e h7_x h7_ram h7_lc
    have h7_pc : m7.pc = 0xC88F := by rw [h7_pc_e, h6_pc]; decide
    have h7_op : romByteAt (m6.pc + 1) = 0x14 := by
      rw [h6_pc, show (0xC88D : UInt16) + 1 = 0xC88E by decide]; exact hbc
    have h7_a_val : m7.a = (v.toUInt16 + ((0x14 : UInt8) ^^^ 255).toUInt16 + 1).toUInt8 := by
      rw [h6_av, h7_op, h6_c] at h7_a_e; exact h7_a_e
    obtain ⟨_, hlt34, hsub⟩ := sbc14_bounds v hge21 hv
    rw [← h7_a_val] at hlt34 hsub
    have htk7 : tickN 7 n = m7 := by
      rw [show (7 : Nat) = 5 + 2 by rfl, tickN_add, htk5, tickN_succ, hm6, tickN_succ, hm7, tickN_zero]
    refine ⟨7, Or.inr rfl, ?_⟩
    change (tickN 7 n).pc = 0xC88F ∧ _
    rw [htk7]
    refine ⟨h7_pc, hlt34, h7_x.trans (h6_x.trans (h5_x.trans (h4_x.trans (h3_x.trans (h2_x.trans h1_x))))),
      h7_ram.trans (h6_ram.trans (h5_ram.trans (h4_ram.trans (h3_ram.trans (h2_ram.trans h1_ram))))),
      h7_lc, fun htg => ?_, fun htg => ?_⟩
    · have h0 := c88f_target_0xC8E0 m7.a.toNat hlt34 htg
      omega
    · have hb := c88f_target_0xC965 m7.a.toNat hlt34 htg
      dsimp only [v] at hsub hge21
      rw [hsub] at hb
      omega

theorem guard_c905_to_c907_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xC905)
    (hv : (n.ram.get! (0x16 + n.x).toNat).toNat < 21) :
    let m := Bounds.tickN 1 n
    m.pc = 0xC907 ∧ m.a.toNat < 21 ∧ m.x = n.x ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨_, _, hs, _⟩ := romSlices_partC1
  have hb0 : romByteAt 0xC905 = 0xB5 := romByteAt_slice_eq 0 hs (by decide) (by decide) rfl
  have hb1 : romByteAt 0xC906 = 0x16 := romByteAt_slice_eq 1 hs (by decide) (by decide) rfl
  obtain ⟨h_pc, h_a, h_x, _, _, _, h_ram, h_lc⟩ :=
    step_lda_zxr n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact hb0)
  have h_pc' : (cpuTick.run n).2.pc = 0xC907 := by rw [h_pc, hpc]; decide
  have h_a' : (cpuTick.run n).2.a = n.ram.get! (0x16 + n.x).toNat := by
    rw [hpc, show (0xC905 : UInt16) + 1 = 0xC906 by decide, hb1] at h_a
    exact h_a
  change (tickN 1 n).pc = 0xC907 ∧ _
  rw [tickN_succ, tickN_zero]
  exact ⟨h_pc', by rw [h_a']; exact hv, h_x, h_ram, h_lc⟩

theorem writer_c998_zp16_zero (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xC998)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 3 n
    m.pc = 0xC99E ∧ m.ram.get! (0x16 + n.x).toNat = 0 ∧ m.x = n.x ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨_, _, _, hs, _⟩ := romSlices_partC1
  have hb0 : romByteAt 0xC998 = 0xA9 := romByteAt_slice_eq 0 hs (by decide) (by decide) rfl
  have hb1 : romByteAt 0xC999 = 0x00 := romByteAt_slice_eq 1 hs (by decide) (by decide) rfl
  have hb2 : romByteAt 0xC99A = 0x95 := romByteAt_slice_eq 2 hs (by decide) (by decide) rfl
  have hb4 : romByteAt 0xC99C = 0x95 := romByteAt_slice_eq 4 hs (by decide) (by decide) rfl
  have hb5 : romByteAt 0xC99D = 0x16 := romByteAt_slice_eq 5 hs (by decide) (by decide) rfl
  obtain ⟨m1, hm1⟩ : ∃ m1, (cpuTick.run n).2 = m1 := ⟨_, rfl⟩
  obtain ⟨h1_pc_e, h1_a_e, h1_x, _, _, h1_ram, h1_lc⟩ :=
    step_lda_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb0)
  rw [hm1] at h1_pc_e h1_a_e h1_x h1_ram h1_lc
  have h1_pc : m1.pc = 0xC99A := by rw [h1_pc_e, hpc]; decide
  have h1_a : m1.a = 0 := by rw [hpc, show (0xC998 : UInt16) + 1 = 0xC999 by decide, hb1] at h1_a_e; exact h1_a_e
  obtain ⟨m2, hm2⟩ : ∃ m2, (cpuTick.run m1).2 = m2 := ⟨_, rfl⟩
  obtain ⟨h2_pc_e, h2_a, h2_x, _, _, _, h2_ram, h2_lc⟩ :=
    step_sta_zxw_ram m1 h1_lc (by rw [h1_pc]; decide) (by rw [h1_pc]; decide)
      (by rw [h1_pc]; decide) (by rw [h1_pc]; exact hb2)
  rw [hm2] at h2_pc_e h2_a h2_x h2_ram h2_lc
  have h2_pc : m2.pc = 0xC99C := by rw [h2_pc_e, h1_pc]; decide
  have h2_sz : m2.ram.size = 2048 := by rw [h2_ram, ByteArray.size_set!, h1_ram, hsz]
  obtain ⟨m3, hm3⟩ : ∃ m3, (cpuTick.run m2).2 = m3 := ⟨_, rfl⟩
  obtain ⟨h3_pc_e, _, h3_x, _, _, _, h3_ram, h3_lc⟩ :=
    step_sta_zxw_ram m2 h2_lc (by rw [h2_pc]; decide) (by rw [h2_pc]; decide)
      (by rw [h2_pc]; decide) (by rw [h2_pc]; exact hb4)
  rw [hm3] at h3_pc_e h3_x h3_ram h3_lc
  have h3_pc : m3.pc = 0xC99E := by rw [h3_pc_e, h2_pc]; decide
  have h3_op : romByteAt (m2.pc + 1) = 0x16 := by
    rw [h2_pc, show (0xC99C : UInt16) + 1 = 0xC99D by decide]; exact hb5
  have h3_ram' : m3.ram = m2.ram.set! (0x16 + n.x).toNat 0 := by
    rw [h3_ram, h3_op, h2_x, h1_x, h2_a, h1_a]
  have h3_sz : m3.ram.size = 2048 := by rw [h3_ram', ByteArray.size_set!, h2_sz]
  have h3_get : m3.ram.get! (0x16 + n.x).toNat = 0 := by
    rw [h3_ram']
    exact ram_get!_set!_eq m2.ram h2_sz _ _ (by have := (0x16 + n.x).toNat_lt; omega)
  have htk : tickN 3 n = m3 := by rw [tickN_succ, hm1, tickN_succ, hm2, tickN_succ, hm3, tickN_zero]
  change (tickN 3 n).pc = 0xC99E ∧ _
  rw [htk]
  exact ⟨h3_pc, h3_get, h3_x.trans (h2_x.trans h1_x), h3_sz, h3_lc⟩

theorem writer_d9b7_zp16_le_1 (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD9B7)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 2 n
    m.pc = 0xD9BB ∧ (m.ram.get! (0x16 + n.x).toNat).toNat ≤ 1 ∧ m.x = n.x ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨_, _, _, _, hs, _⟩ := romSlices_partC1
  have hb0 : romByteAt 0xD9B7 = 0x29 := romByteAt_slice_eq 0 hs (by decide) (by decide) rfl
  have hb1 : romByteAt 0xD9B8 = 0x01 := romByteAt_slice_eq 1 hs (by decide) (by decide) rfl
  have hb2 : romByteAt 0xD9B9 = 0x95 := romByteAt_slice_eq 2 hs (by decide) (by decide) rfl
  have hb3 : romByteAt 0xD9BA = 0x16 := romByteAt_slice_eq 3 hs (by decide) (by decide) rfl
  obtain ⟨m1, hm1⟩ : ∃ m1, (cpuTick.run n).2 = m1 := ⟨_, rfl⟩
  obtain ⟨h1_pc_e, h1_a_e, h1_x, _, _, _, h1_ram, h1_lc⟩ :=
    step_and_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb0)
  rw [hm1] at h1_pc_e h1_a_e h1_x h1_ram h1_lc
  have h1_pc : m1.pc = 0xD9B9 := by rw [h1_pc_e, hpc]; decide
  have h1_a : m1.a = (n.a &&& 0x01) := by
    rw [hpc, show (0xD9B7 : UInt16) + 1 = 0xD9B8 by decide, hb1] at h1_a_e; exact h1_a_e
  obtain ⟨m2, hm2⟩ : ∃ m2, (cpuTick.run m1).2 = m2 := ⟨_, rfl⟩
  obtain ⟨h2_pc_e, _, h2_x, _, _, _, h2_ram, h2_lc⟩ :=
    step_sta_zxw_ram m1 h1_lc (by rw [h1_pc]; decide) (by rw [h1_pc]; decide)
      (by rw [h1_pc]; decide) (by rw [h1_pc]; exact hb2)
  rw [hm2] at h2_pc_e h2_x h2_ram h2_lc
  have h2_pc : m2.pc = 0xD9BB := by rw [h2_pc_e, h1_pc]; decide
  have h2_op : romByteAt (m1.pc + 1) = 0x16 := by
    rw [h1_pc, show (0xD9B9 : UInt16) + 1 = 0xD9BA by decide]; exact hb3
  have h2_ram' : m2.ram = n.ram.set! (0x16 + n.x).toNat (n.a &&& 0x01) := by
    rw [h2_ram, h2_op, h1_x, h1_a, h1_ram]
  have h2_sz : m2.ram.size = 2048 := by rw [h2_ram', ByteArray.size_set!, hsz]
  have h2_get : (m2.ram.get! (0x16 + n.x).toNat).toNat ≤ 1 := by
    rw [h2_ram', ram_get!_set!_eq n.ram hsz _ _ (by have := (0x16 + n.x).toNat_lt; omega)]
    exact and1_le_1 n.a
  have htk : tickN 2 n = m2 := by rw [tickN_succ, hm1, tickN_succ, hm2, tickN_zero]
  change (tickN 2 n).pc = 0xD9BB ∧ _
  rw [htk]
  exact ⟨h2_pc, h2_get, h2_x.trans h1_x, h2_sz, h2_lc⟩

theorem writer_e02b_zp16_le_1 (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xE02B)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 2 n
    m.pc = 0xE02F ∧ (m.ram.get! (0x16 + n.x).toNat).toNat ≤ 1 ∧ m.x = n.x ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨_, _, _, _, _, hs⟩ := romSlices_partC1
  have hb0 : romByteAt 0xE02B = 0x29 := romByteAt_slice_eq 0 hs (by decide) (by decide) rfl
  have hb1 : romByteAt 0xE02C = 0x01 := romByteAt_slice_eq 1 hs (by decide) (by decide) rfl
  have hb2 : romByteAt 0xE02D = 0x95 := romByteAt_slice_eq 2 hs (by decide) (by decide) rfl
  have hb3 : romByteAt 0xE02E = 0x16 := romByteAt_slice_eq 3 hs (by decide) (by decide) rfl
  obtain ⟨m1, hm1⟩ : ∃ m1, (cpuTick.run n).2 = m1 := ⟨_, rfl⟩
  obtain ⟨h1_pc_e, h1_a_e, h1_x, _, _, _, h1_ram, h1_lc⟩ :=
    step_and_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb0)
  rw [hm1] at h1_pc_e h1_a_e h1_x h1_ram h1_lc
  have h1_pc : m1.pc = 0xE02D := by rw [h1_pc_e, hpc]; decide
  have h1_a : m1.a = (n.a &&& 0x01) := by
    rw [hpc, show (0xE02B : UInt16) + 1 = 0xE02C by decide, hb1] at h1_a_e; exact h1_a_e
  obtain ⟨m2, hm2⟩ : ∃ m2, (cpuTick.run m1).2 = m2 := ⟨_, rfl⟩
  obtain ⟨h2_pc_e, _, h2_x, _, _, _, h2_ram, h2_lc⟩ :=
    step_sta_zxw_ram m1 h1_lc (by rw [h1_pc]; decide) (by rw [h1_pc]; decide)
      (by rw [h1_pc]; decide) (by rw [h1_pc]; exact hb2)
  rw [hm2] at h2_pc_e h2_x h2_ram h2_lc
  have h2_pc : m2.pc = 0xE02F := by rw [h2_pc_e, h1_pc]; decide
  have h2_op : romByteAt (m1.pc + 1) = 0x16 := by
    rw [h1_pc, show (0xE02D : UInt16) + 1 = 0xE02E by decide]; exact hb3
  have h2_ram' : m2.ram = n.ram.set! (0x16 + n.x).toNat (n.a &&& 0x01) := by
    rw [h2_ram, h2_op, h1_x, h1_a, h1_ram]
  have h2_sz : m2.ram.size = 2048 := by rw [h2_ram', ByteArray.size_set!, hsz]
  have h2_get : (m2.ram.get! (0x16 + n.x).toNat).toNat ≤ 1 := by
    rw [h2_ram', ram_get!_set!_eq n.ram hsz _ _ (by have := (0x16 + n.x).toNat_lt; omega)]
    exact and1_le_1 n.a
  have htk : tickN 2 n = m2 := by rw [tickN_succ, hm1, tickN_succ, hm2, tickN_zero]
  change (tickN 2 n).pc = 0xE02F ∧ _
  rw [htk]
  exact ⟨h2_pc, h2_get, h2_x.trans h1_x, h2_sz, h2_lc⟩

theorem guard_c982_to_c987_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xC982)
    (hv : 0x24 ≤ (n.ram.get! (0x16 + n.x).toNat).toNat ∧
          (n.ram.get! (0x16 + n.x).toNat).toNat ≤ 0x2A) :
    let m := Bounds.tickN 3 n
    m.pc = 0xC987 ∧ m.a.toNat < 7 ∧ m.x = n.x ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨hs, _⟩ := romSlices_partC2
  have hb0 : romByteAt 0xC982 = 0xB5 := romByteAt_slice_eq 0 hs (by decide) (by decide) rfl
  have hb1 : romByteAt 0xC983 = 0x16 := romByteAt_slice_eq 1 hs (by decide) (by decide) rfl
  have hb2 : romByteAt 0xC984 = 0x38 := romByteAt_slice_eq 2 hs (by decide) (by decide) rfl
  have hb3 : romByteAt 0xC985 = 0xE9 := romByteAt_slice_eq 3 hs (by decide) (by decide) rfl
  have hb4 : romByteAt 0xC986 = 0x24 := romByteAt_slice_eq 4 hs (by decide) (by decide) rfl
  let v := n.ram.get! (0x16 + n.x).toNat
  obtain ⟨m1, hm1⟩ : ∃ m1, (cpuTick.run n).2 = m1 := ⟨_, rfl⟩
  obtain ⟨h1_pc_e, h1_a_e, h1_x, _, _, _, h1_ram, h1_lc⟩ :=
    step_lda_zxr n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact hb0)
  rw [hm1] at h1_pc_e h1_a_e h1_x h1_ram h1_lc
  have h1_pc : m1.pc = 0xC984 := by rw [h1_pc_e, hpc]; decide
  have h1_a : m1.a = v := by
    rw [hpc, show (0xC982 : UInt16) + 1 = 0xC983 by decide, hb1] at h1_a_e
    exact h1_a_e
  obtain ⟨m2, hm2⟩ : ∃ m2, (cpuTick.run m1).2 = m2 := ⟨_, rfl⟩
  obtain ⟨h2_pc_e, h2_a, h2_x, _, h2_p, _, h2_ram, h2_lc⟩ :=
    step_sec m1 h1_lc (by rw [h1_pc]; decide) (by rw [h1_pc]; decide) (by rw [h1_pc]; exact hb2)
  rw [hm2] at h2_pc_e h2_a h2_x h2_p h2_ram h2_lc
  have h2_pc : m2.pc = 0xC985 := by rw [h2_pc_e, h1_pc]; decide
  have h2_c : (m2.p &&& Flag.C != 0) = true := by rw [h2_p, setFlag_C_test]
  obtain ⟨m3, hm3⟩ : ∃ m3, (cpuTick.run m2).2 = m3 := ⟨_, rfl⟩
  obtain ⟨h3_pc_e, h3_a_e, h3_x, _, _, h3_ram, h3_lc⟩ :=
    step_sbc_imm m2 h2_lc (by rw [h2_pc]; decide) (by rw [h2_pc]; decide) (by rw [h2_pc]; exact hb3)
  rw [hm3] at h3_pc_e h3_a_e h3_x h3_ram h3_lc
  have h3_pc : m3.pc = 0xC987 := by rw [h3_pc_e, h2_pc]; decide
  have h3_op : romByteAt (m2.pc + 1) = 0x24 := by
    rw [h2_pc, show (0xC985 : UInt16) + 1 = 0xC986 by decide]; exact hb4
  have h3_a_val : m3.a = (v.toUInt16 + ((0x24 : UInt8) ^^^ 255).toUInt16 + 1).toUInt8 := by
    rw [h2_a, h1_a, h3_op, h2_c] at h3_a_e
    exact h3_a_e
  have h3_lt : m3.a.toNat < 7 := by rw [h3_a_val]; exact sbc24_lt_7 v hv.1 hv.2
  have htk : tickN 3 n = m3 := by rw [tickN_succ, hm1, tickN_succ, hm2, tickN_succ, hm3, tickN_zero]
  change (tickN 3 n).pc = 0xC987 ∧ _
  rw [htk]
  exact ⟨h3_pc, h3_lt, h3_x.trans (h2_x.trans h1_x), h3_ram.trans (h2_ram.trans h1_ram), h3_lc⟩

theorem guard_c26c_to_c27f_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xC26C)
    (hsz : n.ram.size = 2048) (hv : (n.ram.get! (0x16 + n.x).toNat).toNat < 55) :
    let v := n.ram.get! (0x16 + n.x).toNat
    ∃ k, (k = 3 ∨ k = 10) ∧
      let m := Bounds.tickN k n
      m.pc = 0xC27F ∧ m.a = v ∧ m.a.toNat < 55 ∧ m.x = n.x ∧
      m.ram.get! (0x16 + m.x).toNat = v ∧ m.ram.size = 2048 ∧ LocalClean m ∧
      (siteTarget 0xC27F m.a.toNat = 0xC7A0 → 0x12 ≤ v.toNat ∧ v.toNat ≤ 0x17) := by
  obtain ⟨_, hs, _⟩ := romSlices_partC2
  obtain ⟨_, hw_d8, _⟩ := romWords_partC
  have hb0 : romByteAt 0xC26C = 0xB5 := romByteAt_slice_eq 0 hs (by decide) (by decide) rfl
  have hb1 : romByteAt 0xC26D = 0x16 := romByteAt_slice_eq 1 hs (by decide) (by decide) rfl
  have hb2 : romByteAt 0xC26E = 0xC9 := romByteAt_slice_eq 2 hs (by decide) (by decide) rfl
  have hb3 : romByteAt 0xC26F = 0x15 := romByteAt_slice_eq 3 hs (by decide) (by decide) rfl
  have hb4 : romByteAt 0xC270 = 0xB0 := romByteAt_slice_eq 4 hs (by decide) (by decide) rfl
  have hb5 : romByteAt 0xC271 = 0x0D := romByteAt_slice_eq 5 hs (by decide) (by decide) rfl
  have hb6 : romByteAt 0xC272 = 0xA8 := romByteAt_slice_eq 6 hs (by decide) (by decide) rfl
  have hb7 : romByteAt 0xC273 = 0xB5 := romByteAt_slice_eq 7 hs (by decide) (by decide) rfl
  have hb9 : romByteAt 0xC275 = 0x69 := romByteAt_slice_eq 9 hs (by decide) (by decide) rfl
  have hbb : romByteAt 0xC277 = 0x95 := romByteAt_slice_eq 11 hs (by decide) (by decide) rfl
  have hb12 : romByteAt 0xC278 = 0xCF := romByteAt_slice_eq 12 hs (by decide) (by decide) rfl
  have hbd : romByteAt 0xC279 = 0xA9 := romByteAt_slice_eq 13 hs (by decide) (by decide) rfl
  have hbf : romByteAt 0xC27B = 0x9D := romByteAt_slice_eq 15 hs (by decide) (by decide) rfl
  have hb17 : romByteAt 0xC27D = 0x03 := romByteAt_slice_eq 17 hs (by decide) (by decide) rfl
  have hb18 : romByteAt 0xC27E = 0x98 := romByteAt_slice_eq 18 hs (by decide) (by decide) rfl
  let v := n.ram.get! (0x16 + n.x).toNat
  obtain ⟨m1, hm1⟩ : ∃ m1, (cpuTick.run n).2 = m1 := ⟨_, rfl⟩
  obtain ⟨h1_pc_e, h1_a_e, h1_x, _, _, _, h1_ram, h1_lc⟩ :=
    step_lda_zxr n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact hb0)
  rw [hm1] at h1_pc_e h1_a_e h1_x h1_ram h1_lc
  have h1_pc : m1.pc = 0xC26E := by rw [h1_pc_e, hpc]; decide
  have h1_a : m1.a = v := by
    rw [hpc, show (0xC26C : UInt16) + 1 = 0xC26D by decide, hb1] at h1_a_e
    exact h1_a_e
  obtain ⟨m2, hm2⟩ : ∃ m2, (cpuTick.run m1).2 = m2 := ⟨_, rfl⟩
  obtain ⟨h2_pc_e, h2_a, h2_x, _, h2_p, _, h2_ram, h2_lc⟩ :=
    step_cmp_imm m1 h1_lc (by rw [h1_pc]; decide) (by rw [h1_pc]; decide) (by rw [h1_pc]; exact hb2)
  rw [hm2] at h2_pc_e h2_a h2_x h2_p h2_ram h2_lc
  have h2_pc : m2.pc = 0xC270 := by rw [h2_pc_e, h1_pc]; decide
  have h2_op : romByteAt (m1.pc + 1) = 0x15 := by
    rw [h1_pc, show (0xC26E : UInt16) + 1 = 0xC26F by decide]; exact hb3
  have h2_c : (m2.p &&& Flag.C != 0) = decide (21 ≤ v.toNat) := by
    rw [h2_p, setNZ_C_pres, setFlag_C_test, h1_a, h2_op, cmp15_iff_ge21]
  obtain ⟨m3, hm3⟩ : ∃ m3, (cpuTick.run m2).2 = m3 := ⟨_, rfl⟩
  have hop3 : opTable[(romByteAt m2.pc).toNat]! = (.BCS, .rel) := by rw [h2_pc, hb4]; exact opTable_0xB0
  obtain ⟨h3_pc_e, h3_a, h3_x, _, _, _, h3_ram, h3_lc⟩ :=
    step_branch m2 h2_lc (by rw [h2_pc]; decide) (by rw [h2_pc]; decide)
      (by rw [h2_pc]; decide) .BCS rfl hop3
  rw [hm3] at h3_pc_e h3_a h3_x h3_ram h3_lc
  have h3_rel : romByteAt (m2.pc + 1) = 0x0D := by
    rw [h2_pc, show (0xC270 : UInt16) + 1 = 0xC271 by decide]; exact hb5
  have h3_bc : BranchCond .BCS m2.p = decide (21 ≤ v.toNat) := by
    dsimp only [BranchCond]; rw [h2_c]
  have h3_a' : m3.a = v := h3_a.trans (h2_a.trans h1_a)
  have h3_x' : m3.x = n.x := h3_x.trans (h2_x.trans h1_x)
  have h3_ram' : m3.ram = n.ram := h3_ram.trans (h2_ram.trans h1_ram)
  have htk3 : tickN 3 n = m3 := by rw [tickN_succ, hm1, tickN_succ, hm2, tickN_succ, hm3, tickN_zero]
  by_cases hge21 : 21 ≤ v.toNat
  · have hdec : decide (21 ≤ v.toNat) = true := decide_eq_true hge21
    have h3_pc : m3.pc = 0xC27F := by
      rw [h3_bc, hdec, h3_rel, h2_pc] at h3_pc_e
      simp only [↓reduceIte] at h3_pc_e
      exact h3_pc_e.trans (by decide)
    refine ⟨3, Or.inl rfl, ?_⟩
    change (tickN 3 n).pc = 0xC27F ∧ _
    rw [htk3]
    refine ⟨h3_pc, h3_a', by rw [h3_a']; exact hv, h3_x', ?_, by rw [h3_ram', hsz], h3_lc, fun htg => ?_⟩
    · rw [h3_ram', h3_x']
    · rw [h3_a'] at htg; exact c27f_target_0xC7A0 v.toNat hv htg
  · have hdec : decide (21 ≤ v.toNat) = false := decide_eq_false hge21
    have h3_pc : m3.pc = 0xC272 := by
      rw [h3_bc, hdec, h2_pc] at h3_pc_e
      simp only [Bool.false_eq_true, ↓reduceIte] at h3_pc_e
      exact h3_pc_e.trans (by decide)
    obtain ⟨m4, hm4⟩ : ∃ m4, (cpuTick.run m3).2 = m4 := ⟨_, rfl⟩
    obtain ⟨h4_pc_e, _, h4_x, h4_y, _, h4_ram, h4_lc⟩ :=
      step_tay m3 h3_lc (by rw [h3_pc]; decide) (by rw [h3_pc]; decide) (by rw [h3_pc]; exact hb6)
    rw [hm4] at h4_pc_e h4_x h4_y h4_ram h4_lc
    have h4_pc : m4.pc = 0xC273 := by rw [h4_pc_e, h3_pc]; decide
    have h4_y' : m4.y = v := h4_y.trans h3_a'
    obtain ⟨m5, hm5⟩ : ∃ m5, (cpuTick.run m4).2 = m5 := ⟨_, rfl⟩
    obtain ⟨h5_pc_e, _, h5_x, h5_y, _, _, h5_ram, h5_lc⟩ :=
      step_lda_zxr m4 h4_lc (by rw [h4_pc]; decide) (by rw [h4_pc]; decide)
        (by rw [h4_pc]; decide) (by rw [h4_pc]; exact hb7)
    rw [hm5] at h5_pc_e h5_x h5_y h5_ram h5_lc
    have h5_pc : m5.pc = 0xC275 := by rw [h5_pc_e, h4_pc]; decide
    obtain ⟨m6, hm6⟩ : ∃ m6, (cpuTick.run m5).2 = m6 := ⟨_, rfl⟩
    obtain ⟨h6_pc_e, _, h6_x, h6_y, _, h6_ram, h6_lc⟩ :=
      step_adc_imm m5 h5_lc (by rw [h5_pc]; decide) (by rw [h5_pc]; decide) (by rw [h5_pc]; exact hb9)
    rw [hm6] at h6_pc_e h6_x h6_y h6_ram h6_lc
    have h6_pc : m6.pc = 0xC277 := by rw [h6_pc_e, h5_pc]; decide
    obtain ⟨m7, hm7⟩ : ∃ m7, (cpuTick.run m6).2 = m7 := ⟨_, rfl⟩
    obtain ⟨h7_pc_e, _, h7_x, h7_y, _, _, h7_ram, h7_lc⟩ :=
      step_sta_zxw_ram m6 h6_lc (by rw [h6_pc]; decide) (by rw [h6_pc]; decide)
        (by rw [h6_pc]; decide) (by rw [h6_pc]; exact hbb)
    rw [hm7] at h7_pc_e h7_x h7_y h7_ram h7_lc
    have h7_pc : m7.pc = 0xC279 := by rw [h7_pc_e, h6_pc]; decide
    have h7_ram_eq : m7.ram = n.ram.set! (romByteAt (m6.pc + 1) + n.x).toNat m6.a := by
      rw [h7_ram, h6_x, h5_x, h4_x, h3_x', h6_ram, h5_ram, h4_ram, h3_ram']
    have h7_sz : m7.ram.size = 2048 := by rw [h7_ram_eq, ByteArray.size_set!, hsz]
    obtain ⟨m8, hm8⟩ : ∃ m8, (cpuTick.run m7).2 = m8 := ⟨_, rfl⟩
    obtain ⟨h8_pc_e, _, h8_x, h8_y, _, h8_ram, h8_lc⟩ :=
      step_lda_imm m7 h7_lc (by rw [h7_pc]; decide) (by rw [h7_pc]; decide) (by rw [h7_pc]; exact hbd)
    rw [hm8] at h8_pc_e h8_x h8_y h8_ram h8_lc
    have h8_pc : m8.pc = 0xC27B := by rw [h8_pc_e, h7_pc]; decide
    have h8_x' : m8.x = n.x := h8_x.trans (h7_x.trans (h6_x.trans (h5_x.trans (h4_x.trans h3_x'))))
    have h8_hi : (romByteAt (m8.pc + 2)).toNat < 0x1F := by
      rw [h8_pc, show (0xC27B : UInt16) + 2 = 0xC27D by decide, hb17]; decide
    have hw8 : romWordAt (m8.pc + 1) = 0x03D8 := by rw [h8_pc]; exact hw_d8
    have hap := c27f_addr_props n.x
    obtain ⟨m9, hm9⟩ : ∃ m9, (cpuTick.run m8).2 = m9 := ⟨_, rfl⟩
    obtain ⟨h9_pc_e, _, h9_x, h9_y, _, _, h9_ram, h9_lc⟩ :=
      step_sta_axw_ram m8 h8_lc (by rw [h8_pc]; decide) (by rw [h8_pc]; decide)
        (by rw [h8_pc]; decide) (by rw [h8_pc]; decide)
        (by rw [h8_pc]; exact hbf) h8_hi (by rw [hw8, h8_x']; exact hap.2.1)
    rw [hm9] at h9_pc_e h9_x h9_y h9_ram h9_lc
    have h9_pc : m9.pc = 0xC27E := by rw [h9_pc_e, h8_pc]; decide
    have h9_ram_eq : m9.ram = m7.ram.set! ((0x03D8 + n.x.toUInt16) &&& 0x7FF).toNat m8.a := by
      rw [h9_ram, hw8, h8_x', h8_ram]
    have h9_sz : m9.ram.size = 2048 := by rw [h9_ram_eq, ByteArray.size_set!, h7_sz]
    obtain ⟨m10, hm10⟩ : ∃ m10, (cpuTick.run m9).2 = m10 := ⟨_, rfl⟩
    obtain ⟨h10_pc_e, h10_a, h10_x, _, _, _, h10_ram, h10_lc⟩ :=
      step_tya m9 h9_lc (by rw [h9_pc]; decide) (by rw [h9_pc]; decide) (by rw [h9_pc]; exact hb18)
    rw [hm10] at h10_pc_e h10_a h10_x h10_ram h10_lc
    have h10_pc : m10.pc = 0xC27F := by rw [h10_pc_e, h9_pc]; decide
    have h10_a' : m10.a = v := h10_a.trans (h9_y.trans (h8_y.trans (h7_y.trans (h6_y.trans (h5_y.trans h4_y')))))
    have h10_x' : m10.x = n.x := h10_x.trans (h9_x.trans h8_x')
    have h10_sz : m10.ram.size = 2048 := by rw [h10_ram, h9_sz]
    have h6_op : romByteAt (m6.pc + 1) = 0xCF := by
      rw [h6_pc, show (0xC277 : UInt16) + 1 = 0xC278 by decide]; exact hb12
    have hx16 : (0x16 + n.x).toNat < 2048 := by have := (0x16 + n.x).toNat_lt; omega
    have hne_cf : (0xCF + n.x).toNat ≠ (0x16 + n.x).toNat :=
      fun he => hap.1 (UInt8.toNat.inj he)
    have h10_get : m10.ram.get! (0x16 + m10.x).toNat = v := by
      rw [h10_x', h10_ram, h9_ram_eq,
        ram_get!_set!_ne m7.ram h7_sz _ _ _ hx16 hap.2.2,
        h7_ram_eq, h6_op,
        ram_get!_set!_ne n.ram hsz _ _ _ hx16 hne_cf]
    have htk7 : tickN 7 m3 = m10 := by
      rw [tickN_succ, hm4, tickN_succ, hm5, tickN_succ, hm6, tickN_succ, hm7,
          tickN_succ, hm8, tickN_succ, hm9, tickN_succ, hm10, tickN_zero]
    have htk10 : tickN 10 n = m10 := by rw [show (10 : Nat) = 3 + 7 by rfl, tickN_add, htk3, htk7]
    refine ⟨10, Or.inr rfl, ?_⟩
    change (tickN 10 n).pc = 0xC27F ∧ _
    rw [htk10]
    refine ⟨h10_pc, h10_a', by rw [h10_a']; exact hv, h10_x', h10_get, h10_sz, h10_lc, fun htg => ?_⟩
    rw [h10_a'] at htg; exact c27f_target_0xC7A0 v.toNat hv htg

theorem guard_9740_to_9743_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x9740)
    (hv : (n.ram.get! 0x733).toNat < 3) :
    let m := Bounds.tickN 1 n
    m.pc = 0x9743 ∧ m.a.toNat < 3 ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨_, _, hs, _⟩ := romSlices_partC2
  obtain ⟨_, _, hw, _⟩ := romWords_partC
  have hb0 : romByteAt 0x9740 = 0xAD := romByteAt_slice_eq 0 hs (by decide) (by decide) rfl
  have hw' : romWordAt (n.pc + 1) = 0x0733 := by rw [hpc]; exact hw
  obtain ⟨h_pc, h_a, _, _, _, _, h_ram, h_lc⟩ :=
    step_lda_abr_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; exact hb0) (by rw [hw']; decide)
  have h_pc' : (cpuTick.run n).2.pc = 0x9743 := by rw [h_pc, hpc]; decide
  have h_a' : (cpuTick.run n).2.a = n.ram.get! 0x733 := by
    rw [hw'] at h_a
    exact h_a.trans (congrArg (fun k : Nat => n.ram.get! k) (by decide))
  change (tickN 1 n).pc = 0x9743 ∧ _
  rw [tickN_succ, tickN_zero]
  exact ⟨h_pc', by rw [h_a']; exact hv, h_ram, h_lc⟩

theorem writer_9c94_areaStyle_lt_3 (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x9C94)
    (hsz : n.ram.size = 2048) :
    ∃ k, (k = 8 ∨ k = 10) ∧
      let m := Bounds.tickN k n
      m.pc = 0x9CA6 ∧ (m.ram.get! 0x733).toNat < 3 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨_, _, _, hs, _⟩ := romSlices_partC2
  obtain ⟨_, _, _, hw_43, hw_33⟩ := romWords_partC
  have hb0 : romByteAt 0x9C94 = 0x29 := romByteAt_slice_eq 0 hs (by decide) (by decide) rfl
  have hb1 : romByteAt 0x9C95 = 0xC0 := romByteAt_slice_eq 1 hs (by decide) (by decide) rfl
  have hb2 : romByteAt 0x9C96 = 0x18 := romByteAt_slice_eq 2 hs (by decide) (by decide) rfl
  have hb3 : romByteAt 0x9C97 = 0x2A := romByteAt_slice_eq 3 hs (by decide) (by decide) rfl
  have hb4 : romByteAt 0x9C98 = 0x2A := romByteAt_slice_eq 4 hs (by decide) (by decide) rfl
  have hb5 : romByteAt 0x9C99 = 0x2A := romByteAt_slice_eq 5 hs (by decide) (by decide) rfl
  have hb6 : romByteAt 0x9C9A = 0xC9 := romByteAt_slice_eq 6 hs (by decide) (by decide) rfl
  have hb7 : romByteAt 0x9C9B = 0x03 := romByteAt_slice_eq 7 hs (by decide) (by decide) rfl
  have hb8 : romByteAt 0x9C9C = 0xD0 := romByteAt_slice_eq 8 hs (by decide) (by decide) rfl
  have hb9 : romByteAt 0x9C9D = 0x05 := romByteAt_slice_eq 9 hs (by decide) (by decide) rfl
  have hba : romByteAt 0x9C9E = 0x8D := romByteAt_slice_eq 10 hs (by decide) (by decide) rfl
  have hbd : romByteAt 0x9CA1 = 0xA9 := romByteAt_slice_eq 13 hs (by decide) (by decide) rfl
  have hbe : romByteAt 0x9CA2 = 0x00 := romByteAt_slice_eq 14 hs (by decide) (by decide) rfl
  have hbf : romByteAt 0x9CA3 = 0x8D := romByteAt_slice_eq 15 hs (by decide) (by decide) rfl
  obtain ⟨m1, hm1⟩ : ∃ m1, (cpuTick.run n).2 = m1 := ⟨_, rfl⟩
  obtain ⟨h1_pc_e, h1_a_e, _, _, _, _, h1_ram, h1_lc⟩ :=
    step_and_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb0)
  rw [hm1] at h1_pc_e h1_a_e h1_ram h1_lc
  have h1_pc : m1.pc = 0x9C96 := by rw [h1_pc_e, hpc]; decide
  have h1_a : m1.a = (n.a &&& 0xC0) := by
    rw [hpc, show (0x9C94 : UInt16) + 1 = 0x9C95 by decide, hb1] at h1_a_e; exact h1_a_e
  obtain ⟨m2, hm2⟩ : ∃ m2, (cpuTick.run m1).2 = m2 := ⟨_, rfl⟩
  obtain ⟨h2_pc_e, h2_a, _, _, h2_p, _, h2_ram, h2_lc⟩ :=
    step_clc m1 h1_lc (by rw [h1_pc]; decide) (by rw [h1_pc]; decide) (by rw [h1_pc]; exact hb2)
  rw [hm2] at h2_pc_e h2_a h2_p h2_ram h2_lc
  have h2_pc : m2.pc = 0x9C97 := by rw [h2_pc_e, h1_pc]; decide
  have h2_c : (m2.p &&& Flag.C != 0) = false := by rw [h2_p, setFlag_C_test]
  obtain ⟨m3, hm3⟩ : ∃ m3, (cpuTick.run m2).2 = m3 := ⟨_, rfl⟩
  obtain ⟨h3_pc_e, h3_a_e, _, _, h3_p_e, _, h3_ram, h3_lc⟩ :=
    step_ral_acc m2 h2_lc (by rw [h2_pc]; decide) (by rw [h2_pc]; decide) (by rw [h2_pc]; exact hb3)
  rw [hm3] at h3_pc_e h3_a_e h3_p_e h3_ram h3_lc
  have h3_pc : m3.pc = 0x9C98 := by rw [h3_pc_e, h2_pc]; decide
  let r1 := rolF (n.a &&& 0xC0) false
  have h3_a : m3.a = r1.1 := by rw [h2_a, h1_a, h2_c] at h3_a_e; exact h3_a_e
  have h3_c : (m3.p &&& Flag.C != 0) = r1.2 := by
    rw [h2_a, h1_a, h2_c] at h3_p_e; rw [h3_p_e, setNZ_C_pres, setFlag_C_test]
  obtain ⟨m4, hm4⟩ : ∃ m4, (cpuTick.run m3).2 = m4 := ⟨_, rfl⟩
  obtain ⟨h4_pc_e, h4_a_e, _, _, h4_p_e, _, h4_ram, h4_lc⟩ :=
    step_ral_acc m3 h3_lc (by rw [h3_pc]; decide) (by rw [h3_pc]; decide) (by rw [h3_pc]; exact hb4)
  rw [hm4] at h4_pc_e h4_a_e h4_p_e h4_ram h4_lc
  have h4_pc : m4.pc = 0x9C99 := by rw [h4_pc_e, h3_pc]; decide
  let r2 := rolF r1.1 r1.2
  have h4_a : m4.a = r2.1 := by rw [h3_a, h3_c] at h4_a_e; exact h4_a_e
  have h4_c : (m4.p &&& Flag.C != 0) = r2.2 := by
    rw [h3_a, h3_c] at h4_p_e; rw [h4_p_e, setNZ_C_pres, setFlag_C_test]
  obtain ⟨m5, hm5⟩ : ∃ m5, (cpuTick.run m4).2 = m5 := ⟨_, rfl⟩
  obtain ⟨h5_pc_e, h5_a_e, _, _, _, _, h5_ram, h5_lc⟩ :=
    step_ral_acc m4 h4_lc (by rw [h4_pc]; decide) (by rw [h4_pc]; decide) (by rw [h4_pc]; exact hb5)
  rw [hm5] at h5_pc_e h5_a_e h5_ram h5_lc
  have h5_pc : m5.pc = 0x9C9A := by rw [h5_pc_e, h4_pc]; decide
  let r3 := rolF r2.1 r2.2
  have h5_a : m5.a = r3.1 := by rw [h4_a, h4_c] at h5_a_e; exact h5_a_e
  have h5_le : m5.a.toNat ≤ 3 := by rw [h5_a]; exact rol3_le_3 n.a
  obtain ⟨m6, hm6⟩ : ∃ m6, (cpuTick.run m5).2 = m6 := ⟨_, rfl⟩
  obtain ⟨h6_pc_e, h6_a, _, _, h6_p, _, h6_ram, h6_lc⟩ :=
    step_cmp_imm m5 h5_lc (by rw [h5_pc]; decide) (by rw [h5_pc]; decide) (by rw [h5_pc]; exact hb6)
  rw [hm6] at h6_pc_e h6_a h6_p h6_ram h6_lc
  have h6_pc : m6.pc = 0x9C9C := by rw [h6_pc_e, h5_pc]; decide
  have h6_op : romByteAt (m5.pc + 1) = 0x03 := by
    rw [h5_pc, show (0x9C9A : UInt16) + 1 = 0x9C9B by decide]; exact hb7
  obtain ⟨m7, hm7⟩ : ∃ m7, (cpuTick.run m6).2 = m7 := ⟨_, rfl⟩
  have hop7 : opTable[(romByteAt m6.pc).toNat]! = (.BNE, .rel) := by rw [h6_pc, hb8]; exact opTable_0xD0
  obtain ⟨h7_pc_e, h7_a, _, _, _, _, h7_ram, h7_lc⟩ :=
    step_branch m6 h6_lc (by rw [h6_pc]; decide) (by rw [h6_pc]; decide)
      (by rw [h6_pc]; decide) .BNE rfl hop7
  rw [hm7] at h7_pc_e h7_a h7_ram h7_lc
  have h7_rel : romByteAt (m6.pc + 1) = 0x05 := by
    rw [h6_pc, show (0x9C9C : UInt16) + 1 = 0x9C9D by decide]; exact hb9
  have h7_bc : BranchCond .BNE m6.p = !(m5.a == 0x03) := by
    dsimp only [BranchCond]; rw [h6_p, setNZ_Z_test, h6_op, cmp_z_iff]
  have h7_ram0 : m7.ram = n.ram :=
    h7_ram.trans (h6_ram.trans (h5_ram.trans (h4_ram.trans (h3_ram.trans (h2_ram.trans h1_ram)))))
  have htk7 : tickN 7 n = m7 := by
    rw [tickN_succ, hm1, tickN_succ, hm2, tickN_succ, hm3, tickN_succ, hm4,
        tickN_succ, hm5, tickN_succ, hm6, tickN_succ, hm7, tickN_zero]
  by_cases heq3 : m5.a = 0x03
  · have hbeq : (m5.a == 0x03) = true := beq_iff_eq.mpr heq3
    have h7_pc : m7.pc = 0x9C9E := by
      rw [h7_bc, hbeq, h6_pc] at h7_pc_e
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h7_pc_e
      exact h7_pc_e.trans (by decide)
    obtain ⟨m8, hm8⟩ : ∃ m8, (cpuTick.run m7).2 = m8 := ⟨_, rfl⟩
    have hw8 : romWordAt (m7.pc + 1) = 0x0743 := by rw [h7_pc]; exact hw_43
    obtain ⟨h8_pc_e, _, _, _, _, _, h8_ram, h8_lc⟩ :=
      step_sta_abw_ram m7 h7_lc (by rw [h7_pc]; decide) (by rw [h7_pc]; decide)
        (by rw [h7_pc]; decide) (by rw [h7_pc]; decide) (by rw [h7_pc]; exact hba) (by rw [hw8]; decide)
    rw [hm8] at h8_pc_e h8_ram h8_lc
    have h8_pc : m8.pc = 0x9CA1 := by rw [h8_pc_e, h7_pc]; decide
    have h8_sz : m8.ram.size = 2048 := by rw [h8_ram, ByteArray.size_set!, h7_ram0, hsz]
    obtain ⟨m9, hm9⟩ : ∃ m9, (cpuTick.run m8).2 = m9 := ⟨_, rfl⟩
    obtain ⟨h9_pc_e, h9_a_e, _, _, _, h9_ram, h9_lc⟩ :=
      step_lda_imm m8 h8_lc (by rw [h8_pc]; decide) (by rw [h8_pc]; decide) (by rw [h8_pc]; exact hbd)
    rw [hm9] at h9_pc_e h9_a_e h9_ram h9_lc
    have h9_pc : m9.pc = 0x9CA3 := by rw [h9_pc_e, h8_pc]; decide
    have h9_a : m9.a = 0 := by rw [h8_pc, show (0x9CA1 : UInt16) + 1 = 0x9CA2 by decide, hbe] at h9_a_e; exact h9_a_e
    have h9_sz : m9.ram.size = 2048 := by rw [h9_ram, h8_sz]
    obtain ⟨m10, hm10⟩ : ∃ m10, (cpuTick.run m9).2 = m10 := ⟨_, rfl⟩
    have hw10 : romWordAt (m9.pc + 1) = 0x0733 := by rw [h9_pc]; exact hw_33
    obtain ⟨h10_pc_e, _, _, _, _, _, h10_ram, h10_lc⟩ :=
      step_sta_abw_ram m9 h9_lc (by rw [h9_pc]; decide) (by rw [h9_pc]; decide)
        (by rw [h9_pc]; decide) (by rw [h9_pc]; decide) (by rw [h9_pc]; exact hbf) (by rw [hw10]; decide)
    rw [hm10] at h10_pc_e h10_ram h10_lc
    have h10_pc : m10.pc = 0x9CA6 := by rw [h10_pc_e, h9_pc]; decide
    have h10_ram' : m10.ram = m9.ram.set! 0x733 0 := by
      rw [h10_ram, hw10, h9_a]; exact congrArg (fun i : Nat => m9.ram.set! i 0) (by decide)
    have h10_sz : m10.ram.size = 2048 := by rw [h10_ram', ByteArray.size_set!, h9_sz]
    have h10_lt : (m10.ram.get! 0x733).toNat < 3 := by
      rw [h10_ram', ram_get!_set!_eq m9.ram h9_sz _ _ (by decide)]; decide
    have htk10 : tickN 10 n = m10 := by
      rw [show (10 : Nat) = 7 + 3 by rfl, tickN_add, htk7,
          tickN_succ, hm8, tickN_succ, hm9, tickN_succ, hm10, tickN_zero]
    refine ⟨10, Or.inr rfl, ?_⟩
    change (tickN 10 n).pc = 0x9CA6 ∧ _
    rw [htk10]
    exact ⟨h10_pc, h10_lt, h10_sz, h10_lc⟩
  · have hbeq : (m5.a == 0x03) = false := beq_false_of_ne heq3
    have h7_pc : m7.pc = 0x9CA3 := by
      rw [h7_bc, hbeq, h7_rel, h6_pc] at h7_pc_e
      simp only [Bool.not_false, ↓reduceIte] at h7_pc_e
      exact h7_pc_e.trans (by decide)
    have h7_a : m7.a = m5.a := h7_a.trans h6_a
    have hm5_lt : m5.a.toNat < 3 := by
      have hne : m5.a.toNat ≠ 3 := fun he => heq3 (UInt8.toNat.inj (he.trans (rfl : 3 = (0x03 : UInt8).toNat)))
      omega
    obtain ⟨m8, hm8⟩ : ∃ m8, (cpuTick.run m7).2 = m8 := ⟨_, rfl⟩
    have hw8 : romWordAt (m7.pc + 1) = 0x0733 := by rw [h7_pc]; exact hw_33
    obtain ⟨h8_pc_e, _, _, _, _, _, h8_ram, h8_lc⟩ :=
      step_sta_abw_ram m7 h7_lc (by rw [h7_pc]; decide) (by rw [h7_pc]; decide)
        (by rw [h7_pc]; decide) (by rw [h7_pc]; decide) (by rw [h7_pc]; exact hbf) (by rw [hw8]; decide)
    rw [hm8] at h8_pc_e h8_ram h8_lc
    have h8_pc : m8.pc = 0x9CA6 := by rw [h8_pc_e, h7_pc]; decide
    have h8_ram' : m8.ram = n.ram.set! 0x733 m5.a := by
      rw [h8_ram, hw8, h7_a, h7_ram0]; exact congrArg (fun i : Nat => n.ram.set! i m5.a) (by decide)
    have h8_sz : m8.ram.size = 2048 := by rw [h8_ram', ByteArray.size_set!, hsz]
    have h8_lt : (m8.ram.get! 0x733).toNat < 3 := by
      rw [h8_ram', ram_get!_set!_eq n.ram hsz _ _ (by decide)]; exact hm5_lt
    have htk8 : tickN 8 n = m8 := by
      rw [show (8 : Nat) = 7 + 1 by rfl, tickN_add, htk7, tickN_succ, hm8, tickN_zero]
    refine ⟨8, Or.inl rfl, ?_⟩
    change (tickN 8 n).pc = 0x9CA6 ∧ _
    rw [htk8]
    exact ⟨h8_pc, h8_lt, h8_sz, h8_lc⟩

theorem guard_965f_to_9664_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x965F)
    (hv : (n.ram.get! 0).toNat + (n.ram.get! 7).toNat < 47) :
    let m := Bounds.tickN 3 n
    m.pc = 0x9664 ∧ m.a.toNat < 47 ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨_, _, _, _, hs⟩ := romSlices_partC2
  have hb0 : romByteAt 0x965F = 0xA5 := romByteAt_slice_eq 0 hs (by decide) (by decide) rfl
  have hb1 : romByteAt 0x9660 = 0x00 := romByteAt_slice_eq 1 hs (by decide) (by decide) rfl
  have hb2 : romByteAt 0x9661 = 0x18 := romByteAt_slice_eq 2 hs (by decide) (by decide) rfl
  have hb3 : romByteAt 0x9662 = 0x65 := romByteAt_slice_eq 3 hs (by decide) (by decide) rfl
  have hb4 : romByteAt 0x9663 = 0x07 := romByteAt_slice_eq 4 hs (by decide) (by decide) rfl
  obtain ⟨m1, hm1⟩ : ∃ m1, (cpuTick.run n).2 = m1 := ⟨_, rfl⟩
  obtain ⟨h1_pc_e, h1_a_e, _, _, _, _, h1_ram, h1_lc⟩ :=
    step_lda_zpr n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb0)
  rw [hm1] at h1_pc_e h1_a_e h1_ram h1_lc
  have h1_pc : m1.pc = 0x9661 := by rw [h1_pc_e, hpc]; decide
  have h1_a : m1.a = n.ram.get! 0 := by
    rw [hpc, show (0x965F : UInt16) + 1 = 0x9660 by decide, hb1] at h1_a_e
    exact h1_a_e
  obtain ⟨m2, hm2⟩ : ∃ m2, (cpuTick.run m1).2 = m2 := ⟨_, rfl⟩
  obtain ⟨h2_pc_e, h2_a, _, _, h2_p, _, h2_ram, h2_lc⟩ :=
    step_clc m1 h1_lc (by rw [h1_pc]; decide) (by rw [h1_pc]; decide) (by rw [h1_pc]; exact hb2)
  rw [hm2] at h2_pc_e h2_a h2_p h2_ram h2_lc
  have h2_pc : m2.pc = 0x9662 := by rw [h2_pc_e, h1_pc]; decide
  have h2_c : (m2.p &&& Flag.C != 0) = false := by rw [h2_p, setFlag_C_test]
  obtain ⟨m3, hm3⟩ : ∃ m3, (cpuTick.run m2).2 = m3 := ⟨_, rfl⟩
  obtain ⟨h3_pc_e, h3_a_e, _, _, _, h3_ram, h3_lc⟩ :=
    step_adc_zpr m2 h2_lc (by rw [h2_pc]; decide) (by rw [h2_pc]; decide) (by rw [h2_pc]; exact hb3)
  rw [hm3] at h3_pc_e h3_a_e h3_ram h3_lc
  have h3_pc : m3.pc = 0x9664 := by rw [h3_pc_e, h2_pc]; decide
  have h3_op : romByteAt (m2.pc + 1) = 0x07 := by
    rw [h2_pc, show (0x9662 : UInt16) + 1 = 0x9663 by decide]; exact hb4
  have h3_a_val : m3.a = ((n.ram.get! 0).toUInt16 + (n.ram.get! 7).toUInt16 + 0).toUInt8 := by
    rw [h2_a, h1_a, h3_op, h2_ram, h1_ram, h2_c] at h3_a_e
    exact h3_a_e
  have h3_lt : m3.a.toNat < 47 := by
    rw [h3_a_val, UInt16.toNat_toUInt8, UInt16.toNat_add, UInt16.toNat_add,
        UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]
    have hz : (0 : UInt16).toNat = 0 := rfl
    rw [hz]
    omega
  have htk : tickN 3 n = m3 := by rw [tickN_succ, hm1, tickN_succ, hm2, tickN_succ, hm3, tickN_zero]
  change (tickN 3 n).pc = 0x9664 ∧ _
  rw [htk]
  exact ⟨h3_pc, h3_lt, h3_ram.trans (h2_ram.trans h1_ram), h3_lc⟩

#print axioms guard_bdb1_exec
#print axioms areaParser071FCert_true
#print axioms guard_92c8_exec_pos
#print axioms step_92bf_dec_exec
#print axioms cpuTick_preserves_071F_outside
#print axioms guard_c7a0_to_c7a8_exec
#print axioms guard_c882_to_c88f_exec
#print axioms guard_c905_to_c907_exec
#print axioms guard_c982_to_c987_exec
#print axioms guard_c26c_to_c27f_exec
#print axioms guard_9740_to_9743_exec
#print axioms writer_9c94_areaStyle_lt_3
#print axioms guard_965f_to_9664_exec

end NesMario.Proofs
