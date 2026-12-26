import NesMario.Proofs.ModeStateClosure
import NesMario.Proofs.PointerAndIndexInv

/-!
# Global No-ACE Bridge & Residual Closure (`GlobalNoAceBridge`)

Closes Wave 3 obligations from `notes/146-mode-closure-and-pointer-invariants.md`:

1. **Complete residual partition of `36 zpIdxLowSites + 2 absIdxLowZpSites`** (`lowIdxPartitionCert_true`):
   - `zpIdxLowBase15Sites` (18 PCs, `base = 0x0F`): safe whenever `X ≤ 13`.
   - `zpIdxLowBase16Sites` (16 PCs, `base = 0x16`): safe whenever `X ≤ 6`.
   - `zpIdxLowLoopSites` (2 PCs: `$C412` `STA $01,X` and `$EFA9` `STA $02,X`): safe whenever `X ≤ 12` /
     `X ≤ 11`, with symbolic loop-entry proofs `loop_c40d_entry_exec` (`X = 2`) and
     `loop_efa4_entry_exec` (`X = 5`).
   - `absIdxLowZpSites` (2 PCs: `$C583` `STA $000F,Y` and `$CF4A` `STA $0001,Y`): safe whenever
     `Y ≤ 13` / `Y ≤ 12`, with symbolic loop-entry proof `loop_cf45_entry_exec` (`Y = 2`).
   - **`all376_indexed_safe_of_slot_bounds`**: whenever `X ≤ 5` and `Y ≤ 12`, **all 313/313 ZP-indexed
     and all 63/63 abs-indexed stores (`376/376`)** miss all 5 mode/state RAM bytes.
2. **Remaining 8 direct writers of `ObjectOffset` (`$0008`)**:
   - Together with `PointerAndIndexInv.writer_0008_nine_small_exec` (9/17), covers **17/17** direct
     writers of `$0008`:
     - `writer_9641_and7_0008_exec` (`AND #$07; STA $08` → unconditional `≤ 7`),
     - `writer_bb96_0008_exec` (`LDX #$08; STX $08` → unconditional `= 8`, confirming `$08 ≤ 6` is
       loop-local, not global),
     - `writer_b664_b669_to_b689_exec` (`$B664: LDX #$00; JSR $B689`, `$B669: LDX #$01; JSR $B689`,
       certified sole callers in `cfgEdges` via `b689CallerCert_true` → unconditional `≤ 1`),
     - `writer_af23_dex_0008_exec` (`1 ≤ X ≤ 6 → $08 ≤ 5`),
     - `writer_stx_0008_exec` (`$B689, $BB7B, $CFF5`, `X ≤ 6 → $08 ≤ 6`),
     - `writer_d1a6_stx_0008_exec` (`LDX $06CF; STX $08`, `ram[0x6CF] ≤ 6 → $08 ≤ 6`),
     - `writer_d1b2_pla_0008_exec` (`PLA; STA $08`, saved stack byte `≤ 6 → $08 ≤ 6`).
3. **Extra ZP pointer high-byte direct writers (`$01` and `$07`)**:
   - `writer_80be_01_vram_exec` (`VRAM_AddrTable_High`, `X < 19 → $01 ∈ {0x03, 0x8C, 0x8D}`),
   - `writer_8972_01_and1f_exec` (`AND #$1F; STA $01` → unconditional `≤ 0x1F`),
   - `writer_ebaf_01_table_exec` (`LDA $E73F,X; STA $01` → unconditional for **all** `X : UInt8`,
     zero `0x3F/0x40` hits across all 256 bytes `$E73F..$E83E`),
   - `writer_cea5_01_table_exec` (`LDA $CCC7,Y; STA $01`, `Y < 64 → $01 ∉ {0x3F, 0x40}`),
   - `writer_8721_01_inc_exec` (`INC $01`, `$01 ∉ {0x3E, 0x3F} → $01' ∉ {0x3F, 0x40}`),
   - `writer_9bc0_07_and0f_exec` (`AND #$0F; STA $07` → unconditional `≤ 0x0F`),
   - `writer_b6fc_07_and01_exec` (`AND #$01; STA $07` → unconditional `≤ 0x01`),
   - `writer_dec_07_three_exec` (`$E380, $E702, $EFE7: DEC $07`, `$07 ∉ {0x40, 0x41} → $07' ∉ {0x3F, 0x40}`).
   - Raises `$01` coverage to **12/33** and `$07` coverage to **19/31** (counting `$90D2` in `IndirectSafety`).
4. **Unified top-level `GlobalSafeInv`, `globalSafeInv_boot`, `GlobalResidual`, & `globalSafeInv_step_of_residuals`**:
   - Joins `StackStepClosure`, `DispatchGuards`, `DispatchClosure`, `IndirectSafety`,
     `ModeDispatchGuards`, `ModeStateClosure`, and `PointerAndIndexInv` into one invariant + one
     single-step preservation theorem + one `k`-tick inductive corollary from `smbBootState`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 400000
set_option Elab.async false

namespace NesMario.Proofs

open NesMario NesMario.Static NesMario.Bounds

/-! ## Section 1: Residual Partition of `36 zpIdxLowSites` + `2 absIdxLowZpSites` (`376/376`) -/

private def zpBaseG (pc : UInt16) : Nat := (romByteAt (pc + 1)).toNat

/-- 18/36 `zpIdxLowSites` with `base = 0x0F`: safe against all 5 mode/state bytes whenever `X ≤ 13`. -/
def zpIdxLowBase15Sites : List UInt16 :=
  zpIdxLowSites.filter fun pc => zpBaseG pc == 0x0F

/-- 16/36 `zpIdxLowSites` with `base = 0x16`: safe against all 5 mode/state bytes whenever `X ≤ 6`. -/
def zpIdxLowBase16Sites : List UInt16 :=
  zpIdxLowSites.filter fun pc => zpBaseG pc == 0x16

/-- 2/36 `zpIdxLowSites` loop writes (`$C412: STA $01,X`, `$EFA9: STA $02,X`): safe if `X ≤ 12` / `X ≤ 11`. -/
def zpIdxLowLoopSites : List UInt16 := [0xC412, 0xEFA9]

def checkLowIdxPartition : Bool :=
  zpIdxLowBase15Sites.length == 18 &&
  zpIdxLowBase16Sites.length == 16 &&
  zpIdxLowSites.all (fun pc =>
    (staticMode pc == .zxw || staticMode pc == .zxr) &&
    (zpIdxLowBase15Sites.contains pc || zpIdxLowBase16Sites.contains pc ||
     zpIdxLowLoopSites.contains pc)) &&
  zpIdxLowBase15Sites.all (fun pc => romByteAt (pc + 1) == 0x0F) &&
  zpIdxLowBase16Sites.all (fun pc => romByteAt (pc + 1) == 0x16) &&
  romByteAt (0xC412 + 1) == 0x01 && staticMode 0xC412 == .zxw &&
  romByteAt (0xEFA9 + 1) == 0x02 && staticMode 0xEFA9 == .zxw &&
  romWordAt (0xC583 + 1) == 0x000F && staticMode 0xC583 == .ayw &&
  romWordAt (0xCF4A + 1) == 0x0001 && staticMode 0xCF4A == .ayw &&
  absIdxLowZpSites == [0xC583, 0xCF4A]

theorem lowIdxPartitionCert_true : checkLowIdxPartition = true := by
  native_decide

def checkAywMaxBase : Bool :=
  romByteAt (0xB724 + 1) == 0xE4 &&
  romByteAt (0xB748 + 1) == 0xE4 &&
  absIdxHighSites.all (fun pc => staticMode pc != .ayw || decide ((romWordAt (pc + 1)).toNat ≤ 0x07D7)) &&
  absIdxMid2Sites.all (fun pc => staticMode pc != .ayw) &&
  absIdxMid1Sites.all (fun pc => staticMode pc != .ayw || decide ((romWordAt (pc + 1)).toNat ≤ 0x06AE))

theorem aywMaxBaseCert_true : checkAywMaxBase = true := by
  native_decide

private theorem mode_eq_g {a b : Mode} (h : (a == b) = true) : a = b := by
  cases b <;> cases a <;> first | rfl | contradiction

private theorem mode_ne_g {a b : Mode} (h : (a != b) = true) : a ≠ b := by
  intro he; subst he; cases a <;> contradiction

private theorem op_pair_eq_g {a b : Mn} {c d : Mode}
    (ha : (a == b) = true) (hc : (c == d) = true) : (a, c) = (b, d) := by
  have h1 : a = b := by cases b <;> cases a <;> first | rfl | contradiction
  exact Prod.ext h1 (mode_eq_g hc)

/-- Per-site index bounds covering all 36 `zpIdxLowSites` and both `absIdxLowZpSites`. -/
def LowIdxSlotBounds (n : Nes) : Prop :=
  (n.pc ∈ zpIdxLowBase15Sites → n.x.toNat ≤ 13) ∧
  (n.pc ∈ zpIdxLowBase16Sites → n.x.toNat ≤ 6) ∧
  (n.pc = 0xC412 → n.x.toNat ≤ 12) ∧
  (n.pc = 0xEFA9 → n.x.toNat ≤ 11) ∧
  (n.pc = 0xC583 → n.y.toNat ≤ 13) ∧
  (n.pc = 0xCF4A → n.y.toNat ≤ 12)

/-- Discharges **all 36/36** `zpIdxLowSites` against all 5 mode/state bytes. -/
theorem zpIdxLow36_safe_of_bounds (n : Nes) (h : StackInv n)
    (hmem : n.pc ∈ zpIdxLowSites) (hb : LowIdxSlotBounds n) :
    let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
    ta < 0x2000 → ∀ t ∈ modeStateAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat := by
  intro ta _ t ht
  have hpc := stackInv_pc_rom n h
  have hend := stackInv_pc_end_lt n h
  have hprg := h.1
  have hc := lowIdxPartitionCert_true; dsimp only [checkLowIdxPartition] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hall := List.all_eq_true.mp hc.1.1.1.1.1.1.1.1.1.1.1.2 n.pc hmem
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hall
  have hmode : staticMode n.pc = .zxw ∨ staticMode n.pc = .zxr := by
    rcases hall.1 with h1 | h1
    · exact Or.inl (by cases hm0 : staticMode n.pc <;> rw [hm0] at h1 <;> first | rfl | exact absurd h1 (by decide))
    · exact Or.inr (by cases hm0 : staticMode n.pc <;> rw [hm0] at h1 <;> first | rfl | exact absurd h1 (by decide))
  have hta : ta = (romByteAt (n.pc + 1) + n.x).toUInt16 := by
    dsimp [ta]
    rcases hmode with h1 | h1
    · rw [h1]; exact postFetch_addr_zxw_ta n hprg hpc (by simpa [h1] using hend)
    · rw [h1]; exact postFetch_addr_zxr_ta n hprg hpc (by simpa [h1] using hend)
  have hmask : (ta &&& 0x7FF).toNat = ((romByteAt (n.pc + 1)).toNat + n.x.toNat) % 256 := by
    rw [hta, ModeStep.u8_toUInt16_and_7FF, UInt8.toNat_add]
  have hrange : (romByteAt (n.pc + 1)).toNat + n.x.toNat < 0x1D ∧
      (romByteAt (n.pc + 1)).toNat + n.x.toNat ≠ 0x0E := by
    rcases hall.2 with (hm15 | hm16) | hml
    · have hb15 : romByteAt (n.pc + 1) = 0x0F :=
        beq_iff_eq.mp (List.all_eq_true.mp hc.1.1.1.1.1.1.1.1.1.1.2 n.pc hm15)
      have hx := hb.1 hm15; rw [hb15]; change 0x0F + _ < _ ∧ 0x0F + _ ≠ _; omega
    · have hb16 : romByteAt (n.pc + 1) = 0x16 :=
        beq_iff_eq.mp (List.all_eq_true.mp hc.1.1.1.1.1.1.1.1.1.2 n.pc hm16)
      have hx := hb.2.1 hm16; rw [hb16]; change 0x16 + _ < _ ∧ 0x16 + _ ≠ _; omega
    · simp only [zpIdxLowLoopSites, List.mem_cons, List.not_mem_nil, or_false] at hml
      rcases hml with heq | heq
      · have h01 : romByteAt (n.pc + 1) = 0x01 := by rw [heq]; exact hc.1.1.1.1.1.1.1.1.2
        have hx := hb.2.2.1 heq; rw [h01]; change 0x01 + _ < _ ∧ 0x01 + _ ≠ _; omega
      · have h02 : romByteAt (n.pc + 1) = 0x02 := by rw [heq]; exact hc.1.1.1.1.1.1.2
        have hx := hb.2.2.2.1 heq; rw [h02]; change 0x02 + _ < _ ∧ 0x02 + _ ≠ _; omega
  rw [hmask]
  simp only [modeStateAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · change _ ≠ 0x770; omega
  · change _ ≠ 0x772; omega
  · change _ ≠ 0x73C; omega
  · change _ ≠ 0x00E; omega
  · change _ ≠ 0x01D; omega

/-- Discharges **both 2/2** `absIdxLowZpSites` (`$C583`, `$CF4A`) against all 5 mode/state bytes. -/
theorem absIdxLow2_safe_of_bounds (n : Nes) (h : StackInv n)
    (hmem : n.pc ∈ absIdxLowZpSites) (hb : LowIdxSlotBounds n) :
    let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
    ta < 0x2000 → ∀ t ∈ modeStateAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat := by
  intro ta _ t ht
  have hpc := stackInv_pc_rom n h
  have hend := stackInv_pc_end_lt n h
  have hprg := h.1
  have hc := lowIdxPartitionCert_true; dsimp only [checkLowIdxPartition] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rw [hc.2] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hval : (ta &&& 0x7FF).toNat < 0x1D ∧ (ta &&& 0x7FF).toNat ≠ 0x0E := by
    rcases hmem with heq | heq
    · have hm : staticMode n.pc = .ayw := by rw [heq]; exact mode_eq_g hc.1.1.1.2
      have hw : romWordAt (n.pc + 1) = 0x000F := by rw [heq]; exact hc.1.1.1.1.2
      have hy := hb.2.2.2.2.1 heq
      have hta : ta = 0x000F + n.y.toUInt16 := by
        dsimp [ta]; rw [hm, postFetch_addr_absY_ta n .ayw (Or.inl rfl) hprg hpc (by simpa [hm] using hend), hw]
      rw [hta, UInt16.toNat_and, UInt16.toNat_add, UInt8.toNat_toUInt16]
      change ((0x0F + n.y.toNat) % 65536) &&& (2 ^ 11 - 1) < _ ∧
             ((0x0F + n.y.toNat) % 65536) &&& (2 ^ 11 - 1) ≠ _
      rw [Nat.and_two_pow_sub_one_eq_mod _ 11]; omega
    · have hm : staticMode n.pc = .ayw := by rw [heq]; exact mode_eq_g hc.1.2
      have hw : romWordAt (n.pc + 1) = 0x0001 := by rw [heq]; exact hc.1.1.2
      have hy := hb.2.2.2.2.2 heq
      have hta : ta = 0x0001 + n.y.toUInt16 := by
        dsimp [ta]; rw [hm, postFetch_addr_absY_ta n .ayw (Or.inl rfl) hprg hpc (by simpa [hm] using hend), hw]
      rw [hta, UInt16.toNat_and, UInt16.toNat_add, UInt8.toNat_toUInt16]
      change ((0x01 + n.y.toNat) % 65536) &&& (2 ^ 11 - 1) < _ ∧
             ((0x01 + n.y.toNat) % 65536) &&& (2 ^ 11 - 1) ≠ _
      rw [Nat.and_two_pow_sub_one_eq_mod _ 11]; omega
  simp only [modeStateAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · change _ ≠ 0x770; omega
  · change _ ≠ 0x772; omega
  · change _ ≠ 0x73C; omega
  · change _ ≠ 0x00E; omega
  · change _ ≠ 0x01D; omega

/-- Sharp unified theorem: whenever `X ≤ 5` and `Y ≤ 12`, **all 376/376** indexed mode/state
stores (313/313 ZP-indexed + 63/63 abs-indexed) miss all 5 mode/state RAM bytes. -/
theorem modeStateResidualIdxSafe_of_lowBounds (n : Nes) (h : StackInv n)
    (hhi : (n.pc ∈ zpIdxMidSites ∨ n.pc ∈ zpIdxHighSites) → (romByteAt (n.pc + 1)).toNat + n.x.toNat < 0x100)
    (habs : AbsIdxRangeOk n)
    (hlow : LowIdxSlotBounds n)
    (hiyw : n.pc ∈ highStackIywSites →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ modeStateAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat) :
    ModeStateResidualIdxSafe n := by
  refine ⟨hhi, habs, fun hor => ?_⟩
  change ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta < 0x2000 →
    ∀ t ∈ modeStateAddrs, ((((addr (staticMode n.pc)).run (fetch.run n).2).2.ta) &&& 0x7FF).toNat ≠ t.toNat
  rcases hor with hz | ha | hi
  · exact zpIdxLow36_safe_of_bounds n h hz hlow
  · exact absIdxLow2_safe_of_bounds n h ha hlow
  · exact hiyw hi

theorem all376_indexed_safe_of_slot_bounds (n : Nes) (h : StackInv n)
    (hx : n.x.toNat ≤ 5) (hy : n.y.toNat ≤ 12)
    (hiyw : n.pc ∈ highStackIywSites →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ modeStateAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat) :
    ModeStateResidualIdxSafe n := by
  have hpart := indexedPartitionCert_true; dsimp only [checkIndexedPartition] at hpart
  simp only [Bool.and_eq_true, beq_iff_eq] at hpart
  have hayw := aywMaxBaseCert_true; dsimp only [checkAywMaxBase] at hayw
  simp only [Bool.and_eq_true, beq_iff_eq] at hayw
  refine modeStateResidualIdxSafe_of_lowBounds n h ?_ ?_ ?_ hiyw
  · intro hm
    rcases hm with hmid | hhigh
    · have hf := (List.mem_filter.mp hmid).2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      have hle : (romByteAt (n.pc + 1)).toNat ≤ 0xDF := hf.2; omega
    · rw [hpart.1.1.1.1.1.1.1.1.1.1.2] at hhigh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hhigh
      rcases hhigh with heq | heq
      · rw [heq, hayw.1.1.1.1]; change 0xE4 + _ < 0x100; omega
      · rw [heq, hayw.1.1.1.2]; change 0xE4 + _ < 0x100; omega
  · refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
    · dsimp [absIdxReg]
      split
      · rename_i hmy
        have hh := List.all_eq_true.mp hayw.1.1.2 n.pc hm
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
        rcases hh with hne | hle
        · exact absurd (mode_eq_g hmy) (mode_ne_g hne)
        · omega
      · have hh := List.all_eq_true.mp hpart.1.1.1.1.1.1.2 n.pc hm
        simp only [decide_eq_true_eq] at hh; change (romWordAt (n.pc + 1)).toNat ≤ 0x07DD at hh; omega
    · dsimp [absIdxReg]
      split
      · rename_i hmy
        have hh := List.all_eq_true.mp hayw.1.2 n.pc hm
        exact absurd (mode_eq_g hmy) (mode_ne_g hh)
      · have hh := List.all_eq_true.mp hpart.1.1.1.1.2 n.pc hm
        simp only [decide_eq_true_eq] at hh; change (romWordAt (n.pc + 1)).toNat ≤ 0x0761 at hh; omega
    · dsimp [absIdxReg]
      split
      · rename_i hmy
        have hh := List.all_eq_true.mp hayw.2 n.pc hm
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
        rcases hh with hne | hle
        · exact absurd (mode_eq_g hmy) (mode_ne_g hne)
        · omega
      · have hh := List.all_eq_true.mp hpart.1.1.2 n.pc hm
        simp only [decide_eq_true_eq] at hh; change (romWordAt (n.pc + 1)).toNat ≤ 0x0736 at hh; omega
  · exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega,
           fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

private theorem romSlice_loops_cert :
    ModeStep.romSliceEq 0xC40D [0xA2, 0x02, 0xB9, 0x98, 0xC3, 0x95, 0x01] &&
    ModeStep.romSliceEq 0xEFA4 [0xA2, 0x05, 0xBD, 0x9E, 0xEF, 0x95, 0x02] &&
    ModeStep.romSliceEq 0xCF45 [0xA0, 0x02, 0xB9, 0x25, 0xCF, 0x99, 0x01, 0x00] := by
  native_decide

/-- Loop entry proofs for `$C412` (`X = 2`), `$EFA9` (`X = 5`), and `$CF4A` (`Y = 2`). -/
theorem loop_entries_c40d_efa4_cf45_exec (n : Nes) (hc : LocalClean n)
    (_hsite : n.pc = 0xC40D ∨ n.pc = 0xEFA4 ∨ n.pc = 0xCF45) :
    let m := Bounds.tickN 1 n
    (n.pc = 0xC40D → m.pc = 0xC40F ∧ m.x = 2) ∧
    (n.pc = 0xEFA4 → m.pc = 0xEFA6 ∧ m.x = 5) ∧
    (n.pc = 0xCF45 → m.pc = 0xCF47 ∧ m.y = 2) := by
  have hs := romSlice_loops_cert; simp only [Bool.and_eq_true] at hs
  rw [tickN_succ, tickN_zero]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨p1, _, x1, _, _, _, _⟩ :=
      ModeStep.step_ldx_imm n hc (by rw [h]; decide) (by rw [h]; decide)
        (by rw [h]; exact ModeStep.romByteAt_of_slice hs.1.1 0 (by decide))
    exact ⟨by rw [p1, h]; decide, by rw [x1, h]; exact ModeStep.romByteAt_of_slice hs.1.1 1 (by decide)⟩
  · obtain ⟨p1, _, x1, _, _, _, _⟩ :=
      ModeStep.step_ldx_imm n hc (by rw [h]; decide) (by rw [h]; decide)
        (by rw [h]; exact ModeStep.romByteAt_of_slice hs.1.2 0 (by decide))
    exact ⟨by rw [p1, h]; decide, by rw [x1, h]; exact ModeStep.romByteAt_of_slice hs.1.2 1 (by decide)⟩
  · obtain ⟨p1, _, _, y1, _, _, _⟩ :=
      ModeStep.step_ldy_imm n hc (by rw [h]; decide) (by rw [h]; decide)
        (by rw [h]; exact ModeStep.romByteAt_of_slice hs.2 0 (by decide))
    exact ⟨by rw [p1, h]; decide, by rw [y1, h]; exact ModeStep.romByteAt_of_slice hs.2 1 (by decide)⟩

/-! ## Section 2: Local 1-Tick Helpers & Remaining 8 Direct Writers of `ObjectOffset` (`$0008`) -/

private theorem ppu3pre_frozen_g (n : Nes) : (ppu3pre n).frozen = n.frozen := by
  rw [ppu3pre, Ppu_tick_frozen, Ppu_tick_frozen]
private theorem ppu3pre_dmaPending_g (n : Nes) : (ppu3pre n).dmaPending = n.dmaPending := by
  rw [ppu3pre, Ppu_tick_dmaPending, Ppu_tick_dmaPending]

private theorem busRead_frozen_ne_g (n : Nes) (hd : n.dmaPending = false) (a : UInt16) (ha : a ≠ 0x4015) :
    (busRead n a).1.frozen = n.frozen := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_frozen]
    have h1 := readCpu_frozen_ne (ppu3pre (apuTick n)) a ha; rw [hrc] at h1
    simpa [ppu3pre_frozen_g, apuTick] using h1

private theorem busRead_dmaPending_pres_g (n : Nes) (hd : n.dmaPending = false) (a : UInt16) :
    (busRead n a).1.dmaPending = false := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_dmaPending]
    have h1 := readCpu_dmaPending (ppu3pre (apuTick n)) a; rw [hrc] at h1
    simpa [ppu3pre_dmaPending_g, apuTick, hd] using h1

private theorem fetch_clean_g (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hf : n.frozen = false) (hd : n.dmaPending = false) :
    (fetch.run n).1 = romByteAt n.pc ∧ (fetch.run n).2.pc = n.pc + 1 ∧
    (fetch.run n).2.prg = smbPrg ∧ (fetch.run n).2.frozen = false ∧
    (fetch.run n).2.dmaPending = false := by
  refine ⟨fetch_eq_romByteAt n hpc hprg, fetch_run_pc n, (fetch_run_prg n).trans hprg, ?_, ?_⟩
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.frozen = false
    rw [busRead_frozen_ne_g { n with pc := n.pc + 1 } hd n.pc (ModeStep.ne_4015_of_ge_8000 hpc)]; exact hf
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.dmaPending = false
    exact busRead_dmaPending_pres_g { n with pc := n.pc + 1 } hd n.pc

private theorem rawWrite_frozen_ne_g (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4015) :
    (rawWrite n a v).frozen = n.frozen := by
  rw [rawWrite]; dsimp [poll]; rw [Ppu_tick_frozen, writeCpu_frozen_ne _ a v ha, ppu3pre_frozen_g]; rfl

private theorem rawWrite_dmaPending_ne_g (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4014) :
    (rawWrite n a v).dmaPending = n.dmaPending := by
  rw [rawWrite]; dsimp [poll]; rw [Ppu_tick_dmaPending, writeCpu_dmaPending_ne _ a v ha, ppu3pre_dmaPending_g]; rfl

private def extraOpSpecs : List (UInt8 × Mn × Mode) :=
  [(0xCA, .DEX, .imp), (0xBD, .LDA, .axr), (0xAE, .LDX, .abr), (0xC6, .DEC, .zpr)]

private theorem extraOpSpecs_cert :
    (extraOpSpecs.all fun (opc, mn, md) =>
      opTable[opc.toNat]!.fst == mn && opTable[opc.toNat]!.snd == md) = true := by
  native_decide

private theorem extraOpTable_of_mem {opc : UInt8} {mn : Mn} {md : Mode}
    (hm : (opc, mn, md) ∈ extraOpSpecs) :
    opTable[opc.toNat]! = (mn, md) := by
  have h := List.all_eq_true.mp extraOpSpecs_cert (opc, mn, md) hm
  simp only [Bool.and_eq_true] at h
  rcases hp : opTable[opc.toNat]! with ⟨x, y⟩
  rw [hp] at h
  exact op_pair_eq_g h.1 h.2

private theorem step_dec_zpr_g (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hsz : n.ram.size = 2048) (hb : romByteAt n.pc = 0xC6) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧
    n'.ram = n.ram.set! (romByteAt (n.pc + 1)).toNat (n.ram.get! (romByteAt (n.pc + 1)).toNat - 1) ∧
    LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.DEC, .zpr) := by
    rw [hb]; exact extraOpTable_of_mem (by simp [extraOpSpecs])
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_g n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  obtain ⟨zp, s2, hf2⟩ : ∃ z s, fetch.run s0 = (z, s) := ⟨_, _, rfl⟩
  have h2 := fetch_clean_g s0 h1.2.2.1 (by rw [h1.2.1]; exact hpc1) h1.2.2.2.1 h1.2.2.2.2; rw [hf2] at h2; dsimp only at h2
  have hlt := ModeStep.u8_toUInt16_lt_2000 zp
  have hop' : opTable[o1.toNat]! = (.DEC, .zpr) := by rw [h1.1]; exact hop
  have hs1_eq : ((addr .zpr).run s0).2 =
      { (busRead { s2 with ta := zp.toUInt16 } zp.toUInt16).1 with
        rm := (busRead { s2 with ta := zp.toUInt16 } zp.toUInt16).2 } := by
    change ((do let z ← fetch; setTa z.toUInt16; let a ← getTa; rdM a).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; dsimp only
    dsimp [setTa, getTa, rdM, rd, setRm]
    simp only [StateT.run_modifyGet, pureId]
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by
    rw [hf1]; dsimp only; rw [hop']; intro _
    exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
      by rw [hs1_eq]; dsimp only; rw [busRead_ta]; exact ModeStep.isPpuCtrl_of_lt_2000 hlt⟩)))
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop'] at hstep; dsimp only at hstep
  obtain ⟨s1, hs1⟩ : ∃ x, ((addr .zpr).run s0).2 = x := ⟨_, rfl⟩
  have hta : s1.ta = zp.toUInt16 := by rw [← hs1, hs1_eq]; dsimp only; exact busRead_ta _ _
  have hzp_eq : zp = romByteAt (n.pc + 1) := by rw [h2.1, h1.2.1]
  have hs1_ram : s1.ram = n.ram := by
    rw [← hs1, hs1_eq]; dsimp only; rw [busRead_ram]
    have := fetch_run_ram s0; rw [hf2] at this; exact this.trans (by have := fetch_run_ram n; rw [hf1] at this; exact this)
  have hs1_rm : s1.rm = n.ram.get! zp.toNat := by
    rw [← hs1, hs1_eq]; dsimp only
    have hv := rd_ram_val { s2 with ta := zp.toUInt16 } zp.toUInt16 hlt
    change (rd zp.toUInt16 |>.run { s2 with ta := zp.toUInt16 }).1 = _
    rw [hv, ModeStep.u8_toUInt16_and_7FF]
    have := fetch_run_ram s0; rw [hf2] at this
    exact congrArg (fun b : ByteArray => b.get! zp.toNat) (this.trans (by have := fetch_run_ram n; rw [hf1] at this; exact this))
  have hs1_pc : s1.pc = n.pc + 2 := by
    rw [← hs1, hs1_eq]; dsimp only; rw [busRead_pc, h2.2.1, h1.2.1, UInt16.add_assoc]; rfl
  have hs1_fz : s1.frozen = false := by
    rw [← hs1, hs1_eq]; dsimp only
    rw [busRead_frozen_ne_g { s2 with ta := zp.toUInt16 } h2.2.2.2.2 zp.toUInt16 (ModeStep.ne_4015_of_lt_2000 hlt)]
    exact h2.2.2.2.1
  have hs1_dp : s1.dmaPending = false := by
    rw [← hs1, hs1_eq]; dsimp only
    exact busRead_dmaPending_pres_g { s2 with ta := zp.toUInt16 } h2.2.2.2.2 zp.toUInt16
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hs1] at hstep; rw [hstep] at hprg' hq' ⊢
  have hrmw_ram := Bounds.rmw_ram_eq (fun v _ => (v - 1, none)) s1 (by rw [hs1_ram, hsz])
  let w1 := rawWrite s1 s1.ta s1.rm
  let w2 := { w1 with p := setNZ w1.p (s1.rm - 1), rm := s1.rm - 1 }
  have hrmw_eq : ((rmw (fun v _ => (v - 1, none))).run s1).2 = rawWrite w2 s1.ta (s1.rm - 1) := by
    dsimp [rmw, wr, modP, getTa, flag, setRm]
  have hrmw_pc : ((rmw (fun v _ => (v - 1, none))).run s1).2.pc = s1.pc := by
    rw [hrmw_eq, rawWrite_pc]; dsimp [w2, w1]; exact rawWrite_pc _ _ _
  have hrmw_fz : ((rmw (fun v _ => (v - 1, none))).run s1).2.frozen = false := by
    rw [hrmw_eq, rawWrite_frozen_ne_g _ _ _ (by rw [hta]; exact ModeStep.ne_4015_of_lt_2000 hlt)]
    dsimp [w2, w1]; rw [rawWrite_frozen_ne_g _ _ _ (by rw [hta]; exact ModeStep.ne_4015_of_lt_2000 hlt)]
    exact hs1_fz
  have hrmw_dp : ((rmw (fun v _ => (v - 1, none))).run s1).2.dmaPending = false := by
    rw [hrmw_eq, rawWrite_dmaPending_ne_g _ _ _ (by rw [hta]; exact ModeStep.ne_4014_of_lt_2000 hlt)]
    dsimp [w2, w1]; rw [rawWrite_dmaPending_ne_g _ _ _ (by rw [hta]; exact ModeStep.ne_4014_of_lt_2000 hlt)]
    exact hs1_dp
  have hex : ((exec .DEC).run s1).2 = ((rmw (fun v _ => (v - 1, none))).run s1).2 := by
    dsimp [exec]
  rw [hex] at hprg' hq' ⊢
  refine ⟨by rw [hrmw_pc, hs1_pc], ?_, hprg', hrmw_fz, hrmw_dp, hq'⟩
  rw [hrmw_ram, hta, ite_eq_left hlt]; dsimp only
  rw [ModeStep.u8_toUInt16_and_7FF, hs1_ram, hs1_rm, hzp_eq]

private theorem step_ldx_abr_ram_g (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0xAE) (hram : romWordAt (n.pc + 1) < 0x2000) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.x = n.ram.get! (romWordAt (n.pc + 1) &&& 0x7FF).toNat ∧
    n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDX, .abr) := by
    rw [hb]; exact extraOpTable_of_mem (by simp [extraOpSpecs])
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_g n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  obtain ⟨lo, s2, hf2⟩ : ∃ l s, fetch.run s0 = (l, s) := ⟨_, _, rfl⟩
  have h2 := fetch_clean_g s0 h1.2.2.1 (by rw [h1.2.1]; exact hpc1) h1.2.2.2.1 h1.2.2.2.2; rw [hf2] at h2; dsimp only at h2
  obtain ⟨hi, s3, hf3⟩ : ∃ h s, fetch.run s2 = (h, s) := ⟨_, _, rfl⟩
  have h3 := fetch_clean_g s2 h2.2.2.1
    (by rw [h2.2.1, h1.2.1, show n.pc + 1 + 1 = n.pc + 2 by rw [UInt16.add_assoc]; rfl]; exact hpc2)
    h2.2.2.2.1 h2.2.2.2.2; rw [hf3] at h3; dsimp only at h3
  have hw : (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) = romWordAt (n.pc + 1) := by
    have := postFetch_addr_abw_ta n hc.1 hpc0 (by simpa [modeLength] using hlt)
    rw [hf1] at this
    change ((do let l ← fetch; let h ← fetch; setTa (l.toUInt16 ||| (h.toUInt16 <<< 8))).run s0).2.ta = _ at this
    rw [StateT.run_bind, bindId, hf2] at this; dsimp only at this
    rw [StateT.run_bind, bindId, hf3] at this; dsimp only at this; exact this
  have hs1_eq : ((addr .abr).run s0).2 =
      { (busRead { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1))).1 with
        rm := (busRead { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1))).2 } := by
    change ((do let l ← fetch; let h ← fetch; setTa (l.toUInt16 ||| (h.toUInt16 <<< 8)); let a ← getTa; rdM a).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; dsimp only
    rw [StateT.run_bind, bindId, hf3]; dsimp only; rw [hw]
    dsimp [setTa, getTa, rdM, rd, setRm]
    simp only [StateT.run_modifyGet, pureId]
  have hop' : opTable[o1.toNat]! = (.LDX, .abr) := by rw [h1.1]; exact hop
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop']; intro hw'; cases hw')
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop'] at hstep; dsimp only at hstep
  have hs3_ram : s3.ram = n.ram := by
    have r3 := fetch_run_ram s2; rw [hf3] at r3
    have r2 := fetch_run_ram s0; rw [hf2] at r2
    have r1 := fetch_run_ram n; rw [hf1] at r1
    exact r3.trans (r2.trans r1)
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, hs1_eq] at hprg' hq' ⊢
  change (busRead { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1))).1.pc = _ ∧
    (busRead { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1))).2 = _ ∧
    (busRead { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1))).1.ram = _ ∧
    LocalClean { (busRead { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1))).1 with
      x := (busRead { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1))).2,
      p := setNZ (busRead { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1))).1.p
        (busRead { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1))).2,
      rm := (busRead { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1))).2 }
  have hpc_eq : (busRead { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1))).1.pc = n.pc + 3 := by
    rw [busRead_pc, h3.2.1, h2.2.1, h1.2.1, UInt16.add_assoc, UInt16.add_assoc]; rfl
  have hval : (busRead { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1))).2 =
      n.ram.get! (romWordAt (n.pc + 1) &&& 0x7FF).toNat := by
    change (rd (romWordAt (n.pc + 1)) |>.run { s3 with ta := romWordAt (n.pc + 1) }).1 = _
    rw [rd_ram_val _ _ hram]
    exact congrArg (fun b : ByteArray => b.get! (romWordAt (n.pc + 1) &&& 0x7FF).toNat) hs3_ram
  have hram_eq : (busRead { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1))).1.ram = n.ram := by
    rw [busRead_ram]; exact hs3_ram
  have hfz : (busRead { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1))).1.frozen = false := by
    rw [busRead_frozen_ne_g { s3 with ta := romWordAt (n.pc + 1) } h3.2.2.2.2 (romWordAt (n.pc + 1))
      (ModeStep.ne_4015_of_lt_2000 hram)]; exact h3.2.2.2.1
  have hdp : (busRead { s3 with ta := romWordAt (n.pc + 1) } (romWordAt (n.pc + 1))).1.dmaPending = false :=
    busRead_dmaPending_pres_g { s3 with ta := romWordAt (n.pc + 1) } h3.2.2.2.2 (romWordAt (n.pc + 1))
  exact ⟨hpc_eq, hval, hram_eq, hprg', hfz, hdp, hq'⟩

private theorem rdM_ta_g (x : Nes) (a : UInt16) : ((rdM a).run x).2.ta = x.ta := by
  dsimp [rdM, rd, setRm]; exact busRead_ta x a

private theorem rdM_rm_rom_g (x : Nes) (a : UInt16) (hxp : x.prg = smbPrg) (ha : a ≥ 0x8000) :
    ((rdM a).run x).2.rm = romByteAt a := by
  dsimp [rdM, setRm]
  change (rd a |>.run x).1 = romByteAt a
  exact rd_eq_romByteAt x a ha hxp

private theorem mAbsIdx_true_run_g (s0 : Nes) (lo hi : UInt8) (s2 s3 : Nes)
    (hf2 : fetch.run s0 = (lo, s2)) (hf3 : fetch.run s2 = (hi, s3))
    (tr : UInt16) (htr : tr = lo.toUInt16 + s0.x.toUInt16)
    (ta0 : UInt16) (hta0 : ta0 = (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8))
    (s4 : Nes) (hs4 : ((rdM ta0).run s3).2 = s4) :
    ((addr .axr).run s0).2 =
      if tr &&& (0xFF00 : UInt16) != 0 then
        ((rdM (ta0 + 0x100)).run { s4 with ta := ta0 + 0x100 }).2
      else { s4 with ta := ta0 } := by
  subst htr hta0 hs4
  have h1 : (addr .axr).run s0 = (mAbsIdx s0.x true).run s0 := by dsimp [addr]
  rw [h1]; dsimp [mAbsIdx, setTa]; simp only [hf2, hf3]
  cases ((lo.toUInt16 + s0.x.toUInt16) &&& (0xFF00 : UInt16) != 0)
  · simp
  · simp [StateT.run_bind, bindId, pureId]

private theorem step_lda_axr_rom_g (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0xBD) (hrom : romWordAt (n.pc + 1) ≥ 0x8000)
    (hnw : (romWordAt (n.pc + 1)).toNat + 256 < 65536) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.a = romByteAt (romWordAt (n.pc + 1) + n.x.toUInt16) ∧
    n'.x = n.x ∧ n'.y = n.y ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDA, .axr) := by
    rw [hb]; exact extraOpTable_of_mem (by simp [extraOpSpecs])
  have hge_a : romWordAt (n.pc + 1) + n.x.toUInt16 ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add, UInt8.toNat_toUInt16]
    have hg : 0x8000 ≤ (romWordAt (n.pc + 1)).toNat := UInt16.le_iff_toNat_le.mp hrom
    have hx := n.x.toNat_lt
    change 0x8000 ≤ ((romWordAt (n.pc + 1)).toNat + n.x.toNat) % 65536; omega
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_g n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  have hop' : opTable[o1.toNat]! = (.LDA, .axr) := by rw [h1.1]; exact hop
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop']; intro hw'; cases hw')
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop'] at hstep; dsimp only at hstep
  obtain ⟨s1, hs1⟩ : ∃ x, ((addr .axr).run s0).2 = x := ⟨_, rfl⟩
  rw [hs1] at hstep
  -- Use `postFetch_addr_absX_ta` + unfold `mAbsIdx` directly for `rm`, `pc`, `ram`, `frozen`, `dmaPending`:
  obtain ⟨lo, s2, hf2⟩ : ∃ l s, fetch.run s0 = (l, s) := ⟨_, _, rfl⟩
  have h2 := fetch_clean_g s0 h1.2.2.1 (by rw [h1.2.1]; exact hpc1) h1.2.2.2.1 h1.2.2.2.2; rw [hf2] at h2; dsimp only at h2
  obtain ⟨hi, s3, hf3⟩ : ∃ h s, fetch.run s2 = (h, s) := ⟨_, _, rfl⟩
  have h3 := fetch_clean_g s2 h2.2.2.1
    (by rw [h2.2.1, h1.2.1, show n.pc + 1 + 1 = n.pc + 2 by rw [UInt16.add_assoc]; rfl]; exact hpc2)
    h2.2.2.2.1 h2.2.2.2.2; rw [hf3] at h3; dsimp only at h3
  have hs3_x : s3.x = n.x := by
    have x3 := fetch_run_x s2; rw [hf3] at x3
    have x2 := fetch_run_x s0; rw [hf2] at x2
    have x1 := fetch_run_x n; rw [hf1] at x1
    exact x3.trans (x2.trans x1)
  have hs3_y : s3.y = n.y := by
    have y3 := fetch_run_y s2; rw [hf3] at y3
    have y2 := fetch_run_y s0; rw [hf2] at y2
    have y1 := fetch_run_y n; rw [hf1] at y1
    exact y3.trans (y2.trans y1)
  have hs3_ram : s3.ram = n.ram := by
    have r3 := fetch_run_ram s2; rw [hf3] at r3
    have r2 := fetch_run_ram s0; rw [hf2] at r2
    have r1 := fetch_run_ram n; rw [hf1] at r1
    exact r3.trans (r2.trans r1)
  have hs3_pc : s3.pc = n.pc + 3 := by rw [h3.2.1, h2.2.1, h1.2.1, UInt16.add_assoc, UInt16.add_assoc]; rfl
  have hta_eq : s1.ta = romWordAt (n.pc + 1) + n.x.toUInt16 := by
    rw [← hs1, show s0 = (fetch.run n).2 by rw [hf1]]
    exact postFetch_addr_absX_ta n .axr (Or.inr (Or.inl rfl)) hc.1 hpc0 (by simpa [modeLength] using hlt)
  have h_hi_ge : (((lo.toUInt16 + n.x.toUInt16) &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)) ≥ 0x8000 := by
    have hw : lo.toUInt16 ||| (hi.toUInt16 <<< 8) = romWordAt (n.pc + 1) := by
      have := postFetch_addr_abw_ta n hc.1 hpc0 (by simpa [modeLength] using hlt)
      rw [hf1] at this
      change ((do let l ← fetch; let h ← fetch; setTa (l.toUInt16 ||| (h.toUInt16 <<< 8))).run s0).2.ta = _ at this
      rw [StateT.run_bind, bindId, hf2] at this; dsimp only at this
      rw [StateT.run_bind, bindId, hf3] at this; dsimp only at this; exact this
    have hhi_val : hi.toNat = (romWordAt (n.pc + 1)).toNat / 256 := by
      rw [← hw, ModeStep.u16_lo_hi_toNat]; have := lo.toNat_lt; omega
    have hg : 0x8000 ≤ (romWordAt (n.pc + 1)).toNat := UInt16.le_iff_toNat_le.mp hrom
    have hhi_ge : 0x80 ≤ hi.toNat := by omega
    rw [ge_iff_le, UInt16.le_iff_toNat_le]
    have hlo_eq : ((lo.toUInt16 + n.x.toUInt16) &&& (0xFF : UInt16)) = (lo + n.x).toUInt16 := by
      apply UInt16.toNat.inj; rw [UInt16.toNat_and, UInt8.toNat_toUInt16, UInt8.toNat_add, UInt16.toNat_add, UInt8.toNat_toUInt16]
      change ((lo.toNat + n.x.toNat) % 65536) &&& (2 ^ 8 - 1) = (lo.toNat + n.x.toNat) % 256
      rw [Nat.and_two_pow_sub_one_eq_mod _ 8]; have := lo.toNat_lt; have := n.x.toNat_lt; omega
    rw [hlo_eq, ModeStep.u16_lo_hi_toNat]; change 0x8000 ≤ _ + hi.toNat * 256; omega
  have hmid : ∀ (x : Nes) (ta0 : UInt16),
      x.prg = smbPrg → x.frozen = false → x.dmaPending = false → ta0 ≥ 0x8000 →
      let z := ((rdM ta0).run x).2
      z.pc = x.pc ∧ z.x = x.x ∧ z.y = x.y ∧ z.ram = x.ram ∧
      z.prg = smbPrg ∧ z.frozen = false ∧ z.dmaPending = false := by
    intro x ta0 hxp hxf hxd hta0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact busRead_pc x ta0
    · exact busRead_x x ta0
    · exact busRead_y x ta0
    · exact busRead_ram x ta0
    · change (busRead x ta0).1.prg = smbPrg; rw [busRead_prg, hxp]
    · change (busRead x ta0).1.frozen = false
      rw [busRead_frozen_ne_g x hxd ta0 (ModeStep.ne_4015_of_ge_8000 hta0)]; exact hxf
    · change (busRead x ta0).1.dmaPending = false; exact busRead_dmaPending_pres_g x hxd ta0
  have hs1_props : s1.pc = n.pc + 3 ∧ s1.x = n.x ∧ s1.y = n.y ∧ s1.ram = n.ram ∧
      s1.prg = smbPrg ∧ s1.frozen = false ∧ s1.dmaPending = false ∧
      s1.rm = romByteAt (romWordAt (n.pc + 1) + n.x.toUInt16) := by
    have hx0 : s0.x = n.x := by have := fetch_run_x n; rw [hf1] at this; exact this
    let tr : UInt16 := lo.toUInt16 + n.x.toUInt16
    let ta0 : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
    obtain ⟨s4, hs4⟩ : ∃ x, ((rdM ta0).run s3).2 = x := ⟨_, rfl⟩
    have h4 := hmid s3 ta0 h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2 h_hi_ge
    rw [hs4] at h4
    have hm_run := mAbsIdx_true_run_g s0 lo hi s2 s3 hf2 hf3 tr (by rw [hx0]) ta0 rfl s4 hs4
    cases hcond : (tr &&& (0xFF00 : UInt16) != 0)
    · rw [hcond] at hm_run; simp only [Bool.false_eq_true, ↓reduceIte] at hm_run
      rw [← hs1, hm_run] at hta_eq ⊢
      have hs5_ta : ta0 = romWordAt (n.pc + 1) + n.x.toUInt16 := hta_eq
      have hrm_val : s4.rm = romByteAt (romWordAt (n.pc + 1) + n.x.toUInt16) := by
        rw [← hs4, ← hs5_ta]; exact rdM_rm_rom_g s3 ta0 h3.2.2.1 h_hi_ge
      exact ⟨h4.1.trans hs3_pc, h4.2.1.trans hs3_x, h4.2.2.1.trans hs3_y,
        h4.2.2.2.1.trans hs3_ram, h4.2.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2, hrm_val⟩
    · rw [hcond] at hm_run; simp only [↓reduceIte] at hm_run
      obtain ⟨s5, hs5⟩ : ∃ x, ((rdM (ta0 + 0x100)).run { s4 with ta := ta0 + 0x100 }).2 = x := ⟨_, rfl⟩
      rw [hs5] at hm_run
      rw [← hs1, hm_run] at hta_eq ⊢
      have hs5_ta : ta0 + 0x100 = romWordAt (n.pc + 1) + n.x.toUInt16 := by
        have ht : s5.ta = ta0 + 0x100 := by
          rw [← hs5]; exact rdM_ta_g { s4 with ta := ta0 + 0x100 } (ta0 + 0x100)
        exact ht.symm.trans hta_eq
      have hta_p : ta0 + 0x100 ≥ 0x8000 := by rw [hs5_ta]; exact hge_a
      have h5 := hmid { s4 with ta := ta0 + 0x100 } (ta0 + 0x100)
        h4.2.2.2.2.1 h4.2.2.2.2.2.1 h4.2.2.2.2.2.2 hta_p
      rw [hs5] at h5
      have hrm_val : s5.rm = romByteAt (romWordAt (n.pc + 1) + n.x.toUInt16) := by
        rw [← hs5, ← hs5_ta]; exact rdM_rm_rom_g { s4 with ta := ta0 + 0x100 } (ta0 + 0x100) h4.2.2.2.2.1 hta_p
      exact ⟨h5.1.trans (h4.1.trans hs3_pc), h5.2.1.trans (h4.2.1.trans hs3_x),
        h5.2.2.1.trans (h4.2.2.1.trans hs3_y), h5.2.2.2.1.trans (h4.2.2.2.1.trans hs3_ram),
        h5.2.2.2.2.1, h5.2.2.2.2.2.1, h5.2.2.2.2.2.2, hrm_val⟩
  have hex : ((exec .LDA).run s1).2 = { s1 with a := s1.rm, p := setNZ s1.p s1.rm } := rfl
  rw [hstep, hex] at hprg' hq' ⊢
  exact ⟨hs1_props.1, hs1_props.2.2.2.2.2.2.2, hs1_props.2.1, hs1_props.2.2.1,
    hs1_props.2.2.2.1, hprg', hs1_props.2.2.2.2.2.1, hs1_props.2.2.2.2.2.2.1, hq'⟩

private def checkB689Callers : Bool :=
  let radj : Array (List UInt16) := Id.run do
    let mut a : Array (List UInt16) := Array.replicate 32768 []
    for (u, v) in cfgEdges do
      if v ≥ 0x8000 then
        let idx := v.toNat - 0x8000
        a := a.set! idx (u :: a[idx]!)
    return a
  let preds := radj[0xB689 - 0x8000]!
  preds.length == 2 && preds.contains 0xB666 && preds.contains 0xB66B

theorem b689CallerCert_true : checkB689Callers = true := by
  native_decide

private theorem romSlice_objOfs_cert :
    ModeStep.romSliceEq 0x9641 [0x29, 0x07, 0x85, 0x08] &&
    ModeStep.romSliceEq 0xBB96 [0xA2, 0x08, 0x86, 0x08] &&
    ModeStep.romSliceEq 0xB664 [0xA2, 0x00, 0x20, 0x89, 0xB6] && (romWordAt 0xB667 == 0xB689) &&
    ModeStep.romSliceEq 0xB669 [0xA2, 0x01, 0x20, 0x89, 0xB6] && (romWordAt 0xB66C == 0xB689) &&
    ModeStep.romSliceEq 0xAF23 [0xCA, 0x86, 0x08] &&
    ModeStep.romSliceEq 0xB689 [0x86, 0x08] &&
    ModeStep.romSliceEq 0xBB7B [0x86, 0x08] &&
    ModeStep.romSliceEq 0xCFF5 [0x86, 0x08] &&
    ModeStep.romSliceEq 0xD1A6 [0xAE, 0xCF, 0x06, 0x86, 0x08] && (romWordAt 0xD1A7 == 0x06CF) &&
    ModeStep.romSliceEq 0xD1B2 [0x68, 0x85, 0x08] := by
  native_decide

/-- `$9641→$9645`: `AND #$07; STA $08` unconditionally bounds `ram[0x08] ≤ 7`. -/
theorem writer_9641_and7_0008_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x9641)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 2 n
    m.pc = 0x9645 ∧ (m.ram.get! 0x08).toNat ≤ 7 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_objOfs_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.1.1.1.1.1.1.1.1.1.1.1.1
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_and_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x9643 := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_sta_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
  rw [hn2] at p2 r2 c2
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
  refine ⟨by rw [p2, p1']; decide, ?_, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩
  rw [r2, p1', show romByteAt (0x9643 + 1) = 0x08 from ModeStep.romByteAt_of_slice hsl 3 (by decide)]
  change ((n1.ram.set! 8 n1.a).get! 8).toNat ≤ 7
  rw [ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 8 n1.a (by omega), a1, hpc,
      show romByteAt (0x9641 + 1) = 0x07 from ModeStep.romByteAt_of_slice hsl 1 (by decide),
      UInt8.toNat_and]
  change (n.a.toNat &&& (2 ^ 3 - 1)) ≤ 7
  rw [Nat.and_two_pow_sub_one_eq_mod _ 3]; omega

/-- `$BB96→$BB9A`: `LDX #$08; STX $08` unconditionally sets `ram[0x08] = 8` (confirming `$08 ≤ 6`
is loop-local, not a global RAM invariant). -/
theorem writer_bb96_0008_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xBB96)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 2 n
    m.pc = 0xBB9A ∧ m.ram.get! 0x08 = 8 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_objOfs_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.1.1.1.1.1.1.1.1.1.1.1.2
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, _, x1, _, _, r1, c1⟩ :=
    ModeStep.step_ldx_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
  rw [hn1] at p1 x1 r1 c1; have p1' : n1.pc = 0xBB98 := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_stx_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
  rw [hn2] at p2 r2 c2
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
  refine ⟨by rw [p2, p1']; decide, ?_, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩
  rw [r2, p1', show romByteAt (0xBB98 + 1) = 0x08 from ModeStep.romByteAt_of_slice hsl 3 (by decide)]
  change (n1.ram.set! 8 n1.x).get! 8 = 8
  rw [ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 8 n1.x (by omega), x1, hpc]
  exact ModeStep.romByteAt_of_slice hsl 1 (by decide)

/-- Generic `STX $08` covering `$B689`, `$BB7B`, `$CFF5` (3 of 17 direct `$0008` writers). -/
theorem writer_stx_0008_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hsite : n.pc = 0xB689 ∨ n.pc = 0xBB7B ∨ n.pc = 0xCFF5) (hx : n.x.toNat ≤ 6) :
    let m := Bounds.tickN 1 n
    (m.ram.get! 0x08).toNat ≤ 6 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_objOfs_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hbytes : romByteAt n.pc = 0x86 ∧ romByteAt (n.pc + 1) = 0x08 ∧ n.pc ≥ 0x8000 ∧ n.pc + 1 ≥ 0x8000 := by
    rcases hsite with h | h | h
    · rw [h]; exact ⟨ModeStep.romByteAt_of_slice hs.1.1.1.1.1.2 0 (by decide),
                     ModeStep.romByteAt_of_slice hs.1.1.1.1.1.2 1 (by decide), by decide, by decide⟩
    · rw [h]; exact ⟨ModeStep.romByteAt_of_slice hs.1.1.1.1.2 0 (by decide),
                     ModeStep.romByteAt_of_slice hs.1.1.1.1.2 1 (by decide), by decide, by decide⟩
    · rw [h]; exact ⟨ModeStep.romByteAt_of_slice hs.1.1.1.2 0 (by decide),
                     ModeStep.romByteAt_of_slice hs.1.1.1.2 1 (by decide), by decide, by decide⟩
  obtain ⟨_, _, _, _, _, _, r1, c1⟩ := ModeStep.step_stx_zpw n hc hbytes.2.2.1 hbytes.2.2.2 hbytes.1
  rw [tickN_succ, tickN_zero]
  refine ⟨?_, by rw [r1, ByteArray.size_set!, hsz], c1⟩
  rw [r1, hbytes.2.1]
  change ((n.ram.set! 8 n.x).get! 8).toNat ≤ 6
  rw [ModeStep.ram_get!_set!_eq _ hsz 8 n.x (by omega)]; exact hx

/-- Discharges both static callers of `$B689` (`$B664: LDX #$00; JSR $B689` and `$B669: LDX #$01;
JSR $B689`, certified sole callers in `cfgEdges`): unconditionally sets `ram[0x08] ≤ 1`. -/
theorem writer_b664_b669_to_b689_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hsite : n.pc = 0xB664 ∨ n.pc = 0xB669) :
    let m := Bounds.tickN 3 n
    m.pc = 0xB68B ∧ (m.ram.get! 0x08).toNat ≤ 1 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_objOfs_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hsite with h | h
  · have hsl := hs.1.1.1.1.1.1.1.1.1.1.2; have hw := hs.1.1.1.1.1.1.1.1.1.2
    obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, _, x1, _, _, r1, c1⟩ := ModeStep.step_ldx_imm n hc (by rw [h]; decide) (by rw [h]; decide)
      (by rw [h]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
    rw [hn1] at p1 x1 r1 c1; have p1' : n1.pc = 0xB666 := by rw [p1, h]; decide
    have x1' : n1.x = 0 := by rw [x1, h]; exact ModeStep.romByteAt_of_slice hsl 1 (by decide)
    obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
    obtain ⟨p2, _, x2, _, _, _, r2, c2⟩ := ModeStep.step_jsr_abw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
    rw [hn2] at p2 x2 r2 c2
    have p2' : n2.pc = 0xB689 := by rw [p2, p1', show (0xB666 : UInt16) + 1 = 0xB667 by decide, hw]
    obtain ⟨p3, _, _, _, _, _, r3, c3⟩ := ModeStep.step_stx_zpw n2 c2 (by rw [p2']; decide) (by rw [p2']; decide)
      (by rw [p2']; exact ModeStep.romByteAt_of_slice hs.1.1.1.1.1.2 0 (by decide))
    have r2_sz : n2.ram.size = 2048 := by rw [r2, ByteArray.size_set!, ByteArray.size_set!, r1, hsz]
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, tickN_zero]
    refine ⟨by rw [p3, p2']; decide, ?_, by rw [r3, ByteArray.size_set!, r2_sz], c3⟩
    rw [r3, p2', show romByteAt (0xB689 + 1) = 0x08 from ModeStep.romByteAt_of_slice hs.1.1.1.1.1.2 1 (by decide)]
    change ((n2.ram.set! 8 n2.x).get! 8).toNat ≤ 1
    rw [ModeStep.ram_get!_set!_eq _ r2_sz 8 n2.x (by omega), x2, x1']; decide
  · have hsl := hs.1.1.1.1.1.1.1.1.2; have hw := hs.1.1.1.1.1.1.1.2
    obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, _, x1, _, _, r1, c1⟩ := ModeStep.step_ldx_imm n hc (by rw [h]; decide) (by rw [h]; decide)
      (by rw [h]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
    rw [hn1] at p1 x1 r1 c1; have p1' : n1.pc = 0xB66B := by rw [p1, h]; decide
    have x1' : n1.x = 1 := by rw [x1, h]; exact ModeStep.romByteAt_of_slice hsl 1 (by decide)
    obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
    obtain ⟨p2, _, x2, _, _, _, r2, c2⟩ := ModeStep.step_jsr_abw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
    rw [hn2] at p2 x2 r2 c2
    have p2' : n2.pc = 0xB689 := by rw [p2, p1', show (0xB66B : UInt16) + 1 = 0xB66C by decide, hw]
    obtain ⟨p3, _, _, _, _, _, r3, c3⟩ := ModeStep.step_stx_zpw n2 c2 (by rw [p2']; decide) (by rw [p2']; decide)
      (by rw [p2']; exact ModeStep.romByteAt_of_slice hs.1.1.1.1.1.2 0 (by decide))
    have r2_sz : n2.ram.size = 2048 := by rw [r2, ByteArray.size_set!, ByteArray.size_set!, r1, hsz]
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, tickN_zero]
    refine ⟨by rw [p3, p2']; decide, ?_, by rw [r3, ByteArray.size_set!, r2_sz], c3⟩
    rw [r3, p2', show romByteAt (0xB689 + 1) = 0x08 from ModeStep.romByteAt_of_slice hs.1.1.1.1.1.2 1 (by decide)]
    change ((n2.ram.set! 8 n2.x).get! 8).toNat ≤ 1
    rw [ModeStep.ram_get!_set!_eq _ r2_sz 8 n2.x (by omega), x2, x1']; decide

/-- `$AF23→$AF26`: `DEX; STX $08` preserves `ram[0x08] ≤ 5` whenever `1 ≤ X ≤ 6`. -/
theorem writer_af23_dex_0008_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xAF23)
    (hsz : n.ram.size = 2048) (hlo : 1 ≤ n.x.toNat) (hhi : n.x.toNat ≤ 6) :
    let m := Bounds.tickN 2 n
    m.pc = 0xAF26 ∧ (m.ram.get! 0x08).toNat ≤ 5 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_objOfs_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.1.1.1.1.1.1.2
  have hop : opTable[(romByteAt n.pc).toNat]! = (.DEX, .imp) := by
    rw [hpc, show romByteAt 0xAF23 = 0xCA from ModeStep.romByteAt_of_slice hsl 0 (by decide)]
    exact extraOpTable_of_mem (by simp [extraOpSpecs])
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_g n hc.1 (by rw [hpc]; decide) hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  have hop' : opTable[o1.toNat]! = (.DEX, .imp) := by
    rw [h1.1]; rw [hpc] at hop ⊢; exact hop
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop']; intro hw; cases hw)
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop'] at hstep; dsimp only at hstep
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  have hfz0 : (busRead s0 s0.pc).1.frozen = false := by
    rw [busRead_frozen_ne_g s0 h1.2.2.2.2 s0.pc (by rw [h1.2.1, hpc]; decide)]; exact h1.2.2.2.1
  have hdp0 : (busRead s0 s0.pc).1.dmaPending = false := busRead_dmaPending_pres_g s0 h1.2.2.2.2 s0.pc
  have p1' : n1.pc = 0xAF24 := by
    rw [← hn1, hstep]; change (busRead s0 s0.pc).1.pc = 0xAF24; rw [busRead_pc, h1.2.1, hpc]; decide
  have x1' : n1.x = n.x - 1 := by
    rw [← hn1, hstep]; change (busRead s0 s0.pc).1.x - 1 = n.x - 1
    rw [busRead_x]; have := fetch_run_x n; rw [hf1] at this; rw [this]
  have r1' : n1.ram = n.ram := by
    rw [← hn1, hstep]; change (busRead s0 s0.pc).1.ram = n.ram
    rw [busRead_ram]; have := fetch_run_ram n; rw [hf1] at this; exact this
  have c1 : LocalClean n1 :=
    ⟨by rw [← hn1, cpuTick_prg, hc.1], by rw [← hn1, hstep]; exact hfz0,
     by rw [← hn1, hstep]; exact hdp0, by rw [← hn1]; exact hq'⟩
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ := ModeStep.step_stx_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
    (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 1 (by decide))
  rw [hn2] at p2 r2 c2
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
  refine ⟨by rw [p2, p1']; decide, ?_, by rw [r2, ByteArray.size_set!, r1', hsz], c2⟩
  rw [r2, p1', show romByteAt (0xAF24 + 1) = 0x08 from ModeStep.romByteAt_of_slice hsl 2 (by decide)]
  change ((n1.ram.set! 8 n1.x).get! 8).toNat ≤ 5
  rw [ModeStep.ram_get!_set!_eq _ (by rw [r1', hsz]) 8 n1.x (by omega), x1',
      UInt8.toNat_sub_of_le n.x 1 (by show (1 : UInt8).toNat ≤ n.x.toNat; change 1 ≤ n.x.toNat; omega)]
  change n.x.toNat - 1 ≤ 5; omega

/-- `$D1A6→$D1AB`: `LDX $06CF; STX $08` preserves `ram[0x08] ≤ 6` whenever `ram[0x6CF] ≤ 6`. -/
theorem writer_d1a6_stx_0008_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD1A6)
    (hsz : n.ram.size = 2048) (h6cf : (n.ram.get! 0x6CF).toNat ≤ 6) :
    let m := Bounds.tickN 2 n
    m.pc = 0xD1AB ∧ (m.ram.get! 0x08).toNat ≤ 6 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_objOfs_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.1.1.2; have hw := hs.1.2
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, x1, r1, c1⟩ := step_ldx_abr_ram_g n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
    (by rw [hpc, show (0xD1A6 : UInt16) + 1 = 0xD1A7 by decide, hw]; decide)
  rw [hn1] at p1 x1 r1 c1; have p1' : n1.pc = 0xD1A9 := by rw [p1, hpc]; decide
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ := ModeStep.step_stx_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
    (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 3 (by decide))
  rw [tickN_succ, hn1, tickN_succ, tickN_zero]
  refine ⟨by rw [p2, p1']; decide, ?_, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩
  rw [r2, p1', show romByteAt (0xD1A9 + 1) = 0x08 from ModeStep.romByteAt_of_slice hsl 4 (by decide)]
  change ((n1.ram.set! 8 n1.x).get! 8).toNat ≤ 6
  rw [ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 8 n1.x (by omega), x1, hpc,
      show (0xD1A6 : UInt16) + 1 = 0xD1A7 by decide, hw]
  exact h6cf

/-- `$D1B2→$D1B5`: `PLA; STA $08` preserves `ram[0x08] ≤ 6` whenever the popped stack byte is `≤ 6`. -/
theorem writer_d1b2_pla_0008_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD1B2)
    (hsz : n.ram.size = 2048)
    (hstk : (n.ram.get! (stackAddr (n.s + 1) &&& 0x7FF).toNat).toNat ≤ 6) :
    let m := Bounds.tickN 2 n
    m.pc = 0xD1B5 ∧ (m.ram.get! 0x08).toNat ≤ 6 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_objOfs_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.2
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ := ModeStep.step_pla n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xD1B3 := by rw [p1, hpc]; decide
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ := ModeStep.step_sta_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
    (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 1 (by decide))
  rw [tickN_succ, hn1, tickN_succ, tickN_zero]
  refine ⟨by rw [p2, p1']; decide, ?_, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩
  rw [r2, p1', show romByteAt (0xD1B3 + 1) = 0x08 from ModeStep.romByteAt_of_slice hsl 2 (by decide)]
  change ((n1.ram.set! 8 n1.a).get! 8).toNat ≤ 6
  rw [ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 8 n1.a (by omega), a1]; exact hstk

/-! ## Section 3: Extra ZP Pointer High-Byte Writers (`$01` → 12/33, `$07` → 19/31) -/

private theorem extraPtrHiCert_true :
    ModeStep.romSliceEq 0x80BE [0xBD, 0x6D, 0x80, 0x85, 0x01] && (romWordAt 0x80BF == 0x806D) &&
    ModeStep.romSliceEq 0x8972 [0x29, 0x1F, 0x85, 0x01] &&
    ModeStep.romSliceEq 0xEBAF [0xBD, 0x3F, 0xE7, 0x85, 0x01] && (romWordAt 0xEBB0 == 0xE73F) &&
    ModeStep.romSliceEq 0xCEA5 [0xB9, 0xC7, 0xCC, 0x85, 0x01] && (romWordAt 0xCEA6 == 0xCCC7) &&
    ModeStep.romSliceEq 0x8721 [0xE6, 0x01] &&
    ModeStep.romSliceEq 0x9BC0 [0x29, 0x0F, 0x85, 0x07] &&
    ModeStep.romSliceEq 0xB6FC [0x29, 0x01, 0x85, 0x07] &&
    ModeStep.romSliceEq 0xE380 [0xC6, 0x07] &&
    ModeStep.romSliceEq 0xE702 [0xC6, 0x07] &&
    ModeStep.romSliceEq 0xEFE7 [0xC6, 0x07] &&
    ((List.range 256).all fun i =>
      let b := romByteAt (0xE73F + i.toUInt16)
      b != 0x3F && b != 0x40) &&
    ((List.range 64).all fun i =>
      let b := romByteAt (0xCCC7 + i.toUInt16)
      b != 0x3F && b != 0x40) &&
    ((List.range 19).all fun i =>
      let b := romByteAt (0x806D + i.toUInt16)
      b == 0x03 || b == 0x8C || b == 0x8D) = true := by
  native_decide

/-- `$80BE→$80C3` (`VRAM_AddrTable_High`): for `X < 19`, sets `$01 ∈ {0x03, 0x8C, 0x8D}` (`∉ {0x3F, 0x40}`). -/
theorem writer_80be_01_vram_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x80BE)
    (hsz : n.ram.size = 2048) (hx : n.x.toNat < 19) :
    let m := Bounds.tickN 2 n
    m.pc = 0x80C3 ∧ m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := extraPtrHiCert_true; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hw := hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have htbl := hs.2
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, r1, c1⟩ := step_lda_axr_rom_g n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
    (by rw [hpc, show (0x80BE : UInt16) + 1 = 0x80BF by decide, hw]; decide)
    (by rw [hpc, show (0x80BE : UInt16) + 1 = 0x80BF by decide, hw]; decide)
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x80C1 := by rw [p1, hpc]; decide
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ := ModeStep.step_sta_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
    (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 3 (by decide))
  have hb := List.all_eq_true.mp htbl n.x.toNat (List.mem_range.mpr hx)
  have hu : n.x.toNat.toUInt16 = n.x.toUInt16 := by
    apply UInt16.toNat.inj; rw [UInt8.toNat_toUInt16]; exact Nat.mod_eq_of_lt (by have := n.x.toNat_lt; omega)
  have hv : ((cpuTick.run n1).2.ram.get! 0x01) = romByteAt (0x806D + n.x.toNat.toUInt16) := by
    rw [r2, p1', show romByteAt (0x80C1 + 1) = 0x01 from ModeStep.romByteAt_of_slice hsl 4 (by decide)]
    change (n1.ram.set! 1 n1.a).get! 1 = _
    rw [ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 1 n1.a (by omega), a1, hpc,
        show (0x80BE : UInt16) + 1 = 0x80BF by decide, hw, hu]
  simp only [Bool.or_eq_true, beq_iff_eq] at hb
  rw [tickN_succ, hn1, tickN_succ, tickN_zero]
  refine ⟨by rw [p2, p1']; decide, ?_, ?_, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩
  · rw [hv]; rcases hb with (h | h) | h <;> (rw [h]; decide)
  · rw [hv]; rcases hb with (h | h) | h <;> (rw [h]; decide)

/-- `$8972→$8976`: `AND #$1F; STA $01` unconditionally sets `ram[0x01] ≤ 0x1F` (`∉ {0x3F, 0x40}`). -/
theorem writer_8972_01_and1f_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8972)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 2 n
    m.pc = 0x8976 ∧ m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := extraPtrHiCert_true; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ := ModeStep.step_and_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x8974 := by rw [p1, hpc]; decide
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ := ModeStep.step_sta_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
    (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
  have hle : ((cpuTick.run n1).2.ram.get! 0x01).toNat ≤ 0x1F := by
    rw [r2, p1', show romByteAt (0x8974 + 1) = 0x01 from ModeStep.romByteAt_of_slice hsl 3 (by decide)]
    change ((n1.ram.set! 1 n1.a).get! 1).toNat ≤ 0x1F
    rw [ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 1 n1.a (by omega), a1, hpc,
        show romByteAt (0x8972 + 1) = 0x1F from ModeStep.romByteAt_of_slice hsl 1 (by decide), UInt8.toNat_and]
    change (n.a.toNat &&& (2 ^ 5 - 1)) ≤ 0x1F
    rw [Nat.and_two_pow_sub_one_eq_mod _ 5]; omega
  rw [tickN_succ, hn1, tickN_succ, tickN_zero]
  exact ⟨by rw [p2, p1']; decide,
    fun h => by have := congrArg UInt8.toNat h; change _ = 0x3F at this; omega,
    fun h => by have := congrArg UInt8.toNat h; change _ = 0x40 at this; omega,
    by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩

/-- `$EBAF→$EBB4`: `LDA $E73F,X; STA $01` is **unconditionally** `∉ {0x3F, 0x40}` for **all** `X : UInt8`. -/
theorem writer_ebaf_01_table_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xEBAF)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 2 n
    m.pc = 0xEBB4 ∧ m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := extraPtrHiCert_true; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hw := hs.1.1.1.1.1.1.1.1.1.1.1.2
  have htbl := hs.1.1.2
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, r1, c1⟩ := step_lda_axr_rom_g n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
    (by rw [hpc, show (0xEBAF : UInt16) + 1 = 0xEBB0 by decide, hw]; decide)
    (by rw [hpc, show (0xEBAF : UInt16) + 1 = 0xEBB0 by decide, hw]; decide)
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xEBB2 := by rw [p1, hpc]; decide
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ := ModeStep.step_sta_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
    (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 3 (by decide))
  have hb := List.all_eq_true.mp htbl n.x.toNat (List.mem_range.mpr n.x.toNat_lt)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
  have hu : n.x.toNat.toUInt16 = n.x.toUInt16 := by
    apply UInt16.toNat.inj; rw [UInt8.toNat_toUInt16]; exact Nat.mod_eq_of_lt (by have := n.x.toNat_lt; omega)
  have hv : ((cpuTick.run n1).2.ram.get! 0x01) = romByteAt (0xE73F + n.x.toNat.toUInt16) := by
    rw [r2, p1', show romByteAt (0xEBB2 + 1) = 0x01 from ModeStep.romByteAt_of_slice hsl 4 (by decide)]
    change (n1.ram.set! 1 n1.a).get! 1 = _
    rw [ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 1 n1.a (by omega), a1, hpc,
        show (0xEBAF : UInt16) + 1 = 0xEBB0 by decide, hw, hu]
  rw [tickN_succ, hn1, tickN_succ, tickN_zero]
  exact ⟨by rw [p2, p1']; decide, by rw [hv]; exact hb.1, by rw [hv]; exact hb.2,
    by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩

/-- `$CEA5→$CEAA`: `LDA $CCC7,Y; STA $01` yields `$01 ∉ {0x3F, 0x40}` for `Y < 64`. -/
theorem writer_cea5_01_table_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xCEA5)
    (hsz : n.ram.size = 2048) (hy : n.y.toNat < 64) :
    let m := Bounds.tickN 2 n
    m.pc = 0xCEAA ∧ m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := extraPtrHiCert_true; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.1.1.1.1.1.1.1.1.1.1.2
  have hw := hs.1.1.1.1.1.1.1.1.1.2
  have htbl := hs.1.2
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ := ModeStep.step_lda_ayr_rom n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
    (by rw [hpc, show (0xCEA5 : UInt16) + 1 = 0xCEA6 by decide, hw]; decide)
    (by rw [hpc, show (0xCEA5 : UInt16) + 1 = 0xCEA6 by decide, hw]; decide)
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xCEA8 := by rw [p1, hpc]; decide
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ := ModeStep.step_sta_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
    (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 3 (by decide))
  have hb := List.all_eq_true.mp htbl n.y.toNat (List.mem_range.mpr hy)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
  have hu : n.y.toNat.toUInt16 = n.y.toUInt16 := by
    apply UInt16.toNat.inj; rw [UInt8.toNat_toUInt16]; exact Nat.mod_eq_of_lt (by have := n.y.toNat_lt; omega)
  have hv : ((cpuTick.run n1).2.ram.get! 0x01) = romByteAt (0xCCC7 + n.y.toNat.toUInt16) := by
    rw [r2, p1', show romByteAt (0xCEA8 + 1) = 0x01 from ModeStep.romByteAt_of_slice hsl 4 (by decide)]
    change (n1.ram.set! 1 n1.a).get! 1 = _
    rw [ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 1 n1.a (by omega), a1, hpc,
        show (0xCEA5 : UInt16) + 1 = 0xCEA6 by decide, hw, hu]
  rw [tickN_succ, hn1, tickN_succ, tickN_zero]
  exact ⟨by rw [p2, p1']; decide, by rw [hv]; exact hb.1, by rw [hv]; exact hb.2,
    by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩

/-- `$8721→$8723`: `INC $01` preserves `$01 ∉ {0x3F, 0x40}` whenever `$01 ∉ {0x3E, 0x3F}`. -/
theorem writer_8721_01_inc_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8721)
    (hsz : n.ram.size = 2048) (hn3e : n.ram.get! 0x01 ≠ 0x3E) (hn3f : n.ram.get! 0x01 ≠ 0x3F) :
    let m := Bounds.tickN 1 n
    m.pc = 0x8723 ∧ m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := extraPtrHiCert_true; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.1.1.1.1.1.1.1.1.2
  obtain ⟨p1, _, _, _, _, r1, c1⟩ := ModeStep.step_inc_zpr n hc (by rw [hpc]; decide) (by rw [hpc]; decide) hsz
    (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
  rw [tickN_succ, tickN_zero]
  have hv : (cpuTick.run n).2.ram.get! 0x01 = n.ram.get! 0x01 + 1 := by
    rw [r1, hpc, show romByteAt (0x8721 + 1) = 0x01 from ModeStep.romByteAt_of_slice hsl 1 (by decide)]
    exact ModeStep.ram_get!_set!_eq _ hsz 1 _ (by omega)
  refine ⟨by rw [p1, hpc]; decide, ?_, ?_, by rw [r1, ByteArray.size_set!, hsz], c1⟩
  · intro heq; rw [hv] at heq; apply hn3e
    apply UInt8.toNat.inj; have := congrArg UInt8.toNat heq; rw [UInt8.toNat_add] at this
    change ((n.ram.get! 1).toNat + 1) % 256 = 0x3F at this; have := (n.ram.get! 1).toNat_lt
    change (n.ram.get! 1).toNat = 0x3E; omega
  · intro heq; rw [hv] at heq; apply hn3f
    apply UInt8.toNat.inj; have := congrArg UInt8.toNat heq; rw [UInt8.toNat_add] at this
    change ((n.ram.get! 1).toNat + 1) % 256 = 0x40 at this; have := (n.ram.get! 1).toNat_lt
    change (n.ram.get! 1).toNat = 0x3F; omega

/-- `$9BC0→$9BC4` (`AND #$0F; STA $07`) and `$B6FC→$B700` (`AND #$01; STA $07`): unconditional
`ram[0x07] ∉ {0x3F, 0x40}`. -/
theorem writer_9bc0_b6fc_07_and_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hsite : n.pc = 0x9BC0 ∨ n.pc = 0xB6FC) :
    let m := Bounds.tickN 2 n
    m.ram.get! 0x07 ≠ 0x3F ∧ m.ram.get! 0x07 ≠ 0x40 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := extraPtrHiCert_true; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hsite with h | h
  · have hsl := hs.1.1.1.1.1.1.1.2
    obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, _, r1, c1⟩ := ModeStep.step_and_imm n hc (by rw [h]; decide) (by rw [h]; decide)
      (by rw [h]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
    rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x9BC2 := by rw [p1, h]; decide
    obtain ⟨_, _, _, _, _, _, r2, c2⟩ := ModeStep.step_sta_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
    have hle : ((cpuTick.run n1).2.ram.get! 0x07).toNat ≤ 0x0F := by
      rw [r2, p1', show romByteAt (0x9BC2 + 1) = 0x07 from ModeStep.romByteAt_of_slice hsl 3 (by decide)]
      change ((n1.ram.set! 7 n1.a).get! 7).toNat ≤ 0x0F
      rw [ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 7 n1.a (by omega), a1, h,
          show romByteAt (0x9BC0 + 1) = 0x0F from ModeStep.romByteAt_of_slice hsl 1 (by decide), UInt8.toNat_and]
      change (n.a.toNat &&& (2 ^ 4 - 1)) ≤ 0x0F
      rw [Nat.and_two_pow_sub_one_eq_mod _ 4]; omega
    rw [tickN_succ, hn1, tickN_succ, tickN_zero]
    exact ⟨fun he => by have := congrArg UInt8.toNat he; change _ = 0x3F at this; omega,
           fun he => by have := congrArg UInt8.toNat he; change _ = 0x40 at this; omega,
           by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩
  · have hsl := hs.1.1.1.1.1.1.2
    obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, _, r1, c1⟩ := ModeStep.step_and_imm n hc (by rw [h]; decide) (by rw [h]; decide)
      (by rw [h]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
    rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xB6FE := by rw [p1, h]; decide
    obtain ⟨_, _, _, _, _, _, r2, c2⟩ := ModeStep.step_sta_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
    have hle : ((cpuTick.run n1).2.ram.get! 0x07).toNat ≤ 0x01 := by
      rw [r2, p1', show romByteAt (0xB6FE + 1) = 0x07 from ModeStep.romByteAt_of_slice hsl 3 (by decide)]
      change ((n1.ram.set! 7 n1.a).get! 7).toNat ≤ 0x01
      rw [ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 7 n1.a (by omega), a1, h,
          show romByteAt (0xB6FC + 1) = 0x01 from ModeStep.romByteAt_of_slice hsl 1 (by decide), UInt8.toNat_and]
      change (n.a.toNat &&& (2 ^ 1 - 1)) ≤ 0x01
      rw [Nat.and_two_pow_sub_one_eq_mod _ 1]; omega
    rw [tickN_succ, hn1, tickN_succ, tickN_zero]
    exact ⟨fun he => by have := congrArg UInt8.toNat he; change _ = 0x3F at this; omega,
           fun he => by have := congrArg UInt8.toNat he; change _ = 0x40 at this; omega,
           by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩

/-- `$E380, $E702, $EFE7`: all 3 `DEC $07` writers preserve `$07 ∉ {0x3F, 0x40}` whenever `$07 ∉ {0x40, 0x41}`. -/
theorem writer_dec_07_three_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hsite : n.pc = 0xE380 ∨ n.pc = 0xE702 ∨ n.pc = 0xEFE7)
    (hn40 : n.ram.get! 0x07 ≠ 0x40) (hn41 : n.ram.get! 0x07 ≠ 0x41) :
    let m := Bounds.tickN 1 n
    m.ram.get! 0x07 ≠ 0x3F ∧ m.ram.get! 0x07 ≠ 0x40 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := extraPtrHiCert_true; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hbytes : romByteAt n.pc = 0xC6 ∧ romByteAt (n.pc + 1) = 0x07 ∧ n.pc ≥ 0x8000 ∧ n.pc + 1 ≥ 0x8000 := by
    rcases hsite with h | h | h
    · rw [h]; exact ⟨ModeStep.romByteAt_of_slice hs.1.1.1.1.1.2 0 (by decide),
                     ModeStep.romByteAt_of_slice hs.1.1.1.1.1.2 1 (by decide), by decide, by decide⟩
    · rw [h]; exact ⟨ModeStep.romByteAt_of_slice hs.1.1.1.1.2 0 (by decide),
                     ModeStep.romByteAt_of_slice hs.1.1.1.1.2 1 (by decide), by decide, by decide⟩
    · rw [h]; exact ⟨ModeStep.romByteAt_of_slice hs.1.1.1.2 0 (by decide),
                     ModeStep.romByteAt_of_slice hs.1.1.1.2 1 (by decide), by decide, by decide⟩
  obtain ⟨_, r1, c1⟩ := step_dec_zpr_g n hc hbytes.2.2.1 hbytes.2.2.2 hsz hbytes.1
  rw [tickN_succ, tickN_zero]
  have hv : (cpuTick.run n).2.ram.get! 0x07 = n.ram.get! 0x07 - 1 := by
    rw [r1, hbytes.2.1]; exact ModeStep.ram_get!_set!_eq _ hsz 7 _ (by omega)
  refine ⟨?_, ?_, by rw [r1, ByteArray.size_set!, hsz], c1⟩
  · intro heq; rw [hv] at heq; apply hn40
    apply UInt8.toNat.inj; have := congrArg UInt8.toNat heq; rw [UInt8.toNat_sub] at this
    have hlt := (n.ram.get! 7).toNat_lt
    change (256 - 1 + (n.ram.get! 7).toNat) % 256 = 0x3F at this
    change (n.ram.get! 7).toNat = 0x40; omega
  · intro heq; rw [hv] at heq; apply hn41
    apply UInt8.toNat.inj; have := congrArg UInt8.toNat heq; rw [UInt8.toNat_sub] at this
    have hlt := (n.ram.get! 7).toNat_lt
    change (256 - 1 + (n.ram.get! 7).toNat) % 256 = 0x40 at this
    change (n.ram.get! 7).toNat = 0x41; omega

/-! ## Section 4: Unified Top-Level `GlobalSafeInv`, `globalSafeInv_boot`, & `GlobalResidual` -/

/-- Unified global safety invariant joining all 7 proof modules (`StackStepClosure`, `DispatchGuards`,
`DispatchClosure`, `IndirectSafety`, `ModeDispatchGuards`, `ModeStateClosure`, `PointerAndIndexInv`). -/
def GlobalSafeInv (n : Nes) : Prop :=
  StackClosureInv n ∧
  (n.ram.get! 0x71F).toNat ≤ 8 ∧
  ModeStateInv n ∧
  FlagpoleScoreInv n ∧
  IyrRomPtrBootOrRom n ∧
  n.ram.get! 0x01 ≠ 0x3F ∧ n.ram.get! 0x01 ≠ 0x40 ∧
  n.ram.get! 0x07 ≠ 0x3F ∧ n.ram.get! 0x07 ≠ 0x40

/-- Completely unconditional cold-boot theorem: zero residual hypotheses. -/
theorem globalSafeInv_boot : GlobalSafeInv smbBootState := by
  obtain ⟨⟨h01, h07⟩, hiyr⟩ := iyrRomPtrBootOrRom_boot
  exact ⟨stackClosureInv_boot, smbBootState_071F_le_8, modeStateInv_boot, flagpoleScoreInv_boot,
    hiyr,
    by rw [h01]; decide, by rw [h01]; decide,
    by rw [h07]; decide, by rw [h07]; decide⟩

/-- Explicit minimal per-step residual structure enumerating the exact gap between `GlobalSafeInv`
and unconditional no-ACE from `smbBootState`. -/
structure GlobalResidual (n : Nes) : Prop where
  /-- The 10 non-mode `checkedDispatchSites` (with `$BDB1` reduced to `ram[0x71F] ≤ 8` via `guard_bdb1_of_stackClosure`). -/
  tenDispatch : ∀ site len, (site, len) ∈ checkedDispatchSites → n.pc = site → n.a.toNat < len
  /-- Local PC/mode/A agreement at the 8 `eightModeDispatchSites` (discharged at entry by `entry_agree_all_eight_exec`). -/
  eightAgree : EightModeEntryAgree n
  /-- Remaining `AbsXSafeWeak` index bounds (15 loop-local `$08` sites + 2 `DigitsMath` sites). -/
  absXWeak : AbsXSafeWeak n
  /-- Remaining `IywPtrSafeWeak` obligations (9 `highStackIywSites`). -/
  iywWeak : IywPtrSafeWeak n
  /-- ROM-loaded pointer high bytes (`0x80 ≤ $E8, $EA, $F6`) at the 39 ROM-table `nonJeIyrSites`. -/
  iyrRomLoaded : IyrRomPtrInv n
  /-- Hardware timing assumption: NMI fires only at root stack depth `k = 0`. -/
  rootNmi : RootNmiOnly n
  /-- Step preservation outside `$071F` writers (`$92B7`, `$92BF`, `w071fIndexedSites`, `highStackIywSites`). -/
  step071F : n.pc ≠ 0x92B7 ∧ n.pc ≠ 0x92BF ∧
    (n.pc ∈ w071fIndexedSites ∨ n.pc ∈ highStackIywSites →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → (ta &&& 0x7FF).toNat ≠ 0x71F)
  /-- Step preservation outside the 51 mode/state direct writers + residual `ModeStateResidualIdxSafe`. -/
  stepModeState : n.pc ∉ wModeStateDirectSites ∧ ModeStateResidualIdxSafe n
  /-- Step preservation outside `$DE70` (`$010F`) + trailing-NMI SP headroom. -/
  stepFlagpole : n.pc ≠ 0xDE70 ∧
    ((n.pc ∈ ptrZpIndexedSites ∨ n.pc ∈ flagpoleAbsIndexedSites ∨ n.pc ∈ highStackIywSites) →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → (ta &&& 0x7FF).toNat ≠ 0x10F) ∧
    (let s2 := ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2
     s2.nmiDelay = true → 0x13 ≤ s2.s.toNat)
  /-- Step preservation outside the 68 ZP pointer high-byte direct writers and aliasing indexed/indirect writes. -/
  stepPtrHi : n.pc ∉ wAllPtrHiDirectSites ∧
    ((n.pc ∈ ptrZpIndexedSites ∨ n.pc ∈ ptrAbsIndexedSites ∨ n.pc ∈ highStackIywSites) →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ ptrIdxAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat)

/-- Derives `DispatchSafe` directly from `GlobalSafeInv` + `GlobalResidual`. -/
theorem dispatchSafe_of_globalSafeInv (n : Nes) (hg : GlobalSafeInv n) (hr : GlobalResidual n) :
    DispatchSafe n :=
  dispatchSafe_of_ten_and_modeStateInv n hr.tenDispatch hg.2.2.1 hr.eightAgree

/-- Derives `ReducedStepSide` directly from `GlobalSafeInv` + `GlobalResidual`. -/
theorem reducedStepSide_of_globalSafeInv (n : Nes) (hg : GlobalSafeInv n) (hr : GlobalResidual n) :
    ReducedStepSide n :=
  reducedStepSide_of_modeStateInv_and_weak n hr.tenDispatch hg.2.2.1 hr.eightAgree
    hr.absXWeak hr.iywWeak
    (iyrPtrHiSafeWeak_of_zpPtrHiSafe n ⟨hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2, hr.iyrRomLoaded⟩)
    hr.rootNmi

private theorem cpuTick_preserves_bootPtrHi_outside (n : Nes) (h : StackInv n)
    (hnot : n.pc ∉ wAllPtrHiDirectSites)
    (hidx : (n.pc ∈ ptrZpIndexedSites ∨ n.pc ∈ ptrAbsIndexedSites ∨ n.pc ∈ highStackIywSites) →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ ptrIdxAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat)
    (hb : IyrRomPtrBootOrRom n)
    (hs1 : n.ram.get! 0x01 ≠ 0x3F ∧ n.ram.get! 0x01 ≠ 0x40)
    (hs7 : n.ram.get! 0x07 ≠ 0x3F ∧ n.ram.get! 0x07 ≠ 0x40) :
    let m := (NesMario.cpuTick.run n).2
    IyrRomPtrBootOrRom m ∧ m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40 ∧
    m.ram.get! 0x07 ≠ 0x3F ∧ m.ram.get! 0x07 ≠ 0x40 := by
  have hcp := pointerAndIndexWriterCert_true; dsimp only [checkPointerAndIndexWriters] at hcp
  simp only [Bool.and_eq_true, beq_iff_eq] at hcp
  have hpc := stackInv_pc_mem_cfgNodes n h
  have hdir_miss : ∀ {target : UInt16} {ws : List UInt16},
      cfgNodes.toList.filter (fun pc => writesMemMn (staticMn pc) &&
        match staticMode pc with
        | .zpw | .zpr => (romByteAt (pc + 1)).toUInt16 == target
        | .abw | .abr => let a := romWordAt (pc + 1); a < 0x2000 && (a &&& 0x7FF) == target
        | _ => false) = ws →
      n.pc ∉ ws → writesMemMn (staticMn n.pc) = true →
      (match staticMode n.pc with
       | .zpw | .zpr => (romByteAt (n.pc + 1)).toUInt16 == target
       | .abw | .abr => let a := romWordAt (n.pc + 1); a < 0x2000 && (a &&& 0x7FF) == target
       | _ => false) = false := by
    intro target ws hc hnw hw
    cases hh : (match staticMode n.pc with
        | .zpw | .zpr => (romByteAt (n.pc + 1)).toUInt16 == target
        | .abw | .abr => let a := romWordAt (n.pc + 1); a < 0x2000 && (a &&& 0x7FF) == target
        | _ => false)
    · rfl
    · exfalso; apply hnw; rw [← hc]; exact List.mem_filter.mpr ⟨hpc, by simp [hw, hh]⟩
  have hag := cpuTick_preserves_ramAgreeOn_outside ptrIdxAddrs
    (fun t ht => by simp only [ptrIdxAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun t ht => by simp only [ptrIdxAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide)
    n h
    (fun t ht hw => by
      simp only [ptrIdxAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact hdir_miss hcp.1.1.1.1.1.1.2 (fun hm => hnot (by simp [wAllPtrHiDirectSites, hm])) hw
      · exact hdir_miss hcp.1.1.1.1.1.2 (fun hm => hnot (by simp [wAllPtrHiDirectSites, hm])) hw
      · exact hdir_miss hcp.1.1.1.1.1.1.1.1.1.2 (fun hm => hnot (by simp [wAllPtrHiDirectSites, wIyrRomPtrDirectSites, hm])) hw
      · exact hdir_miss hcp.1.1.1.1.1.1.1.1.2 (fun hm => hnot (by simp [wAllPtrHiDirectSites, wIyrRomPtrDirectSites, hm])) hw
      · exact hdir_miss hcp.1.1.1.1.1.1.1.2 (fun hm => hnot (by simp [wAllPtrHiDirectSites, wIyrRomPtrDirectSites, hm])) hw)
    (fun hcond hlt t ht => by
      have hcond' : n.pc ∈ ptrZpIndexedSites ∨ n.pc ∈ ptrAbsIndexedSites ∨ n.pc ∈ highStackIywSites := by
        rcases hcond with h1 | ⟨hw, t', ht', hhit⟩ | h3
        · exact Or.inl h1
        · rcases h.2.2.2.2.2 with ⟨k, d, _, _, ⟨hsh, hk2, _⟩, _, _⟩
          have hni : n.pc ∈ nonIrqShapePcs :=
            List.mem_filterMap.mpr ⟨(n.pc, k, d), shapeAt_mem_shapeTable hsh, by simp [hk2]⟩
          exact Or.inr (Or.inl (List.mem_filter.mpr ⟨hni, by
            simp only [Bool.and_eq_true, hw, true_and]
            exact List.any_eq_true.mpr ⟨t', ht', hhit⟩⟩))
        · exact Or.inr (Or.inr h3)
      exact hidx hcond' hlt t ht)
  have h01 : (NesMario.cpuTick.run n).2.ram.get! 0x01 = n.ram.get! 0x01 := hag.2.2 0x0001 (by decide)
  have h07 : (NesMario.cpuTick.run n).2.ram.get! 0x07 = n.ram.get! 0x07 := hag.2.2 0x0007 (by decide)
  have he8 : (NesMario.cpuTick.run n).2.ram.get! 0xE8 = n.ram.get! 0xE8 := hag.2.2 0x00E8 (by decide)
  have hea : (NesMario.cpuTick.run n).2.ram.get! 0xEA = n.ram.get! 0xEA := hag.2.2 0x00EA (by decide)
  have hf6 : (NesMario.cpuTick.run n).2.ram.get! 0xF6 = n.ram.get! 0xF6 := hag.2.2 0x00F6 (by decide)
  exact ⟨⟨by rw [he8]; exact hb.1, by rw [hea]; exact hb.2.1, by rw [hf6]; exact hb.2.2⟩,
         by rw [h01]; exact hs1.1, by rw [h01]; exact hs1.2,
         by rw [h07]; exact hs7.1, by rw [h07]; exact hs7.2⟩

/-- Unified single-tick preservation theorem joining all 7 proof modules. -/
theorem globalSafeInv_step_of_residuals (n : Nes) (hg : GlobalSafeInv n) (hr : GlobalResidual n) :
    GlobalSafeInv (NesMario.cpuTick.run n).2 := by
  have hred := reducedStepSide_of_globalSafeInv n hg hr
  have hsc' := stackClosureInv_cpuTick n hg.1 hred
  have h71f_eq := stackClosure_preserves_071F_outside n hg.1 hr.step071F.1 hr.step071F.2.1 hr.step071F.2.2
  have hm' := cpuTick_preserves_modeStateInv_of_ranges n hg.1.1 hr.stepModeState.1 hr.stepModeState.2 hg.2.2.1
  have hsp : 0xDC ≤ n.s.toNat := stackClosureInv_sp_ge_dc n hg.1
  have hf' := cpuTick_preserves_flagpoleScoreInv_outside n hg.1.1 (by omega) hr.stepFlagpole.2.2
    hr.stepFlagpole.1 hr.stepFlagpole.2.1 hg.2.2.2.1
  have hp' := cpuTick_preserves_bootPtrHi_outside n hg.1.1 hr.stepPtrHi.1 hr.stepPtrHi.2 hg.2.2.2.2.1
    ⟨hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1⟩ ⟨hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2⟩
  exact ⟨hsc', by rw [h71f_eq]; exact hg.2.1, hm', hf', hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.1, hp'.2.2.2.2⟩

/-- Inductive `k`-tick corollary from `smbBootState`. -/
theorem globalSafeInv_tickN_of_residuals (k : Nat)
    (hr : ∀ i < k, GlobalResidual (Bounds.tickN i smbBootState)) :
    GlobalSafeInv (Bounds.tickN k smbBootState) := by
  induction k with
  | zero => rw [tickN_zero]; exact globalSafeInv_boot
  | succ m ih =>
    have hprev := ih fun i hi => hr i (Nat.lt_succ_of_lt hi)
    have hlast := hr m (Nat.lt_succ_self m)
    have hstep := globalSafeInv_step_of_residuals (Bounds.tickN m smbBootState) hprev hlast
    have heq : Bounds.tickN (m + 1) smbBootState = (NesMario.cpuTick.run (Bounds.tickN m smbBootState)).2 := by
      have : ∀ (j : Nat) (s : Nes), Bounds.tickN (j + 1) s = (NesMario.cpuTick.run (Bounds.tickN j s)).2 := by
        intro j; induction j with
        | zero => intro s; rw [tickN_succ, tickN_zero, tickN_zero]
        | succ r ihr => intro s; rw [tickN_succ, ihr, ← tickN_succ]
      exact this m smbBootState
    rw [heq]; exact hstep

end NesMario.Proofs

#print axioms NesMario.Proofs.lowIdxPartitionCert_true
#print axioms NesMario.Proofs.zpIdxLow36_safe_of_bounds
#print axioms NesMario.Proofs.absIdxLow2_safe_of_bounds
#print axioms NesMario.Proofs.modeStateResidualIdxSafe_of_lowBounds
#print axioms NesMario.Proofs.all376_indexed_safe_of_slot_bounds
#print axioms NesMario.Proofs.loop_entries_c40d_efa4_cf45_exec
#print axioms NesMario.Proofs.b689CallerCert_true
#print axioms NesMario.Proofs.writer_9641_and7_0008_exec
#print axioms NesMario.Proofs.writer_bb96_0008_exec
#print axioms NesMario.Proofs.writer_stx_0008_exec
#print axioms NesMario.Proofs.writer_b664_b669_to_b689_exec
#print axioms NesMario.Proofs.writer_af23_dex_0008_exec
#print axioms NesMario.Proofs.writer_d1a6_stx_0008_exec
#print axioms NesMario.Proofs.writer_d1b2_pla_0008_exec
#print axioms NesMario.Proofs.writer_80be_01_vram_exec
#print axioms NesMario.Proofs.writer_8972_01_and1f_exec
#print axioms NesMario.Proofs.writer_ebaf_01_table_exec
#print axioms NesMario.Proofs.writer_cea5_01_table_exec
#print axioms NesMario.Proofs.writer_8721_01_inc_exec
#print axioms NesMario.Proofs.writer_9bc0_b6fc_07_and_exec
#print axioms NesMario.Proofs.writer_dec_07_three_exec
#print axioms NesMario.Proofs.globalSafeInv_boot
#print axioms NesMario.Proofs.dispatchSafe_of_globalSafeInv
#print axioms NesMario.Proofs.reducedStepSide_of_globalSafeInv
#print axioms NesMario.Proofs.globalSafeInv_step_of_residuals
#print axioms NesMario.Proofs.globalSafeInv_tickN_of_residuals
