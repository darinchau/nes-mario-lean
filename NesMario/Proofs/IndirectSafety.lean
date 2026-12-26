import NesMario.Proofs.DispatchClosure

/-!
# Indirect & High-Stack Pointer Safety (`IndirectSafety`)

Audits and shrinks the non-dispatch conjuncts of `ReducedStepSide`:
1. `highStackAbsXSites` (20 PCs): partitions into 3 local-entry sites (`$84FA`, `$8F80`, `$B8A2`),
   2 `AddToScore` loop sites (`$8F87`, `$8F91`), and 15 `ObjectOffset` sites; proves symbolic
   `Bounds.tickN` entry bounds for `$84F0→$84FA` (`X ≤ 15`), `$8F7E→$8F80` (`X = 6`), and
   `$B899→$B8A2` (`X ≤ 4` when `FlagpoleScore < 5`).
2. `highStackIywSites` (9 PCs): partitions into `$871C` (ZP `$00/$01`), `$90DC` (ZP `$06/$07`,
   `InitializeMemory`), and 7 block-buffer sites (all ZP `$06/$07`); proves `getBlockBufferAddr_exec`
   (`$9BE1..$9BF5`, setting `ram[0x07] = 0x05`), `guard_870e_to_8716_exec`, `guard_90cc_to_90d4_exec`,
   and `guard_bee2_to_bef4_exec`, plus the arithmetic bridge discharging all 5 per-site conjuncts from
   simple high-byte invariants.
3. `nonJeIyrSites` (49 PCs): partitions by ZP pointer into 5 families (`$00/$01`: 4, `$06/$07`: 6,
   `$E7/$E8`: 19, `$E9/$EA`: 14, `$F5/$F6`: 6); verifies ROM pointer table high bytes
   (`AreaDataAddrHigh`, `EnemyDataAddrHigh`, `MetatileGraphics_High`, `VRAM_AddrTable_High`) and
   collapses all 98 target inequalities to 5 ZP high-byte checks (`hi ≠ 0x3F ∧ hi ≠ 0x40`).
4. Combines these with `RootNmiOnly` into `ReducedStepSideWeak` and proves
   `reducedStepSide_of_weak : ReducedStepSideWeak n → ReducedStepSide n`.

Also exposes shared `LocalClean` single-tick stepping lemmas under `NesMario.Proofs.ModeStep`
reused by `NesMario.Proofs.ModeDispatchGuards`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace NesMario.Proofs

open NesMario NesMario.Static NesMario.Bounds

/-- Pure helper matching `NesMario.adc` result `(byte, carry, overflow)`. -/
def adcF (a m : UInt8) (c : Bool) : UInt8 × Bool × Bool :=
  let r : UInt16 := a.toUInt16 + m.toUInt16 + (if c then 1 else 0)
  (r.toUInt8, r &&& 0xFF00 != 0, (~~~(a ^^^ m) &&& (a ^^^ r.toUInt8) &&& 0x80) != 0)

/-- Pure helper matching `NesMario.cmp` status update. -/
def cmpP (p r m : UInt8) : UInt8 :=
  setNZ (setFlag p Flag.C (r >= m)) (r - m)

/-! ## Section 1: Shared `LocalClean` Single-Tick Stepping Infrastructure (`ModeStep`) -/

namespace ModeStep

def modeOpSpecs : List (UInt8 × Mn × Mode) :=
  [(0x0A, .AAL, .acc), (0x10, .BPL, .rel), (0x18, .CLC, .imp), (0x20, .JSR, .abw),
   (0x29, .AND, .imm), (0x2A, .RAL, .acc), (0x48, .PHA, .imp), (0x4A, .LAR, .acc),
   (0x4C, .JMP, .abw), (0x60, .RTS, .imp), (0x68, .PLA, .imp), (0x69, .ADC, .imm),
   (0x79, .ADC, .ayr), (0x84, .STY, .zpw), (0x85, .STA, .zpw), (0x86, .STX, .zpw),
   (0x88, .DEY, .imp), (0x8C, .STY, .abw), (0x8D, .STA, .abw), (0x8E, .STX, .abw),
   (0x90, .BCC, .rel), (0xA0, .LDY, .imm), (0xA2, .LDX, .imm), (0xA4, .LDY, .zpr),
   (0xA5, .LDA, .zpr), (0xA6, .LDX, .zpr), (0xA8, .TAY, .imp), (0xA9, .LDA, .imm),
   (0xAA, .TAX, .imp), (0xAC, .LDY, .abr), (0xAD, .LDA, .abr), (0xAE, .LDX, .abr),
   (0xB0, .BCS, .rel), (0xB9, .LDA, .ayr), (0xBE, .LDX, .ayr), (0xC0, .CPY, .imm),
   (0xC9, .CMP, .imm), (0xCA, .DEX, .imp), (0xCE, .DEC, .abr), (0xD0, .BNE, .rel),
   (0xE6, .INC, .zpr), (0xEE, .INC, .abr), (0xF0, .BEQ, .rel)]

theorem modeOpSpecs_cert :
    (modeOpSpecs.all fun (opc, mn, md) =>
      opTable[opc.toNat]!.fst == mn && opTable[opc.toNat]!.snd == md) = true := by
  native_decide

private theorem op_pair_eq {a b : Mn} {c d : Mode}
    (ha : (a == b) = true) (hc : (c == d) = true) : (a, c) = (b, d) := by
  have h1 : a = b := by cases b <;> cases a <;> first | rfl | contradiction
  have h2 : c = d := by cases d <;> cases c <;> first | rfl | contradiction
  exact Prod.ext h1 h2

theorem opTable_of_mem {opc : UInt8} {mn : Mn} {md : Mode}
    (hm : (opc, mn, md) ∈ modeOpSpecs) :
    opTable[opc.toNat]! = (mn, md) := by
  have h := List.all_eq_true.mp modeOpSpecs_cert (opc, mn, md) hm
  simp only [Bool.and_eq_true] at h
  rcases hp : opTable[opc.toNat]! with ⟨x, y⟩
  rw [hp] at h
  exact op_pair_eq h.1 h.2

def romSliceEq (base : UInt16) (bytes : List UInt8) : Bool :=
  (List.range bytes.length).all fun i => romByteAt (base + i.toUInt16) == bytes[i]!

theorem romByteAt_of_slice {base : UInt16} {bytes : List UInt8}
    (h : romSliceEq base bytes = true) (i : Nat) (hi : i < bytes.length) :
    romByteAt (base + i.toUInt16) = bytes[i]! :=
  beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem toNat_toUInt8 (y : UInt8) : y.toNat.toUInt8 = y := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp [Nat.toUInt8, UInt8.ofNat]

theorem u8_stack_arith_cert :
    ((List.range 256).all fun i =>
      let u := i.toUInt8
      ((u - 2) + 1 == u - 1) && ((u - 2) + 2 == u) &&
      decide (stackAddr u < 0x2000) && decide (stackAddr u ≠ 0x4014) &&
      decide (stackAddr u ≠ 0x4015) &&
      decide ((stackAddr (u - 1) &&& 0x7FF).toNat ≠ (stackAddr u &&& 0x7FF).toNat) &&
      decide ((stackAddr u &&& 0x7FF).toNat < 2048) &&
      decide (0x100 ≤ (stackAddr u &&& 0x7FF).toNat) &&
      decide ((stackAddr u &&& 0x7FF).toNat < 0x200)) = true := by
  native_decide

theorem u8_stack_arith (u : UInt8) :
    (u - 2) + 1 = u - 1 ∧ (u - 2) + 2 = u ∧
    stackAddr u < 0x2000 ∧ stackAddr u ≠ 0x4014 ∧ stackAddr u ≠ 0x4015 ∧
    (stackAddr (u - 1) &&& 0x7FF).toNat ≠ (stackAddr u &&& 0x7FF).toNat ∧
    (stackAddr u &&& 0x7FF).toNat < 2048 ∧
    0x100 ≤ (stackAddr u &&& 0x7FF).toNat ∧
    (stackAddr u &&& 0x7FF).toNat < 0x200 := by
  have h := List.all_eq_true.mp u8_stack_arith_cert u.toNat (List.mem_range.mpr u.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem u16_lo_hi_toNat (lo hi : UInt8) :
    (lo.toUInt16 ||| (hi.toUInt16 <<< 8)).toNat = lo.toNat + hi.toNat * 256 := by
  have h1 : (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) = lo.toUInt16 + (hi.toUInt16 <<< 8) := by
    apply UInt16.eq_of_toBitVec_eq
    have hdisj : lo.toUInt16.toBitVec &&& (hi.toUInt16 <<< 8).toBitVec = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_and, UInt16.toBitVec_shiftLeft,
        UInt8.toBitVec_toUInt16, BitVec.getLsbD_setWidth]
      by_cases h : i < 8
      · simp [h]
      · have h0 : lo.toBitVec.getLsbD i = false := by
          rw [BitVec.getLsbD, UInt8.toNat_toBitVec]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.toNat_lt
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        simp [h, h0]
    simpa [UInt16.toBitVec_or, UInt16.toBitVec_add] using (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm
  rw [h1, UInt16.toNat_add, UInt16.toNat_shiftLeft]
  have := lo.toNat_lt; have := hi.toNat_lt
  change (lo.toNat + (hi.toNat <<< 8) % 65536) % 65536 = lo.toNat + hi.toNat * 256
  rw [Nat.shiftLeft_eq]; omega

theorem lsr4_le_15_cert :
    ((List.range 256).all fun i =>
      let u := i.toUInt8
      let r4 := (((u >>> 1) >>> 1) >>> 1) >>> 1
      decide (r4.toNat ≤ 15) && (r4 == (u >>> 4))) = true := by
  native_decide

theorem lsr4_props (u : UInt8) :
    let r4 := (((u >>> 1) >>> 1) >>> 1) >>> 1
    r4.toNat ≤ 15 ∧ r4 = u >>> 4 := by
  have h := List.all_eq_true.mp lsr4_le_15_cert u.toNat (List.mem_range.mpr u.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1, h.2⟩

theorem ne_4015_of_ge_8000 {a : UInt16} (ha : a ≥ 0x8000) : a ≠ 0x4015 := by
  intro h; subst h; contradiction

theorem ne_4015_of_lt_2000 {a : UInt16} (ha : a < 0x2000) : a ≠ 0x4015 := by
  intro h; subst h; contradiction

theorem ne_4014_of_lt_2000 {a : UInt16} (ha : a < 0x2000) : a ≠ 0x4014 := by
  intro h; subst h; contradiction

theorem isPpuCtrl_of_lt_2000 {a : UInt16} (ha : a < 0x2000) : isPpuCtrl a = false := by
  have h1 : ¬ (0x2000 ≤ a ∧ a < 0x4000) := by
    intro ⟨hge, _⟩
    have := UInt16.le_iff_toNat_le.mp hge
    have := UInt16.lt_iff_toNat_lt.mp ha
    omega
  simp [isPpuCtrl, decide_eq_false h1]

theorem u8_toUInt16_lt_2000 (x : UInt8) : x.toUInt16 < 0x2000 := by
  have := x.toNat_lt
  exact UInt16.lt_iff_toNat_lt.mpr (by rw [UInt8.toNat_toUInt16]; change x.toNat < 8192; omega)

theorem u8_toUInt16_and_7FF (x : UInt8) : (x.toUInt16 &&& 0x7FF).toNat = x.toNat := by
  have hx := x.toNat_lt
  rw [UInt16.toNat_and, UInt8.toNat_toUInt16]
  change (x.toNat &&& (2 ^ 11 - 1)) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod _ 11]
  exact Nat.mod_eq_of_lt (by omega)

theorem ram_get!_set!_ne (ram : ByteArray) (hsz : ram.size = 2048) (i j : Nat)
    (v : UInt8) (hj : j < 2048) (hne : i ≠ j) :
    (ram.set! i v).get! j = ram.get! j := by
  have hj_sz : j < ram.size := by rw [hsz]; exact hj
  have hj' : j < (ram.set! i v).size := by rw [ByteArray.size_set!]; exact hj_sz
  change (ram.set! i v).data[j]! = ram.data[j]!
  rw [getElem!_pos (ram.set! i v).data j hj', getElem!_pos ram.data j hj_sz]
  exact ByteArray.getElem_set!_ne ram i j v hne hj_sz

theorem ram_get!_set!_eq (ram : ByteArray) (hsz : ram.size = 2048) (i : Nat)
    (v : UInt8) (hi : i < 2048) :
    (ram.set! i v).get! i = v := by
  have hi_sz : i < ram.size := by rw [hsz]; exact hi
  have hi' : i < (ram.set! i v).size := by rw [ByteArray.size_set!]; exact hi_sz
  have h : (ram.set! i v)[i]'hi' = v := by
    simpa using ByteArray.getElem_set! ram i i v hi_sz hi_sz
  change (ram.set! i v).data[i]! = v
  rw [getElem!_pos (ram.set! i v).data i hi']
  exact h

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
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; exact rawRead_frozen_ne n a ha

private theorem busRead_dmaPending_pres (n : Nes) (hd : n.dmaPending = false) (a : UInt16) :
    (busRead n a).fst.dmaPending = false := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; rw [rawRead_dmaPending, hd]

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
private theorem setTa_ram (a : UInt16) (s : Nes) : ((setTa a).run s).2.ram = s.ram := rfl
private theorem setRm_frozen (v : UInt8) (s : Nes) : ((setRm v).run s).2.frozen = s.frozen := rfl
private theorem setRm_rm (v : UInt8) (s : Nes) : ((setRm v).run s).2.rm = v := rfl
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

private theorem localClean_step_core (n : Nes) (hc : LocalClean n) (hpc : n.pc ≥ 0x8000)
    (mn : Mn) (md : Mode) (hop : opTable[(romByteAt n.pc).toNat]! = (mn, md))
    (hsafe : NmiWriteSafe ((addr md).run (fetch.run n).2).2 mn) :
    (cpuTick.run n).snd = ((exec mn).run ((addr md).run (fetch.run n).2).2).2 ∧
    (cpuTick.run n).snd.prg = smbPrg ∧
    NmiQuiet (cpuTick.run n).snd := by
  rcases hc with ⟨hprg, hf, hd, hq⟩
  have hfc := fetch_clean n hprg hpc hf hd
  have hop_ft : opTable[(fetch.run n).1.toNat]! = (mn, md) := by rw [hfc.1]; exact hop
  obtain ⟨opc, s1, hft⟩ : ∃ opc s1, fetch.run n = (opc, s1) := ⟨_, _, rfl⟩
  have hft1 : (fetch.run n).1 = opc := by rw [hft]
  have hft2 : (fetch.run n).2 = s1 := by rw [hft]
  have hop' : opTable[opc.toNat]! = (mn, md) := by rw [← hft1]; exact hop_ft
  have hsafe' : NmiWriteSafe ((addr md).run s1).2 mn := by rw [← hft2]; exact hsafe
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hq (by rw [hft]; dsimp only; rw [hop']; exact hsafe')
  have hstep := heq hf
  rw [hft] at hstep; dsimp only at hstep; rw [hop'] at hstep; dsimp only at hstep; rw [← hft2] at hstep
  exact ⟨hstep, by rw [cpuTick_prg, hprg], hq'⟩

private theorem localClean_step_nonWrite (n : Nes) (hc : LocalClean n) (hpc : n.pc ≥ 0x8000)
    (mn : Mn) (md : Mode) (hop : opTable[(romByteAt n.pc).toNat]! = (mn, md))
    (hnowr : writesMemMn mn = false) :
    (cpuTick.run n).snd = ((exec mn).run ((addr md).run (fetch.run n).2).2).2 ∧
    (cpuTick.run n).snd.prg = smbPrg ∧
    NmiQuiet (cpuTick.run n).snd :=
  localClean_step_core n hc hpc mn md hop (fun hw => by rw [hnowr] at hw; cases hw)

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

private theorem postFetch_imm_clean (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) :
    ((addr .imm).run (fetch.run n).2).2.frozen = false ∧
    ((addr .imm).run (fetch.run n).2).2.rm = romByteAt (n.pc + 1) := by
  rcases hft1 : fetch.run n with ⟨_, s1⟩
  have hf1 := fetch_clean n hc.1 hpc0 hc.2.1 hc.2.2.1
  rw [hft1] at hf1
  rcases hft2 : fetch.run s1 with ⟨o2, s2⟩
  have hf2 := fetch_clean s1 hf1.2.2.1 (by rw [hf1.2.1]; exact hpc1) hf1.2.2.2.1 hf1.2.2.2.2
  rw [hft2] at hf2
  exact ⟨by change ((setRm (fetch.run s1).1).run (fetch.run s1).2).2.frozen = false; rw [hft2, setRm_frozen]; exact hf2.2.2.2.1,
         by change ((setRm (fetch.run s1).1).run (fetch.run s1).2).2.rm = _; rw [hft2, setRm_rm, hf2.1, hf1.2.1]⟩

private theorem postFetch_rel_clean (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) :
    ((addr .rel).run (fetch.run n).2).2.frozen = false ∧
    ((addr .rel).run (fetch.run n).2).2.ta = signExtend (romByteAt (n.pc + 1)) := by
  rcases hft1 : fetch.run n with ⟨_, s1⟩
  have hf1 := fetch_clean n hc.1 hpc0 hc.2.1 hc.2.2.1
  rw [hft1] at hf1
  rcases hft2 : fetch.run s1 with ⟨o2, s2⟩
  have hf2 := fetch_clean s1 hf1.2.2.1 (by rw [hf1.2.1]; exact hpc1) hf1.2.2.2.1 hf1.2.2.2.2
  rw [hft2] at hf2
  refine ⟨by change ((setTa _).run (fetch.run s1).2).2.frozen = false; rw [hft2, setTa_frozen]; exact hf2.2.2.2.1, ?_⟩
  have hrel := addr_rel_ta s1
  rw [hft2, hf2.1, hf1.2.1] at hrel
  exact hrel

private theorem postFetch_zpw_clean (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) :
    ((addr .zpw).run (fetch.run n).2).2.ta = (romByteAt (n.pc + 1)).toUInt16 ∧
    ((addr .zpw).run (fetch.run n).2).2.frozen = false := by
  rcases hft1 : fetch.run n with ⟨_, s1⟩
  have hf1 := fetch_clean n hc.1 hpc0 hc.2.1 hc.2.2.1
  rw [hft1] at hf1
  rcases hft2 : fetch.run s1 with ⟨z, s2⟩
  have hf2 := fetch_clean s1 hf1.2.2.1 (by rw [hf1.2.1]; exact hpc1) hf1.2.2.2.1 hf1.2.2.2.2
  rw [hft2] at hf2
  have hz : z = romByteAt (n.pc + 1) := hf2.1.trans (congrArg romByteAt hf1.2.1)
  change ((setTa (fetch.run s1).1.toUInt16).run (fetch.run s1).2).2.ta = _ ∧
    ((setTa (fetch.run s1).1.toUInt16).run (fetch.run s1).2).2.frozen = false
  rw [hft2, hz]
  exact ⟨rfl, hf2.2.2.2.1⟩

private theorem postFetch_zpr_clean (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000) :
    let s1 := ((addr .zpr).run (fetch.run n).2).2
    s1.ta = (romByteAt (n.pc + 1)).toUInt16 ∧
    s1.rm = n.ram.get! (romByteAt (n.pc + 1)).toNat ∧
    s1.frozen = false := by
  have hz := postFetch_zpw_clean n hc hpc0 hpc1
  have hb := postFetch_mode_base n .zpw hc.1 hc.2.2.1
  obtain ⟨m, hm⟩ : ∃ m, (addr .zpw).run (fetch.run n).2 = m := ⟨_, rfl⟩
  rw [hm] at hz hb
  have hlt := u8_toUInt16_lt_2000 (romByteAt (n.pc + 1))
  have hbind : addr .zpr = (addr .zpw >>= fun _ => do let a ← getTa; rdM a) := rfl
  change ((addr .zpr).run (fetch.run n).2).2.ta = _ ∧
    ((addr .zpr).run (fetch.run n).2).2.rm = _ ∧
    ((addr .zpr).run (fetch.run n).2).2.frozen = false
  rw [hbind, StateT.run_bind, bindId, hm, StateT.run_bind, bindId, getTa_run]
  refine ⟨?_, ?_, ?_⟩
  · change (busRead m.2 m.2.ta).1.ta = _; rw [busRead_ta, hz.1]
  · change (busRead m.2 m.2.ta).2 = _
    rw [hz.1, busRead_ram_val _ _ hlt, hb.2.2.2.2.2.2.1, u8_toUInt16_and_7FF]
  · exact rdM_frozen_ne m.2 hb.2.2.2.2.2.2.2.2 hz.2 m.2.ta (by rw [hz.1]; exact ne_4015_of_lt_2000 hlt)

private theorem postFetch_abw_clean (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536) :
    ((addr .abw).run (fetch.run n).2).2.ta = romWordAt (n.pc + 1) ∧
    ((addr .abw).run (fetch.run n).2).2.frozen = false := by
  have hta := postFetch_addr_abw_ta n hc.1 hpc0 (by simpa [modeLength] using hlt)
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
  refine ⟨hta, ?_⟩
  change (mAbw.run (fetch.run n).2).2.frozen = false
  rw [h1_snd]; unfold mAbw
  rw [StateT.run_bind, bindId, hft2]; dsimp only
  rw [StateT.run_bind, bindId, hft3]; dsimp only
  rw [setTa_frozen]; exact hf3.2.2.2.1

private theorem postFetch_abr_ram_clean (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hram : romWordAt (n.pc + 1) < 0x2000) :
    let s1 := ((addr .abr).run (fetch.run n).2).2
    s1.ta = romWordAt (n.pc + 1) ∧
    s1.rm = n.ram.get! (romWordAt (n.pc + 1) &&& 0x7FF).toNat ∧
    s1.frozen = false := by
  have hab := postFetch_abw_clean n hc hpc0 hpc1 hpc2 hlt
  have hb := postFetch_mode_base n .abw hc.1 hc.2.2.1
  obtain ⟨m, hm⟩ : ∃ m, (addr .abw).run (fetch.run n).2 = m := ⟨_, rfl⟩
  rw [hm] at hab hb
  have hbind : addr .abr = (addr .abw >>= fun _ => do let a ← getTa; rdM a) := rfl
  change ((addr .abr).run (fetch.run n).2).2.ta = _ ∧
    ((addr .abr).run (fetch.run n).2).2.rm = _ ∧
    ((addr .abr).run (fetch.run n).2).2.frozen = false
  rw [hbind, StateT.run_bind, bindId, hm, StateT.run_bind, bindId, getTa_run]
  refine ⟨?_, ?_, ?_⟩
  · change (busRead m.2 m.2.ta).1.ta = _; rw [busRead_ta, hab.1]
  · change (busRead m.2 m.2.ta).2 = _
    rw [hab.1, busRead_ram_val _ _ hram, hb.2.2.2.2.2.2.1]
  · exact rdM_frozen_ne m.2 hb.2.2.2.2.2.2.2.2 hab.2 m.2.ta (by rw [hab.1]; exact ne_4015_of_lt_2000 hram)

private theorem postFetch_ayr_rom_clean (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hrom : romWordAt (n.pc + 1) ≥ 0x8000)
    (hnw : (romWordAt (n.pc + 1)).toNat + 256 < 65536) :
    let s1 := ((addr .ayr).run (fetch.run n).2).2
    s1.rm = romByteAt (romWordAt (n.pc + 1) + n.y.toUInt16) ∧
    s1.frozen = false := by
  have hta := postFetch_addr_absY_ta n .ayr (Or.inr (Or.inl rfl)) hc.1 hpc0 (by simpa [modeLength] using hlt)
  have hb_ge : 0x8000 ≤ (romWordAt (n.pc + 1)).toNat := UInt16.le_iff_toNat_le.mp hrom
  have htarget_ge : romWordAt (n.pc + 1) + n.y.toUInt16 ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add, UInt8.toNat_toUInt16]
    have := n.y.toNat_lt
    change 0x8000 ≤ ((romWordAt (n.pc + 1)).toNat + n.y.toNat) % 65536; omega
  have hlo_ge : (((romByteAt (n.pc + 1)).toUInt16 + n.y.toUInt16) &&& (0xFF : UInt16) |||
      ((romByteAt (n.pc + 1 + 1)).toUInt16 <<< 8)) ≥ 0x8000 := by
    have hw : (romWordAt (n.pc + 1)).toNat = (romByteAt (n.pc + 1)).toNat + (romByteAt (n.pc + 1 + 1)).toNat * 256 :=
      u16_lo_hi_toNat (romByteAt (n.pc + 1)) (romByteAt (n.pc + 1 + 1))
    have hhi_ge : 0x80 ≤ (romByteAt (n.pc + 1 + 1)).toNat := by
      have := (romByteAt (n.pc + 1)).toNat_lt; omega
    have hlo_eq : (((romByteAt (n.pc + 1)).toUInt16 + n.y.toUInt16) &&& (0xFF : UInt16)) =
        (romByteAt (n.pc + 1) + n.y).toUInt16 := by
      apply UInt16.toNat.inj
      rw [UInt16.toNat_and, UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]
      have := (romByteAt (n.pc + 1)).toNat_lt; have := n.y.toNat_lt
      change (((romByteAt (n.pc + 1)).toNat + n.y.toNat) % 65536 &&& (2 ^ 8 - 1)) =
        ((romByteAt (n.pc + 1)).toNat + n.y.toNat) % 256
      rw [Nat.and_two_pow_sub_one_eq_mod _ 8]
      change (((romByteAt (n.pc + 1)).toNat + n.y.toNat) % 65536) % 256 =
        ((romByteAt (n.pc + 1)).toNat + n.y.toNat) % 256
      omega
    rw [hlo_eq, ge_iff_le, UInt16.le_iff_toNat_le, u16_lo_hi_toNat]
    change 0x8000 ≤ (romByteAt (n.pc + 1) + n.y).toNat + (romByteAt (n.pc + 1 + 1)).toNat * 256
    omega
  obtain ⟨_, s1, hft1⟩ : ∃ o1 s1, fetch.run n = (o1, s1) := ⟨_, _, rfl⟩
  have h1_snd : (fetch.run n).2 = s1 := by rw [hft1]
  have hf1 := fetch_clean n hc.1 hpc0 hc.2.1 hc.2.2.1
  rw [hft1] at hf1
  obtain ⟨lo, s2, hft2⟩ : ∃ lo s2, fetch.run s1 = (lo, s2) := ⟨_, _, rfl⟩
  have hf2 := fetch_clean s1 hf1.2.2.1 (by rw [hf1.2.1]; exact hpc1) hf1.2.2.2.1 hf1.2.2.2.2
  rw [hft2] at hf2
  obtain ⟨hi, s3, hft3⟩ : ∃ hi s3, fetch.run s2 = (hi, s3) := ⟨_, _, rfl⟩
  have hpc2' : s2.pc ≥ 0x8000 := by rw [hf2.2.1, hf1.2.1, UInt16.add_assoc]; exact hpc2
  have hf3 := fetch_clean s2 hf2.2.2.1 hpc2' hf2.2.2.2.1 hf2.2.2.2.2
  rw [hft3] at hf3
  have hlo : lo = romByteAt (n.pc + 1) := hf2.1.trans (congrArg romByteAt hf1.2.1)
  have hhi : hi = romByteAt (n.pc + 1 + 1) := hf3.1.trans (congrArg romByteAt (hf2.2.1.trans (congrArg (· + 1) hf1.2.1)))
  have h1y : s1.y = n.y := by rw [← h1_snd, fetch_run_y]
  have h3prg : s3.prg = smbPrg := hf3.2.2.1
  have h3fz : s3.frozen = false := hf3.2.2.2.1
  have h3dma : s3.dmaPending = false := hf3.2.2.2.2
  have hm_ayr : ((addr .ayr).run (fetch.run n).2).2 = ((mAbsIdx n.y true).run s1).2 := by
    have hb : addr .ayr = (do let s ← get; mAbsIdx s.y true) := rfl
    rw [h1_snd, hb, StateT.run_bind, bindId, StateT.run_get, pureId, h1y]
  rw [hm_ayr] at hta
  have hrm_fz : ((mAbsIdx n.y true).run s1).2.rm = romByteAt (romWordAt (n.pc + 1) + n.y.toUInt16) ∧
      ((mAbsIdx n.y true).run s1).2.frozen = false := by
    let ta0 := ((lo.toUInt16 + n.y.toUInt16) &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
    have hta0_ge : ta0 ≥ 0x8000 := by dsimp [ta0]; rw [hlo, hhi]; exact hlo_ge
    obtain ⟨m4, hm4⟩ : ∃ m4, (rdM ta0).run s3 = m4 := ⟨_, rfl⟩
    have hm4_fz : m4.2.frozen = false := by
      rw [← hm4]; exact rdM_frozen_ne s3 h3dma h3fz ta0 (ne_4015_of_ge_8000 hta0_ge)
    have hm4_dma : m4.2.dmaPending = false := by
      rw [← hm4]; exact busRead_dmaPending_pres s3 h3dma ta0
    have hm4_prg : m4.2.prg = smbPrg := by
      rw [← hm4]; change (busRead s3 ta0).1.prg = smbPrg; rw [busRead_prg, h3prg]
    have hm4_rm : m4.2.rm = romByteAt ta0 := by
      rw [← hm4]
      exact rd_eq_romByteAt s3 ta0 hta0_ge h3prg
    have hta_split : ((mAbsIdx n.y true).run s1).2 =
        if ((lo.toUInt16 + n.y.toUInt16) &&& 0xFF00 != 0) then
          ((rdM (ta0 + 0x100)).run { m4.2 with ta := ta0 + 0x100 }).2
        else { m4.2 with ta := ta0 } := by
      unfold mAbsIdx
      rw [StateT.run_bind, bindId, hft2]; dsimp only
      rw [StateT.run_bind, bindId, hft3]; dsimp only
      rw [StateT.run_bind, bindId, hm4]
      split
      · simp only [↓reduceIte, StateT.run_bind, bindId]; rfl
      · rfl
    rw [hta_split] at hta ⊢
    by_cases hc_cross : ((lo.toUInt16 + n.y.toUInt16) &&& 0xFF00 != 0) = true
    · simp only [hc_cross, ↓reduceIte] at hta ⊢
      have hta_eq : ta0 + 0x100 = romWordAt (n.pc + 1) + n.y.toUInt16 := by
        have hc_ne : ((lo.toUInt16 + n.y.toUInt16) &&& 0xFF00).toNat ≠ 0 := by
          intro hz
          have hb : ((lo.toUInt16 + n.y.toUInt16) &&& 0xFF00) = 0 := UInt16.toNat.inj hz
          simp [hb] at hc_cross
        have hsum_ge : 256 ≤ lo.toNat + n.y.toNat := by
          match Nat.lt_or_ge (lo.toNat + n.y.toNat) 256 with
          | Or.inr hge => exact hge
          | Or.inl hlt_s =>
          have hlo_lt : (lo.toUInt16 + n.y.toUInt16).toNat < 256 := by
            rw [UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]; omega
          have hz : ((lo.toUInt16 + n.y.toUInt16) &&& 0xFF00).toNat = 0 := by
            rw [UInt16.toNat_and]
            change (lo.toUInt16 + n.y.toUInt16).toNat &&& 65280 = 0
            apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_and, Nat.zero_testBit]
            by_cases hi8 : i < 8
            · have : Nat.testBit 65280 i = false := by
                match i, hi8 with
                | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
              rw [this]; exact Bool.and_false _
            · have : Nat.testBit (lo.toUInt16 + n.y.toUInt16).toNat i = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi8)))
              rw [this]; exact Bool.false_and _
          exact absurd hz hc_ne
        have hlo_eq : ((lo.toUInt16 + n.y.toUInt16) &&& (0xFF : UInt16)) = (lo + n.y).toUInt16 := by
          apply UInt16.toNat.inj
          rw [UInt16.toNat_and, UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]
          have := lo.toNat_lt; have := n.y.toNat_lt
          change ((lo.toNat + n.y.toNat) % 65536 &&& (2 ^ 8 - 1)) = (lo.toNat + n.y.toNat) % 256
          rw [Nat.and_two_pow_sub_one_eq_mod _ 8]; omega
        apply UInt16.toNat.inj
        have hta0_n : ta0.toNat = (lo + n.y).toNat + hi.toNat * 256 := by
          dsimp [ta0]; rw [hlo_eq]; exact u16_lo_hi_toNat _ _
        have hw_n : (romWordAt (n.pc + 1)).toNat = lo.toNat + hi.toNat * 256 := by
          rw [hlo, hhi]; exact u16_lo_hi_toNat _ _
        have hadd_n : (lo + n.y).toNat = lo.toNat + n.y.toNat - 256 := by
          have := lo.toNat_lt; have := n.y.toNat_lt
          rw [UInt8.toNat_add]; omega
        rw [UInt16.toNat_add, UInt16.toNat_add, hta0_n, hw_n, UInt8.toNat_toUInt16]
        change ((lo + n.y).toNat + hi.toNat * 256 + 256) % 65536 =
          (lo.toNat + hi.toNat * 256 + n.y.toNat) % 65536
        omega
      have hge1 : ta0 + 0x100 ≥ 0x8000 := by rw [hta_eq]; exact htarget_ge
      obtain ⟨m4', hm4'⟩ : ∃ m4' : Nes, { m4.2 with ta := ta0 + 0x100 } = m4' := ⟨_, rfl⟩
      have hm4'_dma : m4'.dmaPending = false := by rw [← hm4']; exact hm4_dma
      have hm4'_fz : m4'.frozen = false := by rw [← hm4']; exact hm4_fz
      have hm4'_prg : m4'.prg = smbPrg := by rw [← hm4']; exact hm4_prg
      rw [hm4']
      refine ⟨?_, ?_⟩
      · have hrd_rm : ∀ (st : Nes) (a : UInt16), ((rdM a).run st).2.rm = ((rd a).run st).1 := fun st a => by
          unfold rdM; rw [StateT.run_bind, bindId]; rfl
        rw [hrd_rm, rd_eq_romByteAt m4' (ta0 + 0x100) hge1 hm4'_prg, hta_eq]
      · exact rdM_frozen_ne m4' hm4'_dma hm4'_fz (ta0 + 0x100) (ne_4015_of_ge_8000 hge1)
    · have hnc : ((lo.toUInt16 + n.y.toUInt16) &&& 0xFF00 != 0) = false :=
        Bool.eq_false_iff.mpr hc_cross
      simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hta ⊢
      exact ⟨hm4_rm.trans (congrArg romByteAt hta), hm4_fz⟩
  dsimp only; rw [hm_ayr]; exact hrm_fz

-- Generic step helper keeping `addr`/`fetch` opaque under `s1`.
private theorem exec_modeStep_pure (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (mn : Mn) (md : Mode) (hop : opTable[(romByteAt n.pc).toNat]! = (mn, md))
    (hnowr : writesMemMn mn = false)
    (s1 : Nes) (hs1 : ((addr md).run (fetch.run n).2).2 = s1)
    (hfz : s1.frozen = false) :
    (cpuTick.run n).2 = ((exec mn).run s1).2 ∧
    s1.pc = n.pc + modeLength md ∧ s1.a = n.a ∧ s1.x = n.x ∧ s1.y = n.y ∧
    s1.p = n.p ∧ s1.s = n.s ∧ s1.ram = n.ram ∧ s1.prg = smbPrg ∧
    s1.frozen = false ∧ s1.dmaPending = false ∧ NmiQuiet ((exec mn).run s1).2 := by
  obtain ⟨hstep, _, hq'⟩ := localClean_step_nonWrite n hc hpc0 mn md hop hnowr
  have hb := postFetch_mode_base n md hc.1 hc.2.2.1
  rw [hs1] at hstep hb
  refine ⟨hstep, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hfz, hb.2.2.2.2.2.2.2.2, by rw [← hstep]; exact hq'⟩

-- Generic step theorems for ModeStep
theorem step_lda_imm (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xA9) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = romByteAt (n.pc + 1) ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDA, .imm) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have himm := postFetch_imm_clean n hc hpc0 hpc1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imm).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at himm
  have hp := exec_modeStep_pure n hc hpc0 .LDA .imm hop rfl s1 hs1 himm.1
  rw [hp.1]
  have hex : ((exec .LDA).run s1).2 = { s1 with a := s1.rm, p := setNZ s1.p s1.rm } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, himm.2, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_ldx_imm (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xA2) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = n.a ∧ n'.x = romByteAt (n.pc + 1) ∧ n'.y = n.y ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDX, .imm) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have himm := postFetch_imm_clean n hc hpc0 hpc1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imm).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at himm
  have hp := exec_modeStep_pure n hc hpc0 .LDX .imm hop rfl s1 hs1 himm.1
  rw [hp.1]
  have hex : ((exec .LDX).run s1).2 = { s1 with x := s1.rm, p := setNZ s1.p s1.rm } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, hp.2.2.1, himm.2, hp.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_ldy_imm (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xA0) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = romByteAt (n.pc + 1) ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDY, .imm) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have himm := postFetch_imm_clean n hc hpc0 hpc1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imm).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at himm
  have hp := exec_modeStep_pure n hc hpc0 .LDY .imm hop rfl s1 hs1 himm.1
  rw [hp.1]
  have hex : ((exec .LDY).run s1).2 = { s1 with y := s1.rm, p := setNZ s1.p s1.rm } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, himm.2, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_lda_zpr (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xA5) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = n.ram.get! (romByteAt (n.pc + 1)).toNat ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.p = setNZ n.p (n.ram.get! (romByteAt (n.pc + 1)).toNat) ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDA, .zpr) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hz := postFetch_zpr_clean n hc hpc0 hpc1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .zpr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hz
  have hp := exec_modeStep_pure n hc hpc0 .LDA .zpr hop rfl s1 hs1 hz.2.2
  rw [hp.1]
  have hex : ((exec .LDA).run s1).2 = { s1 with a := s1.rm, p := setNZ s1.p s1.rm } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, hz.2.1, hp.2.2.2.1, hp.2.2.2.2.1, by dsimp only; rw [hp.2.2.2.2.2.1, hz.2.1],
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_lda_abr_ram (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0xAD) (hram : romWordAt (n.pc + 1) < 0x2000) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.a = n.ram.get! (romWordAt (n.pc + 1) &&& 0x7FF).toNat ∧
    n'.x = n.x ∧ n'.y = n.y ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDA, .abr) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hab := postFetch_abr_ram_clean n hc hpc0 hpc1 hpc2 hlt hram
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .abr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hab
  have hp := exec_modeStep_pure n hc hpc0 .LDA .abr hop rfl s1 hs1 hab.2.2
  rw [hp.1]
  have hex : ((exec .LDA).run s1).2 = { s1 with a := s1.rm, p := setNZ s1.p s1.rm } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, hab.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_ldy_abr_ram (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0xAC) (hram : romWordAt (n.pc + 1) < 0x2000) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.a = n.a ∧ n'.x = n.x ∧
    n'.y = n.ram.get! (romWordAt (n.pc + 1) &&& 0x7FF).toNat ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDY, .abr) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hab := postFetch_abr_ram_clean n hc hpc0 hpc1 hpc2 hlt hram
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .abr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hab
  have hp := exec_modeStep_pure n hc hpc0 .LDY .abr hop rfl s1 hs1 hab.2.2
  rw [hp.1]
  have hex : ((exec .LDY).run s1).2 = { s1 with y := s1.rm, p := setNZ s1.p s1.rm } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hab.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_lda_ayr_rom (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0xB9) (hrom : romWordAt (n.pc + 1) ≥ 0x8000)
    (hnw : (romWordAt (n.pc + 1)).toNat + 256 < 65536) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.a = romByteAt (romWordAt (n.pc + 1) + n.y.toUInt16) ∧
    n'.x = n.x ∧ n'.y = n.y ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDA, .ayr) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hay := postFetch_ayr_rom_clean n hc hpc0 hpc1 hpc2 hlt hrom hnw
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .ayr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hay
  have hp := exec_modeStep_pure n hc hpc0 .LDA .ayr hop rfl s1 hs1 hay.2
  rw [hp.1]
  have hex : ((exec .LDA).run s1).2 = { s1 with a := s1.rm, p := setNZ s1.p s1.rm } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, hay.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_ldx_ayr_rom (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0xBE) (hrom : romWordAt (n.pc + 1) ≥ 0x8000)
    (hnw : (romWordAt (n.pc + 1)).toNat + 256 < 65536) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.a = n.a ∧
    n'.x = romByteAt (romWordAt (n.pc + 1) + n.y.toUInt16) ∧
    n'.y = n.y ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LDX, .ayr) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hay := postFetch_ayr_rom_clean n hc hpc0 hpc1 hpc2 hlt hrom hnw
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .ayr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hay
  have hp := exec_modeStep_pure n hc hpc0 .LDX .ayr hop rfl s1 hs1 hay.2
  rw [hp.1]
  have hex : ((exec .LDX).run s1).2 = { s1 with x := s1.rm, p := setNZ s1.p s1.rm } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, hp.2.2.1, hay.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_adc_ayr_rom (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0x79) (hrom : romWordAt (n.pc + 1) ≥ 0x8000)
    (hnw : (romWordAt (n.pc + 1)).toNat + 256 < 65536) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧
    n'.a = (adcF n.a (romByteAt (romWordAt (n.pc + 1) + n.y.toUInt16)) (n.p &&& Flag.C != 0)).1 ∧
    n'.x = n.x ∧ n'.y = n.y ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.ADC, .ayr) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hay := postFetch_ayr_rom_clean n hc hpc0 hpc1 hpc2 hlt hrom hnw
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .ayr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hay
  have hp := exec_modeStep_pure n hc hpc0 .ADC .ayr hop rfl s1 hs1 hay.2
  rw [hp.1]
  have hex : ((exec .ADC).run s1).2 =
      let r := adcF s1.a s1.rm (s1.p &&& Flag.C != 0)
      { s1 with a := r.1, p := setNZ (setFlag (setFlag s1.p Flag.C r.2.1) Flag.V r.2.2) r.1 } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, by dsimp only; rw [hp.2.2.1, hay.1, hp.2.2.2.2.2.1], hp.2.2.2.1, hp.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_and_imm (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x29) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = n.a &&& romByteAt (n.pc + 1) ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.AND, .imm) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have himm := postFetch_imm_clean n hc hpc0 hpc1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imm).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at himm
  have hp := exec_modeStep_pure n hc hpc0 .AND .imm hop rfl s1 hs1 himm.1
  rw [hp.1]
  have hex : ((exec .AND).run s1).2 = { s1 with a := s1.a &&& s1.rm, p := setNZ s1.p (s1.a &&& s1.rm) } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, by dsimp only; rw [hp.2.2.1, himm.2], hp.2.2.2.1, hp.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_lar_acc (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x4A) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 1 ∧ n'.a = n.a >>> 1 ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.LAR, .acc) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hfz := (postFetch_imp_frozen n hc hpc0 hpc1).2
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .acc).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hfz
  have hp := exec_modeStep_pure n hc hpc0 .LAR .acc hop rfl s1 hs1 hfz
  rw [hp.1]
  have hex : ((exec .LAR).run s1).2 =
      { s1 with a := s1.a >>> 1, p := setNZ (setFlag s1.p Flag.C (s1.a &&& 1 != 0)) (s1.a >>> 1) } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, by dsimp only; rw [hp.2.2.1], hp.2.2.2.1, hp.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_aal_acc (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x0A) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 1 ∧ n'.a = n.a <<< 1 ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.AAL, .acc) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hfz := (postFetch_imp_frozen n hc hpc0 hpc1).2
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .acc).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hfz
  have hp := exec_modeStep_pure n hc hpc0 .AAL .acc hop rfl s1 hs1 hfz
  rw [hp.1]
  have hex : ((exec .AAL).run s1).2 =
      { s1 with a := s1.a <<< 1, p := setNZ (setFlag s1.p Flag.C (s1.a &&& 0x80 != 0)) (s1.a <<< 1) } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, by dsimp only; rw [hp.2.2.1], hp.2.2.2.1, hp.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_tax (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xAA) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 1 ∧ n'.a = n.a ∧ n'.x = n.a ∧ n'.y = n.y ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.TAX, .imp) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hfz := (postFetch_imp_frozen n hc hpc0 hpc1).1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imp).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hfz
  have hp := exec_modeStep_pure n hc hpc0 .TAX .imp hop rfl s1 hs1 hfz
  rw [hp.1]
  have hex : ((exec .TAX).run s1).2 = { s1 with x := s1.a, p := setNZ s1.p s1.a } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, hp.2.2.1, hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_tay (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xA8) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 1 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.a ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.TAY, .imp) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hfz := (postFetch_imp_frozen n hc hpc0 hpc1).1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imp).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hfz
  have hp := exec_modeStep_pure n hc hpc0 .TAY .imp hop rfl s1 hs1 hfz
  rw [hp.1]
  have hex : ((exec .TAY).run s1).2 = { s1 with y := s1.a, p := setNZ s1.p s1.a } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_clc (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x18) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 1 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.p = setFlag n.p Flag.C false ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.CLC, .imp) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hfz := (postFetch_imp_frozen n hc hpc0 hpc1).1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imp).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hfz
  have hp := exec_modeStep_pure n hc hpc0 .CLC .imp hop rfl s1 hs1 hfz
  rw [hp.1]
  have hex : ((exec .CLC).run s1).2 = { s1 with p := setFlag s1.p Flag.C false } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, by dsimp only; rw [hp.2.2.2.2.2.1],
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_cmp_imm (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xC9) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.p = cmpP n.p n.a (romByteAt (n.pc + 1)) ∧
    n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.CMP, .imm) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have himm := postFetch_imm_clean n hc hpc0 hpc1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imm).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at himm
  have hp := exec_modeStep_pure n hc hpc0 .CMP .imm hop rfl s1 hs1 himm.1
  rw [hp.1]
  have hex : ((exec .CMP).run s1).2 = { s1 with p := cmpP s1.p s1.a s1.rm } := rfl
  rw [hex] at hp ⊢
  exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    by dsimp only; rw [hp.2.2.2.2.2.1, hp.2.2.1, himm.2],
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem step_branch (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000)
    (mn : Mn) (hbr : BranchMn mn = true)
    (hop : opTable[(romByteAt n.pc).toNat]! = (mn, .rel)) :
    let n' := (cpuTick.run n).2
    n'.pc = (if BranchCond mn n.p = true then n.pc + 2 + signExtend (romByteAt (n.pc + 1)) else n.pc + 2) ∧
    n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = n.p ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hnw : writesMemMn mn = false := by cases mn <;> first | exact absurd hbr (by decide) | rfl
  obtain ⟨hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 mn .rel hop hnw
  have hbase := postFetch_mode_base n .rel hc.1 hc.2.2.1
  have hrel := postFetch_rel_clean n hc hpc0 hpc1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .rel).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hbase hrel
  have hbp : ∀ (b : Bool) (s : Nes), s.pc ≥ 0x8000 → s.dmaPending = false →
      let s' := ((branch b).run s).2
      s'.pc = (if b = true then s.pc + s.ta else s.pc) ∧
      s'.a = s.a ∧ s'.x = s.x ∧ s'.y = s.y ∧ s'.p = s.p ∧ s'.s = s.s ∧ s'.ram = s.ram ∧
      s'.frozen = s.frozen ∧ s'.dmaPending = false := by
    intro b s hsp hsd
    have hne := ne_4015_of_ge_8000 hsp
    by_cases hb : b = true
    · obtain ⟨m1, hm1⟩ : ∃ m1, (rd s.pc).run s = m1 := ⟨_, rfl⟩
      have hm1_ta : m1.2.ta = s.ta := by rw [← hm1, rd_run]; exact busRead_ta s s.pc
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
        simp only [branch, hb, ↓reduceIte, StateT.run_bind, StateT.run_get, bindId, pureId, hm1, getTa_run]
        split <;> simp only [StateT.run_bind, StateT.run_modify, bindId] <;> rfl
      rw [hbr_rw]; simp only [hb, ↓reduceIte]
      split
      · obtain ⟨m2, hm2⟩ : ∃ m2, (rd s.pc).run m1.2 = m2 := ⟨_, rfl⟩
        rw [hm2]
        exact ⟨by rw [hm1_ta, UInt16.add_comm], by rw [← hm2, rd_run_a, hm1_a],
          by rw [← hm2, rd_run_x, hm1_x], by rw [← hm2, rd_run_y, hm1_y], by rw [← hm2, rd_run_p, hm1_p],
          by rw [← hm2, rd_run]; exact (busRead_s _ _).trans hm1_s,
          by rw [← hm2, rd_run]; exact (busRead_ram _ _).trans hm1_ram,
          by rw [← hm2, rd_run]; dsimp only; rw [busRead_frozen_ne _ hm1_dma s.pc hne, hm1_fz],
          by rw [← hm2, rd_run]; exact busRead_dmaPending_pres _ hm1_dma s.pc⟩
      · exact ⟨by rw [hm1_ta, UInt16.add_comm], hm1_a, hm1_x, hm1_y, hm1_p, hm1_s, hm1_ram, hm1_fz, hm1_dma⟩
    · have hbf := Bool.eq_false_iff.mpr hb
      simp [branch, hbf, hsd]
  have hp := hbp (BranchCond mn s1.p) s1 (by rw [hbase.1]; exact hpc2) hbase.2.2.2.2.2.2.2.2
  have heq := congrArg Prod.snd (exec_branch mn hbr s1)
  have hs1_pc : s1.pc = n.pc + 2 := hbase.1
  rw [hstep, heq]
  exact ⟨by rw [hp.1, hs1_pc, hbase.2.2.2.2.1, hrel.2],
    by rw [hp.2.1, hbase.2.1], by rw [hp.2.2.1, hbase.2.2.1], by rw [hp.2.2.2.1, hbase.2.2.2.1],
    by rw [hp.2.2.2.2.1, hbase.2.2.2.2.1], by rw [hp.2.2.2.2.2.1, hbase.2.2.2.2.2.1],
    by rw [hp.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1],
    by rw [← heq, ← hstep]; exact hprg',
    by rw [hp.2.2.2.2.2.2.2.1, hrel.1], hp.2.2.2.2.2.2.2.2,
    by rw [← heq, ← hstep]; exact hq'⟩

private theorem exec_store_ram (mn : Mn) (hs : mn = .STA ∨ mn = .STX ∨ mn = .STY)
    (s : Nes) (hram : s.ta < 0x2000) (hfz : s.frozen = false) (hd : s.dmaPending = false) :
    let v := match mn with | .STA => s.a | .STX => s.x | _ => s.y
    let s' := ((exec mn).run s).2
    s'.pc = s.pc ∧ s'.a = s.a ∧ s'.x = s.x ∧ s'.y = s.y ∧ s'.p = s.p ∧ s'.s = s.s ∧
    s'.ram = s.ram.set! (s.ta &&& 0x7FF).toNat v ∧
    s'.frozen = false ∧ s'.dmaPending = false := by
  have hwr : ∀ v : UInt8,
      (rawWrite s s.ta v).pc = s.pc ∧ (rawWrite s s.ta v).a = s.a ∧
      (rawWrite s s.ta v).x = s.x ∧ (rawWrite s s.ta v).y = s.y ∧
      (rawWrite s s.ta v).p = s.p ∧ (rawWrite s s.ta v).s = s.s ∧
      (rawWrite s s.ta v).ram = s.ram.set! (s.ta &&& 0x7FF).toNat v ∧
      (rawWrite s s.ta v).frozen = false ∧ (rawWrite s s.ta v).dmaPending = false := fun v => by
    refine ⟨rawWrite_pc _ _ _, rawWrite_a _ _ _, rawWrite_x _ _ _, rawWrite_y _ _ _, rawWrite_p _ _ _,
      rawWrite_s _ _ _, ?_, ?_, ?_⟩
    · rw [rawWrite_ram]; simp [hram]
    · rw [rawWrite_frozen_ne s s.ta v (ne_4015_of_lt_2000 hram), hfz]
    · rw [rawWrite_dmaPending_ne s s.ta v (ne_4014_of_lt_2000 hram), hd]
  rcases hs with rfl | rfl | rfl
  · exact hwr s.a
  · exact hwr s.x
  · exact hwr s.y

theorem step_sta_zpw (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x85) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = n.p ∧ n'.s = n.s ∧
    n'.ram = n.ram.set! (romByteAt (n.pc + 1)).toNat n.a ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.STA, .zpw) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hz := postFetch_zpw_clean n hc hpc0 hpc1
  have hlt := u8_toUInt16_lt_2000 (romByteAt (n.pc + 1))
  obtain ⟨hstep, hprg', hq'⟩ := localClean_step_core n hc hpc0 .STA .zpw hop (fun _ =>
    Or.inl ⟨rfl, Or.inl (by rw [hz.1]; exact isPpuCtrl_of_lt_2000 hlt)⟩)
  have hbase := postFetch_mode_base n .zpw hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .zpw).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hbase hz
  dsimp only at hbase
  have hex := exec_store_ram .STA (Or.inl rfl) s1 (by rw [hz.1]; exact hlt) hz.2 hbase.2.2.2.2.2.2.2.2
  dsimp only at hex
  rw [hstep] at hprg' hq' ⊢
  refine ⟨by rw [hex.1, hbase.1]; rfl, by rw [hex.2.1, hbase.2.1], by rw [hex.2.2.1, hbase.2.2.1],
    by rw [hex.2.2.2.1, hbase.2.2.2.1], by rw [hex.2.2.2.2.1, hbase.2.2.2.2.1],
    by rw [hex.2.2.2.2.2.1, hbase.2.2.2.2.2.1], ?_, hprg', hex.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2, hq'⟩
  rw [hex.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hz.1, u8_toUInt16_and_7FF, hbase.2.1]

theorem step_stx_zpw (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x86) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = n.p ∧ n'.s = n.s ∧
    n'.ram = n.ram.set! (romByteAt (n.pc + 1)).toNat n.x ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.STX, .zpw) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hz := postFetch_zpw_clean n hc hpc0 hpc1
  have hlt := u8_toUInt16_lt_2000 (romByteAt (n.pc + 1))
  obtain ⟨hstep, hprg', hq'⟩ := localClean_step_core n hc hpc0 .STX .zpw hop (fun _ =>
    Or.inr (Or.inl ⟨rfl, Or.inl (by rw [hz.1]; exact isPpuCtrl_of_lt_2000 hlt)⟩))
  have hbase := postFetch_mode_base n .zpw hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .zpw).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hbase hz
  dsimp only at hbase
  have hex := exec_store_ram .STX (Or.inr (Or.inl rfl)) s1 (by rw [hz.1]; exact hlt) hz.2 hbase.2.2.2.2.2.2.2.2
  dsimp only at hex
  rw [hstep] at hprg' hq' ⊢
  refine ⟨by rw [hex.1, hbase.1]; rfl, by rw [hex.2.1, hbase.2.1], by rw [hex.2.2.1, hbase.2.2.1],
    by rw [hex.2.2.2.1, hbase.2.2.2.1], by rw [hex.2.2.2.2.1, hbase.2.2.2.2.1],
    by rw [hex.2.2.2.2.2.1, hbase.2.2.2.2.2.1], ?_, hprg', hex.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2, hq'⟩
  rw [hex.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hz.1, u8_toUInt16_and_7FF, hbase.2.2.1]

theorem step_sty_zpw (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x84) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = n.p ∧ n'.s = n.s ∧
    n'.ram = n.ram.set! (romByteAt (n.pc + 1)).toNat n.y ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.STY, .zpw) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hz := postFetch_zpw_clean n hc hpc0 hpc1
  have hlt := u8_toUInt16_lt_2000 (romByteAt (n.pc + 1))
  obtain ⟨hstep, hprg', hq'⟩ := localClean_step_core n hc hpc0 .STY .zpw hop (fun _ =>
    Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by rw [hz.1]; exact isPpuCtrl_of_lt_2000 hlt)⟩)))
  have hbase := postFetch_mode_base n .zpw hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .zpw).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hbase hz
  dsimp only at hbase
  have hex := exec_store_ram .STY (Or.inr (Or.inr rfl)) s1 (by rw [hz.1]; exact hlt) hz.2 hbase.2.2.2.2.2.2.2.2
  dsimp only at hex
  rw [hstep] at hprg' hq' ⊢
  refine ⟨by rw [hex.1, hbase.1]; rfl, by rw [hex.2.1, hbase.2.1], by rw [hex.2.2.1, hbase.2.2.1],
    by rw [hex.2.2.2.1, hbase.2.2.2.1], by rw [hex.2.2.2.2.1, hbase.2.2.2.2.1],
    by rw [hex.2.2.2.2.2.1, hbase.2.2.2.2.2.1], ?_, hprg', hex.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2, hq'⟩
  rw [hex.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hz.1, u8_toUInt16_and_7FF, hbase.2.2.2.1]

theorem step_sta_abw_ram (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0x8D) (hram : romWordAt (n.pc + 1) < 0x2000) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = n.p ∧ n'.s = n.s ∧
    n'.ram = n.ram.set! (romWordAt (n.pc + 1) &&& 0x7FF).toNat n.a ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.STA, .abw) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hab := postFetch_abw_clean n hc hpc0 hpc1 hpc2 hlt
  obtain ⟨hstep, hprg', hq'⟩ := localClean_step_core n hc hpc0 .STA .abw hop (fun _ =>
    Or.inl ⟨rfl, Or.inl (by rw [hab.1]; exact isPpuCtrl_of_lt_2000 hram)⟩)
  have hbase := postFetch_mode_base n .abw hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .abw).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hbase hab
  dsimp only at hbase
  have hex := exec_store_ram .STA (Or.inl rfl) s1 (by rw [hab.1]; exact hram) hab.2 hbase.2.2.2.2.2.2.2.2
  dsimp only at hex
  rw [hstep] at hprg' hq' ⊢
  refine ⟨by rw [hex.1, hbase.1]; rfl, by rw [hex.2.1, hbase.2.1], by rw [hex.2.2.1, hbase.2.2.1],
    by rw [hex.2.2.2.1, hbase.2.2.2.1], by rw [hex.2.2.2.2.1, hbase.2.2.2.2.1],
    by rw [hex.2.2.2.2.2.1, hbase.2.2.2.2.2.1], ?_, hprg', hex.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2, hq'⟩
  rw [hex.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hab.1, hbase.2.1]

theorem step_sty_abw_ram (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0x8C) (hram : romWordAt (n.pc + 1) < 0x2000) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = n.p ∧ n'.s = n.s ∧
    n'.ram = n.ram.set! (romWordAt (n.pc + 1) &&& 0x7FF).toNat n.y ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.STY, .abw) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hab := postFetch_abw_clean n hc hpc0 hpc1 hpc2 hlt
  obtain ⟨hstep, hprg', hq'⟩ := localClean_step_core n hc hpc0 .STY .abw hop (fun _ =>
    Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by rw [hab.1]; exact isPpuCtrl_of_lt_2000 hram)⟩)))
  have hbase := postFetch_mode_base n .abw hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .abw).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hbase hab
  dsimp only at hbase
  have hex := exec_store_ram .STY (Or.inr (Or.inr rfl)) s1 (by rw [hab.1]; exact hram) hab.2 hbase.2.2.2.2.2.2.2.2
  dsimp only at hex
  rw [hstep] at hprg' hq' ⊢
  refine ⟨by rw [hex.1, hbase.1]; rfl, by rw [hex.2.1, hbase.2.1], by rw [hex.2.2.1, hbase.2.2.1],
    by rw [hex.2.2.2.1, hbase.2.2.2.1], by rw [hex.2.2.2.2.1, hbase.2.2.2.2.1],
    by rw [hex.2.2.2.2.2.1, hbase.2.2.2.2.2.1], ?_, hprg', hex.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2, hq'⟩
  rw [hex.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hab.1, hbase.2.2.2.1]

private theorem exec_inc_ram_clean (s : Nes) (hsz : s.ram.size = 2048) (hram : s.ta < 0x2000)
    (hfz : s.frozen = false) (hd : s.dmaPending = false) :
    let s' := ((exec .INC).run s).2
    s'.pc = s.pc ∧ s'.a = s.a ∧ s'.x = s.x ∧ s'.y = s.y ∧ s'.s = s.s ∧
    s'.ram = s.ram.set! (s.ta &&& 0x7FF).toNat (s.rm + 1) ∧
    s'.frozen = false ∧ s'.dmaPending = false := by
  have hrmw : ((exec .INC).run s).2 =
      let w1 := rawWrite s s.ta s.rm
      let w1' := { w1 with p := setNZ w1.p (s.rm + 1), rm := s.rm + 1 }
      rawWrite w1' w1'.ta (s.rm + 1) := by
    change ((rmw fun m _ => (m + 1, none)).run s).2 = _
    unfold rmw flag modP setRm wr
    simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure, bindId, pureId, getTa_run]
    rw [rawWrite_ta]
  rw [hrmw]
  dsimp only
  have hw1_ta : (rawWrite s s.ta s.rm).ta = s.ta := rawWrite_ta s s.ta s.rm
  have hw1_fz : (rawWrite s s.ta s.rm).frozen = false := by
    rw [rawWrite_frozen_ne s s.ta s.rm (ne_4015_of_lt_2000 hram), hfz]
  have hw1_dma : (rawWrite s s.ta s.rm).dmaPending = false := by
    rw [rawWrite_dmaPending_ne s s.ta s.rm (ne_4014_of_lt_2000 hram), hd]
  have hram_eq : (rawWrite { rawWrite s s.ta s.rm with
      p := setNZ (rawWrite s s.ta s.rm).p (s.rm + 1), rm := s.rm + 1 }
      (rawWrite s s.ta s.rm).ta (s.rm + 1)).ram =
      s.ram.set! (s.ta &&& 0x7FF).toNat (s.rm + 1) := by
    rw [hw1_ta, rawWrite_ram]
    change (if s.ta < 0x2000 then (rawWrite s s.ta s.rm).ram.set! (s.ta &&& 0x7FF).toNat (s.rm + 1)
            else (rawWrite s s.ta s.rm).ram) = _
    rw [rawWrite_ram]
    simp only [hram, ↓reduceIte]
    apply ByteArray.ext
    have hsz1 : (s.ram.set! (s.ta &&& 0x7FF).toNat s.rm).size = 2048 := by rw [ByteArray.size_set!, hsz]
    have hidx : (s.ta &&& 0x7FF).toNat < 2048 := by
      rw [UInt16.toNat_and]; change (s.ta.toNat &&& (2 ^ 11 - 1)) < 2048
      rw [Nat.and_two_pow_sub_one_eq_mod _ 11]; exact Nat.mod_lt _ (by omega)
    apply Array.ext
    · change (s.ram.set! (s.ta &&& 0x7FF).toNat s.rm |>.set! (s.ta &&& 0x7FF).toNat (s.rm + 1)).size =
        (s.ram.set! (s.ta &&& 0x7FF).toNat (s.rm + 1)).size
      rw [ByteArray.size_set!, hsz1, ByteArray.size_set!, hsz]
    · intro i hi1 hi2
      have hi : i < 2048 := by
        change i < (s.ram.set! (s.ta &&& 0x7FF).toNat (s.rm + 1)).size at hi2
        rw [ByteArray.size_set!, hsz] at hi2; exact hi2
      have hLHS : ((s.ram.set! (s.ta &&& 0x7FF).toNat s.rm).set! (s.ta &&& 0x7FF).toNat (s.rm + 1)).get! i =
          (s.ram.set! (s.ta &&& 0x7FF).toNat (s.rm + 1)).get! i := by
        by_cases heq : (s.ta &&& 0x7FF).toNat = i
        · subst heq
          exact (ram_get!_set!_eq _ hsz1 _ _ hidx).trans (ram_get!_set!_eq _ hsz _ _ hidx).symm
        · exact (ram_get!_set!_ne _ hsz1 _ _ _ hi heq).trans
            ((ram_get!_set!_ne _ hsz _ _ _ hi heq).trans (ram_get!_set!_ne _ hsz _ _ _ hi heq).symm)
      have h1 : ((s.ram.set! (s.ta &&& 0x7FF).toNat s.rm).set! (s.ta &&& 0x7FF).toNat (s.rm + 1)).get! i =
          ((s.ram.set! (s.ta &&& 0x7FF).toNat s.rm).set! (s.ta &&& 0x7FF).toNat (s.rm + 1)).data[i] :=
        getElem!_pos _ i hi1
      have h2 : (s.ram.set! (s.ta &&& 0x7FF).toNat (s.rm + 1)).get! i =
          (s.ram.set! (s.ta &&& 0x7FF).toNat (s.rm + 1)).data[i] :=
        getElem!_pos _ i hi2
      exact h1.symm.trans (hLHS.trans h2)
  refine ⟨by rw [rawWrite_pc]; exact rawWrite_pc _ _ _, by rw [rawWrite_a]; exact rawWrite_a _ _ _,
    by rw [rawWrite_x]; exact rawWrite_x _ _ _, by rw [rawWrite_y]; exact rawWrite_y _ _ _,
    by rw [rawWrite_s]; exact rawWrite_s _ _ _, hram_eq, ?_, ?_⟩
  · rw [hw1_ta, rawWrite_frozen_ne _ s.ta (s.rm + 1) (ne_4015_of_lt_2000 hram)]; exact hw1_fz
  · rw [hw1_ta, rawWrite_dmaPending_ne _ s.ta (s.rm + 1) (ne_4014_of_lt_2000 hram)]; exact hw1_dma

theorem step_inc_zpr (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hsz : n.ram.size = 2048) (hb : romByteAt n.pc = 0xE6) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 2 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.s = n.s ∧
    n'.ram = n.ram.set! (romByteAt (n.pc + 1)).toNat (n.ram.get! (romByteAt (n.pc + 1)).toNat + 1) ∧
    LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.INC, .zpr) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hz := postFetch_zpr_clean n hc hpc0 hpc1
  have hlt := u8_toUInt16_lt_2000 (romByteAt (n.pc + 1))
  obtain ⟨hstep, hprg', hq'⟩ := localClean_step_core n hc hpc0 .INC .zpr hop (fun _ =>
    Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      by rw [hz.1]; exact isPpuCtrl_of_lt_2000 hlt⟩)))
  have hbase := postFetch_mode_base n .zpr hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .zpr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hbase hz
  dsimp only at hbase
  have hex := exec_inc_ram_clean s1 (by rw [hbase.2.2.2.2.2.2.1, hsz]) (by rw [hz.1]; exact hlt) hz.2.2 hbase.2.2.2.2.2.2.2.2
  dsimp only at hex
  rw [hstep] at hprg' hq' ⊢
  refine ⟨by rw [hex.1, hbase.1]; rfl, by rw [hex.2.1, hbase.2.1], by rw [hex.2.2.1, hbase.2.2.1],
    by rw [hex.2.2.2.1, hbase.2.2.2.1], by rw [hex.2.2.2.2.1, hbase.2.2.2.2.2.1], ?_,
    hprg', hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2, hq'⟩
  rw [hex.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hz.1, u8_toUInt16_and_7FF, hz.2.1]

theorem step_inc_abr_ram (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hsz : n.ram.size = 2048) (hb : romByteAt n.pc = 0xEE) (hram : romWordAt (n.pc + 1) < 0x2000) :
    let idx := (romWordAt (n.pc + 1) &&& 0x7FF).toNat
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.s = n.s ∧
    n'.ram = n.ram.set! idx (n.ram.get! idx + 1) ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.INC, .abr) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  have hab := postFetch_abr_ram_clean n hc hpc0 hpc1 hpc2 hlt hram
  obtain ⟨hstep, hprg', hq'⟩ := localClean_step_core n hc hpc0 .INC .abr hop (fun _ =>
    Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      by rw [hab.1]; exact isPpuCtrl_of_lt_2000 hram⟩)))
  have hbase := postFetch_mode_base n .abr hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .abr).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hbase hab
  dsimp only at hbase
  have hex := exec_inc_ram_clean s1 (by rw [hbase.2.2.2.2.2.2.1, hsz]) (by rw [hab.1]; exact hram) hab.2.2 hbase.2.2.2.2.2.2.2.2
  dsimp only at hex
  rw [hstep] at hprg' hq' ⊢
  refine ⟨by rw [hex.1, hbase.1]; rfl, by rw [hex.2.1, hbase.2.1], by rw [hex.2.2.1, hbase.2.2.1],
    by rw [hex.2.2.2.1, hbase.2.2.2.1], by rw [hex.2.2.2.2.1, hbase.2.2.2.2.2.1], ?_,
    hprg', hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2, hq'⟩
  rw [hex.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hab.1, hab.2.1]

theorem step_jmp_abw (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0x4C) :
    let n' := (cpuTick.run n).2
    n'.pc = romWordAt (n.pc + 1) ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧
    n'.p = n.p ∧ n'.s = n.s ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.JMP, .abw) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  obtain ⟨hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 .JMP .abw hop rfl
  have hbase := postFetch_mode_base n .abw hc.1 hc.2.2.1
  have hab := postFetch_abw_clean n hc hpc0 hpc1 hpc2 hlt
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .abw).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hbase hab
  dsimp only at hbase
  have hex : ((exec .JMP).run s1).2 = { s1 with pc := s1.ta } := rfl
  rw [hstep, hex] at hprg' hq' ⊢
  exact ⟨hab.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2.1,
    hbase.2.2.2.2.2.2.1, hprg', hab.2, hbase.2.2.2.2.2.2.2.2, hq'⟩

private theorem exec_push_props (s : Nes) (v : UInt8) (hfz : s.frozen = false) (hd : s.dmaPending = false) :
    let s' := ((push v).run s).2
    s'.pc = s.pc ∧ s'.a = s.a ∧ s'.x = s.x ∧ s'.y = s.y ∧ s'.p = s.p ∧ s'.s = s.s - 1 ∧
    s'.ram = s.ram.set! (stackAddr s.s &&& 0x7FF).toNat v ∧
    s'.frozen = false ∧ s'.dmaPending = false := by
  have hsa := u8_stack_arith s.s
  have hp_eq : ((push v).run s).2 = rawWrite { s with s := s.s - 1 } (stackAddr s.s) v := rfl
  dsimp only
  rw [hp_eq]
  refine ⟨rawWrite_pc _ _ _, rawWrite_a _ _ _, rawWrite_x _ _ _, rawWrite_y _ _ _, rawWrite_p _ _ _,
    rawWrite_s _ _ _, ?_, ?_, ?_⟩
  · rw [rawWrite_ram]; simp only [hsa.2.2.1, ↓reduceIte]
  · rw [rawWrite_frozen_ne _ _ v hsa.2.2.2.2.1, hfz]
  · rw [rawWrite_dmaPending_ne _ _ v hsa.2.2.2.1, hd]

theorem step_pha (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x48) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 1 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = n.p ∧ n'.s = n.s - 1 ∧
    n'.ram = n.ram.set! (stackAddr n.s &&& 0x7FF).toNat n.a ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.PHA, .imp) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  obtain ⟨hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 .PHA .imp hop rfl
  have hbase := postFetch_mode_base n .imp hc.1 hc.2.2.1
  have hfz := (postFetch_imp_frozen n hc hpc0 hpc1).1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imp).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hbase hfz
  dsimp only at hbase
  have hex := exec_push_props s1 s1.a hfz hbase.2.2.2.2.2.2.2.2
  dsimp only at hex
  have hpha : ((exec .PHA).run s1).2 = ((push s1.a).run s1).2 := rfl
  rw [hstep, hpha] at hprg' hq' ⊢
  exact ⟨by rw [hex.1, hbase.1]; rfl, by rw [hex.2.1, hbase.2.1], by rw [hex.2.2.1, hbase.2.2.1],
    by rw [hex.2.2.2.1, hbase.2.2.2.1], by rw [hex.2.2.2.2.1, hbase.2.2.2.2.1],
    by rw [hex.2.2.2.2.2.1, hbase.2.2.2.2.2.1],
    by rw [hex.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.1, hbase.2.1],
    hprg', hex.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2, hq'⟩

theorem step_pla (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x68) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 1 ∧ n'.a = n.ram.get! (stackAddr (n.s + 1) &&& 0x7FF).toNat ∧
    n'.x = n.x ∧ n'.y = n.y ∧ n'.s = n.s + 1 ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.PLA, .imp) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  obtain ⟨hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 .PLA .imp hop rfl
  have hbase := postFetch_mode_base n .imp hc.1 hc.2.2.1
  have hfz := (postFetch_imp_frozen n hc hpc0 hpc1).1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imp).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hbase hfz
  dsimp only at hbase
  have hpla : ((exec .PLA).run s1).2 =
      let r1 := (rd s1.pc).run { s1 with s := s1.s + 1 }
      let r2 := (rd (stackAddr (s1.s + 1))).run r1.2
      { r2.2 with a := r2.1, p := setNZ r2.2.p r2.1 } := by
    unfold exec pullS
    simp only [StateT.run_bind, StateT.run_modifyGet, bindId]
    rfl
  have hsa := u8_stack_arith (s1.s + 1)
  have hne_pc : s1.pc ≠ 0x4015 := ne_4015_of_ge_8000 (by rw [hbase.1]; exact hpc1)
  obtain ⟨r1, hr1⟩ : ∃ r1, (rd s1.pc).run { s1 with s := s1.s + 1 } = r1 := ⟨_, rfl⟩
  have hr1_pc : r1.2.pc = s1.pc := by rw [← hr1, rd_run]; exact busRead_pc _ _
  have hr1_x : r1.2.x = s1.x := by rw [← hr1, rd_run_x]
  have hr1_y : r1.2.y = s1.y := by rw [← hr1, rd_run_y]
  have hr1_s : r1.2.s = s1.s + 1 := by rw [← hr1, rd_run]; exact busRead_s _ _
  have hr1_ram : r1.2.ram = s1.ram := by rw [← hr1, rd_run]; exact busRead_ram _ _
  have hr1_fz : r1.2.frozen = false := by
    rw [← hr1, rd_run]; dsimp only
    rw [busRead_frozen_ne { s1 with s := s1.s + 1 } hbase.2.2.2.2.2.2.2.2 s1.pc hne_pc]; exact hfz
  have hr1_dma : r1.2.dmaPending = false := by
    rw [← hr1, rd_run]; exact busRead_dmaPending_pres { s1 with s := s1.s + 1 } hbase.2.2.2.2.2.2.2.2 s1.pc
  rw [hstep, hpla] at hprg' hq' ⊢
  dsimp only at hprg' hq' ⊢
  rw [hr1] at hprg' hq' ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hprg', ?_, ?_, hq'⟩
  · change (busRead r1.2 _).1.pc = _; rw [busRead_pc, hr1_pc, hbase.1]; rfl
  · change (busRead r1.2 _).2 = _
    rw [busRead_ram_val r1.2 _ hsa.2.2.1, hr1_ram, hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.1]
  · change (busRead r1.2 _).1.x = _; rw [busRead_x, hr1_x, hbase.2.2.1]
  · change (busRead r1.2 _).1.y = _; rw [busRead_y, hr1_y, hbase.2.2.2.1]
  · change (busRead r1.2 _).1.s = _; rw [busRead_s, hr1_s, hbase.2.2.2.2.2.1]
  · change (busRead r1.2 _).1.ram = _; rw [busRead_ram, hr1_ram, hbase.2.2.2.2.2.2.1]
  · change (busRead r1.2 _).1.frozen = false; rw [busRead_frozen_ne r1.2 hr1_dma _ hsa.2.2.2.2.1, hr1_fz]
  · change (busRead r1.2 _).1.dmaPending = false; exact busRead_dmaPending_pres r1.2 hr1_dma _

theorem step_jsr_abw (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hpc3 : n.pc + 3 ≥ 0x8000)
    (hlt : n.pc.toNat + 3 < 65536) (hb : romByteAt n.pc = 0x20) :
    let n' := (cpuTick.run n).2
    n'.pc = romWordAt (n.pc + 1) ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = n.p ∧
    n'.s = n.s - 2 ∧
    n'.ram = (n.ram.set! (stackAddr n.s &&& 0x7FF).toNat ((n.pc + 2) >>> 8).toUInt8).set!
      (stackAddr (n.s - 1) &&& 0x7FF).toNat (n.pc + 2).toUInt8 ∧
    LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.JSR, .abw) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  obtain ⟨hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 .JSR .abw hop rfl
  have hbase := postFetch_mode_base n .abw hc.1 hc.2.2.1
  have hab := postFetch_abw_clean n hc hpc0 hpc1 hpc2 hlt
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .abw).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hbase hab
  dsimp only at hbase
  have hpc_sub : s1.pc - 1 = n.pc + 2 := by
    rw [hbase.1, show modeLength .abw = 3 from rfl,
        show (n.pc + 3 : UInt16) = (n.pc + 2) + 1 by rw [UInt16.add_assoc]; rfl,
        UInt16.add_sub_cancel]
  have hne_pc : s1.pc ≠ 0x4015 := ne_4015_of_ge_8000 (by rw [hbase.1]; exact hpc3)
  have hjsr : ((exec .JSR).run s1).2 =
      let r1 := (rd s1.pc).run s1
      let pc1 := r1.2.pc - 1
      let p1 := ((push (pc1 >>> 8).toUInt8).run r1.2).2
      let p2 := ((push pc1.toUInt8).run p1).2
      { p2 with pc := p2.ta } := by
    unfold exec
    simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, bindId, pureId]
  obtain ⟨r1, hr1⟩ : ∃ r1, (rd s1.pc).run s1 = r1 := ⟨_, rfl⟩
  have hr1_pc : r1.2.pc = s1.pc := by rw [← hr1, rd_run]; exact busRead_pc _ _
  have hr1_ta : r1.2.ta = s1.ta := by rw [← hr1, rd_run]; exact busRead_ta _ _
  have hr1_a : r1.2.a = s1.a := by rw [← hr1, rd_run_a]
  have hr1_x : r1.2.x = s1.x := by rw [← hr1, rd_run_x]
  have hr1_y : r1.2.y = s1.y := by rw [← hr1, rd_run_y]
  have hr1_p : r1.2.p = s1.p := by rw [← hr1, rd_run_p]
  have hr1_s : r1.2.s = s1.s := by rw [← hr1, rd_run]; exact busRead_s _ _
  have hr1_ram : r1.2.ram = s1.ram := by rw [← hr1, rd_run]; exact busRead_ram _ _
  have hr1_fz : r1.2.frozen = false := by
    rw [← hr1, rd_run]; dsimp only; rw [busRead_frozen_ne _ hbase.2.2.2.2.2.2.2.2 s1.pc hne_pc, hab.2]
  have hr1_dma : r1.2.dmaPending = false := by
    rw [← hr1, rd_run]; exact busRead_dmaPending_pres _ hbase.2.2.2.2.2.2.2.2 s1.pc
  have hp1 := exec_push_props r1.2 ((r1.2.pc - 1) >>> 8).toUInt8 hr1_fz hr1_dma
  dsimp only at hp1
  have hp2 := exec_push_props ((push ((r1.2.pc - 1) >>> 8).toUInt8).run r1.2).2 (r1.2.pc - 1).toUInt8
    hp1.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2
  dsimp only at hp2
  have hp1_ta : ((push ((r1.2.pc - 1) >>> 8).toUInt8).run r1.2).2.ta = r1.2.ta := rawWrite_ta _ _ _
  have hp2_ta : ((push (r1.2.pc - 1).toUInt8).run ((push ((r1.2.pc - 1) >>> 8).toUInt8).run r1.2).2).2.ta = r1.2.ta :=
    (rawWrite_ta _ _ _).trans hp1_ta
  have hs_sub2 : s1.s - 1 - 1 = s1.s - 2 := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have := s1.s.toNat_lt
    simp only [UInt8.toNat_toBitVec, UInt8.toNat_sub,
      show (1 : UInt8).toNat = 1 from rfl, show (2 : UInt8).toNat = 2 from rfl]
    omega
  rw [hstep, hjsr, hr1] at hprg' hq' ⊢
  dsimp only
  refine ⟨by rw [hp2_ta, hr1_ta, hab.1], by rw [hp2.2.1, hp1.2.1, hr1_a, hbase.2.1],
    by rw [hp2.2.2.1, hp1.2.2.1, hr1_x, hbase.2.2.1], by rw [hp2.2.2.2.1, hp1.2.2.2.1, hr1_y, hbase.2.2.2.1],
    by rw [hp2.2.2.2.2.1, hp1.2.2.2.2.1, hr1_p, hbase.2.2.2.2.1],
    by rw [hp2.2.2.2.2.2.1, hp1.2.2.2.2.2.1, hr1_s, hs_sub2, hbase.2.2.2.2.2.1],
    by rw [hp2.2.2.2.2.2.2.1, hp1.2.2.2.2.2.2.1, hp1.2.2.2.2.2.1, hr1_ram, hr1_s, hr1_pc, hpc_sub,
           hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.1],
    hprg', hp2.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2, hq'⟩

theorem step_rts_imp (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0x60) :
    let lo := n.ram.get! (stackAddr (n.s + 1) &&& 0x7FF).toNat
    let hi := n.ram.get! (stackAddr (n.s + 2) &&& 0x7FF).toNat
    let n' := (cpuTick.run n).2
    n'.pc = (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + 1 ∧
    n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.p = n.p ∧
    n'.s = n.s + 2 ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.RTS, .imp) := by rw [hb]; exact opTable_of_mem (by simp [modeOpSpecs])
  obtain ⟨hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 .RTS .imp hop rfl
  have hfz := (postFetch_imp_frozen n hc hpc0 hpc1).1
  have hbase := postFetch_mode_base n .imp hc.1 hc.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imp).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  rw [hs1] at hstep hfz hbase
  dsimp only at hbase
  have hne_pc : s1.pc ≠ 0x4015 := ne_4015_of_ge_8000 (by rw [hbase.1]; exact hpc1)
  have hs1_st1 := u8_stack_arith (s1.s + 1)
  have hs1_st2 := u8_stack_arith (s1.s + 2)
  have hrts : ((exec .RTS).run s1).2 =
      let r1 := (rd s1.pc).run { s1 with s := s1.s + 1 }
      let r2 := (rd r1.2.pc).run r1.2
      let lo := (rd (stackAddr (s1.s + 1))).run r2.2
      let hi := (rd (stackAddr (lo.2.s + 1))).run { lo.2 with s := lo.2.s + 1 }
      { hi.2 with pc := (lo.1.toUInt16 ||| (hi.1.toUInt16 <<< 8)) + 1 } := by
    unfold exec pullS
    simp only [StateT.run_bind, StateT.run_get, StateT.run_modifyGet, StateT.run_modify, bindId]
    rfl
  have hs_add11 : s1.s + 1 + 1 = s1.s + 2 := by rw [UInt8.add_assoc]; rfl
  obtain ⟨r1, hr1⟩ : ∃ r1, (rd s1.pc).run { s1 with s := s1.s + 1 } = r1 := ⟨_, rfl⟩
  have hr1_pc : r1.2.pc = s1.pc := by rw [← hr1, rd_run]; exact busRead_pc { s1 with s := s1.s + 1 } s1.pc
  have hr1_a : r1.2.a = s1.a := by rw [← hr1, rd_run_a]
  have hr1_x : r1.2.x = s1.x := by rw [← hr1, rd_run_x]
  have hr1_y : r1.2.y = s1.y := by rw [← hr1, rd_run_y]
  have hr1_p : r1.2.p = s1.p := by rw [← hr1, rd_run_p]
  have hr1_s : r1.2.s = s1.s + 1 := by rw [← hr1, rd_run]; exact busRead_s { s1 with s := s1.s + 1 } s1.pc
  have hr1_ram : r1.2.ram = s1.ram := by rw [← hr1, rd_run]; exact busRead_ram { s1 with s := s1.s + 1 } s1.pc
  have hr1_fz : r1.2.frozen = false := by
    rw [← hr1, rd_run]; dsimp only
    rw [busRead_frozen_ne { s1 with s := s1.s + 1 } hbase.2.2.2.2.2.2.2.2 s1.pc hne_pc]; exact hfz
  have hr1_dma : r1.2.dmaPending = false := by
    rw [← hr1, rd_run]; exact busRead_dmaPending_pres { s1 with s := s1.s + 1 } hbase.2.2.2.2.2.2.2.2 s1.pc
  obtain ⟨r2, hr2⟩ : ∃ r2, (rd r1.2.pc).run r1.2 = r2 := ⟨_, rfl⟩
  have hr2_a : r2.2.a = s1.a := by rw [← hr2, rd_run_a, hr1_a]
  have hr2_x : r2.2.x = s1.x := by rw [← hr2, rd_run_x, hr1_x]
  have hr2_y : r2.2.y = s1.y := by rw [← hr2, rd_run_y, hr1_y]
  have hr2_p : r2.2.p = s1.p := by rw [← hr2, rd_run_p, hr1_p]
  have hr2_s : r2.2.s = s1.s + 1 := by rw [← hr2, rd_run]; exact (busRead_s _ _).trans hr1_s
  have hr2_ram : r2.2.ram = s1.ram := by rw [← hr2, rd_run]; exact (busRead_ram _ _).trans hr1_ram
  have hr2_fz : r2.2.frozen = false := by
    rw [← hr2, rd_run]; dsimp only; rw [busRead_frozen_ne _ hr1_dma _ (by rw [hr1_pc]; exact hne_pc), hr1_fz]
  have hr2_dma : r2.2.dmaPending = false := by rw [← hr2, rd_run]; exact busRead_dmaPending_pres _ hr1_dma _
  obtain ⟨lo, hlo⟩ : ∃ lo, (rd (stackAddr (s1.s + 1))).run r2.2 = lo := ⟨_, rfl⟩
  have hlo_1 : lo.1 = s1.ram.get! (stackAddr (s1.s + 1) &&& 0x7FF).toNat := by
    rw [← hlo, rd_run]; dsimp only; rw [busRead_ram_val _ _ hs1_st1.2.2.1, hr2_ram]
  have hlo_a : lo.2.a = s1.a := by rw [← hlo, rd_run_a, hr2_a]
  have hlo_x : lo.2.x = s1.x := by rw [← hlo, rd_run_x, hr2_x]
  have hlo_y : lo.2.y = s1.y := by rw [← hlo, rd_run_y, hr2_y]
  have hlo_p : lo.2.p = s1.p := by rw [← hlo, rd_run_p, hr2_p]
  have hlo_s : lo.2.s = s1.s + 1 := by rw [← hlo, rd_run]; exact (busRead_s _ _).trans hr2_s
  have hlo_ram : lo.2.ram = s1.ram := by rw [← hlo, rd_run]; exact (busRead_ram _ _).trans hr2_ram
  have hlo_fz : lo.2.frozen = false := by
    rw [← hlo, rd_run]; dsimp only; rw [busRead_frozen_ne _ hr2_dma _ hs1_st1.2.2.2.2.1, hr2_fz]
  have hlo_dma : lo.2.dmaPending = false := by rw [← hlo, rd_run]; exact busRead_dmaPending_pres _ hr2_dma _
  obtain ⟨hi, hhi⟩ : ∃ hi, (rd (stackAddr (lo.2.s + 1))).run { lo.2 with s := lo.2.s + 1 } = hi := ⟨_, rfl⟩
  have hhi_1 : hi.1 = s1.ram.get! (stackAddr (s1.s + 2) &&& 0x7FF).toNat := by
    rw [← hhi, hlo_s, hs_add11, rd_run]; dsimp only; rw [busRead_ram_val _ _ hs1_st2.2.2.1, hlo_ram]
  have hhi_a : hi.2.a = s1.a := by rw [← hhi, rd_run_a, hlo_a]
  have hhi_x : hi.2.x = s1.x := by rw [← hhi, rd_run_x, hlo_x]
  have hhi_y : hi.2.y = s1.y := by rw [← hhi, rd_run_y, hlo_y]
  have hhi_p : hi.2.p = s1.p := by rw [← hhi, rd_run_p, hlo_p]
  have hhi_s : hi.2.s = s1.s + 2 := by rw [← hhi, rd_run]; exact (busRead_s _ _).trans (by dsimp only; rw [hlo_s, hs_add11])
  have hhi_ram : hi.2.ram = s1.ram := by rw [← hhi, rd_run]; exact (busRead_ram _ _).trans hlo_ram
  have hhi_fz : hi.2.frozen = false := by
    rw [← hhi, rd_run]; dsimp only
    rw [busRead_frozen_ne { lo.2 with s := lo.2.s + 1 } hlo_dma (stackAddr (lo.2.s + 1))
      (by rw [hlo_s, hs_add11]; exact hs1_st2.2.2.2.2.1)]
    exact hlo_fz
  have hhi_dma : hi.2.dmaPending = false := by
    rw [← hhi, rd_run]; exact busRead_dmaPending_pres { lo.2 with s := lo.2.s + 1 } hlo_dma (stackAddr (lo.2.s + 1))
  rw [hstep, hrts] at hprg' hq' ⊢
  change (let r1 := (rd s1.pc).run { s1 with s := s1.s + 1 }
          let r2 := (rd r1.2.pc).run r1.2
          let lo := (rd (stackAddr (s1.s + 1))).run r2.2
          let hi := (rd (stackAddr (lo.2.s + 1))).run { lo.2 with s := lo.2.s + 1 }
          { hi.2 with pc := (lo.1.toUInt16 ||| (hi.1.toUInt16 <<< 8)) + 1 }).pc = _ ∧ _
  simp only [hr1, hr2, hlo, hhi] at hprg' hq' ⊢
  exact ⟨by rw [hlo_1, hhi_1, hbase.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1],
    by rw [hhi_a, hbase.2.1], by rw [hhi_x, hbase.2.2.1], by rw [hhi_y, hbase.2.2.2.1],
    by rw [hhi_p, hbase.2.2.2.2.1], by rw [hhi_s, hbase.2.2.2.2.2.1],
    by rw [hhi_ram, hbase.2.2.2.2.2.2.1],
    hprg', hhi_fz, hhi_dma, hq'⟩

end ModeStep

/-! ## Section 2: `highStackAbsXSites` (20 PCs) Audit & Symbolic Entry Bounds -/

/-- The 3 `highStackAbsXSites` whose `X` bound is set directly by the preceding instructions. -/
def absXLocalEntrySites : List UInt16 := [0x84FA, 0x8F80, 0xB8A2]

/-- The 2 `AddToScore` loop sites (`$8F87`, `$8F91`) decrementing `X` from `5` down to `0`. -/
def absXAddToScoreLoopSites : List UInt16 := [0x8F87, 0x8F91]

/-- The 15 `ObjectOffset` (`$08`) floatey-number / shell-chain sites (`X ≤ 6`). -/
def absXObjOffsetSites : List UInt16 :=
  [0x84CE, 0x84D7, 0x84DB, 0x8534, 0xC9A0, 0xC9A6, 0xD5A5, 0xD5AA,
   0xD83C, 0xDA11, 0xDA16, 0xDA1B, 0xDA21, 0xDAED, 0xDB11]

/-- Kernel-checked partition and ROM table audit for all 20 `highStackAbsXSites`. -/
theorem highStackAbsX_partition_cert :
    (highStackAbsXSites.length == 20 &&
     absXLocalEntrySites.length == 3 &&
     absXAddToScoreLoopSites.length == 2 &&
     absXObjOffsetSites.length == 15 &&
     highStackAbsXSites.all (fun pc =>
       absXLocalEntrySites.contains pc || absXAddToScoreLoopSites.contains pc ||
       absXObjOffsetSites.contains pc) &&
     highStackAbsXSites.all (fun pc => decide ((romWordAt (pc + 1)).toNat + 0xA8 ≤ 0x1DC)) &&
     (List.range 5).all (fun i => decide ((romByteAt (0xB850 + i.toUInt16)).toNat ≤ 4))) = true := by
  native_decide

private theorem romSlice_absX_cert :
    ModeStep.romSliceEq 0x84F0 [0x4A, 0x4A, 0x4A, 0x4A, 0xAA, 0xB9, 0xB7, 0x84, 0x29, 0x0F] &&
    (romWordAt 0x84F6 == 0x84B7) &&
    ModeStep.romSliceEq 0x8F7E [0xA2, 0x06] &&
    ModeStep.romSliceEq 0xB899 [0xAC, 0x0F, 0x01, 0xB9, 0x4B, 0xB8, 0xBE, 0x50, 0xB8] &&
    (romWordAt 0xB89A == 0x010F) && (romWordAt 0xB89D == 0xB84B) && (romWordAt 0xB8A0 == 0xB850) := by
  native_decide

/-- Unconditional 7-tick symbolic proof at `$84F0→$84FA`: four `LSR A` + `TAX` + `LDA $84B7,Y` + `AND #$0F`
enter `$84FA` with `X ≤ 15`. -/
theorem guard_84f0_to_84fa_exec7 (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x84F0) :
    let m := Bounds.tickN 7 n
    m.pc = 0x84FA ∧ m.x.toNat ≤ 0x0F ∧ m.ram = n.ram ∧ m.s = n.s ∧ LocalClean m := by
  have hs := romSlice_absX_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have h1s := hs.1.1.1.1.1.1
  have hw_b7 := hs.1.1.1.1.1.2
  have hb0 := ModeStep.romByteAt_of_slice h1s 0 (by decide)
  have hb1 := ModeStep.romByteAt_of_slice h1s 1 (by decide)
  have hb2 := ModeStep.romByteAt_of_slice h1s 2 (by decide)
  have hb3 := ModeStep.romByteAt_of_slice h1s 3 (by decide)
  have hb4 := ModeStep.romByteAt_of_slice h1s 4 (by decide)
  have hb5 := ModeStep.romByteAt_of_slice h1s 5 (by decide)
  have hb8 := ModeStep.romByteAt_of_slice h1s 8 (by decide)
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, s1, r1, c1⟩ :=
    ModeStep.step_lar_acc n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb0)
  rw [hn1] at p1 a1 s1 r1 c1; have p1' : n1.pc = 0x84F1 := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, s2, r2, c2⟩ :=
    ModeStep.step_lar_acc n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb1)
  rw [hn2] at p2 a2 s2 r2 c2; have p2' : n2.pc = 0x84F2 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
  obtain ⟨p3, a3, _, _, s3, r3, c3⟩ :=
    ModeStep.step_lar_acc n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hb2)
  rw [hn3] at p3 a3 s3 r3 c3; have p3' : n3.pc = 0x84F3 := by rw [p3, p2']; decide
  obtain ⟨n4, hn4⟩ : ∃ n4, (cpuTick.run n3).2 = n4 := ⟨_, rfl⟩
  obtain ⟨p4, a4, _, _, s4, r4, c4⟩ :=
    ModeStep.step_lar_acc n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb3)
  rw [hn4] at p4 a4 s4 r4 c4; have p4' : n4.pc = 0x84F4 := by rw [p4, p3']; decide
  obtain ⟨n5, hn5⟩ : ∃ n5, (cpuTick.run n4).2 = n5 := ⟨_, rfl⟩
  obtain ⟨p5, _, x5, _, s5, r5, c5⟩ :=
    ModeStep.step_tax n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hb4)
  rw [hn5] at p5 x5 s5 r5 c5; have p5' : n5.pc = 0x84F5 := by rw [p5, p4']; decide
  obtain ⟨n6, hn6⟩ : ∃ n6, (cpuTick.run n5).2 = n6 := ⟨_, rfl⟩
  obtain ⟨p6, _, x6, _, s6, r6, c6⟩ :=
    ModeStep.step_lda_ayr_rom n5 c5 (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; decide)
      (by rw [p5']; decide) (by rw [p5']; exact hb5)
      (by rw [p5', show (0x84F5 : UInt16) + 1 = 0x84F6 by decide, hw_b7]; decide)
      (by rw [p5', show (0x84F5 : UInt16) + 1 = 0x84F6 by decide, hw_b7]; decide)
  rw [hn6] at p6 x6 s6 r6 c6; have p6' : n6.pc = 0x84F8 := by rw [p6, p5']; decide
  obtain ⟨n7, hn7⟩ : ∃ n7, (cpuTick.run n6).2 = n7 := ⟨_, rfl⟩
  obtain ⟨p7, _, x7, _, s7, r7, c7⟩ :=
    ModeStep.step_and_imm n6 c6 (by rw [p6']; decide) (by rw [p6']; decide) (by rw [p6']; exact hb8)
  rw [hn7] at p7 x7 s7 r7 c7; have p7' : n7.pc = 0x84FA := by rw [p7, p6']; decide
  have hx_le : n7.x.toNat ≤ 15 := by
    rw [x7, x6, x5, a4, a3, a2, a1]
    exact (ModeStep.lsr4_props n.a).1
  have htk : tickN 7 n = n7 := by
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5,
        tickN_succ, hn6, tickN_succ, hn7, tickN_zero]
  rw [htk]
  exact ⟨p7', hx_le, r7.trans (r6.trans (r5.trans (r4.trans (r3.trans (r2.trans r1))))),
    s7.trans (s6.trans (s5.trans (s4.trans (s3.trans (s2.trans s1))))), c7⟩

/-- Unconditional 1-tick symbolic proof at `$8F7E→$8F80`: `LDX #$06` enters `$8F80` with `X = 6`. -/
theorem guard_8f7e_to_8f80_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8F7E) :
    let m := Bounds.tickN 1 n
    m.pc = 0x8F80 ∧ m.x.toNat = 6 ∧ m.ram = n.ram ∧ m.s = n.s ∧ LocalClean m := by
  have hs := romSlice_absX_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have h2s := hs.1.1.1.1.2
  have hb0 := ModeStep.romByteAt_of_slice h2s 0 (by decide)
  have hb1 := ModeStep.romByteAt_of_slice h2s 1 (by decide)
  obtain ⟨p1, _, x1, _, s1, r1, c1⟩ :=
    ModeStep.step_ldx_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb0)
  rw [tickN_succ, tickN_zero]
  exact ⟨by rw [p1, hpc]; decide, by rw [x1, hpc]; exact congrArg UInt8.toNat (hb1 : romByteAt (0x8F7E + 1) = 0x06), r1, s1, c1⟩

/-- Symbolic 3-tick proof at `$B899→$B8A2`: if `FlagpoleScore ($010F) < 5`, `FlagpoleScoreDigits` bounds `X ≤ 4`. -/
theorem guard_b899_to_b8a2_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xB899)
    (hfp : (n.ram.get! 0x10F).toNat < 5) :
    let m := Bounds.tickN 3 n
    m.pc = 0xB8A2 ∧ m.x.toNat ≤ 4 ∧ m.ram = n.ram ∧ m.s = n.s ∧ LocalClean m := by
  have hs := romSlice_absX_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have h3s := hs.1.1.1.2
  have hw_10f := hs.1.1.2
  have hw_4b := hs.1.2
  have hw_50 := hs.2
  have hb0 := ModeStep.romByteAt_of_slice h3s 0 (by decide)
  have hb3 := ModeStep.romByteAt_of_slice h3s 3 (by decide)
  have hb6 := ModeStep.romByteAt_of_slice h3s 6 (by decide)
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, _, _, y1, s1, r1, c1⟩ :=
    ModeStep.step_ldy_abr_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; exact hb0)
      (by rw [hpc, show (0xB899 : UInt16) + 1 = 0xB89A by decide, hw_10f]; decide)
  rw [hn1] at p1 y1 s1 r1 c1
  have p1' : n1.pc = 0xB89C := by rw [p1, hpc]; decide
  have y1' : n1.y = n.ram.get! 0x10F := by
    rw [y1, hpc, show (0xB899 : UInt16) + 1 = 0xB89A by decide, hw_10f]; rfl
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, _, _, y2, s2, r2, c2⟩ :=
    ModeStep.step_lda_ayr_rom n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; decide) (by rw [p1']; exact hb3)
      (by rw [p1', show (0xB89C : UInt16) + 1 = 0xB89D by decide, hw_4b]; decide)
      (by rw [p1', show (0xB89C : UInt16) + 1 = 0xB89D by decide, hw_4b]; decide)
  rw [hn2] at p2 y2 s2 r2 c2
  have p2' : n2.pc = 0xB89F := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
  obtain ⟨p3, _, x3, _, s3, r3, c3⟩ :=
    ModeStep.step_ldx_ayr_rom n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
      (by rw [p2']; decide) (by rw [p2']; exact hb6)
      (by rw [p2', show (0xB89F : UInt16) + 1 = 0xB8A0 by decide, hw_50]; decide)
      (by rw [p2', show (0xB89F : UInt16) + 1 = 0xB8A0 by decide, hw_50]; decide)
  rw [hn3] at p3 x3 s3 r3 c3
  have p3' : n3.pc = 0xB8A2 := by rw [p3, p2']; decide
  have hx_le : n3.x.toNat ≤ 4 := by
    rw [x3, p2', show (0xB89F : UInt16) + 1 = 0xB8A0 by decide, hw_50, y2, y1']
    have hc := highStackAbsX_partition_cert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hdig := List.all_eq_true.mp hc.2 (n.ram.get! 0x10F).toNat (List.mem_range.mpr hfp)
    have hu : (n.ram.get! 0x10F).toNat.toUInt16 = (n.ram.get! 0x10F).toUInt16 := by
      apply UInt16.toNat.inj; rw [UInt8.toNat_toUInt16]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (n.ram.get! 0x10F).toNat_lt (by decide))
    simpa [hu] using hdig
  have htk : tickN 3 n = n3 := by
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_zero]
  rw [htk]
  exact ⟨p3', hx_le, r3.trans (r2.trans r1), s3.trans (s2.trans s1), c3⟩

/-- Strengthened per-family index invariant replacing the uniform `X ≤ 0xA8` hypothesis on all 20
`highStackAbsXSites`. -/
def AbsXSafeWeak (n : Nes) : Prop :=
  (n.pc = 0x84FA → n.x.toNat ≤ 0x0F) ∧
  (n.pc = 0x8F80 → n.x.toNat ≤ 0x06) ∧
  (n.pc ∈ absXAddToScoreLoopSites → n.x.toNat ≤ 0x05) ∧
  (n.pc = 0xB8A2 → n.x.toNat ≤ 0x04) ∧
  (n.pc ∈ absXObjOffsetSites → n.x.toNat ≤ 0x06)

theorem highStackAbsX_of_weak (n : Nes) (h : AbsXSafeWeak n)
    (hmem : n.pc ∈ highStackAbsXSites) : n.x.toNat ≤ 0xA8 := by
  have hc := highStackAbsX_partition_cert
  simp only [Bool.and_eq_true] at hc
  have hpart := List.all_eq_true.mp hc.1.1.2 n.pc hmem
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hpart
  rcases hpart with (hl | ha) | ho
  · simp only [absXLocalEntrySites, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h1 | h2 | h3
    · have := h.1 h1; omega
    · have := h.2.1 h2; omega
    · have := h.2.2.2.1 h3; omega
  · have := h.2.2.1 ha; omega
  · have := h.2.2.2.2 ho; omega

/-! ## Section 3: `highStackIywSites` (9 PCs) Audit & Symbolic Entry Bounds -/

/-- The 7 block-buffer `STA ($06),Y` sites in `highStackIywSites`. -/
def blockBufIywSites : List UInt16 :=
  [0x94F7, 0xB9B5, 0xBD4B, 0xBE35, 0xBEF4, 0xDE20, 0xE007]

/-- Kernel-checked partition and ROM pointer-table checks for all 9 `highStackIywSites`. -/
theorem highStackIyw_partition_cert :
    (highStackIywSites.length == 9 &&
     blockBufIywSites.length == 7 &&
     highStackIywSites.all (fun pc =>
       pc == 0x871C || pc == 0x90DC || blockBufIywSites.contains pc) &&
     blockBufIywSites.all (fun pc => romByteAt (pc + 1) == 0x06 && staticMode pc == .iyw) &&
     (romByteAt 0x9BDD == 0x00 && romByteAt 0x9BDE == 0xD0 &&
      romByteAt 0x9BDF == 0x05 && romByteAt 0x9BE0 == 0x05) &&
     (List.range 19).all (fun i =>
       let b := romByteAt (0x806D + i.toUInt16)
       b == 0x03 || b == 0x8C || b == 0x8D)) = true := by
  native_decide

private theorem romSlice_iyw_cert :
    ModeStep.romSliceEq 0x9BE1 [0x48, 0x4A, 0x4A, 0x4A, 0x4A, 0xA8, 0xB9, 0xDF, 0x9B, 0x85, 0x07,
                                0x68, 0x29, 0x0F, 0x18, 0x79, 0xDD, 0x9B, 0x85, 0x06, 0x60] &&
    (romWordAt 0x9BE8 == 0x9BDF) && (romWordAt 0x9BF1 == 0x9BDD) &&
    ModeStep.romSliceEq 0x870E [0xA9, 0x03, 0x85, 0x01, 0xA0, 0x00, 0x84, 0x00] &&
    ModeStep.romSliceEq 0x90CC [0xA2, 0x07, 0xA9, 0x00, 0x85, 0x06, 0x86, 0x07] &&
    ModeStep.romSliceEq 0xBEE7 [0xA9, 0x05, 0x85, 0x07] := by
  native_decide

/-- Unconditional 13-tick symbolic proof of `GetBlockBufferAddr` (`$9BE1..$9BF4` → `$9BF5`):
for any `A < 0x20`, stores `0x05` into ZP `$07`. -/
theorem getBlockBufferAddr_exec13 (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x9BE1)
    (hsz : n.ram.size = 2048) (ha : n.a.toNat < 0x20) :
    let m := Bounds.tickN 13 n
    m.pc = 0x9BF5 ∧ m.ram.get! 0x07 = 0x05 ∧ m.ram.size = 2048 ∧ m.s = n.s ∧ LocalClean m := by
  have hs := romSlice_iyw_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hgb := hs.1.1.1.1.1
  have hw_df := hs.1.1.1.1.2
  have hw_dd := hs.1.1.1.2
  have hb := fun i (hi : i < 21) => ModeStep.romByteAt_of_slice hgb i hi
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, s1, r1, c1⟩ :=
    ModeStep.step_pha n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 a1 s1 r1 c1; have p1' : n1.pc = 0x9BE2 := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, s2, r2, c2⟩ :=
    ModeStep.step_lar_acc n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 1 (by decide))
  rw [hn2] at p2 a2 s2 r2 c2; have p2' : n2.pc = 0x9BE3 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
  obtain ⟨p3, a3, _, _, s3, r3, c3⟩ :=
    ModeStep.step_lar_acc n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hb 2 (by decide))
  rw [hn3] at p3 a3 s3 r3 c3; have p3' : n3.pc = 0x9BE4 := by rw [p3, p2']; decide
  obtain ⟨n4, hn4⟩ : ∃ n4, (cpuTick.run n3).2 = n4 := ⟨_, rfl⟩
  obtain ⟨p4, a4, _, _, s4, r4, c4⟩ :=
    ModeStep.step_lar_acc n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 3 (by decide))
  rw [hn4] at p4 a4 s4 r4 c4; have p4' : n4.pc = 0x9BE5 := by rw [p4, p3']; decide
  obtain ⟨n5, hn5⟩ : ∃ n5, (cpuTick.run n4).2 = n5 := ⟨_, rfl⟩
  obtain ⟨p5, a5, _, _, s5, r5, c5⟩ :=
    ModeStep.step_lar_acc n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hb 4 (by decide))
  rw [hn5] at p5 a5 s5 r5 c5; have p5' : n5.pc = 0x9BE6 := by rw [p5, p4']; decide
  obtain ⟨n6, hn6⟩ : ∃ n6, (cpuTick.run n5).2 = n6 := ⟨_, rfl⟩
  obtain ⟨p6, _, _, y6, s6, r6, c6⟩ :=
    ModeStep.step_tay n5 c5 (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; exact hb 5 (by decide))
  rw [hn6] at p6 y6 s6 r6 c6; have p6' : n6.pc = 0x9BE7 := by rw [p6, p5']; decide
  obtain ⟨n7, hn7⟩ : ∃ n7, (cpuTick.run n6).2 = n7 := ⟨_, rfl⟩
  obtain ⟨p7, a7, _, _, s7, r7, c7⟩ :=
    ModeStep.step_lda_ayr_rom n6 c6 (by rw [p6']; decide) (by rw [p6']; decide) (by rw [p6']; decide)
      (by rw [p6']; decide) (by rw [p6']; exact hb 6 (by decide))
      (by rw [p6', show (0x9BE7 : UInt16) + 1 = 0x9BE8 by decide, hw_df]; decide)
      (by rw [p6', show (0x9BE7 : UInt16) + 1 = 0x9BE8 by decide, hw_df]; decide)
  rw [hn7] at p7 a7 s7 r7 c7; have p7' : n7.pc = 0x9BEA := by rw [p7, p6']; decide
  have ha7_eq : n7.a = 0x05 := by
    have hshift := (ModeStep.lsr4_props n.a).2
    have hhi_le : (n.a >>> 4).toNat ≤ 1 := by
      rw [UInt8.toNat_shiftRight]; change n.a.toNat >>> 4 ≤ 1; rw [Nat.shiftRight_eq_div_pow]; omega
    rw [a7, p6', show (0x9BE7 : UInt16) + 1 = 0x9BE8 by decide, hw_df, y6, a5, a4, a3, a2, a1, hshift]
    have hpc_tbl := highStackIyw_partition_cert
    simp only [Bool.and_eq_true, beq_iff_eq] at hpc_tbl
    have h0 : romByteAt 0x9BDF = 0x05 := hpc_tbl.1.2.1.2
    have h1 : romByteAt 0x9BE0 = 0x05 := hpc_tbl.1.2.2
    rcases (show (n.a >>> 4).toNat = 0 ∨ (n.a >>> 4).toNat = 1 by omega) with hz0 | hz1
    · have : n.a >>> 4 = 0 := UInt8.toNat.inj hz0; rw [this]; simpa using h0
    · have : n.a >>> 4 = 1 := UInt8.toNat.inj hz1; rw [this]; simpa using h1
  obtain ⟨n8, hn8⟩ : ∃ n8, (cpuTick.run n7).2 = n8 := ⟨_, rfl⟩
  obtain ⟨p8, _, _, _, _, s8, r8, c8⟩ :=
    ModeStep.step_sta_zpw n7 c7 (by rw [p7']; decide) (by rw [p7']; decide) (by rw [p7']; exact hb 9 (by decide))
  rw [hn8] at p8 s8 r8 c8; have p8' : n8.pc = 0x9BEC := by rw [p8, p7']; decide
  have r8_sz : n8.ram.size = 2048 := by rw [r8, ByteArray.size_set!, r7, r6, r5, r4, r3, r2, r1, ByteArray.size_set!, hsz]
  have r8_07 : n8.ram.get! 0x07 = 0x05 := by
    rw [r8, p7', show romByteAt (0x9BEA + 1) = 0x07 from hb 10 (by decide), ha7_eq]
    exact ModeStep.ram_get!_set!_eq _ (by rw [r7, r6, r5, r4, r3, r2, r1, ByteArray.size_set!, hsz]) 7 0x05 (by omega)
  obtain ⟨n9, hn9⟩ : ∃ n9, (cpuTick.run n8).2 = n9 := ⟨_, rfl⟩
  obtain ⟨p9, _, _, _, s9, r9, c9⟩ :=
    ModeStep.step_pla n8 c8 (by rw [p8']; decide) (by rw [p8']; decide) (by rw [p8']; exact hb 11 (by decide))
  rw [hn9] at p9 s9 r9 c9; have p9' : n9.pc = 0x9BED := by rw [p9, p8']; decide
  obtain ⟨n10, hn10⟩ : ∃ n10, (cpuTick.run n9).2 = n10 := ⟨_, rfl⟩
  obtain ⟨p10, _, _, _, s10, r10, c10⟩ :=
    ModeStep.step_and_imm n9 c9 (by rw [p9']; decide) (by rw [p9']; decide) (by rw [p9']; exact hb 12 (by decide))
  rw [hn10] at p10 s10 r10 c10; have p10' : n10.pc = 0x9BEF := by rw [p10, p9']; decide
  obtain ⟨n11, hn11⟩ : ∃ n11, (cpuTick.run n10).2 = n11 := ⟨_, rfl⟩
  obtain ⟨p11, _, _, _, _, s11, r11, c11⟩ :=
    ModeStep.step_clc n10 c10 (by rw [p10']; decide) (by rw [p10']; decide) (by rw [p10']; exact hb 14 (by decide))
  rw [hn11] at p11 s11 r11 c11; have p11' : n11.pc = 0x9BF0 := by rw [p11, p10']; decide
  obtain ⟨n12, hn12⟩ : ∃ n12, (cpuTick.run n11).2 = n12 := ⟨_, rfl⟩
  obtain ⟨p12, _, _, _, s12, r12, c12⟩ :=
    ModeStep.step_adc_ayr_rom n11 c11 (by rw [p11']; decide) (by rw [p11']; decide) (by rw [p11']; decide)
      (by rw [p11']; decide) (by rw [p11']; exact hb 15 (by decide))
      (by rw [p11', show (0x9BF0 : UInt16) + 1 = 0x9BF1 by decide, hw_dd]; decide)
      (by rw [p11', show (0x9BF0 : UInt16) + 1 = 0x9BF1 by decide, hw_dd]; decide)
  rw [hn12] at p12 s12 r12 c12; have p12' : n12.pc = 0x9BF3 := by rw [p12, p11']; decide
  obtain ⟨n13, hn13⟩ : ∃ n13, (cpuTick.run n12).2 = n13 := ⟨_, rfl⟩
  obtain ⟨p13, _, _, _, _, s13, r13, c13⟩ :=
    ModeStep.step_sta_zpw n12 c12 (by rw [p12']; decide) (by rw [p12']; decide) (by rw [p12']; exact hb 18 (by decide))
  rw [hn13] at p13 s13 r13 c13; have p13' : n13.pc = 0x9BF5 := by rw [p13, p12']; decide
  have r13_sz : n13.ram.size = 2048 := by rw [r13, ByteArray.size_set!, r12, r11, r10, r9, r8_sz]
  have r13_07 : n13.ram.get! 0x07 = 0x05 := by
    rw [r13, p12', show romByteAt (0x9BF3 + 1) = 0x06 from hb 19 (by decide)]
    change (n12.ram.set! 6 n12.a).get! 7 = 5
    rw [ModeStep.ram_get!_set!_ne _ (by rw [r12, r11, r10, r9, r8_sz]) 6 7 _ (by omega) (by decide)]
    rw [r12, r11, r10, r9, r8_07]
  have hs_back : n13.s = n.s := by
    rw [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, UInt8.sub_add_cancel]
  have htk : tickN 13 n = n13 := by
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5,
        tickN_succ, hn6, tickN_succ, hn7, tickN_succ, hn8, tickN_succ, hn9, tickN_succ, hn10,
        tickN_succ, hn11, tickN_succ, hn12, tickN_succ, hn13, tickN_zero]
  rw [htk]; exact ⟨p13', r13_07, r13_sz, hs_back, c13⟩

/-- Unconditional 4-tick entry proof for `DrawTitleScreen` (`$870E→$8716`): sets `ram[0x00] = 0`, `ram[0x01] = 3`, `Y = 0`. -/
theorem guard_870e_to_8716_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x870E) (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 4 n
    m.pc = 0x8716 ∧ m.ram.get! 0x00 = 0x00 ∧ m.ram.get! 0x01 = 0x03 ∧ m.y = 0x00 ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_iyw_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have h8s := hs.1.1.2
  have hb := fun i (hi : i < 8) => ModeStep.romByteAt_of_slice h8s i hi
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x8710 := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_sta_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
  rw [hn2] at p2 r2 c2; have p2' : n2.pc = 0x8712 := by rw [p2, p1']; decide
  have r2_sz : n2.ram.size = 2048 := by rw [r2, ByteArray.size_set!, r1, hsz]
  have r2_01 : n2.ram.get! 1 = 3 := by
    rw [r2, p1', show romByteAt (0x8710 + 1) = 0x01 from hb 3 (by decide), a1, hpc,
        show romByteAt (0x870E + 1) = 0x03 from hb 1 (by decide)]
    exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 1 3 (by omega)
  obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
  obtain ⟨p3, _, _, y3, _, r3, c3⟩ :=
    ModeStep.step_ldy_imm n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hb 4 (by decide))
  rw [hn3] at p3 y3 r3 c3; have p3' : n3.pc = 0x8714 := by rw [p3, p2']; decide
  obtain ⟨n4, hn4⟩ : ∃ n4, (cpuTick.run n3).2 = n4 := ⟨_, rfl⟩
  obtain ⟨p4, _, _, y4, _, _, r4, c4⟩ :=
    ModeStep.step_sty_zpw n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 6 (by decide))
  rw [hn4] at p4 y4 r4 c4; have p4' : n4.pc = 0x8716 := by rw [p4, p3']; decide
  have r4_sz : n4.ram.size = 2048 := by rw [r4, ByteArray.size_set!, r3, r2_sz]
  have r4_00 : n4.ram.get! 0 = 0 := by
    rw [r4, p3', show romByteAt (0x8714 + 1) = 0x00 from hb 7 (by decide), y3, p2',
        show romByteAt (0x8712 + 1) = 0x00 from hb 5 (by decide)]
    exact ModeStep.ram_get!_set!_eq _ (by rw [r3, r2_sz]) 0 0 (by omega)
  have r4_01 : n4.ram.get! 1 = 3 := by
    rw [r4, p3', show romByteAt (0x8714 + 1) = 0x00 from hb 7 (by decide)]
    change (n3.ram.set! 0 n3.y).get! 1 = 3
    rw [ModeStep.ram_get!_set!_ne _ (by rw [r3, r2_sz]) 0 1 _ (by omega) (by decide), r3, r2_01]
  have htk : tickN 4 n = n4 := by
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_zero]
  rw [htk]
  exact ⟨p4', r4_00, r4_01, by rw [y4, y3, p2', show romByteAt (0x8712 + 1) = 0x00 from hb 5 (by decide)], r4_sz, c4⟩

/-- Unconditional 4-tick entry proof for `InitializeMemory` (`$90CC→$90D4`):
sets `ram[0x06] = 0`, `ram[0x07] = 7`, `A = 0`, `X = 7`. -/
theorem guard_90cc_to_90d4_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x90CC) (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 4 n
    m.pc = 0x90D4 ∧ m.ram.get! 0x06 = 0x00 ∧ m.ram.get! 0x07 = 0x07 ∧ m.a = 0x00 ∧ m.x = 0x07 ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_iyw_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have h9s := hs.1.2
  have hb := fun i (hi : i < 8) => ModeStep.romByteAt_of_slice h9s i hi
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, _, x1, _, _, r1, c1⟩ :=
    ModeStep.step_ldx_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 x1 r1 c1; have p1' : n1.pc = 0x90CE := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, a2, x2, _, _, r2, c2⟩ :=
    ModeStep.step_lda_imm n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
  rw [hn2] at p2 a2 x2 r2 c2; have p2' : n2.pc = 0x90D0 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
  obtain ⟨p3, a3, x3, _, _, _, r3, c3⟩ :=
    ModeStep.step_sta_zpw n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hb 4 (by decide))
  rw [hn3] at p3 a3 x3 r3 c3; have p3' : n3.pc = 0x90D2 := by rw [p3, p2']; decide
  have r3_sz : n3.ram.size = 2048 := by rw [r3, ByteArray.size_set!, r2, r1, hsz]
  have r3_06 : n3.ram.get! 6 = 0 := by
    rw [r3, p2', show romByteAt (0x90D0 + 1) = 0x06 from hb 5 (by decide), a2, p1',
        show romByteAt (0x90CE + 1) = 0x00 from hb 3 (by decide)]
    exact ModeStep.ram_get!_set!_eq _ (by rw [r2, r1, hsz]) 6 0 (by omega)
  obtain ⟨n4, hn4⟩ : ∃ n4, (cpuTick.run n3).2 = n4 := ⟨_, rfl⟩
  obtain ⟨p4, a4, x4, _, _, _, r4, c4⟩ :=
    ModeStep.step_stx_zpw n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 6 (by decide))
  rw [hn4] at p4 a4 x4 r4 c4; have p4' : n4.pc = 0x90D4 := by rw [p4, p3']; decide
  have r4_sz : n4.ram.size = 2048 := by rw [r4, ByteArray.size_set!, r3_sz]
  have r4_06 : n4.ram.get! 6 = 0 := by
    rw [r4, p3', show romByteAt (0x90D2 + 1) = 0x07 from hb 7 (by decide)]
    change (n3.ram.set! 7 n3.x).get! 6 = 0
    rw [ModeStep.ram_get!_set!_ne _ r3_sz 7 6 _ (by omega) (by decide), r3_06]
  have r4_07 : n4.ram.get! 7 = 7 := by
    rw [r4, p3', show romByteAt (0x90D2 + 1) = 0x07 from hb 7 (by decide), x3, x2, x1, hpc,
        show romByteAt (0x90CC + 1) = 0x07 from hb 1 (by decide)]
    exact ModeStep.ram_get!_set!_eq _ r3_sz 7 7 (by omega)
  have htk : tickN 4 n = n4 := by
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_zero]
  rw [htk]
  exact ⟨p4', r4_06, r4_07, by rw [a4, a3, a2, p1', show romByteAt (0x90CE + 1) = 0x00 from hb 3 (by decide)],
    by rw [x4, x3, x2, x1, hpc, show romByteAt (0x90CC + 1) = 0x07 from hb 1 (by decide)], r4_sz, c4⟩

/-- Unconditional 2-tick proof at `$BEE7→$BEEB` (`BlockObjMT_Updater`): sets `ram[0x07] = 0x05`. -/
theorem guard_bee7_to_beeb_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xBEE7) (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 2 n
    m.pc = 0xBEEB ∧ m.ram.get! 0x07 = 0x05 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_iyw_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hbs := hs.2
  have hb := fun i (hi : i < 4) => ModeStep.romByteAt_of_slice hbs i hi
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xBEE9 := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_sta_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
  rw [hn2] at p2 r2 c2; have p2' : n2.pc = 0xBEEB := by rw [p2, p1']; decide
  have r2_07 : n2.ram.get! 7 = 5 := by
    rw [r2, p1', show romByteAt (0xBEE9 + 1) = 0x07 from hb 3 (by decide), a1, hpc,
        show romByteAt (0xBEE7 + 1) = 0x05 from hb 1 (by decide)]
    exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 7 5 (by omega)
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
  exact ⟨p2', r2_07, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩

private theorem iy_bounds_of_hi (n : Nes) (lo_zp : UInt8)
    (hzp : romByteAt (n.pc + 1) = lo_zp) :
    let lo := n.ram.get! lo_zp.toNat
    let hi := n.ram.get! (lo_zp + 1).toNat
    (iyTarget n).toNat = (lo.toNat + hi.toNat * 256 + n.y.toNat) % 65536 ∧
    (iyDummyTarget n).toNat = (lo + n.y).toNat + hi.toNat * 256 := by
  dsimp only [iyTarget, iyBase, iyDummyTarget]
  rw [hzp]
  refine ⟨?_, ?_⟩
  · rw [UInt16.toNat_add, ModeStep.u16_lo_hi_toNat, UInt8.toNat_toUInt16]
  · exact ModeStep.u16_lo_hi_toNat _ _

private theorem iyw_safe_of_hi_in_2_to_6 (n : Nes) (lo_zp : UInt8)
    (hzp : romByteAt (n.pc + 1) = lo_zp)
    (hlo : 2 ≤ (n.ram.get! (lo_zp + 1).toNat).toNat)
    (hhi : (n.ram.get! (lo_zp + 1).toNat).toNat ≤ 6) :
    isHighStackAddr (iyTarget n) = false ∧
    iyTarget n ≠ 0x4014 ∧ iyTarget n ≠ 0x4015 ∧
    isPpuCtrl (iyTarget n) = false ∧
    iyDummyTarget n ≠ 0x4015 := by
  obtain ⟨ht, hd⟩ := iy_bounds_of_hi n lo_zp hzp
  have h1 := (n.ram.get! lo_zp.toNat).toNat_lt
  have h2 := n.y.toNat_lt
  have h3 := (n.ram.get! lo_zp.toNat + n.y).toNat_lt
  have hlo_t : 0x200 ≤ (iyTarget n).toNat := by omega
  have hhi_t : (iyTarget n).toNat < 0x800 := by omega
  have hhi_d : (iyDummyTarget n).toNat < 0x700 := by omega
  have hand_eq : (iyTarget n &&& 0x7FF).toNat = (iyTarget n).toNat := by
    rw [UInt16.toNat_and]; change (iyTarget n).toNat &&& (2 ^ 11 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod _ 11]; exact Nat.mod_eq_of_lt hhi_t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases hhs : isHighStackAddr (iyTarget n)
    · rfl
    · simp only [isHighStackAddr, Bool.and_eq_true, decide_eq_true_eq] at hhs
      have hgt' : 0x1DC < (iyTarget n &&& 0x7FF).toNat := by simpa [UInt16.toNat_and] using hhs.1.2
      have hlt' : (iyTarget n &&& 0x7FF).toNat < 0x200 := by simpa [UInt16.toNat_and] using hhs.2
      omega
  · intro heq; have := congrArg UInt16.toNat heq; change (iyTarget n).toNat = 0x4014 at this; omega
  · intro heq; have := congrArg UInt16.toNat heq; change (iyTarget n).toNat = 0x4015 at this; omega
  · exact ModeStep.isPpuCtrl_of_lt_2000 (UInt16.lt_iff_toNat_lt.mpr (by change (iyTarget n).toNat < 0x2000; omega))
  · intro heq; have := congrArg UInt16.toNat heq; change (iyDummyTarget n).toNat = 0x4015 at this; omega

/-- Pointer-range invariant for all 9 `highStackIywSites` (replacing 45 per-site predicates with
3 simple ZP high-byte rules). -/
def IywPtrSafeWeak (n : Nes) : Prop :=
  (n.pc = 0x871C → n.ram.get! 0x01 = 0x03 ∨ n.ram.get! 0x01 = 0x04) ∧
  (n.pc = 0x90DC →
    n.ram.get! 0x06 = 0x00 ∧
    (n.ram.get! 0x07).toNat ≤ 0x07 ∧
    (n.ram.get! 0x07 = 0x01 → n.y.toNat < 0x60)) ∧
  (n.pc ∈ blockBufIywSites → n.ram.get! 0x07 = 0x05)

theorem highStackIyw_of_weak (n : Nes) (h : IywPtrSafeWeak n)
    (hmem : n.pc ∈ highStackIywSites) :
    isHighStackAddr (iyTarget n) = false ∧
    iyTarget n ≠ 0x4014 ∧ iyTarget n ≠ 0x4015 ∧
    isPpuCtrl (iyTarget n) = false ∧
    iyDummyTarget n ≠ 0x4015 := by
  have hc := highStackIyw_partition_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hpart := List.all_eq_true.mp hc.1.1.1.2 n.pc hmem
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hpart
  rcases hpart with (h871c | h90dc) | hbb
  · have hzp : romByteAt (n.pc + 1) = 0x00 := by
      have hp := List.all_eq_true.mp highStack_iyw_props n.pc hmem
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      have := hp.2
      simp only [h871c, show (0x871C : UInt16) + 1 = 0x871D by decide, beq_self_eq_true] at this ⊢
      exact beq_iff_eq.mp this.symm
    rcases h.1 h871c with h3 | h4
    · exact iyw_safe_of_hi_in_2_to_6 n 0x00 hzp
        (by change 2 ≤ (n.ram.get! 1).toNat; rw [h3]; decide)
        (by change (n.ram.get! 1).toNat ≤ 6; rw [h3]; decide)
    · exact iyw_safe_of_hi_in_2_to_6 n 0x00 hzp
        (by change 2 ≤ (n.ram.get! 1).toNat; rw [h4]; decide)
        (by change (n.ram.get! 1).toNat ≤ 6; rw [h4]; decide)
  · have hzp : romByteAt (n.pc + 1) = 0x06 := by
      have hp := List.all_eq_true.mp highStack_iyw_props n.pc hmem
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
      rcases hp.1.2 with h0 | h6
      · have hneq : (n.pc == 0x871C) = false := by rw [h90dc]; decide
        have hzero : (romByteAt (n.pc + 1) == 0x00) = true := beq_iff_eq.mpr h0
        rw [hneq, hzero] at hp; exact absurd hp.2 (by decide)
      · exact h6
    obtain ⟨h06, h07le, h07_1⟩ := h.2.1 h90dc
    obtain ⟨ht, hd⟩ := iy_bounds_of_hi n 0x06 hzp
    have h06_n : (n.ram.get! 6).toNat = 0 := by change (n.ram.get! 0x06).toNat = 0; rw [h06]; rfl
    have h07_n : (n.ram.get! 7).toNat ≤ 7 := h07le
    have hy_lt := n.y.toNat_lt
    have hadd_n : (n.ram.get! 6 + n.y).toNat = n.y.toNat := by
      change (n.ram.get! 0x06 + n.y).toNat = _; rw [h06, UInt8.zero_add]
    have ht_eq : (iyTarget n).toNat = (n.ram.get! 7).toNat * 256 + n.y.toNat := by
      change (iyTarget n).toNat = ((n.ram.get! 6).toNat + (n.ram.get! 7).toNat * 256 + n.y.toNat) % 65536 at ht
      omega
    have hd_eq : (iyDummyTarget n).toNat = (n.ram.get! 7).toNat * 256 + n.y.toNat := by
      change (iyDummyTarget n).toNat = (n.ram.get! 6 + n.y).toNat + (n.ram.get! 7).toNat * 256 at hd
      omega
    have hlt2000 : (iyTarget n).toNat < 0x800 := by omega
    have hand_eq : (iyTarget n &&& 0x7FF).toNat = (iyTarget n).toNat := by
      rw [UInt16.toNat_and]; change (iyTarget n).toNat &&& (2 ^ 11 - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod _ 11]; exact Nat.mod_eq_of_lt hlt2000
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases hhs : isHighStackAddr (iyTarget n)
      · rfl
      · simp only [isHighStackAddr, Bool.and_eq_true, decide_eq_true_eq] at hhs
        have hgt' : 0x1DC < (iyTarget n &&& 0x7FF).toNat := by simpa [UInt16.toNat_and] using hhs.1.2
        have hlt' : (iyTarget n &&& 0x7FF).toNat < 0x200 := by simpa [UInt16.toNat_and] using hhs.2
        by_cases h1 : (n.ram.get! 7).toNat = 1
        · have h07e : n.ram.get! 0x07 = 0x01 := UInt8.toNat.inj h1
          have hyl := h07_1 h07e
          omega
        · omega
    · intro heq; have := congrArg UInt16.toNat heq; change (iyTarget n).toNat = 0x4014 at this; omega
    · intro heq; have := congrArg UInt16.toNat heq; change (iyTarget n).toNat = 0x4015 at this; omega
    · exact ModeStep.isPpuCtrl_of_lt_2000 (UInt16.lt_iff_toNat_lt.mpr (by change (iyTarget n).toNat < 0x2000; omega))
    · intro heq; have := congrArg UInt16.toNat heq; change (iyDummyTarget n).toNat = 0x4015 at this; omega
  · have hp := List.all_eq_true.mp hc.1.1.2 n.pc hbb
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have h07 := h.2.2 hbb
    exact iyw_safe_of_hi_in_2_to_6 n 0x06 hp.1
      (by change 2 ≤ (n.ram.get! 7).toNat; rw [h07]; decide)
      (by change (n.ram.get! 7).toNat ≤ 6; rw [h07]; decide)

/-! ## Section 4: `nonJeIyrSites` (49 PCs) ZP Pointer Partition & High-Byte Reduction -/

def iyrZp00Sites : List UInt16 := [0x8E96, 0x8E9C, 0x8EB9, 0x8EE2]
def iyrZp06Sites : List UInt16 := [0x88FB, 0x8901, 0xB9AF, 0xBD0D, 0xBE2D, 0xE41B]
def iyrZpE7Sites : List UInt16 :=
  [0x9514, 0x9520, 0x9531, 0x953A, 0x9547, 0x959F, 0x95CC, 0x95D2, 0x95E7, 0x95F1,
   0x95FE, 0x960E, 0x9628, 0x9649, 0x96C9, 0x9BBE, 0x9BC5, 0x9C5A, 0x9C80]
def iyrZpE9Sites : List UInt16 :=
  [0xC147, 0xC15B, 0xC179, 0xC18A, 0xC198, 0xC1B0, 0xC1C0,
   0xC1D9, 0xC1E6, 0xC1F1, 0xC233, 0xC240, 0xC246, 0xC253]
def iyrZpF5Sites : List UInt16 := [0xF743, 0xF784, 0xF7C9, 0xF825, 0xF83A, 0xF87E]

/-- Kernel-checked exact ZP-pointer partition of all 49 `nonJeIyrSites`, plus ROM table high-byte
bounds for `AreaDataAddrHigh`, `EnemyDataAddrHigh`, and `MetatileGraphics_High`. -/
theorem nonJeIyr_zp_partition_cert :
    (nonJeIyrSites.length == 49 &&
     iyrZp00Sites.length == 4 && iyrZp06Sites.length == 6 &&
     iyrZpE7Sites.length == 19 && iyrZpE9Sites.length == 14 && iyrZpF5Sites.length == 6 &&
     nonJeIyrSites.all (fun pc =>
       iyrZp00Sites.contains pc || iyrZp06Sites.contains pc ||
       iyrZpE7Sites.contains pc || iyrZpE9Sites.contains pc || iyrZpF5Sites.contains pc) &&
     iyrZp00Sites.all (fun pc => romByteAt (pc + 1) == 0x00) &&
     iyrZp06Sites.all (fun pc => romByteAt (pc + 1) == 0x06) &&
     iyrZpE7Sites.all (fun pc => romByteAt (pc + 1) == 0xE7) &&
     iyrZpE9Sites.all (fun pc => romByteAt (pc + 1) == 0xE9) &&
     iyrZpF5Sites.all (fun pc => romByteAt (pc + 1) == 0xF5) &&
     (List.range 34).all (fun i => decide (0xA1 ≤ (romByteAt (0x9D4E + i.toUInt16)).toNat &&
                                           (romByteAt (0x9D4E + i.toUInt16)).toNat ≤ 0xAE)) &&
     (List.range 34).all (fun i => decide (0x9D ≤ (romByteAt (0x9D06 + i.toUInt16)).toNat &&
                                           (romByteAt (0x9D06 + i.toUInt16)).toNat ≤ 0xA1)) &&
     (List.range 4).all (fun i => decide (0x8B ≤ (romByteAt (0x8B0C + i.toUInt16)).toNat &&
                                          (romByteAt (0x8B0C + i.toUInt16)).toNat ≤ 0x8C))) = true := by
  native_decide

private theorem iyr_ne_4015_of_hi_ne (n : Nes) (lo_zp : UInt8)
    (hzp : romByteAt (n.pc + 1) = lo_zp)
    (h3f : n.ram.get! (lo_zp + 1).toNat ≠ 0x3F)
    (h40 : n.ram.get! (lo_zp + 1).toNat ≠ 0x40) :
    iyTarget n ≠ 0x4015 ∧ iyDummyTarget n ≠ 0x4015 := by
  obtain ⟨ht, hd⟩ := iy_bounds_of_hi n lo_zp hzp
  have h1 := (n.ram.get! lo_zp.toNat).toNat_lt
  have h2 := n.y.toNat_lt
  have h3 := (n.ram.get! lo_zp.toNat + n.y).toNat_lt
  have hhi_lt := (n.ram.get! (lo_zp + 1).toNat).toNat_lt
  have hn3f : (n.ram.get! (lo_zp + 1).toNat).toNat ≠ 0x3F := fun h => h3f (UInt8.toNat.inj h)
  have hn40 : (n.ram.get! (lo_zp + 1).toNat).toNat ≠ 0x40 := fun h => h40 (UInt8.toNat.inj h)
  refine ⟨?_, ?_⟩
  · intro heq
    have ht' := congrArg UInt16.toNat heq
    change (iyTarget n).toNat = 0x4015 at ht'
    rw [ht] at ht'
    have hlt_sum : (n.ram.get! lo_zp.toNat).toNat + (n.ram.get! (lo_zp + 1).toNat).toNat * 256 + n.y.toNat < 65536 ∨
        65536 ≤ (n.ram.get! lo_zp.toNat).toNat + (n.ram.get! (lo_zp + 1).toNat).toNat * 256 + n.y.toNat := Nat.lt_or_ge _ _
    rcases hlt_sum with hnw | hw
    · rw [Nat.mod_eq_of_lt hnw] at ht'; omega
    · have : ((n.ram.get! lo_zp.toNat).toNat + (n.ram.get! (lo_zp + 1).toNat).toNat * 256 + n.y.toNat) % 65536 < 512 := by omega
      omega
  · intro heq
    have hd' := congrArg UInt16.toNat heq
    change (iyDummyTarget n).toNat = 0x4015 at hd'
    rw [hd] at hd'
    omega

/-- Five ZP high-byte checks collapsing all 98 target inequalities across the 49 `nonJeIyrSites`. -/
def IyrPtrHiSafeWeak (n : Nes) : Prop :=
  (n.pc ∈ iyrZp00Sites → n.ram.get! 0x01 ≠ 0x3F ∧ n.ram.get! 0x01 ≠ 0x40) ∧
  (n.pc ∈ iyrZp06Sites → n.ram.get! 0x07 ≠ 0x3F ∧ n.ram.get! 0x07 ≠ 0x40) ∧
  (n.pc ∈ iyrZpE7Sites → 0x80 ≤ (n.ram.get! 0xE8).toNat) ∧
  (n.pc ∈ iyrZpE9Sites → 0x80 ≤ (n.ram.get! 0xEA).toNat) ∧
  (n.pc ∈ iyrZpF5Sites → 0x80 ≤ (n.ram.get! 0xF6).toNat)

theorem nonJeIyr_of_weak (n : Nes) (h : IyrPtrHiSafeWeak n)
    (hmem : n.pc ∈ nonJeIyrSites) :
    iyTarget n ≠ 0x4015 ∧ iyDummyTarget n ≠ 0x4015 := by
  have hc := nonJeIyr_zp_partition_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hpart := List.all_eq_true.mp hc.1.1.1.1.1.1.1.1.2 n.pc hmem
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hpart
  rcases hpart with (((h00 | h06) | he7) | he9) | hf5
  · have hzp := List.all_eq_true.mp hc.1.1.1.1.1.1.1.2 n.pc h00
    have ⟨a, b⟩ := h.1 h00
    exact iyr_ne_4015_of_hi_ne n 0x00 (beq_iff_eq.mp hzp) a b
  · have hzp := List.all_eq_true.mp hc.1.1.1.1.1.1.2 n.pc h06
    have ⟨a, b⟩ := h.2.1 h06
    exact iyr_ne_4015_of_hi_ne n 0x06 (beq_iff_eq.mp hzp) a b
  · have hzp := List.all_eq_true.mp hc.1.1.1.1.1.2 n.pc he7
    have hhi := h.2.2.1 he7
    exact iyr_ne_4015_of_hi_ne n 0xE7 (beq_iff_eq.mp hzp)
      (fun heq => by have hval : (n.ram.get! 0xE8).toNat = 0x3F := congrArg UInt8.toNat heq; omega)
      (fun heq => by have hval : (n.ram.get! 0xE8).toNat = 0x40 := congrArg UInt8.toNat heq; omega)
  · have hzp := List.all_eq_true.mp hc.1.1.1.1.2 n.pc he9
    have hhi := h.2.2.2.1 he9
    exact iyr_ne_4015_of_hi_ne n 0xE9 (beq_iff_eq.mp hzp)
      (fun heq => by have hval : (n.ram.get! 0xEA).toNat = 0x3F := congrArg UInt8.toNat heq; omega)
      (fun heq => by have hval : (n.ram.get! 0xEA).toNat = 0x40 := congrArg UInt8.toNat heq; omega)
  · have hzp := List.all_eq_true.mp hc.1.1.1.2 n.pc hf5
    have hhi := h.2.2.2.2 hf5
    exact iyr_ne_4015_of_hi_ne n 0xF5 (beq_iff_eq.mp hzp)
      (fun heq => by have hval : (n.ram.get! 0xF6).toNat = 0x3F := congrArg UInt8.toNat heq; omega)
      (fun heq => by have hval : (n.ram.get! 0xF6).toNat = 0x40 := congrArg UInt8.toNat heq; omega)

/-! ## Section 5: `RootNmiOnly` & `ReducedStepSideWeak → ReducedStepSide` Bridge -/

/-- Remaining hardware timing assumption: NMI delivery only fires at root stack depth (`k = 0`). -/
def RootNmiOnly (n : Nes) : Prop :=
  let s1 := ((addr (staticMode n.pc)).run (fetch.run n).2).2
  let s2 := ((exec (staticMn n.pc)).run s1).2
  s2.nmiDelay = true → ∃ d0, shapeAt s2.pc = some (0, d0)

/-- Strictly stronger, factored replacement for `ReducedStepSide`. -/
def ReducedStepSideWeak (n : Nes) : Prop :=
  DispatchSafe n ∧
  AbsXSafeWeak n ∧
  IywPtrSafeWeak n ∧
  IyrPtrHiSafeWeak n ∧
  RootNmiOnly n

theorem reducedStepSide_of_weak (n : Nes) (h : ReducedStepSideWeak n) :
    ReducedStepSide n :=
  ⟨h.1,
   highStackAbsX_of_weak n h.2.1,
   ⟨highStackIyw_of_weak n h.2.2.1, nonJeIyr_of_weak n h.2.2.2.1⟩,
   h.2.2.2.2⟩

end NesMario.Proofs

#print axioms NesMario.Proofs.highStackAbsX_partition_cert
#print axioms NesMario.Proofs.guard_84f0_to_84fa_exec7
#print axioms NesMario.Proofs.guard_8f7e_to_8f80_exec
#print axioms NesMario.Proofs.guard_b899_to_b8a2_exec
#print axioms NesMario.Proofs.highStackIyw_partition_cert
#print axioms NesMario.Proofs.getBlockBufferAddr_exec13
#print axioms NesMario.Proofs.guard_870e_to_8716_exec
#print axioms NesMario.Proofs.guard_90cc_to_90d4_exec
#print axioms NesMario.Proofs.guard_bee7_to_beeb_exec
#print axioms NesMario.Proofs.nonJeIyr_zp_partition_cert
#print axioms NesMario.Proofs.reducedStepSide_of_weak
