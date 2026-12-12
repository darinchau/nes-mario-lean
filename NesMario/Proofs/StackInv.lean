import NesMario.Static.StackShape
import NesMario.Static.CfgStep
import NesMario.Proofs.RouteBody
import NesMario.Proofs.NmiDiscipline

/-!
# Dynamic Stack & Flag Invariant (`StackInv`)

Discharges the dynamic control-flow and decode obligations for non-IRQ executions of SMB:
- `hoff`: every reachable decoded instruction is an official 6502 mnemonic (`stackInv_official`,
  `stackInv_raw_official`).
- `hdyn`: every reachable `cfgUnresolved` site (`RTS`, `RTI`, `$8E16: jmp ($0006)`) transitions
  to a `cfgNodes` address (`stackInv_hdyn_rts`, `stackInv_hdyn_rti`, `stackInv_hdyn_jumpEngine`,
  `stackInv_hdyn_step`).
- Inductive preservation `stackInv_cpuTick` under `StackStepSide`, isolating the four
  dynamic program obligations (`NotLiveStackAddr`, 18-site `JumpEngine` index `A < len`,
  SP push headroom, and non-nesting NMI / fault-free `$4015`).
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace NesMario.Proofs

open NesMario NesMario.Static NesMario.Bounds

/-! ## Part A: Static `shapeTable` & `JumpEngine` certificate + pure lookup corollaries -/

def inJumpEngine (pc : UInt16) : Bool :=
  0x8E04 ≤ pc && pc ≤ 0x8E16

def NonStackLinearMn (mn : Mn) : Bool :=
  OfficialMn mn && LinearMn mn &&
    mn != .PHA && mn != .PHP && mn != .PLA && mn != .PLP && mn != .TXS && mn != .TSX

private def jeRomBytes : Array UInt8 :=
  #[0x0A, 0xA8, 0x68, 0x85, 0x04, 0x68, 0x85, 0x05, 0xC8, 0xB1, 0x04,
    0x85, 0x06, 0xC8, 0xB1, 0x04, 0x85, 0x07, 0x6C, 0x06, 0x00]

private def jeShapeOk : Bool :=
  shapeAt 0x8E04 == some (1, 2) && shapeAt 0x8E05 == some (1, 2) && shapeAt 0x8E06 == some (1, 2) &&
  shapeAt 0x8E07 == some (1, 1) && shapeAt 0x8E09 == some (1, 1) &&
  shapeAt 0x8E0A == some (1, 0) && shapeAt 0x8E0C == some (1, 0) && shapeAt 0x8E0D == some (1, 0) &&
  shapeAt 0x8E0F == some (1, 0) && shapeAt 0x8E11 == some (1, 0) && shapeAt 0x8E12 == some (1, 0) &&
  shapeAt 0x8E14 == some (1, 0) && shapeAt 0x8E16 == some (1, 0) &&
  ([0x8E04, 0x8E05, 0x8E06, 0x8E07, 0x8E09, 0x8E0A, 0x8E0C,
    0x8E0D, 0x8E0F, 0x8E11, 0x8E12, 0x8E14, 0x8E16] : List UInt16).all (fun p => flagsAt p == (0, 0)) &&
  (List.range 21).all (fun i => romByteAt (0x8E04 + i.toUInt16) == jeRomBytes[i]!)

private def nodeStaticOk (e : UInt16 × UInt8 × UInt8) : Bool :=
  if e.2.1 == 3 then true else
    let pc := e.1
    let mn := staticMn pc
    let md := staticMode pc
    0x8000 ≤ pc &&
    pc.toNat + (modeLength md).toNat < 0x10000 &&
    e.2.1 ≤ 2 && e.2.2 ≤ 4 &&
    (2 ≤ e.2.2 || inJumpEngine pc) &&
    ((flagsAt pc).1 &&& ~~~0xC3 == 0) &&
    OfficialMn mn &&
    mn != .BRK && mn != .JAM && mn != .TSX &&
    (mn != .TXS || pc == 0x8009) &&
    (!(mn == .JMP && md == .ind) || pc == 0x8E16) &&
    (cfgUnresolved.contains pc == (mn == .RTS || mn == .RTI || pc == 0x8E16)) &&
    (if !inJumpEngine pc then
       if BranchMn mn then
         let next := pc + 2
         let t := next + signExtend (romByteAt (pc + 1))
         !inJumpEngine next && !inJumpEngine t
       else if mn == .JMP && md != .ind then
         !inJumpEngine (romWordAt (pc + 1))
       else if mn == .JSR then
         romWordAt (pc + 1) == 0x8E04 || (!inJumpEngine (pc + 3) && !inJumpEngine (romWordAt (pc + 1)))
       else if LinearMn mn then
         !inJumpEngine (pc + modeLength md)
       else true
     else true)

def staticStackCert : Bool :=
  shapeTable.toList.all nodeStaticOk &&
  dispatchSites.toList.all (fun ⟨site, len⟩ =>
    0x8000 ≤ site && site.toNat + 3 + 2 * len < 0x10000 && len ≤ 55 &&
    romByteAt site == 0x20 && romWordAt (site + 1) == 0x8E04 &&
    shapeAt site == some (1, 2) &&
    (List.range len).all (fun a =>
      let t := siteTarget site a
      cfgNodes.contains t && shapeAt t == some (1, 2) && !inJumpEngine t && flagsAt t == (0, 0))) &&
  jeShapeOk &&
  shapeAt 0x8009 == some (0, 2) && romByteAt 0x8009 == 0x9A &&
  shapeAt 0x8082 == some (2, 2) && flagsAt 0x8082 == (0, 0) && romWordAt 0xFFFA == 0x8082

theorem staticStackCert_true : staticStackCert = true := by native_decide

private theorem array_all_mem {α : Type} {a : Array α} {p : α → Bool}
    (h : a.all p = true) : ∀ x ∈ a.toList, p x = true := by
  intro x hx
  rw [← Array.mem_def] at hx
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
  exact Array.all_iff_forall.mp h i hi ⟨Nat.zero_le i, hi⟩

private theorem tableLookup_go_mem (a : Array (UInt16 × UInt8 × UInt8)) (pc : UInt16) :
    ∀ fuel lo hi kd, hi ≤ a.size → tableLookup.go a pc fuel lo hi = some kd → (pc, kd) ∈ a.toList := by
  intro fuel
  induction fuel with
  | zero => intro lo hi kd _ h; simp [tableLookup.go] at h
  | succ fuel ih =>
    intro lo hi kd hhi h
    unfold tableLookup.go at h
    split at h
    · cases h
    · rename_i hge
      have hlo : lo < hi := Nat.lt_of_not_le hge
      have hm : (lo + hi) / 2 < a.size := by
        have : (lo + hi) / 2 < hi := Nat.div_lt_of_lt_mul (by omega)
        omega
      dsimp only at h
      split at h
      · injection h with hkd
        rename_i heq
        have hpc : a[(lo + hi) / 2]!.1 = pc := beq_iff_eq.mp heq
        have hget : a[(lo + hi) / 2]! = a[(lo + hi) / 2]'hm := getElem!_pos a ((lo + hi) / 2) hm
        have hmem : a[(lo + hi) / 2]'hm ∈ a.toList := Array.getElem_mem_toList hm
        rw [← hget] at hmem
        have heqt : (pc, kd) = a[(lo + hi) / 2]! := by ext <;> simp [hpc, ← hkd]
        rw [heqt]; exact hmem
      · split at h
        · exact ih _ _ _ hhi h
        · exact ih _ _ _ (by omega) h

theorem tableLookup_mem (a : Array (UInt16 × UInt8 × UInt8)) (pc : UInt16) (kd : UInt8 × UInt8)
    (h : tableLookup a pc = some kd) : (pc, kd) ∈ a.toList :=
  tableLookup_go_mem a pc 32 0 a.size kd (Nat.le_refl _) h

theorem shapeAt_mem_shapeTable {pc : UInt16} {k d : UInt8}
    (h : shapeAt pc = some (k, d)) : (pc, k, d) ∈ shapeTable.toList :=
  tableLookup_mem shapeTable pc (k, d) h

theorem shapeAt_mem_cfgNodes {pc : UInt16} {k d : UInt8}
    (h : shapeAt pc = some (k, d)) : pc ∈ cfgNodes.toList :=
  shape_mem_cfgNodes (pc, k, d) (shapeAt_mem_shapeTable h)

private theorem shapeAt_nodeStaticOk {pc : UInt16} {k d : UInt8}
    (h : shapeAt pc = some (k, d)) (hk : k ≤ 2) :
    0x8000 ≤ pc ∧
    pc.toNat + (modeLength (staticMode pc)).toNat < 0x10000 ∧
    d ≤ 4 ∧
    (2 ≤ d ∨ inJumpEngine pc = true) ∧
    ((flagsAt pc).1 &&& ~~~0xC3 == 0) = true ∧
    OfficialMn (staticMn pc) = true ∧
    staticMn pc ≠ .BRK ∧ staticMn pc ≠ .JAM ∧ staticMn pc ≠ .TSX ∧
    (staticMn pc = .TXS → pc = 0x8009) ∧
    (staticMn pc = .JMP ∧ staticMode pc = .ind → pc = 0x8E16) ∧
    (cfgUnresolved.contains pc = (staticMn pc == .RTS || staticMn pc == .RTI || pc == 0x8E16)) ∧
    (inJumpEngine pc = false →
       if BranchMn (staticMn pc) then
         inJumpEngine (pc + 2) = false ∧ inJumpEngine (pc + 2 + signExtend (romByteAt (pc + 1))) = false
       else if staticMn pc == .JMP && staticMode pc != .ind then
         inJumpEngine (romWordAt (pc + 1)) = false
       else if staticMn pc == .JSR then
         romWordAt (pc + 1) = 0x8E04 ∨
           (inJumpEngine (pc + 3) = false ∧ inJumpEngine (romWordAt (pc + 1)) = false)
       else if LinearMn (staticMn pc) then
         inJumpEngine (pc + modeLength (staticMode pc)) = false
       else True) := by
  have hcert := staticStackCert_true
  unfold staticStackCert at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨hc1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hok := List.all_eq_true.mp hc1 (pc, k, d) (shapeAt_mem_shapeTable h)
  have hne3 : (k == 3) = false := (by decide : ∀ x : UInt8, x ≤ 2 → (x == 3) = false) k hk
  unfold nodeStaticOk at hok
  simp only [hne3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  refine ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h4, ?_, h6, h7,
    ?_, ?_, ?_, ?_, ?_, beq_iff_eq.mp h13, fun hnje => ?_⟩
  · rcases Bool.or_eq_true_iff.mp h5 with hl | hr
    · exact Or.inl (of_decide_eq_true hl)
    · exact Or.inr hr
  · intro heq; rw [heq] at h8; cases h8
  · intro heq; rw [heq] at h9; cases h9
  · intro heq; rw [heq] at h10; cases h10
  · intro heq
    rcases Bool.or_eq_true_iff.mp h11 with ht | hp
    · rw [heq] at ht; cases ht
    · exact beq_iff_eq.mp hp
  · rintro ⟨hm, hmd⟩
    rcases Bool.or_eq_true_iff.mp h12 with hj | hp
    · rw [hm, hmd] at hj; cases hj
    · exact beq_iff_eq.mp hp
  · have hnot : ∀ b : Bool, (!b) = true → b = false := fun b hb => by cases b <;> cases hb <;> rfl
    have hnt : (!inJumpEngine pc) = true := by rw [hnje]; rfl
    simp only [hnt, ↓reduceIte] at h14
    by_cases hbr : BranchMn (staticMn pc) = true
    · simp only [hbr, ↓reduceIte] at h14 ⊢
      have hb := Bool.and_eq_true_iff.mp h14
      exact ⟨hnot _ hb.1, hnot _ hb.2⟩
    · have hbrf : BranchMn (staticMn pc) = false := Bool.eq_false_iff.mpr hbr
      simp only [hbrf, Bool.false_eq_true, ↓reduceIte] at h14 ⊢
      by_cases hjmp : (staticMn pc == .JMP) = true ∧ (staticMode pc != .ind) = true
      · simp only [hjmp] at h14 ⊢
        exact hnot _ h14
      · have hjmp' : (staticMn pc == .JMP && staticMode pc != .ind) = false :=
          Bool.eq_false_iff.mpr (fun h' => hjmp (Bool.and_eq_true_iff.mp h'))
        simp only [hjmp, hjmp', Bool.false_eq_true, ↓reduceIte] at h14 ⊢
        by_cases hjsr : (staticMn pc == .JSR) = true
        · simp only [hjsr, ↓reduceIte] at h14 ⊢
          rcases Bool.or_eq_true_iff.mp h14 with he | ha
          · exact Or.inl (beq_iff_eq.mp he)
          · have hb := Bool.and_eq_true_iff.mp ha
            exact Or.inr ⟨hnot _ hb.1, hnot _ hb.2⟩
        · have hjsrf : (staticMn pc == .JSR) = false := Bool.eq_false_iff.mpr hjsr
          simp only [hjsrf, Bool.false_eq_true, ↓reduceIte] at h14 ⊢
          by_cases hlin : LinearMn (staticMn pc) = true
          · simp only [hlin, ↓reduceIte] at h14 ⊢
            exact hnot _ h14
          · simp only [Bool.eq_false_iff.mpr hlin, Bool.false_eq_true, ↓reduceIte]

theorem shapeAt_rom {pc : UInt16} {k d : UInt8}
    (h : shapeAt pc = some (k, d)) (hk : k ≤ 2) : pc ≥ 0x8000 :=
  (shapeAt_nodeStaticOk h hk).1

theorem shapeAt_official {pc : UInt16} {k d : UInt8}
    (h : shapeAt pc = some (k, d)) (hk : k ≤ 2) : OfficialMn (staticMn pc) = true :=
  (shapeAt_nodeStaticOk h hk).2.2.2.2.2.1

theorem shapeAt_unresolved_cases {pc : UInt16} {k d : UInt8}
    (h : shapeAt pc = some (k, d)) (hk : k ≤ 2) (hu : pc ∈ cfgUnresolved.toList) :
    staticMn pc = .RTS ∨ staticMn pc = .RTI ∨ pc = 0x8E16 := by
  have heq := (shapeAt_nodeStaticOk h hk).2.2.2.2.2.2.2.2.2.2.2.1
  have hcin : cfgUnresolved.contains pc = true := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hu)
  rw [hcin] at heq
  rcases Bool.or_eq_true_iff.mp heq.symm with h1 | h3
  · rcases Bool.or_eq_true_iff.mp h1 with h1' | h2'
    · exact Or.inl (by
        generalize staticMn pc = m at h1' ⊢
        cases m <;> first | rfl | exact absurd h1' (by decide))
    · exact Or.inr (Or.inl (by
        generalize staticMn pc = m at h2' ⊢
        cases m <;> first | rfl | exact absurd h2' (by decide)))
  · exact Or.inr (Or.inr (beq_iff_eq.mp h3))

private theorem shapeAt_nodeShapeOk {pc : UInt16} {k d : UInt8}
    (h : shapeAt pc = some (k, d)) : nodeShapeOk pc k d = true :=
  array_all_mem shapeLocalCheck_true (pc, k, d) (shapeAt_mem_shapeTable h)

private theorem shapeAt_nodeFlagsOk {pc : UInt16} {k d : UInt8}
    (h : shapeAt pc = some (k, d)) : nodeFlagsOk pc = true :=
  array_all_mem flagLocalCheck_true (pc, k, d) (shapeAt_mem_shapeTable h)

private theorem shapeAt_flags_mask_c3 {pc : UInt16} {k d : UInt8}
    (h : shapeAt pc = some (k, d)) (hk : k ≤ 2) : (flagsAt pc).1 &&& 0xC3 = (flagsAt pc).1 := by
  have hm := (shapeAt_nodeStaticOk h hk).2.2.2.2.1
  exact (by decide : ∀ m : UInt8, (m &&& ~~~0xC3 == 0) = true → m &&& 0xC3 = m) _ hm

private theorem flags_mask_c3_to_30 (m : UInt8) (hc3 : m &&& 0xC3 = m) :
    m &&& 0xCF = m ∧ (0x20 : UInt8) &&& m = 0 :=
  (by decide : ∀ x : UInt8, x &&& 0xC3 = x → (x &&& 0xCF = x ∧ (0x20 : UInt8) &&& x = 0)) m hc3

private theorem dispatchSites_cert {site : UInt16} {len : Nat}
    (hs : (site, len) ∈ dispatchSites.toList) :
    0x8000 ≤ site ∧ site.toNat + 3 + 2 * len < 0x10000 ∧ len ≤ 55 ∧
    romByteAt site = 0x20 ∧ romWordAt (site + 1) = 0x8E04 ∧
    shapeAt site = some (1, 2) ∧
    ∀ a < len, (siteTarget site a ∈ cfgNodes.toList ∧ shapeAt (siteTarget site a) = some (1, 2) ∧
      inJumpEngine (siteTarget site a) = false ∧ flagsAt (siteTarget site a) = (0, 0)) := by
  have hcert := staticStackCert_true
  unfold staticStackCert at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨_, hc2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have h1 := List.all_eq_true.mp hc2 (site, len) hs
  simp only [Bool.and_eq_true] at h1
  rcases h1 with ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg⟩
  refine ⟨of_decide_eq_true ha, of_decide_eq_true hb, of_decide_eq_true hc,
    beq_iff_eq.mp hd, beq_iff_eq.mp he, beq_iff_eq.mp hf, fun a hlt => ?_⟩
  have h2 := List.all_eq_true.mp hg a (List.mem_range.mpr hlt)
  simp only [Bool.and_eq_true] at h2
  rcases h2 with ⟨⟨⟨h21, h22⟩, h23⟩, h24⟩
  exact ⟨Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h21), beq_iff_eq.mp h22,
    (by cases h : inJumpEngine (siteTarget site a) <;> simp_all), beq_iff_eq.mp h24⟩

private theorem list_find?_mem_and_some {α : Type} {p : α → Bool} {l : List α} {a : α}
    (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold List.find? at h
    cases hx : p x
    · simp only [hx] at h; rcases ih h with ⟨hm, hs⟩; exact ⟨List.mem_cons_of_mem x hm, hs⟩
    · simp only [hx] at h; injection h with heq; exact ⟨heq ▸ List.mem_cons_self, heq ▸ hx⟩

private theorem siteLength_some_iff {site : UInt16} {len : Nat}
    (h : siteLength site = some len) : (site, len) ∈ dispatchSites.toList := by
  unfold siteLength at h
  cases hf : dispatchSites.find? (·.1 == site) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    injection h with hp
    rw [← Array.find?_toList] at hf
    obtain ⟨hmem, hsome⟩ := list_find?_mem_and_some hf
    have heq : site = p.1 := (beq_iff_eq.mp hsome).symm
    rw [← hp, heq]
    exact hmem

private theorem staticStack_cert_shapes :
    shapeAt 0x8009 = some (0, 2) ∧ romByteAt 0x8009 = 0x9A ∧
    shapeAt 0x8082 = some (2, 2) ∧ flagsAt 0x8082 = (0, 0) ∧ romWordAt 0xFFFA = 0x8082 := by
  have hcert := staticStackCert_true
  unfold staticStackCert at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc8⟩
  exact ⟨beq_iff_eq.mp hc4, beq_iff_eq.mp hc5, beq_iff_eq.mp hc6, beq_iff_eq.mp hc7, beq_iff_eq.mp hc8⟩

private theorem je_cert_bytes (i : Nat) (hi : i < 21) :
    romByteAt (0x8E04 + i.toUInt16) = jeRomBytes[i]! := by
  have hcert := staticStackCert_true
  unfold staticStackCert jeShapeOk at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, ⟨_, hbytes⟩⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact beq_iff_eq.mp (List.all_eq_true.mp hbytes i (List.mem_range.mpr hi))

private theorem je_cert_shapes :
    shapeAt 0x8E04 = some (1, 2) ∧ shapeAt 0x8E05 = some (1, 2) ∧ shapeAt 0x8E06 = some (1, 2) ∧
    shapeAt 0x8E07 = some (1, 1) ∧ shapeAt 0x8E09 = some (1, 1) ∧
    shapeAt 0x8E0A = some (1, 0) ∧ shapeAt 0x8E0C = some (1, 0) ∧ shapeAt 0x8E0D = some (1, 0) ∧
    shapeAt 0x8E0F = some (1, 0) ∧ shapeAt 0x8E11 = some (1, 0) ∧ shapeAt 0x8E12 = some (1, 0) ∧
    shapeAt 0x8E14 = some (1, 0) ∧ shapeAt 0x8E16 = some (1, 0) := by
  have hcert := staticStackCert_true
  unfold staticStackCert jeShapeOk at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, ⟨⟨hj, _⟩, _⟩⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rcases hj with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩, s10⟩, s11⟩, s12⟩, s13⟩
  exact ⟨beq_iff_eq.mp s1, beq_iff_eq.mp s2, beq_iff_eq.mp s3, beq_iff_eq.mp s4,
    beq_iff_eq.mp s5, beq_iff_eq.mp s6, beq_iff_eq.mp s7, beq_iff_eq.mp s8,
    beq_iff_eq.mp s9, beq_iff_eq.mp s10, beq_iff_eq.mp s11, beq_iff_eq.mp s12, beq_iff_eq.mp s13⟩

private theorem je_cert_flags {pc : UInt16}
    (hpc : pc ∈ ([0x8E04, 0x8E05, 0x8E06, 0x8E07, 0x8E09, 0x8E0A, 0x8E0C,
      0x8E0D, 0x8E0F, 0x8E11, 0x8E12, 0x8E14, 0x8E16] : List UInt16)) :
    flagsAt pc = (0, 0) := by
  have hcert := staticStackCert_true
  unfold staticStackCert jeShapeOk at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, ⟨⟨_, hfl⟩, _⟩⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact beq_iff_eq.mp (List.all_eq_true.mp hfl pc hpc)

/-! ## Part B: Dynamic stack frames, `StackMatches`, push/pop, and word algebra -/

inductive Frame
  | call (ret : UInt16) (callerK callerD : UInt8) (callerTemps : List UInt8)
  | disp (site : UInt16) (len idx : Nat) (remBytes : Nat)
  | nmi  (p : UInt8) (ret : UInt16) (prevK prevD : UInt8) (prevTemps : List UInt8)

def Frame.bytes : Frame → List UInt8
  | .call ret _ _ ts => [(ret - 1).toUInt8, ((ret - 1) >>> 8).toUInt8] ++ ts
  | .disp site _ _ 2 => [(site + 2).toUInt8, ((site + 2) >>> 8).toUInt8]
  | .disp site _ _ 1 => [((site + 2) >>> 8).toUInt8]
  | .disp _ _ _ _    => []
  | .nmi p ret _ _ ts => [p, ret.toUInt8, (ret >>> 8).toUInt8] ++ ts

def StackMatches (ram : ByteArray) : UInt8 → List UInt8 → Prop
  | _, [] => True
  | s, b :: bs =>
      ram.get! (stackAddr (s + 1) &&& 0x7FF).toNat = b ∧ StackMatches ram (s + 1) bs

def NotLiveStackAddr (sp : UInt8) (a : UInt16) : Prop :=
  a < 0x2000 → ¬ (0x100 + sp.toNat < (a &&& 0x7FF).toNat ∧ (a &&& 0x7FF).toNat ≤ 0x1FF)

private theorem u16_of_lo_hi (w : UInt16) :
    w.toUInt8.toUInt16 ||| ((w >>> 8).toUInt8.toUInt16 <<< 8) = w := by
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt16, UInt16.toBitVec_toUInt8, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have : i < 8 ∨ (8 ≤ i ∧ i < 16) := by omega
  rcases this with h | ⟨h1, h2⟩
  · simp [h, hi]
  · have hsub : i - 8 < 8 := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp [show ¬ (i < 8) by omega, hi, show i - 8 < 16 by omega, hsub, hadd]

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

private theorem iyr_addr_math (lo hi y : UInt8) :
    let tr : UInt16 := lo.toUInt16 + y.toUInt16
    let ta : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
    (if tr &&& (0xFF00 : UInt16) != 0 then ta + 0x100 else ta) =
      (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + y.toUInt16 := by
  dsimp only
  have hlo := lo.toNat_lt; have hhi := hi.toNat_lt; have hy := y.toNat_lt
  have htr : (lo.toUInt16 + y.toUInt16).toNat = lo.toNat + y.toNat := by
    rw [UInt16.toNat_add]; change (lo.toNat + y.toNat) % 65536 = _; omega
  have hlow : ((lo.toUInt16 + y.toUInt16) &&& 0xFF) = (lo + y).toUInt16 := by
    apply UInt16.toNat.inj
    rw [UInt16.toNat_and, htr]
    change (lo.toNat + y.toNat) &&& 255 = (lo.toNat + y.toNat) % 256
    rw [Nat.and_two_pow_sub_one_eq_mod _ 8]
  rw [hlow]
  have hta_nat : ((lo + y).toUInt16 ||| (hi.toUInt16 <<< 8)).toNat =
      (lo.toNat + y.toNat) % 256 + hi.toNat * 256 := by
    rw [u16_lo_hi_toNat]; rfl
  have hrhs_nat : ((lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + y.toUInt16).toNat =
      (lo.toNat + hi.toNat * 256 + y.toNat) % 65536 := by
    rw [UInt16.toNat_add, u16_lo_hi_toNat]; rfl
  by_cases hc : lo.toNat + y.toNat < 256
  · have hhi0 : ((lo.toUInt16 + y.toUInt16) &&& (0xFF00 : UInt16)) = 0 := by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi'
      simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]
      have hmask : ∀ j : Nat, j < 8 → ((0xFF00 : UInt16).toBitVec).getLsbD j = false := by decide
      by_cases h8 : i < 8
      · rw [hmask i h8]; simp
      · have hzero : (lo.toUInt16 + y.toUInt16).toBitVec.getLsbD i = false := by
          rw [BitVec.getLsbD, UInt16.toNat_toBitVec, htr]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show lo.toNat + y.toNat < 2 ^ 8 by omega)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ i by omega)))
        rw [hzero]; simp
    simp only [hhi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    apply UInt16.toNat.inj; rw [hta_nat, hrhs_nat]; omega
  · have hhi1 : ((lo.toUInt16 + y.toUInt16) &&& (0xFF00 : UInt16) != 0) = true := by
      have hne : ((lo.toUInt16 + y.toUInt16) &&& (0xFF00 : UInt16)) ≠ 0 := by
        intro h0
        have hb := congrArg (fun x : UInt16 => x.toBitVec.getLsbD 8) h0
        simp only [UInt16.toBitVec_and, BitVec.getLsbD_and] at hb
        have h1 : (0xFF00 : UInt16).toBitVec.getLsbD 8 = true := by decide
        have h2 : (lo.toUInt16 + y.toUInt16).toBitVec.getLsbD 8 = true := by
          rw [BitVec.getLsbD, UInt16.toNat_toBitVec, htr]
          have : (lo.toNat + y.toNat) / 256 = 1 := by omega
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, this]
        rw [h1, h2] at hb; cases hb
      exact bne_iff_ne.mpr hne
    simp only [hhi1, ↓reduceIte]
    apply UInt16.toNat.inj; rw [UInt16.toNat_add, hta_nat, hrhs_nat]
    change ((lo.toNat + y.toNat) % 256 + hi.toNat * 256 + 256) % 65536 = _
    omega

private theorem byteArray_get!_set!_ne (ram : ByteArray) (i j : Nat) (v : UInt8)
    (hi : i < ram.size) (hj : j < ram.size) (hne : i ≠ j) :
    (ram.set! i v).get! j = ram.get! j := by
  have h1 : j < (ram.set! i v).size := by rw [ByteArray.size_set!]; exact hj
  have h2 : (ram.set! i v).get! j = (ram.set! i v)[j]'h1 := getElem!_pos (ram.set! i v).data j h1
  have h3 : ram.get! j = ram[j]'hj := getElem!_pos ram.data j hj
  rw [h2, ByteArray.getElem_set! ram i j v hi hj]
  simp only [hne, ↓reduceIte]; exact h3.symm

private theorem byteArray_get!_set!_eq (ram : ByteArray) (i : Nat) (v : UInt8) (hi : i < ram.size) :
    (ram.set! i v).get! i = v := by
  have h1 : i < (ram.set! i v).size := by rw [ByteArray.size_set!]; exact hi
  have h2 : (ram.set! i v).get! i = (ram.set! i v)[i]'h1 := getElem!_pos (ram.set! i v).data i h1
  rw [h2, ByteArray.getElem_set! ram i i v hi hi]
  simp

private theorem stackAddr_idx_eq (sp : UInt8) :
    (stackAddr sp &&& 0x7FF).toNat = 0x100 + sp.toNat := by
  exact (by decide : ∀ p : UInt8, ((0x100 ||| p.toUInt16) &&& 0x7FF).toNat = 0x100 + p.toNat) sp

private theorem stackAddr_idx_lt (sp : UInt8) :
    (stackAddr sp &&& 0x7FF).toNat < 0x800 := by
  rw [stackAddr_idx_eq]; have := sp.toNat_lt; omega

private theorem u8_add1_toNat (s : UInt8) (hlt : s.toNat < 0xFF) :
    (s + 1).toNat = s.toNat + 1 := by
  rw [UInt8.toNat_add]; change (s.toNat + 1) % 256 = _; omega

private theorem u8_sub1_toNat (s : UInt8) (hge : 1 ≤ s.toNat) :
    (s - 1).toNat = s.toNat - 1 :=
  (by decide : ∀ x : UInt8, 1 ≤ x.toNat → (x - 1).toNat = x.toNat - 1) s hge

private theorem u8_sub_1_1 : ∀ x : UInt8, (x - 1) - 1 = x - 2 := by decide

theorem stackMatches_ram_congr {ram1 ram2 : ByteArray} :
    ∀ (bs : List UInt8) (s : UInt8),
      (∀ k < bs.length, ram2.get! (stackAddr (s + UInt8.ofNat (k + 1)) &&& 0x7FF).toNat =
        ram1.get! (stackAddr (s + UInt8.ofNat (k + 1)) &&& 0x7FF).toNat) →
      StackMatches ram1 s bs → StackMatches ram2 s bs
  | [], _, _, _ => trivial
  | _ :: bs, s, hagree, ⟨h0, htail⟩ => by
    refine ⟨?_, stackMatches_ram_congr bs (s + 1) (fun k hk => ?_) htail⟩
    · have h0' := hagree 0 (Nat.zero_lt_succ _)
      simpa using h0'.trans h0
    · have hk' := hagree (k + 1) (Nat.succ_lt_succ hk)
      have h1 : UInt8.ofNat (k + 1 + 1) = 1 + UInt8.ofNat (k + 1) := by
        apply UInt8.toNat.inj
        change (k + 1 + 1) % 256 = (1 + (k + 1) % 256) % 256
        omega
      have hadd : s + UInt8.ofNat (k + 1 + 1) = (s + 1) + UInt8.ofNat (k + 1) := by
        rw [h1, ← UInt8.add_assoc, UInt8.add_comm s 1, UInt8.add_assoc]
      exact hadd ▸ hk'

private theorem stackMatches_set_ne (ram : ByteArray) (bs : List UInt8) (s : UInt8)
    (hsz : ram.size = 0x800) (hbnd : s.toNat + bs.length ≤ 0xFF)
    (i : Nat) (hi : i < 0x800) (v : UInt8)
    (houtside : ¬ (0x100 + s.toNat < i ∧ i ≤ 0x100 + s.toNat + bs.length))
    (hm : StackMatches ram s bs) :
    StackMatches (ram.set! i v) s bs := by
  apply stackMatches_ram_congr bs s _ hm
  intro k hk
  have hslt : (s + UInt8.ofNat (k + 1)).toNat = s.toNat + k + 1 := by
    rw [UInt8.toNat_add]
    change (s.toNat + (k + 1) % 256) % 256 = s.toNat + k + 1
    omega
  have hslot : (stackAddr (s + UInt8.ofNat (k + 1)) &&& 0x7FF).toNat = 0x100 + s.toNat + k + 1 := by
    rw [stackAddr_idx_eq, hslt]; omega
  have hne : i ≠ (stackAddr (s + UInt8.ofNat (k + 1)) &&& 0x7FF).toNat := by
    intro heq; rw [hslot] at heq; apply houtside; omega
  exact byteArray_get!_set!_ne ram i _ v (by rw [hsz]; exact hi) (by rw [hsz]; exact stackAddr_idx_lt _) hne

theorem stackMatches_rawWrite_of_not_live (n : Nes) (a : UInt16) (v : UInt8)
    (bs : List UInt8) (hsz : n.ram.size = 0x800) (hbnd : n.s.toNat + bs.length ≤ 0xFF)
    (hnol : NotLiveStackAddr n.s a) (hm : StackMatches n.ram n.s bs) :
    StackMatches (rawWrite n a v).ram n.s bs := by
  rw [rawWrite_ram]
  by_cases ha : a < 0x2000
  · simp only [ha, ↓reduceIte]
    have hi : (a &&& 0x7FF).toNat < 0x800 := by
      change a.toNat &&& 0x7FF < 0x800; have : a.toNat &&& 0x7FF ≤ 0x7FF := Nat.and_le_right; omega
    have hnot := hnol ha
    refine stackMatches_set_ne n.ram bs n.s hsz hbnd (a &&& 0x7FF).toNat hi v ?_ hm
    intro ⟨h1, h2⟩; exact hnot ⟨h1, by omega⟩
  · simp only [ha, ↓reduceIte]; exact hm

theorem stackMatches_push1 (ram : ByteArray) (s v : UInt8) (bs : List UInt8)
    (hsz : ram.size = 0x800) (hhead : 1 ≤ s.toNat) (hbnd : s.toNat + bs.length ≤ 0xFF)
    (hm : StackMatches ram s bs) :
    let ram' := ram.set! (stackAddr s &&& 0x7FF).toNat v
    let s' := s - 1
    StackMatches ram' s' (v :: bs) ∧ s'.toNat + (v :: bs).length ≤ 0xFF := by
  have hs' : (s - 1).toNat = s.toNat - 1 := u8_sub1_toNat s hhead
  have hs1 : (s - 1) + 1 = s := by
    apply UInt8.toNat.inj; rw [UInt8.toNat_add, hs']; change (s.toNat - 1 + 1) % 256 = _; omega
  refine ⟨⟨?_, ?_⟩, by simp only [List.length_cons, hs']; omega⟩
  · rw [hs1]; exact byteArray_get!_set!_eq ram _ v (by rw [hsz]; exact stackAddr_idx_lt s)
  · rw [hs1]
    refine stackMatches_set_ne ram bs s hsz hbnd _ (stackAddr_idx_lt s) v ?_ hm
    rw [stackAddr_idx_eq]; omega

theorem stackMatches_push2 (ram : ByteArray) (s hi lo : UInt8) (bs : List UInt8)
    (hsz : ram.size = 0x800) (hhead : 2 ≤ s.toNat) (hbnd : s.toNat + bs.length ≤ 0xFF)
    (hm : StackMatches ram s bs) :
    let ram1 := ram.set! (stackAddr s &&& 0x7FF).toNat hi
    let ram2 := ram1.set! (stackAddr (s - 1) &&& 0x7FF).toNat lo
    let s2 := s - 2
    StackMatches ram2 s2 (lo :: hi :: bs) ∧ s2.toNat + (lo :: hi :: bs).length ≤ 0xFF := by
  have p1 := stackMatches_push1 ram s hi bs hsz (by omega) hbnd hm
  have hs1 : (s - 1).toNat = s.toNat - 1 := u8_sub1_toNat s (by omega)
  have hsz1 : (ram.set! (stackAddr s &&& 0x7FF).toNat hi).size = 0x800 := by
    rw [ByteArray.size_set!]; exact hsz
  have p2 := stackMatches_push1 _ (s - 1) lo (hi :: bs) hsz1 (by omega) p1.2 p1.1
  have hs2 : (s - 1) - 1 = s - 2 := u8_sub_1_1 s
  simpa [hs2] using p2

theorem stackMatches_push3 (ram : ByteArray) (s bhi blo bp : UInt8) (bs : List UInt8)
    (hsz : ram.size = 0x800) (hhead : 3 ≤ s.toNat) (hbnd : s.toNat + bs.length ≤ 0xFF)
    (hm : StackMatches ram s bs) :
    let ram1 := ram.set! (stackAddr s &&& 0x7FF).toNat bhi
    let ram2 := ram1.set! (stackAddr (s - 1) &&& 0x7FF).toNat blo
    let ram3 := ram2.set! (stackAddr (s - 2) &&& 0x7FF).toNat bp
    let s3 := s - 3
    StackMatches ram3 s3 (bp :: blo :: bhi :: bs) ∧ s3.toNat + (bp :: blo :: bhi :: bs).length ≤ 0xFF := by
  have p2 := stackMatches_push2 ram s bhi blo bs hsz (by omega) hbnd hm
  have hs2 : (s - 2).toNat = s.toNat - 2 :=
    (by decide : ∀ x : UInt8, 2 ≤ x.toNat → (x - 2).toNat = x.toNat - 2) s (by omega)
  have hsz2 : ((ram.set! (stackAddr s &&& 0x7FF).toNat bhi).set! (stackAddr (s - 1) &&& 0x7FF).toNat blo).size = 0x800 := by
    rw [ByteArray.size_set!, ByteArray.size_set!]; exact hsz
  have p3 := stackMatches_push1 _ (s - 2) bp (blo :: bhi :: bs) hsz2 (by omega) p2.2 p2.1
  have hs3 : (s - 2) - 1 = s - 3 :=
    (by decide : ∀ x : UInt8, (x - 2) - 1 = x - 3) s
  simpa [hs3] using p3

theorem stackMatches_pop1 {ram : ByteArray} {s b : UInt8} {bs : List UInt8}
    (hbnd : s.toNat + (b :: bs).length ≤ 0xFF) (hm : StackMatches ram s (b :: bs)) :
    ram.get! (stackAddr (s + 1) &&& 0x7FF).toNat = b ∧
    StackMatches ram (s + 1) bs ∧ (s + 1).toNat + bs.length ≤ 0xFF := by
  have hs1 : (s + 1).toNat = s.toNat + 1 := u8_add1_toNat s (by simp at hbnd; omega)
  exact ⟨hm.1, hm.2, by simp only [List.length_cons] at hbnd; omega⟩

theorem ramWord_of_stackMatches_rts {ram : ByteArray} {s : UInt8} {ret : UInt16} {rest : List UInt8}
    (hbnd : s.toNat + ([(ret - 1).toUInt8, ((ret - 1) >>> 8).toUInt8] ++ rest).length ≤ 0xFF)
    (hm : StackMatches ram s ([(ret - 1).toUInt8, ((ret - 1) >>> 8).toUInt8] ++ rest)) :
    ramWord ram (stackAddr (s + 1)) (stackAddr (s + 2)) + 1 = ret ∧
    StackMatches ram (s + 2) rest ∧ (s + 2).toNat + rest.length ≤ 0xFF := by
  have p1 := stackMatches_pop1 hbnd hm
  have p2 := stackMatches_pop1 p1.2.2 p1.2.1
  have hs2 : (s + 1) + 1 = s + 2 := UInt8.add_assoc s 1 1
  have hw : ramWord ram (stackAddr (s + 1)) (stackAddr (s + 2)) + 1 = ret := by
    unfold ramWord
    rw [p1.1, ← hs2, p2.1, u16_of_lo_hi (ret - 1), UInt16.sub_add_cancel]
  exact ⟨hw, hs2 ▸ p2.2.1, hs2 ▸ p2.2.2⟩

theorem ramWord_of_stackMatches_rti {ram : ByteArray} {s p : UInt8} {ret : UInt16} {rest : List UInt8}
    (hbnd : s.toNat + ([p, ret.toUInt8, (ret >>> 8).toUInt8] ++ rest).length ≤ 0xFF)
    (hm : StackMatches ram s ([p, ret.toUInt8, (ret >>> 8).toUInt8] ++ rest)) :
    ram.get! (stackAddr (s + 1) &&& 0x7FF).toNat = p ∧
    ramWord ram (stackAddr (s + 2)) (stackAddr (s + 3)) = ret ∧
    StackMatches ram (s + 3) rest ∧ (s + 3).toNat + rest.length ≤ 0xFF := by
  have p1 := stackMatches_pop1 hbnd hm
  have p2 := stackMatches_pop1 p1.2.2 p1.2.1
  have p3 := stackMatches_pop1 p2.2.2 p2.2.1
  have hs2 : (s + 1) + 1 = s + 2 := UInt8.add_assoc s 1 1
  have hs3 : (s + 2) + 1 = s + 3 := UInt8.add_assoc s 2 1
  have hp3 : ram.get! (stackAddr (s + 3) &&& 0x7FF).toNat = (ret >>> 8).toUInt8 := by
    rw [← hs3, ← hs2]; exact p3.1
  have hw : ramWord ram (stackAddr (s + 2)) (stackAddr (s + 3)) = ret := by
    unfold ramWord
    rw [← hs2, p2.1, hp3, u16_of_lo_hi ret]
  exact ⟨p1.1, hw, hs3 ▸ hs2 ▸ p3.2.1, hs3 ▸ hs2 ▸ p3.2.2⟩

/-! ## Part C: `FlagsHold`, `JumpEnginePcInv`, `FramesWF`, and `StackInv` -/

def FlagsHold (n : Nes) : Prop :=
  let (m, v) := flagsAt n.pc
  (n.p &&& m) = (v &&& m)

def InNmi (k : UInt8) (fs : List Frame) : Prop :=
  k = 2 ∨ ∃ p r pk pd ts, Frame.nmi p r pk pd ts ∈ fs

def JumpEnginePcInv (n : Nes) (pc site : UInt16) (idx rem : Nat) : Prop :=
  let lo := (site + 2).toUInt8
  let hi := ((site + 2) >>> 8).toUInt8
  let tgt := siteTarget site idx
  (pc = 0x8E04 ∧ rem = 2 ∧ n.a.toNat = idx) ∨
  (pc = 0x8E05 ∧ rem = 2 ∧ n.a = UInt8.ofNat (2 * idx)) ∨
  (pc = 0x8E06 ∧ rem = 2 ∧ n.y = UInt8.ofNat (2 * idx)) ∨
  (pc = 0x8E07 ∧ rem = 1 ∧ n.y = UInt8.ofNat (2 * idx) ∧ n.a = lo) ∨
  (pc = 0x8E09 ∧ rem = 1 ∧ n.y = UInt8.ofNat (2 * idx) ∧ n.ram.get! 4 = lo) ∨
  (pc = 0x8E0A ∧ rem = 0 ∧ n.y = UInt8.ofNat (2 * idx) ∧ n.ram.get! 4 = lo ∧ n.a = hi) ∨
  (pc = 0x8E0C ∧ rem = 0 ∧ n.y = UInt8.ofNat (2 * idx) ∧ n.ram.get! 4 = lo ∧ n.ram.get! 5 = hi) ∨
  (pc = 0x8E0D ∧ rem = 0 ∧ n.y = UInt8.ofNat (2 * idx + 1) ∧ n.ram.get! 4 = lo ∧ n.ram.get! 5 = hi) ∨
  (pc = 0x8E0F ∧ rem = 0 ∧ n.y = UInt8.ofNat (2 * idx + 1) ∧ n.ram.get! 4 = lo ∧ n.ram.get! 5 = hi ∧ n.a = tgt.toUInt8) ∨
  (pc = 0x8E11 ∧ rem = 0 ∧ n.y = UInt8.ofNat (2 * idx + 1) ∧ n.ram.get! 4 = lo ∧ n.ram.get! 5 = hi ∧ n.ram.get! 6 = tgt.toUInt8) ∨
  (pc = 0x8E12 ∧ rem = 0 ∧ n.y = UInt8.ofNat (2 * idx + 2) ∧ n.ram.get! 4 = lo ∧ n.ram.get! 5 = hi ∧ n.ram.get! 6 = tgt.toUInt8) ∨
  (pc = 0x8E14 ∧ rem = 0 ∧ n.ram.get! 6 = tgt.toUInt8 ∧ n.a = (tgt >>> 8).toUInt8) ∨
  (pc = 0x8E16 ∧ rem = 0 ∧ n.ram.get! 6 = tgt.toUInt8 ∧ n.ram.get! 7 = (tgt >>> 8).toUInt8)

def FramesTailWF : UInt8 → UInt8 → List UInt8 → List Frame → Prop
  | k, d, temps, [] =>
      if k == 0 then temps.length + 2 = d.toNat ∧ d ≤ 4 else False
  | _, _, _, Frame.disp _ _ _ _ :: _ => False
  | k, d, temps, Frame.call ret ck cd cts :: rest =>
      if k == 1 then
        temps.length + 2 = d.toNat ∧ d ≤ 4 ∧
        shapeAt ret = some (ck, cd) ∧ inJumpEngine ret = false ∧
        ck ≤ 2 ∧ flagsAt ret = (0, 0) ∧ FramesTailWF ck cd cts rest
      else False
  | k, d, temps, Frame.nmi p ret pk pd pts :: rest =>
      if k == 2 then
        temps.length + 2 = d.toNat ∧ d ≤ 4 ∧
        shapeAt ret = some (pk, pd) ∧ inJumpEngine ret = false ∧
        pk ≤ 2 ∧ (let (m, v) := flagsAt ret; (p &&& m) = (v &&& m)) ∧
        ¬ InNmi pk rest ∧ FramesTailWF pk pd pts rest
      else False

def FramesWF (n : Nes) (pc : UInt16) (k d : UInt8) (curTemps : List UInt8) (fs : List Frame) : Prop :=
  shapeAt pc = some (k, d) ∧ k ≤ 2 ∧
  if inJumpEngine pc = true then
    curTemps = [] ∧ k = 1 ∧
    ∃ site len idx rem rest,
      fs = Frame.disp site len idx rem :: rest ∧
      (site, len) ∈ dispatchSites.toList ∧ idx < len ∧
      FramesTailWF 1 2 [] rest ∧ JumpEnginePcInv n pc site idx rem
  else
    FramesTailWF k d curTemps fs

def StackInv (n : Nes) : Prop :=
  n.prg = smbPrg ∧
  n.ram.size = 0x800 ∧
  n.frozen = false ∧
  NmiDelayInv n ∧
  FlagsHold n ∧
  ∃ (k d : UInt8) (curTemps : List UInt8) (fs : List Frame),
    FramesWF n n.pc k d curTemps fs ∧
    StackMatches n.ram n.s (curTemps ++ fs.flatMap Frame.bytes) ∧
    n.s.toNat + (curTemps ++ fs.flatMap Frame.bytes).length ≤ 0xFF

/-! ## Part D: Boot entry, CFG/ROM closure, `hoff`, and `hdyn` -/

theorem smbBootState_frozen_and_flags :
    smbBootState.frozen = false ∧
    shapeAt 0x8000 = some (0, 2) ∧
    flagsAt 0x8000 = (0, 0) := by
  native_decide

theorem stackInv_of_reset_entry (n : Nes)
    (hprg : n.prg = smbPrg) (hram : n.ram.size = 0x800)
    (hfz : n.frozen = false) (hnd : NmiDelayInv n) (hpc : n.pc = 0x8000) :
    StackInv n := by
  refine ⟨hprg, hram, hfz, hnd, ?_, 0, 2, [], [], ?_, ?_, ?_⟩
  · unfold FlagsHold; rw [hpc, smbBootState_frozen_and_flags.2.2]; dsimp only; rw [UInt8.and_zero, UInt8.and_zero]
  · refine ⟨by rw [hpc]; exact smbBootState_frozen_and_flags.2.1, by decide, ?_⟩
    have hnje : inJumpEngine n.pc = false := by
      rw [hpc]; exact (by decide : inJumpEngine 0x8000 = false)
    simp only [hnje, Bool.false_eq_true, ↓reduceIte, FramesTailWF, beq_self_eq_true, List.length_nil]
    exact ⟨rfl, by decide⟩
  · simp only [List.nil_append, List.flatMap_nil, StackMatches]
  · simp only [List.nil_append, List.flatMap_nil, List.length_nil, Nat.add_zero]
    have := n.s.toNat_lt; omega

theorem stackInv_boot : StackInv smbBootState :=
  stackInv_of_reset_entry smbBootState smb_boot_prg smb_boot_ram_size
    smbBootState_frozen_and_flags.1 nmiDelayInv_boot smb_boot_pc_value

theorem stackInv_pc_mem_cfgNodes (n : Nes) (h : StackInv n) :
    n.pc ∈ cfgNodes.toList := by
  rcases h.2.2.2.2.2 with ⟨k, d, curTemps, fs, hwf, _⟩
  exact shapeAt_mem_cfgNodes hwf.1

theorem stackInv_pc_rom (n : Nes) (h : StackInv n) : n.pc ≥ 0x8000 :=
  cfg_nodes_rom n.pc (stackInv_pc_mem_cfgNodes n h)

theorem stackInv_pc_end_lt (n : Nes) (h : StackInv n) :
    n.pc.toNat + (modeLength (staticMode n.pc)).toNat < 0x10000 := by
  rcases h.2.2.2.2.2 with ⟨k, d, curTemps, fs, hwf, _⟩
  exact (shapeAt_nodeStaticOk hwf.1 hwf.2.1).2.1

theorem stackInv_raw_official (n : Nes) (h : StackInv n) :
    OfficialMn opTable[(rawRead n n.pc).2.toNat]!.1 = true := by
  rcases h.2.2.2.2.2 with ⟨k, d, curTemps, fs, hwf, _⟩
  have hrom := shapeAt_rom hwf.1 hwf.2.1
  have hlt : ¬ (n.pc < 0x8000) := UInt16.not_lt.mpr hrom
  have hval : (rawRead n n.pc).2 = romByteAt n.pc := by
    rw [rawRead_rom n n.pc hrom, h.1, ← cfgPrg_eq_smbPrg]
    change cfgPrg.get! (n.pc - 0x8000).toNat = if n.pc < 0x8000 then 0 else cfgPrg.get! (n.pc - 0x8000).toNat
    simp only [hlt, ↓reduceIte]
  rw [hval]
  exact shapeAt_official hwf.1 hwf.2.1

theorem stackInv_official (n : Nes) (h : StackInv n) :
    OfficialMn opTable[(fetch.run n).1.toNat]!.1 = true := by
  rcases h.2.2.2.2.2 with ⟨k, d, curTemps, fs, hwf, _⟩
  have hrom := shapeAt_rom hwf.1 hwf.2.1
  rw [fetch_eq_romByteAt n hrom h.1]
  exact shapeAt_official hwf.1 hwf.2.1

private theorem cpuTick_nmi_branch (n : Nes) (hfz : n.frozen = false) :
    let opc := (fetch.run n).1
    let (mn, md) := opTable[opc.toNat]!
    let s2 := ((do let _ ← fetch; addr md; exec mn).run n).2
    (cpuTick.run n).2 = if s2.nmiDelay then (interrupt.run s2).2 else s2 := by
  have hs : (StateT.run (exec opTable[(fetch.run n).1.toNat]!.1)
      (StateT.run (addr opTable[(fetch.run n).1.toNat]!.2) (fetch.run n).2).2).2 =
      ((do let _ ← fetch
           addr opTable[(fetch.run n).1.toNat]!.2
           exec opTable[(fetch.run n).1.toNat]!.1).run n).2 := by
    rw [StateT.run_bind, bindId, StateT.run_bind, bindId]
  unfold cpuTick
  rw [StateT.run_bind, StateT.run_get, bindId]
  simp only [pureId, hfz, Bool.false_eq_true, ↓reduceIte]
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_bind, bindId,
      StateT.run_bind, bindId, StateT.run_get]
  simp only [pureId, StateT.run_bind, bindId]
  by_cases hc : (StateT.run (exec opTable[(fetch.run n).1.toNat]!.1)
      (StateT.run (addr opTable[(fetch.run n).1.toNat]!.2) (fetch.run n).2).2).2.nmiDelay = true
  · have hc' : (((do
        let _ ← fetch; addr opTable[(fetch.run n).1.toNat]!.2
        exec opTable[(fetch.run n).1.toNat]!.1).run n).2).nmiDelay = true := by rw [← hs]; exact hc
    simp only [hc', ↓reduceIte, hs]
  · have hc' : (((do
        let _ ← fetch; addr opTable[(fetch.run n).1.toNat]!.2
        exec opTable[(fetch.run n).1.toNat]!.1).run n).2).nmiDelay = false := by
      rw [← hs]
      cases hnd : (StateT.run (exec opTable[(fetch.run n).1.toNat]!.1)
        (StateT.run (addr opTable[(fetch.run n).1.toNat]!.2) (fetch.run n).2).2).2.nmiDelay with
      | false => rfl
      | true => exact (hc hnd).elim
    simp only [hc', Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pureId, hs]

private def jeMnCheck : Bool :=
  (List.range 19).all (fun i =>
    let pc := 0x8E04 + i.toUInt16
    staticMn pc != .RTS && staticMn pc != .RTI)

private theorem jeMnCheck_true : jeMnCheck = true := by native_decide

private theorem inJumpEngine_mn_ne (pc : UInt16) (h : inJumpEngine pc = true) :
    staticMn pc ≠ .RTS ∧ staticMn pc ≠ .RTI := by
  simp only [inJumpEngine, Bool.and_eq_true, decide_eq_true_eq] at h
  have hsub : (pc - 0x8E04).toNat = pc.toNat - 0x8E04 := UInt16.toNat_sub_of_le pc 0x8E04 h.1
  have hlt : (pc - 0x8E04).toNat < 19 := by
    have h2 : pc.toNat ≤ 0x8E16 := h.2; omega
  have heq : pc = 0x8E04 + (pc - 0x8E04).toNat.toUInt16 := by
    apply UInt16.toNat.inj
    have h1 : 0x8E04 ≤ pc.toNat := h.1; have h2 : pc.toNat ≤ 0x8E16 := h.2
    have htr : ((pc - 0x8E04).toNat.toUInt16).toNat = pc.toNat - 0x8E04 := by
      rw [UInt16.toNat_ofNat', hsub]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt16.toNat_add, htr]
    change pc.toNat = (0x8E04 + (pc.toNat - 0x8E04)) % 65536; omega
  rw [heq]
  have hi := List.all_eq_true.mp jeMnCheck_true (pc - 0x8E04).toNat (List.mem_range.mpr hlt)
  dsimp only [jeMnCheck] at hi
  rcases Bool.and_eq_true_iff.mp hi with ⟨h1, h2⟩
  have hne1 : staticMn (0x8E04 + (pc - 0x8E04).toNat.toUInt16) ≠ .RTS := fun hc => by
    rw [hc] at h1; exact absurd h1 (by decide)
  have hne2 : staticMn (0x8E04 + (pc - 0x8E04).toNat.toUInt16) ≠ .RTI := fun hc => by
    rw [hc] at h2; exact absurd h2 (by decide)
  exact ⟨hne1, hne2⟩

private theorem ite_false_eq {α : Type} (c : Bool) (hc : c = false) (t e : α) :
    (if c = true then t else e) = e := by rw [hc]; rfl

private theorem staticMn_8e16 : staticMn 0x8E16 = .JMP := by
  change (opTable[(romByteAt 0x8E16).toNat]!).1 = .JMP
  rw [romByteAt_8e16]; rfl

private theorem nodeShapeOk_rts {pc : UInt16} {k d : UInt8}
    (hnok : nodeShapeOk pc k d = true) (hmn : staticMn pc = .RTS) :
    k = 1 ∧ d = 2 := by
  have h60 : pc ≠ 0x8E16 := fun h => by rw [h, staticMn_8e16] at hmn; cases hmn
  unfold nodeShapeOk at hnok
  rw [ite_false_eq _ (beq_false_of_ne h60)] at hnok
  dsimp only at hnok; rw [hmn] at hnok; dsimp only [branchFlag] at hnok
  rcases Bool.and_eq_true_iff.mp hnok with ⟨h1, h2⟩
  exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩

private theorem nodeShapeOk_rti {pc : UInt16} {k d : UInt8}
    (hnok : nodeShapeOk pc k d = true) (hmn : staticMn pc = .RTI) :
    (k = 2 ∨ k = 3) ∧ d = 2 := by
  have h60 : pc ≠ 0x8E16 := fun h => by rw [h, staticMn_8e16] at hmn; cases hmn
  unfold nodeShapeOk at hnok
  rw [ite_false_eq _ (beq_false_of_ne h60)] at hnok
  dsimp only at hnok; rw [hmn] at hnok; dsimp only [branchFlag] at hnok
  rcases Bool.and_eq_true_iff.mp hnok with ⟨h1, h2⟩
  rcases Bool.or_eq_true_iff.mp h1 with h2' | h3'
  · exact ⟨Or.inl (beq_iff_eq.mp h2'), beq_iff_eq.mp h2⟩
  · exact ⟨Or.inr (beq_iff_eq.mp h3'), beq_iff_eq.mp h2⟩

private theorem rts_target_mem_cfgNodes (n : Nes) (h : StackInv n)
    (hmn : staticMn n.pc = .RTS) :
    ramWord n.ram (stackAddr (n.s + 1)) (stackAddr (n.s + 2)) + 1 ∈ cfgNodes.toList := by
  rcases h with ⟨hprg, _, _, _, _, k, d, curTemps, fs, hwf, hsm, hlen⟩
  have hkd := nodeShapeOk_rts (shapeAt_nodeShapeOk hwf.1) hmn
  have hnje : inJumpEngine n.pc = false := by
    cases hc : inJumpEngine n.pc
    · rfl
    · exact False.elim ((inJumpEngine_mn_ne n.pc hc).1 hmn)
  rw [FramesWF] at hwf
  simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hwf
  rcases hkd with ⟨rfl, rfl⟩
  cases fs with
  | nil => exact False.elim hwf.2.2
  | cons f rest =>
    cases f with
    | disp _ _ _ _ => exact False.elim hwf.2.2
    | nmi _ _ _ _ _ => exact False.elim hwf.2.2
    | call ret ck cd cts =>
      rcases hwf.2.2 with ⟨hl, _, hret, _, _, _, _⟩
      change curTemps.length + 2 = 2 at hl
      have hnil : curTemps = [] := List.length_eq_zero_iff.mp (by omega)
      subst hnil
      simp only [List.nil_append, List.flatMap_cons, Frame.bytes] at hsm hlen
      have hpop := ramWord_of_stackMatches_rts
        (by rw [List.append_assoc] at hlen; exact hlen)
        (by rw [List.append_assoc] at hsm; exact hsm)
      rw [hpop.1]
      exact shapeAt_mem_cfgNodes hret

private theorem rti_target_mem_cfgNodes (n : Nes) (h : StackInv n)
    (hmn : staticMn n.pc = .RTI) :
    ramWord n.ram (stackAddr (n.s + 2)) (stackAddr (n.s + 3)) ∈ cfgNodes.toList := by
  rcases h with ⟨hprg, _, _, _, _, k, d, curTemps, fs, hwf, hsm, hlen⟩
  have hkd := nodeShapeOk_rti (shapeAt_nodeShapeOk hwf.1) hmn
  rcases hkd with ⟨hk23, rfl⟩
  have hk2 : k = 2 := by
    have hle := hwf.2.1
    rcases hk23 with rfl | rfl
    · rfl
    · cases (by decide : ¬ ((3 : UInt8) ≤ 2)) hle
  subst hk2
  have hnje : inJumpEngine n.pc = false := by
    cases hc : inJumpEngine n.pc
    · rfl
    · exact False.elim ((inJumpEngine_mn_ne n.pc hc).2 hmn)
  rw [FramesWF] at hwf
  simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hwf
  cases fs with
  | nil => exact False.elim hwf.2.2
  | cons f rest =>
    cases f with
    | call _ _ _ _ => exact False.elim hwf.2.2
    | disp _ _ _ _ => exact False.elim hwf.2.2
    | nmi p ret pk pd pts =>
      rcases hwf.2.2 with ⟨hl, _, hret, _, _, _, _, _⟩
      change curTemps.length + 2 = 2 at hl
      have hnil : curTemps = [] := List.length_eq_zero_iff.mp (by omega)
      subst hnil
      simp only [List.nil_append, List.flatMap_cons, Frame.bytes] at hsm hlen
      have hpop := ramWord_of_stackMatches_rti
        (by rw [List.append_assoc] at hlen; exact hlen)
        (by rw [List.append_assoc] at hsm; exact hsm)
      rw [hpop.2.1]
      exact shapeAt_mem_cfgNodes hret

theorem stackInv_hdyn_rts (n : Nes) (h : StackInv n)
    (hop : (opTable[(fetch.run n).1.toNat]!).1 = .RTS)
    (hnmi : (((do let _ ← fetch; addr .imp; exec .RTS).run n).2).nmiDelay = false) :
    (cpuTick.run n).2.pc ∈ cfgNodes.toList := by
  have hmn : staticMn n.pc = .RTS := by
    have hrom := stackInv_pc_rom n h
    rw [fetch_eq_romByteAt n hrom h.1] at hop
    exact hop
  rw [cpuTick_rts_pc n h.2.2.1 hop hnmi]
  exact rts_target_mem_cfgNodes n h hmn

theorem stackInv_hdyn_rti (n : Nes) (h : StackInv n)
    (hop : (opTable[(fetch.run n).1.toNat]!).1 = .RTI)
    (hnmi : (((do let _ ← fetch; addr .imp; exec .RTI).run n).2).nmiDelay = false) :
    (cpuTick.run n).2.pc ∈ cfgNodes.toList := by
  have hmn : staticMn n.pc = .RTI := by
    have hrom := stackInv_pc_rom n h
    rw [fetch_eq_romByteAt n hrom h.1] at hop
    exact hop
  rw [cpuTick_rti_pc n h.2.2.1 hop hnmi]
  exact rti_target_mem_cfgNodes n h hmn

theorem stackInv_hdyn_jumpEngine (n : Nes) (h : StackInv n) (hpc : n.pc = 0x8E16)
    (hnmi : (((do let _ ← fetch; addr .ind; exec .JMP).run n).2).nmiDelay = false) :
    (cpuTick.run n).2.pc ∈ cfgNodes.toList := by
  rcases h with ⟨hprg, _, hfz, _, _, k, d, curTemps, fs, hwf, _⟩
  rw [cpuTick_jumpEngine_pc n hprg hpc hfz hnmi]
  have hje : inJumpEngine n.pc = true := by rw [hpc]; decide
  rw [FramesWF] at hwf
  simp only [hje, ↓reduceIte] at hwf
  rcases hwf.2.2 with ⟨_, _, site, len, idx, rem, rest, _, hsite, hidx, _, hpcinv⟩
  rcases hpcinv with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | ⟨_, _, h6, h7⟩
  all_goals try exact False.elim (by rw [hpc] at h0; cases h0.1)
  all_goals try exact False.elim (by rw [hpc] at h1; cases h1.1)
  all_goals try exact False.elim (by rw [hpc] at h2; cases h2.1)
  all_goals try exact False.elim (by rw [hpc] at h3; cases h3.1)
  all_goals try exact False.elim (by rw [hpc] at h4; cases h4.1)
  all_goals try exact False.elim (by rw [hpc] at h5; cases h5.1)
  all_goals try exact False.elim (by rw [hpc] at h6; cases h6.1)
  all_goals try exact False.elim (by rw [hpc] at h7; cases h7.1)
  all_goals try exact False.elim (by rw [hpc] at h8; cases h8.1)
  all_goals try exact False.elim (by rw [hpc] at h9; cases h9.1)
  all_goals try exact False.elim (by rw [hpc] at h10; cases h10.1)
  all_goals try exact False.elim (by rw [hpc] at h11; cases h11.1)
  have hw : ramWord n.ram 0x0006 0x0007 = siteTarget site idx := by
    unfold ramWord
    have ha6 : ((0x0006 : UInt16) &&& 0x7FF).toNat = 6 := rfl
    have ha7 : ((0x0007 : UInt16) &&& 0x7FF).toNat = 7 := rfl
    rw [ha6, ha7, h6, h7, u16_of_lo_hi]
  rw [hw]
  exact ((dispatchSites_cert hsite).2.2.2.2.2.2 idx hidx).1

theorem stackInv_hdyn_step (n : Nes) (h : StackInv n) (hu : n.pc ∈ cfgUnresolved.toList) :
    (cpuTick.run n).2.pc ∈ cfgNodes.toList := by
  rcases h.2.2.2.2.2 with ⟨k, d, curTemps, fs, hwf, _⟩
  have hfz : n.frozen = false := h.2.2.1
  have hrom := shapeAt_rom hwf.1 hwf.2.1
  have hf := fetch_eq_romByteAt n hrom h.1
  have hbr := cpuTick_nmi_branch n hfz
  dsimp only at hbr
  rcases shapeAt_unresolved_cases hwf.1 hwf.2.1 hu with hmn | hmn | h8e16
  · have hop : (opTable[(fetch.run n).1.toNat]!).1 = .RTS := by rw [hf]; exact hmn
    have hod : (opTable[(fetch.run n).1.toNat]!).2 = .imp := opTable_rts_mode _ hop
    rw [hop, hod] at hbr
    cases hnmi : (((do let _ ← fetch; addr .imp; exec .RTS).run n).2).nmiDelay
    · exact stackInv_hdyn_rts n h hop hnmi
    · have hi : (cpuTick.run n).2 = (interrupt.run ((do let _ ← fetch; addr .imp; exec .RTS).run n).2).2 := by
        rw [hbr, hnmi]; rfl
      rw [hi]
      exact interrupt_pc_mem_cfgNodes _ (by rw [StateT.run_bind, bindId, StateT.run_bind, bindId, exec_prg, addr_prg, fetch_run_prg, h.1])
  · have hop : (opTable[(fetch.run n).1.toNat]!).1 = .RTI := by rw [hf]; exact hmn
    have hod : (opTable[(fetch.run n).1.toNat]!).2 = .imp := opTable_rti_mode _ hop
    rw [hop, hod] at hbr
    cases hnmi : (((do let _ ← fetch; addr .imp; exec .RTI).run n).2).nmiDelay
    · exact stackInv_hdyn_rti n h hop hnmi
    · have hi : (cpuTick.run n).2 = (interrupt.run ((do let _ ← fetch; addr .imp; exec .RTI).run n).2).2 := by
        rw [hbr, hnmi]; rfl
      rw [hi]
      exact interrupt_pc_mem_cfgNodes _ (by rw [StateT.run_bind, bindId, StateT.run_bind, bindId, exec_prg, addr_prg, fetch_run_prg, h.1])
  · have hop : (opTable[(fetch.run n).1.toNat]!).1 = .JMP := by
      rw [hf, h8e16]; change staticMn 0x8E16 = .JMP
      have : romByteAt 0x8E16 = 0x6C := romByteAt_8e16
      change (opTable[(romByteAt 0x8E16).toNat]!).1 = .JMP; rw [this]; rfl
    have hod : (opTable[(fetch.run n).1.toNat]!).2 = .ind := by
      rw [hf, h8e16]; change staticMode 0x8E16 = .ind
      have : romByteAt 0x8E16 = 0x6C := romByteAt_8e16
      change (opTable[(romByteAt 0x8E16).toNat]!).2 = .ind; rw [this]; rfl
    rw [hop, hod] at hbr
    cases hnmi : (((do let _ ← fetch; addr .ind; exec .JMP).run n).2).nmiDelay
    · exact stackInv_hdyn_jumpEngine n h h8e16 hnmi
    · have hi : (cpuTick.run n).2 = (interrupt.run ((do let _ ← fetch; addr .ind; exec .JMP).run n).2).2 := by
        rw [hbr, hnmi]; rfl
      rw [hi]
      exact interrupt_pc_mem_cfgNodes _ (by rw [StateT.run_bind, bindId, StateT.run_bind, bindId, exec_prg, addr_prg, fetch_run_prg, h.1])

theorem tickReachable_of_stackInv
    (hreach : ∀ n : Nes, Bounds.TickReachable smbRom n → StackInv n) :
    (∀ n : Nes, Bounds.TickReachable smbRom n → n.pc ∈ cfgNodes.toList) ∧
    (∀ n : Nes, Bounds.TickReachable smbRom n → n.ram.size = 0x800 →
      (Bounds.machineRouteKey n).Valid → n.pc ≥ 0x8000) ∧
    (∀ (n : Nes) (opc : UInt8), Bounds.TickDecodeReachable smbRom n opc →
      OfficialMn opTable[opc.toNat]!.1 = true) := by
  have hnodes : ∀ n : Nes, Bounds.TickReachable smbRom n → n.pc ∈ cfgNodes.toList :=
    tickReachable_pc_mem_cfgNodes (fun n hr hu => stackInv_hdyn_step n (hreach n hr) hu)
  refine ⟨hnodes, tickReachable_pc_rom (fun n hr hu => stackInv_hdyn_step n (hreach n hr) hu), ?_⟩
  intro n opc hdec
  induction hdec with
  | frame n hr _ _ => exact stackInv_raw_official n (hreach n hr)
  | fetch _ ih => exact ih
  | addr _ ih => exact ih

/-! ## Part E: Dynamic step obligation `StackStepSide` & `stackInv_cpuTick` -/

def StackStepSide (n : Nes) : Prop :=
  let md := staticMode n.pc
  let mn := staticMn n.pc
  let s1 := ((addr md).run (fetch.run n).2).2
  let s2 := ((exec mn).run s1).2
  (writesMemMn mn = true → mn ≠ .PHA → mn ≠ .PHP → mn ≠ .JSR →
    NotLiveStackAddr n.s s1.ta) ∧
  (∀ len, (n.pc, len) ∈ dispatchSites.toList → n.a.toNat < len) ∧
  ((mn = .PHA ∨ mn = .PHP) → 1 ≤ n.s.toNat) ∧
  (mn = .JSR → 2 ≤ n.s.toNat) ∧
  (s2.nmiDelay = true →
    3 ≤ s2.s.toNat ∧ inJumpEngine s2.pc = false ∧
    (∀ k d ts fs, FramesWF s2 s2.pc k d ts fs → ¬ InNmi k fs)) ∧
  (cpuTick.run n).2.frozen = false

private def PreNmiInv (s2 : Nes) : Prop :=
  s2.prg = smbPrg ∧
  s2.ram.size = 0x800 ∧
  NmiDelayInv s2 ∧
  FlagsHold s2 ∧
  ∃ (k d : UInt8) (curTemps : List UInt8) (fs : List Frame),
    FramesWF s2 s2.pc k d curTemps fs ∧
    StackMatches s2.ram s2.s (curTemps ++ fs.flatMap Frame.bytes) ∧
    s2.s.toNat + (curTemps ++ fs.flatMap Frame.bytes).length ≤ 0xFF

private def SpM {α : Type} (f : M α) : Prop := ∀ n : Nes, (f.run n).2.s = n.s
private theorem SpM.pure {α : Type} (a : α) : SpM (Pure.pure a : M α) := fun _ => rfl
private theorem SpM.get : SpM (MonadState.get : M Nes) := fun _ => rfl
private theorem SpM.bind {α β : Type} {f : M α} {g : α → M β}
    (hf : SpM f) (hg : ∀ a, SpM (g a)) : SpM (f >>= g) := fun n => by
  change ((g (f.run n).1).run (f.run n).2).2.s = n.s; rw [hg, hf]
private theorem SpM.modify {f : Nes → Nes} (hf : ∀ n, (f n).s = n.s) : SpM (modify f) := hf
private theorem SpM.ite {α : Type} {c : Prop} [Decidable c] {f g : M α}
    (hf : SpM f) (hg : SpM g) : SpM (if c then f else g) := by split <;> assumption

private theorem rd_spM (a : UInt16) : SpM (NesMario.rd a) := fun n => rd_run_s n a
private theorem wr_spM (a : UInt16) (v : UInt8) : SpM (NesMario.wr a v) := fun n => rawWrite_s n a v
private theorem fetch_spM : SpM NesMario.fetch := fun n => fetch_run_s n
private theorem setTa_spM (a : UInt16) : SpM (NesMario.setTa a) := SpM.modify fun _ => rfl
private theorem setRm_spM (v : UInt8) : SpM (NesMario.setRm v) := SpM.modify fun _ => rfl
private theorem rdM_spM (a : UInt16) : SpM (NesMario.rdM a) := SpM.bind (rd_spM a) fun v => setRm_spM v
private theorem getTa_spM : SpM NesMario.getTa := SpM.bind SpM.get fun _ => SpM.pure _
private theorem modP_spM (f : UInt8 → UInt8) : SpM (NesMario.modP f) := SpM.modify fun _ => rfl
private theorem flag_spM (f : UInt8) : SpM (NesMario.flag f) := SpM.bind SpM.get fun _ => SpM.pure _
private theorem setA_spM (v : UInt8) : SpM (NesMario.setA v) := SpM.modify fun _ => rfl
private theorem setX_spM (v : UInt8) : SpM (NesMario.setX v) := SpM.modify fun _ => rfl
private theorem setY_spM (v : UInt8) : SpM (NesMario.setY v) := SpM.modify fun _ => rfl
private theorem adc_spM (v : UInt8) : SpM (NesMario.adc v) := SpM.modify fun _ => rfl
private theorem cmp_spM (r v : UInt8) : SpM (NesMario.cmp r v) := modP_spM _
private theorem accOp_spM (f : UInt8 → Bool → UInt8 × Bool) : SpM (NesMario.accOp f) :=
  SpM.bind SpM.get fun _ => SpM.bind (flag_spM _) fun _ => SpM.modify fun _ => rfl
private theorem rmw_spM (f : UInt8 → Bool → UInt8 × Option Bool) : SpM (NesMario.rmw f) :=
  SpM.bind getTa_spM fun _ => SpM.bind SpM.get fun _ =>
    SpM.bind (wr_spM _ _) fun _ => SpM.bind (flag_spM _) fun _ =>
      SpM.bind (modP_spM _) fun _ => SpM.bind (setRm_spM _) fun _ => wr_spM _ _

private theorem addr_spM (md : Mode) : SpM (NesMario.addr md) := by
  have m1 : ∀ i fix, SpM (NesMario.mAbsIdx i fix) := fun i fix =>
    SpM.bind fetch_spM fun _ => SpM.bind fetch_spM fun _ => SpM.bind (rdM_spM _) fun _ =>
      SpM.ite (SpM.bind (setTa_spM _) fun _ => SpM.ite (rdM_spM _) (SpM.pure _)) (setTa_spM _)
  have m2 : SpM NesMario.mIxw :=
    SpM.bind fetch_spM fun _ => SpM.bind (rdM_spM _) fun _ => SpM.bind SpM.get fun _ =>
      SpM.bind (rd_spM _) fun _ => SpM.bind (rd_spM _) fun _ => setTa_spM _
  have m3 : ∀ fix, SpM (NesMario.mIy fix) := fun fix =>
    SpM.bind fetch_spM fun _ => SpM.bind (rd_spM _) fun _ => SpM.bind SpM.get fun _ =>
      SpM.bind (rd_spM _) fun _ => SpM.bind (rdM_spM _) fun _ =>
        SpM.ite (SpM.bind (setTa_spM _) fun _ => SpM.ite (rdM_spM _) (SpM.pure _)) (setTa_spM _)
  have m4 : ∀ i, SpM (NesMario.mZi i) := fun i =>
    SpM.bind fetch_spM fun _ => SpM.bind (rdM_spM _) fun _ => setTa_spM _
  have m0 : SpM NesMario.mAbw :=
    SpM.bind fetch_spM fun _ => SpM.bind fetch_spM fun _ => setTa_spM _
  cases md <;> dsimp only [NesMario.addr]
  case imp | acc => exact SpM.bind SpM.get fun n => rdM_spM n.pc
  case imm => exact SpM.bind fetch_spM fun v => setRm_spM v
  case abw => exact m0
  case abr => exact SpM.bind m0 fun _ => SpM.bind getTa_spM fun _ => rdM_spM _
  case axr | ayr | axw | ayw => exact SpM.bind SpM.get fun _ => m1 _ _
  case axm | aym => exact SpM.bind SpM.get fun _ => SpM.bind (m1 _ _) fun _ => SpM.bind getTa_spM fun _ => rdM_spM _
  case ixw => exact m2
  case ixr => exact SpM.bind m2 fun _ => SpM.bind getTa_spM fun _ => rdM_spM _
  case iyr | iyw => exact m3 _
  case iym => exact SpM.bind (m3 _) fun _ => SpM.bind getTa_spM fun _ => rdM_spM _
  case zpw => exact SpM.bind fetch_spM fun _ => setTa_spM _
  case zpr => exact SpM.bind fetch_spM fun _ => SpM.bind (setTa_spM _) fun _ => SpM.bind getTa_spM fun _ => rdM_spM _
  case zxw | zyw => exact SpM.bind SpM.get fun _ => m4 _
  case zxr | zyr => exact SpM.bind SpM.get fun _ => SpM.bind (m4 _) fun _ => SpM.bind getTa_spM fun _ => rdM_spM _
  case rel => exact SpM.bind fetch_spM fun _ => setTa_spM _
  case ind => exact SpM.bind fetch_spM fun _ => SpM.bind fetch_spM fun _ => SpM.bind (rd_spM _) fun _ => SpM.bind (rd_spM _) fun _ => setTa_spM _

private theorem exec_nonstack_linear_s (mn : Mn) (h : NonStackLinearMn mn = true) :
    SpM (NesMario.exec mn) := by
  cases mn <;> simp only [NonStackLinearMn, OfficialMn, LinearMn, Bool.and_true, Bool.and_false] at h
  all_goals try cases h
  case AAL | LAR | RAL | RAR => exact SpM.bind SpM.get fun _ => accOp_spM _
  case ADC | SBC => exact SpM.bind SpM.get fun _ => adc_spM _
  case AND | ORA | EOR => exact SpM.bind SpM.get fun _ => SpM.bind SpM.get fun _ => setA_spM _
  case ASL | LSR | ROL | ROR | INC | DEC => exact SpM.bind SpM.get fun _ => rmw_spM _
  case BIT => exact SpM.bind SpM.get fun _ => SpM.modify fun _ => rfl
  case CLC | SEC | CLI | SEI | CLD | SED | CLV => exact SpM.bind SpM.get fun _ => modP_spM _
  case CMP | CPX | CPY => exact SpM.bind SpM.get fun _ => SpM.bind SpM.get fun _ => cmp_spM _ _
  case DEX | INX => exact SpM.bind SpM.get fun _ => SpM.bind SpM.get fun _ => setX_spM _
  case DEY | INY => exact SpM.bind SpM.get fun _ => SpM.bind SpM.get fun _ => setY_spM _
  case LDA => exact SpM.bind SpM.get fun r => setA_spM r.rm
  case LDX => exact SpM.bind SpM.get fun r => setX_spM r.rm
  case LDY => exact SpM.bind SpM.get fun r => setY_spM r.rm
  case NOP => exact SpM.bind SpM.get fun _ => SpM.pure ()
  case STA | STX | STY => exact SpM.bind SpM.get fun _ => SpM.bind getTa_spM fun _ => SpM.bind SpM.get fun _ => wr_spM _ _
  case TAX => exact SpM.bind SpM.get fun _ => SpM.bind SpM.get fun _ => setX_spM _
  case TAY => exact SpM.bind SpM.get fun _ => SpM.bind SpM.get fun _ => setY_spM _
  case TXA | TYA => exact SpM.bind SpM.get fun _ => SpM.bind SpM.get fun _ => setA_spM _

private theorem setNZ_and_41 (p v : UInt8) : (setNZ p v &&& 0x41) = p &&& 0x41 := by
  unfold setNZ setFlag
  split <;> split <;> (
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [UInt8.toBitVec_and, UInt8.toBitVec_or, Flag.Z, Flag.N])

private theorem setNZ_and_82 (p v : UInt8) :
    (setNZ p v &&& 0x82) = (if v == 0 then 0x02 else 0) ||| (if v ≥ 0x80 then 0x80 else 0) := by
  have hge : (v &&& 0x80 != 0) = decide (v ≥ 0x80) := by revert v; decide
  unfold setNZ setFlag
  rw [hge]
  by_cases hz : (v == 0) = true <;> by_cases hn : v ≥ 0x80 <;> (
    simp only [hz, hn, Bool.false_eq_true, decide_true, decide_false, ↓reduceIte]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [UInt8.toBitVec_and, UInt8.toBitVec_or, Flag.Z, Flag.N])

private theorem flag_preserve_c3_mod (f : UInt8) (hf : f = Flag.I ∨ f = Flag.D) (b : Bool) (p : UInt8) :
    (setFlag p f b &&& 0xC3) = p &&& 0xC3 := by
  rcases hf with rfl | rfl <;> (
    unfold setFlag; by_cases hb : b = true <;> (
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [UInt8.toBitVec_and, UInt8.toBitVec_or, Flag.I, Flag.D]))

private theorem flagsImplied_sound {a b gm gv p : UInt8}
    (himp : flagsImplied (a, b) (gm, gv) = true) (hp : (p &&& a) = (b &&& a)) :
    (p &&& gm) = (gv &&& gm) := by
  have hb := Bool.and_eq_true_iff.mp himp
  have hgm : (gm &&& ~~~a) = 0 := beq_iff_eq.mp hb.1
  have hgv : ((gv ^^^ b) &&& gm) = 0 := beq_iff_eq.mp hb.2
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hnot : (~~~a).toBitVec.getLsbD i = !(a.toBitVec.getLsbD i) := by
    change (~~~a.toBitVec).getLsbD i = _; simp [hi]
  have h1 : (gm &&& ~~~a).toBitVec.getLsbD i = false := by rw [hgm]; simp
  have h2 : ((gv ^^^ b) &&& gm).toBitVec.getLsbD i = false := by rw [hgv]; simp
  have h3 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) hp
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor] at h1 h2 h3 ⊢
  rw [hnot] at h1
  cases hgm_i : gm.toBitVec.getLsbD i <;> simp [hgm_i] at h1 h2 ⊢
  rw [h1, Bool.and_true] at h3
  rw [h3]; cases hbi : b.toBitVec.getLsbD i <;> cases hgvi : gv.toBitVec.getLsbD i <;> simp_all

private theorem clc_hold {p fm fv : UInt8} (h : p &&& fm = fv &&& fm) :
    setFlag p Flag.C false &&& (fm ||| 0x01) = (fv &&& 0xFE) &&& (fm ||| 0x01) := by
  have hset : setFlag p Flag.C false = p &&& 0xFE := by
    unfold setFlag; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hset]
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h3 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) h
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at h3 ⊢
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all <;> cases hfm : fm.toBitVec.getLsbD _ <;> simp_all

private theorem sec_hold {p fm fv : UInt8} (h : p &&& fm = fv &&& fm) :
    setFlag p Flag.C true &&& (fm ||| 0x01) = (fv ||| 0x01) &&& (fm ||| 0x01) := by
  have hset : setFlag p Flag.C true = p ||| 0x01 := rfl
  rw [hset]
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h3 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) h
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at h3 ⊢
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all <;> cases hfm : fm.toBitVec.getLsbD _ <;> simp_all

private theorem clv_hold {p fm fv : UInt8} (h : p &&& fm = fv &&& fm) :
    setFlag p Flag.V false &&& (fm ||| 0x40) = (fv &&& 0xBF) &&& (fm ||| 0x40) := by
  have hset : setFlag p Flag.V false = p &&& 0xBF := by
    unfold setFlag; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hset]
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h3 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) h
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at h3 ⊢
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all <;> cases hfm : fm.toBitVec.getLsbD _ <;> simp_all

private theorem setNZ_hold_aux (s p v82 fm fv : UInt8)
    (hp : s &&& fm = fv &&& fm) (h41 : p &&& 0x41 = s &&& 0x41) (h82 : p &&& 0x82 = v82)
    (hv41 : v82 &&& 0x41 = 0) (hv82 : v82 &&& 0x82 = v82) :
    p &&& ((fm &&& 0x41) ||| 0x82) = ((fv &&& 0x41) ||| v82) &&& ((fm &&& 0x41) ||| 0x82) := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have ha := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) hp
  have hb := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) h41
  have hc := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) h82
  have hd := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) hv41
  have he := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) hv82
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at ha hb hc hd he ⊢
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all <;> cases hfm : fm.toBitVec.getLsbD _ <;> simp_all

private theorem setNZ_hold {p imm fm fv : UInt8} (h : p &&& fm = fv &&& fm) :
    setNZ p imm &&& ((fm &&& 0x41) ||| 0x82) =
      ((fv &&& 0x41) ||| (if imm == 0 then 0x02 else 0) ||| (if imm ≥ 0x80 then 0x80 else 0)) &&&
        ((fm &&& 0x41) ||| 0x82) := by
  let v82 : UInt8 := (if imm == 0 then 0x02 else 0) ||| (if imm ≥ 0x80 then 0x80 else 0)
  have hv41 : v82 &&& 0x41 = 0 := by
    dsimp [v82]; by_cases hz : (imm == 0) = true <;> by_cases hn : imm ≥ 0x80 <;> simp [hz, hn] <;> decide
  have hv82 : v82 &&& 0x82 = v82 := by
    dsimp [v82]; by_cases hz : (imm == 0) = true <;> by_cases hn : imm ≥ 0x80 <;> simp [hz, hn] <;> decide
  have hassoc : ((fv &&& 0x41) ||| (if imm == 0 then 0x02 else 0) ||| (if imm ≥ 0x80 then 0x80 else 0)) =
      (fv &&& 0x41) ||| v82 := UInt8.or_assoc ..
  rw [hassoc]
  exact setNZ_hold_aux p (setNZ p imm) v82 fm fv h (setNZ_and_41 p imm) (setNZ_and_82 p imm) hv41 hv82

private theorem c3_and_preserve (p m c : UInt8) (hm : m &&& 0xC3 = m) (hc : c &&& 0xC3 = p &&& 0xC3) :
    c &&& m = p &&& m := by
  have : ∀ x : UInt8, x &&& m = (x &&& 0xC3) &&& m := fun x => by
    rw [UInt8.and_assoc, UInt8.and_comm 0xC3 m, hm]
  rw [this c, this p, hc]

private theorem nonstack_flagPreserving_cases (mn : Mn)
    (hlin : NonStackLinearMn mn = true) (hfp : flagPreserving mn = true) :
    mn = .STA ∨ mn = .STX ∨ mn = .STY ∨ mn = .NOP ∨
    mn = .SEI ∨ mn = .CLI ∨ mn = .CLD ∨ mn = .SED := by
  cases mn <;> simp only [NonStackLinearMn, OfficialMn, LinearMn, flagPreserving,
    Bool.and_true, Bool.and_false] at hlin hfp <;> try cases hlin <;> try cases hfp
  case STA => exact Or.inl rfl
  case STX => exact Or.inr (Or.inl rfl)
  case STY => exact Or.inr (Or.inr (Or.inl rfl))
  case NOP => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  case SEI => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  case CLI => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  case CLD => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  case SED => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

private theorem mn_load_cases (mn : Mn) (h : (mn == .LDA || mn == .LDX || mn == .LDY) = true) :
    mn = .LDA ∨ mn = .LDX ∨ mn = .LDY := by
  cases mn <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd h (by decide)

private theorem mn_eq_clc (mn : Mn) (h : (mn == .CLC) = true) : mn = .CLC := by
  cases mn <;> first | rfl | exact absurd h (by decide)

private theorem mn_eq_sec (mn : Mn) (h : (mn == .SEC) = true) : mn = .SEC := by
  cases mn <;> first | rfl | exact absurd h (by decide)

private theorem mn_eq_clv (mn : Mn) (h : (mn == .CLV) = true) : mn = .CLV := by
  cases mn <;> first | rfl | exact absurd h (by decide)

private theorem exec_flags_sound (mn : Mn) (md : Mode) (s1 : Nes) (imm : UInt8)
    (f g : UInt8 × UInt8)
    (hlin : NonStackLinearMn mn = true)
    (hmask : f.1 &&& 0xC3 = f.1)
    (hg : flagsImplied (flagsLinear mn md imm f) g = true)
    (hhold : (s1.p &&& f.1) = (f.2 &&& f.1))
    (himm : ((mn == .LDA || mn == .LDX || mn == .LDY) && md == .imm) = true → s1.rm = imm) :
    (((exec mn).run s1).2.p &&& g.1) = (g.2 &&& g.1) := by
  unfold flagsLinear at hg
  by_cases h1 : flagPreserving mn = true
  · simp only [h1, ↓reduceIte] at hg
    rcases nonstack_flagPreserving_cases mn hlin h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hp : ((exec Mn.STA).run s1).2.p = (rawWrite s1 s1.ta s1.a).p := rfl
      rw [hp, rawWrite_p]; exact flagsImplied_sound hg hhold
    · have hp : ((exec Mn.STX).run s1).2.p = (rawWrite s1 s1.ta s1.x).p := rfl
      rw [hp, rawWrite_p]; exact flagsImplied_sound hg hhold
    · have hp : ((exec Mn.STY).run s1).2.p = (rawWrite s1 s1.ta s1.y).p := rfl
      rw [hp, rawWrite_p]; exact flagsImplied_sound hg hhold
    · have hp : ((exec Mn.NOP).run s1).2.p = s1.p := rfl
      rw [hp]; exact flagsImplied_sound hg hhold
    · have hp : ((exec Mn.SEI).run s1).2.p = setFlag s1.p Flag.I true := rfl
      have hc3 := flag_preserve_c3_mod Flag.I (Or.inl rfl) true s1.p
      rw [hp]; exact flagsImplied_sound hg (by rw [c3_and_preserve _ _ _ hmask hc3]; exact hhold)
    · have hp : ((exec Mn.CLI).run s1).2.p = setFlag s1.p Flag.I false := rfl
      have hc3 := flag_preserve_c3_mod Flag.I (Or.inl rfl) false s1.p
      rw [hp]; exact flagsImplied_sound hg (by rw [c3_and_preserve _ _ _ hmask hc3]; exact hhold)
    · have hp : ((exec Mn.CLD).run s1).2.p = setFlag s1.p Flag.D false := rfl
      have hc3 := flag_preserve_c3_mod Flag.D (Or.inr rfl) false s1.p
      rw [hp]; exact flagsImplied_sound hg (by rw [c3_and_preserve _ _ _ hmask hc3]; exact hhold)
    · have hp : ((exec Mn.SED).run s1).2.p = setFlag s1.p Flag.D true := rfl
      have hc3 := flag_preserve_c3_mod Flag.D (Or.inr rfl) true s1.p
      rw [hp]; exact flagsImplied_sound hg (by rw [c3_and_preserve _ _ _ hmask hc3]; exact hhold)
  · have h1f : flagPreserving mn = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hg
    by_cases h2 : ((mn == .LDA || mn == .LDX || mn == .LDY) && md == .imm) = true
    · simp only [h2, ↓reduceIte] at hg
      have hrm : s1.rm = imm := himm h2
      rcases mn_load_cases mn (Bool.and_eq_true_iff.mp h2).1 with rfl | rfl | rfl
      · have hp : ((exec Mn.LDA).run s1).2.p = setNZ s1.p s1.rm := rfl
        rw [hp, hrm]; exact flagsImplied_sound hg (setNZ_hold hhold)
      · have hp : ((exec Mn.LDX).run s1).2.p = setNZ s1.p s1.rm := rfl
        rw [hp, hrm]; exact flagsImplied_sound hg (setNZ_hold hhold)
      · have hp : ((exec Mn.LDY).run s1).2.p = setNZ s1.p s1.rm := rfl
        rw [hp, hrm]; exact flagsImplied_sound hg (setNZ_hold hhold)
    · have h2f : ((mn == .LDA || mn == .LDX || mn == .LDY) && md == .imm) = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hg
      by_cases h3 : (mn == .CLC) = true
      · simp only [h3, ↓reduceIte] at hg; rw [mn_eq_clc mn h3]
        have hp : ((exec Mn.CLC).run s1).2.p = setFlag s1.p Flag.C false := rfl
        rw [hp]; exact flagsImplied_sound hg (clc_hold hhold)
      · have h3f : (mn == .CLC) = false := Bool.eq_false_iff.mpr h3
        simp only [h3f, Bool.false_eq_true, ↓reduceIte] at hg
        by_cases h4 : (mn == .SEC) = true
        · simp only [h4, ↓reduceIte] at hg; rw [mn_eq_sec mn h4]
          have hp : ((exec Mn.SEC).run s1).2.p = setFlag s1.p Flag.C true := rfl
          rw [hp]; exact flagsImplied_sound hg (sec_hold hhold)
        · have h4f : (mn == .SEC) = false := Bool.eq_false_iff.mpr h4
          simp only [h4f, Bool.false_eq_true, ↓reduceIte] at hg
          by_cases h5 : (mn == .CLV) = true
          · simp only [h5, ↓reduceIte] at hg; rw [mn_eq_clv mn h5]
            have hp : ((exec Mn.CLV).run s1).2.p = setFlag s1.p Flag.V false := rfl
            rw [hp]; exact flagsImplied_sound hg (clv_hold hhold)
          · have h5f : (mn == .CLV) = false := Bool.eq_false_iff.mpr h5
            simp only [h5f, Bool.false_eq_true, ↓reduceIte] at hg
            obtain ⟨p', hp'⟩ : ∃ p', ((exec mn).run s1).2.p = p' := ⟨_, rfl⟩
            rw [hp']
            exact flagsImplied_sound hg (by rw [UInt8.and_zero, UInt8.and_zero])

private theorem branchCond_eq_bit (mn : Mn) (hbr : BranchMn mn = true) :
    ∃ bit cond, branchFlag mn = some (bit, cond) ∧
      (bit = 0x01 ∨ bit = 0x02 ∨ bit = 0x40 ∨ bit = 0x80) ∧
      ∀ p : UInt8, BranchCond mn p = ((p &&& bit != 0) == cond) := by
  cases mn <;> simp only [BranchMn] at hbr <;> try cases hbr
  case BCC => exact ⟨0x01, false, rfl, Or.inl rfl, by decide⟩
  case BCS => exact ⟨0x01, true, rfl, Or.inl rfl, by decide⟩
  case BEQ => exact ⟨0x02, true, rfl, Or.inr (Or.inl rfl), by decide⟩
  case BMI => exact ⟨0x80, true, rfl, Or.inr (Or.inr (Or.inr rfl)), by decide⟩
  case BNE => exact ⟨0x02, false, rfl, Or.inr (Or.inl rfl), by decide⟩
  case BPL => exact ⟨0x80, false, rfl, Or.inr (Or.inr (Or.inr rfl)), by decide⟩
  case BVC => exact ⟨0x40, false, rfl, Or.inr (Or.inr (Or.inl rfl)), by decide⟩
  case BVS => exact ⟨0x40, true, rfl, Or.inr (Or.inr (Or.inl rfl)), by decide⟩

private theorem flagsEdge_hold (p fm fv bit : UInt8) (val : Bool)
    (hhold : p &&& fm = fv &&& fm) (hbit : (p &&& bit != 0) = val)
    (hb : bit = 0x01 ∨ bit = 0x02 ∨ bit = 0x40 ∨ bit = 0x80) :
    p &&& (flagsEdge bit val (fm, fv)).1 = (flagsEdge bit val (fm, fv)).2 &&& (flagsEdge bit val (fm, fv)).1 := by
  unfold flagsEdge
  have hsingle : p &&& bit = (if val then bit else 0) := by
    rcases hb with rfl | rfl | rfl | rfl <;> cases val
    · exact (by decide : ∀ x : UInt8, (x &&& 0x01 != 0) = false → x &&& 0x01 = 0) p hbit
    · exact (by decide : ∀ x : UInt8, (x &&& 0x01 != 0) = true → x &&& 0x01 = 0x01) p hbit
    · exact (by decide : ∀ x : UInt8, (x &&& 0x02 != 0) = false → x &&& 0x02 = 0) p hbit
    · exact (by decide : ∀ x : UInt8, (x &&& 0x02 != 0) = true → x &&& 0x02 = 0x02) p hbit
    · exact (by decide : ∀ x : UInt8, (x &&& 0x40 != 0) = false → x &&& 0x40 = 0) p hbit
    · exact (by decide : ∀ x : UInt8, (x &&& 0x40 != 0) = true → x &&& 0x40 = 0x40) p hbit
    · exact (by decide : ∀ x : UInt8, (x &&& 0x80 != 0) = false → x &&& 0x80 = 0) p hbit
    · exact (by decide : ∀ x : UInt8, (x &&& 0x80 != 0) = true → x &&& 0x80 = 0x80) p hbit
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) hhold
  have h2 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) hsingle
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at h1 h2 ⊢
  have hnot : (~~~bit).toBitVec.getLsbD i = !(bit.toBitVec.getLsbD i) := by
    change (~~~bit.toBitVec).getLsbD i = _; simp [hi]
  rw [hnot]
  cases hbi : bit.toBitVec.getLsbD i <;> by_cases hval : val = true <;>
    simp_all [BitVec.getLsbD_zero] <;> cases hfm : fm.toBitVec.getLsbD i <;> simp_all

private theorem bit_agree_of_mask {p fm fv bit : UInt8}
    (hhold : p &&& fm = fv &&& fm) (hm : (fm &&& bit != 0) = true)
    (hb : bit = 0x01 ∨ bit = 0x02 ∨ bit = 0x40 ∨ bit = 0x80) :
    (p &&& bit != 0) = (fv &&& bit != 0) := by
  have hi : ∃ i < 8, bit.toBitVec.getLsbD i = true ∧ fm.toBitVec.getLsbD i = true := by
    have hne : fm &&& bit ≠ 0 := bne_iff_ne.mp hm
    rcases hb with rfl | rfl | rfl | rfl
    · refine ⟨0, by decide, by decide, ?_⟩
      have : fm &&& (0x01 : UInt8) = 0x01 :=
        (by decide : ∀ x : UInt8, x &&& 0x01 ≠ 0 → x &&& 0x01 = 0x01) fm hne
      have hb0 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 0) this
      simpa [UInt8.toBitVec_and, BitVec.getLsbD_and] using hb0
    · refine ⟨1, by decide, by decide, ?_⟩
      have : fm &&& (0x02 : UInt8) = 0x02 :=
        (by decide : ∀ x : UInt8, x &&& 0x02 ≠ 0 → x &&& 0x02 = 0x02) fm hne
      have hb1 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 1) this
      simpa [UInt8.toBitVec_and, BitVec.getLsbD_and] using hb1
    · refine ⟨6, by decide, by decide, ?_⟩
      have : fm &&& (0x40 : UInt8) = 0x40 :=
        (by decide : ∀ x : UInt8, x &&& 0x40 ≠ 0 → x &&& 0x40 = 0x40) fm hne
      have hb6 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 6) this
      simpa [UInt8.toBitVec_and, BitVec.getLsbD_and] using hb6
    · refine ⟨7, by decide, by decide, ?_⟩
      have : fm &&& (0x80 : UInt8) = 0x80 :=
        (by decide : ∀ x : UInt8, x &&& 0x80 ≠ 0 → x &&& 0x80 = 0x80) fm hne
      have hb7 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 7) this
      simpa [UInt8.toBitVec_and, BitVec.getLsbD_and] using hb7
  rcases hi with ⟨i, hi8, hbit_t, hfm_t⟩
  have h1 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) hhold
  simp only [UInt8.toBitVec_and, BitVec.getLsbD_and, hfm_t, Bool.and_true] at h1
  rcases hb with rfl | rfl | rfl | rfl
  · have : i = 0 := by
      have : ∀ j < 8, ((0x01 : UInt8).toBitVec.getLsbD j = true) → j = 0 := by decide
      exact this i hi8 hbit_t
    subst this
    have hp0 : ∀ x : UInt8, (x &&& 0x01 != 0) = x.toBitVec.getLsbD 0 := by decide
    rw [hp0 p, hp0 fv, h1]
  · have : i = 1 := by
      have : ∀ j < 8, ((0x02 : UInt8).toBitVec.getLsbD j = true) → j = 1 := by decide
      exact this i hi8 hbit_t
    subst this
    have hp1 : ∀ x : UInt8, (x &&& 0x02 != 0) = x.toBitVec.getLsbD 1 := by decide
    rw [hp1 p, hp1 fv, h1]
  · have : i = 6 := by
      have : ∀ j < 8, ((0x40 : UInt8).toBitVec.getLsbD j = true) → j = 6 := by decide
      exact this i hi8 hbit_t
    subst this
    have hp6 : ∀ x : UInt8, (x &&& 0x40 != 0) = x.toBitVec.getLsbD 6 := by decide
    rw [hp6 p, hp6 fv, h1]
  · have : i = 7 := by
      have : ∀ j < 8, ((0x80 : UInt8).toBitVec.getLsbD j = true) → j = 7 := by decide
      exact this i hi8 hbit_t
    subst this
    have hp7 : ∀ x : UInt8, (x &&& 0x80 != 0) = x.toBitVec.getLsbD 7 := by decide
    rw [hp7 p, hp7 fv, h1]

-- Push / Pull / JSR / RTS / RTI / Interrupt state helpers
private def withTa (s : Nes) (a : UInt16) : Nes := { s with ta := a }
private def withRm (s : Nes) (v : UInt8) : Nes := { s with rm := v }
private def withA  (s : Nes) (a p : UInt8) : Nes := { s with a := a, p := p }
private def withY  (s : Nes) (y p : UInt8) : Nes := { s with y := y, p := p }

private theorem je_exec_aal (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc = 0x8E04) :
    let s2 := ((do let _ ← fetch; addr .acc; exec .AAL).run n).2
    s2.pc = 0x8E05 ∧ s2.a = n.a <<< 1 ∧ s2.s = n.s ∧ s2.ram = n.ram ∧ s2.prg = smbPrg := by
  have ha_a : ((addr Mode.acc).run (fetch.run n).2).2.a = n.a := by simp
  have ha_s : ((addr Mode.acc).run (fetch.run n).2).2.s = n.s := by rw [addr_spM .acc, fetch_run_s]
  have ha_pc : ((addr Mode.acc).run (fetch.run n).2).2.pc = 0x8E05 := by
    have := addr_pcM .acc (fetch.run n).2; simpa [modePcDelta, fetch_run_pc, hpc] using this
  have ha_ram : ((addr Mode.acc).run (fetch.run n).2).2.ram = n.ram := by simp
  have ha_prg : ((addr Mode.acc).run (fetch.run n).2).2.prg = smbPrg := by
    rw [addr_prg, fetch_run_prg, hprg]
  have hex : ∀ s : Nes, ((exec Mn.AAL).run s).2 =
      withA s (s.a <<< 1) (setNZ (setFlag s.p Flag.C (s.a &&& 0x80 != 0)) (s.a <<< 1)) := fun _ => rfl
  simp only [StateT.run_bind, bindId, hex, withA]
  exact ⟨ha_pc, by rw [ha_a], ha_s, ha_ram, ha_prg⟩

private theorem je_exec_tay (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc = 0x8E05) :
    let s2 := ((do let _ ← fetch; addr .imp; exec .TAY).run n).2
    s2.pc = 0x8E06 ∧ s2.y = n.a ∧ s2.s = n.s ∧ s2.ram = n.ram ∧ s2.prg = smbPrg := by
  have ha_pc : ((addr Mode.imp).run (fetch.run n).2).2.pc = 0x8E06 := by
    have := addr_pcM .imp (fetch.run n).2; simpa [modePcDelta, fetch_run_pc, hpc] using this
  have ha_a : ((addr Mode.imp).run (fetch.run n).2).2.a = n.a := by simp
  have ha_s : ((addr Mode.imp).run (fetch.run n).2).2.s = n.s := by rw [addr_spM .imp, fetch_run_s]
  have ha_ram : ((addr Mode.imp).run (fetch.run n).2).2.ram = n.ram := by simp
  have ha_prg : ((addr Mode.imp).run (fetch.run n).2).2.prg = smbPrg := by
    rw [addr_prg, fetch_run_prg, hprg]
  have hex : ∀ s : Nes, ((exec Mn.TAY).run s).2 = withY s s.a (setNZ s.p s.a) := fun _ => rfl
  simp only [StateT.run_bind, bindId, hex, withY]
  exact ⟨ha_pc, by rw [ha_a], ha_s, ha_ram, ha_prg⟩

private theorem je_exec_iny (n : Nes) (hprg : n.prg = smbPrg) :
    let s2 := ((do let _ ← fetch; addr .imp; exec .INY).run n).2
    s2.pc = n.pc + 1 ∧ s2.y = n.y + 1 ∧ s2.s = n.s ∧ s2.ram = n.ram ∧ s2.prg = smbPrg := by
  have ha_pc : ((addr Mode.imp).run (fetch.run n).2).2.pc = n.pc + 1 := by
    have := addr_pcM .imp (fetch.run n).2; simpa [modePcDelta, fetch_run_pc] using this
  have ha_y : ((addr Mode.imp).run (fetch.run n).2).2.y = n.y := by simp
  have ha_s : ((addr Mode.imp).run (fetch.run n).2).2.s = n.s := by rw [addr_spM .imp, fetch_run_s]
  have ha_ram : ((addr Mode.imp).run (fetch.run n).2).2.ram = n.ram := by simp
  have ha_prg : ((addr Mode.imp).run (fetch.run n).2).2.prg = smbPrg := by
    rw [addr_prg, fetch_run_prg, hprg]
  have hex : ∀ s : Nes, ((exec Mn.INY).run s).2 = withY s (s.y + 1) (setNZ s.p (s.y + 1)) := fun _ => rfl
  simp only [StateT.run_bind, bindId, hex, withY]
  exact ⟨ha_pc, by rw [ha_y], ha_s, ha_ram, ha_prg⟩

private theorem exec_pla_state (s : Nes) :
    let sp := stackAddr (s.s + 1)
    let v := s.ram.get! (sp &&& 0x7FF).toNat
    ((exec Mn.PLA).run s).2.pc = s.pc ∧
    ((exec Mn.PLA).run s).2.s = s.s + 1 ∧
    ((exec Mn.PLA).run s).2.y = s.y ∧
    ((exec Mn.PLA).run s).2.a = v ∧
    ((exec Mn.PLA).run s).2.ram = s.ram ∧
    ((exec Mn.PLA).run s).2.prg = s.prg := by
  simp only [exec, StateT.run_bind, StateT.run_get, bindId, pureId]
  obtain ⟨m1, hm1⟩ : ∃ m1, (pullS.run s).2 = m1 := ⟨_, rfl⟩
  have h1a : (pullS.run s).1 = stackAddr (s.s + 1) := rfl
  have hm1_s : m1.s = s.s + 1 := by rw [← hm1]; rfl
  have hm1_y : m1.y = s.y := by rw [← hm1]; rfl
  have hm1_pc : m1.pc = s.pc := by rw [← hm1]; rfl
  have hm1_ram : m1.ram = s.ram := by rw [← hm1]; rfl
  have hm1_prg : m1.prg = s.prg := by rw [← hm1]; rfl
  rw [hm1]
  obtain ⟨m2, hm2⟩ : ∃ m2, (rd m1.pc).run m1 = m2 := ⟨_, rfl⟩
  have hm2_2s : m2.2.s = s.s + 1 := by rw [← hm2]; change (busRead m1 m1.pc).1.s = s.s + 1; rw [busRead_s, hm1_s]
  have hm2_2y : m2.2.y = s.y := by rw [← hm2]; change (busRead m1 m1.pc).1.y = s.y; rw [busRead_y, hm1_y]
  have hm2_2pc : m2.2.pc = s.pc := by rw [← hm2]; change (busRead m1 m1.pc).1.pc = s.pc; rw [busRead_pc, hm1_pc]
  have hm2_2ram : m2.2.ram = s.ram := by rw [← hm2]; change (busRead m1 m1.pc).1.ram = s.ram; rw [busRead_ram, hm1_ram]
  have hm2_2prg : m2.2.prg = s.prg := by rw [← hm2]; change (busRead m1 m1.pc).1.prg = s.prg; rw [busRead_prg, hm1_prg]
  rw [hm2]
  have hrd_v : ((rd (stackAddr (s.s + 1))).run m2.2).1 = s.ram.get! (stackAddr (s.s + 1) &&& 0x7FF).toNat := by
    rw [rd_ram_val _ _ (stackAddr_lt_2000 _), hm2_2ram]
  obtain ⟨m3, hm3⟩ : ∃ m3, (rd (stackAddr (s.s + 1))).run m2.2 = m3 := ⟨_, rfl⟩
  have hm3_y : m3.2.y = s.y := by rw [← hm3]; change (busRead m2.2 _).1.y = s.y; rw [busRead_y, hm2_2y]
  have hm3_s : m3.2.s = s.s + 1 := by rw [← hm3]; change (busRead m2.2 _).1.s = s.s + 1; rw [busRead_s, hm2_2s]
  have hm3_pc : m3.2.pc = s.pc := by rw [← hm3]; change (busRead m2.2 _).1.pc = s.pc; rw [busRead_pc, hm2_2pc]
  have hm3_ram : m3.2.ram = s.ram := by rw [← hm3]; change (busRead m2.2 _).1.ram = s.ram; rw [busRead_ram, hm2_2ram]
  have hm3_prg : m3.2.prg = s.prg := by rw [← hm3]; change (busRead m2.2 _).1.prg = s.prg; rw [busRead_prg, hm2_2prg]
  have hm3_v : m3.1 = s.ram.get! (stackAddr (s.s + 1) &&& 0x7FF).toNat := by rw [← hm3, hrd_v]
  rw [h1a, hm3]
  have hex : ∀ m v, ((setA v).run m).2 = withA m v (setNZ m.p v) := fun _ _ => rfl
  simp only [hex, withA]
  exact ⟨hm3_pc, hm3_s, hm3_y, hm3_v, hm3_ram, hm3_prg⟩

private theorem exec_plp_state (s : Nes) :
    ((exec Mn.PLP).run s).2.pc = s.pc ∧
    ((exec Mn.PLP).run s).2.s = s.s + 1 ∧
    ((exec Mn.PLP).run s).2.ram = s.ram ∧
    ((exec Mn.PLP).run s).2.prg = s.prg := by
  simp only [exec, StateT.run_bind, StateT.run_get, bindId, pureId]
  obtain ⟨m1, hm1⟩ : ∃ m1, (pullS.run s).2 = m1 := ⟨_, rfl⟩
  have hm1_s : m1.s = s.s + 1 := by rw [← hm1]; rfl
  have hm1_pc : m1.pc = s.pc := by rw [← hm1]; rfl
  have hm1_ram : m1.ram = s.ram := by rw [← hm1]; rfl
  have hm1_prg : m1.prg = s.prg := by rw [← hm1]; rfl
  rw [hm1]
  obtain ⟨m2, hm2⟩ : ∃ m2, (rd m1.pc).run m1 = m2 := ⟨_, rfl⟩
  have hm2_s : m2.2.s = s.s + 1 := by rw [← hm2]; change (busRead m1 m1.pc).1.s = s.s + 1; rw [busRead_s, hm1_s]
  have hm2_pc : m2.2.pc = s.pc := by rw [← hm2]; change (busRead m1 m1.pc).1.pc = s.pc; rw [busRead_pc, hm1_pc]
  have hm2_ram : m2.2.ram = s.ram := by rw [← hm2]; change (busRead m1 m1.pc).1.ram = s.ram; rw [busRead_ram, hm1_ram]
  have hm2_prg : m2.2.prg = s.prg := by rw [← hm2]; change (busRead m1 m1.pc).1.prg = s.prg; rw [busRead_prg, hm1_prg]
  rw [hm2]
  have hmod : ∀ m f, ((modP f).run m).2 = { m with p := f m.p } := fun _ _ => rfl
  rw [hmod]
  exact ⟨by change (busRead m2.2 _).1.pc = _; rw [busRead_pc, hm2_pc],
    by change (busRead m2.2 _).1.s = _; rw [busRead_s, hm2_s],
    by rw [rd_run_ram, hm2_ram], by rw [rd_prg, hm2_prg]⟩

private theorem smbPrg_get_eq_romByteAt (a : UInt16) (ha : a ≥ 0x8000) :
    smbPrg.get! (a - 0x8000).toNat = romByteAt a := by
  have hlt : ¬ (a < 0x8000) := UInt16.not_lt.mpr ha
  rw [← cfgPrg_eq_smbPrg]
  unfold romByteAt
  simp only [hlt, ↓reduceIte]

private theorem exec_pha_state (s : Nes) :
    ((exec Mn.PHA).run s).2 = rawWrite { s with s := s.s - 1 } (stackAddr s.s) s.a := by
  dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
  rw [StateT.run_bind, StateT.run_get, pureId, bindId, push_run]; rfl

private theorem exec_php_state (s : Nes) :
    ((exec Mn.PHP).run s).2 =
      rawWrite { s with s := s.s - 1 } (stackAddr s.s) (s.p ||| Flag.B ||| Flag.U) := by
  dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
  rw [StateT.run_bind, StateT.run_get, pureId, bindId, push_run]; rfl

private theorem push_ram (n : Nes) (v : UInt8) :
    ((push v).run n).2.ram = n.ram.set! (stackAddr n.s &&& 0x7FF).toNat v := by
  rw [push_run, rawWrite_ram]
  have hlt : (0x100 ||| n.s.toUInt16) < 0x2000 := stackAddr_lt_2000 n.s
  rw [if_pos hlt]; rfl

private theorem exec_jsr_state (s : Nes) :
    ((exec Mn.JSR).run s).2.pc = s.ta ∧
    ((exec Mn.JSR).run s).2.s = s.s - 2 ∧
    ((exec Mn.JSR).run s).2.a = s.a ∧
    ((exec Mn.JSR).run s).2.prg = s.prg ∧
    ((exec Mn.JSR).run s).2.ram =
      ((s.ram.set! (stackAddr s.s &&& 0x7FF).toNat ((s.pc - 1) >>> 8).toUInt8).set!
        (stackAddr (s.s - 1) &&& 0x7FF).toNat (s.pc - 1).toUInt8) := by
  simp only [exec, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId, pureId]
  obtain ⟨m1, hm1⟩ : ∃ m1, (rd s.pc).run s = m1 := ⟨_, rfl⟩
  have hm1_pc : m1.2.pc = s.pc := by rw [← hm1]; change (busRead s s.pc).1.pc = s.pc; rw [busRead_pc]
  have hm1_s : m1.2.s = s.s := by rw [← hm1]; change (busRead s s.pc).1.s = s.s; rw [busRead_s]
  have hm1_a : m1.2.a = s.a := by rw [← hm1]; change (busRead s s.pc).1.a = s.a; rw [busRead_a]
  have hm1_ta : m1.2.ta = s.ta := by rw [← hm1]; change (busRead s s.pc).1.ta = s.ta; rw [busRead_ta]
  have hm1_prg : m1.2.prg = s.prg := by rw [← hm1]; change (busRead s s.pc).1.prg = s.prg; rw [busRead_prg]
  have hm1_ram : m1.2.ram = s.ram := by rw [← hm1]; change (busRead s s.pc).1.ram = s.ram; rw [busRead_ram]
  rw [hm1]
  obtain ⟨m2, hm2⟩ : ∃ m2, (push ((m1.2.pc - 1) >>> 8).toUInt8).run m1.2 = m2 := ⟨_, rfl⟩
  have hm2_s : m2.2.s = s.s - 1 := by
    rw [← hm2, push_run, rawWrite_s]; exact congrArg (· - 1) hm1_s
  have hm2_a : m2.2.a = s.a := by rw [← hm2, push_run, rawWrite_a]; exact hm1_a
  have hm2_ta : m2.2.ta = s.ta := by rw [← hm2, push_run, rawWrite_ta]; exact hm1_ta
  have hm2_prg : m2.2.prg = s.prg := by rw [← hm2, push_run, rawWrite_prg]; exact hm1_prg
  have hm2_ram : m2.2.ram = s.ram.set! (stackAddr s.s &&& 0x7FF).toNat ((s.pc - 1) >>> 8).toUInt8 := by
    rw [← hm2, push_ram, hm1_ram, hm1_s, hm1_pc]
  rw [hm2]
  obtain ⟨m3, hm3⟩ : ∃ m3, (push (m1.2.pc - 1).toUInt8).run m2.2 = m3 := ⟨_, rfl⟩
  rw [hm3]
  refine ⟨by rw [← hm3, push_run, rawWrite_ta]; exact hm2_ta, ?_, ?_, ?_, ?_⟩
  · rw [← hm3, push_run, rawWrite_s]; change m2.2.s - 1 = s.s - 2; rw [hm2_s, u8_sub_1_1]
  · rw [← hm3, push_run, rawWrite_a]; exact hm2_a
  · rw [← hm3, push_run, rawWrite_prg]; exact hm2_prg
  · rw [← hm3, push_ram, hm2_ram, hm2_s, hm1_pc]

private theorem exec_rts_s (s : Nes) : ((exec Mn.RTS).run s).2.s = s.s + 2 := by
  simp only [exec, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId, pureId]
  have h1s : (pullS.run s).2.s = s.s + 1 := rfl
  obtain ⟨m2, hm2⟩ : ∃ m2, (rd (pullS.run s).2.pc).run (pullS.run s).2 = m2 := ⟨_, rfl⟩
  have h2s : m2.2.s = s.s + 1 := by rw [← hm2, rd_run_s, h1s]
  rw [hm2]
  obtain ⟨m3, hm3⟩ : ∃ m3, (rd m2.2.pc).run m2.2 = m3 := ⟨_, rfl⟩
  have h3s : m3.2.s = s.s + 1 := by rw [← hm3, rd_run_s, h2s]
  rw [hm3]
  obtain ⟨m4, hm4⟩ : ∃ m4, (rd (pullS.run s).1).run m3.2 = m4 := ⟨_, rfl⟩
  have h4s : m4.2.s = s.s + 1 := by rw [← hm4, rd_run_s, h3s]
  rw [hm4]
  have h5s : (pullS.run m4.2).2.s = s.s + 2 := by
    change m4.2.s + 1 = _; rw [h4s, UInt8.add_assoc]; rfl
  obtain ⟨m6, hm6⟩ : ∃ m6, (rd (pullS.run m4.2).1).run (pullS.run m4.2).2 = m6 := ⟨_, rfl⟩
  have h6s : m6.2.s = s.s + 2 := by rw [← hm6, rd_run_s, h5s]
  rw [hm6]
  exact h6s

private theorem exec_rti_sp (s : Nes) :
    ((exec Mn.RTI).run s).2.s = s.s + 3 ∧
    ((exec Mn.RTI).run s).2.p = s.ram.get! (stackAddr (s.s + 1) &&& 0x7FF).toNat &&& 0xCF := by
  simp only [exec, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId, pureId]
  obtain ⟨m1, hm1⟩ : ∃ m1, (pullS.run s).2 = m1 := ⟨_, rfl⟩
  have h1a : (pullS.run s).1 = stackAddr (s.s + 1) := rfl
  have hm1_s : m1.s = s.s + 1 := hm1 ▸ (rfl : (pullS.run s).2.s = s.s + 1)
  have hm1_ram : m1.ram = s.ram := hm1 ▸ (rfl : (pullS.run s).2.ram = s.ram)
  rw [hm1]
  obtain ⟨m2, hm2⟩ : ∃ m2, (rd m1.pc).run m1 = m2 := ⟨_, rfl⟩
  have hm2_s : m2.2.s = s.s + 1 := by rw [← hm2]; change (busRead m1 m1.pc).1.s = _; rw [busRead_s, hm1_s]
  have hm2_ram : m2.2.ram = s.ram := by rw [← hm2]; change (busRead m1 m1.pc).1.ram = _; rw [busRead_ram, hm1_ram]
  rw [hm2, h1a]
  have hpv : ((rd (stackAddr (s.s + 1))).run m2.2).1 = s.ram.get! (stackAddr (s.s + 1) &&& 0x7FF).toNat := by
    rw [rd_ram_val _ _ (stackAddr_lt_2000 _), hm2_ram]
  obtain ⟨m3, hm3⟩ : ∃ m3, (rd (stackAddr (s.s + 1))).run m2.2 = m3 := ⟨_, rfl⟩
  have hm3_s : m3.2.s = s.s + 1 := by rw [← hm3]; change (busRead m2.2 _).1.s = _; rw [busRead_s, hm2_s]
  have hm3_v : m3.1 = s.ram.get! (stackAddr (s.s + 1) &&& 0x7FF).toNat := hm3 ▸ hpv
  rw [hm3]
  have hmod : ∀ m f, ((modP f).run m).2 = { m with p := f m.p } := fun _ _ => rfl
  rw [hmod]
  obtain ⟨m4, hm4⟩ : ∃ m4, (pullS.run { m3.2 with p := m3.1 &&& 0xCF }).2 = m4 := ⟨_, rfl⟩
  have hm4_s : m4.s = s.s + 2 := by rw [← hm4]; change m3.2.s + 1 = _; rw [hm3_s, UInt8.add_assoc]; rfl
  have hm4_p : m4.p = s.ram.get! (stackAddr (s.s + 1) &&& 0x7FF).toNat &&& 0xCF := by
    rw [← hm4]; change m3.1 &&& 0xCF = _; rw [hm3_v]
  rw [hm4]
  obtain ⟨m5, hm5⟩ : ∃ m5, (rd (pullS.run { m3.2 with p := m3.1 &&& 0xCF }).1).run m4 = m5 := ⟨_, rfl⟩
  have hm5_s : m5.2.s = s.s + 2 := by rw [← hm5]; change (busRead m4 _).1.s = _; rw [busRead_s, hm4_s]
  have hm5_p : m5.2.p = s.ram.get! (stackAddr (s.s + 1) &&& 0x7FF).toNat &&& 0xCF := by
    rw [← hm5]; change (busRead m4 _).1.p = _; rw [busRead_p, hm4_p]
  rw [hm5]
  obtain ⟨m6, hm6⟩ : ∃ m6, (rd (pullS.run m5.2).1).run (pullS.run m5.2).2 = m6 := ⟨_, rfl⟩
  rw [hm6]
  refine ⟨?_, ?_⟩
  · rw [← hm6]; change (busRead (pullS.run m5.2).2 _).1.s = _; rw [busRead_s]; change m5.2.s + 1 = _; rw [hm5_s, UInt8.add_assoc]; rfl
  · rw [← hm6]; change (busRead (pullS.run m5.2).2 _).1.p = _; rw [busRead_p]; exact hm5_p

private theorem je_sta_zp (n : Nes) (hprg : n.prg = smbPrg) (hrom : n.pc ≥ 0x8000)
    (hrom1 : n.pc + 1 ≥ 0x8000) (h85 : romByteAt n.pc = 0x85)
    (zp : UInt8) (hzp : romByteAt (n.pc + 1) = zp) (hzp_lt : zp.toNat < 0x100) :
    let s2 := ((do let _ ← fetch; addr .zpw; exec .STA).run n).2
    s2.pc = n.pc + 2 ∧ s2.s = n.s ∧ s2.y = n.y ∧ s2.a = n.a ∧
    s2.prg = smbPrg ∧ s2.ram = n.ram.set! zp.toNat n.a := by
  obtain ⟨s1, hs1⟩ : ∃ s1, (fetch.run n).2 = s1 := ⟨_, rfl⟩
  have hf1 : (fetch.run n).1 = 0x85 := by rw [fetch_eq_romByteAt n hrom hprg, h85]
  have h1pc : s1.pc = n.pc + 1 := by rw [← hs1, fetch_run_pc]
  have h1prg : s1.prg = smbPrg := by rw [← hs1, fetch_run_prg, hprg]
  have h1ram : s1.ram = n.ram := by rw [← hs1, fetch_run_ram]
  have h1s : s1.s = n.s := by rw [← hs1, fetch_run_s]
  have h1y : s1.y = n.y := by rw [← hs1, fetch_run_y]
  have h1a : s1.a = n.a := by rw [← hs1, fetch_run_a]
  obtain ⟨s2, hs2⟩ : ∃ s2, (fetch.run s1).2 = s2 := ⟨_, rfl⟩
  have hf2 : (fetch.run s1).1 = zp := by
    rw [fetch_eq_romByteAt s1 (by rw [h1pc]; exact hrom1) h1prg, h1pc, hzp]
  have had : ((addr Mode.zpw).run s1).2 = withTa s2 zp.toUInt16 := by
    have h0 : ((addr Mode.zpw).run s1).2 = withTa (fetch.run s1).2 (fetch.run s1).1.toUInt16 := rfl
    rw [h0, hs2, hf2]
  have h2pc : s2.pc = n.pc + 2 := by rw [← hs2, fetch_run_pc, h1pc, UInt16.add_assoc]; rfl
  have h2prg : s2.prg = smbPrg := by rw [← hs2, fetch_run_prg, h1prg]
  have h2ram : s2.ram = n.ram := by rw [← hs2, fetch_run_ram, h1ram]
  have h2s : s2.s = n.s := by rw [← hs2, fetch_run_s, h1s]
  have h2y : s2.y = n.y := by rw [← hs2, fetch_run_y, h1y]
  have h2a : s2.a = n.a := by rw [← hs2, fetch_run_a, h1a]
  have hex : ((exec Mn.STA).run (withTa s2 zp.toUInt16)).2 = rawWrite (withTa s2 zp.toUInt16) zp.toUInt16 s2.a := rfl
  simp only [StateT.run_bind, bindId, hs1, had, hex]
  have hlt2000 : zp.toUInt16 < 0x2000 := by change zp.toNat < 0x2000; omega
  have hand : (zp.toUInt16 &&& 0x7FF).toNat = zp.toNat := by
    rw [UInt16.toNat_and]; change (zp.toNat &&& 2047) = zp.toNat
    have : zp.toNat < 2048 := by omega
    rw [Nat.and_two_pow_sub_one_eq_mod _ 11, Nat.mod_eq_of_lt this]
  refine ⟨by rw [rawWrite_pc]; exact h2pc, by rw [rawWrite_s]; exact h2s,
    by rw [rawWrite_y]; exact h2y, by rw [rawWrite_a]; exact h2a,
    by rw [rawWrite_prg]; exact h2prg, ?_⟩
  rw [rawWrite_ram]; simp only [hlt2000, ↓reduceIte, hand]
  change s2.ram.set! zp.toNat s2.a = n.ram.set! zp.toNat n.a; rw [h2ram, h2a]

private theorem je_lda_iyr04 (n : Nes) (hprg : n.prg = smbPrg)
    (hrom1 : n.pc + 1 ≥ 0x8000) (h04 : romByteAt (n.pc + 1) = 0x04)
    (lo hi : UInt8) (hram4 : n.ram.get! 4 = lo) (hram5 : n.ram.get! 5 = hi)
    (htgt : ((lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + n.y.toUInt16) ≥ 0x8000) :
    let a := (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + n.y.toUInt16
    let s2 := ((do let _ ← fetch; addr .iyr; exec .LDA).run n).2
    s2.pc = n.pc + 2 ∧ s2.s = n.s ∧ s2.y = n.y ∧ s2.ram = n.ram ∧ s2.prg = smbPrg ∧
    s2.a = romByteAt a := by
  obtain ⟨s1, hs1⟩ : ∃ s1, (fetch.run n).2 = s1 := ⟨_, rfl⟩
  have h1pc : s1.pc = n.pc + 1 := by rw [← hs1, fetch_run_pc]
  have h1prg : s1.prg = smbPrg := by rw [← hs1, fetch_run_prg, hprg]
  have h1ram : s1.ram = n.ram := by rw [← hs1, fetch_run_ram]
  have h1s : s1.s = n.s := by rw [← hs1, fetch_run_s]
  have h1y : s1.y = n.y := by rw [← hs1, fetch_run_y]
  have had_s : ((addr Mode.iyr).run s1).2.s = n.s := by rw [addr_spM .iyr, h1s]
  have had_y : ((addr Mode.iyr).run s1).2.y = n.y := by rw [addr_run_y, h1y]
  have had_ram : ((addr Mode.iyr).run s1).2.ram = n.ram := by rw [addr_run_ram, h1ram]
  have had_prg : ((addr Mode.iyr).run s1).2.prg = smbPrg := by rw [addr_prg, h1prg]
  have had_pc : ((addr Mode.iyr).run s1).2.pc = n.pc + 2 := by
    rw [addr_pcM, h1pc, UInt16.add_assoc]; rfl
  have had_rm : ((addr Mode.iyr).run s1).2.rm = romByteAt ((lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + n.y.toUInt16) := by
    dsimp only [addr, mIy]
    rw [StateT.run_bind, bindId]
    have hp : (fetch.run s1).1 = 0x04 := by rw [fetch_eq_romByteAt s1 (by rw [h1pc]; exact hrom1) h1prg, h1pc, h04]
    obtain ⟨m1, hm1⟩ : ∃ m1, (fetch.run s1).2 = m1 := ⟨_, rfl⟩
    have hm1_ram : m1.ram = n.ram := by rw [← hm1, fetch_run_ram, h1ram]
    have hm1_y : m1.y = n.y := by rw [← hm1, fetch_run_y, h1y]
    have hm1_prg : m1.prg = smbPrg := by rw [← hm1, fetch_run_prg, h1prg]
    rw [hp, hm1, StateT.run_bind, bindId]
    have hlo_v : ((rd (0x04 : UInt8).toUInt16).run m1).1 = lo := by
      change ((rd 4).run m1).1 = lo
      rw [rd_ram_val m1 4 (by decide), hm1_ram]; exact hram4
    obtain ⟨m2, hm2⟩ : ∃ m2, (rd (0x04 : UInt8).toUInt16).run m1 = m2 := ⟨_, rfl⟩
    have hm2_v : m2.1 = lo := hm2 ▸ hlo_v
    have hm2_ram : m2.2.ram = n.ram := by rw [← hm2, rd_run_ram, hm1_ram]
    have hm2_y : m2.2.y = n.y := by rw [← hm2, rd_run_y, hm1_y]
    have hm2_prg : m2.2.prg = smbPrg := by rw [← hm2, rd_prg, hm1_prg]
    rw [hm2, StateT.run_bind, StateT.run_get, bindId, pureId, hm2_v, hm2_y]
    rw [StateT.run_bind, bindId]
    have hhi_v : ((rd ((0x04 : UInt8) + 1).toUInt16).run m2.2).1 = hi := by
      change ((rd 5).run m2.2).1 = hi
      rw [rd_ram_val m2.2 5 (by decide), hm2_ram]; exact hram5
    obtain ⟨m3, hm3⟩ : ∃ m3, (rd ((0x04 : UInt8) + 1).toUInt16).run m2.2 = m3 := ⟨_, rfl⟩
    have hm3_v : m3.1 = hi := hm3 ▸ hhi_v
    have hm3_prg : m3.2.prg = smbPrg := by rw [← hm3, rd_prg, hm2_prg]
    rw [hm3, hm3_v, StateT.run_bind, bindId]
    let tr : UInt16 := lo.toUInt16 + n.y.toUInt16
    let ta : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
    have hmath := iyr_addr_math lo hi n.y
    dsimp only at hmath
    obtain ⟨m4, hm4⟩ : ∃ m4, (rdM ta).run m3.2 = m4 := ⟨_, rfl⟩
    have hm4_rm : m4.2.rm = (busRead m3.2 ta).2 := by rw [← hm4]; rfl
    have hm4_prg : m4.2.prg = smbPrg := by rw [← hm4]; exact (rd_prg ta m3.2).trans hm3_prg
    change ((if tr &&& (0xFF00 : UInt16) != 0 then do setTa (ta + 0x100); if true then rdM (ta + 0x100) else pure ()
                else setTa ta).run ((rdM ta).run m3.2).2).2.rm = _
    rw [hm4]
    have hrd_rm : ∀ m a, ((rdM a).run m).2.rm = (busRead m a).2 := fun _ _ => rfl
    have hsta_rm : ∀ m a, ((setTa a).run m).2.rm = m.rm := fun _ _ => rfl
    have hsta_prg : ∀ m a, ((setTa a).run m).2.prg = m.prg := fun _ _ => rfl
    by_cases hcr : (tr &&& (0xFF00 : UInt16) != 0) = true
    · rw [if_pos hcr, StateT.run_bind, bindId, if_pos rfl, hrd_rm]
      have hcr' : ((lo.toUInt16 + n.y.toUInt16) &&& (0xFF00 : UInt16) != 0) = true := hcr
      simp only [hcr', ↓reduceIte] at hmath
      dsimp only [tr, ta]
      rw [hmath, busRead_rom _ _ htgt, hsta_prg, hm4_prg]
      exact smbPrg_get_eq_romByteAt _ htgt
    · rw [if_neg hcr, hsta_rm, hm4_rm]
      have hcrf : ((lo.toUInt16 + n.y.toUInt16) &&& (0xFF00 : UInt16) != 0) = false := Bool.eq_false_iff.mpr hcr
      simp only [hcrf, Bool.false_eq_true, ↓reduceIte] at hmath
      dsimp only [tr, ta]
      rw [hmath, busRead_rom _ _ htgt, hm3_prg]
      exact smbPrg_get_eq_romByteAt _ htgt
  have hex : ∀ s : Nes, ((exec Mn.LDA).run s).2 = withA s s.rm (setNZ s.p s.rm) := fun _ => rfl
  simp only [StateT.run_bind, bindId, hs1, hex, withA]
  exact ⟨had_pc, had_s, had_y, had_ram, had_prg, by rw [had_rm]⟩

-- 4. Instruction-class transitions to `PreNmiInv s2`
private theorem preNmiInv_je_step (s2 : Nes) (site : UInt16) (len idx rem : Nat)
    (d : UInt8) (rest : List Frame)
    (hprg : s2.prg = smbPrg) (hram : s2.ram.size = 0x800) (hnd : NmiDelayInv s2)
    (hsh : shapeAt s2.pc = some (1, d)) (hfl : flagsAt s2.pc = (0, 0)) (hje : inJumpEngine s2.pc = true)
    (hsite : (site, len) ∈ dispatchSites.toList) (hidx : idx < len)
    (htail : FramesTailWF 1 2 [] rest) (hpcinv : JumpEnginePcInv s2 s2.pc site idx rem)
    (hsm : StackMatches s2.ram s2.s ((Frame.disp site len idx rem :: rest).flatMap Frame.bytes))
    (hlen : s2.s.toNat + ((Frame.disp site len idx rem :: rest).flatMap Frame.bytes).length ≤ 0xFF) :
    PreNmiInv s2 := by
  refine ⟨hprg, hram, hnd, ?_, 1, d, [], Frame.disp site len idx rem :: rest, ?_, hsm, hlen⟩
  · unfold FlagsHold; rw [hfl]; dsimp only; rw [UInt8.and_zero, UInt8.and_zero]
  · unfold FramesWF; refine ⟨hsh, by decide, ?_⟩
    rw [if_pos hje]
    exact ⟨rfl, rfl, site, len, idx, rem, rest, rfl, hsite, hidx, htail, hpcinv⟩

private theorem jumpEngine_preNmi (n : Nes)
    (hprg : n.prg = smbPrg) (hram : n.ram.size = 0x800) (hnd : NmiDelayInv n)
    (hje : inJumpEngine n.pc = true)
    (k d : UInt8) (curTemps : List UInt8) (fs : List Frame)
    (hwf : FramesWF n n.pc k d curTemps fs) (hsm : StackMatches n.ram n.s (curTemps ++ fs.flatMap Frame.bytes))
    (hlen : n.s.toNat + (curTemps ++ fs.flatMap Frame.bytes).length ≤ 0xFF) :
    let p := opTable[(fetch.run n).1.toNat]!
    PreNmiInv ((do let _ ← fetch; addr p.2; exec p.1).run n).2 := by
  have hrom := shapeAt_rom hwf.1 hwf.2.1
  have hnd2 : ∀ md mn, NmiDelayInv ((do let _ ← fetch; addr md; exec mn).run n).2 := fun md mn => by
    rw [StateT.run_bind, bindId, StateT.run_bind, bindId]
    exact exec_nmiDelayInv mn _ (addr_nmiDelayInv md _ (busRead_nmiDelayInv _ _ hnd))
  rw [FramesWF] at hwf
  simp only [hje, ↓reduceIte] at hwf
  rcases hwf.2.2 with ⟨rfl, rfl, site, len, idx, rem, rest, rfl, hsite, hidx, htail, hpcinv⟩
  have hsc := dispatchSites_cert hsite
  have hlen55 : len ≤ 55 := hsc.2.2.1
  have hsite_nw : site.toNat + 3 + 2 * len < 0x10000 := hsc.2.1
  have hsite_rom : 0x8000 ≤ site := hsc.1
  have hf_eq : (fetch.run n).1 = romByteAt n.pc := fetch_eq_romByteAt n hrom hprg
  have h2i : (2 * idx).toUInt16.toNat = 2 * idx := by
    change (2 * idx) % 65536 = 2 * idx; omega
  have htbl_ge : site + 3 + (2 * idx).toUInt16 ≥ 0x8000 := by
    apply UInt16.le_iff_toNat_le.mpr
    simp only [UInt16.toNat_add, h2i]
    have : (0x8000 : UInt16).toNat = 0x8000 := rfl
    have h3 : (3 : UInt16).toNat = 3 := rfl
    have hsite_nat : site.toNat ≥ 0x8000 := hsite_rom
    change ((site.toNat + 3) % 65536 + 2 * idx) % 65536 ≥ 0x8000
    omega
  have htbl1_ge : site + 3 + (2 * idx).toUInt16 + 1 ≥ 0x8000 := by
    apply UInt16.le_iff_toNat_le.mpr
    simp only [UInt16.toNat_add, h2i]
    have : (0x8000 : UInt16).toNat = 0x8000 := rfl
    have hsite_nat : site.toNat ≥ 0x8000 := hsite_rom
    change (((site.toNat + 3) % 65536 + 2 * idx) % 65536 + 1) % 65536 ≥ 0x8000
    omega
  have hadd_2 : ∀ lo hi : Nat, lo = (site + 2).toNat →
      ((site + 2).toUInt8.toUInt16 ||| (((site + 2) >>> 8).toUInt8.toUInt16 <<< 8)) = site + 2 :=
    fun _ _ _ => u16_of_lo_hi (site + 2)
  rcases hpcinv with
    ⟨hpc0, rfl, ha⟩ | ⟨hpc0, rfl, ha⟩ | ⟨hpc0, rfl, hy⟩ | ⟨hpc0, rfl, hy, ha⟩ |
    ⟨hpc0, rfl, hy, hr4⟩ | ⟨hpc0, rfl, hy, hr4, ha⟩ | ⟨hpc0, rfl, hy, hr4, hr5⟩ |
    ⟨hpc0, rfl, hy, hr4, hr5⟩ | ⟨hpc0, rfl, hy, hr4, hr5, ha⟩ |
    ⟨hpc0, rfl, hy, hr4, hr5, hr6⟩ | ⟨hpc0, rfl, hy, hr4, hr5, hr6⟩ |
    ⟨hpc0, rfl, hr6, ha⟩ | ⟨hpc0, rfl, hr6, hr7⟩
  · -- $8E04: asl a -> $8E05
    have hb : romByteAt 0x8E04 = 0x0A := je_cert_bytes 0 (by decide)
    have hop : opTable[(fetch.run n).1.toNat]! = (.AAL, .acc) := by rw [hf_eq, hpc0, hb]; rfl
    have hstep := je_exec_aal n hprg hpc0
    dsimp only at hstep ⊢
    rw [hop]; dsimp only
    obtain ⟨s2, hs2⟩ : ∃ s2, ((do let _ ← fetch; addr Mode.acc; exec Mn.AAL).run n).2 = s2 := ⟨_, rfl⟩
    have hnd_s2 : NmiDelayInv s2 := hs2 ▸ hnd2 .acc .AAL
    rw [hs2] at hstep ⊢
    have ha2 : n.a <<< 1 = UInt8.ofNat (2 * idx) := by
      have : n.a = UInt8.ofNat idx := UInt8.toNat.inj (by rw [ha, UInt8.toNat_ofNat']; omega)
      rw [this]; apply UInt8.toNat.inj
      rw [UInt8.toNat_shiftLeft, UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.shiftLeft_eq]
      change (idx % 256 * 2 ^ ((1 : UInt8).toNat % 8)) % 256 = (2 * idx) % 256
      have h18 : (1 : UInt8).toNat % 8 = 1 := rfl
      rw [h18]; omega
    exact preNmiInv_je_step s2 site len idx 2 2 rest hstep.2.2.2.2
      (by rw [hstep.2.2.2.1]; exact hram) hnd_s2
      (by rw [hstep.1]; exact je_cert_shapes.2.1) (by rw [hstep.1]; exact je_cert_flags (by decide))
      (by rw [hstep.1]; decide) hsite hidx htail
      (by right; left; exact ⟨hstep.1, rfl, by rw [hstep.2.1, ha2]⟩)
      (by rw [hstep.2.2.2.1, hstep.2.2.1]; exact hsm)
      (by rw [hstep.2.2.1]; exact hlen)
  · -- $8E05: tay -> $8E06
    have hb : romByteAt 0x8E05 = 0xA8 := je_cert_bytes 1 (by decide)
    have hop : opTable[(fetch.run n).1.toNat]! = (.TAY, .imp) := by rw [hf_eq, hpc0, hb]; rfl
    have hstep := je_exec_tay n hprg hpc0
    dsimp only at hstep ⊢; rw [hop]; dsimp only
    obtain ⟨s2, hs2⟩ : ∃ s2, ((do let _ ← fetch; addr Mode.imp; exec Mn.TAY).run n).2 = s2 := ⟨_, rfl⟩
    have hnd_s2 : NmiDelayInv s2 := hs2 ▸ hnd2 .imp .TAY
    rw [hs2] at hstep ⊢
    exact preNmiInv_je_step s2 site len idx 2 2 rest hstep.2.2.2.2
      (by rw [hstep.2.2.2.1]; exact hram) hnd_s2
      (by rw [hstep.1]; exact je_cert_shapes.2.2.1) (by rw [hstep.1]; exact je_cert_flags (by decide))
      (by rw [hstep.1]; decide) hsite hidx htail
      (by right; right; left; exact ⟨hstep.1, rfl, by rw [hstep.2.1, ha]⟩)
      (by rw [hstep.2.2.2.1, hstep.2.2.1]; exact hsm)
      (by rw [hstep.2.2.1]; exact hlen)
  · -- $8E06: pla -> $8E07 (pops low byte)
    have hb : romByteAt 0x8E06 = 0x68 := je_cert_bytes 2 (by decide)
    have hop : opTable[(fetch.run n).1.toNat]! = (.PLA, .imp) := by rw [hf_eq, hpc0, hb]; rfl
    dsimp only; rw [hop]; dsimp only
    rw [StateT.run_bind, bindId]
    obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imp).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
    have h1pc : s1.pc = 0x8E07 := by
      rw [← hs1, addr_pcM, fetch_run_pc, hpc0]; rfl
    have h1s : s1.s = n.s := by rw [← hs1, addr_spM .imp, fetch_run_s]
    have h1y : s1.y = n.y := by rw [← hs1, addr_run_y, fetch_run_y]
    have h1ram : s1.ram = n.ram := by rw [← hs1, addr_run_ram, fetch_run_ram]
    have h1prg : s1.prg = smbPrg := by rw [← hs1, addr_prg, fetch_run_prg, hprg]
    have hpla := exec_pla_state s1
    rw [StateT.run_bind, bindId, hs1]
    obtain ⟨s2, hs2⟩ : ∃ s2, ((exec Mn.PLA).run s1).2 = s2 := ⟨_, rfl⟩
    have hnd_s2 : NmiDelayInv s2 := by
      rw [← hs2, ← hs1]; simpa only [StateT.run_bind, bindId] using hnd2 .imp .PLA
    rw [hs2] at hpla ⊢
    simp only [List.nil_append, List.flatMap_cons, Frame.bytes] at hsm hlen
    have hpop := stackMatches_pop1 hlen hsm
    exact preNmiInv_je_step s2 site len idx 1 1 rest
      (by rw [hpla.2.2.2.2.2, h1prg]) (by rw [hpla.2.2.2.2.1, h1ram]; exact hram) hnd_s2
      (by rw [hpla.1, h1pc]; exact je_cert_shapes.2.2.2.1) (by rw [hpla.1, h1pc]; exact je_cert_flags (by decide))
      (by rw [hpla.1, h1pc]; decide) hsite hidx htail
      (by right; right; right; left
          exact ⟨by rw [hpla.1, h1pc], rfl, by rw [hpla.2.2.1, h1y, hy], by rw [hpla.2.2.2.1, h1ram, h1s]; exact hpop.1⟩)
      (by rw [hpla.2.2.2.2.1, hpla.2.1, h1ram, h1s]; exact hpop.2.1)
      (by rw [hpla.2.1, h1s]; exact hpop.2.2)
  · -- $8E07: sta $04 -> $8E09
    have hb : romByteAt 0x8E07 = 0x85 := je_cert_bytes 3 (by decide)
    have h04 : romByteAt 0x8E08 = 0x04 := je_cert_bytes 4 (by decide)
    have hop : opTable[(fetch.run n).1.toNat]! = (.STA, .zpw) := by rw [hf_eq, hpc0, hb]; rfl
    dsimp only; rw [hop]; dsimp only
    have hstep := je_sta_zp n hprg (by rw [hpc0]; decide) (by rw [hpc0]; decide) (by rw [hpc0]; exact hb) 0x04 (by rw [hpc0]; exact h04) (by decide)
    dsimp only at hstep
    obtain ⟨s2, hs2⟩ : ∃ s2, ((do let _ ← fetch; addr Mode.zpw; exec Mn.STA).run n).2 = s2 := ⟨_, rfl⟩
    have hnd_s2 : NmiDelayInv s2 := hs2 ▸ hnd2 .zpw .STA
    rw [hs2] at hstep ⊢
    rw [show (0x04 : UInt8).toNat = 4 from rfl] at hstep
    have h2pc : n.pc + 2 = 0x8E09 := by rw [hpc0]; rfl
    have hram' := stackMatches_set_ne n.ram _ n.s hram hlen 4 (by decide) n.a (by omega) hsm
    refine preNmiInv_je_step s2 site len idx 1 1 rest hstep.2.2.2.2.1
      (by rw [hstep.2.2.2.2.2, ByteArray.size_set!]; exact hram) hnd_s2
      (by rw [hstep.1, h2pc]; exact je_cert_shapes.2.2.2.2.1) (by rw [hstep.1, h2pc]; exact je_cert_flags (by decide))
      (by rw [hstep.1, h2pc]; decide) hsite hidx htail
      (by right; right; right; right; left
          refine ⟨by rw [hstep.1, h2pc], rfl, by rw [hstep.2.2.1, hy], ?_⟩
          rw [hstep.2.2.2.2.2, byteArray_get!_set!_eq _ 4 n.a (by omega), ha])
      (by rw [hstep.2.2.2.2.2, hstep.2.1]; exact hram')
      (by rw [hstep.2.1]; exact hlen)
  · -- $8E09: pla -> $8E0A (pops high byte)
    have hb : romByteAt 0x8E09 = 0x68 := je_cert_bytes 5 (by decide)
    have hop : opTable[(fetch.run n).1.toNat]! = (.PLA, .imp) := by rw [hf_eq, hpc0, hb]; rfl
    dsimp only; rw [hop]; dsimp only
    rw [StateT.run_bind, bindId]
    obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .imp).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
    have h1pc : s1.pc = 0x8E0A := by
      rw [← hs1, addr_pcM, fetch_run_pc, hpc0]; rfl
    have h1s : s1.s = n.s := by rw [← hs1, addr_spM .imp, fetch_run_s]
    have h1y : s1.y = n.y := by rw [← hs1, addr_run_y, fetch_run_y]
    have h1ram : s1.ram = n.ram := by rw [← hs1, addr_run_ram, fetch_run_ram]
    have h1prg : s1.prg = smbPrg := by rw [← hs1, addr_prg, fetch_run_prg, hprg]
    have hpla := exec_pla_state s1
    rw [StateT.run_bind, bindId, hs1]
    obtain ⟨s2, hs2⟩ : ∃ s2, ((exec Mn.PLA).run s1).2 = s2 := ⟨_, rfl⟩
    have hnd_s2 : NmiDelayInv s2 := by
      rw [← hs2, ← hs1]; simpa only [StateT.run_bind, bindId] using hnd2 .imp .PLA
    rw [hs2] at hpla ⊢
    simp only [List.nil_append, List.flatMap_cons, Frame.bytes] at hsm hlen
    have hpop := stackMatches_pop1 hlen hsm
    exact preNmiInv_je_step s2 site len idx 0 0 rest
      (by rw [hpla.2.2.2.2.2, h1prg]) (by rw [hpla.2.2.2.2.1, h1ram]; exact hram) hnd_s2
      (by rw [hpla.1, h1pc]; exact je_cert_shapes.2.2.2.2.2.1) (by rw [hpla.1, h1pc]; exact je_cert_flags (by decide))
      (by rw [hpla.1, h1pc]; decide) hsite hidx htail
      (by right; right; right; right; right; left
          refine ⟨by rw [hpla.1, h1pc], rfl, by rw [hpla.2.2.1, h1y, hy], by rw [hpla.2.2.2.2.1, h1ram]; exact hr4,
            by rw [hpla.2.2.2.1, h1ram, h1s]; exact hpop.1⟩)
      (by rw [hpla.2.2.2.2.1, hpla.2.1, h1ram, h1s]; exact hpop.2.1)
      (by rw [hpla.2.1, h1s]; exact hpop.2.2)
  · -- $8E0A: sta $05 -> $8E0C
    have hb : romByteAt 0x8E0A = 0x85 := je_cert_bytes 6 (by decide)
    have h05 : romByteAt 0x8E0B = 0x05 := je_cert_bytes 7 (by decide)
    have hop : opTable[(fetch.run n).1.toNat]! = (.STA, .zpw) := by rw [hf_eq, hpc0, hb]; rfl
    dsimp only; rw [hop]; dsimp only
    have hstep := je_sta_zp n hprg (by rw [hpc0]; decide) (by rw [hpc0]; decide) (by rw [hpc0]; exact hb) 0x05 (by rw [hpc0]; exact h05) (by decide)
    dsimp only at hstep
    obtain ⟨s2, hs2⟩ : ∃ s2, ((do let _ ← fetch; addr Mode.zpw; exec Mn.STA).run n).2 = s2 := ⟨_, rfl⟩
    have hnd_s2 : NmiDelayInv s2 := hs2 ▸ hnd2 .zpw .STA
    rw [hs2] at hstep ⊢
    rw [show (0x05 : UInt8).toNat = 5 from rfl] at hstep
    have h2pc : n.pc + 2 = 0x8E0C := by rw [hpc0]; rfl
    have hram' := stackMatches_set_ne n.ram _ n.s hram hlen 5 (by decide) n.a (by omega) hsm
    refine preNmiInv_je_step s2 site len idx 0 0 rest hstep.2.2.2.2.1
      (by rw [hstep.2.2.2.2.2, ByteArray.size_set!]; exact hram) hnd_s2
      (by rw [hstep.1, h2pc]; exact je_cert_shapes.2.2.2.2.2.2.1) (by rw [hstep.1, h2pc]; exact je_cert_flags (by decide))
      (by rw [hstep.1, h2pc]; decide) hsite hidx htail
      (by right; right; right; right; right; right; left
          refine ⟨by rw [hstep.1, h2pc], rfl, by rw [hstep.2.2.1, hy], ?_, ?_⟩
          · rw [hstep.2.2.2.2.2, byteArray_get!_set!_ne _ 5 4 n.a (by omega) (by omega) (by decide), hr4]
          · rw [hstep.2.2.2.2.2, byteArray_get!_set!_eq _ 5 n.a (by omega), ha])
      (by rw [hstep.2.2.2.2.2, hstep.2.1]; exact hram')
      (by rw [hstep.2.1]; exact hlen)
  · -- $8E0C: iny -> $8E0D
    have hb : romByteAt 0x8E0C = 0xC8 := je_cert_bytes 8 (by decide)
    have hop : opTable[(fetch.run n).1.toNat]! = (.INY, .imp) := by rw [hf_eq, hpc0, hb]; rfl
    have hstep := je_exec_iny n hprg
    dsimp only at hstep ⊢; rw [hop]; dsimp only
    obtain ⟨s2, hs2⟩ : ∃ s2, ((do let _ ← fetch; addr Mode.imp; exec Mn.INY).run n).2 = s2 := ⟨_, rfl⟩
    have hnd_s2 : NmiDelayInv s2 := hs2 ▸ hnd2 .imp .INY
    rw [hs2] at hstep ⊢
    have h2pc : n.pc + 1 = 0x8E0D := by rw [hpc0]; rfl
    have hy1 : n.y + 1 = UInt8.ofNat (2 * idx + 1) := by
      rw [hy]; apply UInt8.toNat.inj
      rw [UInt8.toNat_add, UInt8.toNat_ofNat', UInt8.toNat_ofNat']
      have h1u : (1 : UInt8).toNat = 1 := rfl
      have h256 : 2 ^ 8 = 256 := rfl
      omega
    exact preNmiInv_je_step s2 site len idx 0 0 rest hstep.2.2.2.2
      (by rw [hstep.2.2.2.1]; exact hram) hnd_s2
      (by rw [hstep.1, h2pc]; exact je_cert_shapes.2.2.2.2.2.2.2.1) (by rw [hstep.1, h2pc]; exact je_cert_flags (by decide))
      (by rw [hstep.1, h2pc]; decide) hsite hidx htail
      (by right; right; right; right; right; right; right; left
          exact ⟨by rw [hstep.1, h2pc], rfl, by rw [hstep.2.1, hy1], by rw [hstep.2.2.2.1, hr4], by rw [hstep.2.2.2.1, hr5]⟩)
      (by rw [hstep.2.2.2.1, hstep.2.2.1]; exact hsm)
      (by rw [hstep.2.2.1]; exact hlen)
  · -- $8E0D: lda ($04),y -> $8E0F
    have hb : romByteAt 0x8E0D = 0xB1 := je_cert_bytes 9 (by decide)
    have h04 : romByteAt 0x8E0E = 0x04 := je_cert_bytes 10 (by decide)
    have hop : opTable[(fetch.run n).1.toNat]! = (.LDA, .iyr) := by rw [hf_eq, hpc0, hb]; rfl
    have haddr_eq : ((site + 2).toUInt8.toUInt16 ||| (((site + 2) >>> 8).toUInt8.toUInt16 <<< 8)) + n.y.toUInt16 =
        site + 3 + (2 * idx).toUInt16 := by
      rw [u16_of_lo_hi (site + 2), hy]
      apply UInt16.toNat.inj
      simp only [UInt16.toNat_add, UInt16.toNat_ofNat', UInt8.toNat_toUInt16, UInt8.toNat_ofNat']
      have h2u : (2 : UInt16).toNat = 2 := rfl
      have h3u : (3 : UInt16).toNat = 3 := rfl
      have h256 : 2 ^ 8 = 256 := rfl
      have h65536 : 2 ^ 16 = 65536 := rfl
      omega
    have hstep := je_lda_iyr04 n hprg (by rw [hpc0]; decide) (by rw [hpc0]; exact h04) _ _ hr4 hr5 (by rw [haddr_eq]; exact htbl_ge)
    dsimp only at hstep ⊢; rw [hop]; dsimp only
    rw [haddr_eq] at hstep
    obtain ⟨s2, hs2⟩ : ∃ s2, ((do let _ ← fetch; addr Mode.iyr; exec Mn.LDA).run n).2 = s2 := ⟨_, rfl⟩
    have hnd_s2 : NmiDelayInv s2 := hs2 ▸ hnd2 .iyr .LDA
    rw [hs2] at hstep ⊢
    have h2pc : n.pc + 2 = 0x8E0F := by rw [hpc0]; rfl
    have htgt_lo : romByteAt (site + 3 + (2 * idx).toUInt16) = (siteTarget site idx).toUInt8 := by
      unfold siteTarget romWordAt
      apply UInt8.toNat.inj
      simp [UInt16.toNat_toUInt8, UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, Nat.shiftLeft_eq]
      try omega
    exact preNmiInv_je_step s2 site len idx 0 0 rest hstep.2.2.2.2.1
      (by rw [hstep.2.2.2.1]; exact hram) hnd_s2
      (by rw [hstep.1, h2pc]; exact je_cert_shapes.2.2.2.2.2.2.2.2.1) (by rw [hstep.1, h2pc]; exact je_cert_flags (by decide))
      (by rw [hstep.1, h2pc]; decide) hsite hidx htail
      (by right; right; right; right; right; right; right; right; left
          exact ⟨by rw [hstep.1, h2pc], rfl, by rw [hstep.2.2.1, hy], by rw [hstep.2.2.2.1, hr4],
            by rw [hstep.2.2.2.1, hr5], by rw [hstep.2.2.2.2.2, htgt_lo]⟩)
      (by rw [hstep.2.2.2.1, hstep.2.1]; exact hsm)
      (by rw [hstep.2.1]; exact hlen)
  · -- $8E0F: sta $06 -> $8E11
    have hb : romByteAt 0x8E0F = 0x85 := je_cert_bytes 11 (by decide)
    have h06 : romByteAt 0x8E10 = 0x06 := je_cert_bytes 12 (by decide)
    have hop : opTable[(fetch.run n).1.toNat]! = (.STA, .zpw) := by rw [hf_eq, hpc0, hb]; rfl
    dsimp only; rw [hop]; dsimp only
    have hstep := je_sta_zp n hprg (by rw [hpc0]; decide) (by rw [hpc0]; decide) (by rw [hpc0]; exact hb) 0x06 (by rw [hpc0]; exact h06) (by decide)
    dsimp only at hstep
    obtain ⟨s2, hs2⟩ : ∃ s2, ((do let _ ← fetch; addr Mode.zpw; exec Mn.STA).run n).2 = s2 := ⟨_, rfl⟩
    have hnd_s2 : NmiDelayInv s2 := hs2 ▸ hnd2 .zpw .STA
    rw [hs2] at hstep ⊢
    rw [show (0x06 : UInt8).toNat = 6 from rfl] at hstep
    have h2pc : n.pc + 2 = 0x8E11 := by rw [hpc0]; rfl
    have hram' := stackMatches_set_ne n.ram _ n.s hram hlen 6 (by decide) n.a (by omega) hsm
    refine preNmiInv_je_step s2 site len idx 0 0 rest hstep.2.2.2.2.1
      (by rw [hstep.2.2.2.2.2, ByteArray.size_set!]; exact hram) hnd_s2
      (by rw [hstep.1, h2pc]; exact je_cert_shapes.2.2.2.2.2.2.2.2.2.1) (by rw [hstep.1, h2pc]; exact je_cert_flags (by decide))
      (by rw [hstep.1, h2pc]; decide) hsite hidx htail
      (by right; right; right; right; right; right; right; right; right; left
          refine ⟨by rw [hstep.1, h2pc], rfl, by rw [hstep.2.2.1, hy], ?_, ?_, ?_⟩
          · rw [hstep.2.2.2.2.2, byteArray_get!_set!_ne _ 6 4 n.a (by omega) (by omega) (by decide), hr4]
          · rw [hstep.2.2.2.2.2, byteArray_get!_set!_ne _ 6 5 n.a (by omega) (by omega) (by decide), hr5]
          · rw [hstep.2.2.2.2.2, byteArray_get!_set!_eq _ 6 n.a (by omega), ha])
      (by rw [hstep.2.2.2.2.2, hstep.2.1]; exact hram')
      (by rw [hstep.2.1]; exact hlen)
  · -- $8E11: iny -> $8E12
    have hb : romByteAt 0x8E11 = 0xC8 := je_cert_bytes 13 (by decide)
    have hop : opTable[(fetch.run n).1.toNat]! = (.INY, .imp) := by rw [hf_eq, hpc0, hb]; rfl
    have hstep := je_exec_iny n hprg
    dsimp only at hstep ⊢; rw [hop]; dsimp only
    obtain ⟨s2, hs2⟩ : ∃ s2, ((do let _ ← fetch; addr Mode.imp; exec Mn.INY).run n).2 = s2 := ⟨_, rfl⟩
    have hnd_s2 : NmiDelayInv s2 := hs2 ▸ hnd2 .imp .INY
    rw [hs2] at hstep ⊢
    have h2pc : n.pc + 1 = 0x8E12 := by rw [hpc0]; rfl
    have hy2 : n.y + 1 = UInt8.ofNat (2 * idx + 2) := by
      rw [hy]; apply UInt8.toNat.inj
      rw [UInt8.toNat_add, UInt8.toNat_ofNat', UInt8.toNat_ofNat']
      have h1u : (1 : UInt8).toNat = 1 := rfl
      have h256 : 2 ^ 8 = 256 := rfl
      omega
    exact preNmiInv_je_step s2 site len idx 0 0 rest hstep.2.2.2.2
      (by rw [hstep.2.2.2.1]; exact hram) hnd_s2
      (by rw [hstep.1, h2pc]; exact je_cert_shapes.2.2.2.2.2.2.2.2.2.2.1) (by rw [hstep.1, h2pc]; exact je_cert_flags (by decide))
      (by rw [hstep.1, h2pc]; decide) hsite hidx htail
      (by right; right; right; right; right; right; right; right; right; right; left
          exact ⟨by rw [hstep.1, h2pc], rfl, by rw [hstep.2.1, hy2], by rw [hstep.2.2.2.1, hr4],
            by rw [hstep.2.2.2.1, hr5], by rw [hstep.2.2.2.1, hr6]⟩)
      (by rw [hstep.2.2.2.1, hstep.2.2.1]; exact hsm)
      (by rw [hstep.2.2.1]; exact hlen)
  · -- $8E12: lda ($04),y -> $8E14
    have hb : romByteAt 0x8E12 = 0xB1 := je_cert_bytes 14 (by decide)
    have h04 : romByteAt 0x8E13 = 0x04 := je_cert_bytes 15 (by decide)
    have hop : opTable[(fetch.run n).1.toNat]! = (.LDA, .iyr) := by rw [hf_eq, hpc0, hb]; rfl
    have haddr_eq : ((site + 2).toUInt8.toUInt16 ||| (((site + 2) >>> 8).toUInt8.toUInt16 <<< 8)) + n.y.toUInt16 =
        site + 3 + (2 * idx).toUInt16 + 1 := by
      rw [u16_of_lo_hi (site + 2), hy]
      apply UInt16.toNat.inj
      simp only [UInt16.toNat_add, UInt16.toNat_ofNat', UInt8.toNat_toUInt16, UInt8.toNat_ofNat']
      have h1u : (1 : UInt16).toNat = 1 := rfl
      have h2u : (2 : UInt16).toNat = 2 := rfl
      have h3u : (3 : UInt16).toNat = 3 := rfl
      have h256 : 2 ^ 8 = 256 := rfl
      have h65536 : 2 ^ 16 = 65536 := rfl
      omega
    have hstep := je_lda_iyr04 n hprg (by rw [hpc0]; decide) (by rw [hpc0]; exact h04) _ _ hr4 hr5 (by rw [haddr_eq]; exact htbl1_ge)
    dsimp only at hstep ⊢; rw [hop]; dsimp only
    rw [haddr_eq] at hstep
    obtain ⟨s2, hs2⟩ : ∃ s2, ((do let _ ← fetch; addr Mode.iyr; exec Mn.LDA).run n).2 = s2 := ⟨_, rfl⟩
    have hnd_s2 : NmiDelayInv s2 := hs2 ▸ hnd2 .iyr .LDA
    rw [hs2] at hstep ⊢
    have h2pc : n.pc + 2 = 0x8E14 := by rw [hpc0]; rfl
    have htgt_hi : romByteAt (site + 3 + (2 * idx).toUInt16 + 1) = (siteTarget site idx >>> 8).toUInt8 := by
      unfold siteTarget romWordAt
      apply UInt8.toNat.inj
      rw [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, u16_lo_hi_toNat]
      have ha1 := (romByteAt (site + 3 + (2 * idx).toUInt16)).toNat_lt
      have ha2 := (romByteAt (site + 3 + (2 * idx).toUInt16 + 1)).toNat_lt
      have h8 : (8 : UInt16).toNat % 16 = 8 := rfl
      rw [h8, Nat.shiftRight_eq_div_pow]
      have h256 : 2 ^ 8 = 256 := rfl
      omega
    exact preNmiInv_je_step s2 site len idx 0 0 rest hstep.2.2.2.2.1
      (by rw [hstep.2.2.2.1]; exact hram) hnd_s2
      (by rw [hstep.1, h2pc]; exact je_cert_shapes.2.2.2.2.2.2.2.2.2.2.2.1) (by rw [hstep.1, h2pc]; exact je_cert_flags (by decide))
      (by rw [hstep.1, h2pc]; decide) hsite hidx htail
      (by right; right; right; right; right; right; right; right; right; right; right; left
          exact ⟨by rw [hstep.1, h2pc], rfl, by rw [hstep.2.2.2.1, hr6], by rw [hstep.2.2.2.2.2, htgt_hi]⟩)
      (by rw [hstep.2.2.2.1, hstep.2.1]; exact hsm)
      (by rw [hstep.2.1]; exact hlen)
  · -- $8E14: sta $07 -> $8E16
    have hb : romByteAt 0x8E14 = 0x85 := je_cert_bytes 16 (by decide)
    have h07 : romByteAt 0x8E15 = 0x07 := je_cert_bytes 17 (by decide)
    have hop : opTable[(fetch.run n).1.toNat]! = (.STA, .zpw) := by rw [hf_eq, hpc0, hb]; rfl
    dsimp only; rw [hop]; dsimp only
    have hstep := je_sta_zp n hprg (by rw [hpc0]; decide) (by rw [hpc0]; decide) (by rw [hpc0]; exact hb) 0x07 (by rw [hpc0]; exact h07) (by decide)
    dsimp only at hstep
    obtain ⟨s2, hs2⟩ : ∃ s2, ((do let _ ← fetch; addr Mode.zpw; exec Mn.STA).run n).2 = s2 := ⟨_, rfl⟩
    have hnd_s2 : NmiDelayInv s2 := hs2 ▸ hnd2 .zpw .STA
    rw [hs2] at hstep ⊢
    rw [show (0x07 : UInt8).toNat = 7 from rfl] at hstep
    have h2pc : n.pc + 2 = 0x8E16 := by rw [hpc0]; rfl
    have hram' := stackMatches_set_ne n.ram _ n.s hram hlen 7 (by decide) n.a (by omega) hsm
    refine preNmiInv_je_step s2 site len idx 0 0 rest hstep.2.2.2.2.1
      (by rw [hstep.2.2.2.2.2, ByteArray.size_set!]; exact hram) hnd_s2
      (by rw [hstep.1, h2pc]; exact je_cert_shapes.2.2.2.2.2.2.2.2.2.2.2.2) (by rw [hstep.1, h2pc]; exact je_cert_flags (by decide))
      (by rw [hstep.1, h2pc]; decide) hsite hidx htail
      (by right; right; right; right; right; right; right; right; right; right; right; right
          refine ⟨by rw [hstep.1, h2pc], rfl, ?_, ?_⟩
          · rw [hstep.2.2.2.2.2, byteArray_get!_set!_ne _ 7 6 n.a (by omega) (by omega) (by decide), hr6]
          · rw [hstep.2.2.2.2.2, byteArray_get!_set!_eq _ 7 n.a (by omega), ha])
      (by rw [hstep.2.2.2.2.2, hstep.2.1]; exact hram')
      (by rw [hstep.2.1]; exact hlen)
  · -- $8E16: jmp ($0006) -> siteTarget site idx
    have hb : romByteAt 0x8E16 = 0x6C := je_cert_bytes 18 (by decide)
    have hop : opTable[(fetch.run n).1.toNat]! = (.JMP, .ind) := by rw [hf_eq, hpc0, hb]; rfl
    dsimp only; rw [hop]; dsimp only
    obtain ⟨s1, hs1⟩ : ∃ s1, ((addr .ind).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
    have h1prg : s1.prg = smbPrg := by rw [← hs1, addr_prg, fetch_run_prg, hprg]
    have h1ram : s1.ram = n.ram := by rw [← hs1, addr_run_ram, fetch_run_ram]
    have h1s : s1.s = n.s := by rw [← hs1, addr_spM .ind, fetch_run_s]
    have hta_eq : ((addr .ind).run (fetch.run n).2).2.ta = ramWord n.ram 0x0006 0x0007 := by
      have hta := addr_ind_ta_ram (fetch.run n).2 (by rw [fetch_run_prg, hprg])
        (by rw [fetch_run_pc, hpc0]; decide) (by rw [fetch_run_pc, hpc0]; decide)
        (by rw [fetch_run_pc, hpc0]; change romWordAt 0x8E17 < 0x2000; rw [romWordAt_8e17]; decide)
        (by rw [fetch_run_pc, hpc0]; change romWordAt 0x8E17 + 1 < 0x2000; rw [romWordAt_8e17]; decide)
        (by rw [fetch_run_pc, hpc0]; change (romWordAt 0x8E17 &&& 0xFF == 0xFF) = false; rw [romWordAt_8e17]; decide)
      simpa [fetch_run_pc, hpc0, fetch_run_ram, romWordAt_8e17] using hta
    have hw : ramWord n.ram 0x0006 0x0007 = siteTarget site idx := by
      unfold ramWord
      have ha6 : ((0x0006 : UInt16) &&& 0x7FF).toNat = 6 := rfl
      have ha7 : ((0x0007 : UInt16) &&& 0x7FF).toNat = 7 := rfl
      rw [ha6, ha7, hr6, hr7, u16_of_lo_hi]
    have hex_pc : ((exec Mn.JMP).run s1).2.pc = siteTarget site idx := by
      rw [exec_jmp_pc, ← hs1, hta_eq, hw]
    have hex_s : ((exec Mn.JMP).run s1).2.s = n.s := by
      have h0 : ∀ s : Nes, ((exec Mn.JMP).run s).2.s = s.s := fun _ => rfl
      rw [h0, h1s]
    have hex_ram : ((exec Mn.JMP).run s1).2.ram = n.ram := by
      have h0 : ∀ s : Nes, ((exec Mn.JMP).run s).2.ram = s.ram := fun _ => rfl
      rw [h0, h1ram]
    have hex_prg : ((exec Mn.JMP).run s1).2.prg = smbPrg := by
      have h0 : ∀ s : Nes, ((exec Mn.JMP).run s).2.prg = s.prg := fun _ => rfl
      rw [h0, h1prg]
    have htgt := hsc.2.2.2.2.2.2 idx hidx
    rw [StateT.run_bind, bindId, StateT.run_bind, bindId, hs1]
    obtain ⟨s2, hs2⟩ : ∃ s2, ((exec Mn.JMP).run s1).2 = s2 := ⟨_, rfl⟩
    have hnd_s2 : NmiDelayInv s2 := by
      rw [← hs2, ← hs1]; simpa only [StateT.run_bind, bindId] using hnd2 .ind .JMP
    rw [hs2] at hex_pc hex_s hex_ram hex_prg ⊢
    refine ⟨hex_prg, by rw [hex_ram]; exact hram, hnd_s2, ?_,
      1, 2, [], rest, ?_, by rw [hex_ram, hex_s]; exact hsm, by rw [hex_s]; exact hlen⟩
    · unfold FlagsHold; rw [hex_pc, htgt.2.2.2]; dsimp only; rw [UInt8.and_zero, UInt8.and_zero]
    · refine ⟨by rw [hex_pc]; exact htgt.2.1, by decide, ?_⟩
      simp only [hex_pc, htgt.2.2.1, Bool.false_eq_true, ↓reduceIte]; exact htail

private def stackPushPullModeCheck : Bool :=
  (List.range 256).all fun i =>
    let e := opTable[i]!
    ((!(e.1 == .PHA || e.1 == .PHP)) || e.2 == .imp) &&
    ((!(e.1 == .PLA || e.1 == .PLP)) || e.2 == .imp)

private theorem stackPushPullModeCheck_true : stackPushPullModeCheck = true := by native_decide

private theorem mode_eq_imp_of_beq {m : Mode} (h : (m == .imp) = true) : m = .imp := by
  cases m <;> first | rfl | exact absurd h (by decide)

private theorem branchMn_mode (opc : UInt8) (h : BranchMn (opTable[opc.toNat]!).1 = true) :
    (opTable[opc.toNat]!).2 = .rel :=
  opTable_branch_mode opc h

private theorem jmpMn_mode (opc : UInt8) (h : (opTable[opc.toNat]!).1 = .JMP) :
    (opTable[opc.toNat]!).2 = .abw ∨ (opTable[opc.toNat]!).2 = .ind :=
  opTable_jmp_mode opc h

private theorem jsrMn_mode (opc : UInt8) (h : (opTable[opc.toNat]!).1 = .JSR) :
    (opTable[opc.toNat]!).2 = .abw :=
  opTable_jsr_mode opc h

private theorem pha_php_mode (opc : UInt8)
    (h : (opTable[opc.toNat]!).1 = .PHA ∨ (opTable[opc.toNat]!).1 = .PHP) :
    (opTable[opc.toNat]!).2 = .imp := by
  have hc := List.all_eq_true.mp stackPushPullModeCheck_true opc.toNat (List.mem_range.mpr opc.toNat_lt)
  dsimp only at hc
  have h1 := (Bool.and_eq_true_iff.mp hc).1
  rcases h with h' | h' <;> rw [h'] at h1
  · exact mode_eq_imp_of_beq (by simpa [show (Mn.PHA == Mn.PHA) = true from rfl] using h1)
  · exact mode_eq_imp_of_beq (by simpa [show (Mn.PHP == Mn.PHP) = true from rfl] using h1)

private theorem pla_plp_mode (opc : UInt8)
    (h : (opTable[opc.toNat]!).1 = .PLA ∨ (opTable[opc.toNat]!).1 = .PLP) :
    (opTable[opc.toNat]!).2 = .imp := by
  have hc := List.all_eq_true.mp stackPushPullModeCheck_true opc.toNat (List.mem_range.mpr opc.toNat_lt)
  dsimp only at hc
  have h2 := (Bool.and_eq_true_iff.mp hc).2
  rcases h with h' | h' <;> rw [h'] at h2
  · exact mode_eq_imp_of_beq (by simpa [show (Mn.PLA == Mn.PLA) = true from rfl] using h2)
  · exact mode_eq_imp_of_beq (by simpa [show (Mn.PLP == Mn.PLP) = true from rfl] using h2)

private theorem or_20_and_mask (p m : UInt8) (h : (0x20 : UInt8) &&& m = 0) :
    (p ||| Flag.U) &&& m = p &&& m := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h0 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) h
  have hu : Flag.U = (0x20 : UInt8) := rfl
  simp only [hu, UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_zero] at h0 ⊢
  cases hm : m.toBitVec.getLsbD i <;> simp_all

private theorem rts_preNmi (n : Nes)
    (hprg : n.prg = smbPrg) (hram : n.ram.size = 0x800) (hnd : NmiDelayInv n)
    (hnje : inJumpEngine n.pc = false) (hmn : staticMn n.pc = .RTS)
    (k d : UInt8) (curTemps : List UInt8) (fs : List Frame)
    (hwf : FramesWF n n.pc k d curTemps fs)
    (hsm : StackMatches n.ram n.s (curTemps ++ fs.flatMap Frame.bytes))
    (hlen : n.s.toNat + (curTemps ++ fs.flatMap Frame.bytes).length ≤ 0xFF) :
    let opc := (fetch.run n).1
    PreNmiInv ((do let _ ← fetch; addr opTable[opc.toNat]!.2; exec opTable[opc.toNat]!.1).run n).2 := by
  have hrom := shapeAt_rom hwf.1 hwf.2.1
  have hf := fetch_eq_romByteAt n hrom hprg
  have hop : opTable[(fetch.run n).1.toNat]!.1 = .RTS := by rw [hf]; exact hmn
  have hod : opTable[(fetch.run n).1.toNat]!.2 = .imp := opTable_rts_mode _ hop
  dsimp only; rw [hop, hod]
  have hkd := nodeShapeOk_rts (shapeAt_nodeShapeOk hwf.1) hmn
  rcases hkd with ⟨rfl, rfl⟩
  rw [FramesWF] at hwf
  simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hwf
  cases fs with
  | nil => exact False.elim hwf.2.2
  | cons f rest =>
    cases f with
    | disp _ _ _ _ => exact False.elim hwf.2.2
    | nmi _ _ _ _ _ => exact False.elim hwf.2.2
    | call ret ck cd cts =>
      rcases hwf.2.2 with ⟨hl, _, hret, hret_nje, hck, hret_fl, htail⟩
      change curTemps.length + 2 = 2 at hl
      have hnil : curTemps = [] := List.length_eq_zero_iff.mp (by omega)
      subst hnil
      simp only [List.nil_append, List.flatMap_cons, Frame.bytes] at hsm hlen
      have hpop := ramWord_of_stackMatches_rts
        (by rw [List.append_assoc] at hlen; exact hlen)
        (by rw [List.append_assoc] at hsm; exact hsm)
      rw [StateT.run_bind, bindId, StateT.run_bind, bindId]
      obtain ⟨s1, hs1⟩ : ∃ s1, (addr .imp).run (fetch.run n).2 = s1 := ⟨_, rfl⟩
      have h1ram : s1.2.ram = n.ram := by rw [← hs1, addr_run_ram, fetch_run_ram]
      have h1s : s1.2.s = n.s := by rw [← hs1, addr_spM .imp, fetch_run_s]
      have h1prg : s1.2.prg = smbPrg := by rw [← hs1, addr_prg, fetch_run_prg, hprg]
      have hnd2 : NmiDelayInv ((exec .RTS).run s1.2).2 :=
        exec_nmiDelayInv .RTS s1.2 (by rw [← hs1]; exact addr_nmiDelayInv .imp _ (busRead_nmiDelayInv _ _ hnd))
      have hpc : ((exec .RTS).run s1.2).2.pc = ret := by
        rw [exec_rts_pc, h1ram, h1s]; exact hpop.1
      have hs2_s : ((exec .RTS).run s1.2).2.s = n.s + 2 := by
        rw [exec_rts_s, h1s]
      have hram2 : ((exec .RTS).run s1.2).2.ram = n.ram := by
        rw [exec_ram_RTS, h1ram]
      have hprg2 : ((exec .RTS).run s1.2).2.prg = smbPrg := by
        rw [exec_prg, h1prg]
      rw [hs1]
      refine ⟨hprg2, by rw [hram2]; exact hram, hnd2, ?_, ck, cd, cts, rest, ?_, ?_, ?_⟩
      · unfold FlagsHold; rw [hpc, hret_fl]; dsimp only; rw [UInt8.and_zero, UInt8.and_zero]
      · refine ⟨by rw [hpc]; exact hret, hck, ?_⟩
        simp only [hpc, hret_nje, Bool.false_eq_true, ↓reduceIte]; exact htail
      · rw [hram2, hs2_s]; exact hpop.2.1
      · rw [hs2_s]; exact hpop.2.2

private theorem rti_preNmi (n : Nes)
    (hprg : n.prg = smbPrg) (hram : n.ram.size = 0x800) (hnd : NmiDelayInv n)
    (hnje : inJumpEngine n.pc = false) (hmn : staticMn n.pc = .RTI)
    (k d : UInt8) (curTemps : List UInt8) (fs : List Frame)
    (hwf : FramesWF n n.pc k d curTemps fs)
    (hsm : StackMatches n.ram n.s (curTemps ++ fs.flatMap Frame.bytes))
    (hlen : n.s.toNat + (curTemps ++ fs.flatMap Frame.bytes).length ≤ 0xFF) :
    let opc := (fetch.run n).1
    PreNmiInv ((do let _ ← fetch; addr opTable[opc.toNat]!.2; exec opTable[opc.toNat]!.1).run n).2 := by
  have hrom := shapeAt_rom hwf.1 hwf.2.1
  have hf := fetch_eq_romByteAt n hrom hprg
  have hop : opTable[(fetch.run n).1.toNat]!.1 = .RTI := by rw [hf]; exact hmn
  have hod : opTable[(fetch.run n).1.toNat]!.2 = .imp := opTable_rti_mode _ hop
  dsimp only; rw [hop, hod]
  have hkd := nodeShapeOk_rti (shapeAt_nodeShapeOk hwf.1) hmn
  have hk2 : k = 2 := by
    have hle := hwf.2.1
    rcases hkd.1 with h' | h'
    · exact h'
    · subst h'; cases (by decide : ¬ ((3 : UInt8) ≤ 2)) hle
  subst hk2
  have hdd : d = 2 := hkd.2
  subst hdd
  rw [FramesWF] at hwf
  simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hwf
  cases fs with
  | nil => exact False.elim hwf.2.2
  | cons f rest =>
    cases f with
    | call _ _ _ _ => exact False.elim hwf.2.2
    | disp _ _ _ _ => exact False.elim hwf.2.2
    | nmi p ret pk pd pts =>
      rcases hwf.2.2 with ⟨hl, _, hret, hret_nje, hpk, hret_fl, _, htail⟩
      change curTemps.length + 2 = 2 at hl
      have hnil : curTemps = [] := List.length_eq_zero_iff.mp (by omega)
      subst hnil
      simp only [List.nil_append, List.flatMap_cons, Frame.bytes] at hsm hlen
      have hpop := ramWord_of_stackMatches_rti
        (by rw [List.append_assoc] at hlen; exact hlen)
        (by rw [List.append_assoc] at hsm; exact hsm)
      rw [StateT.run_bind, bindId, StateT.run_bind, bindId]
      obtain ⟨s1, hs1⟩ : ∃ s1, (addr .imp).run (fetch.run n).2 = s1 := ⟨_, rfl⟩
      have h1ram : s1.2.ram = n.ram := by rw [← hs1, addr_run_ram, fetch_run_ram]
      have h1s : s1.2.s = n.s := by rw [← hs1, addr_spM .imp, fetch_run_s]
      have h1prg : s1.2.prg = smbPrg := by rw [← hs1, addr_prg, fetch_run_prg, hprg]
      have hnd2 : NmiDelayInv ((exec .RTI).run s1.2).2 :=
        exec_nmiDelayInv .RTI s1.2 (by rw [← hs1]; exact addr_nmiDelayInv .imp _ (busRead_nmiDelayInv _ _ hnd))
      have hpc : ((exec .RTI).run s1.2).2.pc = ret := by
        rw [exec_rti_pc, h1ram, h1s]; exact hpop.2.1
      have hsp := exec_rti_sp s1.2
      have hs2_s : ((exec .RTI).run s1.2).2.s = n.s + 3 := by rw [hsp.1, h1s]
      have hs2_p : ((exec .RTI).run s1.2).2.p = p &&& 0xCF := by
        rw [hsp.2, h1ram, h1s, hpop.1]
      have hram2 : ((exec .RTI).run s1.2).2.ram = n.ram := by rw [exec_ram_RTI, h1ram]
      have hprg2 : ((exec .RTI).run s1.2).2.prg = smbPrg := by rw [exec_prg, h1prg]
      have hcf := (flags_mask_c3_to_30 (flagsAt ret).1 (shapeAt_flags_mask_c3 hret hpk)).1
      rw [hs1]
      refine ⟨hprg2, by rw [hram2]; exact hram, hnd2, ?_, pk, pd, pts, rest, ?_, ?_, ?_⟩
      · unfold FlagsHold; rw [hpc, hs2_p]
        dsimp only at hret_fl ⊢
        rw [UInt8.and_assoc p 0xCF (flagsAt ret).1, UInt8.and_comm 0xCF (flagsAt ret).1, hcf, hret_fl]
      · refine ⟨by rw [hpc]; exact hret, hpk, ?_⟩
        simp only [hpc, hret_nje, Bool.false_eq_true, ↓reduceIte]; exact htail
      · rw [hram2, hs2_s]; exact hpop.2.2.1
      · rw [hs2_s]; exact hpop.2.2.2

private theorem rawRead_nmiShould_true (n : Nes) (a : UInt16) (h : n.nmiShould = true) :
    (rawRead n a).1.nmiShould = true := by
  dsimp [rawRead, poll]
  have h1 : (Ppu.tick { (readCpu (ppu3pre (apuTick n)) a).1 with
      openBus := (readCpu (ppu3pre (apuTick n)) a).2 }).nmiShould = true := by
    rw [Ppu_tick_nmiShould]
    change (readCpu (ppu3pre (apuTick n)) a).1.nmiShould = true
    rw [readCpu_nmiShould, ppu3pre, Ppu_tick_nmiShould, Ppu_tick_nmiShould]
    exact h
  change (_ || _) = true
  rw [h1]; rfl

private theorem rawWrite_nmiShould_true (n : Nes) (a : UInt16) (v : UInt8) (h : n.nmiShould = true) :
    (rawWrite n a v).nmiShould = true := by
  dsimp [rawWrite, poll]
  have h1 : (Ppu.tick (writeCpu (ppu3pre (apuTick n)) a v)).nmiShould = true := by
    rw [Ppu_tick_nmiShould, writeCpu_nmiShould, ppu3pre, Ppu_tick_nmiShould, Ppu_tick_nmiShould]
    exact h
  change (_ || _) = true
  rw [h1]; rfl

private theorem rawDummy_nmiShould_true (n : Nes) (h : n.nmiShould = true) :
    (rawDummy n).nmiShould = true := by
  dsimp [rawDummy, poll]
  have h1 : (Ppu.tick (ppu3pre (apuTick n))).nmiShould = true := by
    rw [Ppu_tick_nmiShould, ppu3pre, Ppu_tick_nmiShould, Ppu_tick_nmiShould]
    exact h
  change (_ || _) = true
  rw [h1]; rfl

private theorem dma_nmiShould_true (n : Nes) (h : n.nmiShould = true) :
    (dma n).nmiShould = true :=
  invM_dma_of (fun _ hm => hm) rawDummy_nmiShould_true rawRead_nmiShould_true
    (fun m v hm => rawWrite_nmiShould_true m 0x2004 v hm) n h

private theorem busRead_nmiShould_true (n : Nes) (a : UInt16) (h : n.nmiShould = true) :
    (busRead n a).1.nmiShould = true :=
  invM_busRead_of dma_nmiShould_true rawRead_nmiShould_true n a h

private theorem rd_rom_val (n : Nes) (a : UInt16) (ha : a ≥ 0x8000) (hprg : n.prg = smbPrg) :
    ((rd a).run n).1 = romByteAt a := by
  change (busRead n a).2 = _
  rw [busRead_rom n a ha, hprg]
  exact smbPrg_get_eq_romByteAt a ha

private def PM {α : Type} (f : M α) : Prop := ∀ n : Nes, (f.run n).2.p = n.p
private theorem PM.pure {α : Type} (a : α) : PM (Pure.pure a : M α) := fun _ => rfl
private theorem PM.get : PM (MonadState.get : M Nes) := fun _ => rfl
private theorem PM.bind {α β : Type} {f : M α} {g : α → M β} (hf : PM f) (hg : ∀ a, PM (g a)) : PM (f >>= g) :=
  fun n => by rw [StateT.run_bind]; exact (hg _ _).trans (hf n)
private theorem PM.modify {f : Nes → Nes} (hf : ∀ n, (f n).p = n.p) : PM (modify f) := hf
private theorem PM.ite {α : Type} {c : Prop} [Decidable c] {t e : M α} (ht : PM t) (he : PM e) : PM (if c then t else e) :=
  fun n => by split; exact ht n; exact he n
private theorem rd_pM (a : UInt16) : PM (NesMario.rd a) := fun n => busRead_p n a
private theorem getTa_pM : PM NesMario.getTa := fun _ => rfl

private theorem branch_exec_s (mn : Mn) (hbr : BranchMn mn = true) (s : Nes) :
    ((exec mn).run s).2.s = s.s := by
  rw [exec_branch mn hbr s]
  unfold branch
  by_cases hc : BranchCond mn s.p = true
  · rw [if_pos hc, StateT.run_bind, StateT.run_get, pureId, bindId, StateT.run_bind, bindId]
    obtain ⟨m1, hm1⟩ : ∃ m1, (rd s.pc).run s = m1 := ⟨_, rfl⟩
    have hm1_s : m1.2.s = s.s := by rw [← hm1, rd_run_s]
    have hgt : getTa.run m1.2 = (m1.2.ta, m1.2) := rfl
    rw [hm1, StateT.run_bind, bindId, hgt]; dsimp only
    split
    · rw [StateT.run_bind, bindId]
      obtain ⟨m2, hm2⟩ : ∃ m2, (rd s.pc).run m1.2 = m2 := ⟨_, rfl⟩
      rw [hm2, StateT.run_modify, ← hm2, rd_run_s, hm1_s]; rfl
    · rw [StateT.run_modify]; exact hm1_s
  · rw [if_neg hc]; rfl

private theorem branch_exec_p (mn : Mn) (hbr : BranchMn mn = true) (s : Nes) :
    ((exec mn).run s).2.p = s.p := by
  rw [exec_branch mn hbr s]
  unfold branch
  by_cases hc : BranchCond mn s.p = true
  · rw [if_pos hc, StateT.run_bind, StateT.run_get, pureId, bindId, StateT.run_bind, bindId]
    obtain ⟨m1, hm1⟩ : ∃ m1, (rd s.pc).run s = m1 := ⟨_, rfl⟩
    have hm1_p : m1.2.p = s.p := by rw [← hm1]; change (busRead s s.pc).1.p = s.p; rw [busRead_p]
    have hgt : getTa.run m1.2 = (m1.2.ta, m1.2) := rfl
    rw [hm1, StateT.run_bind, bindId, hgt]; dsimp only
    split
    · rw [StateT.run_bind, bindId]
      obtain ⟨m2, hm2⟩ : ∃ m2, (rd s.pc).run m1.2 = m2 := ⟨_, rfl⟩
      have hm2_p : m2.2.p = s.p := by rw [← hm2]; change (busRead m1.2 s.pc).1.p = s.p; rw [busRead_p, hm1_p]
      rw [hm2, StateT.run_modify]; exact hm2_p
    · rw [StateT.run_modify]; exact hm1_p
  · rw [if_neg hc]; rfl

private theorem isPruned_mem_prunedEdges {pc dst : UInt16} (h : isPruned pc dst = true) :
    (pc, dst) ∈ prunedEdges.toList := by
  unfold isPruned at h
  exact Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h)

private theorem branch_preNmi (n : Nes)
    (hprg : n.prg = smbPrg) (hram : n.ram.size = 0x800) (hnd : NmiDelayInv n)
    (hfl : FlagsHold n) (hnje : inJumpEngine n.pc = false)
    (hbr : BranchMn (staticMn n.pc) = true)
    (k d : UInt8) (curTemps : List UInt8) (fs : List Frame)
    (hwf : FramesWF n n.pc k d curTemps fs)
    (hsm : StackMatches n.ram n.s (curTemps ++ fs.flatMap Frame.bytes))
    (hlen : n.s.toNat + (curTemps ++ fs.flatMap Frame.bytes).length ≤ 0xFF) :
    let opc := (fetch.run n).1
    PreNmiInv ((do let _ ← fetch; addr opTable[opc.toNat]!.2; exec opTable[opc.toNat]!.1).run n).2 := by
  have hrom := shapeAt_rom hwf.1 hwf.2.1
  have hf := fetch_eq_romByteAt n hrom hprg
  have hbr_op : BranchMn (opTable[(fetch.run n).1.toNat]!).1 = true := by rw [hf]; exact hbr
  have hod : (opTable[(fetch.run n).1.toNat]!).2 = .rel := branchMn_mode _ hbr_op
  let mn := staticMn n.pc
  have hop : (opTable[(fetch.run n).1.toNat]!).1 = mn := hf ▸ rfl
  dsimp only; rw [hop, hod]
  have hst := shapeAt_nodeStaticOk hwf.1 hwf.2.1
  have hnje_edges := hst.2.2.2.2.2.2.2.2.2.2.2.2 hnje
  simp only [hbr, ↓reduceIte] at hnje_edges
  have hnok := shapeAt_nodeShapeOk hwf.1
  have hfok := shapeAt_nodeFlagsOk hwf.1
  have h60 : n.pc ≠ 0x8E16 := by
    intro h'; rw [h'] at hnje; cases (by decide : inJumpEngine 0x8E16 = true).symm.trans hnje
  unfold nodeShapeOk at hnok
  rw [ite_false_eq _ (beq_false_of_ne h60)] at hnok
  unfold nodeFlagsOk at hfok
  rw [ite_false_eq _ (beq_false_of_ne h60)] at hfok
  rw [FramesWF] at hwf
  simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hwf
  obtain ⟨bit, cond, hbf, hb4, hbc⟩ := branchCond_eq_bit mn hbr
  dsimp only at hnok hfok
  rw [show branchFlag (staticMn n.pc) = some (bit, cond) from hbf] at hnok hfok
  dsimp only at hnok hfok
  have hmd : staticMode n.pc = .rel := by rw [hf] at hod; exact hod
  have hml : modeLength (staticMode n.pc) = 2 := by rw [hmd]; rfl
  simp only [hml] at hnok hfok
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId]
  obtain ⟨s1, hs1⟩ : ∃ s1, (addr .rel).run (fetch.run n).2 = s1 := ⟨_, rfl⟩
  have h1prg : s1.2.prg = smbPrg := by rw [← hs1, addr_prg, fetch_run_prg, hprg]
  have h1ram : s1.2.ram = n.ram := by rw [← hs1, addr_run_ram, fetch_run_ram]
  have h1s : s1.2.s = n.s := by rw [← hs1, addr_spM .rel, fetch_run_s]
  have h1p : s1.2.p = n.p := by rw [← hs1, addr_run_p, fetch_run_p]
  have h1pc : s1.2.pc = n.pc + 2 := by rw [← hs1, addr_pcM, fetch_run_pc, UInt16.add_assoc]; rfl
  have hpc1_ge : (fetch.run n).2.pc ≥ 0x8000 := by
    have hlt : n.pc.toNat + 2 < 0x10000 := by
      have h2u : (2 : UInt16).toNat = 2 := rfl
      rw [← hml] at h2u; rw [h2u] at hst; exact hst.2.1
    rw [fetch_run_pc]; apply UInt16.le_iff_toNat_le.mpr
    have : (0x8000 : UInt16).toNat = 0x8000 := rfl
    have : (1 : UInt16).toNat = 1 := rfl
    have : 2 ^ 16 = 65536 := rfl
    have : n.pc.toNat ≥ 0x8000 := hrom
    rw [UInt16.toNat_add]; omega
  have h1ta : s1.2.ta = signExtend (romByteAt (n.pc + 1)) := by
    rw [← hs1]; exact (branch_base_ta n).trans (congrArg signExtend (branchOffset_eq n hprg hpc1_ge))
  obtain ⟨s2, hs2⟩ : ∃ s2, ((exec mn).run s1.2).2 = s2 := ⟨_, rfl⟩
  have hnd2 : NmiDelayInv s2 := by
    rw [← hs2]; exact exec_nmiDelayInv mn s1.2 (by rw [← hs1]; exact addr_nmiDelayInv .rel _ (busRead_nmiDelayInv _ _ hnd))
  have hram2 : s2.ram = n.ram := by rw [← hs2, exec_ram_of_branch mn hbr, h1ram]
  have hprg2 : s2.prg = smbPrg := by rw [← hs2, exec_prg, h1prg]
  have hs2_s : s2.s = n.s := by rw [← hs2, branch_exec_s mn hbr, h1s]
  have hs2_p : s2.p = n.p := by rw [← hs2, branch_exec_p mn hbr, h1p]
  have hpc2 : s2.pc =
      if BranchCond mn n.p = true then n.pc + 2 + signExtend (romByteAt (n.pc + 1)) else n.pc + 2 := by
    rw [← hs2, exec_branch mn hbr s1.2, branch_pc, h1p, h1pc, h1ta]
  let next : UInt16 := n.pc + 2
  let t : UInt16 := next + signExtend (romByteAt (n.pc + 1))
  simp only [Bool.and_eq_true] at hnok hfok
  have hfl_n : (n.p &&& (flagsAt n.pc).1) = ((flagsAt n.pc).2 &&& (flagsAt n.pc).1) := hfl
  rw [hs1, hs2]
  by_cases hcond : BranchCond mn n.p = true
  · -- Taken edge -> t
    have hp_cond : (n.p &&& bit != 0) = cond := by
      have := hbc n.p; rw [this] at hcond; exact beq_iff_eq.mp hcond
    have hpc_eq : s2.pc = t := by rw [hpc2]; simp only [hcond, ↓reduceIte]; rfl
    have hnot_pr : isPruned n.pc t = false := by
      cases hc : isPruned n.pc t
      · rfl
      · exfalso
        have hpr := isPruned_mem_prunedEdges hc
        have hchk := array_all_mem prunedSoundCheck_true (n.pc, t) hpr
        dsimp only at hchk
        rw [hmd, show modeLength .rel = 2 from rfl, show branchFlag (staticMn n.pc) = some (bit, cond) from hbf] at hchk
        dsimp only at hchk
        simp only [Bool.and_eq_true] at hchk
        rcases hchk with ⟨⟨hm1, hne⟩, hs_pr⟩
        have hbit_eq := bit_agree_of_mask hfl_n hm1 hb4
        rw [hp_cond] at hbit_eq
        by_cases hk_c : (((flagsAt n.pc).2 &&& bit != 0) == cond) = true
        · simp only [hk_c, ↓reduceIte, beq_iff_eq] at hs_pr
          exact (bne_iff_ne.mp hne) hs_pr.symm
        · rw [← hbit_eq] at hk_c
          exact absurd (beq_self_eq_true cond) hk_c
    rcases Bool.or_eq_true_iff.mp hnok.2 with hp | hs_t
    · rw [hp] at hnot_pr; cases hnot_pr
    rcases Bool.or_eq_true_iff.mp hfok.2 with hp | hf_t
    · rw [hp] at hnot_pr; cases hnot_pr
    simp only [shapeIs, beq_iff_eq] at hs_t
    have hnje_t : inJumpEngine t = false := hnje_edges.2
    refine ⟨hprg2, by rw [hram2]; exact hram, hnd2, ?_, k, d, curTemps, fs, ?_, ?_, ?_⟩
    · unfold FlagsHold; rw [hpc_eq, hs2_p]
      exact flagsImplied_sound hf_t (flagsEdge_hold n.p (flagsAt n.pc).1 (flagsAt n.pc).2 bit cond hfl_n hp_cond hb4)
    · unfold FramesWF
      refine ⟨by rw [hpc_eq]; exact hs_t, hwf.2.1, ?_⟩
      simp only [hpc_eq, hnje_t, Bool.false_eq_true, ↓reduceIte]; exact hwf.2.2
    · rw [hram2, hs2_s]; exact hsm
    · rw [hs2_s]; exact hlen
  · -- Fallthrough edge -> next
    have hcf : BranchCond mn n.p = false := Bool.eq_false_iff.mpr hcond
    have hp_cond : (n.p &&& bit != 0) = !cond := by
      have := hbc n.p; rw [this] at hcf
      cases hb : (n.p &&& bit != 0) <;> cases cond <;> simp_all
    have hpc_eq : s2.pc = next := by
      rw [hpc2]; simp only [hcf, Bool.false_eq_true, ↓reduceIte]; rfl
    have hnot_pr : isPruned n.pc next = false := by
      cases hc : isPruned n.pc next
      · rfl
      · exfalso
        have hpr := isPruned_mem_prunedEdges hc
        have hchk := array_all_mem prunedSoundCheck_true (n.pc, next) hpr
        dsimp only at hchk
        rw [hmd, show modeLength .rel = 2 from rfl, show branchFlag (staticMn n.pc) = some (bit, cond) from hbf] at hchk
        dsimp only at hchk
        simp only [Bool.and_eq_true] at hchk
        rcases hchk with ⟨⟨hm1, hne⟩, hs_pr⟩
        have hbit_eq := bit_agree_of_mask hfl_n hm1 hb4
        rw [hp_cond] at hbit_eq
        by_cases hk_c : (((flagsAt n.pc).2 &&& bit != 0) == cond) = true
        · rw [← hbit_eq] at hk_c
          cases cond <;> cases hk_c
        · simp only [hk_c, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hs_pr
          exact (bne_iff_ne.mp hne) hs_pr
    rcases Bool.or_eq_true_iff.mp hnok.1 with hp | hs_n
    · rw [hp] at hnot_pr; cases hnot_pr
    rcases Bool.or_eq_true_iff.mp hfok.1 with hp | hf_n
    · rw [hp] at hnot_pr; cases hnot_pr
    simp only [shapeIs, beq_iff_eq] at hs_n
    have hnje_n : inJumpEngine next = false := hnje_edges.1
    refine ⟨hprg2, by rw [hram2]; exact hram, hnd2, ?_, k, d, curTemps, fs, ?_, ?_, ?_⟩
    · unfold FlagsHold; rw [hpc_eq, hs2_p]
      exact flagsImplied_sound hf_n (flagsEdge_hold n.p (flagsAt n.pc).1 (flagsAt n.pc).2 bit (!cond) hfl_n hp_cond hb4)
    · unfold FramesWF
      refine ⟨by rw [hpc_eq]; exact hs_n, hwf.2.1, ?_⟩
      simp only [hpc_eq, hnje_n, Bool.false_eq_true, ↓reduceIte]; exact hwf.2.2
    · rw [hram2, hs2_s]; exact hsm
    · rw [hs2_s]; exact hlen

private theorem jmp_preNmi (n : Nes)
    (hprg : n.prg = smbPrg) (hram : n.ram.size = 0x800) (hnd : NmiDelayInv n)
    (hfl : FlagsHold n) (hnje : inJumpEngine n.pc = false) (hmn : staticMn n.pc = .JMP)
    (k d : UInt8) (curTemps : List UInt8) (fs : List Frame)
    (hwf : FramesWF n n.pc k d curTemps fs)
    (hsm : StackMatches n.ram n.s (curTemps ++ fs.flatMap Frame.bytes))
    (hlen : n.s.toNat + (curTemps ++ fs.flatMap Frame.bytes).length ≤ 0xFF) :
    let opc := (fetch.run n).1
    PreNmiInv ((do let _ ← fetch; addr opTable[opc.toNat]!.2; exec opTable[opc.toNat]!.1).run n).2 := by
  have hrom := shapeAt_rom hwf.1 hwf.2.1
  have hf := fetch_eq_romByteAt n hrom hprg
  have hop : opTable[(fetch.run n).1.toNat]!.1 = .JMP := by rw [hf]; exact hmn
  have hst := shapeAt_nodeStaticOk hwf.1 hwf.2.1
  have hnot_ind : staticMode n.pc ≠ .ind := fun hi => by
    have h8e : n.pc = 0x8E16 := hst.2.2.2.2.2.2.2.2.2.2.1 ⟨hmn, hi⟩
    rw [h8e] at hnje; cases (by decide : inJumpEngine 0x8E16 = true).symm.trans hnje
  have hod : opTable[(fetch.run n).1.toNat]!.2 = .abw := by
    rcases jmpMn_mode _ hop with ha | hi
    · exact ha
    · exfalso; apply hnot_ind; rw [hf] at hi; exact hi
  have hmd : staticMode n.pc = .abw := by rw [hf] at hod; exact hod
  have hml : modeLength (staticMode n.pc) = 3 := by rw [hmd]; rfl
  have hnje_edges := hst.2.2.2.2.2.2.2.2.2.2.2.2 hnje
  have hbrf : BranchMn .JMP = false := rfl
  rw [hmn] at hnje_edges
  simp only [hbrf, hmd, show (Mode.abw != Mode.ind) = true from rfl, beq_self_eq_true,
    Bool.and_true, ↓reduceIte] at hnje_edges
  have hnok := shapeAt_nodeShapeOk hwf.1
  have hfok := shapeAt_nodeFlagsOk hwf.1
  have h60 : n.pc ≠ 0x8E16 := fun hi => by
    rw [hi] at hnje; cases (by decide : inJumpEngine 0x8E16 = true).symm.trans hnje
  unfold nodeShapeOk at hnok
  rw [ite_false_eq _ (beq_false_of_ne h60)] at hnok
  dsimp only at hnok; rw [hmn] at hnok; dsimp only [branchFlag] at hnok
  unfold nodeFlagsOk at hfok
  rw [ite_false_eq _ (beq_false_of_ne h60)] at hfok
  dsimp only at hfok; rw [hmn] at hfok; dsimp only [branchFlag] at hfok
  rw [hmd, show (Mode.abw != Mode.ind) = true from rfl, Bool.true_and] at hnok
  rw [FramesWF] at hwf
  simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hwf
  dsimp only; rw [hop, hod, StateT.run_bind, bindId, StateT.run_bind, bindId]
  obtain ⟨s1, hs1⟩ : ∃ s1, (addr .abw).run (fetch.run n).2 = s1 := ⟨_, rfl⟩
  have h1prg : s1.2.prg = smbPrg := by rw [← hs1, addr_prg, fetch_run_prg, hprg]
  have h1ram : s1.2.ram = n.ram := by rw [← hs1, addr_run_ram, fetch_run_ram]
  have h1s : s1.2.s = n.s := by rw [← hs1, addr_spM .abw, fetch_run_s]
  have h1p : s1.2.p = n.p := by rw [← hs1, addr_run_p, fetch_run_p]
  have hlt3 : n.pc.toNat + 3 < 0x10000 := by
    have h3u : (3 : UInt16).toNat = 3 := rfl
    rw [← hml] at h3u; rw [h3u] at hst; exact hst.2.1
  have hge1 : n.pc + 1 ≥ 0x8000 := by
    apply UInt16.le_iff_toNat_le.mpr
    have : (0x8000 : UInt16).toNat = 0x8000 := rfl
    have : (1 : UInt16).toNat = 1 := rfl
    have : 2 ^ 16 = 65536 := rfl
    have : n.pc.toNat ≥ 0x8000 := hrom
    rw [UInt16.toNat_add]; omega
  have hge2 : n.pc + 2 ≥ 0x8000 := by
    apply UInt16.le_iff_toNat_le.mpr
    have : (0x8000 : UInt16).toNat = 0x8000 := rfl
    have : (2 : UInt16).toNat = 2 := rfl
    have : 2 ^ 16 = 65536 := rfl
    have : n.pc.toNat ≥ 0x8000 := hrom
    rw [UInt16.toNat_add]; omega
  have h1ta : s1.2.ta = romWordAt (n.pc + 1) := by
    rw [← hs1]; exact jump_base_ta_rom n hprg hge1 hge2
  let tgt : UInt16 := romWordAt (n.pc + 1)
  obtain ⟨s2, hs2⟩ : ∃ s2, ((exec .JMP).run s1.2).2 = s2 := ⟨_, rfl⟩
  have hpc2 : s2.pc = tgt := by rw [← hs2, exec_jmp_pc, h1ta]
  have hs2_s : s2.s = n.s := by
    have h0 : ∀ m : Nes, ((exec .JMP).run m).2.s = m.s := fun _ => rfl
    rw [← hs2, h0, h1s]
  have hs2_p : s2.p = n.p := by
    have h0 : ∀ m : Nes, ((exec .JMP).run m).2.p = m.p := fun _ => rfl
    rw [← hs2, h0, h1p]
  have hram2 : s2.ram = n.ram := by
    have h0 : ∀ m : Nes, ((exec .JMP).run m).2.ram = m.ram := fun _ => rfl
    rw [← hs2, h0, h1ram]
  have hprg2 : s2.prg = smbPrg := by rw [← hs2, exec_prg, h1prg]
  have hnd2 : NmiDelayInv s2 := by
    rw [← hs2]; exact exec_nmiDelayInv .JMP s1.2 (by rw [← hs1]; exact addr_nmiDelayInv .abw _ (busRead_nmiDelayInv _ _ hnd))
  simp only [shapeIs, beq_iff_eq] at hnok
  rw [hs1, hs2]
  refine ⟨hprg2, by rw [hram2]; exact hram, hnd2, ?_, k, d, curTemps, fs, ?_, ?_, ?_⟩
  · unfold FlagsHold; rw [hpc2, hs2_p]; exact flagsImplied_sound hfok hfl
  · unfold FramesWF
    refine ⟨by rw [hpc2]; exact hnok, hwf.2.1, ?_⟩
    have hnje_tgt : inJumpEngine tgt = false := hnje_edges
    simp only [hpc2, hnje_tgt, Bool.false_eq_true, ↓reduceIte]; exact hwf.2.2
  · rw [hram2, hs2_s]; exact hsm
  · rw [hs2_s]; exact hlen

private theorem jsr_preNmi (n : Nes)
    (hprg : n.prg = smbPrg) (hram : n.ram.size = 0x800) (hnd : NmiDelayInv n)
    (hnje : inJumpEngine n.pc = false) (hmn : staticMn n.pc = .JSR)
    (hhead : 2 ≤ n.s.toNat) (hsites : ∀ len, (n.pc, len) ∈ dispatchSites.toList → n.a.toNat < len)
    (k d : UInt8) (curTemps : List UInt8) (fs : List Frame)
    (hwf : FramesWF n n.pc k d curTemps fs)
    (hsm : StackMatches n.ram n.s (curTemps ++ fs.flatMap Frame.bytes))
    (hlen : n.s.toNat + (curTemps ++ fs.flatMap Frame.bytes).length ≤ 0xFF) :
    let opc := (fetch.run n).1
    PreNmiInv ((do let _ ← fetch; addr opTable[opc.toNat]!.2; exec opTable[opc.toNat]!.1).run n).2 := by
  have hrom := shapeAt_rom hwf.1 hwf.2.1
  have hf := fetch_eq_romByteAt n hrom hprg
  have hop : opTable[(fetch.run n).1.toNat]!.1 = .JSR := by rw [hf]; exact hmn
  have hod : opTable[(fetch.run n).1.toNat]!.2 = .abw := jsrMn_mode _ hop
  have hmd : staticMode n.pc = .abw := by rw [hf] at hod; exact hod
  have hml : modeLength (staticMode n.pc) = 3 := by rw [hmd]; rfl
  have hst := shapeAt_nodeStaticOk hwf.1 hwf.2.1
  have hnje_edges := hst.2.2.2.2.2.2.2.2.2.2.2.2 hnje
  have hbrf : BranchMn .JSR = false := rfl
  rw [hmn] at hnje_edges
  simp only [hbrf, hmd, bne_iff_ne, ne_eq, decide_false, Bool.and_false, ↓reduceIte,
    beq_self_eq_true] at hnje_edges
  have hnok := shapeAt_nodeShapeOk hwf.1
  have hfok := shapeAt_nodeFlagsOk hwf.1
  have h60 : n.pc ≠ 0x8E16 := fun hi => by
    rw [hi] at hnje; cases (by decide : inJumpEngine 0x8E16 = true).symm.trans hnje
  unfold nodeShapeOk at hnok
  rw [ite_false_eq _ (beq_false_of_ne h60)] at hnok
  dsimp only at hnok; rw [hmn] at hnok; dsimp only [branchFlag] at hnok
  unfold nodeFlagsOk at hfok
  rw [ite_false_eq _ (beq_false_of_ne h60)] at hfok
  dsimp only at hfok; rw [hmn] at hfok; dsimp only [branchFlag] at hfok
  simp only [hml] at hnok hfok
  rw [FramesWF] at hwf
  simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hwf
  dsimp only; rw [hop, hod, StateT.run_bind, bindId, StateT.run_bind, bindId]
  obtain ⟨s1, hs1⟩ : ∃ s1, (addr .abw).run (fetch.run n).2 = s1 := ⟨_, rfl⟩
  have h1prg : s1.2.prg = smbPrg := by rw [← hs1, addr_prg, fetch_run_prg, hprg]
  have h1ram : s1.2.ram = n.ram := by rw [← hs1, addr_run_ram, fetch_run_ram]
  have h1s : s1.2.s = n.s := by rw [← hs1, addr_spM .abw, fetch_run_s]
  have h1a : s1.2.a = n.a := by
    rw [← hs1]
    have hmab : addr Mode.abw = mAbw := rfl
    rw [hmab]
    change (do let _ ← fetch; let _ ← fetch; setTa _).run (fetch.run n).2 |>.2.a = n.a
    rw [StateT.run_bind, bindId, StateT.run_bind, bindId]
    have hst_a : ∀ m a, ((setTa a).run m).2.a = m.a := fun _ _ => rfl
    rw [hst_a, fetch_run_a, fetch_run_a, fetch_run_a]
  have h1pc : s1.2.pc = n.pc + 3 := by
    rw [← hs1, addr_pcM, fetch_run_pc, UInt16.add_assoc]; rfl
  have hlt3 : n.pc.toNat + 3 < 0x10000 := by
    have h3u : (3 : UInt16).toNat = 3 := rfl
    rw [← hml] at h3u; rw [h3u] at hst; exact hst.2.1
  have hge1 : n.pc + 1 ≥ 0x8000 := by
    apply UInt16.le_iff_toNat_le.mpr
    have : (0x8000 : UInt16).toNat = 0x8000 := rfl
    have : (1 : UInt16).toNat = 1 := rfl
    have : 2 ^ 16 = 65536 := rfl
    have : n.pc.toNat ≥ 0x8000 := hrom
    rw [UInt16.toNat_add]; omega
  have hge2 : n.pc + 2 ≥ 0x8000 := by
    apply UInt16.le_iff_toNat_le.mpr
    have : (0x8000 : UInt16).toNat = 0x8000 := rfl
    have : (2 : UInt16).toNat = 2 := rfl
    have : 2 ^ 16 = 65536 := rfl
    have : n.pc.toNat ≥ 0x8000 := hrom
    rw [UInt16.toNat_add]; omega
  have h1ta : s1.2.ta = romWordAt (n.pc + 1) := by
    rw [← hs1]; exact jump_base_ta_rom n hprg hge1 hge2
  have hex := exec_jsr_state s1.2
  obtain ⟨s2, hs2⟩ : ∃ s2, ((exec .JSR).run s1.2).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at hex
  have hnd2 : NmiDelayInv s2 := by
    rw [← hs2]; exact exec_nmiDelayInv .JSR s1.2 (by rw [← hs1]; exact addr_nmiDelayInv .abw _ (busRead_nmiDelayInv _ _ hnd))
  have hp2 := stackMatches_push2 n.ram n.s ((n.pc + 2) >>> 8).toUInt8 (n.pc + 2).toUInt8
    (curTemps ++ fs.flatMap Frame.bytes) hram hhead hlen hsm
  have hsub1 : s1.2.pc - 1 = n.pc + 2 := by
    rw [h1pc, show (3 : UInt16) = 2 + 1 from rfl, ← UInt16.add_assoc, UInt16.add_sub_cancel]
  have hsub_ret : (n.pc + 3) - 1 = n.pc + 2 := by
    rw [show (3 : UInt16) = 2 + 1 from rfl, ← UInt16.add_assoc, UInt16.add_sub_cancel]
  have hram2_eq : s2.ram =
      (n.ram.set! (stackAddr n.s &&& 0x7FF).toNat ((n.pc + 2) >>> 8).toUInt8).set!
        (stackAddr (n.s - 1) &&& 0x7FF).toNat (n.pc + 2).toUInt8 := by
    rw [hex.2.2.2.2, h1ram, h1s, hsub1]
  have hsz2 : s2.ram.size = 0x800 := by
    rw [hram2_eq, ByteArray.size_set!, ByteArray.size_set!]; exact hram
  have hs2_s : s2.s = n.s - 2 := by rw [hex.2.1, h1s]
  have hs2_a : s2.a = n.a := by rw [hex.2.2.1, h1a]
  have hs2_prg : s2.prg = smbPrg := by rw [hex.2.2.2.1, h1prg]
  let tgt : UInt16 := romWordAt (n.pc + 1)
  have hpc2 : s2.pc = tgt := by rw [hex.1, h1ta]
  rw [hs1, hs2]
  by_cases hje_tgt : tgt = 0x8E04
  · -- `jsr JumpEngine`
    have hje_raw : romWordAt (n.pc + 1) = 0x8E04 := hje_tgt
    simp only [hje_raw, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hnok hfok
    cases hsl : siteLength n.pc with
    | none => rw [hsl] at hnok; cases hnok.2
    | some len =>
      have hsite : (n.pc, len) ∈ dispatchSites.toList := siteLength_some_iff hsl
      have hsc := dispatchSites_cert hsite
      have h12 : shapeAt n.pc = some (1, 2) := hsc.2.2.2.2.2.1
      have hkd : k = 1 ∧ d = 2 := by
        have := hwf.1.symm.trans h12
        injection this with hp
        exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      rcases hkd with ⟨rfl, rfl⟩
      have hts_nil : curTemps = [] := by
        cases fs with
        | nil => exact False.elim hwf.2.2
        | cons f rest =>
          cases f with
          | disp _ _ _ _ => exact False.elim hwf.2.2
          | nmi _ _ _ _ _ => exact False.elim hwf.2.2
          | call _ _ _ _ => exact List.length_eq_zero_iff.mp (by have hl := hwf.2.2.1; change curTemps.length + 2 = 2 at hl; omega)
      subst hts_nil
      have hidx : n.a.toNat < len := hsites len hsite
      refine ⟨hs2_prg, hsz2, hnd2, ?_, 1, 2, [], Frame.disp n.pc len n.a.toNat 2 :: fs, ?_, ?_, ?_⟩
      · unfold FlagsHold; rw [hpc2, hje_tgt, je_cert_flags (by decide)]; dsimp only; rw [UInt8.and_zero, UInt8.and_zero]
      · unfold FramesWF
        refine ⟨by rw [hpc2, hje_tgt]; exact je_cert_shapes.1, by decide, ?_⟩
        simp only [hpc2, hje_tgt, show inJumpEngine 0x8E04 = true by decide, ↓reduceIte]
        refine ⟨trivial, trivial, n.pc, len, n.a.toNat, 2, fs, rfl, hsite, hidx, hwf.2.2, ?_⟩
        left; exact ⟨rfl, rfl, congrArg UInt8.toNat hs2_a⟩
      · rw [List.nil_append] at hp2
        rw [hram2_eq, hs2_s, List.nil_append, List.flatMap_cons, Frame.bytes]
        exact hp2.1
      · rw [List.nil_append] at hp2
        rw [hs2_s, List.nil_append, List.flatMap_cons, Frame.bytes]
        exact hp2.2
  · -- Ordinary `jsr target`
    have hnot : (romWordAt (n.pc + 1) == 0x8E04) = false := beq_false_of_ne hje_tgt
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, shapeIs, beq_iff_eq] at hnok hfok
    rcases hnje_edges with hbad | ⟨hnje_n, hnje_t⟩
    · exact (hje_tgt hbad).elim
    have hsh_t : shapeAt tgt = some (1, 2) := hnok.1
    have hsh_n : shapeAt (n.pc + 3) = some (k, d) := hnok.2
    refine ⟨hs2_prg, hsz2, hnd2, ?_, 1, 2, [], Frame.call (n.pc + 3) k d curTemps :: fs, ?_, ?_, ?_⟩
    · unfold FlagsHold; rw [hpc2]; dsimp only [tgt]; rw [hfok.1]; dsimp only; rw [UInt8.and_zero, UInt8.and_zero]
    · unfold FramesWF
      refine ⟨by rw [hpc2]; exact hsh_t, by decide, ?_⟩
      rw [hpc2, if_neg (by rw [hnje_t]; decide)]
      dsimp only [FramesTailWF]
      rw [if_pos (by decide : ((1 : UInt8) == 1) = true)]
      exact ⟨rfl, by decide, hsh_n, hnje_n, hwf.2.1, hfok.2, hwf.2.2⟩
    · rw [hram2_eq, hs2_s, List.nil_append, List.flatMap_cons, Frame.bytes, hsub_ret, List.append_assoc]
      exact hp2.1
    · rw [hs2_s, List.nil_append, List.flatMap_cons, Frame.bytes, hsub_ret, List.append_assoc]
      exact hp2.2

private theorem framesTailWF_push_temp {k d : UInt8} (hk : k ≤ 2) {v : UInt8}
    {ts : List UInt8} {fs : List Frame} (hd : d + 1 ≤ 4) (h : FramesTailWF k d ts fs) :
    FramesTailWF k (d + 1) (v :: ts) fs := by
  have hd0 : d ≤ 4 := by
    rcases (by decide : ∀ x : UInt8, x ≤ 2 → (x = 0 ∨ x = 1 ∨ x = 2)) k hk with rfl | rfl | rfl <;> cases fs with
    | nil => first | exact h.2 | exact False.elim h
    | cons f rest =>
      cases f with
      | disp _ _ _ _ => exact False.elim h
      | call _ _ _ _ => first | exact False.elim h | exact h.2.1
      | nmi _ _ _ _ _ => first | exact False.elim h | exact h.2.1
  have hd_le3 : d.toNat ≤ 3 := by
    have h0n : d.toNat ≤ (4 : UInt8).toNat := hd0
    have h1 : (d + 1).toNat ≤ (4 : UInt8).toNat := hd
    have h4u : (4 : UInt8).toNat = 4 := rfl
    have h1u : (1 : UInt8).toNat = 1 := rfl
    have h256 : 2 ^ 8 = 256 := rfl
    rw [h4u] at h0n h1
    rw [UInt8.toNat_add] at h1
    omega
  have hd1 : (d + 1).toNat = d.toNat + 1 := by
    have h1u : (1 : UInt8).toNat = 1 := rfl
    have h256 : 2 ^ 8 = 256 := rfl
    rw [UInt8.toNat_add]; omega
  rcases (by decide : ∀ x : UInt8, x ≤ 2 → (x = 0 ∨ x = 1 ∨ x = 2)) k hk with rfl | rfl | rfl <;> cases fs with
  | nil =>
    first
    | exact ⟨by simp [hd1, h.1], hd⟩
    | exact False.elim h
  | cons f rest =>
    cases f with
    | disp _ _ _ _ => exact False.elim h
    | call ret ck cd cts =>
      first
      | exact False.elim h
      | exact ⟨by simp [hd1, h.1], hd, h.2.2⟩
    | nmi p ret pk pd pts =>
      first
      | exact False.elim h
      | exact ⟨by simp [hd1, h.1], hd, h.2.2⟩

private theorem framesTailWF_pop_temp {k d : UInt8} (hk : k ≤ 2) (hd3 : 3 ≤ d.toNat)
    {ts : List UInt8} {fs : List Frame} (h : FramesTailWF k d ts fs) :
    ∃ (top : UInt8) (ts' : List UInt8), ts = top :: ts' ∧ FramesTailWF k (d - 1) ts' fs := by
  have hlt := d.toNat_lt
  have hsub1 : (d - 1).toNat = d.toNat - 1 := u8_sub1_toNat d (by omega)
  rcases (by decide : ∀ x : UInt8, x ≤ 2 → (x = 0 ∨ x = 1 ∨ x = 2)) k hk with rfl | rfl | rfl <;> cases fs with
  | nil =>
    first
    | exact False.elim h
    | cases ts with
      | nil => simp [FramesTailWF] at h; omega
      | cons top ts' =>
        have h1 : (top :: ts').length + 2 = d.toNat := h.1
        have h2 : d.toNat ≤ 4 := h.2
        refine ⟨top, ts', rfl, ?_⟩
        refine ⟨by simp [hsub1]; simp at h1; omega, ?_⟩
        change (d - 1).toNat ≤ 4; rw [hsub1]; omega
  | cons f rest =>
    cases f with
    | disp _ _ _ _ => exact False.elim h
    | call ret ck cd cts =>
      first
      | exact False.elim h
      | cases ts with
        | nil => simp [FramesTailWF] at h; omega
        | cons top ts' =>
          have h1 : (top :: ts').length + 2 = d.toNat := h.1
          have h2 : d.toNat ≤ 4 := h.2.1
          refine ⟨top, ts', rfl, ?_⟩
          refine ⟨by simp [hsub1]; simp at h1; omega, ?_, h.2.2⟩
          change (d - 1).toNat ≤ 4; rw [hsub1]; omega
    | nmi p ret pk pd pts =>
      first
      | exact False.elim h
      | cases ts with
        | nil => simp [FramesTailWF] at h; omega
        | cons top ts' =>
          have h1 : (top :: ts').length + 2 = d.toNat := h.1
          have h2 : d.toNat ≤ 4 := h.2.1
          refine ⟨top, ts', rfl, ?_⟩
          refine ⟨by simp [hsub1]; simp at h1; omega, ?_, h.2.2⟩
          change (d - 1).toNat ≤ 4; rw [hsub1]; omega

private theorem pha_php_preNmi (n : Nes)
    (hprg : n.prg = smbPrg) (hram : n.ram.size = 0x800) (hnd : NmiDelayInv n)
    (hfl : FlagsHold n) (hnje : inJumpEngine n.pc = false)
    (hmn : staticMn n.pc = .PHA ∨ staticMn n.pc = .PHP)
    (hhead : 1 ≤ n.s.toNat)
    (k d : UInt8) (curTemps : List UInt8) (fs : List Frame)
    (hwf : FramesWF n n.pc k d curTemps fs)
    (hsm : StackMatches n.ram n.s (curTemps ++ fs.flatMap Frame.bytes))
    (hlen : n.s.toNat + (curTemps ++ fs.flatMap Frame.bytes).length ≤ 0xFF) :
    let opc := (fetch.run n).1
    PreNmiInv ((do let _ ← fetch; addr opTable[opc.toNat]!.2; exec opTable[opc.toNat]!.1).run n).2 := by
  have hrom := shapeAt_rom hwf.1 hwf.2.1
  have hf := fetch_eq_romByteAt n hrom hprg
  have hmn_op : opTable[(fetch.run n).1.toNat]!.1 = .PHA ∨ opTable[(fetch.run n).1.toNat]!.1 = .PHP := by
    rw [hf]; exact hmn
  have hod : opTable[(fetch.run n).1.toNat]!.2 = .imp := pha_php_mode _ hmn_op
  have hmd : staticMode n.pc = .imp := by rw [hf] at hod; exact hod
  have hst := shapeAt_nodeStaticOk hwf.1 hwf.2.1
  have hnje_edges := hst.2.2.2.2.2.2.2.2.2.2.2.2 hnje
  have hnok := shapeAt_nodeShapeOk hwf.1
  have hfok := shapeAt_nodeFlagsOk hwf.1
  have h60 : n.pc ≠ 0x8E16 := fun hi => by
    rw [hi] at hnje; cases (by decide : inJumpEngine 0x8E16 = true).symm.trans hnje
  unfold nodeShapeOk at hnok
  rw [ite_false_eq _ (beq_false_of_ne h60)] at hnok
  unfold nodeFlagsOk at hfok
  rw [ite_false_eq _ (beq_false_of_ne h60)] at hfok
  rw [FramesWF] at hwf
  simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hwf
  dsimp only
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId]
  obtain ⟨s1, hs1⟩ : ∃ s1, (addr .imp).run (fetch.run n).2 = s1 := ⟨_, rfl⟩
  have h1prg : s1.2.prg = smbPrg := by rw [← hs1, addr_prg, fetch_run_prg, hprg]
  have h1ram : s1.2.ram = n.ram := by rw [← hs1, addr_run_ram, fetch_run_ram]
  have h1s : s1.2.s = n.s := by rw [← hs1, addr_spM .imp, fetch_run_s]
  have h1p : s1.2.p = n.p := by rw [← hs1, addr_run_p, fetch_run_p]
  have h1pc : s1.2.pc = n.pc + 1 := by
    have := addr_pcM .imp (fetch.run n).2
    rw [fetch_run_pc, show modePcDelta .imp = 0 from rfl, UInt16.add_zero] at this
    rw [← hs1]; exact this
  rcases hmn with hmn1 | hmn1
  · have hop : opTable[(fetch.run n).1.toNat]!.1 = .PHA := by rw [hf]; exact hmn1
    rw [hop, hod, hs1]
    have hlin : LinearMn .PHA = true := rfl
    have hbrf : BranchMn .PHA = false := rfl
    rw [hmn1, hmd] at hnje_edges
    simp only [hbrf, show (Mn.PHA == .JMP && Mode.imp != .ind) = false from rfl,
      show (Mn.PHA == .JSR) = false from rfl, hlin, show modeLength .imp = 1 from rfl,
      Bool.false_eq_true, ↓reduceIte] at hnje_edges
    rw [hmn1] at hnok hfok
    dsimp only [branchFlag] at hnok hfok
    simp only [hmd, modeLength, shapeIs, beq_iff_eq] at hnok hfok
    have hsh_n : shapeAt (n.pc + 1) = some (k, d + 1) := hnok
    have hd4 : d + 1 ≤ 4 := (shapeAt_nodeStaticOk hsh_n hwf.2.1).2.2.1
    have hst_ex := exec_pha_state s1.2
    have hlt2 : stackAddr n.s < 0x2000 := stackAddr_lt_2000 n.s
    obtain ⟨s2, hs2⟩ : ∃ s2, ((exec .PHA).run s1.2).2 = s2 := ⟨_, rfl⟩
    rw [hs2] at hst_ex
    have hnd2 : NmiDelayInv s2 := by
      rw [← hs2]; exact exec_nmiDelayInv .PHA s1.2 (by rw [← hs1]; exact addr_nmiDelayInv .imp _ (busRead_nmiDelayInv _ _ hnd))
    have hram2 : s2.ram = n.ram.set! (stackAddr n.s &&& 0x7FF).toNat s1.2.a := by
      rw [hst_ex, rawWrite_ram]; simp only [h1s, hlt2, ↓reduceIte, h1ram]
    have hsz2 : s2.ram.size = 0x800 := by
      rw [hram2, ByteArray.size_set!]; exact hram
    have hs2_s : s2.s = n.s - 1 := by
      rw [hst_ex, rawWrite_s]; simp [h1s]
    have hs2_p : s2.p = n.p := by
      rw [hst_ex, rawWrite_p]; exact h1p
    have hs2_pc : s2.pc = n.pc + 1 := by
      rw [hst_ex, rawWrite_pc]; exact h1pc
    have hs2_prg : s2.prg = smbPrg := by
      rw [hst_ex, rawWrite_prg]; exact h1prg
    have hp1 := stackMatches_push1 n.ram n.s s1.2.a (curTemps ++ fs.flatMap Frame.bytes) hram hhead hlen hsm
    rw [hs2]
    refine ⟨hs2_prg, hsz2, hnd2, ?_, k, d + 1, s1.2.a :: curTemps, fs, ?_, ?_, ?_⟩
    · unfold FlagsHold; rw [hs2_pc, hs2_p]
      exact flagsImplied_sound (by dsimp only [flagsLinear, flagPreserving] at hfok; exact hfok) hfl
    · unfold FramesWF
      refine ⟨by rw [hs2_pc]; exact hsh_n, hwf.2.1, ?_⟩
      simp only [hs2_pc, hnje_edges, Bool.false_eq_true, ↓reduceIte]
      exact framesTailWF_push_temp hwf.2.1 hd4 hwf.2.2
    · rw [hram2, hs2_s]; exact hp1.1
    · rw [hs2_s]; exact hp1.2
  · have hop : opTable[(fetch.run n).1.toNat]!.1 = .PHP := by rw [hf]; exact hmn1
    rw [hop, hod, hs1]
    have hlin : LinearMn .PHP = true := rfl
    have hbrf : BranchMn .PHP = false := rfl
    rw [hmn1, hmd] at hnje_edges
    simp only [hbrf, show (Mn.PHP == .JMP && Mode.imp != .ind) = false from rfl,
      show (Mn.PHP == .JSR) = false from rfl, hlin, show modeLength .imp = 1 from rfl,
      Bool.false_eq_true, ↓reduceIte] at hnje_edges
    rw [hmn1] at hnok hfok
    dsimp only [branchFlag] at hnok hfok
    simp only [hmd, modeLength, shapeIs, beq_iff_eq] at hnok hfok
    have hsh_n : shapeAt (n.pc + 1) = some (k, d + 1) := hnok
    have hd4 : d + 1 ≤ 4 := (shapeAt_nodeStaticOk hsh_n hwf.2.1).2.2.1
    have hst_ex := exec_php_state s1.2
    have hlt2 : stackAddr n.s < 0x2000 := stackAddr_lt_2000 n.s
    let pv := s1.2.p ||| Flag.B ||| Flag.U
    obtain ⟨s2, hs2⟩ : ∃ s2, ((exec .PHP).run s1.2).2 = s2 := ⟨_, rfl⟩
    rw [hs2] at hst_ex
    have hnd2 : NmiDelayInv s2 := by
      rw [← hs2]; exact exec_nmiDelayInv .PHP s1.2 (by rw [← hs1]; exact addr_nmiDelayInv .imp _ (busRead_nmiDelayInv _ _ hnd))
    have hram2 : s2.ram = n.ram.set! (stackAddr n.s &&& 0x7FF).toNat pv := by
      rw [hst_ex, rawWrite_ram]; simp only [h1s, hlt2, ↓reduceIte, h1ram]; rfl
    have hsz2 : s2.ram.size = 0x800 := by
      rw [hram2, ByteArray.size_set!]; exact hram
    have hs2_s : s2.s = n.s - 1 := by
      rw [hst_ex, rawWrite_s]; simp [h1s]
    have hs2_p : s2.p = n.p := by
      rw [hst_ex, rawWrite_p]; exact h1p
    have hs2_pc : s2.pc = n.pc + 1 := by
      rw [hst_ex, rawWrite_pc]; exact h1pc
    have hs2_prg : s2.prg = smbPrg := by
      rw [hst_ex, rawWrite_prg]; exact h1prg
    have hp1 := stackMatches_push1 n.ram n.s pv (curTemps ++ fs.flatMap Frame.bytes) hram hhead hlen hsm
    rw [hs2]
    refine ⟨hs2_prg, hsz2, hnd2, ?_, k, d + 1, pv :: curTemps, fs, ?_, ?_, ?_⟩
    · unfold FlagsHold; rw [hs2_pc, hs2_p]
      exact flagsImplied_sound (by dsimp only [flagsLinear, flagPreserving] at hfok; exact hfok) hfl
    · unfold FramesWF
      refine ⟨by rw [hs2_pc]; exact hsh_n, hwf.2.1, ?_⟩
      simp only [hs2_pc, hnje_edges, Bool.false_eq_true, ↓reduceIte]
      exact framesTailWF_push_temp hwf.2.1 hd4 hwf.2.2
    · rw [hram2, hs2_s]; exact hp1.1
    · rw [hs2_s]; exact hp1.2

private theorem pla_plp_preNmi (n : Nes)
    (hprg : n.prg = smbPrg) (hram : n.ram.size = 0x800) (hnd : NmiDelayInv n)
    (hnje : inJumpEngine n.pc = false)
    (hmn : staticMn n.pc = .PLA ∨ staticMn n.pc = .PLP)
    (k d : UInt8) (curTemps : List UInt8) (fs : List Frame)
    (hwf : FramesWF n n.pc k d curTemps fs)
    (hsm : StackMatches n.ram n.s (curTemps ++ fs.flatMap Frame.bytes))
    (hlen : n.s.toNat + (curTemps ++ fs.flatMap Frame.bytes).length ≤ 0xFF) :
    let opc := (fetch.run n).1
    PreNmiInv ((do let _ ← fetch; addr opTable[opc.toNat]!.2; exec opTable[opc.toNat]!.1).run n).2 := by
  have hrom := shapeAt_rom hwf.1 hwf.2.1
  have hf := fetch_eq_romByteAt n hrom hprg
  have hmn_op : opTable[(fetch.run n).1.toNat]!.1 = .PLA ∨ opTable[(fetch.run n).1.toNat]!.1 = .PLP := by
    rw [hf]; exact hmn
  have hod : opTable[(fetch.run n).1.toNat]!.2 = .imp := pla_plp_mode _ hmn_op
  have hmd : staticMode n.pc = .imp := by rw [hf] at hod; exact hod
  have hst := shapeAt_nodeStaticOk hwf.1 hwf.2.1
  have hnje_edges := hst.2.2.2.2.2.2.2.2.2.2.2.2 hnje
  have hnok := shapeAt_nodeShapeOk hwf.1
  have hfok := shapeAt_nodeFlagsOk hwf.1
  have h60 : n.pc ≠ 0x8E16 := fun hi => by
    rw [hi] at hnje; cases (by decide : inJumpEngine 0x8E16 = true).symm.trans hnje
  have hnot_je_range : (decide (0x8E04 ≤ n.pc) && decide (n.pc < 0x8E16)) = false := by
    unfold inJumpEngine at hnje
    cases h : (decide (0x8E04 ≤ n.pc) && decide (n.pc < 0x8E16))
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hle : (0x8E04 ≤ n.pc && n.pc ≤ 0x8E16) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h.1, UInt16.le_of_lt h.2⟩
      rw [hle] at hnje; cases hnje
  unfold nodeShapeOk at hnok
  rw [ite_false_eq _ (beq_false_of_ne h60)] at hnok
  unfold nodeFlagsOk at hfok
  rw [ite_false_eq _ (beq_false_of_ne h60)] at hfok
  rw [FramesWF] at hwf
  simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hwf
  dsimp only
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId]
  obtain ⟨s1, hs1⟩ : ∃ s1, (addr .imp).run (fetch.run n).2 = s1 := ⟨_, rfl⟩
  have h1prg : s1.2.prg = smbPrg := by rw [← hs1, addr_prg, fetch_run_prg, hprg]
  have h1ram : s1.2.ram = n.ram := by rw [← hs1, addr_run_ram, fetch_run_ram]
  have h1s : s1.2.s = n.s := by rw [← hs1, addr_spM .imp, fetch_run_s]
  have h1pc : s1.2.pc = n.pc + 1 := by
    have := addr_pcM .imp (fetch.run n).2
    rw [fetch_run_pc, show modePcDelta .imp = 0 from rfl, UInt16.add_zero] at this
    rw [← hs1]; exact this
  rcases hmn with hmn1 | hmn1
  · have hop : opTable[(fetch.run n).1.toNat]!.1 = .PLA := by rw [hf]; exact hmn1
    rw [hop, hod, hs1]
    have hlin : LinearMn .PLA = true := rfl
    have hbrf : BranchMn .PLA = false := rfl
    rw [hmn1, hmd] at hnje_edges
    simp only [hbrf, show (Mn.PLA == .JMP && Mode.imp != .ind) = false from rfl,
      show (Mn.PLA == .JSR) = false from rfl, hlin, show modeLength .imp = 1 from rfl,
      Bool.false_eq_true, ↓reduceIte] at hnje_edges
    rw [hmn1] at hnok hfok
    dsimp only [branchFlag] at hnok hfok
    simp only [hmd, modeLength, hnot_je_range, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq,
      shapeIs, beq_iff_eq] at hnok hfok
    have hd3 : 3 ≤ d.toNat := by
      have hd2 : (2 : UInt8) < d := hnok.1
      change 2 < d.toNat at hd2; omega
    have hsh_n : shapeAt (n.pc + 1) = some (k, d - 1) := hnok.2
    obtain ⟨top, ts', rfl, htail'⟩ := framesTailWF_pop_temp hwf.2.1 hd3 hwf.2.2
    have hpop := stackMatches_pop1 hlen hsm
    have hex := exec_pla_state s1.2
    obtain ⟨s2, hs2⟩ : ∃ s2, ((exec .PLA).run s1.2).2 = s2 := ⟨_, rfl⟩
    rw [hs2] at hex
    have hnd2 : NmiDelayInv s2 := by
      rw [← hs2]; exact exec_nmiDelayInv .PLA s1.2 (by rw [← hs1]; exact addr_nmiDelayInv .imp _ (busRead_nmiDelayInv _ _ hnd))
    have hs2_pc : s2.pc = n.pc + 1 := by rw [hex.1, h1pc]
    have hs2_s : s2.s = n.s + 1 := by rw [hex.2.1, h1s]
    have hram2 : s2.ram = n.ram := by rw [hex.2.2.2.2.1, h1ram]
    have hs2_prg : s2.prg = smbPrg := by rw [hex.2.2.2.2.2, h1prg]
    rw [hs2]
    refine ⟨hs2_prg, by rw [hram2]; exact hram, hnd2, ?_, k, d - 1, ts', fs, ?_, ?_, ?_⟩
    · unfold FlagsHold; rw [hs2_pc]
      exact flagsImplied_sound (by dsimp only [flagsLinear, flagPreserving] at hfok; exact hfok)
        (by rw [UInt8.and_zero, UInt8.and_zero])
    · unfold FramesWF
      refine ⟨by rw [hs2_pc]; exact hsh_n, hwf.2.1, ?_⟩
      simp only [hs2_pc, hnje_edges, Bool.false_eq_true, ↓reduceIte]; exact htail'
    · rw [hram2, hs2_s]; exact hpop.2.1
    · rw [hs2_s]; exact hpop.2.2
  · have hop : opTable[(fetch.run n).1.toNat]!.1 = .PLP := by rw [hf]; exact hmn1
    rw [hop, hod, hs1]
    have hlin : LinearMn .PLP = true := rfl
    have hbrf : BranchMn .PLP = false := rfl
    rw [hmn1, hmd] at hnje_edges
    simp only [hbrf, show (Mn.PLP == .JMP && Mode.imp != .ind) = false from rfl,
      show (Mn.PLP == .JSR) = false from rfl, hlin, show modeLength .imp = 1 from rfl,
      Bool.false_eq_true, ↓reduceIte] at hnje_edges
    rw [hmn1] at hnok hfok
    dsimp only [branchFlag] at hnok hfok
    simp only [hmd, modeLength, hnot_je_range, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq,
      shapeIs, beq_iff_eq] at hnok hfok
    have hd3 : 3 ≤ d.toNat := by
      have hd2 : (2 : UInt8) < d := hnok.1
      change 2 < d.toNat at hd2; omega
    have hsh_n : shapeAt (n.pc + 1) = some (k, d - 1) := hnok.2
    obtain ⟨top, ts', rfl, htail'⟩ := framesTailWF_pop_temp hwf.2.1 hd3 hwf.2.2
    have hpop := stackMatches_pop1 hlen hsm
    have hex := exec_plp_state s1.2
    obtain ⟨s2, hs2⟩ : ∃ s2, ((exec .PLP).run s1.2).2 = s2 := ⟨_, rfl⟩
    rw [hs2] at hex
    have hnd2 : NmiDelayInv s2 := by
      rw [← hs2]; exact exec_nmiDelayInv .PLP s1.2 (by rw [← hs1]; exact addr_nmiDelayInv .imp _ (busRead_nmiDelayInv _ _ hnd))
    have hs2_pc : s2.pc = n.pc + 1 := by rw [hex.1, h1pc]
    have hs2_s : s2.s = n.s + 1 := by rw [hex.2.1, h1s]
    have hram2 : s2.ram = n.ram := by rw [hex.2.2.1, h1ram]
    have hs2_prg : s2.prg = smbPrg := by rw [hex.2.2.2, h1prg]
    rw [hs2]
    refine ⟨hs2_prg, by rw [hram2]; exact hram, hnd2, ?_, k, d - 1, ts', fs, ?_, ?_, ?_⟩
    · unfold FlagsHold; rw [hs2_pc]
      exact flagsImplied_sound (by dsimp only [flagsLinear, flagPreserving] at hfok; exact hfok)
        (by rw [UInt8.and_zero, UInt8.and_zero])
    · unfold FramesWF
      refine ⟨by rw [hs2_pc]; exact hsh_n, hwf.2.1, ?_⟩
      simp only [hs2_pc, hnje_edges, Bool.false_eq_true, ↓reduceIte]; exact htail'
    · rw [hram2, hs2_s]; exact hpop.2.1
    · rw [hs2_s]; exact hpop.2.2

private theorem txs_preNmi (n : Nes)
    (hprg : n.prg = smbPrg) (hram : n.ram.size = 0x800) (hnd : NmiDelayInv n)
    (hfl : FlagsHold n) (hnje : inJumpEngine n.pc = false) (hmn : staticMn n.pc = .TXS)
    (k d : UInt8) (curTemps : List UInt8) (fs : List Frame)
    (hwf : FramesWF n n.pc k d curTemps fs) :
    let opc := (fetch.run n).1
    PreNmiInv ((do let _ ← fetch; addr opTable[opc.toNat]!.2; exec opTable[opc.toNat]!.1).run n).2 := by
  have hst := shapeAt_nodeStaticOk hwf.1 hwf.2.1
  have hpc : n.pc = 0x8009 := hst.2.2.2.2.2.2.2.2.2.1 hmn
  have hrom := shapeAt_rom hwf.1 hwf.2.1
  have hf := fetch_eq_romByteAt n hrom hprg
  have hb9a : romByteAt 0x8009 = 0x9A := staticStack_cert_shapes.2.1
  have hop : opTable[(fetch.run n).1.toNat]! = (.TXS, .imp) := by rw [hf, hpc, hb9a]; rfl
  have h12 : shapeAt 0x8009 = some (0, 2) := staticStack_cert_shapes.1
  have hkd : k = 0 ∧ d = 2 := by
    have := (hpc ▸ hwf.1).symm.trans h12
    injection this with hp
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  rcases hkd with ⟨rfl, rfl⟩
  have hnje_edges := hst.2.2.2.2.2.2.2.2.2.2.2.2 hnje
  have hnok := shapeAt_nodeShapeOk hwf.1
  have hfok := shapeAt_nodeFlagsOk hwf.1
  unfold FlagsHold at hfl
  rw [hpc] at hnok hfok hnje_edges hmn hfl
  unfold nodeShapeOk at hnok
  simp only [show ((0x8009 : UInt16) == 0x8E16) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hnok
  rw [hmn] at hnok; dsimp only [branchFlag] at hnok
  unfold nodeFlagsOk at hfok
  simp only [show ((0x8009 : UInt16) == 0x8E16) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hfok
  rw [hmn] at hfok; dsimp only [branchFlag] at hfok
  rw [hmn] at hnje_edges
  have hmd : staticMode 0x8009 = .imp := by change (opTable[(romByteAt 0x8009).toNat]!).2 = .imp; rw [hb9a]; rfl
  have hbrf : BranchMn .TXS = false := rfl
  have hlin : LinearMn .TXS = true := rfl
  simp only [hbrf, hmd, modeLength, hlin, ↓reduceIte] at hnje_edges
  simp only [hmd, modeLength, beq_self_eq_true, Bool.true_and, shapeIs, beq_iff_eq] at hnok hfok
  have hsh_n : shapeAt 0x800A = some (0, 2) := hnok
  dsimp only; rw [hop]; dsimp only
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId]
  obtain ⟨s1, hs1⟩ : ∃ s1, (addr .imp).run (fetch.run n).2 = s1 := ⟨_, rfl⟩
  have h1prg : s1.2.prg = smbPrg := by rw [← hs1, addr_prg, fetch_run_prg, hprg]
  have h1ram : s1.2.ram = n.ram := by rw [← hs1, addr_run_ram, fetch_run_ram]
  have h1p : s1.2.p = n.p := by rw [← hs1, addr_run_p, fetch_run_p]
  have h1pc : s1.2.pc = 0x800A := by
    have := addr_pcM .imp (fetch.run n).2
    rw [fetch_run_pc, hpc, show modePcDelta .imp = 0 from rfl, UInt16.add_zero] at this
    rw [← hs1]; exact this
  obtain ⟨s2, hs2⟩ : ∃ s2, ((exec .TXS).run s1.2).2 = s2 := ⟨_, rfl⟩
  have hnd2 : NmiDelayInv s2 := by
    rw [← hs2]; exact exec_nmiDelayInv .TXS s1.2 (by rw [← hs1]; exact addr_nmiDelayInv .imp _ (busRead_nmiDelayInv _ _ hnd))
  have hex_pc : s2.pc = 0x800A := by
    have : ∀ m : Nes, ((exec Mn.TXS).run m).2.pc = m.pc := fun _ => rfl
    rw [← hs2, this, h1pc]
  have hex_ram : s2.ram = n.ram := by
    have : ∀ m : Nes, ((exec Mn.TXS).run m).2.ram = m.ram := fun _ => rfl
    rw [← hs2, this, h1ram]
  have hex_p : s2.p = n.p := by
    have : ∀ m : Nes, ((exec Mn.TXS).run m).2.p = m.p := fun _ => rfl
    rw [← hs2, this, h1p]
  have hex_prg : s2.prg = smbPrg := by rw [← hs2, exec_prg, h1prg]
  rw [hs1, hs2]
  refine ⟨hex_prg, by rw [hex_ram]; exact hram, hnd2, ?_, 0, 2, [], [], ?_, trivial, ?_⟩
  · unfold FlagsHold; rw [hex_pc, hex_p]
    exact flagsImplied_sound (by dsimp only [flagsLinear, flagPreserving] at hfok; exact hfok) hfl
  · unfold FramesWF
    refine ⟨by rw [hex_pc]; exact hsh_n, by decide, ?_⟩
    have h0a : inJumpEngine 0x800A = false := by decide
    simp only [hex_pc, h0a, Bool.false_eq_true, ↓reduceIte, FramesTailWF, List.length_nil]
    exact ⟨rfl, by decide⟩
  · simp only [List.nil_append, List.flatMap_nil, List.length_nil, Nat.add_zero]
    have := s2.s.toNat_lt; omega

private theorem nonstack_linear_partition (mn : Mn) (h : NonStackLinearMn mn = true) :
    RoutePureMn mn = true ∨ RouteStoreMn mn = true ∨ RouteRmwMn mn = true := by
  cases mn <;>
    simp only [NonStackLinearMn, OfficialMn, LinearMn, Bool.and_true, Bool.and_false] at h
  all_goals try cases h
  case STA | STX | STY => exact Or.inr (Or.inl rfl)
  case ASL | LSR | ROL | ROR | INC | DEC => exact Or.inr (Or.inr rfl)
  all_goals exact Or.inl rfl

private theorem mode_delta_add_one (md : Mode) : 1 + modePcDelta md = modeLength md := by
  cases md <;> rfl

private theorem mode_eq_imm_of_beq {m : Mode} (h : (m == .imm) = true) : m = .imm := by
  cases m <;> first | rfl | exact absurd h (by decide)

private theorem nonstack_mn_props (mn : Mn) (h : NonStackLinearMn mn = true) :
    LinearMn mn = true ∧ BranchMn mn = false ∧ branchFlag mn = none ∧
    (mn == .JMP) = false ∧ (mn == .JSR) = false := by
  cases mn <;> first | exact absurd h (by decide) | exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem routeStore_mn_props (mn : Mn) (h : RouteStoreMn mn = true) :
    writesMemMn mn = true ∧ mn ≠ .PHA ∧ mn ≠ .PHP ∧ mn ≠ .JSR := by
  cases mn
  case STA | STX | STY | SAX => refine ⟨rfl, ?_, ?_, ?_⟩ <;> intro c <;> cases c
  all_goals exact absurd h (by decide)

private theorem routeRmw_mn_props (mn : Mn) (h : RouteRmwMn mn = true) :
    writesMemMn mn = true ∧ mn ≠ .PHA ∧ mn ≠ .PHP ∧ mn ≠ .JSR := by
  cases mn
  case ASL | LSR | ROL | ROR | INC | DEC => refine ⟨rfl, ?_, ?_, ?_⟩ <;> intro c <;> cases c
  all_goals exact absurd h (by decide)

private theorem routeRmw_exec_ram (mn : Mn) (hr : RouteRmwMn mn = true) (s : Nes) :
    ∃ f : UInt8 → Bool → UInt8 × Option Bool,
      ((exec mn).run s).2.ram = ((NesMario.rmw f).run s).2.ram := by
  cases mn
  case ASL => exact ⟨fun m c => let (r, c) := aslF m c; (r, some c),
      by unfold exec; rw [StateT.run_bind, StateT.run_get, pureId, bindId]⟩
  case LSR => exact ⟨fun m c => let (r, c) := lsrF m c; (r, some c),
      by unfold exec; rw [StateT.run_bind, StateT.run_get, pureId, bindId]⟩
  case ROL => exact ⟨fun m c => let (r, c) := rolF m c; (r, some c),
      by unfold exec; rw [StateT.run_bind, StateT.run_get, pureId, bindId]⟩
  case ROR => exact ⟨fun m c => let (r, c) := rorF m c; (r, some c),
      by unfold exec; rw [StateT.run_bind, StateT.run_get, pureId, bindId]⟩
  case INC => exact ⟨fun m _ => (m + 1, none),
      by unfold exec; rw [StateT.run_bind, StateT.run_get, pureId, bindId]⟩
  case DEC => exact ⟨fun m _ => (m - 1, none),
      by unfold exec; rw [StateT.run_bind, StateT.run_get, pureId, bindId]⟩
  all_goals exact absurd hr (by decide)

private theorem nonstack_nodeOk_extract {pc : UInt16} {k d : UInt8}
    (hnok : nodeShapeOk pc k d = true) (hfok : nodeFlagsOk pc = true)
    (h60 : pc ≠ 0x8E16) (hlin : NonStackLinearMn (staticMn pc) = true) :
    shapeIs (pc + modeLength (staticMode pc)) k d = true ∧
    flagsImplied (flagsLinear (staticMn pc) (staticMode pc) (romByteAt (pc + 1)) (flagsAt pc))
      (flagsAt (pc + modeLength (staticMode pc))) = true := by
  have hmp := nonstack_mn_props (staticMn pc) hlin
  unfold nodeShapeOk at hnok
  rw [ite_false_eq _ (beq_false_of_ne h60), hmp.2.2.1] at hnok
  dsimp only at hnok
  unfold nodeFlagsOk at hfok
  rw [ite_false_eq _ (beq_false_of_ne h60), hmp.2.2.1] at hfok
  dsimp only at hfok
  generalize staticMn pc = m at hlin hnok hfok ⊢
  refine ⟨?_, ?_⟩
  · split at hnok <;> first | exact absurd hlin (by decide) | exact hnok
  · split at hfok <;> first | exact absurd hlin (by decide) | exact hfok

private theorem nonstack_linear_preNmi (n : Nes)
    (hprg : n.prg = smbPrg) (hram : n.ram.size = 0x800) (hnd : NmiDelayInv n)
    (hfl : FlagsHold n) (hnje : inJumpEngine n.pc = false)
    (hlin : NonStackLinearMn (staticMn n.pc) = true)
    (hstore_nl : writesMemMn (staticMn n.pc) = true → staticMn n.pc ≠ .PHA →
      staticMn n.pc ≠ .PHP → staticMn n.pc ≠ .JSR →
      NotLiveStackAddr n.s ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta)
    (k d : UInt8) (curTemps : List UInt8) (fs : List Frame)
    (hwf : FramesWF n n.pc k d curTemps fs)
    (hsm : StackMatches n.ram n.s (curTemps ++ fs.flatMap Frame.bytes))
    (hlen : n.s.toNat + (curTemps ++ fs.flatMap Frame.bytes).length ≤ 0xFF) :
    let opc := (fetch.run n).1
    PreNmiInv ((do let _ ← fetch; addr opTable[opc.toNat]!.2; exec opTable[opc.toNat]!.1).run n).2 := by
  have hrom := shapeAt_rom hwf.1 hwf.2.1
  have hf := fetch_eq_romByteAt n hrom hprg
  let mn := staticMn n.pc
  let md := staticMode n.pc
  have hop : opTable[(fetch.run n).1.toNat]!.1 = mn := hf ▸ rfl
  have hod : opTable[(fetch.run n).1.toNat]!.2 = md := hf ▸ rfl
  have hmp := nonstack_mn_props (staticMn n.pc) hlin
  have hlin_core : LinearMn mn = true := hmp.1
  have hbrf_s : BranchMn (staticMn n.pc) = false := hmp.2.1
  have hjmpf_s : (staticMn n.pc == .JMP && staticMode n.pc != .ind) = false := by rw [hmp.2.2.2.1, Bool.false_and]
  have hjsrf_s : (staticMn n.pc == .JSR) = false := hmp.2.2.2.2
  have hlin_s : LinearMn (staticMn n.pc) = true := hmp.1
  have hst := shapeAt_nodeStaticOk hwf.1 hwf.2.1
  have hnje_edges := hst.2.2.2.2.2.2.2.2.2.2.2.2 hnje
  simp only [hbrf_s, hjmpf_s, hjsrf_s, Bool.false_eq_true, ↓reduceIte, hlin_s] at hnje_edges
  have h60 : n.pc ≠ 0x8E16 := fun hi => by
    rw [hi] at hnje; cases (by decide : inJumpEngine 0x8E16 = true).symm.trans hnje
  have hext := nonstack_nodeOk_extract (shapeAt_nodeShapeOk hwf.1) (shapeAt_nodeFlagsOk hwf.1) h60 hlin
  have hmatch_s : shapeAt (n.pc + modeLength md) = some (k, d) := by
    have hm_s := hext.1
    simp only [shapeIs, beq_iff_eq] at hm_s
    exact hm_s
  have hmatch_fl : flagsImplied (flagsLinear mn md (romByteAt (n.pc + 1)) (flagsAt n.pc))
      (flagsAt (n.pc + modeLength md)) = true := hext.2
  rw [FramesWF] at hwf
  simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hwf
  dsimp only; rw [hop, hod, StateT.run_bind, bindId, StateT.run_bind, bindId]
  obtain ⟨s1, hs1⟩ : ∃ s1, (addr md).run (fetch.run n).2 = s1 := ⟨_, rfl⟩
  have h1prg : s1.2.prg = smbPrg := by rw [← hs1, addr_prg, fetch_run_prg, hprg]
  have h1ram : s1.2.ram = n.ram := by rw [← hs1, addr_run_ram, fetch_run_ram]
  have h1s : s1.2.s = n.s := by rw [← hs1, addr_spM md, fetch_run_s]
  have h1p : s1.2.p = n.p := by rw [← hs1, addr_run_p, fetch_run_p]
  have h1pc : s1.2.pc = n.pc + modeLength md := by
    have := addr_pcM md (fetch.run n).2
    rw [fetch_run_pc, UInt16.add_assoc, mode_delta_add_one] at this
    rw [← hs1]; exact this
  have hnd2 : NmiDelayInv ((exec mn).run s1.2).2 :=
    exec_nmiDelayInv mn s1.2 (by rw [← hs1]; exact addr_nmiDelayInv md _ (busRead_nmiDelayInv _ _ hnd))
  have hs2_pc : ((exec mn).run s1.2).2.pc = n.pc + modeLength md := by
    rw [exec_pc_linear mn hlin_core s1.2, UInt16.add_zero, h1pc]
  have hs2_s : ((exec mn).run s1.2).2.s = n.s := by
    rw [exec_nonstack_linear_s mn hlin s1.2, h1s]
  have hs2_prg : ((exec mn).run s1.2).2.prg = smbPrg := by rw [exec_prg, h1prg]
  have hram2_sz : ((exec mn).run s1.2).2.ram.size = 0x800 := by
    rw [exec_ramSize, h1ram, hram]
  have hsm2 : StackMatches ((exec mn).run s1.2).2.ram n.s (curTemps ++ fs.flatMap Frame.bytes) := by
    rcases nonstack_linear_partition mn hlin with hp | hs | hr
    · rw [exec_ram_of_routePure mn hp s1.2, h1ram]; exact hsm
    · have hps := routeStore_mn_props mn hs
      have hnol : NotLiveStackAddr n.s s1.2.ta := by
        rw [← hs1]; exact hstore_nl hps.1 hps.2.1 hps.2.2.1 hps.2.2.2
      rw [exec_ram_store_of_routeStore s1.2 mn hs, ← h1s]
      exact stackMatches_rawWrite_of_not_live s1.2 s1.2.ta (storeRouteValue mn s1.2)
        (curTemps ++ fs.flatMap Frame.bytes) (by rw [h1ram, hram]) (by rw [h1s]; exact hlen)
        (by rw [h1s]; exact hnol) (by rw [h1ram, h1s]; exact hsm)
    · have hpr := routeRmw_mn_props mn hr
      have hnol : NotLiveStackAddr n.s s1.2.ta := by
        rw [← hs1]; exact hstore_nl hpr.1 hpr.2.1 hpr.2.2.1 hpr.2.2.2
      obtain ⟨f, hrf⟩ := routeRmw_exec_ram mn hr s1.2
      rw [hrf, rmw_ram_eq f s1.2 (by rw [h1ram, hram]), h1ram]
      by_cases hta : s1.2.ta < 0x2000
      · simp only [hta, ↓reduceIte]
        have hi : (s1.2.ta &&& 0x7FF).toNat < 0x800 := by
          change s1.2.ta.toNat &&& 0x7FF < 0x800
          have : s1.2.ta.toNat &&& 0x7FF ≤ 0x7FF := Nat.and_le_right
          omega
        exact stackMatches_set_ne n.ram (curTemps ++ fs.flatMap Frame.bytes) n.s hram hlen
          (s1.2.ta &&& 0x7FF).toNat hi _ (fun ⟨h1, h2⟩ => hnol hta ⟨h1, by omega⟩) hsm
      · simp only [hta, ↓reduceIte]; exact hsm
  have himm : ((mn == .LDA || mn == .LDX || mn == .LDY) && md == .imm) = true →
      s1.2.rm = romByteAt (n.pc + 1) := by
    intro hm_imm
    have hmd_imm : md = .imm := mode_eq_imm_of_beq (Bool.and_eq_true_iff.mp hm_imm).2
    have hml2 : modeLength md = 2 := by rw [hmd_imm]; rfl
    have hpc1_ge : (fetch.run n).2.pc ≥ 0x8000 := by
      have hlt : n.pc.toNat + 2 < 0x10000 := by
        have h2u : (2 : UInt16).toNat = 2 := rfl
        rw [← hml2] at h2u; rw [h2u] at hst; exact hst.2.1
      rw [fetch_run_pc]; apply UInt16.le_iff_toNat_le.mpr
      have : (0x8000 : UInt16).toNat = 0x8000 := rfl
      have : (1 : UInt16).toNat = 1 := rfl
      have : 2 ^ 16 = 65536 := rfl
      have : n.pc.toNat ≥ 0x8000 := hrom
      rw [UInt16.toNat_add]; omega
    rw [← hs1, hmd_imm, addr_imm_rm (fetch.run n).2 (by rw [fetch_run_prg, hprg]) hpc1_ge, fetch_run_pc]
  have hmask : (flagsAt n.pc).1 &&& 0xC3 = (flagsAt n.pc).1 := shapeAt_flags_mask_c3 hwf.1 hwf.2.1
  have hfl2 : ((exec mn).run s1.2).2.p &&& (flagsAt (n.pc + modeLength md)).1 =
      (flagsAt (n.pc + modeLength md)).2 &&& (flagsAt (n.pc + modeLength md)).1 :=
    exec_flags_sound mn md s1.2 (romByteAt (n.pc + 1)) (flagsAt n.pc) (flagsAt (n.pc + modeLength md))
      hlin hmask hmatch_fl (by rw [h1p]; exact hfl) himm
  obtain ⟨s2, hs2⟩ : ∃ s2, ((exec mn).run s1.2).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at hnd2 hs2_pc hs2_s hs2_prg hram2_sz hsm2 hfl2
  rw [hs1, hs2]
  refine ⟨hs2_prg, hram2_sz, hnd2, ?_, k, d, curTemps, fs, ?_, ?_, ?_⟩
  · unfold FlagsHold; rw [hs2_pc]; exact hfl2
  · unfold FramesWF
    refine ⟨by rw [hs2_pc]; exact hmatch_s, hwf.2.1, ?_⟩
    have hnje_md : inJumpEngine (n.pc + modeLength md) = false := hnje_edges
    simp only [hs2_pc, hnje_md, Bool.false_eq_true, ↓reduceIte]; exact hwf.2.2
  · rw [hs2_s]; exact hsm2
  · rw [hs2_s]; exact hlen

private theorem rd_pc (n : Nes) (a : UInt16) : ((rd a).run n).2.pc = n.pc :=
  busRead_pc n a

private theorem apply_interrupt_inv (s2 : Nes)
    (hpre : PreNmiInv s2) (hndel : s2.nmiDelay = true)
    (hhead : 3 ≤ s2.s.toNat) (hnje : inJumpEngine s2.pc = false)
    (hnonest : ∀ k d ts fs, FramesWF s2 s2.pc k d ts fs → ¬ InNmi k fs) :
    let s3 := (interrupt.run s2).2
    s3.prg = smbPrg ∧ s3.ram.size = 0x800 ∧ NmiDelayInv s3 ∧ FlagsHold s3 ∧
    ∃ (k d : UInt8) (curTemps : List UInt8) (fs : List Frame),
      FramesWF s3 s3.pc k d curTemps fs ∧
      StackMatches s3.ram s3.s (curTemps ++ fs.flatMap Frame.bytes) ∧
      s3.s.toNat + (curTemps ++ fs.flatMap Frame.bytes).length ≤ 0xFF := by
  rcases hpre with ⟨hprg, hram, hnd, hfl, k, d, curTemps, fs, hwf, hsm, hlen⟩
  have hsh_init : s2.nmiShould = true := hnd hndel
  have hnon := hnonest k d curTemps fs hwf
  have hhwf_saved := hwf
  rw [FramesWF] at hwf
  simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hwf
  have hp3 := stackMatches_push3 s2.ram s2.s (s2.pc >>> 8).toUInt8 s2.pc.toUInt8 (s2.p ||| Flag.U)
    (curTemps ++ fs.flatMap Frame.bytes) hram hhead hlen hsm
  obtain ⟨s3, hs3⟩ : ∃ s3, (interrupt.run s2).2 = s3 := ⟨_, rfl⟩
  have hnd_s3 : NmiDelayInv s3 := hs3 ▸ interrupt_nmiDelayInv s2 hnd
  have hc3 := (flags_mask_c3_to_30 (flagsAt s2.pc).1 (shapeAt_flags_mask_c3 hwf.1 hwf.2.1)).2
  have hfl_nmi : ((s2.p ||| Flag.U) &&& (flagsAt s2.pc).1) = ((flagsAt s2.pc).2 &&& (flagsAt s2.pc).1) := by
    rw [or_20_and_mask s2.p _ hc3]; exact hfl
  have hs3_fields : s3.prg = smbPrg ∧ s3.pc = 0x8082 ∧ s3.s = s2.s - 3 ∧
      s3.ram = ((s2.ram.set! (stackAddr s2.s &&& 0x7FF).toNat (s2.pc >>> 8).toUInt8).set!
        (stackAddr (s2.s - 1) &&& 0x7FF).toNat s2.pc.toUInt8).set!
        (stackAddr (s2.s - 2) &&& 0x7FF).toNat (s2.p ||| Flag.U) := by
    rw [← hs3]
    unfold interrupt
    rw [StateT.run_bind, StateT.run_get, pureId, bindId, StateT.run_bind, bindId]
    obtain ⟨m1, hm1⟩ : ∃ m1, (rd s2.pc).run s2 = m1 := ⟨_, rfl⟩
    have hm1_pc : m1.2.pc = s2.pc := by rw [← hm1]; exact rd_pc s2 s2.pc
    have hm1_s : m1.2.s = s2.s := by rw [← hm1]; exact rd_run_s s2 s2.pc
    have hm1_p : m1.2.p = s2.p := by rw [← hm1]; change (busRead s2 s2.pc).1.p = s2.p; rw [busRead_p]
    have hm1_ram : m1.2.ram = s2.ram := by rw [← hm1]; exact rd_run_ram s2 s2.pc
    have hm1_prg : m1.2.prg = smbPrg := by rw [← hm1]; rw [rd_prg, hprg]
    have hm1_sh : m1.2.nmiShould = true := by rw [← hm1]; exact busRead_nmiShould_true s2 s2.pc hsh_init
    rw [hm1, StateT.run_bind, StateT.run_get, pureId, bindId, StateT.run_bind, bindId]
    obtain ⟨m2, hm2⟩ : ∃ m2, (rd m1.2.pc).run m1.2 = m2 := ⟨_, rfl⟩
    have hm2_pc : m2.2.pc = s2.pc := by rw [← hm2, rd_pc, hm1_pc]
    have hm2_s : m2.2.s = s2.s := by rw [← hm2, rd_run_s, hm1_s]
    have hm2_p : m2.2.p = s2.p := by rw [← hm2]; change (busRead m1.2 _).1.p = s2.p; rw [busRead_p, hm1_p]
    have hm2_ram : m2.2.ram = s2.ram := by rw [← hm2, rd_run_ram, hm1_ram]
    have hm2_prg : m2.2.prg = smbPrg := by rw [← hm2, rd_prg, hm1_prg]
    have hm2_sh : m2.2.nmiShould = true := by rw [← hm2]; exact busRead_nmiShould_true m1.2 m1.2.pc hm1_sh
    rw [hm2, StateT.run_bind, StateT.run_get, pureId, bindId, StateT.run_bind, bindId, hm2_pc]
    obtain ⟨m3, hm3⟩ : ∃ m3, (push (s2.pc >>> 8).toUInt8).run m2.2 = m3 := ⟨_, rfl⟩
    have hm3_s : m3.2.s = s2.s - 1 := by
      rw [← hm3, push_run, rawWrite_s]; simp [hm2_s]
    have hm3_p : m3.2.p = s2.p := by
      rw [← hm3, push_run, rawWrite_p]; exact hm2_p
    have hm3_ram : m3.2.ram = s2.ram.set! (stackAddr s2.s &&& 0x7FF).toNat (s2.pc >>> 8).toUInt8 := by
      rw [← hm3, push_ram, hm2_ram, hm2_s]
    have hm3_prg : m3.2.prg = smbPrg := by rw [← hm3, push_run, rawWrite_prg]; exact hm2_prg
    have hm3_sh : m3.2.nmiShould = true := by
      rw [← hm3, push_run]; exact rawWrite_nmiShould_true _ _ _ hm2_sh
    rw [hm3, StateT.run_bind, bindId]
    obtain ⟨m4, hm4⟩ : ∃ m4, (push s2.pc.toUInt8).run m3.2 = m4 := ⟨_, rfl⟩
    have hm4_s : m4.2.s = s2.s - 2 := by
      rw [← hm4, push_run, rawWrite_s]; change m3.2.s - 1 = s2.s - 2; rw [hm3_s, u8_sub_1_1]
    have hm4_p : m4.2.p = s2.p := by
      rw [← hm4, push_run, rawWrite_p]; exact hm3_p
    have hm4_ram : m4.2.ram =
        (s2.ram.set! (stackAddr s2.s &&& 0x7FF).toNat (s2.pc >>> 8).toUInt8).set!
          (stackAddr (s2.s - 1) &&& 0x7FF).toNat s2.pc.toUInt8 := by
      rw [← hm4, push_ram, hm3_ram, hm3_s]
    have hm4_prg : m4.2.prg = smbPrg := by rw [← hm4, push_run, rawWrite_prg]; exact hm3_prg
    have hm4_sh : m4.2.nmiShould = true := by
      rw [← hm4, push_run]; exact rawWrite_nmiShould_true _ _ _ hm3_sh
    rw [hm4, StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
    simp only [hm4_sh, ↓reduceIte, StateT.run_bind, bindId]
    let m5 : Nes := { m4.2 with nmiShould := false }
    have hm5_eq : ((modify fun n : Nes => { n with nmiShould := false } : M Unit).run m4.2) = ((), m5) := rfl
    rw [hm5_eq]; dsimp only; rw [StateT.run_get, pureId]; dsimp only
    have hm4_2_s : m5.s = s2.s - 2 := hm4_s
    have hm4_2_p : m5.p = s2.p := hm4_p
    have hm4_2_ram : m5.ram = m4.2.ram := rfl
    have hm4_2_prg : m5.prg = smbPrg := hm4_prg
    obtain ⟨m6, hm6⟩ : ∃ m6, (push (m5.p ||| Flag.U)).run m5 = m6 := ⟨_, rfl⟩
    have hm6_s : m6.2.s = s2.s - 3 := by
      rw [← hm6, push_run, rawWrite_s]; change _ - 1 = s2.s - 3; rw [hm4_2_s]
      exact (by decide : ∀ x : UInt8, (x - 2) - 1 = x - 3) s2.s
    have hm6_ram : m6.2.ram =
        ((s2.ram.set! (stackAddr s2.s &&& 0x7FF).toNat (s2.pc >>> 8).toUInt8).set!
          (stackAddr (s2.s - 1) &&& 0x7FF).toNat s2.pc.toUInt8).set!
          (stackAddr (s2.s - 2) &&& 0x7FF).toNat (s2.p ||| Flag.U) := by
      rw [← hm6, push_ram, hm4_2_ram, hm4_ram, hm4_2_s, hm4_2_p]
    have hm6_prg : m6.2.prg = smbPrg := by rw [← hm6, push_run, rawWrite_prg]; exact hm4_2_prg
    rw [hm6]
    have hmod : ∀ m f, ((modP f).run m).2 = { m with p := f m.p } := fun _ _ => rfl
    rw [hmod]
    let m7 : Nes := { m6.2 with p := m6.2.p ||| Flag.I }
    have hm7_s : m7.s = s2.s - 3 := hm6_s
    have hm7_ram : m7.ram = m6.2.ram := rfl
    have hm7_prg : m7.prg = smbPrg := hm6_prg
    have hlo : ((rd (0xFFFA : UInt16)).run m7).1 = romByteAt 0xFFFA :=
      rd_rom_val m7 0xFFFA (by decide) hm7_prg
    obtain ⟨m8, hm8⟩ : ∃ m8, (rd (0xFFFA : UInt16)).run m7 = m8 := ⟨_, rfl⟩
    have hm8_v : m8.1 = romByteAt 0xFFFA := hm8 ▸ hlo
    have hm8_s : m8.2.s = s2.s - 3 := by rw [← hm8, rd_run_s, hm7_s]
    have hm8_ram : m8.2.ram = m6.2.ram := by rw [← hm8, rd_run_ram, hm7_ram]
    have hm8_prg : m8.2.prg = smbPrg := by rw [← hm8, rd_prg, hm7_prg]
    rw [hm8]
    have hhi : ((rd ((0xFFFA : UInt16) + 1)).run m8.2).1 = romByteAt 0xFFFB :=
      rd_rom_val m8.2 0xFFFB (by decide) hm8_prg
    obtain ⟨m9, hm9⟩ : ∃ m9, (rd ((0xFFFA : UInt16) + 1)).run m8.2 = m9 := ⟨_, rfl⟩
    have hm9_v : m9.1 = romByteAt 0xFFFB := hm9 ▸ hhi
    have hm9_s : m9.2.s = s2.s - 3 := by rw [← hm9, rd_run_s, hm8_s]
    have hm9_ram : m9.2.ram = m6.2.ram := by rw [← hm9, rd_run_ram, hm8_ram]
    have hm9_prg : m9.2.prg = smbPrg := by rw [← hm9, rd_prg, hm8_prg]
    have hmod_pc : ∀ (m : Nes) (v : UInt16),
        ((modify fun n => { n with pc := v } : M Unit).run m).2 = { m with pc := v } := fun _ _ => rfl
    rw [hm9, hmod_pc]
    have hpc_final : (m8.1.toUInt16 ||| (m9.1.toUInt16 <<< 8)) = 0x8082 := by
      rw [hm8_v, hm9_v]
      exact staticStack_cert_shapes.2.2.2.2
    exact ⟨hm9_prg, hpc_final, hm9_s, hm9_ram.trans hm6_ram⟩
  rcases hs3_fields with ⟨hs3_prg, hs3_pc, hs3_s, hs3_ram⟩
  dsimp only
  rw [hs3]
  have hram_sz : s3.ram.size = 0x800 := by
    rw [hs3_ram, ByteArray.size_set!, ByteArray.size_set!, ByteArray.size_set!]; exact hram
  refine ⟨hs3_prg, hram_sz, hnd_s3, ?_,
    2, 2, [], Frame.nmi (s2.p ||| Flag.U) s2.pc k d curTemps :: fs, ?_, ?_, ?_⟩
  · unfold FlagsHold; rw [hs3_pc, staticStack_cert_shapes.2.2.2.1]; dsimp only; rw [UInt8.and_zero, UInt8.and_zero]
  · unfold FramesWF
    refine ⟨by rw [hs3_pc]; exact staticStack_cert_shapes.2.2.1, by decide, ?_⟩
    simp only [hs3_pc, show inJumpEngine 0x8082 = false by decide, Bool.false_eq_true, ↓reduceIte,
      FramesTailWF]
    exact ⟨rfl, by decide, hwf.1, hnje, hwf.2.1, hfl_nmi, hnon, hwf.2.2⟩
  · rw [hs3_ram, hs3_s, List.nil_append, List.flatMap_cons, Frame.bytes, List.append_assoc]
    exact hp3.1
  · rw [hs3_s, List.nil_append, List.flatMap_cons, Frame.bytes, List.append_assoc]
    exact hp3.2

private theorem official_mn_cases (mn : Mn) (hoff : OfficialMn mn = true)
    (hnbrk : mn ≠ .BRK) (hnjam : mn ≠ .JAM) (hntsx : mn ≠ .TSX) :
    BranchMn mn = true ∨ mn = .JMP ∨ mn = .JSR ∨ mn = .RTS ∨ mn = .RTI ∨
    (mn = .PHA ∨ mn = .PHP) ∨ (mn = .PLA ∨ mn = .PLP) ∨ mn = .TXS ∨
    NonStackLinearMn mn = true := by
  by_cases h1 : BranchMn mn = true
  · exact Or.inl h1
  · by_cases h2 : NonStackLinearMn mn = true
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))))))
    · right
      cases mn <;> simp only [OfficialMn] at hoff <;> first
      | (cases hoff; done)
      | exact False.elim (h1 (by decide))
      | exact False.elim (h2 (by decide))
      | exact False.elim (hnbrk rfl)
      | exact False.elim (hnjam rfl)
      | exact False.elim (hntsx rfl)
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl rfl)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr rfl)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl rfl))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr rfl))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

theorem stackInv_cpuTick (n : Nes) (h : StackInv n) (hs : StackStepSide n) :
    StackInv (cpuTick.run n).2 := by
  rcases h with ⟨hprg, hram, hfz, hnd, hfl, k, d, curTemps, fs, hwf, hsm, hlen⟩
  have hrom := shapeAt_rom hwf.1 hwf.2.1
  have hf := fetch_eq_romByteAt n hrom hprg
  have hpre : PreNmiInv ((do
      let _ ← fetch
      addr opTable[(fetch.run n).1.toNat]!.2
      exec opTable[(fetch.run n).1.toNat]!.1).run n).2 := by
    have hst := shapeAt_nodeStaticOk hwf.1 hwf.2.1
    by_cases hje : inJumpEngine n.pc = true
    · exact jumpEngine_preNmi n hprg hram hnd hje k d curTemps fs hwf hsm hlen
    · have hnje : inJumpEngine n.pc = false := Bool.eq_false_iff.mpr hje
      rcases official_mn_cases (staticMn n.pc) hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1 hst.2.2.2.2.2.2.2.1
          hst.2.2.2.2.2.2.2.2.1 with
        hbr | hmn | hmn | hmn | hmn | hmn | hmn | hmn | hlin
      · exact branch_preNmi n hprg hram hnd hfl hnje hbr k d curTemps fs hwf hsm hlen
      · exact jmp_preNmi n hprg hram hnd hfl hnje hmn k d curTemps fs hwf hsm hlen
      · refine jsr_preNmi n hprg hram hnd hnje hmn ?_ hs.2.1 k d curTemps fs hwf hsm hlen
        exact hs.2.2.2.1 hmn
      · exact rts_preNmi n hprg hram hnd hnje hmn k d curTemps fs hwf hsm hlen
      · exact rti_preNmi n hprg hram hnd hnje hmn k d curTemps fs hwf hsm hlen
      · refine pha_php_preNmi n hprg hram hnd hfl hnje hmn ?_ k d curTemps fs hwf hsm hlen
        exact hs.2.2.1 hmn
      · exact pla_plp_preNmi n hprg hram hnd hnje hmn k d curTemps fs hwf hsm hlen
      · exact txs_preNmi n hprg hram hnd hfl hnje hmn k d curTemps fs hwf
      · exact nonstack_linear_preNmi n hprg hram hnd hfl hnje hlin hs.1 k d curTemps fs hwf hsm hlen
  have hbr := cpuTick_nmi_branch n hfz
  dsimp only at hbr
  have hf_op : opTable[(fetch.run n).1.toNat]! = (staticMn n.pc, staticMode n.pc) := by
    rw [hf]; exact Prod.ext rfl rfl
  obtain ⟨s2, hs2⟩ : ∃ s2, ((do let _ ← fetch; addr opTable[(fetch.run n).1.toNat]!.2; exec opTable[(fetch.run n).1.toNat]!.1).run n).2 = s2 := ⟨_, rfl⟩
  have hs2_eq : s2 = ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := by
    rw [← hs2, StateT.run_bind, bindId, StateT.run_bind, bindId, hf_op]
  rw [hs2] at hpre hbr
  cases hnmi : s2.nmiDelay
  · have htick_eq : (cpuTick.run n).2 = s2 := by rw [hbr, hnmi]; rfl
    rw [htick_eq]
    rcases hpre with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, by rw [← htick_eq]; exact hs.2.2.2.2.2, h3, h4, h5⟩
  · have htick_eq : (cpuTick.run n).2 = (interrupt.run s2).2 := by rw [hbr, hnmi]; rfl
    have hnmi' : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.nmiDelay = true := by
      rw [← hs2_eq]; exact hnmi
    have hside_nmi := hs.2.2.2.2.1 hnmi'
    rw [← hs2_eq] at hside_nmi
    rw [htick_eq]
    have hi := apply_interrupt_inv s2 hpre hnmi hside_nmi.1 hside_nmi.2.1 hside_nmi.2.2
    exact ⟨hi.1, hi.2.1, by rw [← htick_eq]; exact hs.2.2.2.2.2, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2⟩

end NesMario.Proofs

#print axioms NesMario.Proofs.staticStackCert_true
#print axioms NesMario.Proofs.stackInv_boot
#print axioms NesMario.Proofs.stackInv_pc_mem_cfgNodes
#print axioms NesMario.Proofs.stackInv_official
#print axioms NesMario.Proofs.stackInv_hdyn_step
#print axioms NesMario.Proofs.stackInv_cpuTick
#print axioms NesMario.Proofs.tickReachable_of_stackInv
