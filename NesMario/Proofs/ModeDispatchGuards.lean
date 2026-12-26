import NesMario.Proofs.IndirectSafety

/-!
# Mode & State Dispatch Guards (`ModeDispatchGuards`)

Discharges the 8 global mode/state `JumpEngine` dispatch sites (`eightModeDispatchSites`):
- `$8215` (len 4): `OperMode` (`$0770`)
- `$8234` (len 4): `OperMode_Task` (`$0772`) in Title mode (`OperMode = 0`)
- `$AEDF` (len 4): `OperMode_Task` (`$0772`) in Game mode (`OperMode = 1`)
- `$83A3` (len 5): `OperMode_Task` (`$0772`) in Victory mode (`OperMode = 2`)
- `$921B` (len 3): `OperMode_Task` (`$0772`) in GameOver mode (`OperMode = 3`)
- `$856A` (len 15): `ScreenRoutineTask` (`$073C`)
- `$B04C` (len 13): `GameEngineSubroutine` (`$000E`)
- `$B34E` (len 4): `Player_State` (`$001D`)

Verified in `decompiled.html`: `$921B` (`GameOverMode`) loads `OperMode_Task` (`$0772`) at `$9218`.

Contents:
1. Kernel-checked ROM writer census (`modeStateWriterCert_true`) enumerating every direct,
   indexed, and indirect store/RMW in `cfgNodes` (and `nonIrqShapePcs`) that can touch any of
   the 5 RAM bytes `{0x0770, 0x0772, 0x073C, 0x000E, 0x001D}` (51 direct writers total).
2. `OperModeTaskBound`, `ModeStateInv`, and `modeStateInv_boot : ModeStateInv smbBootState`.
3. Symbolic `Bounds.tickN` entry theorems for all 8 dispatch sites (`entry_8212_to_8215_exec`, ...,
   `entry_b343_to_b34e_exec`), `eightModeDispatchSafe_of_modeStateInv`, and joint bridges to
   `DispatchClosure.dispatchSafe_of_ten_and_eight` and `IndirectSafety.reducedStepSide_of_weak`.
4. `cpuTick_preserves_modeStateInv_outside` and `stackClosure_preserves_modeStateInv_outside`.
5. Symbolic `Bounds.tickN` proofs for direct writers:
   - ALL 10/10 direct writers of `Player_State` (`$001D`)
   - ALL 12/12 direct writers of `GameEngineSubroutine` (`$000E`) (10 literal, `$D948` via all 4
     entries, `$B2BF` `INC` given `$000E = 4`)
   - ALL 8/8 direct writers of `OperMode` (`$0770`) (with joint `$0772` clears)
   - ALL 7/7 direct writers of `ScreenRoutineTask` (`$073C`) (2 literal, 5 `INC` under `< 14`)
   - ALL 14/14 direct writers of `OperMode_Task` (`$0772`) (8 zero-clears, 6 `INC` under mode limit)
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace NesMario.Proofs

open NesMario NesMario.Static NesMario.Bounds

/-! ## Section 1: Kernel-Checked ROM Writer Census for the 5 Mode/State RAM Bytes -/

def w0770DirectSites : List UInt16 :=
  [0x8031, 0x82CB, 0x82F2, 0x8483, 0x91E5, 0x9260, 0x927E, 0xDE15]

def w0772DirectSites : List UInt16 :=
  [0x82CE, 0x82FD, 0x845D, 0x8475, 0x874E, 0x905D, 0x90C8,
   0x91E0, 0x9233, 0x925A, 0x9279, 0xB218, 0xD009, 0xDE10]

def w073cDirectSites : List UInt16 :=
  [0x85EE, 0x86A2, 0x86E2, 0x86F6, 0x8745, 0x88AA, 0x9226]

def w000eDirectSites : List UInt16 :=
  [0x91BA, 0x9277, 0xB0D5, 0xB1B8, 0xB27A, 0xB2BF,
   0xB8AA, 0xD948, 0xDDFC, 0xDE75, 0xDE86, 0xDF01]

def w001dDirectSites : List UInt16 :=
  [0x9143, 0x919E, 0xB0BF, 0xB1D8, 0xB4B9, 0xD94A, 0xDBF2, 0xDC84, 0xDD5C, 0xDE8A]

def wModeStateDirectSites : List UInt16 :=
  w0770DirectSites ++ w0772DirectSites ++ w073cDirectSites ++ w000eDirectSites ++ w001dDirectSites

def modeStateAddrs : List UInt16 := [0x0770, 0x0772, 0x073C, 0x000E, 0x001D]

private def mayHitModeDirect (target pc : UInt16) : Bool :=
  match staticMode pc with
  | .zpw | .zpr => (romByteAt (pc + 1)).toUInt16 == target
  | .abw | .abr =>
      let a := romWordAt (pc + 1)
      a < 0x2000 && (a &&& 0x7FF) == target
  | _ => false

private def mayHitModeAbsIndexed (target pc : UInt16) : Bool :=
  match staticMode pc with
  | .axm | .axr | .axw | .aym | .ayr | .ayw =>
      (List.range 256).any fun i =>
        let a := romWordAt (pc + 1) + i.toUInt16
        a < 0x2000 && (a &&& 0x7FF) == target
  | _ => false

private def isZpIndexedWrite (pc : UInt16) : Bool :=
  writesMemMn (staticMn pc) &&
    match staticMode pc with
    | .zxw | .zxr | .zyw => true
    | _ => false

def wModeStateZpIndexedSites : List UInt16 :=
  nonIrqShapePcs.filter isZpIndexedWrite

def wModeStateAbsIndexedSites : List UInt16 :=
  nonIrqShapePcs.filter fun pc =>
    writesMemMn (staticMn pc) && modeStateAddrs.any (fun t => mayHitModeAbsIndexed t pc)

def checkModeStateWriters : Bool :=
  let cfg := cfgNodes.toList
  let d0770 := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitModeDirect 0x0770 pc) == w0770DirectSites
  let d0772 := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitModeDirect 0x0772 pc) == w0772DirectSites
  let d073c := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitModeDirect 0x073C pc) == w073cDirectSites
  let d000e := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitModeDirect 0x000E pc) == w000eDirectSites
  let d001d := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitModeDirect 0x001D pc) == w001dDirectSites
  let lensOk := w0770DirectSites.length == 8 && w0772DirectSites.length == 14 &&
                w073cDirectSites.length == 7 && w000eDirectSites.length == 12 &&
                w001dDirectSites.length == 10 && wModeStateDirectSites.length == 51
  let indExact := nonIrqShapePcs.filter isIndirectWrite == highStackIywSites
  let eightLen := eightModeDispatchSites.all fun (pc, len) =>
    siteLength pc == some len && romByteAt pc == 0x20 && romWordAt (pc + 1) == 0x8E04
  d0770 && d0772 && d073c && d000e && d001d && lensOk && indExact && eightLen

theorem modeStateWriterCert_true : checkModeStateWriters = true := by
  native_decide

private theorem modeState_direct_mem {target pc : UInt16}
    (ht : target ∈ modeStateAddrs) (hpc : pc ∈ cfgNodes.toList)
    (hw : writesMemMn (staticMn pc) = true) (hh : mayHitModeDirect target pc = true) :
    pc ∈ wModeStateDirectSites := by
  have hc := modeStateWriterCert_true
  dsimp only [checkModeStateWriters] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hmem_t : pc ∈ cfgNodes.toList.filter (fun p => writesMemMn (staticMn p) && mayHitModeDirect target p) :=
    List.mem_filter.mpr ⟨hpc, by simp [hw, hh]⟩
  simp only [modeStateAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · rw [hc.1.1.1.1.1.1.1] at hmem_t; simp [wModeStateDirectSites, hmem_t]
  · rw [hc.1.1.1.1.1.1.2] at hmem_t; simp [wModeStateDirectSites, hmem_t]
  · rw [hc.1.1.1.1.1.2] at hmem_t; simp [wModeStateDirectSites, hmem_t]
  · rw [hc.1.1.1.1.2] at hmem_t; simp [wModeStateDirectSites, hmem_t]
  · rw [hc.1.1.1.2] at hmem_t; simp [wModeStateDirectSites, hmem_t]

/-! ## Section 2: `ModeStateInv`, Boot Check, & All 8 Dispatch Entry Theorems -/

/-- Exact mode-dependent upper bound on `OperMode_Task` (`$0772`). -/
def OperModeTaskBound (mode task : Nat) : Prop :=
  match mode with
  | 0 => task < 4  -- TitleScreenMode ($8234, len 4)
  | 1 => task < 4  -- GameMode ($AEDF, len 4)
  | 2 => task < 5  -- VictoryModeSubroutines ($83A3, len 5)
  | 3 => task < 3  -- GameOverMode ($921B, len 3)
  | _ => False

def modeTaskLimit (mode : Nat) : Nat :=
  match mode with
  | 0 => 4
  | 1 => 4
  | 2 => 5
  | 3 => 3
  | _ => 0

theorem operModeTaskBound_iff (mode task : Nat) (hm : mode < 4) :
    OperModeTaskBound mode task ↔ task < modeTaskLimit mode := by
  match mode with
  | 0 | 1 | 2 | 3 => rfl
  | n + 4 => omega

/-- Joint invariant bounding all 5 mode/state RAM bytes read by `eightModeDispatchSites`. -/
def ModeStateInv (n : Nes) : Prop :=
  (n.ram.get! 0x770).toNat < 4 ∧
  OperModeTaskBound (n.ram.get! 0x770).toNat (n.ram.get! 0x772).toNat ∧
  (n.ram.get! 0x73C).toNat < 15 ∧
  (n.ram.get! 0x00E).toNat < 13 ∧
  (n.ram.get! 0x01D).toNat < 4

theorem modeStateInv_boot : ModeStateInv smbBootState := by
  have hb : (smbBootState.ram.get! 0x770).toNat = 0 ∧
            (smbBootState.ram.get! 0x772).toNat = 0 ∧
            (smbBootState.ram.get! 0x73C).toNat = 0 ∧
            (smbBootState.ram.get! 0x00E).toNat = 0 ∧
            (smbBootState.ram.get! 0x01D).toNat = 0 := by
    native_decide
  obtain ⟨h0, h1, h2, h3, h4⟩ := hb
  refine ⟨by omega, ?_, by omega, by omega, by omega⟩
  rw [h0, h1]; exact Nat.zero_lt_succ 3

/-- Local PC/mode/accumulator agreement at the 8 `JumpEngine` mode/state call sites. -/
def EightModeEntryAgree (n : Nes) : Prop :=
  (n.pc = 0x8215 → n.a = n.ram.get! 0x770) ∧
  (n.pc = 0x8234 → n.ram.get! 0x770 = 0 ∧ n.a = n.ram.get! 0x772) ∧
  (n.pc = 0x83A3 → n.ram.get! 0x770 = 2 ∧ n.a = n.ram.get! 0x772) ∧
  (n.pc = 0x856A → n.a = n.ram.get! 0x73C) ∧
  (n.pc = 0x921B → n.ram.get! 0x770 = 3 ∧ n.a = n.ram.get! 0x772) ∧
  (n.pc = 0xAEDF → n.ram.get! 0x770 = 1 ∧ n.a = n.ram.get! 0x772) ∧
  (n.pc = 0xB04C → n.a = n.ram.get! 0x00E) ∧
  (n.pc = 0xB34E → n.a = n.ram.get! 0x01D)

theorem eightModeDispatchSafe_of_modeStateInv (n : Nes)
    (hm : ModeStateInv n) (ha : EightModeEntryAgree n) :
    ∀ site len, (site, len) ∈ eightModeDispatchSites → n.pc = site → n.a.toNat < len := by
  intro site len hmem hpc
  simp only [eightModeDispatchSites, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                   ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ha.1 hpc]; exact hm.1
  · obtain ⟨h0, heq⟩ := ha.2.1 hpc; rw [heq]; have := hm.2.1; rw [h0] at this; exact this
  · obtain ⟨h2, heq⟩ := ha.2.2.1 hpc; rw [heq]; have := hm.2.1; rw [h2] at this; exact this
  · rw [ha.2.2.2.1 hpc]; exact hm.2.2.1
  · obtain ⟨h3, heq⟩ := ha.2.2.2.2.1 hpc; rw [heq]; have := hm.2.1; rw [h3] at this; exact this
  · obtain ⟨h1, heq⟩ := ha.2.2.2.2.2.1 hpc; rw [heq]; have := hm.2.1; rw [h1] at this; exact this
  · rw [ha.2.2.2.2.2.2.1 hpc]; exact hm.2.2.2.1
  · rw [ha.2.2.2.2.2.2.2 hpc]; exact hm.2.2.2.2

/-- Joint bridge eliminating all 8 `eightModeDispatchSites` from `DispatchSafe`. -/
theorem dispatchSafe_of_ten_and_modeStateInv (n : Nes)
    (h10 : ∀ site len, (site, len) ∈ checkedDispatchSites → n.pc = site → n.a.toNat < len)
    (hm : ModeStateInv n) (ha : EightModeEntryAgree n) :
    DispatchSafe n :=
  dispatchSafe_of_ten_and_eight n h10 (eightModeDispatchSafe_of_modeStateInv n hm ha)

/-- Combined bridge discharging `ReducedStepSide` from the 10 checked dispatch sites,
`ModeStateInv` + local entry agreement, and the weakened indirect/absX/NMI obligations. -/
theorem reducedStepSide_of_modeStateInv_and_weak (n : Nes)
    (h10 : ∀ site len, (site, len) ∈ checkedDispatchSites → n.pc = site → n.a.toNat < len)
    (hm : ModeStateInv n) (ha : EightModeEntryAgree n)
    (hax : AbsXSafeWeak n) (hiyw : IywPtrSafeWeak n) (hiyr : IyrPtrHiSafeWeak n)
    (hnmi : RootNmiOnly n) :
    ReducedStepSide n :=
  reducedStepSide_of_weak n ⟨dispatchSafe_of_ten_and_modeStateInv n h10 hm ha, hax, hiyw, hiyr, hnmi⟩

private theorem romSlice_entries_cert :
    ModeStep.romSliceEq 0x8212 [0xAD, 0x70, 0x07] && (romWordAt 0x8213 == 0x0770) &&
    ModeStep.romSliceEq 0x8231 [0xAD, 0x72, 0x07] && (romWordAt 0x8232 == 0x0772) &&
    ModeStep.romSliceEq 0x83A0 [0xAD, 0x72, 0x07] && (romWordAt 0x83A1 == 0x0772) &&
    ModeStep.romSliceEq 0x8567 [0xAD, 0x3C, 0x07] && (romWordAt 0x8568 == 0x073C) &&
    ModeStep.romSliceEq 0x9218 [0xAD, 0x72, 0x07] && (romWordAt 0x9219 == 0x0772) &&
    ModeStep.romSliceEq 0xAEDC [0xAD, 0x72, 0x07] && (romWordAt 0xAEDD == 0x0772) &&
    ModeStep.romSliceEq 0xB04A [0xA5, 0x0E] &&
    ModeStep.romSliceEq 0xB343 [0xA5, 0x1D, 0xC9, 0x03, 0xF0, 0x05, 0xA0, 0x18, 0x8C, 0x89, 0x07] &&
    (romWordAt 0xB34C == 0x0789) := by
  native_decide

private theorem entry_lda_abr_exec (n : Nes) (hc : LocalClean n) (pc_in : UInt16) (addr : UInt16)
    (hpc : n.pc = pc_in) (hge : pc_in ≥ 0x8000) (h1ge : pc_in + 1 ≥ 0x8000) (h2ge : pc_in + 2 ≥ 0x8000)
    (hlt : pc_in.toNat + 3 < 65536) (hb : romByteAt pc_in = 0xAD) (hw : romWordAt (pc_in + 1) = addr)
    (hram : addr < 0x2000) (hmask : (addr &&& 0x7FF).toNat = addr.toNat) :
    let m := Bounds.tickN 1 n
    m.pc = pc_in + 3 ∧ m.a = n.ram.get! addr.toNat ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_abr_ram n hc (by rw [hpc]; exact hge) (by rw [hpc]; exact h1ge)
      (by rw [hpc]; exact h2ge) (by rw [hpc]; exact hlt) (by rw [hpc]; exact hb)
      (by rw [hpc, hw]; exact hram)
  rw [tickN_succ, tickN_zero]
  exact ⟨by rw [p1, hpc], by rw [a1, hpc, hw, hmask], r1, c1⟩

theorem entry_8212_to_8215_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8212) :
    let m := Bounds.tickN 1 n
    m.pc = 0x8215 ∧ m.a = n.ram.get! 0x770 ∧ m.ram = n.ram ∧ LocalClean m := by
  have hs := romSlice_entries_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hw1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have h := entry_lda_abr_exec n hc 0x8212 0x0770 hpc (by decide) (by decide) (by decide) (by decide)
    (ModeStep.romByteAt_of_slice h1 0 (by decide)) hw1 (by decide) (by decide)
  exact ⟨by rw [h.1]; decide, h.2.1, h.2.2.1, h.2.2.2⟩

theorem entry_8231_to_8234_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8231) :
    let m := Bounds.tickN 1 n
    m.pc = 0x8234 ∧ m.a = n.ram.get! 0x772 ∧ m.ram = n.ram ∧ LocalClean m := by
  have hs := romSlice_entries_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h2⟩, hw2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have h := entry_lda_abr_exec n hc 0x8231 0x0772 hpc (by decide) (by decide) (by decide) (by decide)
    (ModeStep.romByteAt_of_slice h2 0 (by decide)) hw2 (by decide) (by decide)
  exact ⟨by rw [h.1]; decide, h.2.1, h.2.2.1, h.2.2.2⟩

theorem entry_83a0_to_83a3_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x83A0) :
    let m := Bounds.tickN 1 n
    m.pc = 0x83A3 ∧ m.a = n.ram.get! 0x772 ∧ m.ram = n.ram ∧ LocalClean m := by
  have hs := romSlice_entries_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h3⟩, hw3⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have h := entry_lda_abr_exec n hc 0x83A0 0x0772 hpc (by decide) (by decide) (by decide) (by decide)
    (ModeStep.romByteAt_of_slice h3 0 (by decide)) hw3 (by decide) (by decide)
  exact ⟨by rw [h.1]; decide, h.2.1, h.2.2.1, h.2.2.2⟩

theorem entry_8567_to_856a_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8567) :
    let m := Bounds.tickN 1 n
    m.pc = 0x856A ∧ m.a = n.ram.get! 0x73C ∧ m.ram = n.ram ∧ LocalClean m := by
  have hs := romSlice_entries_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h4⟩, hw4⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have h := entry_lda_abr_exec n hc 0x8567 0x073C hpc (by decide) (by decide) (by decide) (by decide)
    (ModeStep.romByteAt_of_slice h4 0 (by decide)) hw4 (by decide) (by decide)
  exact ⟨by rw [h.1]; decide, h.2.1, h.2.2.1, h.2.2.2⟩

theorem entry_9218_to_921b_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x9218) :
    let m := Bounds.tickN 1 n
    m.pc = 0x921B ∧ m.a = n.ram.get! 0x772 ∧ m.ram = n.ram ∧ LocalClean m := by
  have hs := romSlice_entries_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨_, h5⟩, hw5⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have h := entry_lda_abr_exec n hc 0x9218 0x0772 hpc (by decide) (by decide) (by decide) (by decide)
    (ModeStep.romByteAt_of_slice h5 0 (by decide)) hw5 (by decide) (by decide)
  exact ⟨by rw [h.1]; decide, h.2.1, h.2.2.1, h.2.2.2⟩

theorem entry_aedc_to_aedf_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xAEDC) :
    let m := Bounds.tickN 1 n
    m.pc = 0xAEDF ∧ m.a = n.ram.get! 0x772 ∧ m.ram = n.ram ∧ LocalClean m := by
  have hs := romSlice_entries_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨_, h6⟩, hw6⟩, _⟩, _⟩, _⟩
  have h := entry_lda_abr_exec n hc 0xAEDC 0x0772 hpc (by decide) (by decide) (by decide) (by decide)
    (ModeStep.romByteAt_of_slice h6 0 (by decide)) hw6 (by decide) (by decide)
  exact ⟨by rw [h.1]; decide, h.2.1, h.2.2.1, h.2.2.2⟩

theorem entry_b04a_to_b04c_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xB04A) :
    let m := Bounds.tickN 1 n
    m.pc = 0xB04C ∧ m.a = n.ram.get! 0x00E ∧ m.ram = n.ram ∧ LocalClean m := by
  have hs := romSlice_entries_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨_, hsp⟩, _⟩, _⟩
  obtain ⟨p1, a1, _, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_zpr n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsp 0 (by decide))
  rw [tickN_succ, tickN_zero]
  exact ⟨by rw [p1, hpc]; decide,
    by rw [a1, hpc, show romByteAt (0xB04A + 1) = 0x0E from ModeStep.romByteAt_of_slice hsp 1 (by decide)]; rfl, r1, c1⟩

private theorem cmpP_Z_cert :
    ((List.range 256).all fun i =>
      (List.range 256).all fun j =>
        let p := i.toUInt8; let a := j.toUInt8
        ((cmpP p a 3 &&& Flag.Z != 0) == (a == 3))) = true := by
  native_decide

private theorem cmpP_Z_eq3 (p a : UInt8) : (cmpP p a 3 &&& Flag.Z != 0) = (a == 3) := by
  have h1 := List.all_eq_true.mp cmpP_Z_cert p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  have h2 := List.all_eq_true.mp h1 a.toNat (List.mem_range.mpr a.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8, ModeStep.toNat_toUInt8] at h2
  exact beq_iff_eq.mp h2

/-- Symbolic execution from `$B343` to `$B34E` (`MoveSubs`): takes 3 ticks if `Player_State = 3`
and 5 ticks otherwise, always arriving at `$B34E` with `A = ram[0x1D]`. -/
theorem entry_b343_to_b34e_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xB343)
    (hsz : n.ram.size = 2048) :
    ∃ k, (k = 3 ∨ k = 5) ∧
      let m := Bounds.tickN k n
      m.pc = 0xB34E ∧ m.a = n.ram.get! 0x01D ∧ m.ram.get! 0x01D = n.ram.get! 0x01D ∧
      m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_entries_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hbs := hs.1.2
  have hw_89 := hs.2
  have hb := fun i (hi : i < 11) => ModeStep.romByteAt_of_slice hbs i hi
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_zpr n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xB345 := by rw [p1, hpc]; decide
  have a1' : n1.a = n.ram.get! 0x01D := by
    rw [a1, hpc, show romByteAt (0xB343 + 1) = 0x1D from hb 1 (by decide)]; rfl
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, pp2, _, r2, c2⟩ :=
    ModeStep.step_cmp_imm n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
  rw [hn2] at p2 a2 pp2 r2 c2; have p2' : n2.pc = 0xB347 := by rw [p2, p1']; decide
  have pp2_z : (n2.p &&& Flag.Z != 0) = (n.ram.get! 0x01D == 3) := by
    rw [pp2, p1', show romByteAt (0xB345 + 1) = 0x03 from hb 3 (by decide), a1']
    exact cmpP_Z_eq3 n1.p (n.ram.get! 0x01D)
  obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
  have hop3 : opTable[(romByteAt n2.pc).toNat]! = (.BEQ, .rel) := by
    rw [p2', show romByteAt 0xB347 = 0xF0 from hb 4 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨p3, a3, _, _, _, _, r3, c3⟩ :=
    ModeStep.step_branch n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) .BEQ rfl hop3
  rw [hn3] at p3 a3 r3 c3
  have r3_eq : n3.ram = n.ram := r3.trans (r2.trans r1)
  by_cases h3 : n.ram.get! 0x01D = 3
  · have hbc : BranchCond .BEQ n2.p = true := by
      dsimp [BranchCond]; rw [pp2_z, beq_iff_eq.mpr h3]
    have p3' : n3.pc = 0xB34E := by
      rw [hbc, p2', show romByteAt (0xB347 + 1) = 0x05 from hb 5 (by decide)] at p3
      exact p3.trans (by decide)
    have htk : tickN 3 n = n3 := by rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_zero]
    refine ⟨3, Or.inl rfl, ?_⟩
    rw [htk]
    exact ⟨p3', a3.trans (a2.trans a1'), by rw [r3_eq], by rw [r3_eq, hsz], c3⟩
  · have hbc : BranchCond .BEQ n2.p = false := by
      dsimp [BranchCond]; rw [pp2_z, beq_false_of_ne h3]
    have p3' : n3.pc = 0xB349 := by
      rw [hbc, p2'] at p3; simp only [Bool.false_eq_true, ↓reduceIte] at p3
      exact p3.trans (by decide)
    obtain ⟨n4, hn4⟩ : ∃ n4, (cpuTick.run n3).2 = n4 := ⟨_, rfl⟩
    obtain ⟨p4, a4, _, _, _, r4, c4⟩ :=
      ModeStep.step_ldy_imm n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 6 (by decide))
    rw [hn4] at p4 a4 r4 c4; have p4' : n4.pc = 0xB34B := by rw [p4, p3']; decide
    obtain ⟨n5, hn5⟩ : ∃ n5, (cpuTick.run n4).2 = n5 := ⟨_, rfl⟩
    obtain ⟨p5, a5, _, _, _, _, r5, c5⟩ :=
      ModeStep.step_sty_abw_ram n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; decide)
        (by rw [p4']; decide) (by rw [p4']; exact hb 8 (by decide))
        (by rw [p4', show (0xB34B : UInt16) + 1 = 0xB34C by decide, hw_89]; decide)
    rw [hn5] at p5 a5 r5 c5; have p5' : n5.pc = 0xB34E := by rw [p5, p4']; decide
    have r5_1d : n5.ram.get! 0x01D = n.ram.get! 0x01D := by
      rw [r5, p4', show (0xB34B : UInt16) + 1 = 0xB34C by decide, hw_89]
      rw [ModeStep.ram_get!_set!_ne _ (by rw [r4, r3_eq, hsz]) _ 0x1D _ (by omega) (by decide), r4, r3_eq]
    have htk : tickN 5 n = n5 := by
      rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5, tickN_zero]
    refine ⟨5, Or.inr rfl, ?_⟩
    rw [htk]
    exact ⟨p5', a5.trans (a4.trans (a3.trans (a2.trans a1'))), r5_1d,
      by rw [r5, ByteArray.size_set!, r4, r3_eq, hsz], c5⟩

/-! ## Section 3: Global `ModeStateInv` Preservation Outside Writers -/

private def ModeEq (r1 r2 : ByteArray) : Prop :=
  r1.size = 2048 ∧ r2.size = 2048 ∧
    r2.get! 0x770 = r1.get! 0x770 ∧
    r2.get! 0x772 = r1.get! 0x772 ∧
    r2.get! 0x73C = r1.get! 0x73C ∧
    r2.get! 0x00E = r1.get! 0x00E ∧
    r2.get! 0x01D = r1.get! 0x01D

private theorem modeEq_of_eq {r1 r2 : ByteArray} (h1 : r1.size = 2048) (heq : r2 = r1) : ModeEq r1 r2 := by
  subst heq; exact ⟨h1, h1, rfl, rfl, rfl, rfl, rfl⟩

private theorem modeEq_trans {r1 r2 r3 : ByteArray} (a : ModeEq r1 r2) (b : ModeEq r2 r3) : ModeEq r1 r3 :=
  ⟨a.1, b.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1,
   b.2.2.2.2.1.trans a.2.2.2.2.1, b.2.2.2.2.2.1.trans a.2.2.2.2.2.1,
   b.2.2.2.2.2.2.trans a.2.2.2.2.2.2⟩

private theorem modeStateInv_of_modeEq {n1 n2 : Nes} (heq : ModeEq n1.ram n2.ram) (h : ModeStateInv n1) :
    ModeStateInv n2 := by
  dsimp [ModeStateInv] at h ⊢
  rw [heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2.1, heq.2.2.2.2.2.1, heq.2.2.2.2.2.2]
  exact h

private theorem modeEq_rawWrite (s : Nes) (hsz : s.ram.size = 2048) (a : UInt16) (v : UInt8)
    (ha : a < 0x2000 → ∀ t ∈ modeStateAddrs, (a &&& 0x7FF).toNat ≠ t.toNat) :
    ModeEq s.ram (rawWrite s a v).ram := by
  rw [rawWrite_ram]
  split
  · next hlt =>
    have hsz' : (s.ram.set! (a &&& 0x7FF).toNat v).size = 2048 := by rw [ByteArray.size_set!, hsz]
    have hne := ha hlt
    exact ⟨hsz, hsz',
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x770 v (by omega) (hne 0x770 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x772 v (by omega) (hne 0x772 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x73C v (by omega) (hne 0x73C (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x00E v (by omega) (hne 0x00E (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x01D v (by omega) (hne 0x01D (by decide))⟩
  · exact modeEq_of_eq hsz rfl

private theorem stack_ne_modeState (sp : UInt8) :
    stackAddr sp < 0x2000 → ∀ t ∈ modeStateAddrs, (stackAddr sp &&& 0x7FF).toNat ≠ t.toNat := by
  intro _ t ht
  have hsa := ModeStep.u8_stack_arith sp
  have hlo : 0x100 ≤ (stackAddr sp &&& 0x7FF).toNat := hsa.2.2.2.2.2.2.2.1
  have hhi : (stackAddr sp &&& 0x7FF).toNat < 0x200 := hsa.2.2.2.2.2.2.2.2
  simp only [modeStateAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · change _ ≠ 0x770; omega
  · change _ ≠ 0x772; omega
  · change _ ≠ 0x73C; omega
  · change _ ≠ 0x00E; omega
  · change _ ≠ 0x01D; omega

private def ModeM {α : Type} (m : M α) : Prop :=
  ∀ s : Nes, s.ram.size = 2048 → ModeEq s.ram (m.run s).2.ram

private theorem modeM_of_ram_eq {α} {m : M α} (h : ∀ s, (m.run s).2.ram = s.ram) : ModeM m :=
  fun s hsz => modeEq_of_eq hsz (h s)
private theorem modeM_bind {α β} {m1 : M α} {m2 : α → M β} (h1 : ModeM m1) (h2 : ∀ a, ModeM (m2 a)) :
    ModeM (m1 >>= m2) := fun s hsz => by
  rw [StateT.run_bind]; have p1 := h1 s hsz; exact modeEq_trans p1 (h2 _ _ p1.2.1)
private theorem modeM_get : ModeM (get : M Nes) := modeM_of_ram_eq fun _ => rfl
private theorem modeM_pure {α} (a : α) : ModeM (pure a : M α) := modeM_of_ram_eq fun _ => rfl
private theorem modeM_rd (a : UInt16) : ModeM (rd a) := modeM_of_ram_eq fun s => rd_run_ram s a
private theorem modeM_modP (f : UInt8 → UInt8) : ModeM (modP f) := modeM_of_ram_eq fun _ => rfl
private theorem modeM_fault (msg : String) : ModeM (fault msg) := modeM_of_ram_eq fun _ => rfl
private theorem modeM_push (v : UInt8) : ModeM (push v) := fun s hsz => by
  have hp : ((push v).run s).2.ram = (rawWrite { s with s := s.s - 1 } (stackAddr s.s) v).ram := rfl
  rw [hp]; exact modeEq_rawWrite { s with s := s.s - 1 } hsz _ v (stack_ne_modeState s.s)

private theorem modeM_interrupt : ModeM interrupt := by
  dsimp [interrupt]
  refine modeM_bind modeM_get fun _ => modeM_bind (modeM_rd _) fun _ => modeM_bind modeM_get fun _ => ?_
  refine modeM_bind (modeM_rd _) fun _ => modeM_bind modeM_get fun _ => modeM_bind (modeM_push _) fun _ => ?_
  refine modeM_bind (modeM_push _) fun _ => modeM_bind modeM_get fun _ => ?_
  split
  · refine modeM_bind (modeM_of_ram_eq fun _ => rfl) fun _ => modeM_bind modeM_get fun _ => ?_
    refine modeM_bind (modeM_push _) fun _ => modeM_bind (modeM_modP _) fun _ => modeM_bind (modeM_rd _) fun _ => ?_
    exact modeM_bind (modeM_rd _) fun _ => modeM_of_ram_eq fun _ => rfl
  · refine modeM_bind (modeM_fault _) fun _ => modeM_bind (modeM_of_ram_eq fun _ => rfl) fun _ => modeM_bind modeM_get fun _ => ?_
    refine modeM_bind (modeM_push _) fun _ => modeM_bind (modeM_modP _) fun _ => modeM_bind (modeM_rd _) fun _ => ?_
    exact modeM_bind (modeM_rd _) fun _ => modeM_of_ram_eq fun _ => rfl

private theorem modeM_brk : ModeM (exec .BRK) := by
  dsimp [exec]
  refine modeM_bind modeM_get fun _ => modeM_bind (modeM_of_ram_eq fun _ => rfl) fun _ => modeM_bind modeM_get fun _ => ?_
  refine modeM_bind (modeM_push _) fun _ => modeM_bind (modeM_push _) fun _ => modeM_bind modeM_get fun _ => ?_
  refine modeM_bind (modeM_of_ram_eq fun _ => rfl) fun _ => modeM_bind modeM_get fun _ => ?_
  refine modeM_bind (modeM_push _) fun _ => modeM_bind (modeM_modP _) fun _ => modeM_bind (modeM_rd _) fun _ => ?_
  exact modeM_bind (modeM_rd _) fun _ => modeM_of_ram_eq fun _ => rfl

private theorem modeM_jsr : ModeM (exec .JSR) := by
  dsimp [exec]
  refine modeM_bind modeM_get fun _ => modeM_bind modeM_get fun _ => modeM_bind (modeM_rd _) fun _ => ?_
  refine modeM_bind modeM_get fun _ => modeM_bind (modeM_push _) fun _ => modeM_bind (modeM_push _) fun _ => ?_
  exact modeM_of_ram_eq fun _ => rfl

private theorem modeM_rmw (s : Nes) (hsz : s.ram.size = 2048) (f : UInt8 → Bool → UInt8 × Option Bool)
    (ha : s.ta < 0x2000 → ∀ t ∈ modeStateAddrs, (s.ta &&& 0x7FF).toNat ≠ t.toNat) :
    ModeEq s.ram ((rmw f).run s).2.ram := by
  rw [Bounds.rmw_ram_eq f s hsz]
  split
  · next hlt =>
    let v := (f s.rm (s.p &&& Flag.C != 0)).1
    have hsz' : (s.ram.set! (s.ta &&& 0x7FF).toNat v).size = 2048 := by rw [ByteArray.size_set!, hsz]
    have hne := ha hlt
    exact ⟨hsz, hsz',
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x770 v (by omega) (hne 0x770 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x772 v (by omega) (hne 0x772 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x73C v (by omega) (hne 0x73C (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x00E v (by omega) (hne 0x00E (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x01D v (by omega) (hne 0x01D (by decide))⟩
  · exact modeEq_of_eq hsz rfl

private theorem official_write_mode_cert' :
    ((List.range 256).all fun i =>
      let (mn, md) := opTable[i]!
      !(OfficialMn mn && writesMemMn mn) ||
        ([Mode.zpw, .zpr, .zxw, .zxr, .zyw, .abw, .abr, .axw, .axm, .ayw, .aym, .ixw, .iyw].contains md)) = true := by
  native_decide

private theorem official_mn_partition'' (mn : Mn) (hoff : OfficialMn mn = true) :
    RoutePureMn mn = true ∨ RouteStoreMn mn = true ∨ RouteRmwMn mn = true ∨ BranchMn mn = true ∨
    mn = .PHA ∨ mn = .PHP ∨ mn = .PLA ∨ mn = .PLP ∨
    mn = .JMP ∨ mn = .JSR ∨ mn = .RTS ∨ mn = .RTI ∨ mn = .BRK := by
  cases mn <;> first
    | exact absurd hoff (by decide)
    | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))

private theorem writesMem_of_sr (mn : Mn) (hoff : OfficialMn mn = true)
    (hsr : RouteStoreMn mn = true ∨ RouteRmwMn mn = true) : writesMemMn mn = true := by
  cases mn <;> simp only [OfficialMn, RouteStoreMn, RouteRmwMn, writesMemMn] at hoff hsr ⊢ <;>
    first | rfl | exact absurd hsr (by decide) | exact absurd hoff (by decide)

private theorem cpuTick_step_eq'' (n : Nes) (hf : n.frozen = false) :
    (NesMario.cpuTick.run n).2 =
      let s0 := (fetch.run n).2
      let p := opTable[(fetch.run n).1.toNat]!
      let s2 := ((exec p.1).run ((addr p.2).run s0).2).2
      if s2.nmiDelay = true then (interrupt.run s2).2 else s2 := by
  dsimp [NesMario.cpuTick]; rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [StateT.run_bind, bindId]
  change (StateT.run (do
    let p := opTable[(fetch.run n).1.toNat]!
    addr p.2; exec p.1
    let x ← get
    if x.nmiDelay = true then interrupt else pure ()) (fetch.run n).2).2 = _
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_get, pureId]
  dsimp only; split; rfl; rw [StateT.run_pure, pureId]

/-- Outside the 51 direct writers (`wModeStateDirectSites`) and any indexed/indirect store hitting
`{0x0770, 0x0772, 0x073C, 0x000E, 0x001D}`, a single `cpuTick` preserves all 5 mode/state bytes
and hence `ModeStateInv`. -/
theorem cpuTick_preserves_modeStateInv_outside (n : Nes) (h : StackInv n)
    (hnot : n.pc ∉ wModeStateDirectSites)
    (hidx : n.pc ∈ wModeStateZpIndexedSites ∨ n.pc ∈ wModeStateAbsIndexedSites ∨
            n.pc ∈ highStackIywSites →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ modeStateAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat)
    (hm : ModeStateInv n) :
    ModeStateInv (NesMario.cpuTick.run n).2 := by
  have hf : n.frozen = false := h.2.2.1
  have hsz : n.ram.size = 2048 := h.2.1
  have hprg : n.prg = smbPrg := h.1
  have hpc : n.pc ≥ 0x8000 := stackInv_pc_rom n h
  have hend : n.pc.toNat + (modeLength (staticMode n.pc)).toNat < 65536 := stackInv_pc_end_lt n h
  have hmem_cfg : n.pc ∈ cfgNodes.toList := stackInv_pc_mem_cfgNodes n h
  have hmem_ni : n.pc ∈ nonIrqShapePcs := by
    rcases h.2.2.2.2.2 with ⟨k, d, _, _, ⟨hsh, hk2, _⟩, _, _⟩
    exact List.mem_filterMap.mpr ⟨(n.pc, k, d), shapeAt_mem_shapeTable hsh, by simp [hk2]⟩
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
      s1.ta < 0x2000 → ∀ t ∈ modeStateAddrs, (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hw hlt t ht => by
    have hs1_ta : s1.ta = ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta := by rw [← hs1, hmd_st]
    have hmode_cases :
        staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr ∨ staticMode n.pc = .zxw ∨
        staticMode n.pc = .zxr ∨ staticMode n.pc = .zyw ∨ staticMode n.pc = .abw ∨
        staticMode n.pc = .abr ∨ staticMode n.pc = .axw ∨ staticMode n.pc = .axm ∨
        staticMode n.pc = .ayw ∨ staticMode n.pc = .aym ∨ staticMode n.pc = .ixw ∨
        staticMode n.pc = .iyw := by
      have hoff_st : OfficialMn (staticMn n.pc) = true := by rw [← hmn_st]; exact hoff
      have hc := List.all_eq_true.mp official_write_mode_cert' (romByteAt n.pc).toNat
        (List.mem_range.mpr (romByteAt n.pc).toBitVec.isLt)
      change (!(OfficialMn (staticMn n.pc) && writesMemMn (staticMn n.pc)) ||
        ([Mode.zpw, .zpr, .zxw, .zxr, .zyw, .abw, .abr, .axw, .axm, .ayw, .aym, .ixw, .iyw].contains (staticMode n.pc))) = true at hc
      rw [hoff_st, hw] at hc
      cases hm' : staticMode n.pc <;> simp only [hm'] at hc <;> first | exact absurd hc (by decide) | simp
    have hzp_direct : ∀ (hm' : staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr),
        s1.ta = (romByteAt (n.pc + 1)).toUInt16 → (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' hta_z heq => by
      have ht_eq : (romByteAt (n.pc + 1)).toUInt16 = t :=
        UInt16.toNat.inj (by rw [UInt8.toNat_toUInt16, ← ModeStep.u8_toUInt16_and_7FF, ← hta_z, heq])
      have hhit : mayHitModeDirect t n.pc = true := by
        dsimp [mayHitModeDirect]; rcases hm' with h1 | h1 <;> rw [h1] <;> simp [ht_eq]
      exact hnot (modeState_direct_mem ht hmem_cfg hw hhit)
    have hab_direct : ∀ (hm' : staticMode n.pc = .abw ∨ staticMode n.pc = .abr),
        s1.ta = romWordAt (n.pc + 1) → (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' hta_w heq => by
      have heq16 : s1.ta &&& 0x7FF = t := UInt16.toNat.inj heq
      have hhit : mayHitModeDirect t n.pc = true := by
        dsimp [mayHitModeDirect]; rcases hm' with h1 | h1 <;> rw [h1, ← hta_w] <;> simp [hlt, heq16]
      exact hnot (modeState_direct_mem ht hmem_cfg hw hhit)
    have hzp_idx : staticMode n.pc = .zxw ∨ staticMode n.pc = .zxr ∨ staticMode n.pc = .zyw →
        (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' => by
      have hmem : n.pc ∈ wModeStateZpIndexedSites :=
        List.mem_filter.mpr ⟨hmem_ni, by rcases hm' with h1 | h1 | h1 <;> simp [isZpIndexedWrite, hw, h1]⟩
      rw [hs1_ta]; exact hidx (Or.inl hmem) (by rw [← hs1_ta]; exact hlt) t ht
    have hab_idx : ∀ (hm' : staticMode n.pc = .axw ∨ staticMode n.pc = .axm ∨
        staticMode n.pc = .ayw ∨ staticMode n.pc = .aym) (idx : UInt8),
        s1.ta = romWordAt (n.pc + 1) + idx.toUInt16 → (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' idx hta_w => by
      by_cases hmem : n.pc ∈ wModeStateAbsIndexedSites
      · rw [hs1_ta]; exact hidx (Or.inr (Or.inl hmem)) (by rw [← hs1_ta]; exact hlt) t ht
      · intro heq
        have heq16 : s1.ta &&& 0x7FF = t := UInt16.toNat.inj heq
        have hu16 : idx.toNat.toUInt16 = idx.toUInt16 := by
          apply UInt16.toNat.inj; rw [UInt8.toNat_toUInt16]
          exact Nat.mod_eq_of_lt (by have := idx.toNat_lt; omega)
        have hhit : mayHitModeAbsIndexed t n.pc = true := by
          dsimp [mayHitModeAbsIndexed]
          rcases hm' with h1 | h1 | h1 | h1 <;> rw [h1] <;>
            exact List.any_eq_true.mpr ⟨idx.toNat, List.mem_range.mpr idx.toNat_lt, by
              simp [hu16, ← hta_w, hlt, heq16]⟩
        exact hmem (List.mem_filter.mpr ⟨hmem_ni, by
          simp only [Bool.and_eq_true, hw, true_and]
          exact List.any_eq_true.mpr ⟨t, ht, hhit⟩⟩)
    have hind : staticMode n.pc = .ixw ∨ staticMode n.pc = .iyw →
        (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' => by
      have hmem : n.pc ∈ highStackIywSites := by
        rw [← highStack_iyw_exact]
        exact List.mem_filter.mpr ⟨hmem_ni, by rcases hm' with h1 | h1 <;> simp [isIndirectWrite, hw, h1]⟩
      rw [hs1_ta]; exact hidx (Or.inr (Or.inr hmem)) (by rw [← hs1_ta]; exact hlt) t ht
    rcases hmode_cases with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact hzp_direct (Or.inl h1) (by rw [hs1_ta, h1, postFetch_addr_zpw_ta n hprg hpc (by simpa [h1] using hend)])
    · exact hzp_direct (Or.inr h1) (by rw [hs1_ta, h1, postFetch_addr_zpr_ta n hprg hpc (by simpa [h1] using hend)])
    · exact hzp_idx (Or.inl h1)
    · exact hzp_idx (Or.inr (Or.inl h1))
    · exact hzp_idx (Or.inr (Or.inr h1))
    · exact hab_direct (Or.inl h1) (by rw [hs1_ta, h1, postFetch_addr_abw_ta n hprg hpc (by simpa [h1] using hend)])
    · exact hab_direct (Or.inr h1) (by rw [hs1_ta, h1, postFetch_addr_abr_ta n hprg hpc (by simpa [h1] using hend)])
    · exact hab_idx (Or.inl h1) n.x (by rw [hs1_ta, h1, postFetch_addr_absX_ta n .axw (Or.inl rfl) hprg hpc (by simpa [h1] using hend)])
    · exact hab_idx (Or.inr (Or.inl h1)) n.x (by rw [hs1_ta, h1, postFetch_addr_absX_ta n .axm (Or.inr (Or.inr rfl)) hprg hpc (by simpa [h1] using hend)])
    · exact hab_idx (Or.inr (Or.inr (Or.inl h1))) n.y (by rw [hs1_ta, h1, postFetch_addr_absY_ta n .ayw (Or.inl rfl) hprg hpc (by simpa [h1] using hend)])
    · exact hab_idx (Or.inr (Or.inr (Or.inr h1))) n.y (by rw [hs1_ta, h1, postFetch_addr_absY_ta n .aym (Or.inr (Or.inr rfl)) hprg hpc (by simpa [h1] using hend)])
    · exact hind (Or.inl h1)
    · exact hind (Or.inr h1)
  have hexec_eq : ModeEq n.ram s2.ram := by
    rw [← hs2]
    rcases official_mn_partition'' mn hoff with
      h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
    · exact modeEq_of_eq hsz (by rw [exec_ram_of_routePure mn h1, hs1_ram])
    · have hw : writesMemMn (staticMn n.pc) = true := by rw [← hmn_st]; exact writesMem_of_sr mn hoff (Or.inl h2)
      rw [exec_ram_store_of_routeStore s1 mn h2]
      simpa [hs1_ram] using modeEq_rawWrite s1 hs1_sz s1.ta (storeRouteValue mn s1) (hta_safe hw)
    · have hw : writesMemMn (staticMn n.pc) = true := by rw [← hmn_st]; exact writesMem_of_sr mn hoff (Or.inr h3)
      have hrmw : ∀ f, ModeEq s1.ram ((do let _ := (← get).rm; rmw f : M Unit).run s1).2.ram := fun f => by
        rw [StateT.run_bind, StateT.run_get, bindId, pureId]; exact modeM_rmw s1 hs1_sz f (hta_safe hw)
      have hres : ModeEq s1.ram ((exec mn).run s1).2.ram := by
        cases mn <;> simp only [RouteRmwMn] at h3 <;> try exact absurd h3 (by decide)
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
      simpa [hs1_ram] using hres
    · exact modeEq_of_eq hsz (by rw [exec_ram_of_branch mn h4, hs1_ram])
    · rw [h5]
      have : ((exec .PHA).run s1).2.ram = ((push s1.a).run s1).2.ram := rfl
      rw [this]; simpa [hs1_ram] using modeM_push s1.a s1 hs1_sz
    · rw [h6]
      have : ((exec .PHP).run s1).2.ram = ((push (s1.p ||| Flag.B ||| Flag.U)).run s1).2.ram := rfl
      rw [this]; simpa [hs1_ram] using modeM_push (s1.p ||| Flag.B ||| Flag.U) s1 hs1_sz
    · rw [h7]; exact modeEq_of_eq hsz (by
        unfold exec pullS setA
        simp only [StateT.run_bind, StateT.run_get, StateT.run_modifyGet, StateT.run_modify, bindId, pureId, rd_run_ram, hs1_ram])
    · rw [h8]; exact modeEq_of_eq hsz (by
        unfold exec pullS modP
        simp only [StateT.run_bind, StateT.run_get, StateT.run_modifyGet, StateT.run_modify, bindId, pureId, rd_run_ram, hs1_ram])
    · rw [h9]; exact modeEq_of_eq hsz (by simp [exec, StateT.run_bind, StateT.run_get, hs1_ram])
    · rw [h10]; simpa [hs1_ram] using modeM_jsr s1 hs1_sz
    · rw [h11]; exact modeEq_of_eq hsz (by rw [exec_ram_RTS, hs1_ram])
    · rw [h12]; exact modeEq_of_eq hsz (by rw [exec_ram_RTI, hs1_ram])
    · rw [h13]; simpa [hs1_ram] using modeM_brk s1 hs1_sz
  have hp : opTable[(fetch.run n).1.toNat]! = (mn, md) := Prod.ext hmn hmd
  rw [cpuTick_step_eq'' n hf]; dsimp only; rw [hp, hs1, hs2]
  split
  · exact modeStateInv_of_modeEq (modeEq_trans hexec_eq (modeM_interrupt s2 hexec_eq.2.1)) hm
  · exact modeStateInv_of_modeEq hexec_eq hm

/-- Composes `StackClosureInv` preservation with `ModeStateInv` preservation outside the 51 direct
writers and hitting indexed/indirect sites. -/
theorem stackClosure_preserves_modeStateInv_outside (n : Nes) (h : StackClosureInv n)
    (hs : ReducedStepSide n)
    (hnot : n.pc ∉ wModeStateDirectSites)
    (hidx : n.pc ∈ wModeStateZpIndexedSites ∨ n.pc ∈ wModeStateAbsIndexedSites ∨
            n.pc ∈ highStackIywSites →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ modeStateAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat)
    (hm : ModeStateInv n) :
    StackClosureInv (NesMario.cpuTick.run n).2 ∧ ModeStateInv (NesMario.cpuTick.run n).2 :=
  ⟨stackClosureInv_cpuTick n h hs, cpuTick_preserves_modeStateInv_outside n h.1 hnot hidx hm⟩

/-! ## Section 4: Direct Writer Proofs via Symbolic `Bounds.tickN` -/

private theorem romSlice_w001d_cert :
    ModeStep.romSliceEq 0x9141 [0xA9, 0x00, 0x85, 0x1D] &&
    ModeStep.romSliceEq 0x919C [0xA9, 0x03, 0x85, 0x1D] &&
    ModeStep.romSliceEq 0xB0BD [0xA9, 0x03, 0x85, 0x1D] &&
    ModeStep.romSliceEq 0xB1D6 [0xA0, 0x03, 0x84, 0x1D] &&
    ModeStep.romSliceEq 0xB4B7 [0xA9, 0x01, 0x85, 0x1D] &&
    ModeStep.romSliceEq 0xDBF0 [0xA9, 0x00, 0x85, 0x1D] &&
    ModeStep.romSliceEq 0xDC82 [0xA9, 0x02, 0x85, 0x1D] &&
    ModeStep.romSliceEq 0xDD5A [0xA9, 0x00, 0x85, 0x1D] &&
    ModeStep.romSliceEq 0xDE88 [0xA9, 0x03, 0x85, 0x1D] := by
  native_decide

private theorem writer_lda_sta_zp_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (pc_in : UInt16) (imm zp : UInt8) (hpc : n.pc = pc_in)
    (hge : pc_in ≥ 0x8000) (h1 : pc_in + 1 ≥ 0x8000) (h2 : pc_in + 2 ≥ 0x8000) (h3 : pc_in + 3 ≥ 0x8000)
    (hsl : ModeStep.romSliceEq pc_in [0xA9, imm, 0x85, zp] = true) :
    let m := Bounds.tickN 2 n
    m.pc = pc_in + 4 ∧ m.ram.get! zp.toNat = imm ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_imm n hc (by rw [hpc]; exact hge) (by rw [hpc]; exact h1)
      (by rw [hpc]; simpa using ModeStep.romByteAt_of_slice hsl 0 (by simp))
  rw [hn1] at p1 a1 r1 c1
  have p1' : n1.pc = pc_in + 2 := by rw [p1, hpc]
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_sta_zpw n1 c1 (by rw [p1']; exact h2) (by rw [p1', UInt16.add_assoc]; exact h3)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by simp))
  rw [hn2] at p2 r2 c2
  have hz : romByteAt (n1.pc + 1) = zp := by rw [p1', UInt16.add_assoc]; exact ModeStep.romByteAt_of_slice hsl 3 (by simp)
  have ha : n1.a = imm := by rw [a1, hpc]; exact ModeStep.romByteAt_of_slice hsl 1 (by simp)
  have hp2 : n2.pc = pc_in + 4 := by rw [p2, p1', UInt16.add_assoc]; rfl
  have hr2_sz : n2.ram.size = 2048 := by rw [r2, ByteArray.size_set!, r1, hsz]
  have hr2_zp : n2.ram.get! zp.toNat = imm := by
    rw [r2, hz, ha]; exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) zp.toNat imm (by have := zp.toNat_lt; omega)
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
  exact ⟨hp2, hr2_zp, hr2_sz, c2⟩

private theorem writer_ldy_sty_zp_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (pc_in : UInt16) (imm zp : UInt8) (hpc : n.pc = pc_in)
    (hge : pc_in ≥ 0x8000) (h1 : pc_in + 1 ≥ 0x8000) (h2 : pc_in + 2 ≥ 0x8000) (h3 : pc_in + 3 ≥ 0x8000)
    (hsl : ModeStep.romSliceEq pc_in [0xA0, imm, 0x84, zp] = true) :
    let m := Bounds.tickN 2 n
    m.pc = pc_in + 4 ∧ m.ram.get! zp.toNat = imm ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, _, _, y1, _, r1, c1⟩ :=
    ModeStep.step_ldy_imm n hc (by rw [hpc]; exact hge) (by rw [hpc]; exact h1)
      (by rw [hpc]; simpa using ModeStep.romByteAt_of_slice hsl 0 (by simp))
  rw [hn1] at p1 y1 r1 c1
  have p1' : n1.pc = pc_in + 2 := by rw [p1, hpc]
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_sty_zpw n1 c1 (by rw [p1']; exact h2) (by rw [p1', UInt16.add_assoc]; exact h3)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by simp))
  rw [hn2] at p2 r2 c2
  have hz : romByteAt (n1.pc + 1) = zp := by rw [p1', UInt16.add_assoc]; exact ModeStep.romByteAt_of_slice hsl 3 (by simp)
  have hy : n1.y = imm := by rw [y1, hpc]; exact ModeStep.romByteAt_of_slice hsl 1 (by simp)
  have hp2 : n2.pc = pc_in + 4 := by rw [p2, p1', UInt16.add_assoc]; rfl
  have hr2_sz : n2.ram.size = 2048 := by rw [r2, ByteArray.size_set!, r1, hsz]
  have hr2_zp : n2.ram.get! zp.toNat = imm := by
    rw [r2, hz, hy]; exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) zp.toNat imm (by have := zp.toNat_lt; omega)
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
  exact ⟨hp2, hr2_zp, hr2_sz, c2⟩

/-- Covers 9 of the 10 direct writers of `Player_State` (`$001D`); the 10th (`$D94A`) is proved in
`writer_d948_setprout_exec` below, discharging **10/10** direct writers of `$001D`. -/
theorem writer_001d_nine_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hsite : n.pc ∈ ([0x9141, 0x919C, 0xB0BD, 0xB1D6, 0xB4B7, 0xDBF0, 0xDC82, 0xDD5A, 0xDE88] : List UInt16)) :
    let m := Bounds.tickN 2 n
    (m.ram.get! 0x01D).toNat < 4 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_w001d_cert; simp only [Bool.and_eq_true] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsite
  rcases hsite with h | h | h | h | h | h | h | h | h
  · have r := writer_lda_sta_zp_exec n hc hsz 0x9141 0x00 0x1D h (by decide) (by decide) (by decide) (by decide) hs.1.1.1.1.1.1.1.1
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x1D = 0x00 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_lda_sta_zp_exec n hc hsz 0x919C 0x03 0x1D h (by decide) (by decide) (by decide) (by decide) hs.1.1.1.1.1.1.1.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x1D = 0x03 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_lda_sta_zp_exec n hc hsz 0xB0BD 0x03 0x1D h (by decide) (by decide) (by decide) (by decide) hs.1.1.1.1.1.1.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x1D = 0x03 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_ldy_sty_zp_exec n hc hsz 0xB1D6 0x03 0x1D h (by decide) (by decide) (by decide) (by decide) hs.1.1.1.1.1.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x1D = 0x03 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_lda_sta_zp_exec n hc hsz 0xB4B7 0x01 0x1D h (by decide) (by decide) (by decide) (by decide) hs.1.1.1.1.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x1D = 0x01 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_lda_sta_zp_exec n hc hsz 0xDBF0 0x00 0x1D h (by decide) (by decide) (by decide) (by decide) hs.1.1.1.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x1D = 0x00 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_lda_sta_zp_exec n hc hsz 0xDC82 0x02 0x1D h (by decide) (by decide) (by decide) (by decide) hs.1.1.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x1D = 0x02 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_lda_sta_zp_exec n hc hsz 0xDD5A 0x00 0x1D h (by decide) (by decide) (by decide) (by decide) hs.1.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x1D = 0x00 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_lda_sta_zp_exec n hc hsz 0xDE88 0x03 0x1D h (by decide) (by decide) (by decide) (by decide) hs.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x1D = 0x03 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩

private theorem romSlice_w000e_cert :
    ModeStep.romSliceEq 0x91B8 [0xA9, 0x07, 0x85, 0x0E] &&
    ModeStep.romSliceEq 0xB0D3 [0xA9, 0x08, 0x85, 0x0E] &&
    ModeStep.romSliceEq 0xB1B6 [0xA9, 0x06, 0x85, 0x0E] &&
    ModeStep.romSliceEq 0xB278 [0xA9, 0x08, 0x85, 0x0E] &&
    ModeStep.romSliceEq 0xB8A8 [0xA9, 0x05, 0x85, 0x0E] &&
    ModeStep.romSliceEq 0xDDFA [0xA9, 0x02, 0x85, 0x0E] &&
    ModeStep.romSliceEq 0xDE73 [0xA9, 0x04, 0x85, 0x0E] &&
    ModeStep.romSliceEq 0xDE84 [0xA9, 0x01, 0x85, 0x0E] &&
    ModeStep.romSliceEq 0xDEFF [0xA9, 0x03, 0x85, 0x0E] &&
    ModeStep.romSliceEq 0xB2BF [0xE6, 0x0E] &&
    ModeStep.romSliceEq 0xD948 [0x85, 0x0E, 0x84, 0x1D] := by
  native_decide

/-- Covers 9 literal `LDA #imm; STA $0E` writers of `GameEngineSubroutine` (`$000E`). -/
theorem writer_000e_nine_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hsite : n.pc ∈ ([0x91B8, 0xB0D3, 0xB1B6, 0xB278, 0xB8A8, 0xDDFA, 0xDE73, 0xDE84, 0xDEFF] : List UInt16)) :
    let m := Bounds.tickN 2 n
    (m.ram.get! 0x00E).toNat < 13 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_w000e_cert; simp only [Bool.and_eq_true] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsite
  rcases hsite with h | h | h | h | h | h | h | h | h
  · have r := writer_lda_sta_zp_exec n hc hsz 0x91B8 0x07 0x0E h (by decide) (by decide) (by decide) (by decide) hs.1.1.1.1.1.1.1.1.1.1
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x0E = 0x07 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_lda_sta_zp_exec n hc hsz 0xB0D3 0x08 0x0E h (by decide) (by decide) (by decide) (by decide) hs.1.1.1.1.1.1.1.1.1.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x0E = 0x08 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_lda_sta_zp_exec n hc hsz 0xB1B6 0x06 0x0E h (by decide) (by decide) (by decide) (by decide) hs.1.1.1.1.1.1.1.1.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x0E = 0x06 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_lda_sta_zp_exec n hc hsz 0xB278 0x08 0x0E h (by decide) (by decide) (by decide) (by decide) hs.1.1.1.1.1.1.1.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x0E = 0x08 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_lda_sta_zp_exec n hc hsz 0xB8A8 0x05 0x0E h (by decide) (by decide) (by decide) (by decide) hs.1.1.1.1.1.1.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x0E = 0x05 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_lda_sta_zp_exec n hc hsz 0xDDFA 0x02 0x0E h (by decide) (by decide) (by decide) (by decide) hs.1.1.1.1.1.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x0E = 0x02 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_lda_sta_zp_exec n hc hsz 0xDE73 0x04 0x0E h (by decide) (by decide) (by decide) (by decide) hs.1.1.1.1.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x0E = 0x04 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_lda_sta_zp_exec n hc hsz 0xDE84 0x01 0x0E h (by decide) (by decide) (by decide) (by decide) hs.1.1.1.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x0E = 0x01 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · have r := writer_lda_sta_zp_exec n hc hsz 0xDEFF 0x03 0x0E h (by decide) (by decide) (by decide) (by decide) hs.1.1.2
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x0E = 0x03 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩

/-- `NoFPObj` (`$B2BF: INC $0E`): reachable only inside `FlagpoleSlide` (`$0E = 4`), yields `5 < 13`. -/
theorem writer_b2bf_inc_000e_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xB2BF)
    (hsz : n.ram.size = 2048) (h0e : n.ram.get! 0x00E = 4) :
    let m := Bounds.tickN 1 n
    m.pc = 0xB2C1 ∧ m.ram.get! 0x00E = 5 ∧ (m.ram.get! 0x00E).toNat < 13 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_w000e_cert; simp only [Bool.and_eq_true] at hs
  have hbf := hs.1.2
  obtain ⟨p1, _, _, _, _, r1, c1⟩ :=
    ModeStep.step_inc_zpr n hc (by rw [hpc]; decide) (by rw [hpc]; decide) hsz
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hbf 0 (by decide))
  rw [tickN_succ, tickN_zero]
  have hr : (cpuTick.run n).2.ram.get! 0x00E = 5 := by
    rw [r1, hpc, show romByteAt (0xB2BF + 1) = 0x0E from ModeStep.romByteAt_of_slice hbf 1 (by decide)]
    change (n.ram.set! 0x0E (n.ram.get! 0x0E + 1)).get! 0x0E = 5
    rw [ModeStep.ram_get!_set!_eq _ hsz 0x0E _ (by omega), h0e]; decide
  exact ⟨by rw [p1, hpc]; decide, hr, by rw [hr]; decide, by rw [r1, ByteArray.size_set!, hsz], c1⟩

/-- `SetPRout` (`$D948: STA $0E; STY $1D`): preserves `$0E < 13` and `$1D < 4` for all bounded callers
(in ROM, the 4 entries pass `(A, Y) ∈ {(9, 0), (10, 1), (11, 1), (12, 0)}`). -/
theorem writer_d948_setprout_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD948)
    (hsz : n.ram.size = 2048) (ha : n.a.toNat < 13) (hy : n.y.toNat < 4) :
    let m := Bounds.tickN 2 n
    m.pc = 0xD94C ∧ (m.ram.get! 0x00E).toNat < 13 ∧ (m.ram.get! 0x01D).toNat < 4 ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_w000e_cert; simp only [Bool.and_eq_true] at hs
  have hsp := hs.2
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, _, _, y1, _, _, r1, c1⟩ :=
    ModeStep.step_sta_zpw n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsp 0 (by decide))
  rw [hn1] at p1 y1 r1 c1; have p1' : n1.pc = 0xD94A := by rw [p1, hpc]; decide
  have r1_sz : n1.ram.size = 2048 := by rw [r1, ByteArray.size_set!, hsz]
  have r1_0e : n1.ram.get! 0x0E = n.a := by
    rw [r1, hpc, show romByteAt (0xD948 + 1) = 0x0E from ModeStep.romByteAt_of_slice hsp 1 (by decide)]
    exact ModeStep.ram_get!_set!_eq _ hsz 0x0E n.a (by omega)
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_sty_zpw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hsp 2 (by decide))
  rw [hn2] at p2 r2 c2; have p2' : n2.pc = 0xD94C := by rw [p2, p1']; decide
  have r2_0e : n2.ram.get! 0x0E = n.a := by
    rw [r2, p1', show romByteAt (0xD94A + 1) = 0x1D from ModeStep.romByteAt_of_slice hsp 3 (by decide)]
    change (n1.ram.set! 0x1D n1.y).get! 0x0E = n.a
    rw [ModeStep.ram_get!_set!_ne _ r1_sz 0x1D 0x0E _ (by omega) (by decide), r1_0e]
  have r2_1d : n2.ram.get! 0x1D = n.y := by
    rw [r2, p1', show romByteAt (0xD94A + 1) = 0x1D from ModeStep.romByteAt_of_slice hsp 3 (by decide), y1]
    exact ModeStep.ram_get!_set!_eq _ r1_sz 0x1D n.y (by omega)
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
  exact ⟨p2', by change (n2.ram.get! 0x0E).toNat < 13; rw [r2_0e]; exact ha,
    by change (n2.ram.get! 0x1D).toNat < 4; rw [r2_1d]; exact hy,
    by rw [r2, ByteArray.size_set!, r1_sz], c2⟩

private theorem romSlice_modes_cert :
    ModeStep.romSliceEq 0x8031 [0x8D, 0x70, 0x07] && (romWordAt 0x8032 == 0x0770) &&
    ModeStep.romSliceEq 0x82C9 [0xA9, 0x00, 0x8D, 0x70, 0x07, 0x8D, 0x72, 0x07] &&
    (romWordAt 0x82CC == 0x0770) && (romWordAt 0x82CF == 0x0772) &&
    ModeStep.romSliceEq 0x82FB [0xA9, 0x00, 0x8D, 0x72, 0x07] && (romWordAt 0x82FE == 0x0772) &&
    ModeStep.romSliceEq 0x8475 [0x8D, 0x72, 0x07] && (romWordAt 0x8476 == 0x0772) &&
    ModeStep.romSliceEq 0x8481 [0xA9, 0x01, 0x8D, 0x70, 0x07] && (romWordAt 0x8484 == 0x0770) &&
    ModeStep.romSliceEq 0x86E0 [0xA9, 0x08, 0x8D, 0x3C, 0x07] && (romWordAt 0x86E3 == 0x073C) &&
    ModeStep.romSliceEq 0x91DE [0xA9, 0x00, 0x8D, 0x72, 0x07, 0xA9, 0x03, 0x8D, 0x70, 0x07] &&
    (romWordAt 0x91E1 == 0x0772) && (romWordAt 0x91E6 == 0x0770) &&
    ModeStep.romSliceEq 0x9224 [0xA9, 0x00, 0x8D, 0x3C, 0x07] && (romWordAt 0x9227 == 0x073C) &&
    ModeStep.romSliceEq 0x9257 [0xA9, 0x00, 0x0A, 0x8D, 0x72, 0x07, 0x8D, 0xA0, 0x07, 0x8D, 0x70, 0x07] &&
    (romWordAt 0x925B == 0x0772) && (romWordAt 0x925E == 0x07A0) && (romWordAt 0x9261 == 0x0770) &&
    ModeStep.romSliceEq 0x9277 [0x85, 0x0E, 0x8D, 0x72, 0x07, 0xA9, 0x01, 0x8D, 0x70, 0x07] &&
    (romWordAt 0x927A == 0x0772) && (romWordAt 0x927F == 0x0770) &&
    ModeStep.romSliceEq 0xB216 [0xA9, 0x00, 0x8D, 0x72, 0x07] && (romWordAt 0xB219 == 0x0772) &&
    ModeStep.romSliceEq 0xDE0E [0xA9, 0x00, 0x8D, 0x72, 0x07, 0xA9, 0x02, 0x8D, 0x70, 0x07] &&
    (romWordAt 0xDE11 == 0x0772) && (romWordAt 0xDE16 == 0x0770) := by
  native_decide

private theorem romSlice_prefix3 {base : UInt16} {bytes : List UInt8}
    (hsl : ModeStep.romSliceEq base bytes = true) (h3 : 3 ≤ bytes.length) :
    ModeStep.romSliceEq base [bytes[0]!, bytes[1]!, bytes[2]!] = true := by
  dsimp [ModeStep.romSliceEq] at hsl ⊢
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hsl ⊢
  intro i hi
  have := hsl i (by omega)
  match i, hi with
  | 0, _ | 1, _ | 2, _ => exact this

private theorem rom_8031_spec : ModeStep.romSliceEq 0x8031 [0x8D, 0x70, 0x07] = true ∧ romWordAt 0x8032 = 0x0770 := by
  have hs := romSlice_modes_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
         hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
private theorem rom_82c9_spec : ModeStep.romSliceEq 0x82C9 [0xA9, 0x00, 0x8D, 0x70, 0x07, 0x8D, 0x72, 0x07] = true ∧ romWordAt 0x82CC = 0x0770 ∧ romWordAt 0x82CF = 0x0772 := by
  have hs := romSlice_modes_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
private theorem rom_82fb_spec : ModeStep.romSliceEq 0x82FB [0xA9, 0x00, 0x8D, 0x72, 0x07] = true ∧ romWordAt 0x82FE = 0x0772 := by
  have hs := romSlice_modes_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
private theorem rom_8475_spec : ModeStep.romSliceEq 0x8475 [0x8D, 0x72, 0x07] = true ∧ romWordAt 0x8476 = 0x0772 := by
  have hs := romSlice_modes_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
private theorem rom_8481_spec : ModeStep.romSliceEq 0x8481 [0xA9, 0x01, 0x8D, 0x70, 0x07] = true ∧ romWordAt 0x8484 = 0x0770 := by
  have hs := romSlice_modes_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
private theorem rom_86e0_spec : ModeStep.romSliceEq 0x86E0 [0xA9, 0x08, 0x8D, 0x3C, 0x07] = true ∧ romWordAt 0x86E3 = 0x073C := by
  have hs := romSlice_modes_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
private theorem rom_91de_spec : ModeStep.romSliceEq 0x91DE [0xA9, 0x00, 0x8D, 0x72, 0x07, 0xA9, 0x03, 0x8D, 0x70, 0x07] = true ∧ romWordAt 0x91E1 = 0x0772 ∧ romWordAt 0x91E6 = 0x0770 := by
  have hs := romSlice_modes_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
private theorem rom_9224_spec : ModeStep.romSliceEq 0x9224 [0xA9, 0x00, 0x8D, 0x3C, 0x07] = true ∧ romWordAt 0x9227 = 0x073C := by
  have hs := romSlice_modes_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨hs.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         hs.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
private theorem rom_9257_spec : ModeStep.romSliceEq 0x9257 [0xA9, 0x00, 0x0A, 0x8D, 0x72, 0x07, 0x8D, 0xA0, 0x07, 0x8D, 0x70, 0x07] = true ∧ romWordAt 0x925B = 0x0772 ∧ romWordAt 0x925E = 0x07A0 ∧ romWordAt 0x9261 = 0x0770 := by
  have hs := romSlice_modes_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨hs.1.1.1.1.1.1.1.1.1.1.1.2,
         hs.1.1.1.1.1.1.1.1.1.1.2,
         hs.1.1.1.1.1.1.1.1.1.2,
         hs.1.1.1.1.1.1.1.1.2⟩
private theorem rom_9277_spec : ModeStep.romSliceEq 0x9277 [0x85, 0x0E, 0x8D, 0x72, 0x07, 0xA9, 0x01, 0x8D, 0x70, 0x07] = true ∧ romWordAt 0x927A = 0x0772 ∧ romWordAt 0x927F = 0x0770 := by
  have hs := romSlice_modes_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨hs.1.1.1.1.1.1.1.2,
         hs.1.1.1.1.1.1.2,
         hs.1.1.1.1.1.2⟩
private theorem rom_b216_spec : ModeStep.romSliceEq 0xB216 [0xA9, 0x00, 0x8D, 0x72, 0x07] = true ∧ romWordAt 0xB219 = 0x0772 := by
  have hs := romSlice_modes_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨hs.1.1.1.1.2,
         hs.1.1.1.2⟩
private theorem rom_de0e_spec : ModeStep.romSliceEq 0xDE0E [0xA9, 0x00, 0x8D, 0x72, 0x07, 0xA9, 0x02, 0x8D, 0x70, 0x07] = true ∧ romWordAt 0xDE11 = 0x0772 ∧ romWordAt 0xDE16 = 0x0770 := by
  have hs := romSlice_modes_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨hs.1.1.2,
         hs.1.2,
         hs.2⟩

private theorem writer_lda_sta_abw_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (pc_in addr : UInt16) (imm : UInt8) (hpc : n.pc = pc_in)
    (hge : pc_in ≥ 0x8000) (h1 : pc_in + 1 ≥ 0x8000) (h2 : pc_in + 2 ≥ 0x8000)
    (h3 : pc_in + 3 ≥ 0x8000) (h4 : pc_in + 4 ≥ 0x8000) (hlt : (pc_in + 2).toNat + 3 < 65536)
    (hsl : ModeStep.romSliceEq pc_in [0xA9, imm, 0x8D] = true)
    (hw : romWordAt (pc_in + 3) = addr) (hram : addr < 0x2000)
    (hmask : (addr &&& 0x7FF).toNat = addr.toNat) :
    let m := Bounds.tickN 2 n
    m.pc = pc_in + 5 ∧ m.ram.get! addr.toNat = imm ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_imm n hc (by rw [hpc]; exact hge) (by rw [hpc]; exact h1)
      (by rw [hpc]; simpa using ModeStep.romByteAt_of_slice hsl 0 (by simp))
  rw [hn1] at p1 a1 r1 c1
  have p1' : n1.pc = pc_in + 2 := by rw [p1, hpc]
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_sta_abw_ram n1 c1 (by rw [p1']; exact h2) (by rw [p1', UInt16.add_assoc]; exact h3)
      (by rw [p1', UInt16.add_assoc]; exact h4) (by rw [p1']; exact hlt)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by simp))
      (by rw [p1', show pc_in + 2 + 1 = pc_in + 3 by rw [UInt16.add_assoc]; rfl, hw]; exact hram)
  rw [hn2] at p2 r2 c2
  have ha : n1.a = imm := by rw [a1, hpc]; exact ModeStep.romByteAt_of_slice hsl 1 (by simp)
  have hp2 : n2.pc = pc_in + 5 := by rw [p2, p1', UInt16.add_assoc]; rfl
  have hw' : (romWordAt (n1.pc + 1) &&& 0x7FF).toNat = addr.toNat := by
    rw [p1', show pc_in + 2 + 1 = pc_in + 3 by rw [UInt16.add_assoc]; rfl, hw, hmask]
  rw [hw', ha] at r2
  have hr2_val : n2.ram.get! addr.toNat = imm := by
    rw [r2]; exact ModeStep.ram_get!_set!_eq n1.ram (by rw [r1, hsz]) addr.toNat imm (by
      have := UInt16.lt_iff_toNat_lt.mp hram; rw [← hmask]; rw [UInt16.toNat_and]
      change (addr.toNat &&& (2 ^ 11 - 1)) < 2048; rw [Nat.and_two_pow_sub_one_eq_mod _ 11]; exact Nat.mod_lt _ (by omega))
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
  exact ⟨hp2, hr2_val, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩

/-- Literal `ScreenRoutineTask` (`$073C`) writers: `$86E0→$86E2` writes `8 < 15`; `$9224→$9226` writes `0 < 15`. -/
theorem writer_073c_literal_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hsite : n.pc = 0x86E0 ∨ n.pc = 0x9224) :
    let m := Bounds.tickN 2 n
    (m.ram.get! 0x73C).toNat < 15 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  rcases hsite with h | h
  · obtain ⟨h8, hw⟩ := rom_86e0_spec
    have r := writer_lda_sta_abw_exec n hc hsz 0x86E0 0x073C 0x08 h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (romSlice_prefix3 h8 (by decide)) hw (by decide) (by decide)
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x73C = 0x08 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩
  · obtain ⟨h9, hw⟩ := rom_9224_spec
    have r := writer_lda_sta_abw_exec n hc hsz 0x9224 0x073C 0x00 h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (romSlice_prefix3 h9 (by decide)) hw (by decide) (by decide)
    exact ⟨by have hv : (Bounds.tickN 2 n).ram.get! 0x73C = 0x00 := r.2.1; rw [hv]; decide, r.2.2.1, r.2.2.2⟩

/-- Generic `INC $073C` preservation: all 5 `INC $073C` sites (`$85EE, $86A2, $86F6, $8745, $88AA`)
preserve `ram[0x73C] < 15` whenever `ram[0x73C] < 14`. -/
theorem writer_073c_inc_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hsite : n.pc ∈ ([0x85EE, 0x86A2, 0x86F6, 0x8745, 0x88AA] : List UInt16))
    (hlt : (n.ram.get! 0x73C).toNat < 14) :
    let m := Bounds.tickN 1 n
    (m.ram.get! 0x73C).toNat < 15 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hcert : (([0x85EE, 0x86A2, 0x86F6, 0x8745, 0x88AA] : List UInt16).all fun pc =>
      romByteAt pc == 0xEE && romWordAt (pc + 1) == 0x073C &&
      decide (pc ≥ 0x8000) && decide (pc.toNat + 3 < 65536)) = true := by native_decide
  have hp := List.all_eq_true.mp hcert n.pc hsite
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  have hge := hp.1.2
  have hlt_pc := hp.2
  have h1 : n.pc + 1 ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]
    have hg := UInt16.le_iff_toNat_le.mp hge; change 0x8000 ≤ n.pc.toNat at hg
    change 0x8000 ≤ (n.pc.toNat + 1) % 65536; omega
  have h2 : n.pc + 2 ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]
    have hg := UInt16.le_iff_toNat_le.mp hge; change 0x8000 ≤ n.pc.toNat at hg
    change 0x8000 ≤ (n.pc.toNat + 2) % 65536; omega
  obtain ⟨_, _, _, _, _, r1, c1⟩ :=
    ModeStep.step_inc_abr_ram n hc hge h1 h2 hlt_pc hsz hp.1.1.1 (by rw [hp.1.1.2]; decide)
  rw [tickN_succ, tickN_zero]
  have hw' : (romWordAt (n.pc + 1) &&& 0x7FF).toNat = 0x73C := by rw [hp.1.1.2]; decide
  rw [hw'] at r1
  refine ⟨?_, by rw [r1, ByteArray.size_set!, hsz], c1⟩
  rw [r1, ModeStep.ram_get!_set!_eq _ hsz 0x73C _ (by omega), UInt8.toNat_add]
  change ((n.ram.get! 0x73C).toNat + 1) % 256 < 15
  omega

/-- Generic `INC $0772` preservation: all 6 `INC $0772` sites (`$845D, $874E, $905D, $90C8, $9233, $D009`)
preserve `OperModeTaskBound` whenever `ram[0x772] + 1 < modeTaskLimit ram[0x770]`. -/
theorem writer_0772_inc_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hsite : n.pc ∈ ([0x845D, 0x874E, 0x905D, 0x90C8, 0x9233, 0xD009] : List UInt16))
    (hm : (n.ram.get! 0x770).toNat < 4)
    (hlt : (n.ram.get! 0x772).toNat + 1 < modeTaskLimit (n.ram.get! 0x770).toNat) :
    let m := Bounds.tickN 1 n
    m.ram.get! 0x770 = n.ram.get! 0x770 ∧
    OperModeTaskBound (m.ram.get! 0x770).toNat (m.ram.get! 0x772).toNat ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hcert : (([0x845D, 0x874E, 0x905D, 0x90C8, 0x9233, 0xD009] : List UInt16).all fun pc =>
      romByteAt pc == 0xEE && romWordAt (pc + 1) == 0x0772 &&
      decide (pc ≥ 0x8000) && decide (pc.toNat + 3 < 65536)) = true := by native_decide
  have hp := List.all_eq_true.mp hcert n.pc hsite
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  have hge := hp.1.2
  have hlt_pc := hp.2
  have h1 : n.pc + 1 ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]
    have hg := UInt16.le_iff_toNat_le.mp hge; change 0x8000 ≤ n.pc.toNat at hg
    change 0x8000 ≤ (n.pc.toNat + 1) % 65536; omega
  have h2 : n.pc + 2 ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]
    have hg := UInt16.le_iff_toNat_le.mp hge; change 0x8000 ≤ n.pc.toNat at hg
    change 0x8000 ≤ (n.pc.toNat + 2) % 65536; omega
  obtain ⟨_, _, _, _, _, r1, c1⟩ :=
    ModeStep.step_inc_abr_ram n hc hge h1 h2 hlt_pc hsz hp.1.1.1 (by rw [hp.1.1.2]; decide)
  rw [tickN_succ, tickN_zero]
  have hw' : (romWordAt (n.pc + 1) &&& 0x7FF).toNat = 0x772 := by rw [hp.1.1.2]; decide
  rw [hw'] at r1
  have h770 : (cpuTick.run n).2.ram.get! 0x770 = n.ram.get! 0x770 := by
    rw [r1]; exact ModeStep.ram_get!_set!_ne _ hsz 0x772 0x770 _ (by omega) (by decide)
  have h772 : ((cpuTick.run n).2.ram.get! 0x772).toNat = (n.ram.get! 0x772).toNat + 1 := by
    rw [r1, ModeStep.ram_get!_set!_eq _ hsz 0x772 _ (by omega), UInt8.toNat_add]
    have hlim : modeTaskLimit (n.ram.get! 0x770).toNat ≤ 5 := by
      rcases (show (n.ram.get! 0x770).toNat = 0 ∨ (n.ram.get! 0x770).toNat = 1 ∨
                   (n.ram.get! 0x770).toNat = 2 ∨ (n.ram.get! 0x770).toNat = 3 by omega) with h0 | h1' | h2' | h3' <;>
        simp [modeTaskLimit, *]
    change ((n.ram.get! 0x772).toNat + 1) % 256 = _; omega
  refine ⟨h770, ?_, by rw [r1, ByteArray.size_set!, hsz], c1⟩
  rw [h770, operModeTaskBound_iff _ _ hm, h772]; exact hlt

/-- Joint transition theorem covering the 3 mode-switch sequences (`$82C9`, `$91DE`, `$DE0E`)
that write both `OperMode` (`$0770`) and `OperMode_Task := 0` (`$0772`). -/
theorem writer_mode_switch_pair_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hsite : n.pc = 0x82C9 ∨ n.pc = 0x91DE ∨ n.pc = 0xDE0E) :
    let k := if n.pc = 0x82C9 then 3 else 4
    let m := Bounds.tickN k n
    (m.ram.get! 0x770).toNat < 4 ∧
    OperModeTaskBound (m.ram.get! 0x770).toNat (m.ram.get! 0x772).toNat ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  rcases hsite with h | h | h
  · -- $82C9: LDA #$00; STA $0770; STA $0772 (3 ticks)
    obtain ⟨hsl, hw70, hw72⟩ := rom_82c9_spec
    obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
      ModeStep.step_lda_imm n hc (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
    rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x82CB := by rw [p1, h]; decide
    have a1' : n1.a = 0 := by rw [a1, h]; exact ModeStep.romByteAt_of_slice hsl 1 (by decide)
    obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
    obtain ⟨p2, a2, _, _, _, _, r2, c2⟩ :=
      ModeStep.step_sta_abw_ram n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
        (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
        (by rw [p1', show (0x82CB : UInt16) + 1 = 0x82CC by decide, hw70]; decide)
    rw [hn2] at p2 a2 r2 c2; have p2' : n2.pc = 0x82CE := by rw [p2, p1']; decide
    have r2_sz : n2.ram.size = 2048 := by rw [r2, ByteArray.size_set!, r1, hsz]
    have r2_70 : n2.ram.get! 0x770 = 0 := by
      rw [r2, p1', show (0x82CB : UInt16) + 1 = 0x82CC by decide, hw70, a1']
      exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 0x770 0 (by omega)
    obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
    obtain ⟨p3, _, _, _, _, _, r3, c3⟩ :=
      ModeStep.step_sta_abw_ram n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
        (by rw [p2']; exact ModeStep.romByteAt_of_slice hsl 5 (by decide))
        (by rw [p2', show (0x82CE : UInt16) + 1 = 0x82CF by decide, hw72]; decide)
    rw [hn3] at p3 r3 c3
    have r3_70 : n3.ram.get! 0x770 = 0 := by
      rw [r3, p2', show (0x82CE : UInt16) + 1 = 0x82CF by decide, hw72]
      change (n2.ram.set! 0x772 n2.a).get! 0x770 = 0
      rw [ModeStep.ram_get!_set!_ne _ r2_sz 0x772 0x770 _ (by omega) (by decide), r2_70]
    have r3_72 : n3.ram.get! 0x772 = 0 := by
      rw [r3, p2', show (0x82CE : UInt16) + 1 = 0x82CF by decide, hw72, a2, a1']
      exact ModeStep.ram_get!_set!_eq _ r2_sz 0x772 0 (by omega)
    simp only [h, ↓reduceIte, tickN_succ, hn1, hn2, hn3, tickN_zero]
    exact ⟨by rw [r3_70]; decide, by rw [r3_70, r3_72]; exact Nat.zero_lt_succ 3, by rw [r3, ByteArray.size_set!, r2_sz], c3⟩
  · -- $91DE: LDA #$00; STA $0772; LDA #$03; STA $0770 (4 ticks)
    obtain ⟨hsl, hw72, hw70⟩ := rom_91de_spec
    obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
      ModeStep.step_lda_imm n hc (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
    rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x91E0 := by rw [p1, h]; decide
    have a1' : n1.a = 0 := by rw [a1, h]; exact ModeStep.romByteAt_of_slice hsl 1 (by decide)
    obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
    obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
      ModeStep.step_sta_abw_ram n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
        (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
        (by rw [p1', show (0x91E0 : UInt16) + 1 = 0x91E1 by decide, hw72]; decide)
    rw [hn2] at p2 r2 c2; have p2' : n2.pc = 0x91E3 := by rw [p2, p1']; decide
    have r2_sz : n2.ram.size = 2048 := by rw [r2, ByteArray.size_set!, r1, hsz]
    have r2_72 : n2.ram.get! 0x772 = 0 := by
      rw [r2, p1', show (0x91E0 : UInt16) + 1 = 0x91E1 by decide, hw72, a1']
      exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 0x772 0 (by omega)
    obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
    obtain ⟨p3, a3, _, _, _, r3, c3⟩ :=
      ModeStep.step_lda_imm n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact ModeStep.romByteAt_of_slice hsl 5 (by decide))
    rw [hn3] at p3 a3 r3 c3; have p3' : n3.pc = 0x91E5 := by rw [p3, p2']; decide
    have a3' : n3.a = 3 := by rw [a3, p2']; exact ModeStep.romByteAt_of_slice hsl 6 (by decide)
    obtain ⟨n4, hn4⟩ : ∃ n4, (cpuTick.run n3).2 = n4 := ⟨_, rfl⟩
    obtain ⟨p4, _, _, _, _, _, r4, c4⟩ :=
      ModeStep.step_sta_abw_ram n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide)
        (by rw [p3']; exact ModeStep.romByteAt_of_slice hsl 7 (by decide))
        (by rw [p3', show (0x91E5 : UInt16) + 1 = 0x91E6 by decide, hw70]; decide)
    rw [hn4] at p4 r4 c4
    have r4_70 : n4.ram.get! 0x770 = 3 := by
      rw [r4, p3', show (0x91E5 : UInt16) + 1 = 0x91E6 by decide, hw70, a3']
      exact ModeStep.ram_get!_set!_eq _ (by rw [r3, r2_sz]) 0x770 3 (by omega)
    have r4_72 : n4.ram.get! 0x772 = 0 := by
      rw [r4, p3', show (0x91E5 : UInt16) + 1 = 0x91E6 by decide, hw70]
      change (n3.ram.set! 0x770 n3.a).get! 0x772 = 0
      rw [ModeStep.ram_get!_set!_ne _ (by rw [r3, r2_sz]) 0x770 0x772 _ (by omega) (by decide), r3, r2_72]
    simp only [h, show (0x91DE : UInt16) ≠ 0x82C9 by decide, ↓reduceIte, tickN_succ, hn1, hn2, hn3, hn4, tickN_zero]
    exact ⟨by rw [r4_70]; decide, by rw [r4_70, r4_72]; exact Nat.zero_lt_succ 2, by rw [r4, ByteArray.size_set!, r3, r2_sz], c4⟩
  · -- $DE0E: LDA #$00; STA $0772; LDA #$02; STA $0770 (4 ticks)
    obtain ⟨hsl, hw72, hw70⟩ := rom_de0e_spec
    obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
      ModeStep.step_lda_imm n hc (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
    rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xDE10 := by rw [p1, h]; decide
    have a1' : n1.a = 0 := by rw [a1, h]; exact ModeStep.romByteAt_of_slice hsl 1 (by decide)
    obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
    obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
      ModeStep.step_sta_abw_ram n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
        (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
        (by rw [p1', show (0xDE10 : UInt16) + 1 = 0xDE11 by decide, hw72]; decide)
    rw [hn2] at p2 r2 c2; have p2' : n2.pc = 0xDE13 := by rw [p2, p1']; decide
    have r2_sz : n2.ram.size = 2048 := by rw [r2, ByteArray.size_set!, r1, hsz]
    have r2_72 : n2.ram.get! 0x772 = 0 := by
      rw [r2, p1', show (0xDE10 : UInt16) + 1 = 0xDE11 by decide, hw72, a1']
      exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 0x772 0 (by omega)
    obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
    obtain ⟨p3, a3, _, _, _, r3, c3⟩ :=
      ModeStep.step_lda_imm n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact ModeStep.romByteAt_of_slice hsl 5 (by decide))
    rw [hn3] at p3 a3 r3 c3; have p3' : n3.pc = 0xDE15 := by rw [p3, p2']; decide
    have a3' : n3.a = 2 := by rw [a3, p2']; exact ModeStep.romByteAt_of_slice hsl 6 (by decide)
    obtain ⟨n4, hn4⟩ : ∃ n4, (cpuTick.run n3).2 = n4 := ⟨_, rfl⟩
    obtain ⟨p4, _, _, _, _, _, r4, c4⟩ :=
      ModeStep.step_sta_abw_ram n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide)
        (by rw [p3']; exact ModeStep.romByteAt_of_slice hsl 7 (by decide))
        (by rw [p3', show (0xDE15 : UInt16) + 1 = 0xDE16 by decide, hw70]; decide)
    rw [hn4] at p4 r4 c4
    have r4_70 : n4.ram.get! 0x770 = 2 := by
      rw [r4, p3', show (0xDE15 : UInt16) + 1 = 0xDE16 by decide, hw70, a3']
      exact ModeStep.ram_get!_set!_eq _ (by rw [r3, r2_sz]) 0x770 2 (by omega)
    have r4_72 : n4.ram.get! 0x772 = 0 := by
      rw [r4, p3', show (0xDE15 : UInt16) + 1 = 0xDE16 by decide, hw70]
      change (n3.ram.set! 0x770 n3.a).get! 0x772 = 0
      rw [ModeStep.ram_get!_set!_ne _ (by rw [r3, r2_sz]) 0x770 0x772 _ (by omega) (by decide), r3, r2_72]
    simp only [h, show (0xDE0E : UInt16) ≠ 0x82C9 by decide, ↓reduceIte, tickN_succ, hn1, hn2, hn3, hn4, tickN_zero]
    exact ⟨by rw [r4_70]; decide, by rw [r4_70, r4_72]; exact Nat.zero_lt_succ 4, by rw [r4, ByteArray.size_set!, r3, r2_sz], c4⟩

/-- `ContinueGame` (`$9277`): given `A = 0`, sets `GameEngineSubroutine = 0`, `OperMode_Task = 0`, `OperMode = 1` in 4 ticks. -/
theorem writer_9277_continue_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x9277)
    (hsz : n.ram.size = 2048) (ha : n.a = 0) :
    let m := Bounds.tickN 4 n
    m.pc = 0x9281 ∧ m.ram.get! 0x00E = 0 ∧ m.ram.get! 0x772 = 0 ∧ m.ram.get! 0x770 = 1 ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨hsl, hw72, hw70⟩ := rom_9277_spec
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, _, r1, c1⟩ :=
    ModeStep.step_sta_zpw n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x9279 := by rw [p1, hpc]; decide
  have r1_sz : n1.ram.size = 2048 := by rw [r1, ByteArray.size_set!, hsz]
  have r1_0e : n1.ram.get! 0x0E = 0 := by
    rw [r1, hpc, show romByteAt (0x9277 + 1) = 0x0E from ModeStep.romByteAt_of_slice hsl 1 (by decide), ha]
    exact ModeStep.ram_get!_set!_eq _ hsz 0x0E 0 (by omega)
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_sta_abw_ram n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
      (by rw [p1', show (0x9279 : UInt16) + 1 = 0x927A by decide, hw72]; decide)
  rw [hn2] at p2 r2 c2; have p2' : n2.pc = 0x927C := by rw [p2, p1']; decide
  have r2_sz : n2.ram.size = 2048 := by rw [r2, ByteArray.size_set!, r1_sz]
  have r2_0e : n2.ram.get! 0x0E = 0 := by
    rw [r2, p1', show (0x9279 : UInt16) + 1 = 0x927A by decide, hw72]
    change (n1.ram.set! 0x772 n1.a).get! 0x0E = 0
    rw [ModeStep.ram_get!_set!_ne _ r1_sz 0x772 0x0E _ (by omega) (by decide), r1_0e]
  have r2_72 : n2.ram.get! 0x772 = 0 := by
    rw [r2, p1', show (0x9279 : UInt16) + 1 = 0x927A by decide, hw72, a1, ha]
    exact ModeStep.ram_get!_set!_eq _ r1_sz 0x772 0 (by omega)
  obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
  obtain ⟨p3, a3, _, _, _, r3, c3⟩ :=
    ModeStep.step_lda_imm n2 c2 (by rw [p2']; decide) (by rw [p2']; decide)
      (by rw [p2']; exact ModeStep.romByteAt_of_slice hsl 5 (by decide))
  rw [hn3] at p3 a3 r3 c3; have p3' : n3.pc = 0x927E := by rw [p3, p2']; decide
  have a3' : n3.a = 1 := by rw [a3, p2']; exact ModeStep.romByteAt_of_slice hsl 6 (by decide)
  obtain ⟨n4, hn4⟩ : ∃ n4, (cpuTick.run n3).2 = n4 := ⟨_, rfl⟩
  obtain ⟨p4, _, _, _, _, _, r4, c4⟩ :=
    ModeStep.step_sta_abw_ram n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide)
      (by rw [p3']; exact ModeStep.romByteAt_of_slice hsl 7 (by decide))
      (by rw [p3', show (0x927E : UInt16) + 1 = 0x927F by decide, hw70]; decide)
  rw [hn4] at p4 r4 c4; have p4' : n4.pc = 0x9281 := by rw [p4, p3']; decide
  have r4_0e : n4.ram.get! 0x0E = 0 := by
    rw [r4, p3', show (0x927E : UInt16) + 1 = 0x927F by decide, hw70]
    change (n3.ram.set! 0x770 n3.a).get! 0x0E = 0
    rw [ModeStep.ram_get!_set!_ne _ (by rw [r3, r2_sz]) 0x770 0x0E _ (by omega) (by decide), r3, r2_0e]
  have r4_72 : n4.ram.get! 0x772 = 0 := by
    rw [r4, p3', show (0x927E : UInt16) + 1 = 0x927F by decide, hw70]
    change (n3.ram.set! 0x770 n3.a).get! 0x772 = 0
    rw [ModeStep.ram_get!_set!_ne _ (by rw [r3, r2_sz]) 0x770 0x772 _ (by omega) (by decide), r3, r2_72]
  have r4_70 : n4.ram.get! 0x770 = 1 := by
    rw [r4, p3', show (0x927E : UInt16) + 1 = 0x927F by decide, hw70, a3']
    exact ModeStep.ram_get!_set!_eq _ (by rw [r3, r2_sz]) 0x770 1 (by omega)
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_zero]
  exact ⟨p4', r4_0e, r4_72, r4_70, by rw [r4, ByteArray.size_set!, r3, r2_sz], c4⟩

/-- Cold-boot `STA $0770` (`$8031`), `StartWorld1` (`$82FB`), `PlayerEndWorld` (`$8481`),
and `ChgAreaMode` (`$B216`): exact symbolic proofs for the remaining literal `OperMode` / `OperMode_Task` clears. -/
theorem writer_8031_zero_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8031)
    (hsz : n.ram.size = 2048) (ha : n.a = 0) :
    let m := Bounds.tickN 1 n
    m.pc = 0x8034 ∧ m.ram.get! 0x770 = 0 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨hsl, hw⟩ := rom_8031_spec
  obtain ⟨p1, _, _, _, _, _, r1, c1⟩ :=
    ModeStep.step_sta_abw_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
      (by rw [hpc, show (0x8031 : UInt16) + 1 = 0x8032 by decide, hw]; decide)
  rw [tickN_succ, tickN_zero]
  have hr : (cpuTick.run n).2.ram.get! 0x770 = 0 := by
    rw [r1, hpc, show (0x8031 : UInt16) + 1 = 0x8032 by decide, hw, ha]
    exact ModeStep.ram_get!_set!_eq _ hsz 0x770 0 (by omega)
  exact ⟨by rw [p1, hpc]; decide, hr, by rw [r1, ByteArray.size_set!, hsz], c1⟩

theorem writer_82fb_b216_task0_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hsite : n.pc = 0x82FB ∨ n.pc = 0xB216) :
    let m := Bounds.tickN 2 n
    m.ram.get! 0x772 = 0 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  rcases hsite with h | h
  · obtain ⟨hsl, hw⟩ := rom_82fb_spec
    have r := writer_lda_sta_abw_exec n hc hsz 0x82FB 0x0772 0x00 h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (romSlice_prefix3 hsl (by decide)) hw (by decide) (by decide)
    exact ⟨r.2.1, r.2.2.1, r.2.2.2⟩
  · obtain ⟨hsl, hw⟩ := rom_b216_spec
    have r := writer_lda_sta_abw_exec n hc hsz 0xB216 0x0772 0x00 h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (romSlice_prefix3 hsl (by decide)) hw (by decide) (by decide)
    exact ⟨r.2.1, r.2.2.1, r.2.2.2⟩

theorem writer_8481_mode1_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8481)
    (hsz : n.ram.size = 2048) (ht : n.ram.get! 0x772 = 0) :
    let m := Bounds.tickN 2 n
    m.pc = 0x8486 ∧ m.ram.get! 0x770 = 1 ∧ m.ram.get! 0x772 = 0 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨hsl, hw⟩ := rom_8481_spec
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x8483 := by rw [p1, hpc]; decide
  have a1' : n1.a = 1 := by rw [a1, hpc]; exact ModeStep.romByteAt_of_slice hsl 1 (by decide)
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_sta_abw_ram n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
      (by rw [p1', show (0x8483 : UInt16) + 1 = 0x8484 by decide, hw]; decide)
  rw [hn2] at p2 r2 c2
  have r2_70 : n2.ram.get! 0x770 = 1 := by
    rw [r2, p1', show (0x8483 : UInt16) + 1 = 0x8484 by decide, hw, a1']
    exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 0x770 1 (by omega)
  have r2_72 : n2.ram.get! 0x772 = 0 := by
    rw [r2, p1', show (0x8483 : UInt16) + 1 = 0x8484 by decide, hw]
    change (n1.ram.set! 0x770 n1.a).get! 0x772 = 0
    rw [ModeStep.ram_get!_set!_ne _ (by rw [r1, hsz]) 0x770 0x772 _ (by omega) (by decide), r1, ht]
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
  exact ⟨by rw [p2, p1']; decide, r2_70, r2_72, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩

/-- `StartWorld1` (`$82F2: INC $0770`): when `OperMode = 0` and `OperMode_Task = 0`, yields `OperMode = 1`. -/
theorem writer_82f2_inc_0770_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x82F2)
    (hsz : n.ram.size = 2048) (hm0 : n.ram.get! 0x770 = 0) :
    let m := Bounds.tickN 1 n
    m.pc = 0x82F5 ∧ m.ram.get! 0x770 = 1 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hb : romByteAt 0x82F2 = 0xEE ∧ romWordAt 0x82F3 = 0x0770 := by native_decide
  obtain ⟨p1, _, _, _, _, r1, c1⟩ :=
    ModeStep.step_inc_abr_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) hsz (by rw [hpc]; exact hb.1)
      (by rw [hpc, show (0x82F2 : UInt16) + 1 = 0x82F3 by decide, hb.2]; decide)
  rw [tickN_succ, tickN_zero]
  have hw' : (romWordAt (n.pc + 1) &&& 0x7FF).toNat = 0x770 := by
    rw [hpc, show (0x82F2 : UInt16) + 1 = 0x82F3 by decide, hb.2]; decide
  rw [hw'] at r1
  have hr : (cpuTick.run n).2.ram.get! 0x770 = 1 := by
    rw [r1, ModeStep.ram_get!_set!_eq _ hsz 0x770 _ (by omega), hm0]; decide
  exact ⟨by rw [p1, hpc]; decide, hr, by rw [r1, ByteArray.size_set!, hsz], c1⟩

/-- `PlayerEndWorld` (`$8475: STA $0772`): when `A = 0`, clears `OperMode_Task = 0`. -/
theorem writer_8475_task0_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8475)
    (hsz : n.ram.size = 2048) (ha : n.a = 0) :
    let m := Bounds.tickN 1 n
    m.pc = 0x8478 ∧ m.ram.get! 0x772 = 0 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨hsl, hw⟩ := rom_8475_spec
  obtain ⟨p1, _, _, _, _, _, r1, c1⟩ :=
    ModeStep.step_sta_abw_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
      (by rw [hpc, show (0x8475 : UInt16) + 1 = 0x8476 by decide, hw]; decide)
  rw [tickN_succ, tickN_zero]
  have hr : (cpuTick.run n).2.ram.get! 0x772 = 0 := by
    rw [r1, hpc, show (0x8475 : UInt16) + 1 = 0x8476 by decide, hw, ha]
    exact ModeStep.ram_get!_set!_eq _ hsz 0x772 0 (by omega)
  exact ⟨by rw [p1, hpc]; decide, hr, by rw [r1, ByteArray.size_set!, hsz], c1⟩

/-- `TerminateGame` (`$9257: LDA #$00; ASL A; STA $0772; STA $07A0; STA $0770`):
sets `OperMode_Task = 0` and `OperMode = 0` in 5 ticks. -/
theorem writer_9257_terminate_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x9257)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 5 n
    m.pc = 0x9263 ∧ m.ram.get! 0x770 = 0 ∧ m.ram.get! 0x772 = 0 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨hsl, hw72, hwa0, hw70⟩ := rom_9257_spec
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x9259 := by rw [p1, hpc]; decide
  have a1' : n1.a = 0 := by rw [a1, hpc]; exact ModeStep.romByteAt_of_slice hsl 1 (by decide)
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, _, r2, c2⟩ :=
    ModeStep.step_aal_acc n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
  rw [hn2] at p2 a2 r2 c2; have p2' : n2.pc = 0x925A := by rw [p2, p1']; decide
  have a2' : n2.a = 0 := by rw [a2, a1']; decide
  obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
  obtain ⟨p3, a3, _, _, _, _, r3, c3⟩ :=
    ModeStep.step_sta_abw_ram n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
      (by rw [p2']; exact ModeStep.romByteAt_of_slice hsl 3 (by decide))
      (by rw [p2', show (0x925A : UInt16) + 1 = 0x925B by decide, hw72]; decide)
  rw [hn3] at p3 a3 r3 c3; have p3' : n3.pc = 0x925D := by rw [p3, p2']; decide
  have r3_sz : n3.ram.size = 2048 := by rw [r3, ByteArray.size_set!, r2, r1, hsz]
  have r3_72 : n3.ram.get! 0x772 = 0 := by
    rw [r3, p2', show (0x925A : UInt16) + 1 = 0x925B by decide, hw72, a2']
    exact ModeStep.ram_get!_set!_eq _ (by rw [r2, r1, hsz]) 0x772 0 (by omega)
  obtain ⟨n4, hn4⟩ : ∃ n4, (cpuTick.run n3).2 = n4 := ⟨_, rfl⟩
  obtain ⟨p4, a4, _, _, _, _, r4, c4⟩ :=
    ModeStep.step_sta_abw_ram n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide)
      (by rw [p3']; exact ModeStep.romByteAt_of_slice hsl 6 (by decide))
      (by rw [p3', show (0x925D : UInt16) + 1 = 0x925E by decide, hwa0]; decide)
  rw [hn4] at p4 a4 r4 c4; have p4' : n4.pc = 0x9260 := by rw [p4, p3']; decide
  have r4_sz : n4.ram.size = 2048 := by rw [r4, ByteArray.size_set!, r3_sz]
  have r4_72 : n4.ram.get! 0x772 = 0 := by
    rw [r4, p3', show (0x925D : UInt16) + 1 = 0x925E by decide, hwa0]
    change (n3.ram.set! 0x7A0 n3.a).get! 0x772 = 0
    rw [ModeStep.ram_get!_set!_ne _ r3_sz 0x7A0 0x772 _ (by omega) (by decide), r3_72]
  obtain ⟨n5, hn5⟩ : ∃ n5, (cpuTick.run n4).2 = n5 := ⟨_, rfl⟩
  obtain ⟨p5, _, _, _, _, _, r5, c5⟩ :=
    ModeStep.step_sta_abw_ram n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; decide)
      (by rw [p4']; exact ModeStep.romByteAt_of_slice hsl 9 (by decide))
      (by rw [p4', show (0x9260 : UInt16) + 1 = 0x9261 by decide, hw70]; decide)
  rw [hn5] at p5 r5 c5
  have r5_70 : n5.ram.get! 0x770 = 0 := by
    rw [r5, p4', show (0x9260 : UInt16) + 1 = 0x9261 by decide, hw70, a4, a3, a2']
    exact ModeStep.ram_get!_set!_eq _ r4_sz 0x770 0 (by omega)
  have r5_72 : n5.ram.get! 0x772 = 0 := by
    rw [r5, p4', show (0x9260 : UInt16) + 1 = 0x9261 by decide, hw70]
    change (n4.ram.set! 0x770 n4.a).get! 0x772 = 0
    rw [ModeStep.ram_get!_set!_ne _ r4_sz 0x770 0x772 _ (by omega) (by decide), r4_72]
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5, tickN_zero]
  exact ⟨by rw [p5, p4']; decide, r5_70, r5_72, by rw [r5, ByteArray.size_set!, r4_sz], c5⟩

#print axioms NesMario.Proofs.writer_9257_terminate_exec

end NesMario.Proofs

#print axioms NesMario.Proofs.modeStateWriterCert_true
#print axioms NesMario.Proofs.modeStateInv_boot
#print axioms NesMario.Proofs.eightModeDispatchSafe_of_modeStateInv
#print axioms NesMario.Proofs.dispatchSafe_of_ten_and_modeStateInv
#print axioms NesMario.Proofs.reducedStepSide_of_modeStateInv_and_weak
#print axioms NesMario.Proofs.entry_8212_to_8215_exec
#print axioms NesMario.Proofs.entry_b343_to_b34e_exec
#print axioms NesMario.Proofs.cpuTick_preserves_modeStateInv_outside
#print axioms NesMario.Proofs.stackClosure_preserves_modeStateInv_outside
#print axioms NesMario.Proofs.writer_001d_nine_exec
#print axioms NesMario.Proofs.writer_000e_nine_exec
#print axioms NesMario.Proofs.writer_b2bf_inc_000e_exec
#print axioms NesMario.Proofs.writer_d948_setprout_exec
#print axioms NesMario.Proofs.writer_073c_literal_exec
#print axioms NesMario.Proofs.writer_073c_inc_exec
#print axioms NesMario.Proofs.writer_0772_inc_exec
#print axioms NesMario.Proofs.writer_mode_switch_pair_exec
#print axioms NesMario.Proofs.writer_9277_continue_exec
#print axioms NesMario.Proofs.writer_8031_zero_exec
#print axioms NesMario.Proofs.writer_82fb_b216_task0_exec
#print axioms NesMario.Proofs.writer_8481_mode1_exec
#print axioms NesMario.Proofs.writer_82f2_inc_0770_exec
#print axioms NesMario.Proofs.writer_8475_task0_exec
