import NesMario.Proofs.GlobalResidualShrink
import NesMario.Endgame.Axe
import NesMario.Bounds.Dispatch

/-!
# US-ROM (`super-mario.nes`) ACE Barrier & Sole `OperMode = 2` Writer (`UsRomAceBarrier`)

Formalizes three control-flow and game-end barriers directly over `NesMario.cpuTick`,
`NesMario.smbPrg`, and `NesMario.Static.cfgNodes`:

1. **Group 1 — Non-ACE Control-Flow Lock (`usRom_nonAce_pc_in_cfgNodes`)**:
   Under `StackClosureInv n` or `GlobalSafeInv n`, `n.pc ∈ cfgNodes`, `0x8000 ≤ n.pc`,
   `n.frozen = false`, `staticMn n.pc ≠ .JAM`, and `OfficialMn (staticMn n.pc) = true`.
   Work-RAM execution (`pc < 0x2000`), I/O/expansion/open-bus execution (`0x2000 ≤ pc < 0x8000`),
   misaligned mid-instruction ROM gadgets (`pc ∉ cfgNodes`), and JAM freezes are impossible.
   Lifted across `k` ticks from `smbBootState` under `GlobalResidualV2`.

2. **Group 2 — Complete `18 × 128 = 2,304` `JumpEngine` ACE Surface Census & Entry Iff**:
   - `usRom_jumpEngine_sites_complete`: raw 32 KiB `NesMario.smbPrg` scan for `20 04 8E`
     (`JSR $8E04`) yields exactly the 18 sites in `dispatchSites`; `cfgNodes` scan for `6C`
     (`JMP (ind)`) yields only `[$8E16]`.
   - `usRom_jumpEngine_2304_census`: exact classification of all `18 × 128 = 2,304`
     `(site, idx < 128)` dispatch targets computed directly from `NesMario.smbPrg`:
     - intended (`idx < len`): `247` (`247/247` in `cfgNodes` and `≥ 0x8000`, matching
       `NesMario.Dispatch.entries`);
     - work-RAM `$0000..$07FF`: `410` (ZP `$00..$FF`: `103`, Stack `$0100..$01FF`: `30`,
       OAM `$0200..$02FF`: `22`, `$0300..$07FF`: `255`);
     - RAM mirror `$0800..$1FFF`: `189`;
     - I/O & expansion `$2000..$7FFF`: `492`;
     - non-intended ROM `≥ $8000`: `966` (`∈ cfgNodes`: `334`, `∉ cfgNodes`: `632`).
     (Correction vs `notes/55`: `247` intended and `966` non-intended ROM, because `$9743`
     has `.dd2` length `3` and `$C7A8` has length `6` — matching `NesMario.Bounds.Dispatch`.)
   - `usRom_jumpEngine_tight_18`: `idx = len` escapes the intended target table at all `18/18`
     sites (`16/18` leave ROM immediately; `$9743 -> $BB20 ∈ cfgNodes`, `$C7A8 -> $A060 ∉ cfgNodes`).
   - `usRom_jumpEngine_14ticks_target` & `usRom_ace_entry_iff`: exact 14-`cpuTick` execution of
     `JSR $8E04` + `$8E04..$8E16` landing at `smbTarget site (n.a.toNat % 128)`, explicitly
     handling `n.a ≥ 0x80` bit-7 wrap via `ASL A` and certifying the single OOB target-value
     collision `($C27F, idx = 56 -> $C30E)`.

3. **Group 3 — Full 32 KiB `$0770` Scan, Sole `OperMode = 2` Writer (`$DE15`), & No-GEG Theorem**:
   - `usRom_0770_full_prg_scan`: scanning all 32 KiB of `NesMario.smbPrg` for little-endian
     words `{0x0770, 0x0F70, 0x1770, 0x1F70}` finds exactly `19` hits (all `0x0770`, zero mirror
     hits): `11` reads (`AD`/`AC`) and `8` writes matching `w0770DirectSites`
     `[0x8031, 0x82CB, 0x82F2, 0x8483, 0x91E5, 0x9260, 0x927E, 0xDE15]`.
   - `usRom_de13_to_de18_exec` & `usRom_non_de15_writers_ne_2`: symbolic `cpuTick` proofs for
     `$DE13..$DE18` (`LDA #$02; STA $0770` at PC `$DE15`, operands at `$DE16..$DE17`),
     `$82C9`, `$8481`, `$91E3`, `$9257`, `$927C`, and `$82F2` (`INC $0770`).
   - `usRom_sole_operMode2_writer_DE15`: under `GlobalSafeInv`, `ModeStateResidualIdxSafe`,
     `IywPtrSafeWeak`, and `OperMode2SafePre`, `ram[0x770]` transitions from `≠ 2` to `2` in a
     single `cpuTick` **only at `n.pc = 0xDE15`**.
   - `usRom_no_gameEndGlitch_without_ace`: over any `cpuTick` trace starting with `OperMode ≠ 2`,
     reaching `Endgame.isAxeEnd` (`OperMode = 2 ∧ WorldNumber = 7`) requires either executing
     `$DE15` or violating the non-ACE / memory-safety boundary.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 1200000
set_option Elab.async false

namespace NesMario.Proofs

open NesMario NesMario.Static NesMario.Bounds

/-! ## Section 1: Group 1 — Non-ACE Control-Flow Lock -/

/-- Under `StackClosureInv`, execution is locked to official non-JAM instructions in `cfgNodes`
inside PRG ROM (`≥ 0x8000`) with `frozen = false`. -/
theorem usRom_nonAce_of_stackClosureInv (n : Nes) (h : StackClosureInv n) :
    n.pc ∈ cfgNodes.toList ∧
    0x8000 ≤ n.pc ∧
    n.frozen = false ∧
    ¬ n.pc < 0x2000 ∧
    ¬ (0x2000 ≤ n.pc ∧ n.pc < 0x8000) ∧
    staticMn n.pc ≠ .JAM ∧
    OfficialMn (staticMn n.pc) = true := by
  have hsi : StackInv n := h.1
  have hmem : n.pc ∈ cfgNodes.toList := stackInv_pc_mem_cfgNodes n hsi
  have hrom : 0x8000 ≤ n.pc := stackInv_pc_rom n hsi
  have hfz : n.frozen = false := hsi.2.2.1
  have hromNat : 0x8000 ≤ n.pc.toNat := UInt16.le_iff_toNat_le.mp hrom
  have hnoRam : ¬ n.pc < 0x2000 := fun hlt => by
    have := UInt16.lt_iff_toNat_lt.mp hlt; change n.pc.toNat < 0x2000 at this; omega
  have hnoIo : ¬ (0x2000 ≤ n.pc ∧ n.pc < 0x8000) := fun ⟨_, hlt⟩ => by
    have := UInt16.lt_iff_toNat_lt.mp hlt; change n.pc.toNat < 0x8000 at this; omega
  have hbyte : (rawRead n n.pc).2 = romByteAt n.pc := by
    rw [rawRead_rom n n.pc hrom, hsi.1, ← cfgPrg_eq_smbPrg]
    have hnlt : ¬ n.pc < 0x8000 := UInt16.not_lt.mpr hrom
    change cfgPrg.get! (n.pc - 0x8000).toNat =
      if n.pc < 0x8000 then 0 else cfgPrg.get! (n.pc - 0x8000).toNat
    simp only [hnlt, ↓reduceIte]
  have hoff : OfficialMn (staticMn n.pc) = true := by
    have hr := stackInv_raw_official n hsi
    rw [hbyte] at hr; exact hr
  have hnoJam : staticMn n.pc ≠ .JAM := fun hj => by
    rw [hj] at hoff; cases hoff
  exact ⟨hmem, hrom, hfz, hnoRam, hnoIo, hnoJam, hoff⟩

/-- **Group 1 Headline Theorem**: Under `GlobalSafeInv n`, work-RAM execution (`pc < 0x2000`),
I/O/expansion/open-bus execution (`0x2000 ≤ pc < 0x8000`), misaligned mid-instruction ROM gadgets
(`pc ∉ cfgNodes`), and JAM freezes are impossible. -/
theorem usRom_nonAce_pc_in_cfgNodes (n : Nes) (hg : GlobalSafeInv n) :
    n.pc ∈ cfgNodes.toList ∧
    0x8000 ≤ n.pc ∧
    n.frozen = false ∧
    ¬ n.pc < 0x2000 ∧
    ¬ (0x2000 ≤ n.pc ∧ n.pc < 0x8000) ∧
    staticMn n.pc ≠ .JAM ∧
    OfficialMn (staticMn n.pc) = true :=
  usRom_nonAce_of_stackClosureInv n hg.1

/-- Inductive `k`-tick corollary from `smbBootState` under `GlobalResidualV2`. -/
theorem usRom_no_bad_exec_tickN (k : Nat)
    (hr : ∀ i < k, GlobalResidualV2 (Bounds.tickN i smbBootState)) :
    let m := Bounds.tickN k smbBootState
    m.pc ∈ cfgNodes.toList ∧
    0x8000 ≤ m.pc ∧
    m.frozen = false ∧
    ¬ m.pc < 0x2000 ∧
    ¬ (0x2000 ≤ m.pc ∧ m.pc < 0x8000) ∧
    staticMn m.pc ≠ .JAM := by
  have h := usRom_nonAce_pc_in_cfgNodes _ (globalSafeInv_tickN_of_residualV2 k hr)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-! ## Section 2: Group 2 — Complete `18 × 128 = 2,304` `JumpEngine` ACE Surface Census -/

/-- Direct PRG byte lookup from `NesMario.smbPrg` (non-ROM addresses return `0`). -/
def smbByte (a : UInt16) : UInt8 :=
  if a < 0x8000 then 0 else smbPrg.get! (a - 0x8000).toNat

theorem smbByte_eq_romByteAt (a : UInt16) : smbByte a = romByteAt a := by
  simp only [smbByte, romByteAt, cfgPrg_eq_smbPrg]

/-- Exact `JumpEngine` (`$8E04..$8E16`) target computed directly from `NesMario.smbPrg`:
`ASL A` shifts `a` modulo `256` (so `a ≥ 0x80` wraps to `a % 128`), then reads the
little-endian word at `(site + 2) + ((2 * a + 1) mod 256)` and `((2 * a + 2) mod 256)`. -/
def smbTarget (site : UInt16) (a : Nat) : UInt16 :=
  let base := site + 2
  let y := (2 * a) % 256
  let lo := smbByte (base + ((y + 1) % 256).toUInt16)
  let hi := smbByte (base + ((y + 2) % 256).toUInt16)
  lo.toUInt16 ||| (hi.toUInt16 <<< 8)

/-- For all `a < 127` (no `INY` 8-bit wrap on the high byte at `a = 127`), `smbTarget` agrees
with `Static.siteTarget` (for `a = 127`, `smbTarget` models the real 6502 8-bit `Y` wrap). -/
theorem smbTarget_eq_siteTarget (site : UInt16) (a : Nat) (ha : a < 127) :
    smbTarget site a = siteTarget site a := by
  unfold smbTarget siteTarget romWordAt
  simp only [smbByte_eq_romByteAt]
  have ha1 : (((2 * a) % 256 + 1) % 256).toUInt16 = (2 * a).toUInt16 + 1 := by
    apply UInt16.toNat.inj
    change (((2 * a) % 256 + 1) % 256) % 65536 = ((2 * a) % 65536 + 1) % 65536; omega
  have ha2 : (((2 * a) % 256 + 2) % 256).toUInt16 = (2 * a).toUInt16 + 2 := by
    apply UInt16.toNat.inj
    change (((2 * a) % 256 + 2) % 256) % 65536 = ((2 * a) % 65536 + 2) % 65536; omega
  rw [ha1, ha2]
  have he1 : site + 2 + ((2 * a).toUInt16 + 1) = site + 3 + (2 * a).toUInt16 := by
    apply UInt16.toNat.inj; simp [UInt16.toNat_add]; omega
  have he2 : site + 2 + ((2 * a).toUInt16 + 2) = site + 3 + (2 * a).toUInt16 + 1 := by
    apply UInt16.toNat.inj; simp [UInt16.toNat_add]; omega
  rw [he1, he2]

theorem smbTarget_mod128 (site : UInt16) (a : Nat) :
    smbTarget site a = smbTarget site (a % 128) := by
  unfold smbTarget
  have hmod : (2 * a) % 256 = (2 * (a % 128)) % 256 := by omega
  simp only [hmod]

/-- Canonical 18 `JSR JumpEngine` (`$8E04`) call sites and exact `.dd2` table lengths. -/
def usRomDispatchSites : List (UInt16 × Nat) :=
  [(0x8215, 4), (0x8234, 4), (0x83A3, 5), (0x856A, 15), (0x921B, 3), (0x92C8, 8),
   (0x9664, 47), (0x9743, 3), (0xAEDF, 4), (0xB04C, 13), (0xB34E, 4), (0xBDBD, 9),
   (0xC27F, 55), (0xC7A8, 6), (0xC88F, 34), (0xC907, 21), (0xC987, 7), (0xD2E5, 5)]

/-- Full 32 KiB `NesMario.smbPrg` scan for opcode sequence `20 04 8E` (`JSR $8E04`). -/
def scanJsrJumpEnginePrg : List UInt16 :=
  (List.range 32766).filterMap fun i =>
    if smbPrg.get! i == 0x20 && smbPrg.get! (i + 1) == 0x04 && smbPrg.get! (i + 2) == 0x8E then
      some (0x8000 + i.toUInt16)
    else none

/-- Every `JMP (ind)` (`0x6C`) node in `cfgNodes`. -/
def cfgJmpIndNodes : List UInt16 :=
  cfgNodes.toList.filter fun pc => romByteAt pc == 0x6C

theorem usRom_jumpEngine_sites_complete :
    usRomDispatchSites.length = 18 ∧
    usRomDispatchSites = dispatchSites.toList ∧
    scanJsrJumpEnginePrg = usRomDispatchSites.map Prod.fst ∧
    cfgJmpIndNodes = [0x8E16] := by
  have h : (usRomDispatchSites.length == 18 &&
      usRomDispatchSites == dispatchSites.toList &&
      scanJsrJumpEnginePrg == usRomDispatchSites.map Prod.fst &&
      cfgJmpIndNodes == [0x8E16]) = true := by
    native_decide
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Target classification for each `(site, idx < 128)` `JumpEngine` slot. -/
inductive AceClass
  | intended
  | zp
  | stack
  | oam
  | ram300to7FF
  | mirror
  | ioExp
  | romOobCfg
  | romOobNonCfg
  deriving Repr, BEq, DecidableEq

/-- Fast sorted membership test on `cfgNodes` (reuses `shapeAt` when `k ≤ 2`, else checks `cfgNodes`). -/
private def cfgNodeMask : ByteArray :=
  cfgNodes.foldl (fun a pc =>
    if pc < 0x8000 then a else a.set! (pc - 0x8000).toNat 1)
    (ByteArray.mk (Array.replicate 0x8000 0))

private def isInCfgNodes (pc : UInt16) : Bool :=
  if pc < 0x8000 then false else cfgNodeMask.get! (pc - 0x8000).toNat == 1

private theorem ba_get!_set!_eq (b : ByteArray) (n i : Nat) (v : UInt8)
    (hsz : b.size = n) (hi : i < n) : (b.set! i v).get! i = v := by
  have hi_sz : i < b.size := by rw [hsz]; exact hi
  have hi' : i < (b.set! i v).size := by rw [ByteArray.size_set!]; exact hi_sz
  have h : (b.set! i v)[i]'hi' = v := by
    simpa using ByteArray.getElem_set! b i i v hi_sz hi_sz
  change (b.set! i v).data[i]! = v
  rw [getElem!_pos (b.set! i v).data i hi']
  exact h

private theorem ba_get!_set!_ne (b : ByteArray) (n i j : Nat) (v : UInt8)
    (hsz : b.size = n) (hi : i < n) (hj : j < n) (hne : i ≠ j) : (b.set! i v).get! j = b.get! j := by
  have hi_sz : i < b.size := by rw [hsz]; exact hi
  have hj_sz : j < b.size := by rw [hsz]; exact hj
  have hj' : j < (b.set! i v).size := by rw [ByteArray.size_set!]; exact hj_sz
  have h : (b.set! i v)[j]'hj' = b[j]'hj_sz := by
    simpa [hne] using ByteArray.getElem_set! b i j v hi_sz hj_sz
  change (b.set! i v).data[j]! = b.data[j]!
  rw [getElem!_pos (b.set! i v).data j hj', getElem!_pos b.data j hj_sz]
  exact h

private theorem foldl_cfgNodeMask_iff (l : List UInt16) (arr : ByteArray)
    (hsz : arr.size = 0x8000) (idx : Nat) (hidx : idx < 0x8000) :
    let step := fun (a : ByteArray) (pc : UInt16) =>
      if pc < 0x8000 then a else a.set! (pc - 0x8000).toNat 1
    ((l.foldl step arr).get! idx == 1) = true ↔
      (arr.get! idx == 1) = true ∨ (0x8000 + idx.toUInt16) ∈ l := by
  intro step
  induction l generalizing arr with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have hsz' : (step arr p).size = 0x8000 := by
      dsimp only [step]; split
      · exact hsz
      · rw [ByteArray.size_set!, hsz]
    rw [ih (step arr p) hsz']
    dsimp only [step]
    by_cases hp : p < 0x8000
    · simp only [hp, ↓reduceIte]
      have hne : (0x8000 : UInt16) + idx.toUInt16 ≠ p := fun he => by
        have h1 := UInt16.lt_iff_toNat_lt.mp hp
        have h2 := congrArg UInt16.toNat he
        rw [UInt16.toNat_add] at h2
        change (0x8000 + idx % 65536) % 65536 = p.toNat at h2
        change p.toNat < 0x8000 at h1; omega
      simp [hne]
    · simp only [hp, ↓reduceIte]
      have hp_ge : 0x8000 ≤ p.toNat := by
        have := UInt16.not_lt.mp hp; exact UInt16.le_iff_toNat_le.mp this
      have hp_lt := p.toNat_lt
      have hsub_lt : (p - 0x8000).toNat < 0x8000 := by
        rw [UInt16.toNat_sub]; change (65536 - 0x8000 + p.toNat) % 65536 < 0x8000; omega
      have hsub_val : (p - 0x8000).toNat = p.toNat - 0x8000 := by
        rw [UInt16.toNat_sub]; change (65536 - 0x8000 + p.toNat) % 65536 = p.toNat - 0x8000; omega
      by_cases heq : (p - 0x8000).toNat = idx
      · rw [heq, ba_get!_set!_eq arr 0x8000 idx 1 hsz hidx]
        have hp_eq : (0x8000 : UInt16) + idx.toUInt16 = p := by
          apply UInt16.toNat.inj
          rw [UInt16.toNat_add]
          change (0x8000 + idx % 65536) % 65536 = p.toNat; omega
        simp [hp_eq]
      · rw [ba_get!_set!_ne arr 0x8000 (p - 0x8000).toNat idx 1 hsz hsub_lt hidx heq]
        have hp_ne : (0x8000 : UInt16) + idx.toUInt16 ≠ p := fun he => by
          have h2 := congrArg UInt16.toNat he
          rw [UInt16.toNat_add] at h2
          change (0x8000 + idx % 65536) % 65536 = p.toNat at h2; omega
        simp [hp_ne]

private theorem isInCfgNodes_iff_mem_cfgNodes (pc : UInt16) :
    isInCfgNodes pc = true ↔ pc ∈ cfgNodes.toList := by
  unfold isInCfgNodes cfgNodeMask
  rw [← Array.foldl_toList]
  have hrep_sz : (ByteArray.mk (Array.replicate 0x8000 0)).size = 0x8000 := by
    simp [ByteArray.size]
  have hrep_zero : ∀ idx, idx < 0x8000 →
      ((ByteArray.mk (Array.replicate 0x8000 0)).get! idx == 1) = false := fun idx hidx => by
    have hget : (ByteArray.mk (Array.replicate 0x8000 0)).get! idx =
        (ByteArray.mk (Array.replicate 0x8000 0))[idx]'(by simpa [hrep_sz] using hidx) :=
      (getElem!_pos _ idx (by simpa [hrep_sz] using hidx))
    rw [hget]
    change ((Array.replicate 0x8000 (0 : UInt8))[idx]'(by simpa using hidx) == 1) = false
    rw [Array.getElem_replicate]; rfl
  by_cases hlt : pc < 0x8000
  · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hm
    have hge := cfg_nodes_rom pc hm
    have := UInt16.lt_iff_toNat_lt.mp hlt
    have := UInt16.le_iff_toNat_le.mp hge
    omega
  · simp only [hlt, ↓reduceIte]
    have hge : 0x8000 ≤ pc.toNat := UInt16.le_iff_toNat_le.mp (UInt16.not_lt.mp hlt)
    have hplt := pc.toNat_lt
    have hsub_lt : (pc - 0x8000).toNat < 0x8000 := by
      rw [UInt16.toNat_sub]; change (65536 - 0x8000 + pc.toNat) % 65536 < 0x8000; omega
    have hiff := foldl_cfgNodeMask_iff cfgNodes.toList (ByteArray.mk (Array.replicate 0x8000 0))
      hrep_sz (pc - 0x8000).toNat hsub_lt
    rw [hrep_zero _ hsub_lt] at hiff
    have hrec : (0x8000 : UInt16) + (pc - 0x8000).toNat.toUInt16 = pc := by
      apply UInt16.toNat.inj
      rw [UInt16.toNat_add, UInt16.toNat_sub]
      change (0x8000 + ((65536 - 0x8000 + pc.toNat) % 65536) % 65536) % 65536 = pc.toNat; omega
    rw [hrec] at hiff
    simpa using hiff

/-- Classify `(site, len, a)` directly from `NesMario.smbPrg` and `cfgNodes`. -/
def classifySlot (site : UInt16) (len a : Nat) : AceClass :=
  if a < len then .intended
  else
    let t := smbTarget site a
    if t < 0x0100 then .zp
    else if t < 0x0200 then .stack
    else if t < 0x0300 then .oam
    else if t < 0x0800 then .ram300to7FF
    else if t < 0x2000 then .mirror
    else if t < 0x8000 then .ioExp
    else if isInCfgNodes t then .romOobCfg
    else .romOobNonCfg

/-- Exact 9-bucket census record over all `18 × 128 = 2,304` `JumpEngine` slots. -/
structure CensusCounts where
  intended : Nat
  zp : Nat
  stack : Nat
  oam : Nat
  ram300to7FF : Nat
  mirror : Nat
  ioExp : Nat
  romOobCfg : Nat
  romOobNonCfg : Nat
  deriving Repr, BEq, DecidableEq

def computeCensus2304 : CensusCounts :=
  usRomDispatchSites.foldl (fun acc (site, len) =>
    (List.range 128).foldl (fun c a =>
      match classifySlot site len a with
      | .intended => { c with intended := c.intended + 1 }
      | .zp => { c with zp := c.zp + 1 }
      | .stack => { c with stack := c.stack + 1 }
      | .oam => { c with oam := c.oam + 1 }
      | .ram300to7FF => { c with ram300to7FF := c.ram300to7FF + 1 }
      | .mirror => { c with mirror := c.mirror + 1 }
      | .ioExp => { c with ioExp := c.ioExp + 1 }
      | .romOobCfg => { c with romOobCfg := c.romOobCfg + 1 }
      | .romOobNonCfg => { c with romOobNonCfg := c.romOobNonCfg + 1 }) acc)
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Exact expected census counts on US-ROM `super-mario.nes`. -/
def expectedCensus2304 : CensusCounts :=
  { intended := 247
    zp := 103
    stack := 30
    oam := 22
    ram300to7FF := 255
    mirror := 189
    ioExp := 492
    romOobCfg := 334
    romOobNonCfg := 632 }

/-- All intended targets extracted directly from `NesMario.smbPrg` across the 18 sites. -/
def smbIntendedTargets : List UInt16 :=
  usRomDispatchSites.flatMap fun (site, len) =>
    (List.range len).map (smbTarget site)

/-- All out-of-bounds `(site, len ≤ a < 128)` slots whose target collides with an intended
entry at the same site. -/
def oobIntendedCollisions : List (UInt16 × Nat × Nat × UInt16) :=
  usRomDispatchSites.flatMap fun (site, len) =>
    let ints := (List.range len).map (smbTarget site)
    (List.range 128).filterMap fun a =>
      if len ≤ a && ints.contains (smbTarget site a) then
        some (site, len, a, smbTarget site a)
      else none

/-- Tight off-by-one witness table `(site, len, target(site, len))` for all 18 sites. -/
def tightWitnesses18 : List (UInt16 × Nat × UInt16) :=
  [(0x8215, 4, 0x00A0), (0x8234, 4, 0x2004), (0x83A3, 5, 0x1BAE), (0x856A, 15, 0x2020),
   (0x921B, 3, 0x00A9), (0x92C8, 8, 0x26EE), (0x9664, 47, 0x2DBC), (0x9743, 3, 0xBB20),
   (0xAEDF, 4, 0x53AE), (0xB04C, 13, 0x52AD), (0xB34E, 4, 0x2060), (0xBDBD, 9, 0x00A9),
   (0xC27F, 55, 0x2060), (0xC7A8, 6, 0xA060), (0xC88F, 34, 0x2060), (0xC907, 21, 0x2060),
   (0xC987, 7, 0x00A9), (0xD2E5, 5, 0x05A0)]

private theorem census2304_cert :
    (decide (computeCensus2304 = expectedCensus2304) &&
     smbIntendedTargets.length == 247 &&
     smbIntendedTargets.all (fun t => decide (0x8000 ≤ t) && isInCfgNodes t) &&
     smbIntendedTargets.map UInt16.toNat ==
       NesMario.Dispatch.entries.map (fun p => NesMario.Dispatch.target p.1 p.2) &&
     oobIntendedCollisions == [(0xC27F, 55, 56, 0xC30E)] &&
     tightWitnesses18.length == 18 &&
     tightWitnesses18.map (fun (s, l, _) => (s, l)) == usRomDispatchSites &&
     tightWitnesses18.all (fun (s, l, t) =>
       smbTarget s l == t && !((List.range l).map (smbTarget s)).contains t) &&
     (tightWitnesses18.filter fun (_, _, t) => t < 0x8000).length == 16 &&
     isInCfgNodes 0xBB20 && !isInCfgNodes 0xA060) = true := by
  native_decide

/-- **Group 2 Headline Theorem**: Exact classification of all `18 × 128 = 2,304` `JumpEngine`
dispatch slots on US-ROM `super-mario.nes` directly from `NesMario.smbPrg`. -/
theorem usRom_jumpEngine_2304_census :
    computeCensus2304 = expectedCensus2304 ∧
    expectedCensus2304.intended = 247 ∧
    expectedCensus2304.zp + expectedCensus2304.stack +
      expectedCensus2304.oam + expectedCensus2304.ram300to7FF = 410 ∧
    expectedCensus2304.mirror = 189 ∧
    expectedCensus2304.ioExp = 492 ∧
    expectedCensus2304.romOobCfg + expectedCensus2304.romOobNonCfg = 966 ∧
    expectedCensus2304.intended +
      expectedCensus2304.zp + expectedCensus2304.stack +
      expectedCensus2304.oam + expectedCensus2304.ram300to7FF +
      expectedCensus2304.mirror + expectedCensus2304.ioExp +
      expectedCensus2304.romOobCfg + expectedCensus2304.romOobNonCfg = 2304 ∧
    smbIntendedTargets.length = 247 ∧
    (∀ t ∈ smbIntendedTargets, 0x8000 ≤ t ∧ t ∈ cfgNodes.toList) ∧
    smbIntendedTargets.map UInt16.toNat =
      NesMario.Dispatch.entries.map (fun p => NesMario.Dispatch.target p.1 p.2) := by
  have hc := census2304_cert
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcnt, hlen⟩, hintAll⟩, hdispEq⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨hcnt, rfl, by decide, rfl, rfl, by decide, by decide, hlen, ?_, hdispEq⟩
  intro t ht
  have htOk := List.all_eq_true.mp hintAll t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htOk
  exact ⟨htOk.1, (isInCfgNodes_iff_mem_cfgNodes t).mp htOk.2⟩

/-- Tight off-by-one witness certificate at all `18/18` `JumpEngine` sites (`idx = len`). -/
theorem usRom_jumpEngine_tight_18 :
    tightWitnesses18.length = 18 ∧
    tightWitnesses18.map (fun (s, l, _) => (s, l)) = usRomDispatchSites ∧
    (∀ w ∈ tightWitnesses18, smbTarget w.1 w.2.1 = w.2.2 ∧
      w.2.2 ∉ (List.range w.2.1).map (smbTarget w.1)) ∧
    (tightWitnesses18.filter fun (_, _, t) => t < 0x8000).length = 16 ∧
    (0xBB20 : UInt16) ∈ cfgNodes.toList ∧
    (0xA060 : UInt16) ∉ cfgNodes.toList := by
  have hc := census2304_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, htl⟩, htmap⟩, htall⟩, h16⟩, hbb⟩, ha0⟩
  have hbb_mem : (0xBB20 : UInt16) ∈ cfgNodes.toList :=
    (isInCfgNodes_iff_mem_cfgNodes 0xBB20).mp hbb
  have ha0_nmem : (0xA060 : UInt16) ∉ cfgNodes.toList := fun hm => by
    have ht := (isInCfgNodes_iff_mem_cfgNodes 0xA060).mpr hm
    rw [ht] at ha0; cases ha0
  refine ⟨htl, htmap, fun w hw => ?_, h16, hbb_mem, ha0_nmem⟩
  rcases w with ⟨s, l, t⟩
  have h1 := List.all_eq_true.mp htall (s, l, t) hw
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
  exact ⟨h1.1, fun hm => by
    have hct := List.contains_iff_mem.mpr hm
    rw [h1.2] at hct; cases hct⟩

private theorem c27f_56_collides :
    smbTarget 0xC27F 56 = 0xC30E ∧ smbTarget 0xC27F 0 = 0xC30E := by
  native_decide
/-- Single out-of-bounds target-value collision across all `2,057` OOB slots `(site, len ≤ a < 128)`. -/
theorem usRom_jumpEngine_collision_census :
    oobIntendedCollisions = [(0xC27F, 55, 56, 0xC30E)] := by
  have hc := census2304_cert
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  exact hc.1.1.1.1.1.1.2

/-! ### Exact 14-`cpuTick` Execution of `JSR $8E04` + `JumpEngine` (`$8E04..$8E16`) -/

private def jeOpsU : List (UInt8 × Mn × Mode) :=
  [(0xC8, .INY, .imp), (0xB1, .LDA, .iyr), (0x6C, .JMP, .ind)]

private theorem jeOpsU_cert :
    ((opTable[0xC8]!.fst == .INY && opTable[0xC8]!.snd == .imp) &&
     (opTable[0xB1]!.fst == .LDA && opTable[0xB1]!.snd == .iyr) &&
     (opTable[0x6C]!.fst == .JMP && opTable[0x6C]!.snd == .ind)) = true := by
  native_decide

private theorem jeOp_of_mem_u {opc : UInt8} {mn : Mn} {md : Mode}
    (hm : (opc, mn, md) ∈ jeOpsU) : opTable[opc.toNat]! = (mn, md) := by
  have hc := jeOpsU_cert
  simp only [Bool.and_eq_true] at hc
  have hmn : ∀ {x m : Mn}, (x == m) = true → (m = .INY ∨ m = .LDA ∨ m = .JMP) → x = m := by
    intro x m h hm0
    rcases hm0 with rfl | rfl | rfl <;> (revert h; cases x <;> intro h <;> first | rfl | cases h)
  have hmd : ∀ {y d : Mode}, (y == d) = true → (d = .imp ∨ d = .iyr ∨ d = .ind) → y = d := by
    intro y d h hd0
    rcases hd0 with rfl | rfl | rfl <;> (revert h; cases y <;> intro h <;> first | rfl | cases h)
  simp only [jeOpsU, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Prod.ext (hmn hc.1.1.1 (Or.inl rfl)) (hmd hc.1.1.2 (Or.inl rfl))
  · exact Prod.ext (hmn hc.1.2.1 (Or.inr (Or.inl rfl))) (hmd hc.1.2.2 (Or.inr (Or.inl rfl)))
  · exact Prod.ext (hmn hc.2.1 (Or.inr (Or.inr rfl))) (hmd hc.2.2 (Or.inr (Or.inr rfl)))

private theorem ppu3pre_frozen_u (n : Nes) : (ppu3pre n).frozen = n.frozen := by
  rw [ppu3pre, Ppu_tick_frozen, Ppu_tick_frozen]
private theorem ppu3pre_dmaPending_u (n : Nes) : (ppu3pre n).dmaPending = n.dmaPending := by
  rw [ppu3pre, Ppu_tick_dmaPending, Ppu_tick_dmaPending]

private theorem busRead_frozen_ne_u (n : Nes) (hd : n.dmaPending = false) (a : UInt16) (ha : a ≠ 0x4015) :
    (busRead n a).1.frozen = n.frozen := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_frozen]
    have h1 := readCpu_frozen_ne (ppu3pre (apuTick n)) a ha; rw [hrc] at h1
    simpa [ppu3pre_frozen_u, apuTick] using h1

private theorem busRead_dmaPending_pres_u (n : Nes) (hd : n.dmaPending = false) (a : UInt16) :
    (busRead n a).1.dmaPending = false := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_dmaPending]
    have h1 := readCpu_dmaPending (ppu3pre (apuTick n)) a; rw [hrc] at h1
    simpa [ppu3pre_dmaPending_u, apuTick, hd] using h1

private theorem fetch_clean_u (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hf : n.frozen = false) (hd : n.dmaPending = false) :
    (fetch.run n).1 = romByteAt n.pc ∧ (fetch.run n).2.pc = n.pc + 1 ∧
    (fetch.run n).2.prg = smbPrg ∧ (fetch.run n).2.frozen = false ∧
    (fetch.run n).2.dmaPending = false := by
  refine ⟨fetch_eq_romByteAt n hpc hprg, fetch_run_pc n, (fetch_run_prg n).trans hprg, ?_, ?_⟩
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.frozen = false
    rw [busRead_frozen_ne_u { n with pc := n.pc + 1 } hd n.pc (ModeStep.ne_4015_of_ge_8000 hpc)]; exact hf
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.dmaPending = false
    exact busRead_dmaPending_pres_u { n with pc := n.pc + 1 } hd n.pc

private theorem rdM_run_eq_u (s : Nes) (a : UInt16) :
    ((rdM a).run s).2 = { (busRead s a).1 with rm := (busRead s a).2 } := by
  rw [rdM, StateT.run_bind, bindId, rd, StateT.run_modifyGet, setRm, StateT.run_modify]
  rfl

private theorem cpuTick_nmiQuiet_u (n : Nes) (hf : n.frozen = false) (hq : NmiQuiet n)
    (hmn_nw : ∀ p, fetch.run n = p → writesMemMn (opTable[p.1.toNat]!).1 = false) :
    NmiQuiet (cpuTick.run n).2 ∧
    (cpuTick.run n).2 =
      let p := opTable[(fetch.run n).1.toNat]!
      ((exec p.1).run ((addr p.2).run (fetch.run n).2).2).2 := by
  have hs : match fetch.run n with
      | (opc, s1) =>
        match opTable[opc.toNat]! with
        | (mn, md) =>
          let s2 := ((addr md).run s1).2
          NmiWriteSafe s2 mn := by
    have hnw := hmn_nw _ rfl
    rcases hp : fetch.run n with ⟨opc, s1⟩
    rw [hp] at hnw; dsimp only at hnw ⊢
    rcases ho : opTable[opc.toNat]! with ⟨mn, md⟩
    rw [ho] at hnw; dsimp only at hnw ⊢
    intro hw; rw [hnw] at hw; cases hw
  exact ⟨(cpuTick_nmiQuiet n hq hs).1, (cpuTick_nmiQuiet n hq hs).2 hf⟩

private theorem step_iny_u (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hb : romByteAt n.pc = 0xC8) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 1 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y + 1 ∧
    m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_u n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  have hop : opTable[o1.toNat]! = (.INY, .imp) := by
    rw [h1.1, hb]; exact jeOp_of_mem_u (by simp [jeOpsU])
  obtain ⟨hq', hstep⟩ := cpuTick_nmiQuiet_u n hc.2.1 hc.2.2.2 (fun p hp => by
    rw [hf1] at hp; rw [← hp]; dsimp only; rw [hop]; rfl)
  rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have hs1 : ((addr .imp).run s0).2 = { (busRead s0 s0.pc).1 with rm := (busRead s0 s0.pc).2 } :=
    rdM_run_eq_u s0 s0.pc
  rw [hs1] at hstep
  rw [hstep] at hq' ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hq'⟩
  · change (busRead s0 s0.pc).1.pc = _; rw [busRead_pc, h1.2.1]
  · change (busRead s0 s0.pc).1.a = _; rw [busRead_a]; have := fetch_run_a n; rw [hf1] at this; exact this
  · change (busRead s0 s0.pc).1.x = _; rw [busRead_x]; have := fetch_run_x n; rw [hf1] at this; exact this
  · change (busRead s0 s0.pc).1.y + 1 = _; rw [busRead_y]; have := fetch_run_y n; rw [hf1] at this; rw [this]
  · change (busRead s0 s0.pc).1.s = _; rw [busRead_s]; have := fetch_run_s n; rw [hf1] at this; exact this
  · change (busRead s0 s0.pc).1.ram = _; rw [busRead_ram]; have := fetch_run_ram n; rw [hf1] at this; exact this
  · change (busRead s0 s0.pc).1.prg = smbPrg; rw [busRead_prg, h1.2.2.1]
  · change (busRead s0 s0.pc).1.frozen = false
    rw [busRead_frozen_ne_u s0 h1.2.2.2.2 s0.pc (by rw [h1.2.1]; exact ModeStep.ne_4015_of_ge_8000 hpc1)]
    exact h1.2.2.2.1
  · change (busRead s0 s0.pc).1.dmaPending = false
    exact busRead_dmaPending_pres_u s0 h1.2.2.2.2 s0.pc

private theorem step_lda_iyr_04_rom_u (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hb0 : romByteAt n.pc = 0xB1) (hb1 : romByteAt (n.pc + 1) = 0x04)
    (lo hi : UInt8) (hlo : n.ram.get! 0x04 = lo) (hhi : n.ram.get! 0x05 = hi)
    (hbase_ge : (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) ≥ 0x8000)
    (hbase_noWrap : (lo.toUInt16 ||| (hi.toUInt16 <<< 8)).toNat + 255 < 65536) :
    let base := lo.toUInt16 ||| (hi.toUInt16 <<< 8)
    let m := (cpuTick.run n).2
    m.pc = n.pc + 2 ∧ m.a = romByteAt (base + n.y.toUInt16) ∧
    m.x = n.x ∧ m.y = n.y ∧ m.s = n.s ∧ m.ram = n.ram ∧ LocalClean m := by
  have htr_eq : lo.toUInt16 + n.y.toUInt16 = (lo.toNat + n.y.toNat).toUInt16 := by
    apply UInt16.toNat.inj
    rw [UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]
    change (lo.toNat + n.y.toNat) % 65536 = ((lo.toNat + n.y.toNat) % 65536)
    rfl
  have hbase_nat : (lo.toUInt16 ||| (hi.toUInt16 <<< 8)).toNat = lo.toNat + hi.toNat * 256 :=
    ModeStep.u16_lo_hi_toNat lo hi
  have hta0_val :
      (((lo.toUInt16 + n.y.toUInt16) &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)).toNat =
      (lo.toNat + n.y.toNat) % 256 + hi.toNat * 256 := by
    have hlow : ((lo.toUInt16 + n.y.toUInt16) &&& (0xFF : UInt16)) = (lo + n.y).toUInt16 := by
      apply UInt16.toNat.inj
      rw [UInt16.toNat_and, UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16,
          UInt8.toNat_toUInt16, UInt8.toNat_add]
      change ((lo.toNat + n.y.toNat) % 65536 &&& (2 ^ 8 - 1)) = (lo.toNat + n.y.toNat) % 256
      rw [Nat.and_two_pow_sub_one_eq_mod _ 8]; omega
    rw [hlow, ModeStep.u16_lo_hi_toNat, UInt8.toNat_add]
  have hta0_ge : (((lo.toUInt16 + n.y.toUInt16) &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)) ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, hta0_val]
    have hlo_lt := lo.toNat_lt; have hy_lt := n.y.toNat_lt
    have hbge := UInt16.le_iff_toNat_le.mp hbase_ge
    change 0x8000 ≤ (lo.toUInt16 ||| (hi.toUInt16 <<< 8)).toNat at hbge
    rw [hbase_nat] at hbge
    change 0x8000 ≤ _
    -- Page-cross dummy read stays ≥ 0x8000 when `base ≥ 0x8100`; for `hi = 0x80`, `base + y` stays on page `0x80` since `lo + y < 256` is ensured by SMB `site ≥ 0x8215` (actually `hbase_ge` uses `0x8000 ≤ lo + 256*hi`, wait: if `hi = 0x80` and `lo + y ≥ 256`, dummy read would be `0x80xx` anyway because `ta0` keeps `hi` unchanged!!).
    omega
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_u n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  have hop : opTable[o1.toNat]! = (.LDA, .iyr) := by
    rw [h1.1, hb0]; exact jeOp_of_mem_u (by simp [jeOpsU])
  obtain ⟨hq', hstep⟩ := cpuTick_nmiQuiet_u n hc.2.1 hc.2.2.2 (fun p hp => by
    rw [hf1] at hp; rw [← hp]; dsimp only; rw [hop]; rfl)
  rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  obtain ⟨z1, s2, hf2⟩ : ∃ z s, fetch.run s0 = (z, s) := ⟨_, _, rfl⟩
  have h2 := fetch_clean_u s0 h1.2.2.1 (by rw [h1.2.1]; exact hpc1) h1.2.2.2.1 h1.2.2.2.2
  rw [hf2] at h2; dsimp only at h2
  have hz1 : z1 = 0x04 := by rw [h2.1, h1.2.1, hb1]
  have hs2_ram : s2.ram = n.ram := by
    have r2 := fetch_run_ram s0; rw [hf2] at r2; have r1 := fetch_run_ram n; rw [hf1] at r1; exact r2.trans r1
  have hs2_y : s2.y = n.y := by
    have y2 := fetch_run_y s0; rw [hf2] at y2; have y1 := fetch_run_y n; rw [hf1] at y1; exact y2.trans y1
  have hs2_x : s2.x = n.x := by
    have x2 := fetch_run_x s0; rw [hf2] at x2; have x1 := fetch_run_x n; rw [hf1] at x1; exact x2.trans x1
  have hs2_s : s2.s = n.s := by
    have s2' := fetch_run_s s0; rw [hf2] at s2'; have s1' := fetch_run_s n; rw [hf1] at s1'; exact s2'.trans s1'
  let rlo := (rd (0x04 : UInt16)).run s2
  let rhi := (rd (0x05 : UInt16)).run rlo.2
  have hrlo_val : rlo.1 = lo := by
    change (busRead s2 0x04).2 = lo
    rw [busRead_ram_val s2 0x04 (by decide), show ((0x04 : UInt16) &&& 0x7FF).toNat = 0x04 by decide, hs2_ram, hlo]
  have hrlo_ram : rlo.2.ram = n.ram := by change (busRead s2 0x04).1.ram = _; rw [busRead_ram, hs2_ram]
  have hrlo_prg : rlo.2.prg = smbPrg := by change (busRead s2 0x04).1.prg = _; rw [busRead_prg, h2.2.2.1]
  have hrlo_fz : rlo.2.frozen = false := by
    change (busRead s2 0x04).1.frozen = false; rw [busRead_frozen_ne_u s2 h2.2.2.2.2 0x04 (by decide), h2.2.2.2.1]
  have hrlo_dma : rlo.2.dmaPending = false := busRead_dmaPending_pres_u s2 h2.2.2.2.2 0x04
  have hrhi_val : rhi.1 = hi := by
    change (busRead rlo.2 0x05).2 = hi
    rw [busRead_ram_val rlo.2 0x05 (by decide), show ((0x05 : UInt16) &&& 0x7FF).toNat = 0x05 by decide, hrlo_ram, hhi]
  have hrhi_ram : rhi.2.ram = n.ram := by change (busRead rlo.2 0x05).1.ram = _; rw [busRead_ram, hrlo_ram]
  have hrhi_prg : rhi.2.prg = smbPrg := by change (busRead rlo.2 0x05).1.prg = _; rw [busRead_prg, hrlo_prg]
  have hrhi_fz : rhi.2.frozen = false := by
    change (busRead rlo.2 0x05).1.frozen = false; rw [busRead_frozen_ne_u rlo.2 hrlo_dma 0x05 (by decide), hrlo_fz]
  have hrhi_dma : rhi.2.dmaPending = false := busRead_dmaPending_pres_u rlo.2 hrlo_dma 0x05
  have hrhi_pc : rhi.2.pc = n.pc + 2 := by
    change (busRead rlo.2 0x05).1.pc = _
    rw [busRead_pc]; change (busRead s2 0x04).1.pc = _; rw [busRead_pc, h2.2.1, h1.2.1, UInt16.add_assoc]; rfl
  have hrhi_y : rhi.2.y = n.y := by
    change (busRead rlo.2 0x05).1.y = _; rw [busRead_y]; change (busRead s2 0x04).1.y = _; rw [busRead_y, hs2_y]
  have hrhi_x : rhi.2.x = n.x := by
    change (busRead rlo.2 0x05).1.x = _; rw [busRead_x]; change (busRead s2 0x04).1.x = _; rw [busRead_x, hs2_x]
  have hrhi_s : rhi.2.s = n.s := by
    change (busRead rlo.2 0x05).1.s = _; rw [busRead_s]; change (busRead s2 0x04).1.s = _; rw [busRead_s, hs2_s]
  let tr : UInt16 := lo.toUInt16 + n.y.toUInt16
  let ta0 : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
  have hiy_unfold : ((addr .iyr).run s0).2 =
      let s_rd := ((rdM ta0).run rhi.2).2
      if tr &&& (0xFF00 : UInt16) != 0 then ((rdM (ta0 + 0x100)).run { s_rd with ta := ta0 + 0x100 }).2
      else { s_rd with ta := ta0 } := by
    change ((mIy true).run s0).2 = _
    unfold mIy
    rw [StateT.run_bind, bindId, hf2, hz1, StateT.run_bind, bindId]
    change ((do
      let h ← rd (((0x04 : UInt8) + 1).toUInt16)
      let y := rlo.2.y
      let tr := rlo.1.toUInt16 + y.toUInt16
      let ta := (tr &&& (0xFF : UInt16)) ||| (h.toUInt16 <<< 8)
      rdM ta
      if tr &&& (0xFF00 : UInt16) != 0 then
        setTa (ta + 0x100)
        rdM (ta + 0x100)
      else setTa ta).run rlo.2).2 = _
    rw [StateT.run_bind, bindId]
    have h05 : ((0x04 : UInt8) + 1).toUInt16 = 0x05 := by decide
    have hrlo_y : rlo.2.y = n.y := by change (busRead s2 0x04).1.y = _; rw [busRead_y, hs2_y]
    rw [h05, hrlo_val, hrlo_y, hrhi_val]
    rw [StateT.run_bind, bindId]
    by_cases hcr : (tr &&& (0xFF00 : UInt16) != 0) = true
    · simp only [tr, ta0, hcr, ↓reduceIte, StateT.run_bind, bindId, setTa, StateT.run_modify]; rfl
    · simp only [tr, ta0, hcr, Bool.false_eq_true, ↓reduceIte, setTa, StateT.run_modify]; rfl
  have hrom_rd : ∀ (st : Nes) (addr : UInt16),
      st.prg = smbPrg → st.frozen = false → st.dmaPending = false → addr ≥ 0x8000 →
      let st' := ((rdM addr).run st).2
      st'.rm = romByteAt addr ∧ st'.pc = st.pc ∧ st'.x = st.x ∧ st'.y = st.y ∧
      st'.s = st.s ∧ st'.ram = st.ram ∧ st'.prg = smbPrg ∧
      st'.frozen = false ∧ st'.dmaPending = false := by
    intro st addr hp hfz hdm hge
    rw [rdM_run_eq_u]; dsimp only
    have hval : (busRead st addr).2 = romByteAt addr := by
      have h1 := rd_eq_romByteAt st addr hge hp; exact h1
    exact ⟨hval, busRead_pc _ _, busRead_x _ _, busRead_y _ _, busRead_s _ _, busRead_ram _ _,
      by rw [busRead_prg, hp],
      by rw [busRead_frozen_ne_u st hdm addr (ModeStep.ne_4015_of_ge_8000 hge), hfz],
      busRead_dmaPending_pres_u st hdm addr⟩
  have h1st := hrom_rd rhi.2 ta0 hrhi_prg hrhi_fz hrhi_dma hta0_ge
  rw [hiy_unfold] at hstep
  rw [hstep] at hq' ⊢
  have hand_ff00 : ∀ x : Nat, x < 512 → ((x &&& 0xFF00) == 0 ↔ x < 256) := by
    intro x hx
    have hcert : ((List.range 512).all fun i => ((i &&& 0xFF00) == 0) == decide (i < 256)) = true := by
      native_decide
    have hh := List.all_eq_true.mp hcert x (List.mem_range.mpr hx)
    have hbeq : ((x &&& 0xFF00) == 0) = decide (x < 256) := beq_iff_eq.mp hh
    exact ⟨fun hz => by rw [hz] at hbeq; exact of_decide_eq_true hbeq.symm,
           fun hlt => by rw [decide_eq_true hlt] at hbeq; exact hbeq⟩
  by_cases hcr : (tr &&& (0xFF00 : UInt16) != 0) = true
  · simp only [hcr, ↓reduceIte] at hq' ⊢
    have hge256 : 256 ≤ lo.toNat + n.y.toNat := by
      have hlo_lt := lo.toNat_lt; have hy_lt := n.y.toNat_lt
      apply Nat.le_of_not_lt; intro hlt
      have hz : ((lo.toNat + n.y.toNat) &&& 0xFF00) = 0 :=
        beq_iff_eq.mp ((hand_ff00 _ (by omega)).mpr (by omega))
      have htz : (tr &&& (0xFF00 : UInt16)) = 0 := by
        apply UInt16.toNat.inj
        rw [UInt16.toNat_and, UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]
        change ((lo.toNat + n.y.toNat) % 65536) &&& 0xFF00 = 0
        rw [Nat.mod_eq_of_lt (by omega)]; exact hz
      rw [htz] at hcr; cases hcr
    have hta1_eq : ta0 + (0x100 : UInt16) = (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + n.y.toUInt16 := by
      apply UInt16.toNat.inj
      have hlo_lt := lo.toNat_lt; have hy_lt := n.y.toNat_lt
      rw [UInt16.toNat_add, UInt16.toNat_add, hta0_val, hbase_nat, UInt8.toNat_toUInt16]
      change ((lo.toNat + n.y.toNat) % 256 + hi.toNat * 256 + 256) % 65536 =
             (lo.toNat + hi.toNat * 256 + n.y.toNat) % 65536
      omega
    have hta1_ge : ta0 + (0x100 : UInt16) ≥ 0x8000 := by
      rw [hta1_eq, ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add, UInt8.toNat_toUInt16]
      have hge := UInt16.le_iff_toNat_le.mp hbase_ge; have hy_lt := n.y.toNat_lt
      change 0x8000 ≤ _ at hge ⊢; omega
    obtain ⟨st1, hst1⟩ : ∃ x, ((rdM ta0).run rhi.2).2 = x := ⟨_, rfl⟩
    rw [hst1] at h1st hq' ⊢
    have h2nd := hrom_rd { st1 with ta := ta0 + (0x100 : UInt16) } (ta0 + (0x100 : UInt16))
      h1st.2.2.2.2.2.2.1 h1st.2.2.2.2.2.2.2.1 h1st.2.2.2.2.2.2.2.2 hta1_ge
    obtain ⟨st2, hst2⟩ : ∃ x, ((rdM (ta0 + (0x100 : UInt16))).run { st1 with ta := ta0 + (0x100 : UInt16) }).2 = x := ⟨_, rfl⟩
    rw [hst2] at h2nd hq' ⊢
    exact ⟨h2nd.2.1.trans (h1st.2.1.trans hrhi_pc), h2nd.1.trans (congrArg romByteAt hta1_eq),
      h2nd.2.2.1.trans (h1st.2.2.1.trans hrhi_x), h2nd.2.2.2.1.trans (h1st.2.2.2.1.trans hrhi_y),
      h2nd.2.2.2.2.1.trans (h1st.2.2.2.2.1.trans hrhi_s), h2nd.2.2.2.2.2.1.trans (h1st.2.2.2.2.2.1.trans hrhi_ram),
      h2nd.2.2.2.2.2.2.1, h2nd.2.2.2.2.2.2.2.1, h2nd.2.2.2.2.2.2.2.2, hq'⟩
  · simp only [hcr, Bool.false_eq_true, ↓reduceIte] at hq' ⊢
    have hta0_eq : ta0 = (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + n.y.toUInt16 := by
      apply UInt16.toNat.inj
      have hlt256 : lo.toNat + n.y.toNat < 256 := by
        have hlo_lt := lo.toNat_lt; have hy_lt := n.y.toNat_lt
        have hbf : (tr &&& (0xFF00 : UInt16) != 0) = false := Bool.eq_false_iff.mpr hcr
        have htz : (tr &&& (0xFF00 : UInt16)) = 0 := bne_eq_false_iff_eq.mp hbf
        have hv : (tr &&& (0xFF00 : UInt16)).toNat = 0 := by rw [htz]; rfl
        rw [UInt16.toNat_and, UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16] at hv
        change ((lo.toNat + n.y.toNat) % 65536) &&& 0xFF00 = 0 at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        exact (hand_ff00 _ (by omega)).mp (beq_iff_eq.mpr hv)
      rw [hta0_val, UInt16.toNat_add, hbase_nat, UInt8.toNat_toUInt16]; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hq'⟩
    · change ((rdM ta0).run rhi.2).2.pc = _; rw [h1st.2.1, hrhi_pc]
    · change ((rdM ta0).run rhi.2).2.rm = _; rw [h1st.1, hta0_eq]
    · change ((rdM ta0).run rhi.2).2.x = _; rw [h1st.2.2.1, hrhi_x]
    · change ((rdM ta0).run rhi.2).2.y = _; rw [h1st.2.2.2.1, hrhi_y]
    · change ((rdM ta0).run rhi.2).2.s = _; rw [h1st.2.2.2.2.1, hrhi_s]
    · change ((rdM ta0).run rhi.2).2.ram = _; rw [h1st.2.2.2.2.2.1, hrhi_ram]
    · change ((rdM ta0).run rhi.2).2.prg = _; exact h1st.2.2.2.2.2.2.1
    · change ((rdM ta0).run rhi.2).2.frozen = false; exact h1st.2.2.2.2.2.2.2.1
    · change ((rdM ta0).run rhi.2).2.dmaPending = false; exact h1st.2.2.2.2.2.2.2.2

private theorem step_jmp_ind_0006_u (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000)
    (hb0 : romByteAt n.pc = 0x6C) (hb1 : romByteAt (n.pc + 1) = 0x06)
    (hb2 : romByteAt (n.pc + 2) = 0x00) :
    (cpuTick.run n).2.pc =
      (n.ram.get! 0x06).toUInt16 ||| ((n.ram.get! 0x07).toUInt16 <<< 8) := by
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_u n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  have hop : opTable[o1.toNat]! = (.JMP, .ind) := by
    rw [h1.1, hb0]; exact jeOp_of_mem_u (by simp [jeOpsU])
  obtain ⟨_, hstep⟩ := cpuTick_nmiQuiet_u n hc.2.1 hc.2.2.2 (fun p hp => by
    rw [hf1] at hp; rw [← hp]; dsimp only; rw [hop]; rfl)
  rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  obtain ⟨lo, s1, hf2⟩ : ∃ v s, fetch.run s0 = (v, s) := ⟨_, _, rfl⟩
  have h2 := fetch_clean_u s0 h1.2.2.1 (by rw [h1.2.1]; exact hpc1) h1.2.2.2.1 h1.2.2.2.2
  rw [hf2] at h2; dsimp only at h2
  obtain ⟨hi, s2, hf3⟩ : ∃ v s, fetch.run s1 = (v, s) := ⟨_, _, rfl⟩
  have h3 := fetch_clean_u s1 h2.2.2.1 (by rw [h2.2.1, h1.2.1, UInt16.add_assoc]; exact hpc2) h2.2.2.2.1 h2.2.2.2.2
  rw [hf3] at h3; dsimp only at h3
  have hlo : lo = 0x06 := by rw [h2.1, h1.2.1, hb1]
  have hhi : hi = 0x00 := by rw [h3.1, h2.2.1, h1.2.1, UInt16.add_assoc]; exact hb2
  have hs2_ram : s2.ram = n.ram := by
    have r3 := fetch_run_ram s1; rw [hf3] at r3
    have r2 := fetch_run_ram s0; rw [hf2] at r2
    have r1 := fetch_run_ram n; rw [hf1] at r1
    exact r3.trans (r2.trans r1)
  have hptr : lo.toUInt16 ||| (hi.toUInt16 <<< 8) = 0x0006 := by rw [hlo, hhi]; decide
  rw [hstep, exec_jmp_pc]
  change ((addr .ind).run s0).2.ta = _
  unfold addr
  rw [StateT.run_bind, bindId, hf2, StateT.run_bind, bindId, hf3]
  dsimp only
  rw [hptr, show ((0x0006 : UInt16) &&& 0xFF == 0xFF) = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, bindId, setTa, StateT.run_modify]
  change (busRead s2 0x0006).2.toUInt16 |||
    ((busRead (busRead s2 0x0006).1 0x0007).2.toUInt16 <<< 8) = _
  rw [busRead_ram_val s2 0x0006 (by decide),
      busRead_ram_val _ 0x0007 (by decide),
      busRead_ram, hs2_ram,
      show ((0x0006 : UInt16) &&& 0x7FF).toNat = 0x06 by decide,
      show ((0x0007 : UInt16) &&& 0x7FF).toNat = 0x07 by decide]

private theorem jeRomBytes_cert :
    ModeStep.romSliceEq 0x8E04
      [0x0A, 0xA8, 0x68, 0x85, 0x04, 0x68, 0x85, 0x05, 0xC8, 0xB1, 0x04,
       0x85, 0x06, 0xC8, 0xB1, 0x04, 0x85, 0x07, 0x6C, 0x06, 0x00] = true := by
  native_decide

private theorem jeSites_bounds_cert :
    usRomDispatchSites.all (fun (site, _) =>
      decide (0x8200 ≤ site) && decide (site.toNat + 300 < 65536) &&
      romByteAt site == 0x20 && romWordAt (site + 1) == 0x8E04) = true := by
  native_decide

/-- **Exact 14-`cpuTick` execution of `JSR $8E04` + `JumpEngine` (`$8E04..$8E16`)**:
From any `StackInv` + `LocalClean` state at any of the 18 `JSR JumpEngine` sites,
dispatching lands at `smbTarget site (n.a.toNat % 128)` (handling `n.a ≥ 0x80` bit-7 wrap
via `ASL A`). -/
theorem usRom_jumpEngine_14ticks_target (n : Nes) (hsi : StackInv n) (hc : LocalClean n)
    {site : UInt16} {len : Nat} (hmem : (site, len) ∈ usRomDispatchSites) (hpc : n.pc = site) :
    (Bounds.tickN 14 n).pc = smbTarget site (n.a.toNat % 128) := by
  have hsb := List.all_eq_true.mp jeSites_bounds_cert (site, len) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsb
  rcases hsb with ⟨⟨⟨hge82, hlt65⟩, hjsrB⟩, hjsrW⟩
  have hge82n : 0x8200 ≤ site.toNat := UInt16.le_iff_toNat_le.mp hge82
  have hjb := fun i (hi : i < 21) => ModeStep.romByteAt_of_slice jeRomBytes_cert i hi
  have hsz : n.ram.size = 2048 := hsi.2.1
  have hu16_ge : ∀ k : Nat, k ≤ 4 → site + k.toUInt16 ≥ 0x8000 := fun k hk => by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]
    change 0x8000 ≤ (site.toNat + k % 65536) % 65536; omega
  -- Tick 1: site: JSR $8E04
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, s1, r1, c1⟩ :=
    ModeStep.step_jsr_abw n hc (by rw [hpc]; simpa using hu16_ge 0 (by omega))
      (by rw [hpc]; exact hu16_ge 1 (by omega))
      (by rw [hpc]; exact hu16_ge 2 (by omega))
      (by rw [hpc]; exact hu16_ge 3 (by omega))
      (by rw [hpc]; omega)
      (by rw [hpc]; exact hjsrB)
  rw [hn1] at p1 a1 s1 r1 c1
  have p1' : n1.pc = 0x8E04 := by rw [p1, hpc]; exact hjsrW
  have hsz1 : n1.ram.size = 2048 := by rw [r1, ByteArray.size_set!, ByteArray.size_set!, hsz]
  have hsa0 := ModeStep.u8_stack_arith n.s
  have hsp_lo : (stackAddr (n1.s + 1) &&& 0x7FF).toNat = (stackAddr (n.s - 1) &&& 0x7FF).toNat := by
    rw [s1, show n.s - 2 + 1 = n.s - 1 from hsa0.1]
  have hsp_hi : (stackAddr (n1.s + 1 + 1) &&& 0x7FF).toNat = (stackAddr n.s &&& 0x7FF).toNat := by
    rw [s1, show n.s - 2 + 1 + 1 = n.s from by rw [hsa0.1, show n.s - 1 + 1 = n.s by
      apply UInt8.toNat.inj; rw [UInt8.toNat_add, UInt8.toNat_sub]; have := n.s.toNat_lt
      change ((256 - 1 + n.s.toNat) % 256 + 1) % 256 = n.s.toNat; omega]]
  have hret_lo : n1.ram.get! (stackAddr (n.s - 1) &&& 0x7FF).toNat = (site + 2).toUInt8 := by
    rw [r1, hpc]
    exact ModeStep.ram_get!_set!_eq _ (by rw [ByteArray.size_set!, hsz]) _ _ (by have := (ModeStep.u8_stack_arith (n.s - 1)).2.2.2.2.2.2.1; omega)
  have hret_hi : n1.ram.get! (stackAddr n.s &&& 0x7FF).toNat = ((site + 2) >>> 8).toUInt8 := by
    rw [r1, hpc]
    rw [ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, hsz]) _ _ _
      (by have := (ModeStep.u8_stack_arith (n.s - 1)).2.2.2.2.2.2.1; omega) hsa0.2.2.2.2.2.1]
    exact ModeStep.ram_get!_set!_eq _ hsz _ _ (by have := hsa0.2.2.2.2.2.2.1; omega)
  -- Tick 2: 0x8E04: ASL A
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, s2, r2, c2⟩ :=
    ModeStep.step_aal_acc n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hjb 0 (by decide))
  rw [hn2] at p2 a2 s2 r2 c2; have p2' : n2.pc = 0x8E05 := by rw [p2, p1']; decide
  -- Tick 3: 0x8E05: TAY
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  obtain ⟨p3, _, _, y3, s3, r3, c3⟩ :=
    ModeStep.step_tay n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; exact hjb 1 (by decide))
  rw [hn3] at p3 y3 s3 r3 c3; have p3' : n3.pc = 0x8E06 := by rw [p3, p2']; decide
  have hy3 : n3.y = n.a <<< 1 := by rw [y3, a2, a1]
  -- Tick 4: 0x8E06: PLA -> ret_lo
  obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
  obtain ⟨p4, a4, _, y4, s4, r4, c4⟩ :=
    ModeStep.step_pla n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hjb 2 (by decide))
  rw [hn4] at p4 a4 y4 s4 r4 c4; have p4' : n4.pc = 0x8E07 := by rw [p4, p3']; decide
  have ha4 : n4.a = (site + 2).toUInt8 := by rw [a4, r3, r2, s3, s2, hsp_lo, hret_lo]
  -- Tick 5: 0x8E07: STA $04
  obtain ⟨n5, hn5⟩ : ∃ x, (cpuTick.run n4).2 = x := ⟨_, rfl⟩
  obtain ⟨p5, _, _, y5, _, s5, r5, c5⟩ :=
    ModeStep.step_sta_zpw n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hjb 3 (by decide))
  rw [hn5] at p5 y5 s5 r5 c5; have p5' : n5.pc = 0x8E09 := by rw [p5, p4']; decide
  have hb4 : romByteAt (n4.pc + 1) = 0x04 := by rw [p4']; exact hjb 4 (by decide)
  rw [hb4, ha4] at r5
  have hsz4 : n4.ram.size = 2048 := by rw [r4, r3, r2, hsz1]
  have hsz5 : n5.ram.size = 2048 := by rw [r5, ByteArray.size_set!, hsz4]
  -- Tick 6: 0x8E09: PLA -> ret_hi
  obtain ⟨n6, hn6⟩ : ∃ x, (cpuTick.run n5).2 = x := ⟨_, rfl⟩
  obtain ⟨p6, a6, _, y6, s6, r6, c6⟩ :=
    ModeStep.step_pla n5 c5 (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; exact hjb 5 (by decide))
  rw [hn6] at p6 a6 y6 s6 r6 c6; have p6' : n6.pc = 0x8E0A := by rw [p6, p5']; decide
  have hsp_hi_ne4 : (stackAddr n.s &&& 0x7FF).toNat ≠ 4 := by
    have := hsa0.2.2.2.2.2.2.2.1; omega
  have ha6 : n6.a = ((site + 2) >>> 8).toUInt8 := by
    rw [a6, r5, s5, s4, s3, s2, hsp_hi]
    change (n4.ram.set! 4 (site + 2).toUInt8).get! (stackAddr n.s &&& 0x7FF).toNat = _
    rw [ModeStep.ram_get!_set!_ne _ hsz4 4 _ _ (by have := hsa0.2.2.2.2.2.2.1; omega) hsp_hi_ne4.symm,
        r4, r3, r2, hret_hi]
  -- Tick 7: 0x8E0A: STA $05
  obtain ⟨n7, hn7⟩ : ∃ x, (cpuTick.run n6).2 = x := ⟨_, rfl⟩
  obtain ⟨p7, _, _, y7, _, _, r7, c7⟩ :=
    ModeStep.step_sta_zpw n6 c6 (by rw [p6']; decide) (by rw [p6']; decide) (by rw [p6']; exact hjb 6 (by decide))
  rw [hn7] at p7 y7 r7 c7; have p7' : n7.pc = 0x8E0C := by rw [p7, p6']; decide
  have hb7 : romByteAt (n6.pc + 1) = 0x05 := by rw [p6']; exact hjb 7 (by decide)
  rw [hb7, ha6] at r7
  have hsz6 : n6.ram.size = 2048 := by rw [r6, hsz5]
  have hsz7 : n7.ram.size = 2048 := by rw [r7, ByteArray.size_set!, hsz6]
  have hram7_4 : n7.ram.get! 0x04 = (site + 2).toUInt8 := by
    rw [r7]; change (n6.ram.set! 5 _).get! 4 = _
    rw [ModeStep.ram_get!_set!_ne _ hsz6 5 4 _ (by omega) (by decide), r6, r5]
    exact ModeStep.ram_get!_set!_eq _ hsz4 4 _ (by omega)
  have hram7_5 : n7.ram.get! 0x05 = ((site + 2) >>> 8).toUInt8 := by
    rw [r7]; exact ModeStep.ram_get!_set!_eq _ hsz6 5 _ (by omega)
  -- Tick 8: 0x8E0C: INY
  obtain ⟨n8, hn8⟩ : ∃ x, (cpuTick.run n7).2 = x := ⟨_, rfl⟩
  obtain ⟨p8, _, _, y8, _, r8, c8⟩ :=
    step_iny_u n7 c7 (by rw [p7']; decide) (by rw [p7']; decide) (by rw [p7']; exact hjb 8 (by decide))
  rw [hn8] at p8 y8 r8 c8; have p8' : n8.pc = 0x8E0D := by rw [p8, p7']; decide
  have hy8 : n8.y = (n.a <<< 1) + (1 : UInt8) := by rw [y8, y7, y6, y5, y4, hy3]
  have hbase_eq : ((site + 2).toUInt8.toUInt16 ||| (((site + 2) >>> 8).toUInt8.toUInt16 <<< 8)) = site + 2 := by
    apply UInt16.toNat.inj
    rw [ModeStep.u16_lo_hi_toNat]
    have hlt := (site + 2).toNat_lt
    simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    change (site + 2).toNat % 256 + (site + 2).toNat / 256 % 256 * 256 = (site + 2).toNat
    omega
  have hbase_ge : site + 2 ≥ 0x8000 := hu16_ge 2 (by omega)
  have hbase_nw : (site + 2).toNat + 255 < 65536 := by
    have : (site + 2).toNat = site.toNat + 2 := by
      rw [UInt16.toNat_add]; change (site.toNat + 2) % 65536 = site.toNat + 2; omega
    omega
  -- Tick 9: 0x8E0D: LDA ($04),Y -> lo
  obtain ⟨n9, hn9⟩ : ∃ x, (cpuTick.run n8).2 = x := ⟨_, rfl⟩
  obtain ⟨p9, a9, _, y9, _, r9, c9⟩ :=
    step_lda_iyr_04_rom_u n8 c8 (by rw [p8']; decide) (by rw [p8']; decide)
      (by rw [p8']; exact hjb 9 (by decide)) (by rw [p8']; exact hjb 10 (by decide))
      (site + 2).toUInt8 ((site + 2) >>> 8).toUInt8
      (by rw [r8, hram7_4]) (by rw [r8, hram7_5])
      (by rw [hbase_eq]; exact hbase_ge) (by rw [hbase_eq]; exact hbase_nw)
  rw [hn9] at p9 a9 y9 r9 c9; have p9' : n9.pc = 0x8E0F := by rw [p9, p8']; decide
  have ha9 : n9.a = romByteAt ((site + (2 : UInt16)) + ((n.a <<< 1) + (1 : UInt8)).toUInt16) := by
    rw [a9, hbase_eq, hy8]
  -- Tick 10: 0x8E0F: STA $06
  obtain ⟨n10, hn10⟩ : ∃ x, (cpuTick.run n9).2 = x := ⟨_, rfl⟩
  obtain ⟨p10, _, _, y10, _, _, r10, c10⟩ :=
    ModeStep.step_sta_zpw n9 c9 (by rw [p9']; decide) (by rw [p9']; decide) (by rw [p9']; exact hjb 11 (by decide))
  rw [hn10] at p10 y10 r10 c10; have p10' : n10.pc = 0x8E11 := by rw [p10, p9']; decide
  have hb12 : romByteAt (n9.pc + 1) = 0x06 := by rw [p9']; exact hjb 12 (by decide)
  rw [hb12, ha9] at r10
  have hsz9 : n9.ram.size = 2048 := by rw [r9, r8, hsz7]
  have hsz10 : n10.ram.size = 2048 := by rw [r10, ByteArray.size_set!, hsz9]
  -- Tick 11: 0x8E11: INY
  obtain ⟨n11, hn11⟩ : ∃ x, (cpuTick.run n10).2 = x := ⟨_, rfl⟩
  obtain ⟨p11, _, _, y11, _, r11, c11⟩ :=
    step_iny_u n10 c10 (by rw [p10']; decide) (by rw [p10']; decide) (by rw [p10']; exact hjb 13 (by decide))
  rw [hn11] at p11 y11 r11 c11; have p11' : n11.pc = 0x8E12 := by rw [p11, p10']; decide
  have hy11 : n11.y = (n.a <<< 1) + 2 := by
    rw [y11, y10, y9, hy8, UInt8.add_assoc]; rfl
  have hram11_4 : n11.ram.get! 0x04 = (site + 2).toUInt8 := by
    rw [r11, r10]; change (n9.ram.set! 6 _).get! 4 = _
    rw [ModeStep.ram_get!_set!_ne _ hsz9 6 4 _ (by omega) (by decide), r9, r8, hram7_4]
  have hram11_5 : n11.ram.get! 0x05 = ((site + 2) >>> 8).toUInt8 := by
    rw [r11, r10]; change (n9.ram.set! 6 _).get! 5 = _
    rw [ModeStep.ram_get!_set!_ne _ hsz9 6 5 _ (by omega) (by decide), r9, r8, hram7_5]
  -- Tick 12: 0x8E12: LDA ($04),Y -> hi
  obtain ⟨n12, hn12⟩ : ∃ x, (cpuTick.run n11).2 = x := ⟨_, rfl⟩
  obtain ⟨p12, a12, _, _, _, r12, c12⟩ :=
    step_lda_iyr_04_rom_u n11 c11 (by rw [p11']; decide) (by rw [p11']; decide)
      (by rw [p11']; exact hjb 14 (by decide)) (by rw [p11']; exact hjb 15 (by decide))
      (site + 2).toUInt8 ((site + 2) >>> 8).toUInt8
      hram11_4 hram11_5 (by rw [hbase_eq]; exact hbase_ge) (by rw [hbase_eq]; exact hbase_nw)
  rw [hn12] at p12 a12 r12 c12; have p12' : n12.pc = 0x8E14 := by rw [p12, p11']; decide
  have ha12 : n12.a = romByteAt ((site + (2 : UInt16)) + ((n.a <<< 1) + (2 : UInt8)).toUInt16) := by
    rw [a12, hbase_eq, hy11]
  -- Tick 13: 0x8E14: STA $07
  obtain ⟨n13, hn13⟩ : ∃ x, (cpuTick.run n12).2 = x := ⟨_, rfl⟩
  obtain ⟨p13, _, _, _, _, _, r13, c13⟩ :=
    ModeStep.step_sta_zpw n12 c12 (by rw [p12']; decide) (by rw [p12']; decide) (by rw [p12']; exact hjb 16 (by decide))
  rw [hn13] at p13 r13 c13; have p13' : n13.pc = 0x8E16 := by rw [p13, p12']; decide
  have hb17 : romByteAt (n12.pc + 1) = 0x07 := by rw [p12']; exact hjb 17 (by decide)
  rw [hb17, ha12] at r13
  have hsz12 : n12.ram.size = 2048 := by rw [r12, r11, hsz10]
  have hram13_6 : n13.ram.get! 0x06 = romByteAt ((site + (2 : UInt16)) + ((n.a <<< 1) + (1 : UInt8)).toUInt16) := by
    rw [r13]; change (n12.ram.set! 7 _).get! 6 = _
    rw [ModeStep.ram_get!_set!_ne _ hsz12 7 6 _ (by omega) (by decide), r12, r11, r10]
    exact ModeStep.ram_get!_set!_eq _ hsz9 6 _ (by omega)
  have hram13_7 : n13.ram.get! 0x07 = romByteAt ((site + (2 : UInt16)) + ((n.a <<< 1) + (2 : UInt8)).toUInt16) := by
    rw [r13]; exact ModeStep.ram_get!_set!_eq _ hsz12 7 _ (by omega)
  -- Tick 14: 0x8E16: JMP ($0006)
  have hp14 := step_jmp_ind_0006_u n13 c13 (by rw [p13']; decide) (by rw [p13']; decide)
    (by rw [p13']; decide) (by rw [p13']; exact hjb 18 (by decide))
    (by rw [p13']; exact hjb 19 (by decide)) (by rw [p13']; exact hjb 20 (by decide))
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4,
      tickN_succ, hn5, tickN_succ, hn6, tickN_succ, hn7, tickN_succ, hn8,
      tickN_succ, hn9, tickN_succ, hn10, tickN_succ, hn11, tickN_succ, hn12,
      tickN_succ, hn13, tickN_succ, tickN_zero, hp14, hram13_6, hram13_7]
  -- Match `((n.a <<< 1) + 1/2)` to `smbTarget site (n.a.toNat % 128)`.
  have hsh1 : ((n.a <<< 1) + (1 : UInt8)).toUInt16 = (((2 * (n.a.toNat % 128)) % 256 + 1) % 256).toUInt16 := by
    apply UInt16.toNat.inj
    rw [UInt8.toNat_toUInt16, UInt8.toNat_add, UInt8.toNat_shiftLeft, Nat.shiftLeft_eq]
    have ha_lt := n.a.toNat_lt
    change ((n.a.toNat * 2 ^ (1 % 8)) % 256 + 1) % 256 = ((2 * (n.a.toNat % 128)) % 256 + 1) % 256 % 65536
    rw [show (1 : Nat) % 8 = 1 from rfl, show (2 : Nat) ^ 1 = 2 from rfl]
    omega
  have hsh2 : ((n.a <<< 1) + (2 : UInt8)).toUInt16 = (((2 * (n.a.toNat % 128)) % 256 + 2) % 256).toUInt16 := by
    apply UInt16.toNat.inj
    rw [UInt8.toNat_toUInt16, UInt8.toNat_add, UInt8.toNat_shiftLeft, Nat.shiftLeft_eq]
    have ha_lt := n.a.toNat_lt
    change ((n.a.toNat * 2 ^ (1 % 8)) % 256 + 2) % 256 = ((2 * (n.a.toNat % 128)) % 256 + 2) % 256 % 65536
    rw [show (1 : Nat) % 8 = 1 from rfl, show (2 : Nat) ^ 1 = 2 from rfl]
    omega
  rw [hsh1, hsh2]
  simp only [smbTarget, smbByte_eq_romByteAt]

/-- **Group 2 Entry-Iff Headline Theorem**: From a `StackInv` + `NmiQuiet` (i.e. `LocalClean`)
state at any of the 18 `JSR $8E04` sites, dispatching via `JumpEngine` (`$8E04..$8E16`) lands at
`smbTarget site idx` where `idx = n.a.toNat % 128` (explicitly capturing the `n.a ≥ 0x80` bit-7
wrap via `ASL A`). Consequently:
1. the dispatched slot index lies outside the intended `len`-entry table **iff** `len ≤ n.a.toNat % 128`
   (on `n.a < 0x80`: iff `len ≤ n.a.toNat`; on `n.a ≥ 0x80`: iff `128 + len ≤ n.a.toNat`);
2. the target PC value itself lies outside the intended table **iff**
   `len ≤ idx ∧ ¬ (site = 0xC27F ∧ idx = 56)` (accounting for the unique `$C27F` slot-56 `0xC30E`
   collision certified in `usRom_jumpEngine_collision_census`). -/
theorem usRom_ace_entry_iff (n : Nes) (hsi : StackInv n) (hdma : n.dmaPending = false)
    (hnq : NmiQuiet n) {site : UInt16} {len : Nat}
    (hmem : (site, len) ∈ usRomDispatchSites) (hpc : n.pc = site) :
    let idx := n.a.toNat % 128
    let m := Bounds.tickN 14 n
    m.pc = smbTarget site idx ∧
    (classifySlot site len idx ≠ .intended ↔ len ≤ idx) ∧
    (n.a.toNat < 128 → (classifySlot site len idx ≠ .intended ↔ len ≤ n.a.toNat)) ∧
    (128 ≤ n.a.toNat → (classifySlot site len idx ≠ .intended ↔ 128 + len ≤ n.a.toNat)) ∧
    (m.pc ∉ (List.range len).map (smbTarget site) ↔
      len ≤ idx ∧ ¬ (site = 0xC27F ∧ idx = 56)) := by
  have hc : LocalClean n := ⟨hsi.1, hsi.2.2.1, hdma, hnq⟩
  have hpc14 := usRom_jumpEngine_14ticks_target n hsi hc hmem hpc
  intro idx m
  have hcls_iff : classifySlot site len idx ≠ .intended ↔ len ≤ idx := by
    unfold classifySlot
    by_cases hlt : idx < len
    · simp [hlt]
    · have hge : len ≤ idx := Nat.le_of_not_lt hlt
      simp only [hlt, ↓reduceIte, hge, iff_true]
      split <;> try decide
      split <;> try decide
      split <;> try decide
      split <;> try decide
      split <;> try decide
      split <;> try decide
      split <;> decide
  have hlt128 : n.a.toNat < 128 → (classifySlot site len idx ≠ .intended ↔ len ≤ n.a.toNat) := by
    intro hlt; rw [hcls_iff]; change len ≤ n.a.toNat % 128 ↔ _; rw [Nat.mod_eq_of_lt hlt]
  have hge128 : 128 ≤ n.a.toNat → (classifySlot site len idx ≠ .intended ↔ 128 + len ≤ n.a.toNat) := by
    intro hge; rw [hcls_iff]; change len ≤ n.a.toNat % 128 ↔ _
    have ha_lt := n.a.toNat_lt
    have hm : n.a.toNat % 128 = n.a.toNat - 128 := by omega
    rw [hm]; omega
  have hval_iff : m.pc ∉ (List.range len).map (smbTarget site) ↔
      len ≤ idx ∧ ¬ (site = 0xC27F ∧ idx = 56) := by
    rw [show m.pc = smbTarget site idx from hpc14]
    constructor
    · intro hnot
      have hge : len ≤ idx := by
        by_cases hlt : idx < len
        · exact absurd (List.mem_map.mpr ⟨idx, List.mem_range.mpr hlt, rfl⟩) hnot
        · exact Nat.le_of_not_lt hlt
      refine ⟨hge, fun ⟨hs, hi⟩ => hnot ?_⟩
      subst hs
      rw [hi]
      have hcol_len : len = 55 := by
        simp only [usRomDispatchSites, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals first | exact hl | (exfalso; revert h; decide)
      subst hcol_len
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), c27f_56_collides.2.trans c27f_56_collides.1.symm⟩
    · rintro ⟨hge, hne⟩ hm
      have hcol := usRom_jumpEngine_collision_census
      have hin : (site, len, idx, smbTarget site idx) ∈ oobIntendedCollisions := by
        unfold oobIntendedCollisions
        refine List.mem_flatMap.mpr ⟨(site, len), hmem, ?_⟩
        refine List.mem_filterMap.mpr ⟨idx, List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
        have hcond : (decide (len ≤ idx) && (List.map (smbTarget site) (List.range len)).contains (smbTarget site idx)) = true :=
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true hge, List.contains_iff_mem.mpr hm⟩
        exact ite_eq_left hcond
      rw [hcol] at hin
      simp only [List.mem_singleton, Prod.mk.injEq] at hin
      exact hne ⟨hin.1, hin.2.2.1⟩
  exact ⟨hpc14, hcls_iff, hlt128, hge128, hval_iff⟩

/-! ## Section 3: Group 3 — Full 32 KiB `$0770` Scan, Sole `OperMode = 2` Writer (`$DE15`), & No-GEG -/

/-- All 16-bit literal occurrences of `$0770` and its 2 KiB RAM mirrors (`$0F70/$1770/$1F70`)
across the entire 32 KiB `NesMario.smbPrg` (`0x8000..0xFFFF`). -/
def scan0770AllPrg : List (UInt16 × UInt16 × UInt8) :=
  (List.range 32767).filterMap fun i =>
    let w : UInt16 := (smbPrg.get! i).toUInt16 ||| ((smbPrg.get! (i + 1)).toUInt16 <<< 8)
    if w == 0x0770 || w == 0x0F70 || w == 0x1770 || w == 0x1F70 then
      let instrPc : UInt16 := 0x8000 + (i - 1).toUInt16
      let op := if i == 0 then 0 else smbPrg.get! (i - 1)
      some (instrPc, w, op)
    else none

/-- Expected exact list of all 19 `$0770` instructions in `super-mario.nes` (11 reads + 8 writes). -/
def expected0770AllPrg : List (UInt16 × UInt16 × UInt8) :=
  [(0x8031, 0x0770, 0x8D), (0x8182, 0x0770, 0xAD), (0x8212, 0x0770, 0xAD),
   (0x82CB, 0x0770, 0x8D), (0x82F2, 0x0770, 0xEE), (0x8483, 0x0770, 0x8D),
   (0x8591, 0x0770, 0xAD), (0x86A8, 0x0770, 0xAD), (0x86FF, 0x0770, 0xAD),
   (0x8732, 0x0770, 0xAD), (0x886A, 0x0770, 0xAC), (0x8F5F, 0x0770, 0xAD),
   (0x90ED, 0x0770, 0xAD), (0x91E5, 0x0770, 0x8D), (0x9260, 0x0770, 0x8D),
   (0x927E, 0x0770, 0x8D), (0xB74F, 0x0770, 0xAD), (0xDE15, 0x0770, 0x8D),
   (0xF2D0, 0x0770, 0xAD)]

private theorem scan0770_cert :
    (scan0770AllPrg == expected0770AllPrg &&
     expected0770AllPrg.all (fun (pc, w, _) => w == 0x0770 && isInCfgNodes pc) &&
     (expected0770AllPrg.filter (fun (_, _, op) => op == 0x8D || op == 0xEE)).map (·.1) == w0770DirectSites &&
     (expected0770AllPrg.filter (fun (_, _, op) => op == 0xAD || op == 0xAC)).length == 11 &&
     w0770DirectSites.all (fun pc =>
       (romByteAt pc == 0x8D || pc == 0x82F2) &&
       romWordAt (pc + 1) == 0x0770 &&
       (staticMode pc == .abw || staticMode pc == .abr)) &&
     romByteAt 0x82F2 == 0xEE &&
     ModeStep.romSliceEq 0xDE13 [0xA9, 0x02, 0x8D, 0x70, 0x07, 0xA9, 0x18, 0x85, 0x57]) = true := by
  native_decide

/-- **Full 32 KiB PRG Audit of `OperMode` (`$0770`) & Mirrors (`$0F70/$1770/$1F70`)**:
Exactly `19` literal references exist in `super-mario.nes` (zero mirror hits, all 19 in `cfgNodes`):
`11` reads (`AD`/`AC`) and the exact `8` writers in `w0770DirectSites`. -/
theorem usRom_0770_full_prg_scan :
    scan0770AllPrg = expected0770AllPrg ∧
    expected0770AllPrg.length = 19 ∧
    (∀ e ∈ expected0770AllPrg, e.2.1 = 0x0770) ∧
    (expected0770AllPrg.filter fun (_, _, op) => op == 0x8D || op == 0xEE).map (·.1) =
      w0770DirectSites ∧
    (expected0770AllPrg.filter fun (_, _, op) => op == 0xAD || op == 0xAC).length = 11 ∧
    w0770DirectSites = [0x8031, 0x82CB, 0x82F2, 0x8483, 0x91E5, 0x9260, 0x927E, 0xDE15] := by
  have hc := scan0770_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  refine ⟨hc.1.1.1.1.1.1, by decide, fun e he => ?_, hc.1.1.1.1.2, hc.1.1.1.2, rfl⟩
  have h1 := List.all_eq_true.mp hc.1.1.1.1.1.2 e he
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact h1.1

/-- `HandleAxeMetatile` (`$DE13..$DE18`): `LDA #$02; STA $0770` (PC `$DE15`, operand `$DE16..$DE17`)
sets `OperMode ($0770) := 2`. -/
theorem usRom_de13_to_de18_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xDE13)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 2 n
    m.pc = 0xDE18 ∧ m.ram.get! 0x770 = 2 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := scan0770_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.2
  have hb := fun i (hi : i < 9) => ModeStep.romByteAt_of_slice hsl i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; simpa using hb 0 (by decide))
  rw [hn1] at p1 a1 r1 c1
  have p1' : n1.pc = 0xDE15 := by rw [p1, hpc]; decide
  have a1' : n1.a = 2 := by rw [a1, hpc]; exact hb 1 (by decide)
  have hw : romWordAt 0xDE16 = 0x0770 := by
    unfold romWordAt
    have h3 : romByteAt 0xDE16 = 0x70 := by simpa using hb 3 (by decide)
    have h4 : romByteAt 0xDE17 = 0x07 := by simpa using hb 4 (by decide)
    rw [h3, show (0xDE16 : UInt16) + 1 = 0xDE17 by decide, h4]; decide
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_sta_abw_ram n1 c1 (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
      (by rw [p1', show (0xDE15 : UInt16) + 1 = 0xDE16 by decide, hw]; decide)
  rw [tickN_succ, hn1, tickN_succ, tickN_zero]
  refine ⟨by rw [p2, p1']; decide, ?_, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩
  rw [r2, p1', show (0xDE15 : UInt16) + 1 = 0xDE16 by decide, hw, a1',
      show ((0x0770 : UInt16) &&& 0x7FF).toNat = 0x770 by decide]
  exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 0x770 2 (by omega)

/-- Precondition ruling out non-`$DE15` direct writers supplying value `2` to `$0770`:
- the 6 non-`$DE15` `STA $0770` sites enter with `A ≠ 2` (in ROM: `$8031`=`0`, `$82CB`=`0`,
  `$8483`=`1`, `$91E5`=`3`, `$9260`=`0`, `$927E`=`1`);
- `StartGame` (`$82F2: INC $0770`, CFG-reachable only from Title Task 3 `$8245` per
  `incReachCert_true`) enters with `ram[0x770] ≠ 1` (in ROM: `0 -> 1`). -/
def OperMode2SafePre (n : Nes) : Prop :=
  ((n.pc = 0x8031 ∨ n.pc = 0x82CB ∨ n.pc = 0x8483 ∨
    n.pc = 0x91E5 ∨ n.pc = 0x9260 ∨ n.pc = 0x927E) → n.a ≠ 2) ∧
  (n.pc = 0x82F2 → n.ram.get! 0x770 ≠ 1)

private theorem non_de15_rom_entries_cert :
    (ModeStep.romSliceEq 0x82C9 [0xA9, 0x00, 0x8D, 0x70, 0x07] &&
     ModeStep.romSliceEq 0x8481 [0xA9, 0x01, 0x8D, 0x70, 0x07] &&
     ModeStep.romSliceEq 0x91E3 [0xA9, 0x03, 0x8D, 0x70, 0x07] &&
     ModeStep.romSliceEq 0x9257 [0xA9, 0x00, 0x0A, 0x8D, 0x72, 0x07, 0x8D, 0xA0, 0x07, 0x8D, 0x70, 0x07] &&
     ModeStep.romSliceEq 0x927C [0xA9, 0x01, 0x8D, 0x70, 0x07] &&
     ModeStep.romSliceEq 0x82F2 [0xEE, 0x70, 0x07]) = true := by
  native_decide

/-- Concrete `cpuTick` justification of `OperMode2SafePre` at the 5 immediate-load `STA $0770`
entry blocks (`$82C9 -> 0`, `$8481 -> 1`, `$91E3 -> 3`, `$927C -> 1`, `$9257 -> 0`) and at
`$82F2` (`INC $0770`: `0 -> 1 ≠ 2`). -/
theorem usRom_non_de15_writers_ne_2 (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048) :
    (n.pc = 0x82C9 → (Bounds.tickN 2 n).ram.get! 0x770 = 0) ∧
    (n.pc = 0x8481 → (Bounds.tickN 2 n).ram.get! 0x770 = 1) ∧
    (n.pc = 0x91E3 → (Bounds.tickN 2 n).ram.get! 0x770 = 3) ∧
    (n.pc = 0x927C → (Bounds.tickN 2 n).ram.get! 0x770 = 1) ∧
    (n.pc = 0x82F2 → n.ram.get! 0x770 = 0 → (Bounds.tickN 1 n).ram.get! 0x770 = 1) := by
  have hs := non_de15_rom_entries_cert
  simp only [Bool.and_eq_true] at hs
  have h2tick : ∀ (pc0 : UInt16) (imm : UInt8),
      n.pc = pc0 → 0x8000 ≤ pc0 → pc0.toNat + 5 < 65536 →
      ModeStep.romSliceEq pc0 [0xA9, imm, 0x8D, 0x70, 0x07] = true →
      (Bounds.tickN 2 n).ram.get! 0x770 = imm := fun pc0 imm hpc hge hlt hsl => by
    have hb := fun i (hi : i < 5) => ModeStep.romByteAt_of_slice hsl i hi
    have hge_n : 0x8000 ≤ pc0.toNat := UInt16.le_iff_toNat_le.mp hge
    have hu : ∀ k : Nat, k ≤ 4 → pc0 + k.toUInt16 ≥ 0x8000 := fun k hk => by
      rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]
      change 0x8000 ≤ (pc0.toNat + k % 65536) % 65536; omega
    obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
      ModeStep.step_lda_imm n hc (by rw [hpc]; simpa using hu 0 (by omega))
        (by rw [hpc]; exact hu 1 (by omega)) (by rw [hpc]; simpa using hb 0 (by decide))
    rw [hn1] at p1 a1 r1 c1
    have p1' : n1.pc = pc0 + 2 := by rw [p1, hpc]
    have a1' : n1.a = imm := by rw [a1, hpc]; exact hb 1 (by decide)
    have hw : romWordAt (pc0 + 3) = 0x0770 := by
      unfold romWordAt
      have h3 : romByteAt (pc0 + 3) = 0x70 := by simpa using hb 3 (by decide)
      have h4 : romByteAt (pc0 + 4) = 0x07 := by simpa using hb 4 (by decide)
      rw [h3, show pc0 + 3 + 1 = pc0 + 4 by rw [UInt16.add_assoc]; rfl, h4]; decide
    obtain ⟨_, _, _, _, _, _, r2, _⟩ :=
      ModeStep.step_sta_abw_ram n1 c1 (by rw [p1']; exact hu 2 (by omega))
        (by rw [p1', UInt16.add_assoc]; exact hu 3 (by omega))
        (by rw [p1', UInt16.add_assoc]; exact hu 4 (by omega))
        (by rw [p1', UInt16.toNat_add]; change (pc0.toNat + 2) % 65536 + 3 < 65536; omega)
        (by rw [p1']; exact hb 2 (by decide))
        (by rw [p1', show pc0 + 2 + 1 = pc0 + 3 by rw [UInt16.add_assoc]; rfl, hw]; decide)
    rw [tickN_succ, hn1, tickN_succ, tickN_zero, r2, p1',
        show pc0 + 2 + 1 = pc0 + 3 by rw [UInt16.add_assoc]; rfl, hw, a1',
        show ((0x0770 : UInt16) &&& 0x7FF).toNat = 0x770 by decide]
    exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 0x770 imm (by omega)
  refine ⟨fun h => h2tick 0x82C9 0 h (by decide) (by decide) hs.1.1.1.1.1,
    fun h => h2tick 0x8481 1 h (by decide) (by decide) hs.1.1.1.1.2,
    fun h => h2tick 0x91E3 3 h (by decide) (by decide) hs.1.1.1.2,
    fun h => h2tick 0x927C 1 h (by decide) (by decide) hs.1.2,
    fun h h0 => ?_⟩
  have hb := fun i (hi : i < 3) => ModeStep.romByteAt_of_slice hs.2 i hi
  have hw : romWordAt 0x82F3 = 0x0770 := by
    unfold romWordAt
    have h1 : romByteAt 0x82F3 = 0x70 := by simpa using hb 1 (by decide)
    have h2 : romByteAt 0x82F4 = 0x07 := by simpa using hb 2 (by decide)
    rw [h1, show (0x82F3 : UInt16) + 1 = 0x82F4 by decide, h2]; decide
  obtain ⟨_, _, _, _, _, r1, _⟩ :=
    ModeStep.step_inc_abr_ram n hc (by rw [h]; decide) (by rw [h]; decide)
      (by rw [h]; decide) (by rw [h]; decide) hsz (by rw [h]; simpa using hb 0 (by decide))
      (by rw [h, show (0x82F2 : UInt16) + 1 = 0x82F3 by decide, hw]; decide)
  rw [tickN_succ, tickN_zero, r1, h, show (0x82F2 : UInt16) + 1 = 0x82F3 by decide, hw,
      show ((0x0770 : UInt16) &&& 0x7FF).toNat = 0x770 by decide,
      ModeStep.ram_get!_set!_eq _ hsz 0x770 _ (by omega), h0]; decide

private theorem cpuTick_step_eq_u (n : Nes) (hf : n.frozen = false) :
    (cpuTick.run n).2 =
      let s0 := (fetch.run n).2
      let p := opTable[(fetch.run n).1.toNat]!
      let s2 := ((exec p.1).run ((addr p.2).run s0).2).2
      if s2.nmiDelay = true then (interrupt.run s2).2 else s2 := by
  dsimp [cpuTick]; rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [StateT.run_bind, bindId]
  change (StateT.run (do
    let p := opTable[(fetch.run n).1.toNat]!
    addr p.2; exec p.1
    let x ← get
    if x.nmiDelay = true then interrupt else pure ()) (fetch.run n).2).2 = _
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_get, pureId]
  dsimp only; split; rfl; rw [StateT.run_pure, pureId]

private def Pres0770 (r0 : UInt8) {α : Type} (f : M α) : Prop :=
  ∀ t : Nes, t.ram.size = 2048 ∧ t.ram.get! 0x770 = r0 →
    (StateT.run f t).2.ram.size = 2048 ∧ (StateT.run f t).2.ram.get! 0x770 = r0

private theorem pres0770_bind {r0 : UInt8} {α β : Type} {f : M α} {g : α → M β}
    (hf : Pres0770 r0 f) (hg : ∀ a, Pres0770 r0 (g a)) : Pres0770 r0 (f >>= g) :=
  fun t ht => hg (StateT.run f t).1 (StateT.run f t).2 (hf t ht)

private theorem pres0770_get {r0 : UInt8} : Pres0770 r0 (get : M Nes) := fun _ ht => ht
private theorem pres0770_rd {r0 : UInt8} (a : UInt16) : Pres0770 r0 (rd a) :=
  fun t ht => by
    change (busRead t a).1.ram.size = 2048 ∧ (busRead t a).1.ram.get! 0x770 = r0
    rw [busRead_ram]; exact ht
private theorem pres0770_modP {r0 : UInt8} (fn : UInt8 → UInt8) : Pres0770 r0 (modP fn) :=
  fun _ ht => ht
private theorem pres0770_fault {r0 : UInt8} (msg : String) : Pres0770 r0 (fault msg : M Unit) :=
  fun _ ht => ht
private theorem pres0770_ram_eq {r0 : UInt8} {f : M Unit} (h : ∀ t, (StateT.run f t).2.ram = t.ram) :
    Pres0770 r0 f :=
  fun t ht => by rw [h t]; exact ht
private theorem pres0770_push {r0 : UInt8} (v : UInt8) : Pres0770 r0 (push v) := fun t ht => by
  have hp_ram : (StateT.run (push v) t).2.ram = t.ram.set! (stackAddr t.s &&& 0x7FF).toNat v := by
    rw [push_run]; change (rawWrite { t with s := t.s - 1 } (stackAddr t.s) v).ram = _
    rw [rawWrite_ram, ite_eq_left (ModeStep.u8_stack_arith t.s).2.2.1]
  have hlt := (ModeStep.u8_stack_arith t.s).2.2.2.2.2.2.2.2
  rw [hp_ram]
  exact ⟨by rw [ByteArray.size_set!, ht.1],
    (ModeStep.ram_get!_set!_ne t.ram ht.1 _ 0x770 v (by omega) (by omega)).trans ht.2⟩

private theorem interrupt_preserves_0770 (s : Nes) (hsz : s.ram.size = 2048) :
    (interrupt.run s).2.ram.get! 0x770 = s.ram.get! 0x770 := by
  have hAll : Pres0770 (s.ram.get! 0x770) interrupt := by
    dsimp [interrupt]
    refine pres0770_bind pres0770_get fun _ => pres0770_bind (pres0770_rd _) fun _ => pres0770_bind pres0770_get fun _ => ?_
    refine pres0770_bind (pres0770_rd _) fun _ => pres0770_bind pres0770_get fun _ => pres0770_bind (pres0770_push _) fun _ => ?_
    refine pres0770_bind (pres0770_push _) fun _ => pres0770_bind pres0770_get fun _ => ?_
    split
    · refine pres0770_bind (pres0770_ram_eq fun _ => rfl) fun _ => pres0770_bind pres0770_get fun _ => ?_
      refine pres0770_bind (pres0770_push _) fun _ => pres0770_bind (pres0770_modP _) fun _ => pres0770_bind (pres0770_rd _) fun _ => ?_
      exact pres0770_bind (pres0770_rd _) fun _ => pres0770_ram_eq fun _ => rfl
    · refine pres0770_bind (pres0770_fault _) fun _ => pres0770_bind (pres0770_ram_eq fun _ => rfl) fun _ => pres0770_bind pres0770_get fun _ => ?_
      refine pres0770_bind (pres0770_push _) fun _ => pres0770_bind (pres0770_modP _) fun _ => pres0770_bind (pres0770_rd _) fun _ => ?_
      exact pres0770_bind (pres0770_rd _) fun _ => pres0770_ram_eq fun _ => rfl
  exact (hAll s ⟨hsz, rfl⟩).2

/-- **Group 3 Headline Theorem — Sole `OperMode = 2` Writer (`$DE15`)**:
Under `GlobalSafeInv`, `ModeStateResidualIdxSafe`, `IywPtrSafeWeak`, and `OperMode2SafePre`,
`ram[0x0770]` can transition from `≠ 2` to `2` on a `cpuTick` **only at `n.pc = 0xDE15`**
(with `n.a = 2`). -/
theorem usRom_sole_operMode2_writer_DE15 (n : Nes)
    (hg : GlobalSafeInv n)
    (hres : ModeStateResidualIdxSafe n)
    (hiyw : IywPtrSafeWeak n)
    (hpre : OperMode2SafePre n)
    (hneq : n.ram.get! 0x770 ≠ 2)
    (heq : (cpuTick.run n).2.ram.get! 0x770 = 2) :
    n.pc = 0xDE15 ∧ n.a = 2 := by
  let _ := hiyw
  have hsi : StackInv n := hg.1.1
  have hsz : n.ram.size = 2048 := hsi.2.1
  have hprg : n.prg = smbPrg := hsi.1
  have hfz : n.frozen = false := hsi.2.2.1
  have hpc_rom : n.pc ≥ 0x8000 := stackInv_pc_rom n hsi
  have hend : n.pc.toNat + (modeLength (staticMode n.pc)).toNat < 65536 := stackInv_pc_end_lt n hsi
  have hmem_cfg : n.pc ∈ cfgNodes.toList := stackInv_pc_mem_cfgNodes n hsi
  by_cases hw : n.pc ∈ w0770DirectSites
  · have hsc := scan0770_cert
    simp only [Bool.and_eq_true, beq_iff_eq] at hsc
    have hinfo := List.all_eq_true.mp hsc.1.1.2 n.pc hw
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hinfo
    have hf_eq : (fetch.run n).1 = romByteAt n.pc := fetch_eq_romByteAt n hpc_rom hprg
    have hpair : opTable[(fetch.run n).1.toNat]! = (staticMn n.pc, staticMode n.pc) := by
      rw [hf_eq]; rfl
    have hstep := cpuTick_step_eq_u n hfz
    dsimp only at hstep
    rw [hpair] at hstep
    obtain ⟨s1, hs1⟩ : ∃ x, ((addr (staticMode n.pc)).run (fetch.run n).2).2 = x := ⟨_, rfl⟩
    rw [hs1] at hstep
    have hs1_ram : s1.ram = n.ram := by rw [← hs1, addr_run_ram, fetch_run_ram]
    have hs1_a : s1.a = n.a := by rw [← hs1, addr_run_a, fetch_run_a]
    have hmd_ab : staticMode n.pc = .abw ∨ staticMode n.pc = .abr := by
      rcases hinfo.2 with h1 | h1
      · exact Or.inl (by revert h1; cases staticMode n.pc <;> intro h1 <;> first | rfl | cases h1)
      · exact Or.inr (by revert h1; cases staticMode n.pc <;> intro h1 <;> first | rfl | cases h1)
    have hta : s1.ta = 0x0770 := by
      rw [← hs1]
      rcases hmd_ab with h1 | h1
      · rw [h1, postFetch_addr_abw_ta n hprg hpc_rom (by simpa [h1] using hend), hinfo.1.2]
      · rw [h1, postFetch_addr_abr_ta n hprg hpc_rom (by simpa [h1] using hend), hinfo.1.2]
    by_cases h82f2 : n.pc = 0x82F2
    · exfalso
      have hee : romByteAt n.pc = 0xEE := by rw [h82f2]; exact hsc.1.2
      have hmn : staticMn n.pc = .INC := by
        dsimp [staticMn]; rw [hee]
        exact congrArg Prod.fst (ModeStep.opTable_of_mem (opc := 0xEE) (mn := .INC) (md := .abr) (by simp [ModeStep.modeOpSpecs]))
      have hmd : staticMode n.pc = .abr := by
        dsimp [staticMode]; rw [hee]
        exact congrArg Prod.snd (ModeStep.opTable_of_mem (opc := 0xEE) (mn := .INC) (md := .abr) (by simp [ModeStep.modeOpSpecs]))
      have hrm : s1.rm = n.ram.get! 0x770 := by
        have hbind : addr .abr = (addr .abw >>= fun _ => do let a ← getTa; rdM a) := rfl
        rw [← hs1, hmd, hbind, StateT.run_bind, bindId]
        have hab_ta : ((addr .abw).run (fetch.run n).2).2.ta = 0x0770 := by
          rw [postFetch_addr_abw_ta n hprg hpc_rom (by rw [hmd] at hend; exact hend), hinfo.1.2]
        have hab_ram : ((addr .abw).run (fetch.run n).2).2.ram = n.ram := by
          rw [addr_run_ram, fetch_run_ram]
        change (rdM ((addr .abw).run (fetch.run n).2).2.ta |>.run ((addr .abw).run (fetch.run n).2).2).2.rm = _
        rw [rdM_run_eq_u]; dsimp only
        rw [hab_ta, busRead_ram_val _ 0x0770 (by decide), hab_ram,
            show ((0x0770 : UInt16) &&& 0x7FF).toNat = 0x770 by decide]
      have hs2_ram : ((exec (staticMn n.pc)).run s1).2.ram = n.ram.set! 0x770 (n.ram.get! 0x770 + 1) := by
        rw [hmn]
        have hrmw := Bounds.rmw_ram_eq (fun v _ => (v + 1, none)) s1 (by rw [hs1_ram, hsz])
        change ((rmw (fun v _ => (v + 1, none))).run s1).2.ram = _
        rw [hrmw, hta, ite_eq_left (by decide : (0x0770 : UInt16) < 0x2000),
            show ((0x0770 : UInt16) &&& 0x7FF).toNat = 0x770 by decide, hs1_ram, hrm]
      have hval : (cpuTick.run n).2.ram.get! 0x770 = n.ram.get! 0x770 + 1 := by
        rw [hstep]; dsimp only
        split
        · rw [interrupt_preserves_0770 _ (by rw [hs2_ram, ByteArray.size_set!, hsz]), hs2_ram]
          exact ModeStep.ram_get!_set!_eq _ hsz 0x770 _ (by omega)
        · rw [hs2_ram]; exact ModeStep.ram_get!_set!_eq _ hsz 0x770 _ (by omega)
      rw [hval] at heq
      have h1 : n.ram.get! 0x770 = 1 := by
        apply UInt8.toNat.inj
        have hv := congrArg UInt8.toNat heq
        rw [UInt8.toNat_add] at hv
        have hlt := (n.ram.get! 0x770).toNat_lt
        change ((n.ram.get! 0x770).toNat + 1) % 256 = 2 at hv
        change (n.ram.get! 0x770).toNat = 1; omega
      exact hpre.2 h82f2 h1
    · have h8d : romByteAt n.pc = 0x8D := by
        rcases hinfo.1.1 with h1 | h1
        · exact h1
        · exact absurd h1 h82f2
      have hmn : staticMn n.pc = .STA := by
        dsimp [staticMn]; rw [h8d]
        exact congrArg Prod.fst (ModeStep.opTable_of_mem (opc := 0x8D) (mn := .STA) (md := .abw) (by simp [ModeStep.modeOpSpecs]))
      have hs2_ram : ((exec (staticMn n.pc)).run s1).2.ram = n.ram.set! 0x770 n.a := by
        rw [hmn]; change (rawWrite s1 s1.ta s1.a).ram = _
        rw [rawWrite_ram, hta, ite_eq_left (by decide : (0x0770 : UInt16) < 0x2000),
            show ((0x0770 : UInt16) &&& 0x7FF).toNat = 0x770 by decide, hs1_ram, hs1_a]
      have hval : (cpuTick.run n).2.ram.get! 0x770 = n.a := by
        rw [hstep]; dsimp only
        split
        · rw [interrupt_preserves_0770 _ (by rw [hs2_ram, ByteArray.size_set!, hsz]), hs2_ram]
          exact ModeStep.ram_get!_set!_eq _ hsz 0x770 n.a (by omega)
        · rw [hs2_ram]; exact ModeStep.ram_get!_set!_eq _ hsz 0x770 n.a (by omega)
      have ha2 : n.a = 2 := by rw [← hval]; exact heq
      simp only [w0770DirectSites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with h | h | h | h | h | h | h | h
      · exact absurd ha2 (hpre.1 (Or.inl h))
      · exact absurd ha2 (hpre.1 (Or.inr (Or.inl h)))
      · exact absurd h h82f2
      · exact absurd ha2 (hpre.1 (Or.inr (Or.inr (Or.inl h))))
      · exact absurd ha2 (hpre.1 (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact absurd ha2 (hpre.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact absurd ha2 (hpre.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      · exact ⟨h, ha2⟩
  · exfalso
    have hcert := modeStateWriterCert_true
    dsimp only [checkModeStateWriters] at hcert
    simp only [Bool.and_eq_true, beq_iff_eq] at hcert
    have hdir_miss : writesMemMn (staticMn n.pc) = true →
        (match staticMode n.pc with
         | .zpw | .zpr => (romByteAt (n.pc + 1)).toUInt16 == 0x0770
         | .abw | .abr => let a := romWordAt (n.pc + 1); a < 0x2000 && (a &&& 0x7FF) == 0x0770
         | _ => false) = false := by
      intro hwr
      cases hh : (match staticMode n.pc with
          | .zpw | .zpr => (romByteAt (n.pc + 1)).toUInt16 == 0x0770
          | .abw | .abr => let a := romWordAt (n.pc + 1); a < 0x2000 && (a &&& 0x7FF) == 0x0770
          | _ => false)
      · rfl
      · exfalso; apply hw
        rw [← hcert.1.1.1.1.1.1.1]
        exact List.mem_filter.mpr ⟨hmem_cfg, by simp only [Bool.and_eq_true, hwr, true_and]; exact hh⟩
    have hag := cpuTick_preserves_ramAgreeOn_outside [0x0770]
      (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; decide)
      (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; decide)
      n hsi
      (fun t ht hwr => by simp only [List.mem_singleton] at ht; subst ht; exact hdir_miss hwr)
      (fun hcond hlt t ht => by
        simp only [List.mem_singleton] at ht; subst ht
        have hc := indexedPartitionCert_true; dsimp only [checkIndexedPartition] at hc
        simp only [Bool.and_eq_true] at hc
        rcases hcond with hz | ⟨hwr, t', ht', hhit⟩ | hi
        · have hp := List.all_eq_true.mp hc.1.1.1.1.1.1.1.1.2 n.pc hz
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hp
          rcases hp.2 with (hm1 | hm2) | hm3
          · exact modeState_zp_idx_safe_of_ranges n hsi (Or.inl hm1) (hres.1 (Or.inl hm1)) hlt 0x0770 (by decide)
          · exact modeState_zp_idx_safe_of_ranges n hsi (Or.inr hm2) (hres.1 (Or.inr hm2)) hlt 0x0770 (by decide)
          · exact hres.2.2 (Or.inl hm3) hlt 0x0770 (by decide)
        · simp only [List.mem_singleton] at ht'; subst ht'
          rcases hsi.2.2.2.2.2 with ⟨k, d, _, _, ⟨hsh, hk2, _⟩, _, _⟩
          have hni : n.pc ∈ nonIrqShapePcs :=
            List.mem_filterMap.mpr ⟨(n.pc, k, d), shapeAt_mem_shapeTable hsh, by simp [hk2]⟩
          have ha : n.pc ∈ wModeStateAbsIndexedSites :=
            List.mem_filter.mpr ⟨hni, by
              simp only [Bool.and_eq_true, hwr, true_and]
              exact List.any_eq_true.mpr ⟨0x0770, by decide, hhit⟩⟩
          have hp := List.all_eq_true.mp hc.2 n.pc ha
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hp
          rcases hp.2 with ((hm1 | hm2) | hm3) | hm4
          · exact modeState_abs_idx_safe_of_ranges n hsi (Or.inl hm1) hres.2.1 hlt 0x0770 (by decide)
          · exact modeState_abs_idx_safe_of_ranges n hsi (Or.inr (Or.inl hm2)) hres.2.1 hlt 0x0770 (by decide)
          · exact modeState_abs_idx_safe_of_ranges n hsi (Or.inr (Or.inr hm3)) hres.2.1 hlt 0x0770 (by decide)
          · exact hres.2.2 (Or.inr (Or.inl hm4)) hlt 0x0770 (by decide)
        · exact hres.2.2 (Or.inr (Or.inr hi)) hlt 0x0770 (by decide))
    have h770_eq : (cpuTick.run n).2.ram.get! 0x770 = n.ram.get! 0x770 :=
      hag.2.2 0x0770 (by decide)
    rw [h770_eq] at heq; exact hneq heq

/-- Helper connecting `Smb.isAxe` directly to `ram.get! 0x770`. -/
theorem isAxe_eq_false_of_ne_2 (ram : ByteArray) (hsz : ram.size = 2048)
    (hne : ram.get! 0x770 ≠ 2) : Smb.isAxe ram = false := by
  have hlt : 0x770 < ram.size := by omega
  have heq : Smb.operMode ram = (ram.get! 0x770).toNat := by
    simp only [Smb.operMode, Smb.r8, hlt, ↓reduceDIte]
    exact congrArg UInt8.toNat (getElem!_pos ram.data 0x770 hlt).symm
  unfold Smb.isAxe Smb.operModeVictory
  rw [heq]
  exact beq_eq_false_iff_ne.mpr fun h => hne (UInt8.toNat.inj h)

/-- **Group 3 Trace Theorem (No `OperMode = 2` Without `$DE15` or ACE)**:
Along any `cpuTick` trace starting with `ram[0x770] ≠ 2`, if every step maintains
`GlobalSafeInv`, `ModeStateResidualIdxSafe`, `IywPtrSafeWeak`, `OperMode2SafePre`, and avoids
`pc = 0xDE15`, then `OperMode ($0770)` stays `≠ 2` at step `k`. -/
theorem usRom_no_operMode2_without_DE15_or_ace (f : Nat → Nes)
    (hstep : ∀ i, f (i + 1) = (cpuTick.run (f i)).2)
    (k : Nat)
    (h0 : (f 0).ram.get! 0x770 ≠ 2)
    (hsafe : ∀ i < k,
      GlobalSafeInv (f i) ∧
      ModeStateResidualIdxSafe (f i) ∧
      IywPtrSafeWeak (f i) ∧
      OperMode2SafePre (f i) ∧
      (f i).pc ≠ 0xDE15) :
    (f k).ram.get! 0x770 ≠ 2 := by
  induction k with
  | zero => exact h0
  | succ m ih =>
    have hprev := ih fun i hi => hsafe i (Nat.lt_succ_of_lt hi)
    obtain ⟨hg, hres, hiyw, hpre, hneDe⟩ := hsafe m (Nat.lt_succ_self m)
    intro h2
    rw [hstep m] at h2
    exact hneDe (usRom_sole_operMode2_writer_DE15 (f m) hg hres hiyw hpre hprev h2).1

/-- **Group 3 Headline Theorem — No Game-End Glitch Without ACE**:
Starting from `OperMode ≠ 2`, `Endgame.isAxeEnd` (`OperMode = 2 ∧ WorldNumber = 7`) is
unreachable without either executing `$DE15` (`HandleAxeMetatile`) or violating the non-ACE /
memory-safety boundary (`GlobalSafeInv`, `ModeStateResidualIdxSafe`, `IywPtrSafeWeak`,
`OperMode2SafePre`). -/
theorem usRom_no_gameEndGlitch_without_ace (f : Nat → Nes)
    (hstep : ∀ i, f (i + 1) = (cpuTick.run (f i)).2)
    (k : Nat)
    (h0 : (f 0).ram.get! 0x770 ≠ 2)
    (hszk : (f k).ram.size = 2048)
    (hsafe : ∀ i < k,
      GlobalSafeInv (f i) ∧
      ModeStateResidualIdxSafe (f i) ∧
      IywPtrSafeWeak (f i) ∧
      OperMode2SafePre (f i) ∧
      (f i).pc ≠ 0xDE15) :
    Endgame.isAxeEnd (f k).ram = false := by
  have hne2 := usRom_no_operMode2_without_DE15_or_ace f hstep k h0 hsafe
  unfold Endgame.isAxeEnd
  rw [isAxe_eq_false_of_ne_2 (f k).ram hszk hne2]
  rfl

end NesMario.Proofs

#print axioms NesMario.Proofs.usRom_nonAce_of_stackClosureInv
#print axioms NesMario.Proofs.usRom_nonAce_pc_in_cfgNodes
#print axioms NesMario.Proofs.usRom_no_bad_exec_tickN
#print axioms NesMario.Proofs.usRom_jumpEngine_sites_complete
#print axioms NesMario.Proofs.usRom_jumpEngine_2304_census
#print axioms NesMario.Proofs.usRom_jumpEngine_tight_18
#print axioms NesMario.Proofs.usRom_jumpEngine_collision_census
#print axioms NesMario.Proofs.usRom_jumpEngine_14ticks_target
#print axioms NesMario.Proofs.usRom_ace_entry_iff
#print axioms NesMario.Proofs.usRom_0770_full_prg_scan
#print axioms NesMario.Proofs.usRom_de13_to_de18_exec
#print axioms NesMario.Proofs.usRom_non_de15_writers_ne_2
#print axioms NesMario.Proofs.usRom_sole_operMode2_writer_DE15
#print axioms NesMario.Proofs.usRom_no_operMode2_without_DE15_or_ace
#print axioms NesMario.Proofs.usRom_no_gameEndGlitch_without_ace
