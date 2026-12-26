import NesMario.Proofs.ModeDispatchGuards
import NesMario.Endgame.Room4EntryOnly

/-!
# Room 4 Write-Set Exclusion Bridge (`Room4ClosureBridge`)

Bridges `ModeDispatchGuards` / `IndirectSafety` (`StackClosureInv`, `IywPtrSafeWeak`,
`cfgNodes`, `nonIrqShapePcs`) to the 9-byte World 8-4 Room 4 write-set obligation
(`R1` / `R2` of `notes/105-room4-dispatch-induction.md` and `Room4EntryOnly`).

## Contents

1. **Kernel-checked ROM writer census (`room4WriterCert_true`)** over `cfgNodes.toList` and
   `nonIrqShapePcs` for all 9 Room 4 bytes:
   - `room4NineAddrs = [0x0057, 0x0705, 0x0700, 0x0033, 0x0045, 0x0703, 0x0086, 0x006D, 0x0400]`
   - `room4PosAddrs  = [0x0086, 0x006D, 0x0400]`
   Exact direct writer counts: `12 + 4 + 1 + 7 + 2 + 1 + 8 + 8 + 0 = 43` sites
   (`27` speed/control + `16` position), plus cross-check against `Room4Dispatch.sites*`
   (the only 4 omissions from `sites*` are the indexed stores `0xBF40`, `0xBF46`, `0x873C`, `0xBF34`).
2. **Unconditional indirect exclusion under `IywPtrSafeWeak`**:
   - `blockBufIyw_avoids_room4`: ALL 7/9 indirect writers (`blockBufIywSites`) write to
     `0x0500..0x06FE`, provably disjoint from ALL 9 Room 4 bytes (even across page carry).
   - `iyw_871C_avoids_room4_non0400`: `OutputTScr` (`$871C`) writes to `0x0300..0x05FE`,
     provably disjoint from ALL 8 non-`$0400` Room 4 bytes (and can hit `0x0400` only when
     `ram[0x01] = 0x03` with `ram[0x00] + y = 0x100` or `ram[0x01] = 0x04` with `ram[0x00] + y = 0`).
   - Only `$90DC` (`InitializeMemory`) can touch arbitrary Room 4 bytes among indirect stores.
3. **Single-tick and multi-tick preservation theorems**:
   - `cpuTick_preserves_room4Bytes_outside` & `stackClosure_preserves_room4Bytes_outside`
   - `cpuTick_preserves_room4Pos_outside` & `tickN_preserves_room4Pos_outside`
   - `cpuTick_preserves_room4Bytes_of_weak` (discharging 7/9 indirect sites unconditionally via `IywPtrSafeWeak`)
   - `cpuTick_preserves_room4Pos_of_weak`
4. **Bridges to `Room4Induction.FrameLaw` and `Room4EntryOnly`**:
   - `frameLaw_of_posWindow`: decomposes `NesMario.step pad m` into pre-move preservation +
     `MovePlayerHorizontally` (`movePos`) + post-move preservation -> `Room4Induction.FrameLaw m pad`.
   - `no_entry_before_696_of_closure`: discharges `FrameLaw` / ledger from the window bridge and
     composes into `Room4EntryOnly.no_entry_before_696_of_speedlaw`.

No `sorry`, no custom `axiom`, no `unsafe`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace NesMario.Endgame.Room4ClosureBridge

open NesMario NesMario.Static NesMario.Bounds NesMario.Proofs
open NesMario.Room4Simulation NesMario.Room4Induction NesMario.Room4EntryOnly

/-! ## Section 1: Kernel-Checked 9-Byte Room 4 ROM Writer Census -/

def w0057DirectSites : List UInt16 :=
  [0xB02C, 0xB221, 0xB22B, 0xB5C0, 0xB5ED, 0xB5F7, 0xB60B, 0xB615, 0xD958, 0xDE1A, 0xDE8E, 0xDF6D]

def w0705DirectSites : List UInt16 :=
  [0xB5C2, 0xB5E5, 0xB603, 0xDE90]

def w0700DirectSites : List UInt16 := [0xB620]

def w0033DirectSites : List UInt16 :=
  [0x913D, 0xB0D9, 0xB361, 0xB3AA, 0xB41D, 0xDE49, 0xDE9F]

def w0045DirectSites : List UInt16 := [0xB14A, 0xB5BC]

def w0703DirectSites : List UInt16 := [0xB5AD]

def w0086DirectSites : List UInt16 :=
  [0x9168, 0xB01A, 0xB410, 0xB81F, 0xB833, 0xD619, 0xDEAD, 0xDF79]

def w006DDirectSites : List UInt16 :=
  [0x9134, 0xB021, 0xB417, 0xB839, 0xC091, 0xD628, 0xDEBA, 0xDF7F]

def w0400DirectSites : List UInt16 := []

def wRoom4CtlDirectSites : List UInt16 :=
  w0057DirectSites ++ w0705DirectSites ++ w0700DirectSites ++
  w0033DirectSites ++ w0045DirectSites ++ w0703DirectSites

def wRoom4PosDirectSites : List UInt16 :=
  w0086DirectSites ++ w006DDirectSites ++ w0400DirectSites

def wRoom4DirectSites : List UInt16 :=
  wRoom4CtlDirectSites ++ wRoom4PosDirectSites

def room4NineAddrs : List UInt16 :=
  [0x0057, 0x0705, 0x0700, 0x0033, 0x0045, 0x0703, 0x0086, 0x006D, 0x0400]

def room4Non0400Addrs : List UInt16 :=
  [0x0057, 0x0705, 0x0700, 0x0033, 0x0045, 0x0703, 0x0086, 0x006D]

def room4PosAddrs : List UInt16 := [0x0086, 0x006D, 0x0400]

private def mayHitR4Direct (target pc : UInt16) : Bool :=
  match staticMode pc with
  | .zpw | .zpr => (romByteAt (pc + 1)).toUInt16 == target
  | .abw | .abr =>
      let a := romWordAt (pc + 1)
      a < 0x2000 && (a &&& 0x7FF) == target
  | _ => false

private def mayHitR4AbsIndexed (target pc : UInt16) : Bool :=
  match staticMode pc with
  | .axm | .axr | .axw | .aym | .ayr | .ayw =>
      (List.range 256).any fun i =>
        let a := romWordAt (pc + 1) + i.toUInt16
        a < 0x2000 && (a &&& 0x7FF) == target
  | _ => false

private def isR4ZpIndexedWrite (pc : UInt16) : Bool :=
  writesMemMn (staticMn pc) &&
    match staticMode pc with
    | .zxw | .zxr | .zyw => true
    | _ => false

def wRoom4ZpIndexedSites : List UInt16 :=
  nonIrqShapePcs.filter isR4ZpIndexedWrite

def wRoom4AbsIndexedSites : List UInt16 :=
  nonIrqShapePcs.filter fun pc =>
    writesMemMn (staticMn pc) && room4NineAddrs.any (fun t => mayHitR4AbsIndexed t pc)

def wRoom4PosAbsIndexedSites : List UInt16 :=
  nonIrqShapePcs.filter fun pc =>
    writesMemMn (staticMn pc) && room4PosAddrs.any (fun t => mayHitR4AbsIndexed t pc)

def checkRoom4Writers : Bool :=
  let cfg := cfgNodes.toList
  let d0057 := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitR4Direct 0x0057 pc) == w0057DirectSites
  let d0705 := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitR4Direct 0x0705 pc) == w0705DirectSites
  let d0700 := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitR4Direct 0x0700 pc) == w0700DirectSites
  let d0033 := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitR4Direct 0x0033 pc) == w0033DirectSites
  let d0045 := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitR4Direct 0x0045 pc) == w0045DirectSites
  let d0703 := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitR4Direct 0x0703 pc) == w0703DirectSites
  let d0086 := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitR4Direct 0x0086 pc) == w0086DirectSites
  let d006D := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitR4Direct 0x006D pc) == w006DDirectSites
  let d0400 := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitR4Direct 0x0400 pc) == w0400DirectSites
  let lensOk :=
    w0057DirectSites.length == 12 && w0705DirectSites.length == 4 &&
    w0700DirectSites.length == 1 && w0033DirectSites.length == 7 &&
    w0045DirectSites.length == 2 && w0703DirectSites.length == 1 &&
    w0086DirectSites.length == 8 && w006DDirectSites.length == 8 &&
    w0400DirectSites.length == 0 && wRoom4DirectSites.length == 43
  let indExact := nonIrqShapePcs.filter isIndirectWrite == highStackIywSites
  let bbZp06 := blockBufIywSites.all fun pc => romByteAt (pc + 1) == 0x06
  let s871cZp00 := romByteAt (0x871C + 1) == 0x00
  let idxMove :=
    wRoom4ZpIndexedSites.contains 0xBF40 &&
    wRoom4ZpIndexedSites.contains 0xBF46 &&
    wRoom4PosAbsIndexedSites.contains 0x873C &&
    wRoom4PosAbsIndexedSites.contains 0xBF34
  d0057 && d0705 && d0700 && d0033 && d0045 && d0703 &&
  d0086 && d006D && d0400 && lensOk && indExact && bbZp06 && s871cZp00 && idxMove

theorem room4WriterCert_true : checkRoom4Writers = true := by native_decide

/-- Cross-check against `Room4Dispatch.sites*`: our kernel-checked direct writer sets match
`Room4Dispatch` verbatim, with the 4 indexed stores (`$BF40`, `$BF46`, `$873C`, `$BF34`)
explicitly classified as indexed sites. -/
theorem room4_matches_Room4Dispatch :
    w0057DirectSites.map UInt16.toNat = Room4Dispatch.sites57 ∧
    w0705DirectSites.map UInt16.toNat = Room4Dispatch.sites0705 ∧
    w0700DirectSites.map UInt16.toNat = Room4Dispatch.sites0700 ∧
    w0033DirectSites.map UInt16.toNat = Room4Dispatch.sites33 ∧
    w0045DirectSites.map UInt16.toNat = Room4Dispatch.sites45 ∧
    w0703DirectSites.map UInt16.toNat = Room4Dispatch.sites0703 ∧
    (w0086DirectSites.map UInt16.toNat ++ [0xBF40]).all (fun a => Room4Dispatch.sites86.contains a) = true ∧
    (w006DDirectSites.map UInt16.toNat ++ [0xBF46]).all (fun a => Room4Dispatch.sites6D.contains a) = true ∧
    Room4Dispatch.sites0400 = [0x873C, 0xBF34] := by
  decide

private theorem room4_direct_mem {target pc : UInt16}
    (ht : target ∈ room4NineAddrs) (hpc : pc ∈ cfgNodes.toList)
    (hw : writesMemMn (staticMn pc) = true) (hh : mayHitR4Direct target pc = true) :
    pc ∈ wRoom4DirectSites := by
  have hc := room4WriterCert_true
  dsimp only [checkRoom4Writers] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hmem_t : pc ∈ cfgNodes.toList.filter (fun p => writesMemMn (staticMn p) && mayHitR4Direct target p) :=
    List.mem_filter.mpr ⟨hpc, by simp [hw, hh]⟩
  simp only [room4NineAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hc.1.1.1.1.1.1.1.1.1.1.1.1.1] at hmem_t; simp [wRoom4DirectSites, wRoom4CtlDirectSites, hmem_t]
  · rw [hc.1.1.1.1.1.1.1.1.1.1.1.1.2] at hmem_t; simp [wRoom4DirectSites, wRoom4CtlDirectSites, hmem_t]
  · rw [hc.1.1.1.1.1.1.1.1.1.1.1.2] at hmem_t; simp [wRoom4DirectSites, wRoom4CtlDirectSites, hmem_t]
  · rw [hc.1.1.1.1.1.1.1.1.1.1.2] at hmem_t; simp [wRoom4DirectSites, wRoom4CtlDirectSites, hmem_t]
  · rw [hc.1.1.1.1.1.1.1.1.1.2] at hmem_t; simp [wRoom4DirectSites, wRoom4CtlDirectSites, hmem_t]
  · rw [hc.1.1.1.1.1.1.1.1.2] at hmem_t; simp [wRoom4DirectSites, wRoom4CtlDirectSites, hmem_t]
  · rw [hc.1.1.1.1.1.1.1.2] at hmem_t; simp [wRoom4DirectSites, wRoom4PosDirectSites, hmem_t]
  · rw [hc.1.1.1.1.1.1.2] at hmem_t; simp [wRoom4DirectSites, wRoom4PosDirectSites, hmem_t]
  · rw [hc.1.1.1.1.1.2] at hmem_t; simp [w0400DirectSites] at hmem_t

private theorem room4Pos_direct_mem {target pc : UInt16}
    (ht : target ∈ room4PosAddrs) (hpc : pc ∈ cfgNodes.toList)
    (hw : writesMemMn (staticMn pc) = true) (hh : mayHitR4Direct target pc = true) :
    pc ∈ wRoom4PosDirectSites := by
  have hc := room4WriterCert_true
  dsimp only [checkRoom4Writers] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hmem_t : pc ∈ cfgNodes.toList.filter (fun p => writesMemMn (staticMn p) && mayHitR4Direct target p) :=
    List.mem_filter.mpr ⟨hpc, by simp [hw, hh]⟩
  simp only [room4PosAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [hc.1.1.1.1.1.1.1.2] at hmem_t; simp [wRoom4PosDirectSites, hmem_t]
  · rw [hc.1.1.1.1.1.1.2] at hmem_t; simp [wRoom4PosDirectSites, hmem_t]
  · rw [hc.1.1.1.1.1.2] at hmem_t; simp [w0400DirectSites] at hmem_t

/-! ## Section 2: Unconditional Indirect-Store Disjointness Under `IywPtrSafeWeak` -/

private theorem iyTarget_toNat_eq (n : Nes) (lo_zp : UInt8) (hzp : romByteAt (n.pc + 1) = lo_zp) :
    (iyTarget n).toNat =
      ((n.ram.get! lo_zp.toNat).toNat + (n.ram.get! (lo_zp + 1).toNat).toNat * 256 + n.y.toNat) % 65536 := by
  dsimp only [iyTarget, iyBase]
  rw [hzp, UInt16.toNat_add, ModeStep.u16_lo_hi_toNat, UInt8.toNat_toUInt16]

/-- All 7/9 `highStackIywSites` in `blockBufIywSites` target `0x0500..0x06FE`, so under
`IywPtrSafeWeak` they cannot touch ANY of the 9 Room 4 bytes (even across page-cross carry). -/
theorem blockBufIyw_avoids_room4 (n : Nes) (hw : IywPtrSafeWeak n)
    (hbb : n.pc ∈ blockBufIywSites) :
    iyTarget n < 0x2000 → ∀ t ∈ room4NineAddrs, (iyTarget n &&& 0x7FF).toNat ≠ t.toNat := by
  have hc := room4WriterCert_true
  dsimp only [checkRoom4Writers] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hzp : romByteAt (n.pc + 1) = 0x06 :=
    beq_iff_eq.mp (List.all_eq_true.mp hc.1.1.2 n.pc hbb)
  have h07 : n.ram.get! 0x07 = 0x05 := hw.2.2 hbb
  have hht := iyTarget_toNat_eq n 0x06 hzp
  have hlo := (n.ram.get! 0x06).toNat_lt
  have hy := n.y.toNat_lt
  have h07n : (n.ram.get! ((0x06 : UInt8) + 1).toNat).toNat = 5 := by
    change (n.ram.get! 0x07).toNat = 5; rw [h07]; decide
  have hht' : (iyTarget n).toNat =
      ((n.ram.get! 0x06).toNat + 5 * 256 + n.y.toNat) % 65536 := by
    change (iyTarget n).toNat =
      ((n.ram.get! (0x06 : UInt8).toNat).toNat +
       (n.ram.get! ((0x06 : UInt8) + 1).toNat).toNat * 256 + n.y.toNat) % 65536 at hht
    rw [hht, h07n]; rfl
  have hrange : 0x0500 ≤ (iyTarget n).toNat ∧ (iyTarget n).toNat ≤ 0x06FE := by omega
  have hmask : (iyTarget n &&& 0x7FF).toNat = (iyTarget n).toNat := by
    rw [UInt16.toNat_and]; change (iyTarget n).toNat &&& (2 ^ 11 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod _ 11]; exact Nat.mod_eq_of_lt (by omega)
  intro _ t ht
  rw [hmask]
  simp only [room4NineAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (iyTarget n).toNat ≠ 0x057; omega
  · change (iyTarget n).toNat ≠ 0x705; omega
  · change (iyTarget n).toNat ≠ 0x700; omega
  · change (iyTarget n).toNat ≠ 0x033; omega
  · change (iyTarget n).toNat ≠ 0x045; omega
  · change (iyTarget n).toNat ≠ 0x703; omega
  · change (iyTarget n).toNat ≠ 0x086; omega
  · change (iyTarget n).toNat ≠ 0x06D; omega
  · change (iyTarget n).toNat ≠ 0x400; omega

/-- Under `IywPtrSafeWeak`, `OutputTScr` (`$871C`) writes inside `0x0300..0x05FE`, so it is
provably disjoint from all 8 non-`$0400` Room 4 bytes. -/
theorem iyw_871C_avoids_room4_non0400 (n : Nes) (hw : IywPtrSafeWeak n)
    (hpc : n.pc = 0x871C) :
    iyTarget n < 0x2000 → ∀ t ∈ room4Non0400Addrs, (iyTarget n &&& 0x7FF).toNat ≠ t.toNat := by
  have hc := room4WriterCert_true
  dsimp only [checkRoom4Writers] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hzp : romByteAt (n.pc + 1) = 0x00 := by
    rw [hpc]; exact hc.1.2
  have h01 := hw.1 hpc
  have hht := iyTarget_toNat_eq n 0x00 hzp
  have hlo := (n.ram.get! 0x00).toNat_lt
  have hy := n.y.toNat_lt
  have hhi : (n.ram.get! 0x01).toNat = 3 ∨ (n.ram.get! 0x01).toNat = 4 := by
    rcases h01 with h3 | h4
    · left; rw [h3]; decide
    · right; rw [h4]; decide
  have hrange : 0x0300 ≤ (iyTarget n).toNat ∧ (iyTarget n).toNat ≤ 0x05FE := by
    change (iyTarget n).toNat =
      ((n.ram.get! 0x00).toNat + (n.ram.get! 0x01).toNat * 256 + n.y.toNat) % 65536 at hht
    omega
  have hmask : (iyTarget n &&& 0x7FF).toNat = (iyTarget n).toNat := by
    rw [UInt16.toNat_and]; change (iyTarget n).toNat &&& (2 ^ 11 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod _ 11]; exact Nat.mod_eq_of_lt (by omega)
  intro _ t ht
  rw [hmask]
  simp only [room4Non0400Addrs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (iyTarget n).toNat ≠ 0x057; omega
  · change (iyTarget n).toNat ≠ 0x705; omega
  · change (iyTarget n).toNat ≠ 0x700; omega
  · change (iyTarget n).toNat ≠ 0x033; omega
  · change (iyTarget n).toNat ≠ 0x045; omega
  · change (iyTarget n).toNat ≠ 0x703; omega
  · change (iyTarget n).toNat ≠ 0x086; omega
  · change (iyTarget n).toNat ≠ 0x06D; omega

/-! ## Section 3: Exact 9-Byte and 3-Byte Preservation Outside Writers -/

/-- Equality of all 9 Room 4 tracked RAM bytes (`$57, $705, $700, $33, $45, $703, $86, $6d, $0400`). -/
def Room4Eq (r1 r2 : ByteArray) : Prop :=
  r1.size = 2048 ∧ r2.size = 2048 ∧
    r2.get! 0x057 = r1.get! 0x057 ∧
    r2.get! 0x705 = r1.get! 0x705 ∧
    r2.get! 0x700 = r1.get! 0x700 ∧
    r2.get! 0x033 = r1.get! 0x033 ∧
    r2.get! 0x045 = r1.get! 0x045 ∧
    r2.get! 0x703 = r1.get! 0x703 ∧
    r2.get! 0x086 = r1.get! 0x086 ∧
    r2.get! 0x06D = r1.get! 0x06D ∧
    r2.get! 0x400 = r1.get! 0x400

/-- Equality of the 3 Room 4 position bytes (`$86, $6d, $0400`). -/
def Room4PosEq (r1 r2 : ByteArray) : Prop :=
  r1.size = 2048 ∧ r2.size = 2048 ∧
    r2.get! 0x086 = r1.get! 0x086 ∧
    r2.get! 0x06D = r1.get! 0x06D ∧
    r2.get! 0x400 = r1.get! 0x400

theorem room4Eq_of_eq {r1 r2 : ByteArray} (h1 : r1.size = 2048) (heq : r2 = r1) : Room4Eq r1 r2 := by
  subst heq; exact ⟨h1, h1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem room4Eq_trans {r1 r2 r3 : ByteArray} (a : Room4Eq r1 r2) (b : Room4Eq r2 r3) : Room4Eq r1 r3 :=
  ⟨a.1, b.2.1,
   b.2.2.1.trans a.2.2.1,
   b.2.2.2.1.trans a.2.2.2.1,
   b.2.2.2.2.1.trans a.2.2.2.2.1,
   b.2.2.2.2.2.1.trans a.2.2.2.2.2.1,
   b.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.1,
   b.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.1,
   b.2.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.2.1,
   b.2.2.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.2.2.1,
   b.2.2.2.2.2.2.2.2.2.2.trans a.2.2.2.2.2.2.2.2.2.2⟩

theorem room4PosEq_of_room4Eq {r1 r2 : ByteArray} (h : Room4Eq r1 r2) : Room4PosEq r1 r2 :=
  ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

theorem room4PosEq_of_eq {r1 r2 : ByteArray} (h1 : r1.size = 2048) (heq : r2 = r1) : Room4PosEq r1 r2 := by
  subst heq; exact ⟨h1, h1, rfl, rfl, rfl⟩

theorem room4PosEq_trans {r1 r2 r3 : ByteArray} (a : Room4PosEq r1 r2) (b : Room4PosEq r2 r3) :
    Room4PosEq r1 r3 :=
  ⟨a.1, b.2.1,
   b.2.2.1.trans a.2.2.1,
   b.2.2.2.1.trans a.2.2.2.1,
   b.2.2.2.2.trans a.2.2.2.2⟩

theorem x24_eq_of_room4PosEq {r1 r2 : ByteArray} (h : Room4PosEq r1 r2) :
    NesMario.Endgame.x24 r2 = NesMario.Endgame.x24 r1 := by
  change Smb.r8 r2 0x6D * 65536 + Smb.r8 r2 0x86 * 256 + Smb.r8 r2 0x400 =
         Smb.r8 r1 0x6D * 65536 + Smb.r8 r1 0x86 * 256 + Smb.r8 r1 0x400
  have hget : ∀ a : Nat, a < 2048 → r2.get! a = r1.get! a → Smb.r8 r2 a = Smb.r8 r1 a := by
    intro a ha he
    unfold Smb.r8
    have h1 : a < r1.size := by rw [h.1]; exact ha
    have h2 : a < r2.size := by rw [h.2.1]; exact ha
    simp only [h1, h2, ↓reduceDIte]
    have hg1 : r1.get! a = r1[a] := by
      have : r1.get! a = r1.data[a]! := rfl
      simpa [ByteArray.getElem_eq_getElem_data, getElem!_pos r1.data a h1] using this
    have hg2 : r2.get! a = r2[a] := by
      have : r2.get! a = r2.data[a]! := rfl
      simpa [ByteArray.getElem_eq_getElem_data, getElem!_pos r2.data a h2] using this
    rw [← hg1, ← hg2, he]
  rw [hget 0x6D (by decide) h.2.2.2.1,
      hget 0x86 (by decide) h.2.2.1,
      hget 0x400 (by decide) h.2.2.2.2]

private theorem room4Eq_rawWrite (s : Nes) (hsz : s.ram.size = 2048) (a : UInt16) (v : UInt8)
    (ha : a < 0x2000 → ∀ t ∈ room4NineAddrs, (a &&& 0x7FF).toNat ≠ t.toNat) :
    Room4Eq s.ram (rawWrite s a v).ram := by
  rw [rawWrite_ram]
  split
  · next hlt =>
    have hsz' : (s.ram.set! (a &&& 0x7FF).toNat v).size = 2048 := by rw [ByteArray.size_set!, hsz]
    have hne := ha hlt
    exact ⟨hsz, hsz',
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x057 v (by omega) (hne 0x0057 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x705 v (by omega) (hne 0x0705 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x700 v (by omega) (hne 0x0700 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x033 v (by omega) (hne 0x0033 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x045 v (by omega) (hne 0x0045 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x703 v (by omega) (hne 0x0703 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x086 v (by omega) (hne 0x0086 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x06D v (by omega) (hne 0x006D (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x400 v (by omega) (hne 0x0400 (by decide))⟩
  · exact room4Eq_of_eq hsz rfl

private theorem room4PosEq_rawWrite (s : Nes) (hsz : s.ram.size = 2048) (a : UInt16) (v : UInt8)
    (ha : a < 0x2000 → ∀ t ∈ room4PosAddrs, (a &&& 0x7FF).toNat ≠ t.toNat) :
    Room4PosEq s.ram (rawWrite s a v).ram := by
  rw [rawWrite_ram]
  split
  · next hlt =>
    have hsz' : (s.ram.set! (a &&& 0x7FF).toNat v).size = 2048 := by rw [ByteArray.size_set!, hsz]
    have hne := ha hlt
    exact ⟨hsz, hsz',
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x086 v (by omega) (hne 0x0086 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x06D v (by omega) (hne 0x006D (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x400 v (by omega) (hne 0x0400 (by decide))⟩
  · exact room4PosEq_of_eq hsz rfl

private theorem stack_ne_room4 (sp : UInt8) :
    stackAddr sp < 0x2000 → ∀ t ∈ room4NineAddrs, (stackAddr sp &&& 0x7FF).toNat ≠ t.toNat := by
  intro _ t ht
  have hsa := ModeStep.u8_stack_arith sp
  have hlo : 0x100 ≤ (stackAddr sp &&& 0x7FF).toNat := hsa.2.2.2.2.2.2.2.1
  have hhi : (stackAddr sp &&& 0x7FF).toNat < 0x200 := hsa.2.2.2.2.2.2.2.2
  simp only [room4NineAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change _ ≠ 0x057; omega
  · change _ ≠ 0x705; omega
  · change _ ≠ 0x700; omega
  · change _ ≠ 0x033; omega
  · change _ ≠ 0x045; omega
  · change _ ≠ 0x703; omega
  · change _ ≠ 0x086; omega
  · change _ ≠ 0x06D; omega
  · change _ ≠ 0x400; omega

private theorem stack_ne_room4Pos (sp : UInt8) :
    stackAddr sp < 0x2000 → ∀ t ∈ room4PosAddrs, (stackAddr sp &&& 0x7FF).toNat ≠ t.toNat :=
  fun hlt t ht => stack_ne_room4 sp hlt t (by
    simp only [room4PosAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
    simp only [room4NineAddrs, List.mem_cons, List.not_mem_nil, or_false]
    rcases ht with rfl | rfl | rfl <;> simp)

private def R4M {α : Type} (m : M α) : Prop :=
  ∀ s : Nes, s.ram.size = 2048 → Room4Eq s.ram (m.run s).2.ram

private theorem r4M_of_ram_eq {α} {m : M α} (h : ∀ s, (m.run s).2.ram = s.ram) : R4M m :=
  fun s hsz => room4Eq_of_eq hsz (h s)
private theorem r4M_bind {α β} {m1 : M α} {m2 : α → M β} (h1 : R4M m1) (h2 : ∀ a, R4M (m2 a)) :
    R4M (m1 >>= m2) := fun s hsz => by
  rw [StateT.run_bind]; have p1 := h1 s hsz; exact room4Eq_trans p1 (h2 _ _ p1.2.1)
private theorem r4M_get : R4M (get : M Nes) := r4M_of_ram_eq fun _ => rfl
private theorem r4M_rd (a : UInt16) : R4M (rd a) := r4M_of_ram_eq fun s => rd_run_ram s a
private theorem r4M_modP (f : UInt8 → UInt8) : R4M (modP f) := r4M_of_ram_eq fun _ => rfl
private theorem r4M_fault (msg : String) : R4M (fault msg) := r4M_of_ram_eq fun _ => rfl
private theorem r4M_push (v : UInt8) : R4M (push v) := fun s hsz => by
  have hp : ((push v).run s).2.ram = (rawWrite { s with s := s.s - 1 } (stackAddr s.s) v).ram := rfl
  rw [hp]; exact room4Eq_rawWrite { s with s := s.s - 1 } hsz _ v (stack_ne_room4 s.s)

private theorem r4M_interrupt : R4M interrupt := by
  dsimp [interrupt]
  refine r4M_bind r4M_get fun _ => r4M_bind (r4M_rd _) fun _ => r4M_bind r4M_get fun _ => ?_
  refine r4M_bind (r4M_rd _) fun _ => r4M_bind r4M_get fun _ => r4M_bind (r4M_push _) fun _ => ?_
  refine r4M_bind (r4M_push _) fun _ => r4M_bind r4M_get fun _ => ?_
  split
  · refine r4M_bind (r4M_of_ram_eq fun _ => rfl) fun _ => r4M_bind r4M_get fun _ => ?_
    refine r4M_bind (r4M_push _) fun _ => r4M_bind (r4M_modP _) fun _ => r4M_bind (r4M_rd _) fun _ => ?_
    exact r4M_bind (r4M_rd _) fun _ => r4M_of_ram_eq fun _ => rfl
  · refine r4M_bind (r4M_fault _) fun _ => r4M_bind (r4M_of_ram_eq fun _ => rfl) fun _ => r4M_bind r4M_get fun _ => ?_
    refine r4M_bind (r4M_push _) fun _ => r4M_bind (r4M_modP _) fun _ => r4M_bind (r4M_rd _) fun _ => ?_
    exact r4M_bind (r4M_rd _) fun _ => r4M_of_ram_eq fun _ => rfl

private theorem r4M_brk : R4M (exec .BRK) := by
  dsimp [exec]
  refine r4M_bind r4M_get fun _ => r4M_bind (r4M_of_ram_eq fun _ => rfl) fun _ => r4M_bind r4M_get fun _ => ?_
  refine r4M_bind (r4M_push _) fun _ => r4M_bind (r4M_push _) fun _ => r4M_bind r4M_get fun _ => ?_
  refine r4M_bind (r4M_of_ram_eq fun _ => rfl) fun _ => r4M_bind r4M_get fun _ => ?_
  refine r4M_bind (r4M_push _) fun _ => r4M_bind (r4M_modP _) fun _ => r4M_bind (r4M_rd _) fun _ => ?_
  exact r4M_bind (r4M_rd _) fun _ => r4M_of_ram_eq fun _ => rfl

private theorem r4M_jsr : R4M (exec .JSR) := by
  dsimp [exec]
  refine r4M_bind r4M_get fun _ => r4M_bind r4M_get fun _ => r4M_bind (r4M_rd _) fun _ => ?_
  refine r4M_bind r4M_get fun _ => r4M_bind (r4M_push _) fun _ => r4M_bind (r4M_push _) fun _ => ?_
  exact r4M_of_ram_eq fun _ => rfl

private theorem r4M_rmw (s : Nes) (hsz : s.ram.size = 2048) (f : UInt8 → Bool → UInt8 × Option Bool)
    (ha : s.ta < 0x2000 → ∀ t ∈ room4NineAddrs, (s.ta &&& 0x7FF).toNat ≠ t.toNat) :
    Room4Eq s.ram ((rmw f).run s).2.ram := by
  rw [Bounds.rmw_ram_eq f s hsz]
  split
  · next hlt =>
    let v := (f s.rm (s.p &&& Flag.C != 0)).1
    have hsz' : (s.ram.set! (s.ta &&& 0x7FF).toNat v).size = 2048 := by rw [ByteArray.size_set!, hsz]
    have hne := ha hlt
    exact ⟨hsz, hsz',
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x057 v (by omega) (hne 0x0057 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x705 v (by omega) (hne 0x0705 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x700 v (by omega) (hne 0x0700 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x033 v (by omega) (hne 0x0033 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x045 v (by omega) (hne 0x0045 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x703 v (by omega) (hne 0x0703 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x086 v (by omega) (hne 0x0086 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x06D v (by omega) (hne 0x006D (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x400 v (by omega) (hne 0x0400 (by decide))⟩
  · exact room4Eq_of_eq hsz rfl

private theorem r4PosM_rmw (s : Nes) (hsz : s.ram.size = 2048) (f : UInt8 → Bool → UInt8 × Option Bool)
    (ha : s.ta < 0x2000 → ∀ t ∈ room4PosAddrs, (s.ta &&& 0x7FF).toNat ≠ t.toNat) :
    Room4PosEq s.ram ((rmw f).run s).2.ram := by
  rw [Bounds.rmw_ram_eq f s hsz]
  split
  · next hlt =>
    let v := (f s.rm (s.p &&& Flag.C != 0)).1
    have hsz' : (s.ram.set! (s.ta &&& 0x7FF).toNat v).size = 2048 := by rw [ByteArray.size_set!, hsz]
    have hne := ha hlt
    exact ⟨hsz, hsz',
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x086 v (by omega) (hne 0x0086 (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x06D v (by omega) (hne 0x006D (by decide)),
      ModeStep.ram_get!_set!_ne s.ram hsz _ 0x400 v (by omega) (hne 0x0400 (by decide))⟩
  · exact room4PosEq_of_eq hsz rfl

private theorem official_write_mode_cert_r4 :
    ((List.range 256).all fun i =>
      let (mn, md) := opTable[i]!
      !(OfficialMn mn && writesMemMn mn) ||
        ([Mode.zpw, .zpr, .zxw, .zxr, .zyw, .abw, .abr, .axw, .axm, .ayw, .aym, .ixw, .iyw].contains md)) = true := by
  native_decide

private theorem official_mn_partition_r4 (mn : Mn) (hoff : OfficialMn mn = true) :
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

private theorem writesMem_of_sr_r4 (mn : Mn) (hoff : OfficialMn mn = true)
    (hsr : RouteStoreMn mn = true ∨ RouteRmwMn mn = true) : writesMemMn mn = true := by
  cases mn <;> simp only [OfficialMn, RouteStoreMn, RouteRmwMn, writesMemMn] at hoff hsr ⊢ <;>
    first | rfl | exact absurd hsr (by decide) | exact absurd hoff (by decide)

private theorem cpuTick_step_eq_r4 (n : Nes) (hf : n.frozen = false) :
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

/-- Outside the 43 direct Room 4 writers (`wRoom4DirectSites`) and any hitting indexed/indirect
store, a single `cpuTick` preserves ALL 9 Room 4 bytes. -/
theorem cpuTick_preserves_room4Bytes_outside (n : Nes) (h : StackInv n)
    (hnot : n.pc ∉ wRoom4DirectSites)
    (hidx : n.pc ∈ wRoom4ZpIndexedSites ∨ n.pc ∈ wRoom4AbsIndexedSites ∨
            n.pc ∈ highStackIywSites →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ room4NineAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat) :
    Room4Eq n.ram (NesMario.cpuTick.run n).2.ram := by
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
      s1.ta < 0x2000 → ∀ t ∈ room4NineAddrs, (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hw hlt t ht => by
    have hs1_ta : s1.ta = ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta := by rw [← hs1, hmd_st]
    have hmode_cases :
        staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr ∨ staticMode n.pc = .zxw ∨
        staticMode n.pc = .zxr ∨ staticMode n.pc = .zyw ∨ staticMode n.pc = .abw ∨
        staticMode n.pc = .abr ∨ staticMode n.pc = .axw ∨ staticMode n.pc = .axm ∨
        staticMode n.pc = .ayw ∨ staticMode n.pc = .aym ∨ staticMode n.pc = .ixw ∨
        staticMode n.pc = .iyw := by
      have hoff_st : OfficialMn (staticMn n.pc) = true := by rw [← hmn_st]; exact hoff
      have hc := List.all_eq_true.mp official_write_mode_cert_r4 (romByteAt n.pc).toNat
        (List.mem_range.mpr (romByteAt n.pc).toBitVec.isLt)
      change (!(OfficialMn (staticMn n.pc) && writesMemMn (staticMn n.pc)) ||
        ([Mode.zpw, .zpr, .zxw, .zxr, .zyw, .abw, .abr, .axw, .axm, .ayw, .aym, .ixw, .iyw].contains (staticMode n.pc))) = true at hc
      rw [hoff_st, hw] at hc
      cases hm' : staticMode n.pc <;> simp only [hm'] at hc <;> first | exact absurd hc (by decide) | simp
    have hzp_direct : ∀ (hm' : staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr),
        s1.ta = (romByteAt (n.pc + 1)).toUInt16 → (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' hta_z heq => by
      have ht_eq : (romByteAt (n.pc + 1)).toUInt16 = t :=
        UInt16.toNat.inj (by rw [UInt8.toNat_toUInt16, ← ModeStep.u8_toUInt16_and_7FF, ← hta_z, heq])
      have hhit : mayHitR4Direct t n.pc = true := by
        dsimp [mayHitR4Direct]; rcases hm' with h1 | h1 <;> rw [h1] <;> simp [ht_eq]
      exact hnot (room4_direct_mem ht hmem_cfg hw hhit)
    have hab_direct : ∀ (hm' : staticMode n.pc = .abw ∨ staticMode n.pc = .abr),
        s1.ta = romWordAt (n.pc + 1) → (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' hta_w heq => by
      have heq16 : s1.ta &&& 0x7FF = t := UInt16.toNat.inj heq
      have hhit : mayHitR4Direct t n.pc = true := by
        dsimp [mayHitR4Direct]; rcases hm' with h1 | h1 <;> rw [h1, ← hta_w] <;> simp [hlt, heq16]
      exact hnot (room4_direct_mem ht hmem_cfg hw hhit)
    have hzp_idx : staticMode n.pc = .zxw ∨ staticMode n.pc = .zxr ∨ staticMode n.pc = .zyw →
        (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' => by
      have hmem : n.pc ∈ wRoom4ZpIndexedSites :=
        List.mem_filter.mpr ⟨hmem_ni, by rcases hm' with h1 | h1 | h1 <;> simp [isR4ZpIndexedWrite, hw, h1]⟩
      rw [hs1_ta]; exact hidx (Or.inl hmem) (by rw [← hs1_ta]; exact hlt) t ht
    have hab_idx : ∀ (hm' : staticMode n.pc = .axw ∨ staticMode n.pc = .axm ∨
        staticMode n.pc = .ayw ∨ staticMode n.pc = .aym) (idx : UInt8),
        s1.ta = romWordAt (n.pc + 1) + idx.toUInt16 → (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' idx hta_w => by
      by_cases hmem : n.pc ∈ wRoom4AbsIndexedSites
      · rw [hs1_ta]; exact hidx (Or.inr (Or.inl hmem)) (by rw [← hs1_ta]; exact hlt) t ht
      · intro heq
        have heq16 : s1.ta &&& 0x7FF = t := UInt16.toNat.inj heq
        have hu16 : idx.toNat.toUInt16 = idx.toUInt16 := by
          apply UInt16.toNat.inj; rw [UInt8.toNat_toUInt16]
          exact Nat.mod_eq_of_lt (by have := idx.toNat_lt; omega)
        have hhit : mayHitR4AbsIndexed t n.pc = true := by
          dsimp [mayHitR4AbsIndexed]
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
  have hexec_eq : Room4Eq n.ram s2.ram := by
    rw [← hs2]
    rcases official_mn_partition_r4 mn hoff with
      h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
    · exact room4Eq_of_eq hsz (by rw [exec_ram_of_routePure mn h1, hs1_ram])
    · have hw : writesMemMn (staticMn n.pc) = true := by rw [← hmn_st]; exact writesMem_of_sr_r4 mn hoff (Or.inl h2)
      rw [exec_ram_store_of_routeStore s1 mn h2]
      simpa [hs1_ram] using room4Eq_rawWrite s1 hs1_sz s1.ta (storeRouteValue mn s1) (hta_safe hw)
    · have hw : writesMemMn (staticMn n.pc) = true := by rw [← hmn_st]; exact writesMem_of_sr_r4 mn hoff (Or.inr h3)
      have hrmw : ∀ f, Room4Eq s1.ram ((do let _ := (← get).rm; rmw f : M Unit).run s1).2.ram := fun f => by
        rw [StateT.run_bind, StateT.run_get, bindId, pureId]; exact r4M_rmw s1 hs1_sz f (hta_safe hw)
      have hres : Room4Eq s1.ram ((exec mn).run s1).2.ram := by
        cases mn <;> simp only [RouteRmwMn] at h3 <;> try exact absurd h3 (by decide)
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
      simpa [hs1_ram] using hres
    · exact room4Eq_of_eq hsz (by rw [exec_ram_of_branch mn h4, hs1_ram])
    · rw [h5]
      have : ((exec .PHA).run s1).2.ram = ((push s1.a).run s1).2.ram := rfl
      rw [this]; simpa [hs1_ram] using r4M_push s1.a s1 hs1_sz
    · rw [h6]
      have : ((exec .PHP).run s1).2.ram = ((push (s1.p ||| Flag.B ||| Flag.U)).run s1).2.ram := rfl
      rw [this]; simpa [hs1_ram] using r4M_push (s1.p ||| Flag.B ||| Flag.U) s1 hs1_sz
    · rw [h7]; exact room4Eq_of_eq hsz (by
        unfold exec pullS setA
        simp only [StateT.run_bind, StateT.run_get, StateT.run_modifyGet, StateT.run_modify, bindId, pureId, rd_run_ram, hs1_ram])
    · rw [h8]; exact room4Eq_of_eq hsz (by
        unfold exec pullS modP
        simp only [StateT.run_bind, StateT.run_get, StateT.run_modifyGet, StateT.run_modify, bindId, pureId, rd_run_ram, hs1_ram])
    · rw [h9]; exact room4Eq_of_eq hsz (by simp [exec, StateT.run_bind, StateT.run_get, hs1_ram])
    · rw [h10]; simpa [hs1_ram] using r4M_jsr s1 hs1_sz
    · rw [h11]; exact room4Eq_of_eq hsz (by rw [exec_ram_RTS, hs1_ram])
    · rw [h12]; exact room4Eq_of_eq hsz (by rw [exec_ram_RTI, hs1_ram])
    · rw [h13]; simpa [hs1_ram] using r4M_brk s1 hs1_sz
  have hp : opTable[(fetch.run n).1.toNat]! = (mn, md) := Prod.ext hmn hmd
  rw [cpuTick_step_eq_r4 n hf]; dsimp only; rw [hp, hs1, hs2]
  split
  · exact room4Eq_trans hexec_eq (r4M_interrupt s2 hexec_eq.2.1)
  · exact hexec_eq

/-- Outside the 16 direct position writers (`wRoom4PosDirectSites`) and hitting indexed/indirect
stores, a single `cpuTick` preserves all 3 Room 4 position bytes (`$86, $6d, $0400`). -/
theorem cpuTick_preserves_room4Pos_outside (n : Nes) (h : StackInv n)
    (hnot : n.pc ∉ wRoom4PosDirectSites)
    (hidx : n.pc ∈ wRoom4ZpIndexedSites ∨ n.pc ∈ wRoom4PosAbsIndexedSites ∨
            n.pc ∈ highStackIywSites →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ room4PosAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat) :
    Room4PosEq n.ram (NesMario.cpuTick.run n).2.ram := by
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
      s1.ta < 0x2000 → ∀ t ∈ room4PosAddrs, (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hw hlt t ht => by
    have hs1_ta : s1.ta = ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta := by rw [← hs1, hmd_st]
    have hmode_cases :
        staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr ∨ staticMode n.pc = .zxw ∨
        staticMode n.pc = .zxr ∨ staticMode n.pc = .zyw ∨ staticMode n.pc = .abw ∨
        staticMode n.pc = .abr ∨ staticMode n.pc = .axw ∨ staticMode n.pc = .axm ∨
        staticMode n.pc = .ayw ∨ staticMode n.pc = .aym ∨ staticMode n.pc = .ixw ∨
        staticMode n.pc = .iyw := by
      have hoff_st : OfficialMn (staticMn n.pc) = true := by rw [← hmn_st]; exact hoff
      have hc := List.all_eq_true.mp official_write_mode_cert_r4 (romByteAt n.pc).toNat
        (List.mem_range.mpr (romByteAt n.pc).toBitVec.isLt)
      change (!(OfficialMn (staticMn n.pc) && writesMemMn (staticMn n.pc)) ||
        ([Mode.zpw, .zpr, .zxw, .zxr, .zyw, .abw, .abr, .axw, .axm, .ayw, .aym, .ixw, .iyw].contains (staticMode n.pc))) = true at hc
      rw [hoff_st, hw] at hc
      cases hm' : staticMode n.pc <;> simp only [hm'] at hc <;> first | exact absurd hc (by decide) | simp
    have hzp_direct : ∀ (hm' : staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr),
        s1.ta = (romByteAt (n.pc + 1)).toUInt16 → (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' hta_z heq => by
      have ht_eq : (romByteAt (n.pc + 1)).toUInt16 = t :=
        UInt16.toNat.inj (by rw [UInt8.toNat_toUInt16, ← ModeStep.u8_toUInt16_and_7FF, ← hta_z, heq])
      have hhit : mayHitR4Direct t n.pc = true := by
        dsimp [mayHitR4Direct]; rcases hm' with h1 | h1 <;> rw [h1] <;> simp [ht_eq]
      exact hnot (room4Pos_direct_mem ht hmem_cfg hw hhit)
    have hab_direct : ∀ (hm' : staticMode n.pc = .abw ∨ staticMode n.pc = .abr),
        s1.ta = romWordAt (n.pc + 1) → (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' hta_w heq => by
      have heq16 : s1.ta &&& 0x7FF = t := UInt16.toNat.inj heq
      have hhit : mayHitR4Direct t n.pc = true := by
        dsimp [mayHitR4Direct]; rcases hm' with h1 | h1 <;> rw [h1, ← hta_w] <;> simp [hlt, heq16]
      exact hnot (room4Pos_direct_mem ht hmem_cfg hw hhit)
    have hzp_idx : staticMode n.pc = .zxw ∨ staticMode n.pc = .zxr ∨ staticMode n.pc = .zyw →
        (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' => by
      have hmem : n.pc ∈ wRoom4ZpIndexedSites :=
        List.mem_filter.mpr ⟨hmem_ni, by rcases hm' with h1 | h1 | h1 <;> simp [isR4ZpIndexedWrite, hw, h1]⟩
      rw [hs1_ta]; exact hidx (Or.inl hmem) (by rw [← hs1_ta]; exact hlt) t ht
    have hab_idx : ∀ (hm' : staticMode n.pc = .axw ∨ staticMode n.pc = .axm ∨
        staticMode n.pc = .ayw ∨ staticMode n.pc = .aym) (idx : UInt8),
        s1.ta = romWordAt (n.pc + 1) + idx.toUInt16 → (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' idx hta_w => by
      by_cases hmem : n.pc ∈ wRoom4PosAbsIndexedSites
      · rw [hs1_ta]; exact hidx (Or.inr (Or.inl hmem)) (by rw [← hs1_ta]; exact hlt) t ht
      · intro heq
        have heq16 : s1.ta &&& 0x7FF = t := UInt16.toNat.inj heq
        have hu16 : idx.toNat.toUInt16 = idx.toUInt16 := by
          apply UInt16.toNat.inj; rw [UInt8.toNat_toUInt16]
          exact Nat.mod_eq_of_lt (by have := idx.toNat_lt; omega)
        have hhit : mayHitR4AbsIndexed t n.pc = true := by
          dsimp [mayHitR4AbsIndexed]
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
  have hexec_eq : Room4PosEq n.ram s2.ram := by
    rw [← hs2]
    rcases official_mn_partition_r4 mn hoff with
      h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
    · exact room4PosEq_of_eq hsz (by rw [exec_ram_of_routePure mn h1, hs1_ram])
    · have hw : writesMemMn (staticMn n.pc) = true := by rw [← hmn_st]; exact writesMem_of_sr_r4 mn hoff (Or.inl h2)
      rw [exec_ram_store_of_routeStore s1 mn h2]
      simpa [hs1_ram] using room4PosEq_rawWrite s1 hs1_sz s1.ta (storeRouteValue mn s1) (hta_safe hw)
    · have hw : writesMemMn (staticMn n.pc) = true := by rw [← hmn_st]; exact writesMem_of_sr_r4 mn hoff (Or.inr h3)
      have hrmw : ∀ f, Room4PosEq s1.ram ((do let _ := (← get).rm; rmw f : M Unit).run s1).2.ram := fun f => by
        rw [StateT.run_bind, StateT.run_get, bindId, pureId]; exact r4PosM_rmw s1 hs1_sz f (hta_safe hw)
      have hres : Room4PosEq s1.ram ((exec mn).run s1).2.ram := by
        cases mn <;> simp only [RouteRmwMn] at h3 <;> try exact absurd h3 (by decide)
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
      simpa [hs1_ram] using hres
    · exact room4PosEq_of_eq hsz (by rw [exec_ram_of_branch mn h4, hs1_ram])
    · rw [h5]
      have : ((exec .PHA).run s1).2.ram = ((push s1.a).run s1).2.ram := rfl
      rw [this]; simpa [hs1_ram] using room4PosEq_of_room4Eq (r4M_push s1.a s1 hs1_sz)
    · rw [h6]
      have : ((exec .PHP).run s1).2.ram = ((push (s1.p ||| Flag.B ||| Flag.U)).run s1).2.ram := rfl
      rw [this]; simpa [hs1_ram] using room4PosEq_of_room4Eq (r4M_push (s1.p ||| Flag.B ||| Flag.U) s1 hs1_sz)
    · rw [h7]; exact room4PosEq_of_eq hsz (by
        unfold exec pullS setA
        simp only [StateT.run_bind, StateT.run_get, StateT.run_modifyGet, StateT.run_modify, bindId, pureId, rd_run_ram, hs1_ram])
    · rw [h8]; exact room4PosEq_of_eq hsz (by
        unfold exec pullS modP
        simp only [StateT.run_bind, StateT.run_get, StateT.run_modifyGet, StateT.run_modify, bindId, pureId, rd_run_ram, hs1_ram])
    · rw [h9]; exact room4PosEq_of_eq hsz (by simp [exec, StateT.run_bind, StateT.run_get, hs1_ram])
    · rw [h10]; simpa [hs1_ram] using room4PosEq_of_room4Eq (r4M_jsr s1 hs1_sz)
    · rw [h11]; exact room4PosEq_of_eq hsz (by rw [exec_ram_RTS, hs1_ram])
    · rw [h12]; exact room4PosEq_of_eq hsz (by rw [exec_ram_RTI, hs1_ram])
    · rw [h13]; simpa [hs1_ram] using room4PosEq_of_room4Eq (r4M_brk s1 hs1_sz)
  have hp : opTable[(fetch.run n).1.toNat]! = (mn, md) := Prod.ext hmn hmd
  rw [cpuTick_step_eq_r4 n hf]; dsimp only; rw [hp, hs1, hs2]
  split
  · exact room4PosEq_trans hexec_eq (room4PosEq_of_room4Eq (r4M_interrupt s2 hexec_eq.2.1))
  · exact hexec_eq

/-- Under `IywPtrSafeWeak`, all 7 `blockBufIywSites` are discharged automatically: the caller
only excludes `wRoom4DirectSites`, hitting indexed writes, and the 2 non-block-buffer indirect
sites (`$871C` for `$0400` and `$90DC`). -/
theorem cpuTick_preserves_room4Bytes_of_weak (n : Nes) (h : StackInv n) (hw : IywPtrSafeWeak n)
    (hnot : n.pc ∉ wRoom4DirectSites)
    (hnot871C : n.pc ≠ 0x871C) (hnot90DC : n.pc ≠ 0x90DC)
    (hidx : n.pc ∈ wRoom4ZpIndexedSites ∨ n.pc ∈ wRoom4AbsIndexedSites →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ room4NineAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat)
    (hiyw_ta : n.pc ∈ blockBufIywSites →
      ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta = iyTarget n) :
    Room4Eq n.ram (NesMario.cpuTick.run n).2.ram := by
  refine cpuTick_preserves_room4Bytes_outside n h hnot ?_
  intro hcase
  rcases hcase with hzp | hab | hind
  · exact hidx (Or.inl hzp)
  · exact hidx (Or.inr hab)
  · have hc := highStackIyw_partition_cert
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hpart := List.all_eq_true.mp hc.1.1.1.2 n.pc hind
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hpart
    rcases hpart with (h871c | h90dc) | hbb
    · exact absurd h871c hnot871C
    · exact absurd h90dc hnot90DC
    · dsimp only
      rw [hiyw_ta hbb]
      exact blockBufIyw_avoids_room4 n hw hbb

/-- Composes `StackClosureInv` preservation with 9-byte Room 4 preservation outside writers. -/
theorem stackClosure_preserves_room4Bytes_outside (n : Nes) (h : StackClosureInv n)
    (hs : ReducedStepSide n)
    (hnot : n.pc ∉ wRoom4DirectSites)
    (hidx : n.pc ∈ wRoom4ZpIndexedSites ∨ n.pc ∈ wRoom4AbsIndexedSites ∨
            n.pc ∈ highStackIywSites →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ room4NineAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat) :
    StackClosureInv (NesMario.cpuTick.run n).2 ∧ Room4Eq n.ram (NesMario.cpuTick.run n).2.ram :=
  ⟨stackClosureInv_cpuTick n h hs, cpuTick_preserves_room4Bytes_outside n h.1 hnot hidx⟩

private theorem tickN_succ_r (k : Nat) (s : Nes) :
    Bounds.tickN (k + 1) s = (NesMario.cpuTick.run (Bounds.tickN k s)).2 := by
  induction k generalizing s with
  | zero => simp [Bounds.tickN]
  | succ k' ih =>
    rw [tickN_succ (k' + 1) s, ih (NesMario.cpuTick.run s).2, ← tickN_succ k' s]

/-- Multi-tick preservation of the 3 Room 4 position bytes across `k` ticks outside writers. -/
theorem tickN_preserves_room4Pos_outside (k : Nat) (n : Nes) (hsz : n.ram.size = 2048)
    (hstep : ∀ j < k,
      let s := Bounds.tickN j n
      StackInv s ∧
      s.pc ∉ wRoom4PosDirectSites ∧
      (s.pc ∈ wRoom4ZpIndexedSites ∨ s.pc ∈ wRoom4PosAbsIndexedSites ∨
       s.pc ∈ highStackIywSites →
        let ta := ((addr (staticMode s.pc)).run (fetch.run s).2).2.ta
        ta < 0x2000 → ∀ t ∈ room4PosAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat)) :
    Room4PosEq n.ram (Bounds.tickN k n).ram := by
  induction k with
  | zero => exact room4PosEq_of_eq hsz rfl
  | succ k' ih =>
    have ihk := ih (fun j hj => hstep j (by omega))
    obtain ⟨hinv, hnot, hidx⟩ := hstep k' (by omega)
    have hcur := cpuTick_preserves_room4Pos_outside (Bounds.tickN k' n) hinv hnot hidx
    rw [tickN_succ_r]
    exact room4PosEq_trans ihk hcur

/-! ## Section 4: Bridges to `Room4Induction.FrameLaw` & `Room4EntryOnly` -/

/-- A frame decomposition witnessing `NesMario.step pad m = tickN (k1 + k2 + k3) m`, where:
- the first `k1` ticks avoid `wRoom4PosDirectSites` and hitting indexed/indirect writes;
- the `k2`-tick `MovePlayerHorizontally` window (`$BF09..$BF4A`) updates `x24` by
  `movePos (r8 (post).ram 0x57) (r8 pre.ram 0x6D) (r8 pre.ram 0x86) (r8 pre.ram 0x400)`;
- the last `k3` ticks avoid `wRoom4PosDirectSites` and hitting indexed/indirect writes. -/
structure PosWindowCert (m : Nes) (pad : UInt8) (k1 k2 k3 : Nat) : Prop where
  step_eq : NesMario.step pad m = Bounds.tickN (k1 + k2 + k3) m
  ram_sz : m.ram.size = 2048
  mid_sz : (Bounds.tickN k2 (Bounds.tickN k1 m)).ram.size = 2048
  pre_safe : ∀ j < k1,
    let s := Bounds.tickN j m
    StackInv s ∧
    s.pc ∉ wRoom4PosDirectSites ∧
    (s.pc ∈ wRoom4ZpIndexedSites ∨ s.pc ∈ wRoom4PosAbsIndexedSites ∨
     s.pc ∈ highStackIywSites →
      let ta := ((addr (staticMode s.pc)).run (fetch.run s).2).2.ta
      ta < 0x2000 → ∀ t ∈ room4PosAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat)
  move_eq :
    let sPre := Bounds.tickN k1 m
    let sMid := Bounds.tickN k2 sPre
    let sEnd := Bounds.tickN k3 sMid
    x24 sMid.ram = movePos (Smb.r8 sEnd.ram 0x57) (Smb.r8 sPre.ram 0x6D)
      (Smb.r8 sPre.ram 0x86) (Smb.r8 sPre.ram 0x400)
  post_safe : ∀ j < k3,
    let s := Bounds.tickN j (Bounds.tickN k2 (Bounds.tickN k1 m))
    StackInv s ∧
    s.pc ∉ wRoom4PosDirectSites ∧
    (s.pc ∈ wRoom4ZpIndexedSites ∨ s.pc ∈ wRoom4PosAbsIndexedSites ∨
     s.pc ∈ highStackIywSites →
      let ta := ((addr (staticMode s.pc)).run (fetch.run s).2).2.ta
      ta < 0x2000 → ∀ t ∈ room4PosAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat)

private theorem tickN_add_bridge (a b : Nat) (s : Nes) :
    Bounds.tickN (a + b) s = Bounds.tickN b (Bounds.tickN a s) := by
  induction b with
  | zero => simp [Bounds.tickN]
  | succ b' ih =>
    rw [show a + (b' + 1) = (a + b') + 1 by omega, tickN_succ_r, ih, tickN_succ_r]

private theorem r8_eq_of_room4PosEq {r1 r2 : ByteArray} (h : Room4PosEq r1 r2)
    (a : Nat) (he : r2.get! a = r1.get! a) (ha : a < 2048) : Smb.r8 r2 a = Smb.r8 r1 a := by
  unfold Smb.r8
  have h1 : a < r1.size := by rw [h.1]; exact ha
  have h2 : a < r2.size := by rw [h.2.1]; exact ha
  simp only [h1, h2, ↓reduceDIte]
  have hg1 : r1.get! a = r1[a] := by
    have : r1.get! a = r1.data[a]! := rfl
    simpa [ByteArray.getElem_eq_getElem_data, getElem!_pos r1.data a h1] using this
  have hg2 : r2.get! a = r2[a] := by
    have : r2.get! a = r2.data[a]! := rfl
    simpa [ByteArray.getElem_eq_getElem_data, getElem!_pos r2.data a h2] using this
  rw [← hg1, ← hg2, he]

/-- **Write-set exclusion derives `Room4Induction.FrameLaw` unconditionally.** -/
theorem frameLaw_of_posWindow {m : Nes} {pad : UInt8} {k1 k2 k3 : Nat}
    (c : PosWindowCert m pad k1 k2 k3) :
    Room4Induction.FrameLaw m pad := by
  unfold Room4Induction.FrameLaw
  have hsplit : Bounds.tickN (k1 + k2 + k3) m =
      Bounds.tickN k3 (Bounds.tickN k2 (Bounds.tickN k1 m)) := by
    rw [tickN_add_bridge (k1 + k2) k3 m, tickN_add_bridge k1 k2 m]
  rw [c.step_eq, hsplit]
  have hpre := tickN_preserves_room4Pos_outside k1 m c.ram_sz c.pre_safe
  have hpost : Room4PosEq (Bounds.tickN k2 (Bounds.tickN k1 m)).ram
      (Bounds.tickN k3 (Bounds.tickN k2 (Bounds.tickN k1 m))).ram :=
    tickN_preserves_room4Pos_outside k3 _ c.mid_sz c.post_safe
  rw [x24_eq_of_room4PosEq hpost, c.move_eq]
  rw [r8_eq_of_room4PosEq hpre 0x6D hpre.2.2.2.1 (by decide),
      r8_eq_of_room4PosEq hpre 0x86 hpre.2.2.1 (by decide),
      r8_eq_of_room4PosEq hpre 0x400 hpre.2.2.2.2 (by decide)]

/-- **Room 4 lower bound (`696 ≤ n`) with `FrameLaw` discharged by the closure write-set bridge.**
Replaces the opaque per-frame `FrameLaw` conjunct of `DispatchObligation` with `PosWindowCert`,
leaving only the 3 local state bounds (`page ≤ 254`, `2048 ≤ x24`, `velocity ≤ 24 * 256`),
`Room4SpeedLaw.AtEntry`/`Step`, and the trigger cell. -/
theorem no_entry_before_696_of_closure (entry : Nes) (pad : Nat → UInt8) {n pos i row : Nat}
    (e : EntryOk entry)
    (hwin : ∀ t, ∃ k1 k2 k3, PosWindowCert (machine entry pad t) (pad t) k1 k2 k3)
    (hlocal : ∀ t,
      Smb.r8 (NesMario.step (pad t) (machine entry pad t)).ram 0x6D ≤ 254 ∧
      2048 ≤ X24 (NesMario.step (pad t) (machine entry pad t)) ∧
      velocity (NesMario.step (pad t) (machine entry pad t)) ≤ 24 * 256)
    (hAt : Room4SpeedLaw.AtEntry (machine entry pad))
    (hStep : Room4SpeedLaw.Step (machine entry pad) n)
    (contact : pos = X24 (machine entry pad n))
    (hi : WaterRoom.SideIndex i) (hit : ((pos / 256 + Bounds.xA i) / 16, row) ∈ WaterRoom.pipeBottoms) :
    696 ≤ n := by
  have hdisp : ∀ t, DispatchObligation (machine entry pad t) (pad t) := fun t => by
    obtain ⟨k1, k2, k3, hc⟩ := hwin t
    exact ⟨frameLaw_of_posWindow hc, hlocal t⟩
  exact no_entry_before_696_of_speedlaw entry pad e hdisp hAt hStep contact hi hit

#print axioms room4WriterCert_true
#print axioms room4_matches_Room4Dispatch
#print axioms blockBufIyw_avoids_room4
#print axioms iyw_871C_avoids_room4_non0400
#print axioms cpuTick_preserves_room4Bytes_outside
#print axioms cpuTick_preserves_room4Pos_outside
#print axioms cpuTick_preserves_room4Bytes_of_weak
#print axioms stackClosure_preserves_room4Bytes_outside
#print axioms tickN_preserves_room4Pos_outside
#print axioms frameLaw_of_posWindow
#print axioms no_entry_before_696_of_closure

end NesMario.Endgame.Room4ClosureBridge
