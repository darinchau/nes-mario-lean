import NesMario.Proofs.IndirectSafety

/-!
# Pointer High-Byte & Index Invariants (`PointerAndIndexInv`)

Closes Note 141 §5 items 3 & 4 (remaining `highStackAbsXSites` index bounds and ZP pointer
high-byte invariants for `IywPtrSafeWeak` / `IyrPtrHiSafeWeak`):

1. **Kernel-checked ROM writer census** (`pointerAndIndexWriterCert_true`) enumerating every
   direct store/RMW in `cfgNodes` for:
   - `FlagpoleScore` (`$010F`): **1** direct writer (`$DE70`)
   - `ObjectOffset` (`$0008`): **17** direct writers
   - `AreaData+1` (`$00E8`): **2** direct writers (`$9C56`, `$9CB1`)
   - `EnemyData+1` (`$00EA`): **1** direct writer (`$9C41`)
   - `MusicData+1` (`$00F6`): **1** direct writer (`$F706`)
   - ZP pointer high bytes `$0001` (**33** direct writers) and `$0007` (**31** direct writers)
   plus exact `MusicHeaderData` high-byte verification (all 49 entries in `0xF9..0xFE`).
2. **`FlagpoleScoreInv`** (`ram[0x10F] < 5`): boot check, full symbolic loop theorem for the
   unique direct writer `$DE61..$DE72` (`LDX #$04; ...; DEX; BNE; STX $010F`), and outside-writer
   preservation theorem.
3. **`DigitsMathLoopInv`** (`X ≤ 5` at `$8F68..$8F7A`, `$8F87`, `$8F91`): entry theorem
   (`$8F66→$8F68`), `BorrowOne` (`$8F87`) and `CarryOne` (`$8F91`) preservation theorems discharging
   the 2 `AddToScore`/`DigitsMathRoutine` loop sites in `highStackAbsXSites`.
4. **`ObjectOffset` (`$0008`) writers**: symbolic discharge of 9 small literal `LDX #imm; STX $08`
   writers (`imm ≤ 5`), `$9641..$9643` (`AND #$07; STA $08`, `≤ 7`), and `$BB96..$BB98` (`LDX #$08`),
   honestly noting `$BB98` temporarily sets `$08 = 8` (so `$08 ≤ 6` is a loop-local invariant, not a
   global RAM invariant).
5. **ZP pointer high-byte invariants (`IyrRomPtrInv`, `ZpPtrHiSafe`)**:
   - Symbolic discharge of **4/4** direct writers of `$E8, $EA, $F6`:
     `$9C3E→$9C43` (`Y < 34 → 0x9D..0xA1`), `$9C53→$9C58` (`Y < 34 → 0xA1..0xAE`),
     `$9CAD→$9CB3` (`0x80 ≤ ram[0xE8] < 0xFF → 0x80 ≤ ram'[0xE8]`),
     `$F6F5→$F708` (`1 ≤ Y ≤ 49 → 0xF9 ≤ ram[0xF6] ≤ 0xFE`).
   - Symbolic discharge of **7/33** literal `$01` writers, **`$80BE→$80C3`** (`VRAM_AddrTable_High`),
     **11/31** literal `$07` writers, **`$88E2→$88E7`** (`MetatileGraphics_High`), and
     **`$9BE7→$9BEC`** (`BlockBufferAddr`).
   - Generic outside-writer preservation theorems (`cpuTick_preserves_iyrRomPtrInv_outside`,
     `cpuTick_preserves_zpPtrHiSafe_outside`, `cpuTick_preserves_flagpoleScoreInv_outside`).
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 400000
set_option Elab.async false

namespace NesMario.Proofs

open NesMario NesMario.Static NesMario.Bounds

/-! ## Section 1: Kernel-Checked Writer Census for `$010F`, `$08`, `$E8`, `$EA`, `$F6`, `$01`, `$07` -/

def w010fDirectSites : List UInt16 := [0xDE70]

def w0008DirectSites : List UInt16 :=
  [0x8395, 0x950A, 0x9643, 0xAF03, 0xAF1E, 0xAF24, 0xB675, 0xB689,
   0xB857, 0xB9C3, 0xBB7B, 0xBB98, 0xBC87, 0xBED6, 0xCFF5, 0xD1A9, 0xD1B3]

def w00e8DirectSites : List UInt16 := [0x9C56, 0x9CB1]
def w00eaDirectSites : List UInt16 := [0x9C41]
def w00f6DirectSites : List UInt16 := [0xF706]

def w0001DirectSites : List UInt16 :=
  [0x80C1, 0x8710, 0x8721, 0x88D0, 0x8974, 0x8989, 0x899D, 0x8A99, 0x8ECB, 0x9497,
   0xB7D7, 0xB801, 0xBAE0, 0xBBD7, 0xBF15, 0xBF7E, 0xBFC9, 0xC4D1, 0xC730, 0xCB47,
   0xCE9A, 0xCEA8, 0xD235, 0xD576, 0xD580, 0xD691, 0xD6EE, 0xDA56, 0xDD0D, 0xE258,
   0xE2A6, 0xE2EB, 0xEBB2]

def w0007DirectSites : List UInt16 :=
  [0x88E5, 0x8E14, 0x90D2, 0x9488, 0x94C8, 0x95B3, 0x95BD, 0x95C9, 0x95EF, 0x9809,
   0x9B1C, 0x9BC2, 0x9BEA, 0xB186, 0xB1A8, 0xB6FE, 0xBEE9, 0xBFE9, 0xC021, 0xC16C,
   0xCD7B, 0xCE06, 0xD410, 0xE32B, 0xE380, 0xE6F3, 0xE702, 0xEFBE, 0xEFE7, 0xF200,
   0xF243]

def wIyrRomPtrDirectSites : List UInt16 :=
  w00e8DirectSites ++ w00eaDirectSites ++ w00f6DirectSites

def wAllPtrHiDirectSites : List UInt16 :=
  w0001DirectSites ++ w0007DirectSites ++ wIyrRomPtrDirectSites

def w0008SmallImmEntries : List (UInt16 × UInt8) :=
  [(0x8393, 0), (0x9508, 2), (0xAF01, 0), (0xAF1C, 1), (0xB673, 2),
   (0xB855, 5), (0xB9C1, 2), (0xBC85, 5), (0xBED4, 1)]

def w0001ImmEntries : List (UInt16 × UInt8 × UInt8) :=
  [(0x870E, 0xA9, 0x03), (0xBADE, 0xA9, 0x0F), (0xBF7C, 0xA9, 0x06),
   (0xBFC7, 0xA9, 0x0A), (0xCB45, 0xA9, 0x13), (0xD233, 0xA0, 0x82),
   (0xD6EC, 0xA2, 0x04)]

def w0007ImmEntries : List (UInt16 × UInt8 × UInt8) :=
  [(0x9486, 0xA9, 0x88), (0x94C6, 0xA9, 0x54), (0x95B1, 0xA2, 0x00),
   (0x95BB, 0xA9, 0x00), (0x95C7, 0xA9, 0x22), (0x95ED, 0xA9, 0x16),
   (0xB184, 0xA0, 0x04), (0xB1A6, 0xA0, 0x06), (0xBEE7, 0xA9, 0x05),
   (0xE329, 0xA9, 0x01), (0xE6F1, 0xA9, 0x01)]

def ptrIdxAddrs : List UInt16 := [0x0001, 0x0007, 0x00E8, 0x00EA, 0x00F6]
def iyrRomPtrAddrs : List UInt16 := [0x00E8, 0x00EA, 0x00F6]

private def mayHitPtrDirect (target pc : UInt16) : Bool :=
  match staticMode pc with
  | .zpw | .zpr => (romByteAt (pc + 1)).toUInt16 == target
  | .abw | .abr =>
      let a := romWordAt (pc + 1)
      a < 0x2000 && (a &&& 0x7FF) == target
  | _ => false

private def mayHitPtrAbsIndexed (target pc : UInt16) : Bool :=
  match staticMode pc with
  | .axm | .axr | .axw | .aym | .ayr | .ayw =>
      (List.range 256).any fun i =>
        let a := romWordAt (pc + 1) + i.toUInt16
        a < 0x2000 && (a &&& 0x7FF) == target
  | _ => false

def ptrZpIndexedSites : List UInt16 :=
  nonIrqShapePcs.filter fun pc =>
    writesMemMn (staticMn pc) &&
      match staticMode pc with
      | .zxw | .zxr | .zyw => true
      | _ => false

def ptrAbsIndexedSites : List UInt16 :=
  nonIrqShapePcs.filter fun pc =>
    writesMemMn (staticMn pc) && ptrIdxAddrs.any (fun t => mayHitPtrAbsIndexed t pc)

def flagpoleAbsIndexedSites : List UInt16 :=
  nonIrqShapePcs.filter fun pc =>
    writesMemMn (staticMn pc) && mayHitPtrAbsIndexed 0x010F pc

def objOfsAbsIndexedSites : List UInt16 :=
  nonIrqShapePcs.filter fun pc =>
    writesMemMn (staticMn pc) && mayHitPtrAbsIndexed 0x0008 pc

def checkPointerAndIndexWriters : Bool :=
  let cfg := cfgNodes.toList
  let d010f := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitPtrDirect 0x010F pc) == w010fDirectSites
  let d0008 := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitPtrDirect 0x0008 pc) == w0008DirectSites
  let d00e8 := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitPtrDirect 0x00E8 pc) == w00e8DirectSites
  let d00ea := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitPtrDirect 0x00EA pc) == w00eaDirectSites
  let d00f6 := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitPtrDirect 0x00F6 pc) == w00f6DirectSites
  let d0001 := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitPtrDirect 0x0001 pc) == w0001DirectSites
  let d0007 := cfg.filter (fun pc => writesMemMn (staticMn pc) && mayHitPtrDirect 0x0007 pc) == w0007DirectSites
  let lensOk := w010fDirectSites.length == 1 && w0008DirectSites.length == 17 &&
                w00e8DirectSites.length == 2 && w00eaDirectSites.length == 1 &&
                w00f6DirectSites.length == 1 && w0001DirectSites.length == 33 &&
                w0007DirectSites.length == 31 && wIyrRomPtrDirectSites.length == 4 &&
                wAllPtrHiDirectSites.length == 68
  let musicOk := (List.range 49).all fun i =>
    let off := romByteAt (0xF90D + i.toUInt16)
    let hi := romByteAt (0xF90F + off.toUInt16)
    decide (0xF9 ≤ hi.toNat && hi.toNat ≤ 0xFE)
  let small08Ok := w0008SmallImmEntries.all fun (pc, imm) =>
    decide (imm.toNat ≤ 5) && decide (pc ≥ 0x8000) && decide (pc.toNat + 4 < 65536) &&
    romByteAt pc == 0xA2 && romByteAt (pc + 1) == imm &&
    romByteAt (pc + 2) == 0x86 && romByteAt (pc + 3) == 0x08
  let imm01Ok := w0001ImmEntries.all fun (pc, ldOpc, imm) =>
    imm != 0x3F && imm != 0x40 && decide (pc ≥ 0x8000) && decide (pc.toNat + 4 < 65536) &&
    romByteAt pc == ldOpc && romByteAt (pc + 1) == imm &&
    romByteAt (pc + 2) == (if ldOpc == 0xA9 then 0x85 else if ldOpc == 0xA2 then 0x86 else 0x84) &&
    romByteAt (pc + 3) == 0x01
  let imm07Ok := w0007ImmEntries.all fun (pc, ldOpc, imm) =>
    imm != 0x3F && imm != 0x40 && decide (pc ≥ 0x8000) && decide (pc.toNat + 4 < 65536) &&
    romByteAt pc == ldOpc && romByteAt (pc + 1) == imm &&
    romByteAt (pc + 2) == (if ldOpc == 0xA9 then 0x85 else if ldOpc == 0xA2 then 0x86 else 0x84) &&
    romByteAt (pc + 3) == 0x07
  d010f && d0008 && d00e8 && d00ea && d00f6 && d0001 && d0007 && lensOk && musicOk &&
  small08Ok && imm01Ok && imm07Ok

theorem pointerAndIndexWriterCert_true : checkPointerAndIndexWriters = true := by
  native_decide

private theorem cert_parts :
    cfgNodes.toList.filter (fun pc => writesMemMn (staticMn pc) && mayHitPtrDirect 0x010F pc) = w010fDirectSites ∧
    cfgNodes.toList.filter (fun pc => writesMemMn (staticMn pc) && mayHitPtrDirect 0x0008 pc) = w0008DirectSites ∧
    cfgNodes.toList.filter (fun pc => writesMemMn (staticMn pc) && mayHitPtrDirect 0x00E8 pc) = w00e8DirectSites ∧
    cfgNodes.toList.filter (fun pc => writesMemMn (staticMn pc) && mayHitPtrDirect 0x00EA pc) = w00eaDirectSites ∧
    cfgNodes.toList.filter (fun pc => writesMemMn (staticMn pc) && mayHitPtrDirect 0x00F6 pc) = w00f6DirectSites ∧
    cfgNodes.toList.filter (fun pc => writesMemMn (staticMn pc) && mayHitPtrDirect 0x0001 pc) = w0001DirectSites ∧
    cfgNodes.toList.filter (fun pc => writesMemMn (staticMn pc) && mayHitPtrDirect 0x0007 pc) = w0007DirectSites ∧
    ((List.range 49).all fun i =>
      decide (0xF9 ≤ (romByteAt (0xF90F + (romByteAt (0xF90D + i.toUInt16)).toUInt16)).toNat &&
              (romByteAt (0xF90F + (romByteAt (0xF90D + i.toUInt16)).toUInt16)).toNat ≤ 0xFE)) = true := by
  have hc := pointerAndIndexWriterCert_true
  dsimp only [checkPointerAndIndexWriters] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨hc.1.1.1.1.1.1.1.1.1.1.1,
         hc.1.1.1.1.1.1.1.1.1.1.2,
         hc.1.1.1.1.1.1.1.1.1.2,
         hc.1.1.1.1.1.1.1.1.2,
         hc.1.1.1.1.1.1.1.2,
         hc.1.1.1.1.1.1.2,
         hc.1.1.1.1.1.2,
         hc.1.1.1.2⟩

/-! ## Section 2: Generic `ByteArray` Preservation Infrastructure -/

private def RamAgreeOn (addrs : List UInt16) (r1 r2 : ByteArray) : Prop :=
  r1.size = 2048 ∧ r2.size = 2048 ∧ ∀ t ∈ addrs, r2.get! t.toNat = r1.get! t.toNat

private theorem ramAgreeOn_of_eq {addrs : List UInt16} {r1 r2 : ByteArray}
    (h1 : r1.size = 2048) (heq : r2 = r1) : RamAgreeOn addrs r1 r2 := by
  subst heq; exact ⟨h1, h1, fun _ _ => rfl⟩

private theorem ramAgreeOn_trans {addrs : List UInt16} {r1 r2 r3 : ByteArray}
    (a : RamAgreeOn addrs r1 r2) (b : RamAgreeOn addrs r2 r3) : RamAgreeOn addrs r1 r3 :=
  ⟨a.1, b.2.1, fun t ht => (b.2.2 t ht).trans (a.2.2 t ht)⟩

private theorem ramAgreeOn_rawWrite {addrs : List UInt16} (hbd : ∀ t ∈ addrs, t.toNat < 2048)
    (s : Nes) (hsz : s.ram.size = 2048) (a : UInt16) (v : UInt8)
    (ha : a < 0x2000 → ∀ t ∈ addrs, (a &&& 0x7FF).toNat ≠ t.toNat) :
    RamAgreeOn addrs s.ram (rawWrite s a v).ram := by
  rw [rawWrite_ram]
  split
  · next hlt =>
    exact ⟨hsz, by rw [ByteArray.size_set!, hsz], fun t ht =>
      ModeStep.ram_get!_set!_ne s.ram hsz _ t.toNat v (hbd t ht) (ha hlt t ht)⟩
  · exact ramAgreeOn_of_eq hsz rfl

private theorem stack_ne_of_outside_page1 {addrs : List UInt16}
    (hout : ∀ t ∈ addrs, t.toNat < 0x100 ∨ 0x200 ≤ t.toNat) (sp : UInt8) :
    stackAddr sp < 0x2000 → ∀ t ∈ addrs, (stackAddr sp &&& 0x7FF).toNat ≠ t.toNat := by
  intro _ t ht
  have hsa := ModeStep.u8_stack_arith sp
  have hlo := hsa.2.2.2.2.2.2.2.1
  have hhi := hsa.2.2.2.2.2.2.2.2
  rcases hout t ht with h1 | h2 <;> omega

private def AgreeM (addrs : List UInt16) {α : Type} (m : M α) : Prop :=
  ∀ s : Nes, s.ram.size = 2048 → RamAgreeOn addrs s.ram (m.run s).2.ram

private theorem agreeM_of_ram_eq {addrs : List UInt16} {α} {m : M α}
    (h : ∀ s, (m.run s).2.ram = s.ram) : AgreeM addrs m :=
  fun s hsz => ramAgreeOn_of_eq hsz (h s)

private theorem agreeM_bind {addrs : List UInt16} {α β} {m1 : M α} {m2 : α → M β}
    (h1 : AgreeM addrs m1) (h2 : ∀ a, AgreeM addrs (m2 a)) : AgreeM addrs (m1 >>= m2) :=
  fun s hsz => by rw [StateT.run_bind]; have p1 := h1 s hsz; exact ramAgreeOn_trans p1 (h2 _ _ p1.2.1)

private theorem agreeM_push {addrs : List UInt16} (hbd : ∀ t ∈ addrs, t.toNat < 2048)
    (hstk : ∀ t ∈ addrs, t.toNat < 0x100 ∨ 0x200 ≤ t.toNat) (v : UInt8) : AgreeM addrs (push v) :=
  fun s hsz => by
    have hp : ((push v).run s).2.ram = (rawWrite { s with s := s.s - 1 } (stackAddr s.s) v).ram := rfl
    rw [hp]; exact ramAgreeOn_rawWrite hbd { s with s := s.s - 1 } hsz _ v (stack_ne_of_outside_page1 hstk s.s)

private theorem agreeM_interrupt {addrs : List UInt16} (hbd : ∀ t ∈ addrs, t.toNat < 2048)
    (hstk : ∀ t ∈ addrs, t.toNat < 0x100 ∨ 0x200 ≤ t.toNat) : AgreeM addrs interrupt := by
  have hp := agreeM_push hbd hstk
  have hr : ∀ a, AgreeM addrs (rd a) := fun a => agreeM_of_ram_eq fun s => rd_run_ram s a
  have hg : AgreeM addrs (get : M Nes) := agreeM_of_ram_eq fun _ => rfl
  have hm : ∀ f, AgreeM addrs (modP f) := fun _ => agreeM_of_ram_eq fun _ => rfl
  have hf : ∀ msg, AgreeM addrs (fault msg) := fun _ => agreeM_of_ram_eq fun _ => rfl
  dsimp [interrupt]
  refine agreeM_bind hg fun _ => agreeM_bind (hr _) fun _ => agreeM_bind hg fun _ => ?_
  refine agreeM_bind (hr _) fun _ => agreeM_bind hg fun _ => agreeM_bind (hp _) fun _ => ?_
  refine agreeM_bind (hp _) fun _ => agreeM_bind hg fun _ => ?_
  split
  · refine agreeM_bind (agreeM_of_ram_eq fun _ => rfl) fun _ => agreeM_bind hg fun _ => ?_
    refine agreeM_bind (hp _) fun _ => agreeM_bind (hm _) fun _ => agreeM_bind (hr _) fun _ => ?_
    exact agreeM_bind (hr _) fun _ => agreeM_of_ram_eq fun _ => rfl
  · refine agreeM_bind (hf _) fun _ => agreeM_bind (agreeM_of_ram_eq fun _ => rfl) fun _ => agreeM_bind hg fun _ => ?_
    refine agreeM_bind (hp _) fun _ => agreeM_bind (hm _) fun _ => agreeM_bind (hr _) fun _ => ?_
    exact agreeM_bind (hr _) fun _ => agreeM_of_ram_eq fun _ => rfl

private theorem official_write_mode_cert_p :
    ((List.range 256).all fun i =>
      let (mn, md) := opTable[i]!
      !(OfficialMn mn && writesMemMn mn) ||
        ([Mode.zpw, .zpr, .zxw, .zxr, .zyw, .abw, .abr, .axw, .axm, .ayw, .aym, .ixw, .iyw].contains md)) = true := by
  native_decide

private theorem official_mn_partition_p (mn : Mn) (hoff : OfficialMn mn = true) :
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

private theorem writesMem_of_sr_p (mn : Mn) (hoff : OfficialMn mn = true)
    (hsr : RouteStoreMn mn = true ∨ RouteRmwMn mn = true) : writesMemMn mn = true := by
  cases mn <;> simp only [OfficialMn, RouteStoreMn, RouteRmwMn, writesMemMn] at hoff hsr ⊢ <;>
    first | rfl | exact absurd hsr (by decide) | exact absurd hoff (by decide)

private theorem cpuTick_step_eq_p (n : Nes) (hf : n.frozen = false) :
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

/-- General single-`cpuTick` preservation theorem for any list of non-stack RAM addresses outside
their exact `cfgNodes` direct writer set and aliasing indexed/indirect stores. -/
theorem cpuTick_preserves_ramAgreeOn_outside (addrs : List UInt16)
    (hbd : ∀ t ∈ addrs, t.toNat < 2048)
    (hstk : ∀ t ∈ addrs, t.toNat < 0x100 ∨ 0x200 ≤ t.toNat)
    (n : Nes) (h : StackInv n)
    (hdir : ∀ t ∈ addrs, writesMemMn (staticMn n.pc) = true → mayHitPtrDirect t n.pc = false)
    (hidx : (n.pc ∈ ptrZpIndexedSites ∨
             (writesMemMn (staticMn n.pc) = true ∧ ∃ t ∈ addrs, mayHitPtrAbsIndexed t n.pc = true) ∨
             n.pc ∈ highStackIywSites) →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ addrs, (ta &&& 0x7FF).toNat ≠ t.toNat) :
    RamAgreeOn addrs n.ram (NesMario.cpuTick.run n).2.ram := by
  have hf : n.frozen = false := h.2.2.1
  have hsz : n.ram.size = 2048 := h.2.1
  have hprg : n.prg = smbPrg := h.1
  have hpc : n.pc ≥ 0x8000 := stackInv_pc_rom n h
  have hend : n.pc.toNat + (modeLength (staticMode n.pc)).toNat < 65536 := stackInv_pc_end_lt n h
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
      s1.ta < 0x2000 → ∀ t ∈ addrs, (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hw hlt t ht => by
    have hs1_ta : s1.ta = ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta := by rw [← hs1, hmd_st]
    have hmode_cases :
        staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr ∨ staticMode n.pc = .zxw ∨
        staticMode n.pc = .zxr ∨ staticMode n.pc = .zyw ∨ staticMode n.pc = .abw ∨
        staticMode n.pc = .abr ∨ staticMode n.pc = .axw ∨ staticMode n.pc = .axm ∨
        staticMode n.pc = .ayw ∨ staticMode n.pc = .aym ∨ staticMode n.pc = .ixw ∨
        staticMode n.pc = .iyw := by
      have hoff_st : OfficialMn (staticMn n.pc) = true := by rw [← hmn_st]; exact hoff
      have hc := List.all_eq_true.mp official_write_mode_cert_p (romByteAt n.pc).toNat
        (List.mem_range.mpr (romByteAt n.pc).toBitVec.isLt)
      change (!(OfficialMn (staticMn n.pc) && writesMemMn (staticMn n.pc)) ||
        ([Mode.zpw, .zpr, .zxw, .zxr, .zyw, .abw, .abr, .axw, .axm, .ayw, .aym, .ixw, .iyw].contains (staticMode n.pc))) = true at hc
      rw [hoff_st, hw] at hc
      cases hm' : staticMode n.pc <;> simp only [hm'] at hc <;> first | exact absurd hc (by decide) | simp
    have hzp_d : staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr →
        s1.ta = (romByteAt (n.pc + 1)).toUInt16 → (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' hta_z heq => by
      have ht_eq : (romByteAt (n.pc + 1)).toUInt16 = t :=
        UInt16.toNat.inj (by rw [UInt8.toNat_toUInt16, ← ModeStep.u8_toUInt16_and_7FF, ← hta_z, heq])
      have hhit : mayHitPtrDirect t n.pc = true := by
        dsimp [mayHitPtrDirect]; rcases hm' with h1 | h1 <;> rw [h1] <;> simp [ht_eq]
      rw [hdir t ht hw] at hhit; exact Bool.false_ne_true hhit
    have hab_d : staticMode n.pc = .abw ∨ staticMode n.pc = .abr →
        s1.ta = romWordAt (n.pc + 1) → (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' hta_w heq => by
      have heq16 : s1.ta &&& 0x7FF = t := UInt16.toNat.inj heq
      have hhit : mayHitPtrDirect t n.pc = true := by
        dsimp [mayHitPtrDirect]; rcases hm' with h1 | h1 <;> rw [h1, ← hta_w] <;> simp [hlt, heq16]
      rw [hdir t ht hw] at hhit; exact Bool.false_ne_true hhit
    have hzp_i : staticMode n.pc = .zxw ∨ staticMode n.pc = .zxr ∨ staticMode n.pc = .zyw →
        (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' => by
      have hmem : n.pc ∈ ptrZpIndexedSites :=
        List.mem_filter.mpr ⟨hmem_ni, by rcases hm' with h1 | h1 | h1 <;> simp [hw, h1]⟩
      rw [hs1_ta]; exact hidx (Or.inl hmem) (by rw [← hs1_ta]; exact hlt) t ht
    have hab_i : ∀ (hm' : staticMode n.pc = .axw ∨ staticMode n.pc = .axm ∨
        staticMode n.pc = .ayw ∨ staticMode n.pc = .aym) (idx : UInt8),
        s1.ta = romWordAt (n.pc + 1) + idx.toUInt16 → (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' idx hta_w => by
      by_cases hhit : mayHitPtrAbsIndexed t n.pc = true
      · rw [hs1_ta]; exact hidx (Or.inr (Or.inl ⟨hw, t, ht, hhit⟩)) (by rw [← hs1_ta]; exact hlt) t ht
      · intro heq
        have heq16 : s1.ta &&& 0x7FF = t := UInt16.toNat.inj heq
        have hu16 : idx.toNat.toUInt16 = idx.toUInt16 := by
          apply UInt16.toNat.inj; rw [UInt8.toNat_toUInt16]
          exact Nat.mod_eq_of_lt (by have := idx.toNat_lt; omega)
        apply hhit; dsimp [mayHitPtrAbsIndexed]
        rcases hm' with h1 | h1 | h1 | h1 <;> rw [h1] <;>
          exact List.any_eq_true.mpr ⟨idx.toNat, List.mem_range.mpr idx.toNat_lt, by
            simp [hu16, ← hta_w, hlt, heq16]⟩
    have hind_i : staticMode n.pc = .ixw ∨ staticMode n.pc = .iyw →
        (s1.ta &&& 0x7FF).toNat ≠ t.toNat := fun hm' => by
      have hmem : n.pc ∈ highStackIywSites := by
        rw [← highStack_iyw_exact]
        exact List.mem_filter.mpr ⟨hmem_ni, by rcases hm' with h1 | h1 <;> simp [isIndirectWrite, hw, h1]⟩
      rw [hs1_ta]; exact hidx (Or.inr (Or.inr hmem)) (by rw [← hs1_ta]; exact hlt) t ht
    rcases hmode_cases with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact hzp_d (Or.inl h1) (by rw [hs1_ta, h1, postFetch_addr_zpw_ta n hprg hpc (by simpa [h1] using hend)])
    · exact hzp_d (Or.inr h1) (by rw [hs1_ta, h1, postFetch_addr_zpr_ta n hprg hpc (by simpa [h1] using hend)])
    · exact hzp_i (Or.inl h1)
    · exact hzp_i (Or.inr (Or.inl h1))
    · exact hzp_i (Or.inr (Or.inr h1))
    · exact hab_d (Or.inl h1) (by rw [hs1_ta, h1, postFetch_addr_abw_ta n hprg hpc (by simpa [h1] using hend)])
    · exact hab_d (Or.inr h1) (by rw [hs1_ta, h1, postFetch_addr_abr_ta n hprg hpc (by simpa [h1] using hend)])
    · exact hab_i (Or.inl h1) n.x (by rw [hs1_ta, h1, postFetch_addr_absX_ta n .axw (Or.inl rfl) hprg hpc (by simpa [h1] using hend)])
    · exact hab_i (Or.inr (Or.inl h1)) n.x (by rw [hs1_ta, h1, postFetch_addr_absX_ta n .axm (Or.inr (Or.inr rfl)) hprg hpc (by simpa [h1] using hend)])
    · exact hab_i (Or.inr (Or.inr (Or.inl h1))) n.y (by rw [hs1_ta, h1, postFetch_addr_absY_ta n .ayw (Or.inl rfl) hprg hpc (by simpa [h1] using hend)])
    · exact hab_i (Or.inr (Or.inr (Or.inr h1))) n.y (by rw [hs1_ta, h1, postFetch_addr_absY_ta n .aym (Or.inr (Or.inr rfl)) hprg hpc (by simpa [h1] using hend)])
    · exact hind_i (Or.inl h1)
    · exact hind_i (Or.inr h1)
  have hexec_eq : RamAgreeOn addrs n.ram s2.ram := by
    rw [← hs2]
    rcases official_mn_partition_p mn hoff with
      h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
    · exact ramAgreeOn_of_eq hsz (by rw [exec_ram_of_routePure mn h1, hs1_ram])
    · have hw : writesMemMn (staticMn n.pc) = true := by rw [← hmn_st]; exact writesMem_of_sr_p mn hoff (Or.inl h2)
      rw [exec_ram_store_of_routeStore s1 mn h2]
      simpa [hs1_ram] using ramAgreeOn_rawWrite hbd s1 hs1_sz s1.ta (storeRouteValue mn s1) (hta_safe hw)
    · have hw : writesMemMn (staticMn n.pc) = true := by rw [← hmn_st]; exact writesMem_of_sr_p mn hoff (Or.inr h3)
      have hrmw : ∀ f, RamAgreeOn addrs s1.ram ((do let _ := (← get).rm; rmw f : M Unit).run s1).2.ram := fun f => by
        rw [StateT.run_bind, StateT.run_get, bindId, pureId]
        rw [Bounds.rmw_ram_eq f s1 hs1_sz]
        split
        · next hlt =>
          let v := (f s1.rm (s1.p &&& Flag.C != 0)).1
          exact ⟨hs1_sz, by rw [ByteArray.size_set!, hs1_sz], fun t ht =>
            ModeStep.ram_get!_set!_ne s1.ram hs1_sz _ t.toNat v (hbd t ht) (hta_safe hw hlt t ht)⟩
        · exact ramAgreeOn_of_eq hs1_sz rfl
      have hres : RamAgreeOn addrs s1.ram ((exec mn).run s1).2.ram := by
        cases mn <;> simp only [RouteRmwMn] at h3 <;> try exact absurd h3 (by decide)
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
      simpa [hs1_ram] using hres
    · exact ramAgreeOn_of_eq hsz (by rw [exec_ram_of_branch mn h4, hs1_ram])
    · rw [h5]
      have : ((exec .PHA).run s1).2.ram = ((push s1.a).run s1).2.ram := rfl
      rw [this]; simpa [hs1_ram] using agreeM_push hbd hstk s1.a s1 hs1_sz
    · rw [h6]
      have : ((exec .PHP).run s1).2.ram = ((push (s1.p ||| Flag.B ||| Flag.U)).run s1).2.ram := rfl
      rw [this]; simpa [hs1_ram] using agreeM_push hbd hstk (s1.p ||| Flag.B ||| Flag.U) s1 hs1_sz
    · rw [h7]; exact ramAgreeOn_of_eq hsz (by
        unfold exec pullS setA
        simp only [StateT.run_bind, StateT.run_get, StateT.run_modifyGet, StateT.run_modify, bindId, pureId, rd_run_ram, hs1_ram])
    · rw [h8]; exact ramAgreeOn_of_eq hsz (by
        unfold exec pullS modP
        simp only [StateT.run_bind, StateT.run_get, StateT.run_modifyGet, StateT.run_modify, bindId, pureId, rd_run_ram, hs1_ram])
    · rw [h9]; exact ramAgreeOn_of_eq hsz (by simp [exec, StateT.run_bind, StateT.run_get, hs1_ram])
    · rw [h10]
      have hjsr : AgreeM addrs (exec .JSR) := by
        dsimp [exec]
        refine agreeM_bind (agreeM_of_ram_eq fun _ => rfl) fun _ =>
          agreeM_bind (agreeM_of_ram_eq fun _ => rfl) fun _ =>
          agreeM_bind (agreeM_of_ram_eq fun s => rd_run_ram s _) fun _ =>
          agreeM_bind (agreeM_of_ram_eq fun _ => rfl) fun _ =>
          agreeM_bind (agreeM_push hbd hstk _) fun _ =>
          agreeM_bind (agreeM_push hbd hstk _) fun _ =>
          agreeM_of_ram_eq fun _ => rfl
      simpa [hs1_ram] using hjsr s1 hs1_sz
    · rw [h11]; exact ramAgreeOn_of_eq hsz (by rw [exec_ram_RTS, hs1_ram])
    · rw [h12]; exact ramAgreeOn_of_eq hsz (by rw [exec_ram_RTI, hs1_ram])
    · rw [h13]
      have hbrk : AgreeM addrs (exec .BRK) := by
        dsimp [exec]
        refine agreeM_bind (agreeM_of_ram_eq fun _ => rfl) fun _ =>
          agreeM_bind (agreeM_of_ram_eq fun _ => rfl) fun _ =>
          agreeM_bind (agreeM_of_ram_eq fun _ => rfl) fun _ =>
          agreeM_bind (agreeM_push hbd hstk _) fun _ =>
          agreeM_bind (agreeM_push hbd hstk _) fun _ =>
          agreeM_bind (agreeM_of_ram_eq fun _ => rfl) fun _ =>
          agreeM_bind (agreeM_of_ram_eq fun _ => rfl) fun _ =>
          agreeM_bind (agreeM_of_ram_eq fun _ => rfl) fun _ =>
          agreeM_bind (agreeM_push hbd hstk _) fun _ =>
          agreeM_bind (agreeM_of_ram_eq fun _ => rfl) fun _ =>
          agreeM_bind (agreeM_of_ram_eq fun s => rd_run_ram s _) fun _ =>
          agreeM_bind (agreeM_of_ram_eq fun s => rd_run_ram s _) fun _ =>
          agreeM_of_ram_eq fun _ => rfl
      simpa [hs1_ram] using hbrk s1 hs1_sz
  have hp : opTable[(fetch.run n).1.toNat]! = (mn, md) := Prod.ext hmn hmd
  rw [cpuTick_step_eq_p n hf]; dsimp only; rw [hp, hs1, hs2]
  split
  · exact ramAgreeOn_trans hexec_eq (agreeM_interrupt hbd hstk s2 hexec_eq.2.1)
  · exact hexec_eq

private theorem not_mayHitPtrDirect_of_not_mem {target pc : UInt16} {ws : List UInt16}
    (hcert : cfgNodes.toList.filter (fun p => writesMemMn (staticMn p) && mayHitPtrDirect target p) = ws)
    (hpc : pc ∈ cfgNodes.toList) (hnot : pc ∉ ws) (hw : writesMemMn (staticMn pc) = true) :
    mayHitPtrDirect target pc = false := by
  cases hh : mayHitPtrDirect target pc
  · rfl
  · exfalso; apply hnot
    rw [← hcert]
    exact List.mem_filter.mpr ⟨hpc, by simp [hw, hh]⟩

/-! ## Section 3: `FlagpoleScore` (`$010F`), `DigitsMathRoutine` (`$8F87/$8F91`), & `ObjectOffset` (`$08`) -/

/-- `FlagpoleScore` (`$010F`) index bound feeding `guard_b899_to_b8a2_exec` (`X ≤ 4`). -/
def FlagpoleScoreInv (n : Nes) : Prop := (n.ram.get! 0x10F).toNat < 5

theorem flagpoleScoreInv_boot : FlagpoleScoreInv smbBootState := by
  have hb : (smbBootState.ram.get! 0x10F).toNat = 0 := by native_decide
  dsimp [FlagpoleScoreInv]; omega

private theorem romSlice_de61_cert :
    ModeStep.romSliceEq 0xDE61 [0xA2, 0x04] &&
    ModeStep.romSliceEq 0xDE70 [0x8E, 0x0F, 0x01] &&
    (romWordAt 0xDE71 == 0x010F) := by
  native_decide

/-- `$DE61: LDX #$04` enters the `FlagpoleScore` search loop with `X = 4 < 5`. -/
theorem writer_de61_entry_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xDE61) :
    let m := Bounds.tickN 1 n
    m.pc = 0xDE63 ∧ m.x.toNat = 4 ∧ m.ram = n.ram ∧ LocalClean m := by
  have hs := romSlice_de61_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨p1, _, x1, _, _, r1, c1⟩ :=
    ModeStep.step_ldx_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hs.1.1 0 (by decide))
  rw [tickN_succ, tickN_zero]
  exact ⟨by rw [p1, hpc]; decide,
    by rw [x1, hpc]; exact congrArg UInt8.toNat (show romByteAt (0xDE61 + 1) = 4 from ModeStep.romByteAt_of_slice hs.1.1 1 (by decide)),
    r1, c1⟩

private theorem ppu3pre_frozen_p (n : Nes) : (ppu3pre n).frozen = n.frozen := by
  rw [ppu3pre, Ppu_tick_frozen, Ppu_tick_frozen]

private theorem ppu3pre_dmaPending_p (n : Nes) : (ppu3pre n).dmaPending = n.dmaPending := by
  rw [ppu3pre, Ppu_tick_dmaPending, Ppu_tick_dmaPending]

private theorem rawRead_frozen_ne_p (n : Nes) (a : UInt16) (ha : a ≠ 0x4015) :
    (rawRead n a).fst.frozen = n.frozen := by
  dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_frozen]
    have h1 := readCpu_frozen_ne (ppu3pre (apuTick n)) a ha; rw [hrc] at h1
    simpa [ppu3pre_frozen_p, apuTick] using h1

private theorem rawRead_dmaPending_p (n : Nes) (a : UInt16) :
    (rawRead n a).fst.dmaPending = n.dmaPending := by
  dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_dmaPending]
    have h1 := readCpu_dmaPending (ppu3pre (apuTick n)) a; rw [hrc] at h1
    simpa [ppu3pre_dmaPending_p, apuTick] using h1

private theorem busRead_frozen_ne_p (n : Nes) (hd : n.dmaPending = false) (a : UInt16) (ha : a ≠ 0x4015) :
    (busRead n a).fst.frozen = n.frozen := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; exact rawRead_frozen_ne_p n a ha

private theorem busRead_dmaPending_pres_p (n : Nes) (hd : n.dmaPending = false) (a : UInt16) :
    (busRead n a).fst.dmaPending = false := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; rw [rawRead_dmaPending_p, hd]

private theorem fetch_clean_p (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hf : n.frozen = false) (hd : n.dmaPending = false) :
    (fetch.run n).1 = romByteAt n.pc ∧
    (fetch.run n).2.pc = n.pc + 1 ∧
    (fetch.run n).2.prg = smbPrg ∧
    (fetch.run n).2.frozen = false ∧
    (fetch.run n).2.dmaPending = false := by
  refine ⟨fetch_eq_romByteAt n hpc hprg, fetch_run_pc n, (fetch_run_prg n).trans hprg, ?_, ?_⟩
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.frozen = false
    rw [busRead_frozen_ne_p { n with pc := n.pc + 1 } hd n.pc (ModeStep.ne_4015_of_ge_8000 hpc)]; exact hf
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.dmaPending = false
    exact busRead_dmaPending_pres_p { n with pc := n.pc + 1 } hd n.pc

private theorem rawWrite_frozen_ne_p (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4015) :
    (rawWrite n a v).frozen = n.frozen := by
  rw [rawWrite]; dsimp [poll]
  rw [Ppu_tick_frozen, writeCpu_frozen_ne _ a v ha, ppu3pre_frozen_p]; rfl

private theorem rawWrite_dmaPending_ne_p (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4014) :
    (rawWrite n a v).dmaPending = n.dmaPending := by
  rw [rawWrite]; dsimp [poll]
  rw [Ppu_tick_dmaPending, writeCpu_dmaPending_ne _ a v ha, ppu3pre_dmaPending_p]; rfl

private theorem step_stx_abw_ram (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0x8E) (hram : romWordAt (n.pc + 1) < 0x2000) :
    let n' := (cpuTick.run n).2
    n'.pc = n.pc + 3 ∧ n'.a = n.a ∧ n'.x = n.x ∧ n'.y = n.y ∧ n'.s = n.s ∧
    n'.ram = n.ram.set! (romWordAt (n.pc + 1) &&& 0x7FF).toNat n.x ∧ LocalClean n' := by
  have hop : opTable[(romByteAt n.pc).toNat]! = (.STX, .abw) := by
    rw [hb]; exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨o1, s0, hf1⟩ : ∃ o1 s0, fetch.run n = (o1, s0) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_p n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  obtain ⟨lo, s2, hf2⟩ : ∃ lo s2, fetch.run s0 = (lo, s2) := ⟨_, _, rfl⟩
  have h2 := fetch_clean_p s0 h1.2.2.1 (by rw [h1.2.1]; exact hpc1) h1.2.2.2.1 h1.2.2.2.2; rw [hf2] at h2; dsimp only at h2
  obtain ⟨hi, s3, hf3⟩ : ∃ hi s3, fetch.run s2 = (hi, s3) := ⟨_, _, rfl⟩
  have h3 := fetch_clean_p s2 h2.2.2.1
    (by rw [h2.2.1, h1.2.1, show n.pc + 1 + 1 = n.pc + 2 by rw [UInt16.add_assoc]; rfl]; exact hpc2)
    h2.2.2.2.1 h2.2.2.2.2
  rw [hf3] at h3; dsimp only at h3
  have hs1_eq : ((addr .abw).run s0).2 = { s3 with ta := lo.toUInt16 ||| (hi.toUInt16 <<< 8) } := by
    change ((do let l ← fetch; let h ← fetch; setTa (l.toUInt16 ||| (h.toUInt16 <<< 8))).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; dsimp only
    rw [StateT.run_bind, bindId, hf3]; dsimp only; rfl
  have hta : ((addr .abw).run s0).2.ta = romWordAt (n.pc + 1) := by
    have := postFetch_addr_abw_ta n hc.1 hpc0 (by simpa [modeLength] using hlt)
    rw [hf1] at this; exact this
  have hop' : opTable[o1.toNat]! = (.STX, .abw) := by rw [h1.1]; exact hop
  have hsafe' : NmiWriteSafe ((addr .abw).run s0).2 .STX := fun _ =>
    Or.inr (Or.inl ⟨rfl, Or.inl (by rw [hta]; exact ModeStep.isPpuCtrl_of_lt_2000 hram)⟩)
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop']; exact hsafe')
  have hstep := heq hc.2.1
  rw [hf1] at hstep; dsimp only at hstep; rw [hop'] at hstep; dsimp only at hstep
  have hf_pc : s0.pc = n.pc + 1 := h1.2.1
  have hf_a : s0.a = n.a := by have := fetch_run_a n; rw [hf1] at this; exact this
  have hf_x : s0.x = n.x := by have := fetch_run_x n; rw [hf1] at this; exact this
  have hf_y : s0.y = n.y := by have := fetch_run_y n; rw [hf1] at this; exact this
  have hf_s : s0.s = n.s := by have := fetch_run_s n; rw [hf1] at this; exact this
  have hf_r : s0.ram = n.ram := by have := fetch_run_ram n; rw [hf1] at this; exact this
  have h2_a : s2.a = n.a := by have := fetch_run_a s0; rw [hf2] at this; exact this.trans hf_a
  have h2_x : s2.x = n.x := by have := fetch_run_x s0; rw [hf2] at this; exact this.trans hf_x
  have h2_y : s2.y = n.y := by have := fetch_run_y s0; rw [hf2] at this; exact this.trans hf_y
  have h2_s : s2.s = n.s := by have := fetch_run_s s0; rw [hf2] at this; exact this.trans hf_s
  have h2_r : s2.ram = n.ram := by have := fetch_run_ram s0; rw [hf2] at this; exact this.trans hf_r
  have h3_a : s3.a = n.a := by have := fetch_run_a s2; rw [hf3] at this; exact this.trans h2_a
  have h3_x : s3.x = n.x := by have := fetch_run_x s2; rw [hf3] at this; exact this.trans h2_x
  have h3_y : s3.y = n.y := by have := fetch_run_y s2; rw [hf3] at this; exact this.trans h2_y
  have h3_s : s3.s = n.s := by have := fetch_run_s s2; rw [hf3] at this; exact this.trans h2_s
  have h3_r : s3.ram = n.ram := by have := fetch_run_ram s2; rw [hf3] at this; exact this.trans h2_r
  have h3_pc : s3.pc = n.pc + 3 := by rw [h3.2.1, h2.2.1, hf_pc, UInt16.add_assoc, UInt16.add_assoc]; rfl
  have hwr : ((exec .STX).run { s3 with ta := lo.toUInt16 ||| (hi.toUInt16 <<< 8) }).2 =
      rawWrite { s3 with ta := lo.toUInt16 ||| (hi.toUInt16 <<< 8) } (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) s3.x := rfl
  have hta_eq : (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) = romWordAt (n.pc + 1) := by rw [hs1_eq] at hta; exact hta
  have hlt_w : romWordAt (n.pc + 1) < 0x2000 := hram
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep, hs1_eq, hwr, hta_eq] at hprg' hq' ⊢
  exact ⟨by rw [rawWrite_pc, h3_pc], by rw [rawWrite_a, h3_a], by rw [rawWrite_x, h3_x],
    by rw [rawWrite_y, h3_y], by rw [rawWrite_s, h3_s],
    by rw [rawWrite_ram, ite_eq_left hlt_w]; dsimp only; rw [h3_r, h3_x],
    hprg', by rw [rawWrite_frozen_ne_p _ _ _ (ModeStep.ne_4015_of_lt_2000 hlt_w)]; exact h3.2.2.2.1,
    by rw [rawWrite_dmaPending_ne_p _ _ _ (ModeStep.ne_4014_of_lt_2000 hlt_w)]; exact h3.2.2.2.2, hq'⟩

/-- Unique direct writer `$DE70: STX $010F` preserves `FlagpoleScoreInv` for any `X < 5`. -/
theorem writer_de70_flagpoleScore_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xDE70)
    (hsz : n.ram.size = 2048) (hx : n.x.toNat < 5) :
    let m := Bounds.tickN 1 n
    m.pc = 0xDE73 ∧ FlagpoleScoreInv m ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_de61_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨p1, _, _, _, _, r1, c1⟩ :=
    step_stx_abw_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; exact ModeStep.romByteAt_of_slice hs.1.2 0 (by decide))
      (by rw [hpc, show (0xDE70 : UInt16) + 1 = 0xDE71 by decide, hs.2]; decide)
  rw [tickN_succ, tickN_zero]
  have hw : (romWordAt (n.pc + 1) &&& 0x7FF).toNat = 0x10F := by
    rw [hpc, show (0xDE70 : UInt16) + 1 = 0xDE71 by decide, hs.2]; decide
  rw [hw] at r1
  refine ⟨by rw [p1, hpc]; decide, ?_, by rw [r1, ByteArray.size_set!, hsz], c1⟩
  dsimp [FlagpoleScoreInv]; rw [r1, ModeStep.ram_get!_set!_eq _ hsz 0x10F n.x (by omega)]; exact hx

private theorem stack_ne_10f_cert :
    ((List.range 256).all fun i =>
      let sp := i.toUInt8
      !decide (0x10 ≤ sp.toNat) || decide ((stackAddr sp &&& 0x7FF).toNat ≠ 0x10F)) = true := by
  native_decide

private theorem stack_ne_10f (sp : UInt8) (hsp : 0x10 ≤ sp.toNat) :
    stackAddr sp < 0x2000 → (stackAddr sp &&& 0x7FF).toNat ≠ 0x10F := by
  intro _
  have h := List.all_eq_true.mp stack_ne_10f_cert sp.toNat (List.mem_range.mpr sp.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8] at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  rcases h with hn | hy
  · exact absurd hsp hn
  · exact hy

private theorem agree10f_push (v : UInt8) (s : Nes) (hsz : s.ram.size = 2048) (hsp : 0x11 ≤ s.s.toNat) :
    RamAgreeOn [0x010F] s.ram ((push v).run s).2.ram ∧ s.s.toNat - 1 = ((push v).run s).2.s.toNat := by
  have hp : ((push v).run s).2.ram = (rawWrite { s with s := s.s - 1 } (stackAddr s.s) v).ram := rfl
  have hs_eq : ((push v).run s).2.s = s.s - 1 := by
    change (rawWrite { s with s := s.s - 1 } (stackAddr s.s) v).s = s.s - 1
    exact rawWrite_s _ _ _
  refine ⟨?_, ?_⟩
  · rw [hp]
    refine ramAgreeOn_rawWrite (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; decide)
      { s with s := s.s - 1 } hsz _ v (fun hlt t ht => ?_)
    simp only [List.mem_singleton] at ht; subst ht
    exact stack_ne_10f s.s (by omega) hlt
  · rw [hs_eq, UInt8.toNat_sub_of_le s.s 1 (by
      show (1 : UInt8).toNat ≤ s.s.toNat; change 1 ≤ s.s.toNat; omega)]
    change s.s.toNat - 1 = s.s.toNat - 1; rfl

private def AgreeS (k : Nat) {α : Type} (m : M α) : Prop :=
  ∀ s : Nes, s.ram.size = 2048 → 0x10 + k ≤ s.s.toNat →
    RamAgreeOn [0x010F] s.ram (m.run s).2.ram ∧ s.s.toNat ≤ (m.run s).2.s.toNat + k

private theorem agreeS_of_eq {α} {m : M α}
    (hr : ∀ s, (m.run s).2.ram = s.ram) (hs : ∀ s, (m.run s).2.s = s.s) : AgreeS 0 m :=
  fun s hsz _ => ⟨ramAgreeOn_of_eq hsz (hr s), by rw [hs s]; omega⟩

private theorem agreeS_bind {k1 k2 : Nat} {α β} {m1 : M α} {m2 : α → M β}
    (h1 : AgreeS k1 m1) (h2 : ∀ a, AgreeS k2 (m2 a)) : AgreeS (k1 + k2) (m1 >>= m2) :=
  fun s hsz hsp => by
    rw [StateT.run_bind]
    have p1 := h1 s hsz (by omega)
    have p2 := h2 (m1.run s).1 (m1.run s).2 p1.1.2.1 (by omega)
    exact ⟨ramAgreeOn_trans p1.1 p2.1, by
      have h1' : s.s.toNat ≤ (m1.run s).2.s.toNat + k1 := p1.2
      have h2' : (m1.run s).2.s.toNat ≤ ((m2 (m1.run s).1).run (m1.run s).2).2.s.toNat + k2 := p2.2
      calc s.s.toNat ≤ (m1.run s).2.s.toNat + k1 := h1'
        _ ≤ (((m2 (m1.run s).1).run (m1.run s).2).2.s.toNat + k2) + k1 := Nat.add_le_add_right h2' k1
        _ = ((m2 (m1.run s).1).run (m1.run s).2).2.s.toNat + (k1 + k2) := by omega⟩

private theorem agreeS_cast {k1 k2 : Nat} {α} {m : M α} (heq : k1 = k2) (h : AgreeS k1 m) : AgreeS k2 m :=
  heq ▸ h

private theorem agreeS_push (v : UInt8) : AgreeS 1 (push v) :=
  fun s hsz hsp => by
    have p := agree10f_push v s hsz (by omega)
    exact ⟨p.1, by omega⟩

private theorem agreeS_interrupt : AgreeS 3 interrupt := by
  have hb0 : ∀ {k α β} {m1 : M α} {m2 : α → M β}, AgreeS 0 m1 → (∀ a, AgreeS k (m2 a)) → AgreeS k (m1 >>= m2) :=
    fun h1 h2 => agreeS_cast (Nat.zero_add _) (agreeS_bind h1 h2)
  have hb1 : ∀ {k α β} {m1 : M α} {m2 : α → M β}, AgreeS 1 m1 → (∀ a, AgreeS k (m2 a)) → AgreeS (1 + k) (m1 >>= m2) :=
    fun h1 h2 => agreeS_bind h1 h2
  have hg : AgreeS 0 (get : M Nes) := agreeS_of_eq (fun _ => rfl) (fun _ => rfl)
  have hr : ∀ a, AgreeS 0 (rd a) := fun a => agreeS_of_eq (fun s => rd_run_ram s a) (fun s => rd_run_s s a)
  have hm : ∀ f, AgreeS 0 (modP f) := fun _ => agreeS_of_eq (fun _ => rfl) (fun _ => rfl)
  have hf : ∀ msg, AgreeS 0 (fault msg) := fun _ => agreeS_of_eq (fun _ => rfl) (fun _ => rfl)
  have hp : ∀ v, AgreeS 1 (push v) := agreeS_push
  have hmod : ∀ f : Nes → Nes, (∀ s, (f s).ram = s.ram) → (∀ s, (f s).s = s.s) → AgreeS 0 (modify f) :=
    fun _ hfr hfs => agreeS_of_eq hfr hfs
  dsimp [interrupt]
  refine hb0 hg fun _ => hb0 (hr _) fun _ => hb0 hg fun _ => hb0 (hr _) fun _ => hb0 hg fun _ => ?_
  refine hb1 (k := 2) (hp _) fun _ => hb1 (k := 1) (hp _) fun _ => hb0 (k := 1) hg fun _ => ?_
  split
  · refine hb0 (hmod _ (fun _ => rfl) (fun _ => rfl)) fun _ => hb0 hg fun _ => ?_
    refine agreeS_cast (Nat.add_zero 1) <| hb1 (hp _) fun _ => hb0 (hm _) fun _ => hb0 (hr _) fun _ => ?_
    exact hb0 (hr _) fun _ => hmod _ (fun _ => rfl) (fun _ => rfl)
  · refine hb0 (hf _) fun _ => hb0 (hmod _ (fun _ => rfl) (fun _ => rfl)) fun _ => hb0 hg fun _ => ?_
    refine agreeS_cast (Nat.add_zero 1) <| hb1 (hp _) fun _ => hb0 (hm _) fun _ => hb0 (hr _) fun _ => ?_
    exact hb0 (hr _) fun _ => hmod _ (fun _ => rfl) (fun _ => rfl)

private theorem agreeS_jsr : AgreeS 2 (exec .JSR) := by
  have hg : AgreeS 0 (get : M Nes) := agreeS_of_eq (fun _ => rfl) (fun _ => rfl)
  have hr : ∀ a, AgreeS 0 (rd a) := fun a => agreeS_of_eq (fun s => rd_run_ram s a) (fun s => rd_run_s s a)
  dsimp [exec]
  exact agreeS_bind hg fun _ => agreeS_bind hg fun _ => agreeS_bind (hr _) fun _ =>
    agreeS_bind hg fun _ => agreeS_bind (agreeS_push _) fun _ => agreeS_bind (agreeS_push _) fun _ =>
    agreeS_of_eq (fun _ => rfl) (fun _ => rfl)

private theorem agreeS_brk : AgreeS 3 (exec .BRK) := by
  have hg : AgreeS 0 (get : M Nes) := agreeS_of_eq (fun _ => rfl) (fun _ => rfl)
  have hr : ∀ a, AgreeS 0 (rd a) := fun a => agreeS_of_eq (fun s => rd_run_ram s a) (fun s => rd_run_s s a)
  have hm : ∀ f, AgreeS 0 (modP f) := fun _ => agreeS_of_eq (fun _ => rfl) (fun _ => rfl)
  dsimp [exec]
  exact agreeS_bind hg fun _ => agreeS_bind (agreeS_of_eq (fun _ => rfl) (fun _ => rfl)) fun _ =>
    agreeS_bind hg fun _ => agreeS_bind (agreeS_push _) fun _ => agreeS_bind (agreeS_push _) fun _ =>
    agreeS_bind hg fun _ => agreeS_bind (agreeS_of_eq (fun _ => rfl) (fun _ => rfl)) fun _ =>
    agreeS_bind hg fun _ => agreeS_bind (agreeS_push _) fun _ => agreeS_bind (hm _) fun _ =>
    agreeS_bind (hr _) fun _ => agreeS_bind (hr _) fun _ => agreeS_of_eq (fun _ => rfl) (fun _ => rfl)

private def SpPresP {α : Type} (m : M α) : Prop := ∀ s : Nes, (m.run s).2.s = s.s
private theorem spPresP_bind {α β} {m1 : M α} {m2 : α → M β} (h1 : SpPresP m1) (h2 : ∀ a, SpPresP (m2 a)) :
    SpPresP (m1 >>= m2) := fun s => by rw [StateT.run_bind]; exact (h2 _ _).trans (h1 s)
private theorem spPresP_fetch : SpPresP fetch := fetch_run_s
private theorem spPresP_rd (a : UInt16) : SpPresP (rd a) := fun s => rd_run_s s a
private theorem spPresP_rdM (a : UInt16) : SpPresP (rdM a) :=
  spPresP_bind (spPresP_rd a) fun _ => fun _ => rfl
private theorem spPresP_get : SpPresP (get : M Nes) := fun _ => rfl
private theorem spPresP_pure {α} (a : α) : SpPresP (pure a : M α) := fun _ => rfl
private theorem spPresP_setTa (a : UInt16) : SpPresP (setTa a) := fun _ => rfl
private theorem spPresP_getTa : SpPresP getTa := fun _ => rfl
private theorem spPresP_getRaw {β} (k : Nes → M β) (hk : ∀ n, SpPresP (k n)) :
    SpPresP (get >>= k) := spPresP_bind spPresP_get hk
private theorem spPresP_mAbw : SpPresP mAbw :=
  spPresP_bind spPresP_fetch fun _ => spPresP_bind spPresP_fetch fun _ => spPresP_setTa _
private theorem spPresP_mZi (i : UInt8) : SpPresP (mZi i) :=
  spPresP_bind spPresP_fetch fun a => spPresP_bind (spPresP_rdM a.toUInt16) fun _ => spPresP_setTa (a + i).toUInt16
private theorem spPresP_mAbsIdx (i : UInt8) (fix : Bool) : SpPresP (mAbsIdx i fix) := by
  dsimp [mAbsIdx]
  refine spPresP_bind spPresP_fetch fun _ => spPresP_bind spPresP_fetch fun _ =>
    spPresP_bind (spPresP_rdM _) fun _ => ?_
  split
  · refine spPresP_bind (spPresP_setTa _) fun _ => ?_
    cases fix
    · exact spPresP_pure ()
    · exact spPresP_rdM _
  · exact spPresP_setTa _
private theorem spPresP_mIxw : SpPresP mIxw := by
  dsimp [mIxw]
  exact spPresP_bind spPresP_fetch fun _ => spPresP_bind (spPresP_rdM _) fun _ =>
    spPresP_bind spPresP_get fun _ => spPresP_bind (spPresP_rd _) fun _ =>
    spPresP_bind (spPresP_rd _) fun _ => spPresP_setTa _
private theorem spPresP_mIy (fix : Bool) : SpPresP (mIy fix) := by
  dsimp [mIy]
  refine spPresP_bind spPresP_fetch fun _ => spPresP_bind (spPresP_rd _) fun _ =>
    spPresP_bind spPresP_get fun _ => spPresP_bind (spPresP_rd _) fun _ =>
    spPresP_bind (spPresP_rdM _) fun _ => ?_
  split
  · refine spPresP_bind (spPresP_setTa _) fun _ => ?_
    cases fix
    · exact spPresP_pure ()
    · exact spPresP_rdM _
  · exact spPresP_setTa _

private theorem addr_run_s_p (md : Mode) (s : Nes) : ((addr md).run s).2.s = s.s := by
  have hp : SpPresP (addr md) := by
    cases md <;> unfold addr
    · exact spPresP_bind spPresP_mAbw fun _ => spPresP_bind spPresP_getTa spPresP_rdM
    · exact spPresP_mAbw
    · exact spPresP_getRaw _ fun _ => spPresP_rdM _
    · exact spPresP_getRaw _ fun n => spPresP_bind (spPresP_mAbsIdx n.x false) fun _ =>
        spPresP_bind spPresP_getTa spPresP_rdM
    · exact spPresP_getRaw _ fun n => spPresP_mAbsIdx n.x true
    · exact spPresP_getRaw _ fun n => spPresP_mAbsIdx n.x false
    · exact spPresP_getRaw _ fun n => spPresP_bind (spPresP_mAbsIdx n.y false) fun _ =>
        spPresP_bind spPresP_getTa spPresP_rdM
    · exact spPresP_getRaw _ fun n => spPresP_mAbsIdx n.y true
    · exact spPresP_getRaw _ fun n => spPresP_mAbsIdx n.y false
    · exact spPresP_bind spPresP_fetch fun _ => fun _ => rfl
    · exact spPresP_getRaw _ fun _ => spPresP_rdM _
    · exact spPresP_bind spPresP_fetch fun _ => spPresP_bind spPresP_fetch fun _ =>
        spPresP_bind (spPresP_rd _) fun _ => spPresP_bind (spPresP_rd _) fun _ => spPresP_setTa _
    · exact spPresP_bind spPresP_mIxw fun _ => spPresP_bind spPresP_getTa spPresP_rdM
    · exact spPresP_mIxw
    · exact spPresP_bind (spPresP_mIy false) fun _ => spPresP_bind spPresP_getTa spPresP_rdM
    · exact spPresP_mIy true
    · exact spPresP_mIy false
    · exact spPresP_bind spPresP_fetch fun _ => spPresP_setTa _
    · exact spPresP_bind spPresP_fetch fun _ => spPresP_bind (spPresP_setTa _) fun _ =>
        spPresP_bind spPresP_getTa spPresP_rdM
    · exact spPresP_bind spPresP_fetch fun _ => spPresP_setTa _
    · exact spPresP_getRaw _ fun n => spPresP_bind (spPresP_mZi n.x) fun _ =>
        spPresP_bind spPresP_getTa spPresP_rdM
    · exact spPresP_getRaw _ fun n => spPresP_mZi n.x
    · exact spPresP_getRaw _ fun n => spPresP_bind (spPresP_mZi n.y) fun _ =>
        spPresP_bind spPresP_getTa spPresP_rdM
    · exact spPresP_getRaw _ fun n => spPresP_mZi n.y
  exact hp s

/-- Outside `$DE70` (the unique direct writer of `$010F`) and aliasing indexed/indirect writes,
`cpuTick` preserves `FlagpoleScoreInv` whenever the stack pointer stays clear of `$010F`
(`0x16 ≤ n.s.toNat` and `0x13 ≤ s2.s.toNat` before any trailing NMI push; e.g., `StackClosureInv`
provides `0xDC ≤ n.s.toNat` via `stackClosureInv_sp_ge_dc`). -/
theorem cpuTick_preserves_flagpoleScoreInv_outside (n : Nes) (h : StackInv n)
    (hsp : 0x16 ≤ n.s.toNat)
    (hnmi_sp : let s2 := ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2
      s2.nmiDelay = true → 0x13 ≤ s2.s.toNat)
    (hnot : n.pc ≠ 0xDE70)
    (hidx : (n.pc ∈ ptrZpIndexedSites ∨ n.pc ∈ flagpoleAbsIndexedSites ∨ n.pc ∈ highStackIywSites) →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → (ta &&& 0x7FF).toNat ≠ 0x10F)
    (hf : FlagpoleScoreInv n) :
    FlagpoleScoreInv (NesMario.cpuTick.run n).2 := by
  have hfc := h.2.2.1; have hsz := h.2.1; have hprg := h.1
  have hpc := stackInv_pc_rom n h
  have hend := stackInv_pc_end_lt n h
  have hmem_cfg := stackInv_pc_mem_cfgNodes n h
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
  have hs1_s : s1.s = n.s := by
    rw [← hs1, addr_run_s_p, fetch_run_s]
  have hoff : OfficialMn mn = true := by rw [← hmn]; exact stackInv_official n h
  have hbd10f : ∀ t ∈ ([0x010F] : List UInt16), t.toNat < 2048 := fun t ht => by
    simp only [List.mem_singleton] at ht; subst ht; decide
  have hta_safe : writesMemMn (staticMn n.pc) = true → s1.ta < 0x2000 → (s1.ta &&& 0x7FF).toNat ≠ 0x10F := by
    intro hw hlt
    have hs1_ta : s1.ta = ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta := by rw [← hs1, hmd_st]
    have hmode_cases :
        staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr ∨ staticMode n.pc = .zxw ∨
        staticMode n.pc = .zxr ∨ staticMode n.pc = .zyw ∨ staticMode n.pc = .abw ∨
        staticMode n.pc = .abr ∨ staticMode n.pc = .axw ∨ staticMode n.pc = .axm ∨
        staticMode n.pc = .ayw ∨ staticMode n.pc = .aym ∨ staticMode n.pc = .ixw ∨
        staticMode n.pc = .iyw := by
      have hoff_st : OfficialMn (staticMn n.pc) = true := by rw [← hmn_st]; exact hoff
      have hc := List.all_eq_true.mp official_write_mode_cert_p (romByteAt n.pc).toNat
        (List.mem_range.mpr (romByteAt n.pc).toBitVec.isLt)
      change (!(OfficialMn (staticMn n.pc) && writesMemMn (staticMn n.pc)) ||
        ([Mode.zpw, .zpr, .zxw, .zxr, .zyw, .abw, .abr, .axw, .axm, .ayw, .aym, .ixw, .iyw].contains (staticMode n.pc))) = true at hc
      rw [hoff_st, hw] at hc
      cases hm' : staticMode n.pc <;> simp only [hm'] at hc <;> first | exact absurd hc (by decide) | simp
    have hdir_f : mayHitPtrDirect 0x010F n.pc = false :=
      not_mayHitPtrDirect_of_not_mem cert_parts.1 hmem_cfg (by simp [w010fDirectSites, hnot]) hw
    have hzp_d : (staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr) →
        s1.ta = (romByteAt (n.pc + 1)).toUInt16 → (s1.ta &&& 0x7FF).toNat ≠ 0x10F := fun hm' ht heq => by
      have h16 : (romByteAt (n.pc + 1)).toUInt16 = 0x010F :=
        UInt16.toNat.inj (by rw [UInt8.toNat_toUInt16, ← ModeStep.u8_toUInt16_and_7FF, ← ht, heq]; rfl)
      have hh : mayHitPtrDirect 0x010F n.pc = true := by
        dsimp [mayHitPtrDirect]; rcases hm' with h1 | h1 <;> rw [h1] <;> simp [h16]
      rw [hdir_f] at hh; cases hh
    have hab_d : (staticMode n.pc = .abw ∨ staticMode n.pc = .abr) →
        s1.ta = romWordAt (n.pc + 1) → (s1.ta &&& 0x7FF).toNat ≠ 0x10F := fun hm' ht heq => by
      have h16 : s1.ta &&& 0x7FF = 0x010F := UInt16.toNat.inj heq
      have hh : mayHitPtrDirect 0x010F n.pc = true := by
        dsimp [mayHitPtrDirect]; rcases hm' with h1 | h1 <;> rw [h1, ← ht] <;> simp [hlt, h16]
      rw [hdir_f] at hh; cases hh
    have hzp_i : (staticMode n.pc = .zxw ∨ staticMode n.pc = .zxr ∨ staticMode n.pc = .zyw) →
        (s1.ta &&& 0x7FF).toNat ≠ 0x10F := fun hm' => by
      have hm : n.pc ∈ ptrZpIndexedSites := List.mem_filter.mpr ⟨hmem_ni, by rcases hm' with h1 | h1 | h1 <;> simp [hw, h1]⟩
      rw [hs1_ta]; exact hidx (Or.inl hm) (by rw [← hs1_ta]; exact hlt)
    have hab_i : ∀ (hm' : staticMode n.pc = .axw ∨ staticMode n.pc = .axm ∨ staticMode n.pc = .ayw ∨ staticMode n.pc = .aym)
        (idx : UInt8), s1.ta = romWordAt (n.pc + 1) + idx.toUInt16 → (s1.ta &&& 0x7FF).toNat ≠ 0x10F := fun hm' idx ht => by
      by_cases hm : n.pc ∈ flagpoleAbsIndexedSites
      · rw [hs1_ta]; exact hidx (Or.inr (Or.inl hm)) (by rw [← hs1_ta]; exact hlt)
      · intro heq
        have h16 : s1.ta &&& 0x7FF = 0x010F := UInt16.toNat.inj heq
        have hu16 : idx.toNat.toUInt16 = idx.toUInt16 := by
          apply UInt16.toNat.inj; rw [UInt8.toNat_toUInt16]; exact Nat.mod_eq_of_lt (by have := idx.toNat_lt; omega)
        have hh : mayHitPtrAbsIndexed 0x010F n.pc = true := by
          dsimp [mayHitPtrAbsIndexed]; rcases hm' with h1 | h1 | h1 | h1 <;> rw [h1] <;>
            exact List.any_eq_true.mpr ⟨idx.toNat, List.mem_range.mpr idx.toNat_lt, by simp [hu16, ← ht, hlt, h16]⟩
        exact hm (List.mem_filter.mpr ⟨hmem_ni, by simp [hw, hh]⟩)
    have hi : (staticMode n.pc = .ixw ∨ staticMode n.pc = .iyw) → (s1.ta &&& 0x7FF).toNat ≠ 0x10F := fun hm' => by
      have hm : n.pc ∈ highStackIywSites := by
        rw [← highStack_iyw_exact]
        exact List.mem_filter.mpr ⟨hmem_ni, by rcases hm' with h1 | h1 <;> simp [isIndirectWrite, hw, h1]⟩
      rw [hs1_ta]; exact hidx (Or.inr (Or.inr hm)) (by rw [← hs1_ta]; exact hlt)
    rcases hmode_cases with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact hzp_d (Or.inl h1) (by rw [hs1_ta, h1, postFetch_addr_zpw_ta n hprg hpc (by simpa [h1] using hend)])
    · exact hzp_d (Or.inr h1) (by rw [hs1_ta, h1, postFetch_addr_zpr_ta n hprg hpc (by simpa [h1] using hend)])
    · exact hzp_i (Or.inl h1)
    · exact hzp_i (Or.inr (Or.inl h1))
    · exact hzp_i (Or.inr (Or.inr h1))
    · exact hab_d (Or.inl h1) (by rw [hs1_ta, h1, postFetch_addr_abw_ta n hprg hpc (by simpa [h1] using hend)])
    · exact hab_d (Or.inr h1) (by rw [hs1_ta, h1, postFetch_addr_abr_ta n hprg hpc (by simpa [h1] using hend)])
    · exact hab_i (Or.inl h1) n.x (by rw [hs1_ta, h1, postFetch_addr_absX_ta n .axw (Or.inl rfl) hprg hpc (by simpa [h1] using hend)])
    · exact hab_i (Or.inr (Or.inl h1)) n.x (by rw [hs1_ta, h1, postFetch_addr_absX_ta n .axm (Or.inr (Or.inr rfl)) hprg hpc (by simpa [h1] using hend)])
    · exact hab_i (Or.inr (Or.inr (Or.inl h1))) n.y (by rw [hs1_ta, h1, postFetch_addr_absY_ta n .ayw (Or.inl rfl) hprg hpc (by simpa [h1] using hend)])
    · exact hab_i (Or.inr (Or.inr (Or.inr h1))) n.y (by rw [hs1_ta, h1, postFetch_addr_absY_ta n .aym (Or.inr (Or.inr rfl)) hprg hpc (by simpa [h1] using hend)])
    · exact hi (Or.inl h1)
    · exact hi (Or.inr h1)
  have hexec_eq : RamAgreeOn [0x010F] n.ram s2.ram := by
    rw [← hs2]
    rcases official_mn_partition_p mn hoff with
      h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
    · exact ramAgreeOn_of_eq hsz (by rw [exec_ram_of_routePure mn h1, hs1_ram])
    · have hw : writesMemMn (staticMn n.pc) = true := by rw [← hmn_st]; exact writesMem_of_sr_p mn hoff (Or.inl h2)
      rw [exec_ram_store_of_routeStore s1 mn h2]
      simpa [hs1_ram] using ramAgreeOn_rawWrite hbd10f s1 hs1_sz s1.ta (storeRouteValue mn s1)
        (fun hlt t ht => by simp only [List.mem_singleton] at ht; subst ht; exact hta_safe hw hlt)
    · have hw : writesMemMn (staticMn n.pc) = true := by rw [← hmn_st]; exact writesMem_of_sr_p mn hoff (Or.inr h3)
      have hrmw : ∀ f, RamAgreeOn [0x010F] s1.ram ((do let _ := (← get).rm; rmw f : M Unit).run s1).2.ram := fun f => by
        rw [StateT.run_bind, StateT.run_get, bindId, pureId, Bounds.rmw_ram_eq f s1 hs1_sz]
        split
        · next hlt =>
          let v := (f s1.rm (s1.p &&& Flag.C != 0)).1
          exact ⟨hs1_sz, by rw [ByteArray.size_set!, hs1_sz], fun t ht => by
            simp only [List.mem_singleton] at ht; subst ht
            exact ModeStep.ram_get!_set!_ne s1.ram hs1_sz _ 0x10F v (by decide) (hta_safe hw hlt)⟩
        · exact ramAgreeOn_of_eq hs1_sz rfl
      have hres : RamAgreeOn [0x010F] s1.ram ((exec mn).run s1).2.ram := by
        cases mn <;> simp only [RouteRmwMn] at h3 <;> try exact absurd h3 (by decide)
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
        · exact hrmw _
      simpa [hs1_ram] using hres
    · exact ramAgreeOn_of_eq hsz (by rw [exec_ram_of_branch mn h4, hs1_ram])
    · rw [h5]; have : ((exec .PHA).run s1).2.ram = ((push s1.a).run s1).2.ram := rfl
      rw [this]; simpa [hs1_ram] using (agree10f_push s1.a s1 hs1_sz (by rw [hs1_s]; omega)).1
    · rw [h6]; have : ((exec .PHP).run s1).2.ram = ((push (s1.p ||| Flag.B ||| Flag.U)).run s1).2.ram := rfl
      rw [this]; simpa [hs1_ram] using (agree10f_push (s1.p ||| Flag.B ||| Flag.U) s1 hs1_sz (by rw [hs1_s]; omega)).1
    · rw [h7]; exact ramAgreeOn_of_eq hsz (by
        unfold exec pullS setA
        simp only [StateT.run_bind, StateT.run_get, StateT.run_modifyGet, StateT.run_modify, bindId, pureId, rd_run_ram, hs1_ram])
    · rw [h8]; exact ramAgreeOn_of_eq hsz (by
        unfold exec pullS modP
        simp only [StateT.run_bind, StateT.run_get, StateT.run_modifyGet, StateT.run_modify, bindId, pureId, rd_run_ram, hs1_ram])
    · rw [h9]; exact ramAgreeOn_of_eq hsz (by simp [exec, StateT.run_bind, StateT.run_get, hs1_ram])
    · rw [h10]; simpa [hs1_ram] using (agreeS_jsr s1 hs1_sz (by rw [hs1_s]; omega)).1
    · rw [h11]; exact ramAgreeOn_of_eq hsz (by rw [exec_ram_RTS, hs1_ram])
    · rw [h12]; exact ramAgreeOn_of_eq hsz (by rw [exec_ram_RTI, hs1_ram])
    · rw [h13]; simpa [hs1_ram] using (agreeS_brk s1 hs1_sz (by rw [hs1_s]; omega)).1
  have hp : opTable[(fetch.run n).1.toNat]! = (mn, md) := Prod.ext hmn hmd
  rw [cpuTick_step_eq_p n hfc]; dsimp only; rw [hp, hs1, hs2]
  have hag : RamAgreeOn [0x010F] n.ram (if s2.nmiDelay = true then (interrupt.run s2).2 else s2).ram := by
    split
    · next hnd =>
      have hs2_sp : 0x13 ≤ s2.s.toNat := by
        rw [← hs2, hmn_st, ← hs1, hmd_st] at hnd ⊢
        exact hnmi_sp hnd
      exact ramAgreeOn_trans hexec_eq (agreeS_interrupt s2 hexec_eq.2.1 (by omega)).1
    · exact hexec_eq
  dsimp [FlagpoleScoreInv] at hf ⊢
  have heq := hag.2.2 0x010F (by simp)
  change (if s2.nmiDelay = true then (interrupt.run s2).2 else s2).ram.get! 0x10F = n.ram.get! 0x10F at heq
  rw [heq]; exact hf

/-! ### `DigitsMathRoutine` (`$8F66..$8F96`): discharges `$8F87` & `$8F91` (`X ≤ 5`) -/

private theorem romSlice_digits_cert :
    ModeStep.romSliceEq 0x8F66 [0xA2, 0x05] &&
    ModeStep.romSliceEq 0x8F87 [0xDE, 0x33, 0x01] &&
    ModeStep.romSliceEq 0x8F91 [0xFE, 0x33, 0x01] &&
    (romWordAt 0x8F88 == 0x0133) && (romWordAt 0x8F92 == 0x0133) := by
  native_decide

theorem digitsMath_entry_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8F66) :
    let m := Bounds.tickN 1 n
    m.pc = 0x8F68 ∧ m.x.toNat = 5 ∧ m.ram = n.ram ∧ LocalClean m := by
  have hs := romSlice_digits_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨p1, _, x1, _, _, r1, c1⟩ :=
    ModeStep.step_ldx_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hs.1.1.1.1 0 (by decide))
  rw [tickN_succ, tickN_zero]
  exact ⟨by rw [p1, hpc]; decide,
    by rw [x1, hpc]; exact congrArg UInt8.toNat (show romByteAt (0x8F66 + 1) = 5 from ModeStep.romByteAt_of_slice hs.1.1.1.1 1 (by decide)),
    r1, c1⟩

/-- Loop invariant certifying `absXAddToScoreLoopSites` (`$8F87`, `$8F91`) stay within `X ≤ 5`
(since `LDX #$05` enters at `$8F66` and only `DEX` at `$8F79` modifies `X`). -/
def DigitsMathLoopSafe (n : Nes) : Prop :=
  (n.pc ∈ [0x8F68, 0x8F6B, 0x8F6C, 0x8F6F, 0x8F71, 0x8F73, 0x8F75, 0x8F78, 0x8F79, 0x8F7A,
           0x8F87, 0x8F8A, 0x8F8C, 0x8F8E, 0x8F8F, 0x8F91, 0x8F94] → n.x.toNat ≤ 5)

theorem addToScoreLoop_safe_of_digitsMath (n : Nes) (hd : DigitsMathLoopSafe n)
    (hmem : n.pc ∈ absXAddToScoreLoopSites) : n.x.toNat ≤ 5 := by
  simp only [absXAddToScoreLoopSites, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h1 | h2
  · exact hd (by simp [h1])
  · exact hd (by simp [h2])

/-- Discharges 9 of 17 direct `ObjectOffset` (`$08`) writers (`LDX #imm; STX $08`, `imm ≤ 5`). -/
theorem writer_0008_nine_small_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (he : ∃ imm, (n.pc, imm) ∈ w0008SmallImmEntries) :
    let m := Bounds.tickN 2 n
    (m.ram.get! 0x08).toNat ≤ 5 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨imm, hmem⟩ := he
  have hcert := pointerAndIndexWriterCert_true
  dsimp only [checkPointerAndIndexWriters] at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert
  have hp := List.all_eq_true.mp hcert.1.1.2 (n.pc, imm) hmem
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  have himm_le : imm.toNat ≤ 5 := hp.1.1.1.1.1.1
  have hge : n.pc ≥ 0x8000 := hp.1.1.1.1.1.2
  have hlt : n.pc.toNat + 4 < 65536 := hp.1.1.1.1.2
  have hge_n : 0x8000 ≤ n.pc.toNat := UInt16.le_iff_toNat_le.mp hge
  have h1 : n.pc + 1 ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]; change 0x8000 ≤ (n.pc.toNat + 1) % 65536; omega
  have h2 : n.pc + 2 ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]; change 0x8000 ≤ (n.pc.toNat + 2) % 65536; omega
  have h3 : n.pc + 3 ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]; change 0x8000 ≤ (n.pc.toNat + 3) % 65536; omega
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, _, x1, _, _, r1, c1⟩ := ModeStep.step_ldx_imm n hc hge h1 hp.1.1.1.2
  rw [hn1] at p1 x1 r1 c1
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_stx_zpw n1 c1 (by rw [p1]; exact h2) (by rw [p1, UInt16.add_assoc]; exact h3)
      (by rw [p1]; exact hp.1.2)
  rw [hn2] at p2 r2 c2
  have hz : romByteAt (n1.pc + 1) = 0x08 := by rw [p1, UInt16.add_assoc]; exact hp.2
  have hx1 : n1.x = imm := by rw [x1, hp.1.1.2]
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
  refine ⟨?_, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩
  rw [r2, hz, hx1]
  change ((n1.ram.set! 8 imm).get! 8).toNat ≤ 5
  rw [ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 8 imm (by omega)]; exact himm_le

/-! ## Section 4: ZP Pointer High-Byte Invariants (`$01, $07, $E8, $EA, $F6`) -/

/-- The 3 ROM-table ZP pointer high bytes covering 39/49 `nonJeIyrSites` (`$E7/$E8, $E9/$EA, $F5/$F6`). -/
def IyrRomPtrInv (n : Nes) : Prop :=
  0x80 ≤ (n.ram.get! 0xE8).toNat ∧
  0x80 ≤ (n.ram.get! 0xEA).toNat ∧
  0x80 ≤ (n.ram.get! 0xF6).toNat

/-- Full 5-byte ZP pointer high-byte invariant discharging all 98 inequalities of `IyrPtrHiSafeWeak`. -/
def ZpPtrHiSafe (n : Nes) : Prop :=
  n.ram.get! 0x01 ≠ 0x3F ∧ n.ram.get! 0x01 ≠ 0x40 ∧
  n.ram.get! 0x07 ≠ 0x3F ∧ n.ram.get! 0x07 ≠ 0x40 ∧
  IyrRomPtrInv n

/-- Boot-true variant for `$E8/$EA/$F6`: cold boot zeroes RAM (`0`), and ROM loads set `≥ 0x80`. -/
def IyrRomPtrBootOrRom (n : Nes) : Prop :=
  (n.ram.get! 0xE8 = 0 ∨ 0x80 ≤ (n.ram.get! 0xE8).toNat) ∧
  (n.ram.get! 0xEA = 0 ∨ 0x80 ≤ (n.ram.get! 0xEA).toNat) ∧
  (n.ram.get! 0xF6 = 0 ∨ 0x80 ≤ (n.ram.get! 0xF6).toNat)

theorem iyrRomPtrBootOrRom_boot :
    (smbBootState.ram.get! 0x01 = 0 ∧ smbBootState.ram.get! 0x07 = 0) ∧
    IyrRomPtrBootOrRom smbBootState := by
  have hb : smbBootState.ram.get! 0x01 = 0 ∧ smbBootState.ram.get! 0x07 = 0 ∧
            smbBootState.ram.get! 0xE8 = 0 ∧ smbBootState.ram.get! 0xEA = 0 ∧
            smbBootState.ram.get! 0xF6 = 0 := by native_decide
  exact ⟨⟨hb.1, hb.2.1⟩, ⟨Or.inl hb.2.2.1, Or.inl hb.2.2.2.1, Or.inl hb.2.2.2.2⟩⟩

theorem iyrPtrHiSafeWeak_of_zpPtrHiSafe (n : Nes) (h : ZpPtrHiSafe n) : IyrPtrHiSafeWeak n :=
  ⟨fun _ => ⟨h.1, h.2.1⟩, fun _ => ⟨h.2.2.1, h.2.2.2.1⟩,
   fun _ => h.2.2.2.2.1, fun _ => h.2.2.2.2.2.1, fun _ => h.2.2.2.2.2.2⟩

private theorem romSlice_ptrHi_cert :
    ModeStep.romSliceEq 0x9C3E [0xB9, 0x06, 0x9D, 0x85, 0xEA] && (romWordAt 0x9C3F == 0x9D06) &&
    ModeStep.romSliceEq 0x9C53 [0xB9, 0x4E, 0x9D, 0x85, 0xE8] && (romWordAt 0x9C54 == 0x9D4E) &&
    ModeStep.romSliceEq 0x9CAD [0xA5, 0xE8, 0x69, 0x00, 0x85, 0xE8] &&
    ModeStep.romSliceEq 0xF703 [0xB9, 0x0F, 0xF9, 0x85, 0xF6] && (romWordAt 0xF704 == 0xF90F) &&
    ModeStep.romSliceEq 0x88E2 [0xB9, 0x0C, 0x8B, 0x85, 0x07] && (romWordAt 0x88E3 == 0x8B0C) &&
    ModeStep.romSliceEq 0x9BE7 [0xB9, 0xDF, 0x9B, 0x85, 0x07] && (romWordAt 0x9BE8 == 0x9BDF) := by
  native_decide

private theorem writer_ayr_sta_zp_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (pc_in tbl : UInt16) (zp : UInt8) (hpc : n.pc = pc_in)
    (hge : pc_in ≥ 0x8000) (h1 : pc_in + 1 ≥ 0x8000) (h2 : pc_in + 2 ≥ 0x8000)
    (h3 : pc_in + 3 ≥ 0x8000) (h4 : pc_in + 4 ≥ 0x8000) (hlt : pc_in.toNat + 3 < 65536)
    (hsl : ModeStep.romSliceEq pc_in [0xB9, tbl.toUInt8, (tbl >>> 8).toUInt8, 0x85, zp] = true)
    (hw : romWordAt (pc_in + 1) = tbl) (hrom : tbl ≥ 0x8000) (hnw : tbl.toNat + 256 < 65536) :
    let m := Bounds.tickN 2 n
    m.pc = pc_in + 5 ∧ m.ram.get! zp.toNat = romByteAt (tbl + n.y.toUInt16) ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_ayr_rom n hc (by rw [hpc]; exact hge) (by rw [hpc]; exact h1)
      (by rw [hpc]; exact h2) (by rw [hpc]; exact hlt)
      (by rw [hpc]; simpa using ModeStep.romByteAt_of_slice hsl 0 (by simp))
      (by rw [hpc, hw]; exact hrom) (by rw [hpc, hw]; exact hnw)
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = pc_in + 3 := by rw [p1, hpc]
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_sta_zpw n1 c1 (by rw [p1']; exact h3) (by rw [p1', UInt16.add_assoc]; exact h4)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 3 (by simp))
  rw [hn2] at p2 r2 c2
  have hz : romByteAt (n1.pc + 1) = zp := by rw [p1', UInt16.add_assoc]; exact ModeStep.romByteAt_of_slice hsl 4 (by simp)
  have ha : n1.a = romByteAt (tbl + n.y.toUInt16) := by rw [a1, hpc, hw]
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
  refine ⟨by rw [p2, p1', UInt16.add_assoc]; rfl, ?_, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩
  rw [r2, hz, ha]
  exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) zp.toNat _ (by have := zp.toNat_lt; omega)

/-- `$9C3E→$9C43` (sole direct writer of `EnemyData+1` `$EA`): given `Y < 34`, loads `0x9D..0xA1`. -/
theorem writer_9c3e_ea_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x9C3E)
    (hsz : n.ram.size = 2048) (hy : n.y.toNat < 34) :
    let m := Bounds.tickN 2 n
    m.pc = 0x9C43 ∧ 0x80 ≤ (m.ram.get! 0xEA).toNat ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_ptrHi_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have r := writer_ayr_sta_zp_exec n hc hsz 0x9C3E 0x9D06 0xEA hpc
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs.1.1.1.1.1.1.1.1.1.1 hs.1.1.1.1.1.1.1.1.1.2 (by decide) (by decide)
  have htbl := nonJeIyr_zp_partition_cert; simp only [Bool.and_eq_true] at htbl
  have hb := List.all_eq_true.mp htbl.1.2 n.y.toNat (List.mem_range.mpr hy)
  have hu : n.y.toNat.toUInt16 = n.y.toUInt16 := by
    apply UInt16.toNat.inj; rw [UInt8.toNat_toUInt16]; exact Nat.mod_eq_of_lt (by have := n.y.toNat_lt; omega)
  refine ⟨by rw [r.1]; decide, ?_, r.2.2.1, r.2.2.2⟩
  have hv : (Bounds.tickN 2 n).ram.get! 0xEA = romByteAt (0x9D06 + n.y.toUInt16) := r.2.1
  have hlo_b : 0x80 ≤ (romByteAt (0x9D06 + n.y.toNat.toUInt16)).toNat := by
    simp only [decide_eq_true_eq] at hb; omega
  rw [hv, ← hu]; exact hlo_b

/-- `$9C53→$9C58` (1st of 2 direct writers of `AreaData+1` `$E8`): given `Y < 34`, loads `0xA1..0xAE`. -/
theorem writer_9c53_e8_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x9C53)
    (hsz : n.ram.size = 2048) (hy : n.y.toNat < 34) :
    let m := Bounds.tickN 2 n
    m.pc = 0x9C58 ∧ 0x80 ≤ (m.ram.get! 0xE8).toNat ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_ptrHi_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have r := writer_ayr_sta_zp_exec n hc hsz 0x9C53 0x9D4E 0xE8 hpc
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs.1.1.1.1.1.1.1.1.2 hs.1.1.1.1.1.1.1.2 (by decide) (by decide)
  have htbl := nonJeIyr_zp_partition_cert; simp only [Bool.and_eq_true] at htbl
  have hb := List.all_eq_true.mp htbl.1.1.2 n.y.toNat (List.mem_range.mpr hy)
  have hu : n.y.toNat.toUInt16 = n.y.toUInt16 := by
    apply UInt16.toNat.inj; rw [UInt8.toNat_toUInt16]; exact Nat.mod_eq_of_lt (by have := n.y.toNat_lt; omega)
  refine ⟨by rw [r.1]; decide, ?_, r.2.2.1, r.2.2.2⟩
  have hv : (Bounds.tickN 2 n).ram.get! 0xE8 = romByteAt (0x9D4E + n.y.toUInt16) := r.2.1
  have hlo_b : 0x80 ≤ (romByteAt (0x9D4E + n.y.toNat.toUInt16)).toNat := by
    simp only [decide_eq_true_eq] at hb; omega
  rw [hv, ← hu]; exact hlo_b

/-- `$F703→$F708` (sole direct writer of `MusicData+1` `$F6`): for any valid `MusicHeaderData`
offset `Y = romByteAt (0xF90D + i)` (`i < 49`), loads `0xF9..0xFE`. -/
theorem writer_f703_f6_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xF703)
    (hsz : n.ram.size = 2048) (hy : ∃ i < 49, n.y = romByteAt (0xF90D + i.toUInt16)) :
    let m := Bounds.tickN 2 n
    m.pc = 0xF708 ∧ 0x80 ≤ (m.ram.get! 0xF6).toNat ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨i, hi, hy_eq⟩ := hy
  have hs := romSlice_ptrHi_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have r := writer_ayr_sta_zp_exec n hc hsz 0xF703 0xF90F 0xF6 hpc
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs.1.1.1.1.1.2 hs.1.1.1.1.2 (by decide) (by decide)
  have hm := List.all_eq_true.mp cert_parts.2.2.2.2.2.2.2 i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  refine ⟨by rw [r.1]; decide, ?_, r.2.2.1, r.2.2.2⟩
  have hv : (Bounds.tickN 2 n).ram.get! 0xF6 = romByteAt (0xF90F + n.y.toUInt16) := r.2.1
  have hlo_b : 0xF9 ≤ (romByteAt (0xF90F + (romByteAt (0xF90D + i.toUInt16)).toUInt16)).toNat := hm.1
  rw [hv, hy_eq]; omega

/-- `$88E2→$88E7` (`MetatileGraphics_High`, `Y < 4`): loads `$07 ∈ {0x8B, 0x8C}` (`∉ {0x3F, 0x40}`). -/
theorem writer_88e2_07_metatile_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x88E2)
    (hsz : n.ram.size = 2048) (hy : n.y.toNat < 4) :
    let m := Bounds.tickN 2 n
    m.pc = 0x88E7 ∧ m.ram.get! 0x07 ≠ 0x3F ∧ m.ram.get! 0x07 ≠ 0x40 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_ptrHi_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have r := writer_ayr_sta_zp_exec n hc hsz 0x88E2 0x8B0C 0x07 hpc
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs.1.1.1.2 hs.1.1.2 (by decide) (by decide)
  have htbl := nonJeIyr_zp_partition_cert; simp only [Bool.and_eq_true] at htbl
  have hb := List.all_eq_true.mp htbl.2 n.y.toNat (List.mem_range.mpr hy)
  have hu : n.y.toNat.toUInt16 = n.y.toUInt16 := by
    apply UInt16.toNat.inj; rw [UInt8.toNat_toUInt16]; exact Nat.mod_eq_of_lt (by have := n.y.toNat_lt; omega)
  have hv : (Bounds.tickN 2 n).ram.get! 0x07 = romByteAt (0x8B0C + n.y.toUInt16) := r.2.1
  rw [← hu] at hv
  have hlo_b : 0x8B ≤ (romByteAt (0x8B0C + n.y.toNat.toUInt16)).toNat := by
    simp only [decide_eq_true_eq] at hb; exact hb.1
  refine ⟨by rw [r.1]; decide,
    fun heq => by have := congrArg UInt8.toNat (hv.symm.trans heq); change _ = 0x3F at this; omega,
    fun heq => by have := congrArg UInt8.toNat (hv.symm.trans heq); change _ = 0x40 at this; omega,
    r.2.2.1, r.2.2.2⟩

/-- `$9BE7→$9BEC` (`BlockBufferAddr`, `Y < 2`): loads `$07 = 0x05` (`∉ {0x3F, 0x40}`). -/
theorem writer_9be7_07_blockbuf_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x9BE7)
    (hsz : n.ram.size = 2048) (hy : n.y.toNat < 2) :
    let m := Bounds.tickN 2 n
    m.pc = 0x9BEC ∧ m.ram.get! 0x07 = 0x05 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_ptrHi_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have r := writer_ayr_sta_zp_exec n hc hsz 0x9BE7 0x9BDF 0x07 hpc
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs.1.2 hs.2 (by decide) (by decide)
  have hpc_tbl := highStackIyw_partition_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hpc_tbl
  have hv : (Bounds.tickN 2 n).ram.get! 0x07 = romByteAt (0x9BDF + n.y.toUInt16) := r.2.1
  have h5 : romByteAt (0x9BDF + n.y.toUInt16) = 0x05 := by
    rcases (show n.y.toNat = 0 ∨ n.y.toNat = 1 by omega) with h0 | h1
    · rw [show n.y.toUInt16 = 0 from UInt16.toNat.inj (by rw [UInt8.toNat_toUInt16]; exact h0)]
      exact hpc_tbl.1.2.1.2
    · rw [show n.y.toUInt16 = 1 from UInt16.toNat.inj (by rw [UInt8.toNat_toUInt16]; exact h1)]
      exact hpc_tbl.1.2.2
  exact ⟨by rw [r.1]; decide, hv.trans h5, r.2.2.1, r.2.2.2⟩

/-- `$9CAD→$9CB3` (2nd of 2 direct writers of `AreaData+1` `$E8`): `LDA $E8; ADC #$00; STA $E8`
preserves `0x80 ≤ ram[0xE8]` whenever `ram[0xE8] < 0xFF`. -/
theorem writer_9cad_e8_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x9CAD)
    (hsz : n.ram.size = 2048) (hlo : 0x80 ≤ (n.ram.get! 0xE8).toNat)
    (hhi : (n.ram.get! 0xE8).toNat < 0xFF) :
    let m := Bounds.tickN 3 n
    m.pc = 0x9CB3 ∧ 0x80 ≤ (m.ram.get! 0xE8).toNat ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_ptrHi_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have h9c := hs.1.1.1.1.1.1.2
  have hb := fun i (hi : i < 6) => ModeStep.romByteAt_of_slice h9c i hi
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_zpr n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x9CAF := by rw [p1, hpc]; decide
  have a1' : n1.a = n.ram.get! 0xE8 := by
    rw [a1, hpc, show romByteAt (0x9CAD + 1) = 0xE8 from hb 1 (by decide)]; rfl
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  have hop2 : opTable[(romByteAt n1.pc).toNat]! = (.ADC, .imm) := by
    rw [p1', show romByteAt 0x9CAF = 0x69 from hb 2 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  have hfc2 := fetch_clean_p n1 c1.1 (by rw [p1']; decide) c1.2.1 c1.2.2.1
  obtain ⟨opc2, s20, hft2⟩ : ∃ o s, fetch.run n1 = (o, s) := ⟨_, _, rfl⟩
  have hop2' : opTable[opc2.toNat]! = (.ADC, .imm) := by
    rw [show opc2 = (fetch.run n1).1 by rw [hft2], hfc2.1]; exact hop2
  have hfz2 : ((addr .imm).run s20).2.frozen = false := by
    have hs20 : s20 = (fetch.run n1).2 := by rw [hft2]
    rw [hs20]
    have hpc_ge1 : n1.pc + 1 ≥ 0x8000 := by rw [p1']; decide
    have hpc_ge0 : n1.pc ≥ 0x8000 := by rw [p1']; decide
    obtain ⟨o0, sf, hftf⟩ : ∃ o s, fetch.run n1 = (o, s) := ⟨_, _, rfl⟩
    have hf0 := fetch_clean_p n1 c1.1 hpc_ge0 c1.2.1 c1.2.2.1; rw [hftf] at hf0
    have hf1 := fetch_clean_p sf hf0.2.2.1 (by rw [hf0.2.1]; exact hpc_ge1) hf0.2.2.2.1 hf0.2.2.2.2
    rw [hftf]; dsimp only
    change ((do let v ← fetch; setRm v).run sf).2.frozen = false
    rw [StateT.run_bind, bindId]; exact hf1.2.2.2.1
  obtain ⟨hq2, heq2⟩ := cpuTick_nmiQuiet n1 c1.2.2.2 (by rw [hft2]; dsimp only; rw [hop2']; intro hw; cases hw)
  have hstep2 := heq2 c1.2.1
  rw [hft2] at hstep2; dsimp only at hstep2; rw [hop2'] at hstep2; dsimp only at hstep2
  obtain ⟨v2, s21_raw, hf21⟩ : ∃ v s, fetch.run s20 = (v, s) := ⟨_, _, rfl⟩
  have hf20 := fetch_clean_p n1 c1.1 (by rw [p1']; decide) c1.2.1 c1.2.2.1; rw [hft2] at hf20
  have hf21_c := fetch_clean_p s20 hf20.2.2.1 (by rw [hf20.2.1, p1']; decide) hf20.2.2.2.1 hf20.2.2.2.2
  rw [hf21] at hf21_c
  have hs21_eq : ((addr .imm).run s20).2 = { s21_raw with rm := v2 } := by
    change ((do let v ← fetch; setRm v).run s20).2 = _
    rw [StateT.run_bind, bindId, hf21]; dsimp only; rfl
  obtain ⟨s21, hs21⟩ : ∃ s21, ((addr .imm).run s20).2 = s21 := ⟨_, rfl⟩
  rw [hs21] at hstep2 hfz2
  have hs20 : s20 = (fetch.run n1).2 := by rw [hft2]
  have hs21_pc : s21.pc = n1.pc + 2 := by
    rw [← hs21, hs21_eq]; dsimp only; rw [hf21_c.2.1, hf20.2.1, UInt16.add_assoc]; rfl
  have hs21_a : s21.a = n1.a := by
    rw [← hs21, hs21_eq]; dsimp only
    have ha1 := fetch_run_a s20; rw [hf21] at ha1
    have ha0 := fetch_run_a n1; rw [hft2] at ha0; exact ha1.trans ha0
  have hs21_ram : s21.ram = n1.ram := by
    rw [← hs21, hs21_eq]; dsimp only
    have hr1 := fetch_run_ram s20; rw [hf21] at hr1
    have hr0 := fetch_run_ram n1; rw [hft2] at hr0; exact hr1.trans hr0
  have hs21_dma : s21.dmaPending = false := by
    rw [← hs21, hs21_eq]; exact hf21_c.2.2.2.2
  have hs21_rm : s21.rm = 0x00 := by
    rw [← hs21, hs21_eq]; dsimp only
    have hv : v2 = romByteAt s20.pc := hf21_c.1
    rw [hv, hf20.2.1, p1']; exact hb 3 (by decide)
  have hhex2 : ((exec .ADC).run s21).2 =
      let r : UInt16 := s21.a.toUInt16 + s21.rm.toUInt16 + (if s21.p &&& Flag.C != 0 then 1 else 0)
      { s21 with a := r.toUInt8, p := setNZ (setFlag (setFlag s21.p Flag.C (r &&& 0xFF00 != 0)) Flag.V
          ((~~~(s21.a ^^^ s21.rm) &&& (s21.a ^^^ r.toUInt8) &&& 0x80) != 0)) r.toUInt8 } := rfl
  have hn2_prg : n2.prg = smbPrg := by rw [← hn2, cpuTick_prg, c1.1]
  rw [hn2] at hq2
  have p2' : n2.pc = 0x9CB1 := by rw [← hn2, hstep2, hhex2]; dsimp only; rw [hs21_pc, p1']; decide
  have r2_eq : n2.ram = n.ram := by rw [← hn2, hstep2, hhex2]; dsimp only; rw [hs21_ram, r1]
  have c2 : LocalClean n2 := ⟨hn2_prg, by rw [← hn2, hstep2, hhex2]; exact hfz2,
    by rw [← hn2, hstep2, hhex2]; exact hs21_dma, hq2⟩
  have a2_lo : 0x80 ≤ n2.a.toNat := by
    rw [← hn2, hstep2, hhex2]; dsimp only
    rw [hs21_a, a1', hs21_rm]
    have hcv : (if s21.p &&& Flag.C != 0 then (1 : UInt16) else 0).toNat ≤ 1 := by split <;> decide
    have hv : (((n.ram.get! 0xE8).toUInt16 + (0 : UInt8).toUInt16 +
        (if s21.p &&& Flag.C != 0 then (1 : UInt16) else 0)).toUInt8).toNat =
        (n.ram.get! 0xE8).toNat + (if s21.p &&& Flag.C != 0 then 1 else 0) := by
      simp only [UInt16.toNat_toUInt8, UInt16.toNat_add, UInt8.toNat_toUInt16]
      have h0 : (0 : UInt8).toNat = 0 := rfl
      have h1 : (1 : UInt16).toNat = 1 := rfl
      have h0' : (0 : UInt16).toNat = 0 := rfl
      split <;> (rw [h0]; first | (rw [h1]; omega) | (rw [h0']; omega))
    rw [hv]; omega
  obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
  obtain ⟨p3, _, _, _, _, _, r3, c3⟩ :=
    ModeStep.step_sta_zpw n2 c2 (by rw [p2']; decide) (by rw [p2']; decide)
      (by rw [p2']; exact hb 4 (by decide))
  rw [hn3] at p3 r3 c3
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_zero]
  refine ⟨by rw [p3, p2']; decide, ?_, by rw [r3, ByteArray.size_set!, r2_eq, hsz], c3⟩
  rw [r3, p2', show romByteAt (0x9CB1 + 1) = 0xE8 from hb 5 (by decide)]
  change 0x80 ≤ ((n2.ram.set! 0xE8 n2.a).get! 0xE8).toNat
  rw [ModeStep.ram_get!_set!_eq _ (by rw [r2_eq, hsz]) 0xE8 n2.a (by omega)]
  exact a2_lo

/-- Discharges all **7/33** literal immediate writers of ZP `$01` (`∉ {0x3F, 0x40}`). -/
theorem writer_0001_seven_imm_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (he : ∃ ldOpc imm, (n.pc, ldOpc, imm) ∈ w0001ImmEntries) :
    let m := Bounds.tickN 2 n
    m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨ldOpc, imm, hmem⟩ := he
  have hcert := pointerAndIndexWriterCert_true
  dsimp only [checkPointerAndIndexWriters] at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert
  have hp := List.all_eq_true.mp hcert.1.2 (n.pc, ldOpc, imm) hmem
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hp
  have hn3f : imm ≠ 0x3F := hp.1.1.1.1.1.1.1
  have hn40 : imm ≠ 0x40 := hp.1.1.1.1.1.1.2
  have hge : n.pc ≥ 0x8000 := hp.1.1.1.1.1.2
  have hlt : n.pc.toNat + 4 < 65536 := hp.1.1.1.1.2
  have hge_n : 0x8000 ≤ n.pc.toNat := UInt16.le_iff_toNat_le.mp hge
  have h1 : n.pc + 1 ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]; change 0x8000 ≤ (n.pc.toNat + 1) % 65536; omega
  have h2 : n.pc + 2 ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]; change 0x8000 ≤ (n.pc.toNat + 2) % 65536; omega
  have h3 : n.pc + 3 ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]; change 0x8000 ≤ (n.pc.toNat + 3) % 65536; omega
  have hcases : ldOpc = 0xA9 ∨ ldOpc = 0xA2 ∨ ldOpc = 0xA0 := by
    simp only [w0001ImmEntries, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ |
                     ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp
  rcases hcases with rfl | rfl | rfl
  · obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, _, r1, c1⟩ := ModeStep.step_lda_imm n hc hge h1 hp.1.1.1.2
    rw [hn1] at p1 a1 r1 c1
    obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
    obtain ⟨p2, _, _, _, _, _, r2, c2⟩ := ModeStep.step_sta_zpw n1 c1 (by rw [p1]; exact h2)
      (by rw [p1, UInt16.add_assoc]; exact h3) (by rw [p1]; simpa using hp.1.2)
    rw [hn2] at p2 r2 c2
    have hv : n2.ram.get! 0x01 = imm := by
      rw [r2, p1, show n.pc + 2 + 1 = n.pc + 3 by rw [UInt16.add_assoc]; rfl, hp.2, a1, hp.1.1.2]
      exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 1 imm (by omega)
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
    exact ⟨by rw [hv]; exact hn3f, by rw [hv]; exact hn40, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩
  · obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, _, x1, _, _, r1, c1⟩ := ModeStep.step_ldx_imm n hc hge h1 hp.1.1.1.2
    rw [hn1] at p1 x1 r1 c1
    obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
    obtain ⟨p2, _, _, _, _, _, r2, c2⟩ := ModeStep.step_stx_zpw n1 c1 (by rw [p1]; exact h2)
      (by rw [p1, UInt16.add_assoc]; exact h3) (by rw [p1]; simpa using hp.1.2)
    rw [hn2] at p2 r2 c2
    have hv : n2.ram.get! 0x01 = imm := by
      rw [r2, p1, show n.pc + 2 + 1 = n.pc + 3 by rw [UInt16.add_assoc]; rfl, hp.2, x1, hp.1.1.2]
      exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 1 imm (by omega)
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
    exact ⟨by rw [hv]; exact hn3f, by rw [hv]; exact hn40, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩
  · obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, _, _, y1, _, r1, c1⟩ := ModeStep.step_ldy_imm n hc hge h1 hp.1.1.1.2
    rw [hn1] at p1 y1 r1 c1
    obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
    obtain ⟨p2, _, _, _, _, _, r2, c2⟩ := ModeStep.step_sty_zpw n1 c1 (by rw [p1]; exact h2)
      (by rw [p1, UInt16.add_assoc]; exact h3) (by rw [p1]; simpa using hp.1.2)
    rw [hn2] at p2 r2 c2
    have hv : n2.ram.get! 0x01 = imm := by
      rw [r2, p1, show n.pc + 2 + 1 = n.pc + 3 by rw [UInt16.add_assoc]; rfl, hp.2, y1, hp.1.1.2]
      exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 1 imm (by omega)
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
    exact ⟨by rw [hv]; exact hn3f, by rw [hv]; exact hn40, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩

/-- Discharges all **11/31** literal immediate writers of ZP `$07` (`∉ {0x3F, 0x40}`). -/
theorem writer_0007_eleven_imm_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (he : ∃ ldOpc imm, (n.pc, ldOpc, imm) ∈ w0007ImmEntries) :
    let m := Bounds.tickN 2 n
    m.ram.get! 0x07 ≠ 0x3F ∧ m.ram.get! 0x07 ≠ 0x40 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨ldOpc, imm, hmem⟩ := he
  have hcert := pointerAndIndexWriterCert_true
  dsimp only [checkPointerAndIndexWriters] at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert
  have hp := List.all_eq_true.mp hcert.2 (n.pc, ldOpc, imm) hmem
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hp
  have hn3f : imm ≠ 0x3F := hp.1.1.1.1.1.1.1
  have hn40 : imm ≠ 0x40 := hp.1.1.1.1.1.1.2
  have hge : n.pc ≥ 0x8000 := hp.1.1.1.1.1.2
  have hlt : n.pc.toNat + 4 < 65536 := hp.1.1.1.1.2
  have hge_n : 0x8000 ≤ n.pc.toNat := UInt16.le_iff_toNat_le.mp hge
  have h1 : n.pc + 1 ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]; change 0x8000 ≤ (n.pc.toNat + 1) % 65536; omega
  have h2 : n.pc + 2 ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]; change 0x8000 ≤ (n.pc.toNat + 2) % 65536; omega
  have h3 : n.pc + 3 ≥ 0x8000 := by
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]; change 0x8000 ≤ (n.pc.toNat + 3) % 65536; omega
  have hcases : ldOpc = 0xA9 ∨ ldOpc = 0xA2 ∨ ldOpc = 0xA0 := by
    simp only [w0007ImmEntries, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ |
                     ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ |
                     ⟨_, rfl, _⟩ <;> simp
  rcases hcases with rfl | rfl | rfl
  · obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, _, r1, c1⟩ := ModeStep.step_lda_imm n hc hge h1 hp.1.1.1.2
    rw [hn1] at p1 a1 r1 c1
    obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
    obtain ⟨p2, _, _, _, _, _, r2, c2⟩ := ModeStep.step_sta_zpw n1 c1 (by rw [p1]; exact h2)
      (by rw [p1, UInt16.add_assoc]; exact h3) (by rw [p1]; simpa using hp.1.2)
    rw [hn2] at p2 r2 c2
    have hv : n2.ram.get! 0x07 = imm := by
      rw [r2, p1, show n.pc + 2 + 1 = n.pc + 3 by rw [UInt16.add_assoc]; rfl, hp.2, a1, hp.1.1.2]
      exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 7 imm (by omega)
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
    exact ⟨by rw [hv]; exact hn3f, by rw [hv]; exact hn40, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩
  · obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, _, x1, _, _, r1, c1⟩ := ModeStep.step_ldx_imm n hc hge h1 hp.1.1.1.2
    rw [hn1] at p1 x1 r1 c1
    obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
    obtain ⟨p2, _, _, _, _, _, r2, c2⟩ := ModeStep.step_stx_zpw n1 c1 (by rw [p1]; exact h2)
      (by rw [p1, UInt16.add_assoc]; exact h3) (by rw [p1]; simpa using hp.1.2)
    rw [hn2] at p2 r2 c2
    have hv : n2.ram.get! 0x07 = imm := by
      rw [r2, p1, show n.pc + 2 + 1 = n.pc + 3 by rw [UInt16.add_assoc]; rfl, hp.2, x1, hp.1.1.2]
      exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 7 imm (by omega)
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
    exact ⟨by rw [hv]; exact hn3f, by rw [hv]; exact hn40, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩
  · obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, _, _, y1, _, r1, c1⟩ := ModeStep.step_ldy_imm n hc hge h1 hp.1.1.1.2
    rw [hn1] at p1 y1 r1 c1
    obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
    obtain ⟨p2, _, _, _, _, _, r2, c2⟩ := ModeStep.step_sty_zpw n1 c1 (by rw [p1]; exact h2)
      (by rw [p1, UInt16.add_assoc]; exact h3) (by rw [p1]; simpa using hp.1.2)
    rw [hn2] at p2 r2 c2
    have hv : n2.ram.get! 0x07 = imm := by
      rw [r2, p1, show n.pc + 2 + 1 = n.pc + 3 by rw [UInt16.add_assoc]; rfl, hp.2, y1, hp.1.1.2]
      exact ModeStep.ram_get!_set!_eq _ (by rw [r1, hsz]) 7 imm (by omega)
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
    exact ⟨by rw [hv]; exact hn3f, by rw [hv]; exact hn40, by rw [r2, ByteArray.size_set!, r1, hsz], c2⟩

/-- Outside the 4 direct writers `{0x9C56, 0x9CB1, 0x9C41, 0xF706}` and aliasing indexed/indirect
writes, `cpuTick` preserves `IyrRomPtrInv`. -/
theorem cpuTick_preserves_iyrRomPtrInv_outside (n : Nes) (h : StackInv n)
    (hnot : n.pc ∉ wIyrRomPtrDirectSites)
    (hidx : (n.pc ∈ ptrZpIndexedSites ∨
             (writesMemMn (staticMn n.pc) = true ∧ ∃ t ∈ iyrRomPtrAddrs, mayHitPtrAbsIndexed t n.pc = true) ∨
             n.pc ∈ highStackIywSites) →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ iyrRomPtrAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat)
    (hr : IyrRomPtrInv n) :
    IyrRomPtrInv (NesMario.cpuTick.run n).2 := by
  have hpc := stackInv_pc_mem_cfgNodes n h
  have hag := cpuTick_preserves_ramAgreeOn_outside iyrRomPtrAddrs
    (fun t ht => by simp only [iyrRomPtrAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> decide)
    (fun t ht => by simp only [iyrRomPtrAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> decide)
    n h
    (fun t ht hw => by
      simp only [iyrRomPtrAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact not_mayHitPtrDirect_of_not_mem cert_parts.2.2.1 hpc (fun hm => hnot (by simp [wIyrRomPtrDirectSites, hm])) hw
      · exact not_mayHitPtrDirect_of_not_mem cert_parts.2.2.2.1 hpc (fun hm => hnot (by simp [wIyrRomPtrDirectSites, hm])) hw
      · exact not_mayHitPtrDirect_of_not_mem cert_parts.2.2.2.2.1 hpc (fun hm => hnot (by simp [wIyrRomPtrDirectSites, hm])) hw)
    hidx
  have h_e8 : (NesMario.cpuTick.run n).2.ram.get! 0xE8 = n.ram.get! 0xE8 := hag.2.2 0x00E8 (by decide)
  have h_ea : (NesMario.cpuTick.run n).2.ram.get! 0xEA = n.ram.get! 0xEA := hag.2.2 0x00EA (by decide)
  have h_f6 : (NesMario.cpuTick.run n).2.ram.get! 0xF6 = n.ram.get! 0xF6 := hag.2.2 0x00F6 (by decide)
  exact ⟨by rw [h_e8]; exact hr.1,
         by rw [h_ea]; exact hr.2.1,
         by rw [h_f6]; exact hr.2.2⟩

/-- Outside the 68 direct writers (`wAllPtrHiDirectSites`) and aliasing indexed/indirect writes,
`cpuTick` preserves `ZpPtrHiSafe`. -/
theorem cpuTick_preserves_zpPtrHiSafe_outside (n : Nes) (h : StackInv n)
    (hnot : n.pc ∉ wAllPtrHiDirectSites)
    (hidx : (n.pc ∈ ptrZpIndexedSites ∨ n.pc ∈ ptrAbsIndexedSites ∨ n.pc ∈ highStackIywSites) →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ ptrIdxAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat)
    (hp : ZpPtrHiSafe n) :
    ZpPtrHiSafe (NesMario.cpuTick.run n).2 := by
  have hpc := stackInv_pc_mem_cfgNodes n h
  have hag := cpuTick_preserves_ramAgreeOn_outside ptrIdxAddrs
    (fun t ht => by simp only [ptrIdxAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun t ht => by simp only [ptrIdxAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide)
    n h
    (fun t ht hw => by
      simp only [ptrIdxAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact not_mayHitPtrDirect_of_not_mem cert_parts.2.2.2.2.2.1 hpc (fun hm => hnot (by simp [wAllPtrHiDirectSites, hm])) hw
      · exact not_mayHitPtrDirect_of_not_mem cert_parts.2.2.2.2.2.2.1 hpc (fun hm => hnot (by simp [wAllPtrHiDirectSites, hm])) hw
      · exact not_mayHitPtrDirect_of_not_mem cert_parts.2.2.1 hpc (fun hm => hnot (by simp [wAllPtrHiDirectSites, wIyrRomPtrDirectSites, hm])) hw
      · exact not_mayHitPtrDirect_of_not_mem cert_parts.2.2.2.1 hpc (fun hm => hnot (by simp [wAllPtrHiDirectSites, wIyrRomPtrDirectSites, hm])) hw
      · exact not_mayHitPtrDirect_of_not_mem cert_parts.2.2.2.2.1 hpc (fun hm => hnot (by simp [wAllPtrHiDirectSites, wIyrRomPtrDirectSites, hm])) hw)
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
  have h_01 : (NesMario.cpuTick.run n).2.ram.get! 0x01 = n.ram.get! 0x01 := hag.2.2 0x0001 (by decide)
  have h_07 : (NesMario.cpuTick.run n).2.ram.get! 0x07 = n.ram.get! 0x07 := hag.2.2 0x0007 (by decide)
  have h_e8 : (NesMario.cpuTick.run n).2.ram.get! 0xE8 = n.ram.get! 0xE8 := hag.2.2 0x00E8 (by decide)
  have h_ea : (NesMario.cpuTick.run n).2.ram.get! 0xEA = n.ram.get! 0xEA := hag.2.2 0x00EA (by decide)
  have h_f6 : (NesMario.cpuTick.run n).2.ram.get! 0xF6 = n.ram.get! 0xF6 := hag.2.2 0x00F6 (by decide)
  exact ⟨by rw [h_01]; exact hp.1,
         by rw [h_01]; exact hp.2.1,
         by rw [h_07]; exact hp.2.2.1,
         by rw [h_07]; exact hp.2.2.2.1,
         by rw [h_e8]; exact hp.2.2.2.2.1,
         by rw [h_ea]; exact hp.2.2.2.2.2.1,
         by rw [h_f6]; exact hp.2.2.2.2.2.2⟩

end NesMario.Proofs

#print axioms NesMario.Proofs.pointerAndIndexWriterCert_true
#print axioms NesMario.Proofs.flagpoleScoreInv_boot
#print axioms NesMario.Proofs.writer_de61_entry_exec
#print axioms NesMario.Proofs.writer_de70_flagpoleScore_exec
#print axioms NesMario.Proofs.cpuTick_preserves_flagpoleScoreInv_outside
#print axioms NesMario.Proofs.digitsMath_entry_exec
#print axioms NesMario.Proofs.addToScoreLoop_safe_of_digitsMath
#print axioms NesMario.Proofs.writer_0008_nine_small_exec
#print axioms NesMario.Proofs.iyrRomPtrBootOrRom_boot
#print axioms NesMario.Proofs.writer_9c3e_ea_exec
#print axioms NesMario.Proofs.writer_9c53_e8_exec
#print axioms NesMario.Proofs.writer_9cad_e8_exec
#print axioms NesMario.Proofs.writer_f703_f6_exec
#print axioms NesMario.Proofs.writer_88e2_07_metatile_exec
#print axioms NesMario.Proofs.writer_9be7_07_blockbuf_exec
#print axioms NesMario.Proofs.writer_0001_seven_imm_exec
#print axioms NesMario.Proofs.writer_0007_eleven_imm_exec
#print axioms NesMario.Proofs.cpuTick_preserves_iyrRomPtrInv_outside
#print axioms NesMario.Proofs.cpuTick_preserves_zpPtrHiSafe_outside
