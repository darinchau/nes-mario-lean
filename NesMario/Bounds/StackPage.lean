/-
  The `$0100-$01FF` stack page: page 1 of the eight classes that `allRamPcs` splits into
  (see `NesMario/Bounds/DispatchRam.lean`, `allRamPcs_p1`).

  Why this page is special: `tools/stack_census.py` scans every instruction of
  `decompiled.html` and finds

  * **0** direct stores into `$0100-$01FF` (`sta/stx/sty/inc/dec/asl/lsr/rol/ror $01xx`);
  * **0** other instructions that even name a `$01xx` operand;
  * `txs` exactly once, at `$8009` (the reset entry, `ldx #$FF ; txs`, so `sp := $FF`);
  * `php` 0, `plp` 0, `brk` 0, `tsx` 0;
  * `rti` exactly once, at `$8181` (the NMI exit);
  * 8 indirect stores (`sta ($00),y` at `$871C`, `sta ($06),y` at `$94F7 $B9B5 $BD4B $BE35
    $BEF4 $DE20 $E007`);
  * `pha` 75, `pla` 61, `jsr` 489, `rts` 207.

  So every byte of the stack page is either a pushed return address (`jsr`), a pushed
  accumulator (`pha`), or stale from one of those, **except** the cold clear: `InitializeMemory`
  (`$90CC-$90E6`) walks pages `$07..$00` through the `$06:$07` pointer and writes `$0100-$015F`
  on the way, skipping `$0160-$01FF` (`cpy #$60 / bcs SkipByte`).  Its skip logic is exactly what
  keeps the reserved top of the page out of the clear, and the measured stack depth (25 pushes,
  see `notes/62-stack-and-pointers.md`) never reaches `$0160`.

  There is no code that writes the page as data. That is what makes a page-1 wild pc a
  *control-flow* accident (`rts`/`rti` reading a data word, or `brk` on a cleared `$00` byte)
  rather than a place to plant code.

  This file records the parts of that argument that are arithmetic, so the remaining
  obligation is exactly the content invariant ("which byte is at which `sp`") and the
  `$06:$07` aliasing noted in `notes/61-stack-page.md`.
-/
import NesMario.Bounds.RamPc

namespace NesMario.Stack

open NesMario.Dispatch (inRom)

/-! ### Stack pointer arithmetic -/

/-- `sp` value the reset code loads (`ldx #$FF ; txs` at `$8007-$8009`), so `sp = $FF` before the
    first `jsr`.  Confirmed by `tools/stack_audit.py` on the 4:54.032 TAS: `max_sp = $FF`,
    `min_sp = $E6`, i.e. the deepest chain is 25 pushes. -/
def spInit : Nat := 0xFF

theorem spInit_lt : spInit < 0x100 := by decide

/-! Any `sp` value is a byte, so the four readable slots stay inside the page (the band lemma
    below is stated for an arbitrary `sp`, which is what the proofs need). -/

/-! ### The four stack bytes a subroutine can read -/

/-- Byte `k` (`0..3`) of the stack window at `sp`, i.e. `$0100 + sp + k` with 8-bit wrap. -/
def stackByte (sp k : Nat) : Nat := 0x100 + (sp + k) % 0x100

theorem stackByte_ge (sp k : Nat) : 0x100 ≤ stackByte sp k := by
  unfold stackByte
  omega

theorem stackByte_lt (sp k : Nat) : stackByte sp k < 0x200 := by
  unfold stackByte
  have h : (sp + k) % 0x100 < 0x100 := Nat.mod_lt _ (by decide)
  omega

/-- Stack addresses are already below the `$0800` mirror, so the mirror-aware page test sees
    them unchanged. -/
theorem stackByte_mod (sp k : Nat) : stackByte sp k % 0x800 = stackByte sp k :=
  Nat.mod_eq_of_lt (by have := stackByte_lt sp k; omega)

/-- The band statement that `allRamPcs_p1_band` states for the dispatch set. -/
theorem stackByte_band (sp k : Nat) :
    0x100 ≤ stackByte sp k % 0x800 ∧ stackByte sp k % 0x800 ≤ 0x1FF := by
  rw [stackByte_mod]
  have hlt := stackByte_lt sp k
  have hge := stackByte_ge sp k
  omega

/-- Mirror-aware "is this a page-1 address" test, matching `allRamPcs_p1`. -/
def inPage1 (pc : Nat) : Bool :=
  decide (0x100 ≤ pc % 0x800) && decide (pc % 0x800 ≤ 0x1FF)

theorem stackByte_inPage1 (sp k : Nat) : inPage1 (stackByte sp k) = true := by
  unfold inPage1
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact stackByte_band sp k

/-- The four bytes `rts`/`rti` can pull from, as a list (for `rts` the word is `k,k+1`;
    for `rti` it is `k+1,k+2` after the status byte at `k`). -/
def stackWindow (sp : Nat) : List Nat :=
  [stackByte sp 0, stackByte sp 1, stackByte sp 2, stackByte sp 3]

theorem stackWindow_inPage1 (sp : Nat) :
    (stackWindow sp).all inPage1 = true := by
  unfold stackWindow
  rw [List.all_cons, List.all_cons, List.all_cons, List.all_cons, List.all_nil,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_true]
  exact ⟨stackByte_inPage1 sp 0, stackByte_inPage1 sp 1, stackByte_inPage1 sp 2,
    stackByte_inPage1 sp 3⟩

/-! ### Why a pushed ROM address keeps control in ROM -/

/-- `rts`/`rti` add one to the pulled word.  A word that points into ROM (and is not the
    last byte) therefore yields a ROM successor: the stack cannot smuggle control into RAM
    as long as the pulled bytes are a pushed return address. -/
theorem rts_from_rom {w : Nat} (hlo : 0x8000 ≤ w) (hhi : w ≤ 0xFFFE) :
    inRom (w + 1) = true := by
  unfold inRom
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

/-- The `$FFFF` edge case, which is why `rts_from_rom` needs `w ≤ $FFFE`: `rts` adds one, so a
    word of `$FFFF` lands at `$10000`, outside ROM.  Real pushes are far below it: the highest
    `jsr` target is `$F90C`, so a pushed return address is at most `$F90E`. -/
theorem rts_ffff_wraps : inRom (0xFFFF + 1) = false := by decide

theorem jsr_top_plus_two : 0xF90C + 2 ≤ 0xFFFE := by decide

/-! ### The census, as constants a proof can cite

    The counts below are the output of `tools/stack_census.py`.  They are facts about the
    static text of the ROM, not about any particular run, so they hold for every input. -/

/-- Number of instructions that store into `$0100-$01FF` directly. -/
def stackDirectStores : Nat := 0

/-- Number of instructions that name any `$01xx` operand at all. -/
def stackOperands : Nat := 0

/-- The only `txs` in the ROM (reset). -/
def stackTxsSites : List Nat := [0x8009]

/-- The only `rti` in the ROM (NMI exit). -/
def stackRtiSites : List Nat := [0x8181]

/-- Indirect stores whose pointer could in principle be aimed at the stack page. -/
def indirectStoreSites : List Nat :=
  [0x871C, 0x94F7, 0xB9B5, 0xBD4B, 0xBE35, 0xBEF4, 0xDE20, 0xE007]

theorem stackTxsSites_eq : stackTxsSites = [0x8009] := rfl

theorem stackDirectStores_eq : stackDirectStores = 0 := rfl

/-- The pointer variables of those 8 stores are `$00:$01` and `$06:$07`.  `$06:$07` is also the
    register `JumpEngine` (`$8E16`) leaves its target in, which is the aliasing that keeps this
    from being a purely static argument (see `notes/61-stack-page.md`). -/
def indirectStorePointers : List Nat := [0x00, 0x06]

end NesMario.Stack
