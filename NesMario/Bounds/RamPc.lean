/-
  RamPc.lean - "pc in RAM" as a *weaker, cheaper* no-ACE obligation (notes/56-pc-not-in-ram.md).

  notes/55-no-ace-scoping.md splits "no ACE" into two runtime oracles over the executed pc
  sequence:

    W  no executed pc is in RAM, i.e. every pc satisfies `inRam pc = false`;
    S  every executed pc is the *start* of an instruction (no wild control flow).

  W is strictly weaker than S:

  * an off-table entry such as `$D3A2` at site `$D2E5` (one past a four-entry table, whose two
    bytes happen to spell the next routine) is a ROM address, so W holds while S fails;
  * a jump into the middle of an instruction is likewise fine for W;
  * anything W misses is *not* self-modifying: `$2000-$7FFF` (PPU/APU/cartridge space) and
    `$FF00+`-style ROM interiors are unwritable, so W's blind spot is "running garbage", not
    "running bytes the game wrote".

  Hence `W_of_S` below: every trace that satisfies S satisfies W, so a W-proof can underwrite a
  no-ACE claim wherever S is unavailable or too expensive.

  The arithmetic content of W at the only indirect jump in the ROM (`jmp ($0006)` in
  `JumpEngine`, $8E04-$8E16) is one inequality: the successor is `target lo hi = lo + 256*hi`
  for two bytes read out of ROM, so **pc lands in RAM exactly when the high byte is `< $20`**
  (`target_ram_iff_hi`) - the `$80` boundary is the wider "left the ROM" class.  A wild store that makes the table read `$00` for the high byte
  therefore sends pc to page 0 at address `lo` - the classic self-referential ACE shape
  (`target_ram_hi_zero`).
-/
import NesMario.Bounds.Dispatch

namespace NesMario.Dispatch

/-- `pc` inside the 2 KiB of RAM ($0000-$07FF) or its mirrors ($0800-$1FFF). -/
def inRam (pc : Nat) : Bool := pc < 0x2000

theorem inRam_iff (pc : Nat) : inRam pc = true ↔ pc < 0x2000 := by
  simp [inRam]

/-- The one inequality that decides W at the dispatch: `pc = lo + 256*hi` is in RAM
    ($0000-$1FFF, 32 pages) iff the high byte is below `$20`.  Note `$20 ≤ hi < $80` is
    `$2000-$7FFF`, which W does *not* flag: PPU/APU/cartridge space is unwritable, so it is
    "not ACE" even though S rejects it too. -/
theorem target_ram_iff_hi (lo hi : Nat) (hlo : lo < 256) (hhi : hi < 256) :
    inRam (target lo hi) = true ↔ hi < 32 := by
  unfold inRam target
  rw [decide_eq_true_eq]
  omega

/-- Contrapositive form: a high byte of `$20`-or-more always leaves RAM. -/
theorem target_not_ram_of_hi_ge (lo hi : Nat) (hlo : lo < 256) (hhi : hi < 256)
    (h : 32 ≤ hi) : inRam (target lo hi) = false := by
  unfold inRam target
  rw [decide_eq_false_iff_not]
  omega

/-- The ACE-critical case: a high byte of `$00` puts pc at page-0 address `lo`. -/
theorem target_ram_hi_zero (lo : Nat) (hlo : lo < 256) : inRam (target lo 0) = true := by
  rw [target_ram_iff_hi lo 0 hlo (by decide)]
  decide

/-- Page 7 (the NMI's `$0700-$07FF` band from notes/55) *is* RAM, so a dispatch target in
    page 7 would satisfy `inRam`; the band argument alone cannot rule that out. -/
theorem target_ram_page7 (lo : Nat) (hlo : lo < 256) : inRam (target lo 7) = true := by
  rw [target_ram_iff_hi lo 7 hlo (by decide)]
  decide

/-- RAM and ROM are disjoint, so W implies the first half of the S-oracle's target set. -/
theorem inRam_imp_not_inRom (pc : Nat) (h : inRam pc = true) : inRom pc = false := by
  rw [inRam_iff] at h
  unfold inRom
  rw [Bool.and_eq_false_iff]
  left
  rw [decide_eq_false_iff_not]
  omega

/-- `W tr`: no pc of the run is in RAM (the weaker no-ACE oracle). -/
def W (tr : List Nat) : Bool := tr.all (fun pc => !inRam pc)

/-- `S starts tr`: every pc of the run is the start of an instruction (the full no-ACE oracle). -/
def S (starts : Nat → Bool) (tr : List Nat) : Bool := tr.all starts

/-- **W is weaker than S.** Any run whose pcs are all instruction starts, and whose instruction
    starts are ROM addresses, satisfies the RAM-pc oracle. -/
theorem W_of_S (starts : Nat → Bool) (hst : ∀ pc, starts pc = true → inRam pc = false)
    (tr : List Nat) (h : S starts tr = true) : W tr = true := by
  simp only [S, List.all_eq_true] at h
  simp only [W, List.all_eq_true]
  intro pc hpc
  rw [hst pc (h pc hpc)]
  rfl

/-- The reverse implication fails, which is exactly why W is cheaper: a ROM pc that is not an
    instruction start satisfies W and violates S.  (Stated for the `$D3A2` off-table entry of
    site `$D2E5` - the fifth index of a four-byte-pair table, which spells the next routine.) -/
theorem W_not_S (starts : Nat → Bool) (h1 : inRam 0xD3A2 = false)
    (h2 : starts 0xD3A2 = false) : W [0xD3A2] = true ∧ S starts [0xD3A2] = false := by
  refine ⟨?_, ?_⟩
  · simp [W, h1]
  · simp [S, h2]

end NesMario.Dispatch
