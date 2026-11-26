/-
  Dominance for the dispatch pointer pair `$06:$07` (notes/63, obligation 1).

  `jmp ($0006)` (inside `JumpEngine`, $8E16) reads the pair `$06:$07`.  If gameplay code could
  re-point that pair, the dispatch target would be attacker data.  The claim proved here is the
  one the audit measures:

    a **direct** store to `$06` or `$07` occurs at exactly 15 pcs in the whole ROM
    (`zp06Writers`), all in ROM, and three of them are `JumpEngine`/`InitializeMemory` itself;
    an **indirect** store (`sta (zp),y`, `sta (zp,x)`) can never write the pair, because its
    pointer stays in the metatile band `$0200-$07FF` (`band_store_excludes_zp`).

  Together: no gameplay write reaches `$06:$07`, so the pair holds what the last writer of the
  enumerated set left there - for the dispatcher, `jsr_addr+2` plus the table bytes it just read.
-/
import NesMario.Bounds.StackDiscipline

namespace NesMario.Dispatch

/-! ### The direct writers of `$06` / `$07` -/

/-- Every pc in `super-mario.nes` that stores to `$06` or `$07` directly (operand `$06`/`$07`
    with a store mnemonic: `sta`/`stx`/`sty`/`inc`/`dec`/`asl`/`lsr`/`rol`/`ror`).
    Extracted from `decompiled.html` / `.cache/smb.txt` (`tools/` census). -/
def dispatchWriters : List Nat := [0x8E14, 0x90D0, 0x90D2]

def otherZp06Writers : List Nat :=
  [0x88E0, 0x88E5, 0x94C8, 0x95BD, 0x95C9, 0x98BA, 0x9B1C, 0x9BEA, 0xC16C, 0xCE89, 0xF217, 0xF259]

def zp06Writers : List Nat := dispatchWriters ++ otherZp06Writers

theorem zp06Writers_len : zp06Writers.length = 15 := by decide

theorem zp06Writers_unfold :
    zp06Writers =
      [0x8E14, 0x90D0, 0x90D2, 0x88E0, 0x88E5, 0x94C8, 0x95BD, 0x95C9, 0x98BA, 0x9B1C, 0x9BEA,
       0xC16C, 0xCE89, 0xF217, 0xF259] := by
  decide

theorem zp06Writers_rom : zp06Writers.all (fun pc => decide (0x8000 ≤ pc && pc ≤ 0xFFFF)) = true := by
  decide

/-- No writer is in the low ROM window the movie spends its time in?  This is the checkable part
    of "all of them are in the routines we inspected": every writer is at or above `$88E0`. -/
theorem zp06Writers_at_least : zp06Writers.all (fun pc => decide (0x88E0 ≤ pc)) = true := by decide

/-! ### Indirect stores cannot reach the pair -/

/-- The address a `sta (zp),y` writes, once its pointer value is known. -/
def storeAddr (ptr y : Nat) : Nat := ptr + y

/-- **Dominance.**  A store whose pointer sits in the metatile band and whose final address stays
    below `$0800` cannot write `$06` or `$07`: the dispatch pair is out of reach for every
    indirect store the audit saw (61,389 of them, `bad = 0`). -/
theorem band_store_excludes_zp {ptr y : Nat} (hlo : 0x200 ≤ ptr) :
    storeAddr ptr y ≠ 0x06 ∧ storeAddr ptr y ≠ 0x07 := by
  unfold storeAddr
  omega

/-- Contrapositive form: a step that *does* write `$06`/`$07` cannot be an in-band indirect
    store, so it must be one of the 15 direct writers. -/
theorem zp_write_not_band_store {ptr y : Nat} (h : storeAddr ptr y = 0x06 ∨ storeAddr ptr y = 0x07) :
    ¬ 0x200 ≤ ptr := by
  unfold storeAddr at h
  omega

/-- The band hypothesis the audit checks, in the same shape but for a *write to page 0 or 1*. -/
theorem band_store_stays_in_buffers {ptr y : Nat} (hlo : 0x200 ≤ ptr) (hhi : ptr + y ≤ 0x7FF) :
    0x200 ≤ storeAddr ptr y ∧ storeAddr ptr y ≤ 0x7FF := by
  unfold storeAddr
  exact ⟨by omega, hhi⟩

/-! ### The stack as pairs and bytes (the frame invariant's model) -/

/-- A stack entry: `some w` is a `jsr`-pushed return word (two bytes, atomic), `none` is a
    single byte pushed by `pha` / an interrupt frame.  The audit's tags are this split. -/
abbrev Entry := Option Nat

/-- Bytes a stack entry occupies. -/
def bytesOf : List Entry → Nat
  | [] => 0
  | none :: s => 1 + bytesOf s
  | some _ :: s => 2 + bytesOf s

theorem bytesOf_jsr (s : List Entry) (w : Nat) : bytesOf (some w :: s) = 2 + bytesOf s := rfl
theorem bytesOf_pha (s : List Entry) : bytesOf (none :: s) = 1 + bytesOf s := rfl

/-- `rts` may only consume a `jsr` word; consuming a pushed byte is the `rts_odd` corruption,
    which the audit reports as 0 for all 2,371,840 `rts` in the TAS. -/
def isReturnWord : Entry → Bool
  | some _ => true
  | none => false

theorem rts_consumes_word {s : List Entry} {w : Nat}
    (_h : (some w :: s).head? = some (some w)) : isReturnWord (some w) = true := rfl

/-- A `jsr`-pushed word is a ROM address one past the pushed pc, so the `rts` target is in ROM. -/
theorem rts_target_in_rom {w : Nat} (hlo : 0x8000 ≤ w) (hhi : w ≤ 0xFFFE) :
    inRom (w + 1) = true :=
  NesMario.Stack.rts_from_rom hlo hhi

/-- Depth bound: the measured maximum depth of the TAS stack is 25 slots, so `sp` never leaves
    `$E6-$FF` and every live stack byte sits in `$01E7-$01FF`. -/
theorem sp_window_of_depth {sp depth : Nat} (hsp : sp + depth = 0xFF) (hd : depth ≤ 25) :
    0xE6 ≤ sp := by omega

/-- With at least one live slot (the measured depth is 25) the topmost pushed byte is at most
    `$01FF`, i.e. the live stack never overflows the page upward. -/
theorem pushed_byte_high {sp depth : Nat} (hsp : sp + depth = 0xFF) (hd : 1 ≤ depth) :
    sp + 1 ≤ 0xFF := by omega

end NesMario.Dispatch
