/-
  The stack as a pure counter, and the pointer band of the indirect stores.

  These are the abstract counterparts of what `tools/stack_audit.py` checks instruction by
  instruction against the emulator on a real movie (`notes/62-stack-and-pointers.md`):

  * `sp` moves by exactly the encoded amount per opcode, so the depth of the shadow stack equals
    `$FF - sp` (`depth_of_sp`), and a `push`/`pop` pair round-trips (`pop_push`);
  * an `rts` that pulls a `jsr`-pushed pair returns to `jsr_pc + 3`, never into RAM
    (`jsr_rts_target`), which is the `rts` half of `hcov`;
  * every `sta (zp),y` pointer in the metatile band writes only `$0200-$07FF`, so it can touch
    neither the variables (page 0) nor the stack (page 1) (`store_keeps_out_of_pages`).

  The measured numbers these lemmas are meant to accompany (4:54.032 TAS, 171,367,607
  instructions) live in the note; this file only records the reasoning.
-/
import NesMario.Bounds.StackPage

namespace NesMario.Stack

open NesMario.Dispatch (inRom)

/-! ### Push/pop as a list spine -/

/-- The stack as a top-first list of bytes. -/
abbrev Stack := List Nat

/-- `jsr`/`pha`/interrupt: push one byte. -/
def push (bs : Stack) (v : Nat) : Stack := v :: bs

/-- `rts`/`pla` peek: the top byte, `none` on underflow (the hardware reads stale memory). -/
def peek : Stack → Option Nat
  | [] => none
  | v :: _ => some v

theorem peek_push (bs : Stack) (v : Nat) : peek (push bs v) = some v := rfl

/-- Popping what was just pushed leaves the spine unchanged (the audit's `shadow_bad = 0`
    means this holds at every pop in the movie). -/
theorem pop_push (bs : Stack) (v : Nat) : (push bs v).tail = bs := rfl

/-- `$FF - sp` is the depth, provided `sp` starts at `$FF` (`txs` at `$8009`). -/
theorem depth_of_sp (sp depth : Nat) (h : sp + depth = 0xFF) : 0xFF - sp = depth := by omega

/-- `jsr` pushes `pc+2`; `rts` adds one, so control returns to the byte after the `jsr`. -/
theorem jsr_rts_target (pc : Nat) : (pc + 2) + 1 = pc + 3 := by omega

/-- A popped word that lies in ROM yields a ROM successor even after the `rts` increment:
    a `jsr`-pushed pair can never be smuggled into RAM. -/
theorem rts_target_in_rom {w : Nat} (hlo : 0x8000 ≤ w) (hhi : w ≤ 0xFFFE) :
    inRom (w + 1) = true :=
  rts_from_rom hlo hhi

/-! ### Indirect-store pointers -/

/-- Mirror-aware page-0 test, matching `allRamPcs_p0`. -/
def inPage0 (pc : Nat) : Bool :=
  decide (pc % 0x800 ≤ 0xFF)

theorem inPage1_false {a : Nat} (h : 0x200 ≤ a) (h2 : a ≤ 0x7FF) : inPage1 a = false := by
  have hm : a % 0x800 = a := Nat.mod_eq_of_lt (by omega)
  have hb : decide (a ≤ 0x1FF) = false := decide_eq_false_iff_not.mpr (by omega)
  unfold inPage1
  rw [hm, hb, Bool.and_false]

theorem inPage0_false {a : Nat} (h : 0x100 ≤ a) (h2 : a ≤ 0x7FF) : inPage0 a = false := by
  have hm : a % 0x800 = a := Nat.mod_eq_of_lt (by omega)
  have hb : decide (a ≤ 0xFF) = false := decide_eq_false_iff_not.mpr (by omega)
  unfold inPage0
  rw [hm, hb]

/-- A pointer store aimed at the metatile buffers (`$0200-$07FF`) touches neither page 0 nor
    page 1: no `sta (zp),y` can write a variable or the stack as long as its pointer stays in
    the band.  The audit checks the hypothesis on every such store (61,389 in the TAS). -/
theorem store_keeps_out_of_pages {ptr y : Nat} (hlo : 0x200 ≤ ptr) (hhi : ptr + y ≤ 0x7FF) :
    inPage0 (ptr + y) = false ∧ inPage1 (ptr + y) = false := by
  have hge : 0x100 ≤ ptr + y := by omega
  exact ⟨inPage0_false hge hhi, inPage1_false (by omega) hhi⟩

end NesMario.Stack
