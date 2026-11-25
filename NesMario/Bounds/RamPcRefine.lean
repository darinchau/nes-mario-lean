/-
  RamPcRefine.lean - the *reduction* that turns the weaker no-ACE oracle `W` into a finite
  avoidance statement over the dispatch enumeration of `DispatchRam.lean`.

  `DispatchRam.lean` enumerates the RAM successors of `jmp ($0006)` (18 sites x 128 dispatch
  values -> 333 addresses).  This file proves that this enumeration is *all* a W-proof needs for
  dispatch-driven control flow:

    `W_iff_avoids`   W on a trace  <->  the trace avoids `allRamPcs`   (under the dispatch-map
                                                                        premise `hcov`)
    `W_eq_false_of_mem`  the forward direction needs no premise at all: one member of
                         `allRamPcs` in the trace already refutes W
    `avoid_of_parts`     avoiding the eight page classes avoids `allRamPcs`
    `page7_in_cleared_band`, `page1_in_stack_band`  the class invariants a proof will use
    `sC88F_ramPcs_subset`  the narrowest site (`Enemy_ID-$14`) has exactly four RAM successors

  What is *not* here: `hcov` itself (that every RAM pc in a real run comes from a dispatch, i.e.
  no RTS/BRK can synthesise a RAM pc) and the per-address invariants (which bytes are at those
  addresses).  Those are catalogued in `notes/60-pc-not-in-ram.md` §5.
-/
import NesMario.Bounds.DispatchRam

namespace NesMario.Dispatch

/-- Mirror-collapsed address of a pc in `$0000-$1FFF` (RAM is 2 KiB, mirrored four times). -/
def eff (pc : Nat) : Nat := pc % 0x800

theorem eff_lt (pc : Nat) : eff pc < 0x800 := Nat.mod_lt _ (by decide)

/-- Every forbidden successor is RAM (`allRamPcs_lt`), so membership in `allRamPcs` *is* a
    W-violation - no side conditions. -/
theorem ram_of_mem_allRamPcs {pc : Nat} (h : pc ∈ allRamPcs) : inRam pc = true := by
  have hlt : pc < 0x2000 := mem_of_allLt allRamPcs_lt pc h
  rw [inRam_iff]
  exact hlt

/-- Forward direction, unconditionally: a single member of `allRamPcs` in the trace refutes `W`.
    This is the direction a regression test uses (a poked movie that reaches `$00A9` must report
    `W = false`). -/
theorem W_eq_false_of_mem {tr : List Nat} {pc : Nat} (hpc : pc ∈ tr)
    (hmem : pc ∈ allRamPcs) : W tr = false := by
  cases h : W tr with
  | false => rfl
  | true =>
    exfalso
    have hb := (List.all_eq_true.mp h) pc hpc
    cases hin : inRam pc with
    | true => rw [hin] at hb; exact absurd hb (by decide)
    | false => rw [ram_of_mem_allRamPcs hmem] at hin; exact absurd hin (by decide)

/-- **The reduction.**  `W` holds on a trace exactly when the trace avoids `allRamPcs`, provided
    every RAM pc of the trace is a dispatch successor (`hcov`).  So proving "no ACE" for
    dispatch-driven control flow reduces to 333 concrete addresses, split into eight page
    classes by `avoid_of_parts`. -/
theorem W_iff_avoids (tr : List Nat)
    (hcov : ∀ pc ∈ tr, inRam pc = true → pc ∈ allRamPcs) :
    W tr = true ↔ ∀ pc ∈ tr, pc ∉ allRamPcs := by
  constructor
  · intro h pc hpc hmem
    have hfalse := W_eq_false_of_mem hpc hmem
    rw [h] at hfalse
    exact absurd hfalse (by decide)
  · intro h
    rw [W, List.all_eq_true]
    intro pc hpc
    cases hin : inRam pc with
    | false => rfl
    | true => exact absurd (hcov pc hpc hin) (h pc hpc)

/-- Directed form: avoiding `allRamPcs` is enough for `W`. -/
theorem W_of_avoids (tr : List Nat)
    (hcov : ∀ pc ∈ tr, inRam pc = true → pc ∈ allRamPcs)
    (h : ∀ pc ∈ tr, pc ∉ allRamPcs) : W tr = true :=
  (W_iff_avoids tr hcov).mpr h

/-- Avoiding the eight page classes avoids `allRamPcs`: this is what lets the class proofs
    (§5.2 of the note) be carried out one page at a time. -/
theorem avoid_of_parts {pc : Nat}
    (h0 : pc ∉ allRamPcs_p0) (h1 : pc ∉ allRamPcs_p1) (h2 : pc ∉ allRamPcs_p2)
    (h3 : pc ∉ allRamPcs_p3) (h4 : pc ∉ allRamPcs_p4) (h5 : pc ∉ allRamPcs_p5)
    (h6 : pc ∉ allRamPcs_p6) (h7 : pc ∉ allRamPcs_p7) : pc ∉ allRamPcs := by
  intro hmem
  rcases allRamPcs_parts_mem pc hmem with h | h | h | h | h | h | h | h
  · exact h0 h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · exact h5 h
  · exact h6 h
  · exact h7 h

/-- Page 7 class invariant: every page-7 successor lies in the `$700-$7FF` band that the NMI
    clear loop zeroes (`notes/55` §4), so the byte found there by a healthy frame is `$00` -
    i.e. `BRK`, which vectors to `$FFF0` *data*, not to writable code. -/
theorem page7_in_cleared_band {pc : Nat} (h : pc ∈ allRamPcs_p7) :
    0x700 ≤ eff pc ∧ eff pc ≤ 0x7FF := by
  have hb := (List.all_eq_true.mp allRamPcs_p7_band) pc h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
  simpa [eff] using hb

/-- Page 1 class invariant: every page-1 successor is in the stack page, i.e. its byte is one a
    `jsr`/`brk`/`pha` could have written - the only class where the executed byte can be a
    *return address* rather than a game variable. -/
theorem page1_in_stack_band {pc : Nat} (h : pc ∈ allRamPcs_p1) :
    0x100 ≤ eff pc ∧ eff pc ≤ 0x1FF := by
  have hb := (List.all_eq_true.mp allRamPcs_p1_band) pc h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
  simpa [eff] using hb

/-- The narrowest site in the ROM: `Enemy_ID-$14` has exactly four RAM successors. -/
theorem sC88F_ramPcs_eq : sC88F_ramPcs = [0x00A9, 0x03D0, 0x0747, 0x16B5] := rfl

theorem sC88F_ramPcs_len : sC88F_ramPcs.length = 4 := by decide

/-- Membership form, for the per-address invariant proof that follows the enumeration. -/
theorem sC88F_ramPcs_subset {pc : Nat} (h : pc ∈ sC88F_ramPcs) :
    pc = 0x00A9 ∨ pc = 0x03D0 ∨ pc = 0x0747 ∨ pc = 0x16B5 := by
  rw [sC88F_ramPcs_eq] at h
  simpa using h

end NesMario.Dispatch
