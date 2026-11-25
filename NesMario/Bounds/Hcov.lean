/-
  `hcov` (notes/63): the premise that turns "the dispatch is exploitable" into "the ROM writes
  code into RAM".  Stated over a trace so it can be checked against a run, and tied to `W`:

    HCov tr  :=  ∀ pc ∈ tr, inRam pc = true → pc ∈ allRamPcs

  The runtime audit (`tools/pc_audit.py`, 4:54.032 TAS) checks the strictly stronger statement
  `tr.filter inRam = []`, so for that movie `HCov` needs no argument (`HCov_of_no_ram_pc`).
  `HCov` matters for the all-inputs proof, where a RAM pc can only come from the dispatch.
-/
import NesMario.Bounds.RamPcRefine

namespace NesMario.Dispatch

/-- Every RAM pc in the trace is a `jmp ($0006)` successor, i.e. a member of `allRamPcs`. -/
def HCov (tr : List Nat) : Prop :=
  ∀ pc ∈ tr, inRam pc = true → pc ∈ allRamPcs

theorem HCov_iff (tr : List Nat) :
    HCov tr ↔ ∀ pc ∈ tr, inRam pc = true → pc ∈ allRamPcs :=
  Iff.rfl

/-- The RAM part of a trace is a sub-list of the enumerated successor set. -/
theorem HCov_filter {tr : List Nat} (h : HCov tr) :
    subset (tr.filter (fun pc => inRam pc)) allRamPcs = true := by
  rw [subset, List.all_eq_true]
  intro pc hpc
  exact List.contains_iff_mem.mpr
    (h pc (List.mem_filter.mp hpc).1 (List.mem_filter.mp hpc).2)

/-- An empty RAM part is the audit's `ram=0`; it implies `hcov` vacuously. -/
theorem HCov_of_no_ram_pc {tr : List Nat} (h : ∀ pc ∈ tr, inRam pc = false) : HCov tr := by
  intro pc hpc hram
  rw [h pc hpc] at hram
  exact False.elim (Bool.false_eq_true.mp hram)

/-- `W` from `hcov` plus avoidance of the enumerated set - this is `W_of_avoids` in the
    vocabulary of notes/63. -/
theorem W_of_HCov {tr : List Nat} (hcov : HCov tr)
    (havoid : ∀ pc ∈ tr, pc ∉ allRamPcs) : W tr = true :=
  W_of_avoids tr hcov havoid

/-- Conversely, a member of `allRamPcs` anywhere in the trace kills `W` outright. -/
theorem W_false_of_HCov_mem {tr : List Nat} {pc : Nat} (hpc : pc ∈ tr)
    (hmem : pc ∈ allRamPcs) : W tr = false :=
  W_eq_false_of_mem hpc hmem

end NesMario.Dispatch
