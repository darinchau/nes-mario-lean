import NesMario.Proofs.StackStepClosure
import NesMario.Proofs.DispatchGuards

/-!
# Joint Dispatch & Global Stack Closure (`DispatchClosure`)

Bridges Side A (`NesMario.Proofs.StackStepClosure`) and Side B (`NesMario.Proofs.DispatchGuards`):
- `guard_bdb1_of_stackClosure`: discharges `2 ≤ n.s.toNat` and `n.ram.size = 2048` in `guard_bdb1_exec`
  directly from `StackClosureInv` (`stackClosureInv_sp_ge_dc`).
- `stackClosure_preserves_071F_outside` / `stackClosure_step_preserves_071F_outside`: composes global
  `StackClosureInv` step preservation with `$071F` preservation outside `0x92B7`/`0x92BF` and indexed
  buffer/indirect sites.
- `dispatchSites_partition_cert` & `dispatchSafe_of_ten_and_eight`: kernel-checked partition of all
  `18` `JumpEngine` `dispatchSites` into the `10` guarded/data-driven sites (`checkedDispatchSites`)
  and the `8` mode/state RAM sites (`eightModeDispatchSites`).
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace NesMario.Proofs

open NesMario NesMario.Static NesMario.Bounds

/-- The 8 global mode / state RAM `JumpEngine` dispatch sites not covered by `checkedDispatchSites`. -/
def eightModeDispatchSites : List (UInt16 × Nat) :=
  [(0x8215, 4), (0x8234, 4), (0x83A3, 5), (0x856A, 15),
   (0x921B, 3), (0xAEDF, 4), (0xB04C, 13), (0xB34E, 4)]

/-- Kernel certificate partitioning all `18` `dispatchSites` cleanly into the `10` `checkedDispatchSites`
and the `8` `eightModeDispatchSites`. -/
theorem dispatchSites_partition_cert :
    (dispatchSites.toList.all (fun p =>
      checkedDispatchSites.contains p || eightModeDispatchSites.contains p) &&
     eightModeDispatchSites.length == 8 &&
     checkedDispatchSites.length == 10 &&
     dispatchSites.size == 18) = true := by
  native_decide

/-- Reduces `DispatchSafe n` across all `18` `dispatchSites` to separate bounds for the `10`
guarded/data-driven sites (`checkedDispatchSites`) and the `8` mode/state sites (`eightModeDispatchSites`). -/
theorem dispatchSafe_of_ten_and_eight (n : Nes)
    (h10 : ∀ site len, (site, len) ∈ checkedDispatchSites → n.pc = site → n.a.toNat < len)
    (h8 : ∀ site len, (site, len) ∈ eightModeDispatchSites → n.pc = site → n.a.toNat < len) :
    DispatchSafe n := by
  intro len hmem
  have hcert := dispatchSites_partition_cert
  simp only [Bool.and_eq_true] at hcert
  have hall := List.all_eq_true.mp hcert.1.1.1 (n.pc, len) hmem
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hall
  rcases hall with hc | he
  · exact h10 n.pc len hc rfl
  · exact h8 n.pc len he rfl

/-- Discharges `guard_bdb1_exec`'s RAM-size and SP headroom (`2 ≤ n.s.toNat`) hypotheses directly from
`StackClosureInv n` (`stackClosureInv_sp_ge_dc`). -/
theorem guard_bdb1_of_stackClosure (n : Nes) (h : StackClosureInv n)
    (hc : LocalClean n) (hpc : n.pc = 0xBDB1) :
    ∃ k, 1 ≤ k ∧ k ≤ 68 ∧
      let m := Bounds.tickN k n
      LocalClean m ∧ m.s = n.s ∧ m.ram.size = 2048 ∧
      (m.pc = 0xBDE7 ∨ (m.pc = 0xBDBD ∧ m.a.toNat < 9)) := by
  have hsp := stackClosureInv_sp_ge_dc n h
  exact guard_bdb1_exec n hc hpc h.1.2.1 (by omega)

/-- Composes `StackClosureInv` with `$071F` preservation outside `0x92B7`, `0x92BF`, and indexed
page-`$06`/indirect store targets hitting `$071F`. -/
theorem stackClosure_preserves_071F_outside (n : Nes) (h : StackClosureInv n)
    (hne1 : n.pc ≠ 0x92B7) (hne2 : n.pc ≠ 0x92BF)
    (hidx : n.pc ∈ w071fIndexedSites ∨ n.pc ∈ highStackIywSites →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → (ta &&& 0x7FF).toNat ≠ 0x71F) :
    (NesMario.cpuTick.run n).snd.ram.get! 0x71F = n.ram.get! 0x71F :=
  cpuTick_preserves_071F_outside n h.1 hne1 hne2 hidx

/-- Preserves `StackClosureInv` alongside `$071F` across a `cpuTick` outside `0x92B7`/`0x92BF`
and non-hitting indexed sites under `ReducedStepSide`. -/
theorem stackClosure_step_preserves_071F_outside (n : Nes) (h : StackClosureInv n)
    (hs : ReducedStepSide n) (hne1 : n.pc ≠ 0x92B7) (hne2 : n.pc ≠ 0x92BF)
    (hidx : n.pc ∈ w071fIndexedSites ∨ n.pc ∈ highStackIywSites →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → (ta &&& 0x7FF).toNat ≠ 0x71F) :
    StackClosureInv (NesMario.cpuTick.run n).snd ∧
    (NesMario.cpuTick.run n).snd.ram.get! 0x71F = n.ram.get! 0x71F :=
  ⟨stackClosureInv_cpuTick n h hs, stackClosure_preserves_071F_outside n h hne1 hne2 hidx⟩

end NesMario.Proofs

#print axioms NesMario.Proofs.dispatchSites_partition_cert
#print axioms NesMario.Proofs.dispatchSafe_of_ten_and_eight
#print axioms NesMario.Proofs.guard_bdb1_of_stackClosure
#print axioms NesMario.Proofs.stackClosure_preserves_071F_outside
#print axioms NesMario.Proofs.stackClosure_step_preserves_071F_outside
