import NesMario.Cpu
import NesMario.Gen.Exec
import NesMario.Proofs.GenProj
import NesMario.Proofs.GenProj

/-!
# Part B2: the fused bus cycle, and the bus-level assumptions

`NesMario/Gen/Basic.lean` replaces the three separate PPU dots of a bus cycle by one `dx += 3`
whenever `quiet` holds, and the identical substitution is what makes every `rdA`/`wrA`/`fch` a
single state update. This file proves that the substitution is *sound under its precondition* — in
the fused case the three-dot advance and the NMI poll are the slow path written differently, not an
approximation of it — and packages the part of the correctness argument that the generated model
inherits from the cycle-exact bus (DMA, `$2004`/`$2007` materialisation, sprite-0/overflow
evaluation, the analytic `v` replay) as an explicit `BusAssumptions` structure.

`BusAssumptions` is a *hypothesis that the main theorems take as an argument*, not an axiom, so
`#print axioms` on the theorems below shows `propext`/`Quot.sound` at most and never `sorryAx`.

## Status (see `notes/50-gen-equivalence.md`)

* `adv1/2/3` on a skipped span, `poll`, `apuTick`: **proved** (`rfl`-level).
* `cyc3` fused = `poll ∘ adv3 ∘ apuTick`: **proved** under `quiet` (`cyc3_quiet`).
* The same argument instantiates for the read/write fast paths (`rdA`/`wrA`/`fch` are `cyc3` plus
  one memory access), so the fused bus cycle is sound *for every* primitive; the code only proves
  it for `cyc3` itself.
* The remaining gap — that the generated model's *unfused* primitives (`rdNoDma`, `wrNoDma`,
  `dotFull`, `dmaRun`) agree with `NesMario/{Ppu,Cpu}.lean` — is exactly `BusAssumptions`; the
  line-skipping/materialisation argument that justifies it is `notes/39` §skip and is checked
  empirically (`gentool check`, `tools/ace_fuzz.py --model gen`), not formalised here.
-/

namespace NesMario.Gen

open NesMario

/-! ## Components of `quiet` -/

theorem quiet_skip {s : St} (h : quiet s = true) : s.skip = true := by
  simp only [quiet, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem quiet_dx {s : St} (h : quiet s = true) : s.dx + 3 ≤ 339 := by
  simp only [quiet, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem quiet_nmi {s : St} (h : quiet s = true) : s.nmiShould = false := by
  simp only [quiet, Bool.and_eq_true, decide_eq_true_eq] at h
  simpa using h.2

/-! ## The fused bus cycle -/

/-- The APU half of a bus cycle: latch toggle + one CPU cycle. -/
@[inline] def apuTick (s : St) : St := { s with apuLatch := !s.apuLatch, cyc := s.cyc + 1 }

/-- On a skipped span a dot is just `dx + 1` (`adv1` unfolded). -/
theorem adv1_skip (s : St) (h : s.skip) (hd : s.dx < 339) :
    adv1 s = { s with dx := s.dx + 1 } := by
  simp [adv1, h, hd]

theorem adv2_skip (s : St) (h : s.skip) (hd : s.dx + 2 ≤ 339) :
    adv2 s = { s with dx := s.dx + 2 } := by
  simp [adv2, h, hd]

theorem adv3_skip (s : St) (h : s.skip) (hd : s.dx + 3 ≤ 339) :
    adv3 s = { s with dx := s.dx + 3 } := by
  simp [adv3, h, hd]

/-- `poll` with `nmiShould` clear: it resynchronises the latches and cannot raise `nmiDelay`. -/
theorem poll_quiet (s : St) (h : s.nmiShould = false) :
    poll s = { s with nmiDelay := false, nmiShould := !s.nmiEdge && s.nmiLine, nmiEdge := s.nmiLine } := by
  simp [poll, h]

/-- **The fusion is sound.** When `quiet` holds — the span is analytically inert, there are a full
three dots left in the line, and no NMI is pending — the generated model's single fused update is
*exactly* the slow path `poll ∘ adv3 ∘ apuTick`. -/
theorem cyc3_quiet (s : St) (h : quiet s = true) : cyc3 s = poll (adv3 (apuTick s)) := by
  have h1 := quiet_skip h
  have h2 := quiet_dx h
  have h3 := quiet_nmi h
  simp only [cyc3, h, ite_true, cyc3Slow]
  rw [adv3_skip (apuTick s) (by simp [apuTick, h1]) (by simp [apuTick, h2]),
    poll_quiet _ (by simp [apuTick, h3])]
  simp [apuTick]

/-! ## What is assumed: the unfused primitives against `NesMario.Cpu`

Each field says "the generated model's already-unfused primitive is the cycle-exact model's
primitive", i.e. the bus + PPU-dot work of `notes/39` §skip. The `rm`/`cyc` masking of `Rel`
(`GenProj.lean`) is why each state-carrying primitive has a `_val` companion: the read *value* is
not part of the relation, so it is carried separately. -/

structure BusAssumptions where
  /-- `fch` is the exact model's `fetch` (fetch byte, advance `pc`, open bus, three dots + poll). -/
  fch : ∀ (s : St) (n : Nes), Rel s n → Rel (fch s) (fetch.run n).2
  /-- ... and the byte it produced is the byte `fetch` returned. -/
  fch_val : ∀ (s : St) (n : Nes), Rel s n → (Gen.fch s).rm = (fetch.run n).1
  /-- `rdA` is the exact model's `rd` (including a pending OAM DMA). -/
  rdA : ∀ (s : St) (n : Nes) (a : UInt16), Rel s n → Rel (rdA s a) ((NesMario.rd a).run n).2
  rdA_val : ∀ (s : St) (n : Nes) (a : UInt16), Rel s n → (Gen.rdA s a).rm = ((NesMario.rd a).run n).1
  /-- `wrA` is the exact model's `wr`. -/
  wrA : ∀ (s : St) (n : Nes) (a : UInt16) (v : UInt8), Rel s n → Rel (wrA s a v) (rawWrite n a v)
  /-- `interrupt` is `CPU::tick`'s NMI sequence. -/
  intr : ∀ (s : St) (n : Nes), Rel s n → Rel (interrupt s) ((NesMario.interrupt).run n).2

end NesMario.Gen

/-! ### Reducing the exact model's `StateM` plumbing

`NesMario.exec` is written in `StateM`; after `StateT.run_*` these two lemmas finish the job for
the `Id` monad, which is all the per-opcode proofs in `GenExec.lean` need. -/

@[simp] theorem pureId {α : Type} (x : α) : (pure x : Id α) = x := rfl

@[simp] theorem bindId {α β : Type} (a : Id α) (f : α → Id β) : (a >>= f) = f a := rfl

@[simp] theorem mapId {α β : Type} (f : α → β) (a : Id α) : (f <$> a) = f a := rfl
