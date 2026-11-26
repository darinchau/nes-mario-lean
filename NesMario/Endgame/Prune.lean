/-
# `NesMario/Endgame/Prune.lean` — dominated moves and the pad-cover lemma

This file formalises the *combinatorial* part of the game-time search in `notes/60`: why a
bounded search may replace its 256-pad alphabet by a much smaller cover, and why a move that
only burns frames can be dropped from a "shortest path" claim.

Nothing here mentions the ROM.  The two ROM facts the endgame search relies on are hypotheses
of the theorems below, measured (not proved) in `notes/60` §3-§4:

* **dilation** (§3): a Start press stops the game for 44 frames and the resume press runs one
  gameplay frame, so the paused child of a state has the same `≤ n`-step futures as the *idle*
  child; hence `Start` is a dominated move.
* **stack inertness** (§4): two states that differ only inside `$0100-$01FF` have the same
  futures, because the ROM never addresses the stack page as data; hence Up/Select are inert.
  `within_congr` below is the abstract form of that argument.
-/

namespace NesMario.Prune

variable {α β : Type}

/-- `Path step s n u`: `u` is reachable from `s` by a path of **exactly** `n` steps. -/
inductive Path (step : α → α → Prop) : α → Nat → α → Prop
  | nil (s : α) : Path step s 0 s
  | cons {s t : α} {n : Nat} {u : α} (h : step s t) (p : Path step t n u) :
      Path step s (n + 1) u

/-- `goal` is reachable from `s` within `n` steps. -/
def Within (step : α → α → Prop) (goal : α → Prop) (s : α) (n : Nat) : Prop :=
  ∃ j, j ≤ n ∧ ∃ u, Path step s j u ∧ goal u

/-- One step in front of a path. -/
theorem path_succ {step : α → α → Prop} {s u : α} {n : Nat} :
    Path step s (n + 1) u ↔ ∃ t, step s t ∧ Path step t n u := by
  constructor
  · intro h
    cases h with
    | cons hstep p => exact ⟨_, hstep, p⟩
  · rintro ⟨t, hst, p⟩
    exact Path.cons hst p

theorem within_mono {step : α → α → Prop} {goal : α → Prop} {s : α} {n m : Nat}
    (h : n ≤ m) (hn : Within step goal s n) : Within step goal s m := by
  obtain ⟨j, hj, u, p, hg⟩ := hn
  exact ⟨j, Nat.le_trans hj h, u, p, hg⟩

theorem within_here {step : α → α → Prop} {goal : α → Prop} {s : α} {n : Nat}
    (h : goal s) : Within step goal s n :=
  ⟨0, Nat.zero_le n, s, Path.nil s, h⟩

/-- The recursive characterisation of a bounded search: a goal within `k + 1` steps is either
here, or is reachable from some successor within `k` steps. -/
theorem within_succ {step : α → α → Prop} {goal : α → Prop} {s : α} {k : Nat} :
    Within step goal s (k + 1) ↔ goal s ∨ ∃ t, step s t ∧ Within step goal t k := by
  constructor
  · rintro ⟨j, hj, u, p, hg⟩
    match j, hj, p with
    | 0, _, Path.nil _ => exact Or.inl hg
    | _ + 1, hj, Path.cons hstep rest =>
        exact Or.inr ⟨_, hstep, _, Nat.succ_le_succ_iff.mp hj, _, rest, hg⟩
  · rintro (hs | ⟨t, hst, j, hj, u, p, hg⟩)
    · exact within_here hs
    · refine ⟨j + 1, Nat.succ_le_succ hj, u, ?_, hg⟩
      exact Path.cons hst p

/-- `t` is dominated by `t'`: every bounded goal-search from `t` succeeds from `t'` too. -/
def DominEq (step : α → α → Prop) (t t' : α) : Prop :=
  ∀ (goal : α → Prop) (n : Nat), Within step goal t n → Within step goal t' n

/-- **Pad-cover lemma.**  If every successor of `s` is dominated by a member of a set `S` of
successors, then a bounded search from `s` may restrict itself to `S` without losing a goal.

This is the theorem behind `bfs2 --alphabet 64` (each of the 192 Start/Select pads is covered
by its non-pause counterpart, by the dilation hypothesis) and `--alphabet 32` (Up/Select pads
are covered by the same pad with those bits clear, by stack inertness). -/
theorem within_cover {step : α → α → Prop} {goal : α → Prop} {s : α} {S : α → Prop}
    {k : Nat}
    (hcover : ∀ t, step s t → ∃ t', S t' ∧ DominEq step t t')
    (hstep : ∀ t', S t' → step s t') :
    Within step goal s (k + 1) ↔ goal s ∨ ∃ t', S t' ∧ Within step goal t' k := by
  constructor
  · intro h
    rcases within_succ.mp h with hs | ⟨t, hst, ht⟩
    · exact Or.inl hs
    · obtain ⟨t', hS, hdom⟩ := hcover t hst
      exact Or.inr ⟨t', hS, hdom goal k ht⟩
  · rintro (hs | ⟨t', hS, ht⟩)
    · exact within_succ.mpr (Or.inl hs)
    · exact within_succ.mpr (Or.inr ⟨t', hstep t' hS, ht⟩)

/-- A path transfers along a map through which `step` factors, keeping the same length. -/
theorem path_congr {f : α → β} {step : α → α → Prop} {stepβ : β → β → Prop}
    (hstep : ∀ a c, step a c ↔ stepβ (f a) (f c)) :
    ∀ {a b : α}, f a = f b → ∀ {j : Nat} {u : α},
      Path step a j u → ∃ v, Path step b j v ∧ f v = f u := by
  intro a b hab j u p
  induction p generalizing b with
  | nil s => exact ⟨b, Path.nil b, hab.symm⟩
  | @cons s t n u hst rest ih =>
      obtain ⟨v, pv, hfv⟩ := ih (b := t) rfl
      have hbt : step b t := (hstep b t).mpr (by rw [← hab]; exact (hstep s t).mp hst)
      exact ⟨v, Path.cons hbt pv, hfv⟩

/-- **Projection lemma** (abstract stack inertness).  If the move relation factors through a
map `f`, then states with the same image have the same bounded futures.

Take `f` = "erase the stack page `$0100-$01FF`" and `goal` = the endgame predicate, which does
not read the stack: the lemma then says Up/Select presses, which only move stack residue, cannot
change whether the axe is reachable within any budget. -/
theorem within_congr {f : α → β} {step : α → α → Prop} {stepβ : β → β → Prop}
    (hstep : ∀ a c, step a c ↔ stepβ (f a) (f c))
    {goal : α → Prop} {goalβ : β → Prop} (hgoal : ∀ a, goal a ↔ goalβ (f a))
    {a b : α} (hab : f a = f b) (n : Nat) :
    Within step goal a n ↔ Within step goal b n := by
  constructor
  · rintro ⟨j, hj, u, p, hg⟩
    obtain ⟨v, pv, hfv⟩ := path_congr hstep hab p
    refine ⟨j, hj, v, pv, ?_⟩
    exact (hgoal v).mpr (by rw [hfv]; exact (hgoal u).mp hg)
  · rintro ⟨j, hj, u, p, hg⟩
    obtain ⟨v, pv, hfv⟩ := path_congr hstep hab.symm p
    refine ⟨j, hj, v, pv, ?_⟩
    exact (hgoal v).mpr (by rw [hfv]; exact (hgoal u).mp hg)

end NesMario.Prune
