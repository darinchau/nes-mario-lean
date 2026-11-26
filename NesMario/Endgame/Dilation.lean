/-
# `NesMario/Endgame/Dilation.lean` — the distillation hypothesis, formalised

`notes/59` §3 measures that pressing Start in the endgame room **stops the game loop** for 43
frames (`GamePauseTimer $0777 := $2b`) and that the resume press runs one gameplay frame.  This
file formalises the consequence that the search exploits: *frozen frames can be deleted from a
pad sequence without changing the gameplay trajectory*, so a bounded search may restrict itself
to the pads that actually play the game (`bfs2 --alphabet 64`, `--alphabet 32`).

Everything is stated for an abstract deterministic dynamics

  `f : α → Pad → α`,   `g : α → β`   (gameplay projection)

with two hypotheses that are *measurements about `super-mario.nes`*, not theorems about it:

* `Frozen f g p`   — playing pad `p` does not change `g` (a Stop frame: `ChkStart` set the
  timer, `GameLoop` was skipped).
* `Congruent f g`  — the dynamics only look at `g` (the gameplay trajectory depends on the
  gameplay bytes, not on the 43 bytes of pause residue: APU length counters, PPU tile cache,
  pitch readout, stack page).
-/

namespace NesMario.Dilation

variable {α β Pad : Type}

/-- Run a pad sequence under deterministic dynamics. -/
def run (f : α → Pad → α) : α → List Pad → α
  | s, [] => s
  | s, p :: ps => run f (f s p) ps

@[simp] theorem run_nil (f : α → Pad → α) (s : α) : run f s [] = s := rfl

@[simp] theorem run_cons (f : α → Pad → α) (s : α) (p : Pad) (ps : List Pad) :
    run f s (p :: ps) = run f (f s p) ps := rfl

theorem run_append (f : α → Pad → α) (s : α) :
    ∀ σ τ : List Pad, run f s (σ ++ τ) = run f (run f s σ) τ
  | [], _ => rfl
  | _ :: σ, τ => run_append f (f s _) σ τ

/-- The dynamics only look at the projection `g`.  Hypothesis for `super-mario.nes`: the
gameplay bytes determine the next gameplay bytes; the pause residue does not feed back. -/
def Congruent (f : α → Pad → α) (g : α → β) : Prop :=
  ∀ a b, g a = g b → ∀ p, g (f a p) = g (f b p)

/-- Pad `p` is frozen: playing it leaves the gameplay projection unchanged. -/
def Frozen (f : α → Pad → α) (g : α → β) (p : Pad) : Prop :=
  ∀ s, g (f s p) = g s

theorem run_congr {f : α → Pad → α} {g : α → β} (hf : Congruent f g) :
    ∀ (s t : α) (σ : List Pad), g s = g t → g (run f s σ) = g (run f t σ)
  | _, _, [], h => h
  | _, _, _ :: σ, h => run_congr hf (f _ _) (f _ _) σ (hf _ _ h _)

/-- **Distillation lemma.**  Deleting a frozen pad from a pad sequence does not change the
gameplay state reached.  (This is where "pause is a stopped clock" becomes a search-side fact:
the deleted pad is exactly a Stop frame.) -/
theorem run_frozen_erase {f : α → Pad → α} {g : α → β} (hf : Congruent f g) {p : Pad}
    (hp : Frozen f g p) :
    ∀ (s : α) (σ τ : List Pad), g (run f s (σ ++ p :: τ)) = g (run f s (σ ++ τ))
  | s, [], τ => by
    simp only [List.nil_append, run_cons]
    exact run_congr hf (f s p) s τ (hp s)
  | s, _ :: σ, τ => by
    simp only [List.cons_append, run_cons]
    exact run_frozen_erase hf hp (f s _) σ τ

/-- Goal invariance: the endgame predicate reads only gameplay bytes. -/
def ReadsOnly (g : α → β) (goal : α → Prop) : Prop :=
  ∀ a b, g a = g b → (goal a ↔ goal b)

/-- Goal reachability is unchanged by deleting a frozen pad. -/
theorem goal_frozen_erase {f : α → Pad → α} {g : α → β} {goal : α → Prop}
    (hgoal : ReadsOnly g goal) (hf : Congruent f g) {p : Pad} (hp : Frozen f g p)
    (s : α) (σ τ : List Pad) :
    goal (run f s (σ ++ p :: τ)) ↔ goal (run f s (σ ++ τ)) :=
  hgoal _ _ (run_frozen_erase hf hp s σ τ)

/-- Deleting a frozen pad strictly shortens the sequence, so it never needs more frames. -/
theorem length_erase (σ τ : List Pad) (p : Pad) :
    (σ ++ τ).length < (σ ++ p :: τ).length := by
  simp only [List.length_append, List.length_cons]
  omega

/-- Erasing a whole *sublist* of frozen pads leaves the gameplay state unchanged.  This is the
form the search uses: a whole pause span (`Start`, then idle frames) is a sublist of frozen pads,
and it can be erased in one go. -/
theorem run_frozen_sublist {f : α → Pad → α} {g : α → β} (hf : Congruent f g) :
    ∀ (s : α) (frozen rest : List Pad), (∀ p ∈ frozen, Frozen f g p) →
      g (run f s (frozen ++ rest)) = g (run f s rest)
  | s, [], rest, _ => rfl
  | s, p :: ps, rest, hfr => by
    simp only [List.cons_append, run_cons]
    rw [run_frozen_sublist hf (f s p) ps rest
      (fun q hq => hfr q (List.Mem.tail p hq))]
    exact run_congr hf (f s p) s rest (hfr p (List.Mem.head ps) s)

/-- **Corollary (the search's licence).**  If every pad of `frozen` is a Stop frame, then a goal
reached by `frozen ++ rest` is reached by `rest` alone, and `rest` is shorter.

For SMB's endgame this is the whole justification of `--alphabet 64`: the 192 pads carrying
Start/Select only ever freeze the game (the *resume* press is a playing pad and is kept), so they
cannot move the axe closer; a `≤ 12`-frame claim only needs the 64 pads that play the game. -/
theorem goal_frozen_sublist {f : α → Pad → α} {g : α → β} {goal : α → Prop}
    (hgoal : ReadsOnly g goal) (hf : Congruent f g) (s : α) (frozen rest : List Pad)
    (hfr : ∀ p ∈ frozen, Frozen f g p) :
    (goal (run f s (frozen ++ rest)) ↔ goal (run f s rest)) :=
  hgoal _ _ (run_frozen_sublist hf s frozen rest hfr)

theorem length_le_of_frozen (frozen rest : List Pad) :
    rest.length ≤ (frozen ++ rest).length := by
  simp only [List.length_append]
  omega

end NesMario.Dilation
