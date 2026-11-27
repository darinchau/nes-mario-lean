import NesMario.Endgame.Room279

/-!
  `NesMario/Endgame/Envelope.lean` -- A6 in the form the machine can deliver.

  `Room279.finalRoom_frames_ge_279` takes

    `hprof : ∀ t, t ≤ 278 → p t ≤ roomEntryX24 + maxDistY.getD t 0`.

  `maxDistY` is a table, so `hprof` has to be *proved* from the machine.  Notes 97/98 fix the shape
  that proof can have:

  * a two-regime speed ceiling cannot work -- `Prof.prof24_crosses_278` shows it reproves only 278,
    and the 25-frame prefix that would give 279 is unsound (`|V| = 26` by `t = 24`, and 25 by
    `t = 21` once airborne frames are allowed);
  * what the DP does supply is a **per-frame advance ceiling** `16 * velTab k`, one row per frame.

  This file is the arithmetic spine between the two: per-frame ceilings imply `hprof`, and `hprof`
  implies the 279 rung.  `velTab` is `maxDistY`'s own ramp (`maxDistY` differences divided by the
  16 subpixels of an `x24` pixel), and `velTab_ramp` checks that at the kernel level, so the table
  and its ramp cannot drift apart by an off-by-one (which bit this project twice).

  The remaining A6 obligation is then one machine-shaped statement:

    every reachable abstract state at frame `k` advances by at most `16 * velTab k`.

  `Reach` / `Reach_mono` are the DP's shape, and the monotonicity lemma is what makes a *floor
  restriction* sound: enabling more standable cells can only add reachable states, so a DP run over
  the room's real floor dominates a run over any subset of it (the A4 direction).
-/

namespace NesMario.Endgame

open NesMario

set_option maxRecDepth 400000

/-- Per-frame `x24`-advance ceilings of the 279 rung, in pixels per frame (279 entries: the advance
    of frames `0 .. 278`).  This is `maxDistY`'s own ramp. -/
def velTab : List Nat :=[
  
  0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 24, 26, 27, 
  28, 29, 30, 32, 35, 36, 38, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 
  40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 
  40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 
  40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 
  40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 
  40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 
  40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 
  40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 
  40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 
  40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 
  40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 
  40
]

/-- `velTab` has one entry per frame of the 279 proof. -/
theorem velTab_len : velTab.length = 279 := by decide

/-- No frame of the ramp is allowed more than 40 px. -/
theorem velTab_le_forty : (List.range 279).all (fun k => decide (velTab.getD k 0 ≤ 40)) = true := by
  decide

/-- **The table is its own ramp.**  Consecutive entries of `maxDistY` differ by exactly
    `16 * velTab k`, for every `k < 279`. -/
theorem velTab_ramp :
    (List.range 279).all (fun k => decide
      (maxDistY.getD (k + 1) 0 = maxDistY.getD k 0 + 16 * velTab.getD k 0)) = true := by
  decide

/-- Pointwise form of `velTab_ramp`. -/
theorem maxDistY_step (k : Nat) (hk : k < 279) :
    maxDistY.getD (k + 1) 0 = maxDistY.getD k 0 + 16 * velTab.getD k 0 :=
  of_decide_eq_true ((List.all_eq_true.mp velTab_ramp) k (List.mem_range.mpr hk))

/-- **A6 from per-frame ceilings.**  A run whose every frame advances by at most `16 * velTab k`,
    starting at `roomEntryX24`, obeys `hprof`. -/
theorem hprof_of_step_le (p : Nat -> Nat)
    (hstep : forall t, p (t + 1) <= p t + 16 * velTab.getD t 0)
    (h0 : p 0 <= roomEntryX24) :
    forall t, t <= 278 -> p t <= roomEntryX24 + maxDistY.getD t 0 := by
  intro t ht
  induction t with
  | zero =>
    have hz : maxDistY.getD 0 0 = 0 := maxDistY_zero
    omega
  | succ k ih =>
    have hk : k <= 278 := Nat.le_of_succ_le ht
    have h1 : p (k + 1) <= p k + 16 * velTab.getD k 0 := hstep k
    have h2 : p k <= roomEntryX24 + maxDistY.getD k 0 := ih hk
    have hk279 : k < 279 := by omega
    have h3 : maxDistY.getD (k + 1) 0 = maxDistY.getD k 0 + 16 * velTab.getD k 0 :=
      maxDistY_step k hk279
    omega

/-- **The 279 rung with A6 stated per frame.**  `hcross` is unchanged. -/
theorem finalRoom_frames_ge_279_of_step (p : Nat -> Nat) (n : Nat)
    (hstep : forall t, p (t + 1) <= p t + 16 * velTab.getD t 0)
    (h0 : p 0 <= roomEntryX24)
    (hcross : axeTouchCol13 <= p n) : 279 <= n :=
  finalRoom_frames_ge_279 p n (hprof_of_step_le p hstep h0) hcross

/-! ## The DP's shape, and why a floor restriction is sound -/

/-- The states reachable in `k` steps from `init` under `step`. -/
def Reach {α : Type} (step : α -> List α) (init : List α) : Nat -> List α
  | 0 => init
  | k + 1 => (Reach step init k).flatMap step

/-- More successors cannot lose reachable states.  With `stepOn` below this is the lemma that
    makes a floor restriction (A4) sound: a DP run over a *subset* of the room's standable cells
    reaches a subset of the states, so the real floor dominates it. -/
theorem Reach_mono {α : Type} {step₁ step₂ : α -> List α} (h : forall a, step₁ a ⊆ step₂ a)
    (init : List α) : forall k, Reach step₁ init k ⊆ Reach step₂ init k
  | 0 => fun _ ha => ha
  | k + 1 => by
    intro a ha
    simp only [Reach, List.mem_flatMap] at ha ⊢
    obtain ⟨b, hb, hba⟩ := ha
    exact ⟨b, Reach_mono h init k hb, h b hba⟩

/-- A step relation that is only enabled on `enabled` states (e.g. the cells on which the player can
    be grounded). -/
def stepOn {α : Type} (enabled : α -> Prop) [DecidablePred enabled] (step : α -> List α)
    (a : α) : List α :=
  if enabled a then step a else []

/-- Enabling more states adds reachable states, never removes them. -/
theorem stepOn_mono {α : Type} (step : α -> List α) {e₁ e₂ : α -> Prop}
    [DecidablePred e₁] [DecidablePred e₂] (h : forall a, e₁ a -> e₂ a) :
    forall a, stepOn e₁ step a ⊆ stepOn e₂ step a := by
  intro a b hb
  simp only [stepOn] at hb ⊢
  by_cases h1 : e₁ a
  · rw [if_pos h1] at hb
    rw [if_pos (h a h1)]
    exact hb
  · rw [if_neg h1] at hb
    exact absurd hb (by simp)

/-- **A4's direction.**  A floor that contains the room's standable cells dominates a DP run on any
    subset of them, so a floor table can be discharged cell by cell against the block buffer. -/
theorem Reach_floor_mono {α : Type} (step : α -> List α) {floorDP floorReal : α -> Prop}
    [DecidablePred floorDP] [DecidablePred floorReal]
    (hsub : forall a, floorDP a -> floorReal a) (init : List α) :
    forall k, Reach (stepOn floorDP step) init k ⊆ Reach (stepOn floorReal step) init k :=
  Reach_mono (stepOn_mono step hsub) init

end NesMario.Endgame
