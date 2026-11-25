import NesMario.Bounds.EightFour
import NesMario.Bounds.EndLevel

/-!
  `NesMario/Bounds/Assembled.lean` — the **assembled** route lower bound (task L7).

  `Route.lean`, `Accel.lean`, `Handoff.lean`, `EightFour.lean` and `EndLevel.lean` each prove a
  *piece*: per-leg travel costs, the 8-4 section costs, the pipe hand-off rungs, the
  end-of-level constants.  This file joins them, so that `11735` (and `12265` with rung A1) is
  the conclusion of a theorem about a decomposed run rather than arithmetic over stored numbers.

  **What the assembled theorem says, precisely.**  `routeLowerBoundRamp84` bounds `K`, where
  `K` is the frame count of a run decomposed into

  * the 12 prefix legs of `route` (`routePrefix`), each from its spawn column to its exit
    trigger, with its pipe timer at the end (`frozen`),
  * the five decoded 8-4 sections `SEC84`, each from its spawn column to its trigger,
  * the four 8-4 pipe hand-offs, `nh` frames in total.

  It does **not** say that a run reaching the axe must decompose this way (that is `hroute`,
  still a hypothesis) and it says nothing about frames outside the decomposition (end-of-level,
  area loads, the power-on prologue).  The goal of this work item is only to remove the
  hand-composition from the chain between the proven pieces and the headline number.
-/

namespace NesMario.Bounds

/-! ## Per-part reductions -/

/-- Generic sum comparison: pointwise `b ≤ m` on a list implies `Σb ≤ Σm`. -/
theorem sum_map_le {α : Type} (b : α → Nat) : (ls : List α) → (m : α → Nat) →
    (∀ x ∈ ls, b x ≤ m x) → (ls.map b).sum ≤ (ls.map m).sum
  | [], _, _ => by simp
  | x :: xs, m, h => by
    have hx : b x ≤ m x := h x (List.mem_cons_self ..)
    have hxs : (xs.map b).sum ≤ (xs.map m).sum :=
      sum_map_le b xs m (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **`legBoundRampFrozen_le`** — one route leg needs at least `legBoundRampFrozen l` frames:
the flat `⌈256·D/640⌉` count, the capped-ramp count, and the pipe-timer frames, whichever is
largest.  This is the per-leg core of `routeLowerBoundRamp` plus the frozen-tail argument of
`frames_ge_of_advance_frozen`. -/
theorem legBoundRampFrozen_le (l : Leg) (p : Nat → Nat) (spd : Nat → Nat) (n : Nat)
    (hf : l.frozen ≤ n)
    (hspd0 : spd 0 ≤ 0)
    (hstep : ∀ k, spd (k + 1) ≤ spd k + 2)
    (hcap : ∀ k, spd k ≤ spdCap)
    (hadv : ∀ k, p (k + 1) ≤ p k + 16 * spd (k + 1))
    (hfrozen : ∀ k, n - l.frozen ≤ k → k < n → p (k + 1) ≤ p k)
    (hcover : p 0 + legD l * 256 ≤ p n) : legBoundRampFrozen l ≤ n := by
  have h640 : ∀ k, p (k + 1) ≤ p k + 640 := by
    intro k
    have h1 := hadv k
    have h2 : 16 * spd (k + 1) ≤ 640 := by
      have h := hcap (k + 1)
      unfold spdCap at h
      omega
    omega
  -- flat part, with the frozen tail
  have hflat : legBound l + l.frozen ≤ n := by
    have := frames_ge_of_advance_frozen p n (legD l * 256) l.frozen hf
      (fun k _ => h640 k) hfrozen hcover
    simpa [legBound] using this
  have hflat' : legBound l ≤ n - l.frozen := by omega
  -- ramp part, over the non-frozen frames only
  have hmono : p n ≤ p (n - l.frozen) := by
    have key : ∀ j, j ≤ l.frozen → p (n - l.frozen + j) ≤ p (n - l.frozen) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 : p (n - l.frozen + (j + 1)) ≤ p (n - l.frozen + j) :=
          hfrozen (n - l.frozen + j) (by omega) (by omega)
        have h2 := ih (by omega)
        omega
    have := key l.frozen (Nat.le_refl l.frozen)
    rwa [Nat.sub_add_cancel hf] at this
  have hramp' : rampLegC l ≤ n - l.frozen := by
    have hpos := dist_le_rampC p spd 0 2 hspd0 hstep hcap hadv (n - l.frozen)
    have hcov : 256 * legD l ≤ rampDistC 0 2 (n - l.frozen) := by
      have := hmono
      omega
    exact rampBoundC_le 0 2 (legD l) (n - l.frozen) hcov
  have hmax : Nat.max (legBound l) (rampLegC l) ≤ n - l.frozen :=
    Nat.max_le.mpr ⟨hflat', hramp'⟩
  unfold legBoundRampFrozen legBoundRamp
  omega

/-- **`handoff_sum_le`** — the four 8-4 hand-offs together cost at least
`HANDRUNG_PROVEN.sum = 684` frames.  Each side condition is the conclusion of
`Handoff.handoffFrames_ge` (reload loop) with the pipe's own `ChangeAreaTimer`. -/
theorem handoff_sum_le (n1 n2 n3 n4 : Nat)
    (h1 : pipeHandoffVertical ≤ n1) (h2 : pipeHandoffVertical ≤ n2)
    (h3 : pipeHandoffVertical ≤ n3) (h4 : pipeHandoffSide ≤ n4) :
    HANDRUNG_PROVEN.sum ≤ n1 + n2 + n3 + n4 := by
  simp [HANDRUNG_PROVEN]
  omega

/-! ## The assembled bound -/

/-- The part of `route` that the decoded 8-4 chain does *not* replace: legs `0 … 11`. -/
def routePrefix : List Leg := route.take 12

/-- `secSumRamp` is a `List.sum` over the section list. -/
theorem secSumRamp_eq_sum : secSumRamp = (SEC84.map secBoundRamp).sum := by
  set_option maxRecDepth 1000000 in
  decide

/-- **Decomposition identity** — `routeBoundRamp84Proven` really is
"prefix legs + five sections + four hand-offs". -/
theorem routeBoundRamp84Proven_decomp :
    routeBoundRamp84Proven
      = (routePrefix.map legBoundRampFrozen).sum + secSumRamp + HANDRUNG_PROVEN.sum := by
  set_option maxRecDepth 1000000 in
  decide

/-- **`routeLowerBoundRamp84Proven`** — the assembled travel bound at the level of proven
per-part costs: if every prefix leg, section and hand-off gets at least its proven cost, the
decomposed run needs at least `11735` frames. -/
theorem routeLowerBoundRamp84Proven (K : Nat) (n : Leg → Nat) (ns : Sec84 → Nat) (nh : Nat)
    (hleg : ∀ l, l ∈ routePrefix → legBoundRampFrozen l ≤ n l)
    (hsec : ∀ s, s ∈ SEC84 → secBoundRamp s ≤ ns s)
    (h84 : HANDRUNG_PROVEN.sum ≤ nh)
    (hK : K = (routePrefix.map n).sum + (SEC84.map ns).sum + nh) :
    routeBoundRamp84Proven ≤ K := by
  have hsum := sum_map_le legBoundRampFrozen routePrefix n hleg
  have hsums := sum_map_le secBoundRamp SEC84 ns hsec
  rw [hK, routeBoundRamp84Proven_decomp, secSumRamp_eq_sum]
  omega

/-- **`routeLowerBoundRamp84`** — the assembled bound with every per-part cost *discharged*
from the physics hypotheses (`MovePlayerHorizontally`'s 24-bit update, the `+2` acceleration
step, the `spdCap` speed cap, the section advance caps, and the `ChangeAreaTimer` frozen tail).
`h84` is discharged by `handoff_sum_le` from the four `Handoff.handoffFrames_ge` instances
(`columnSetsInit ≤ ColumnSets` holds in both the vertical and the sideways pipe exits).

This is the machine-checked form of "on this route, no controller sequence traverses the level
faster than 11,735 frames".  Route canonicity (that the run *is* this decomposition) is still a
hypothesis, stated by `hK`. -/
theorem routeLowerBoundRamp84 (K : Nat) (n : Leg → Nat) (ns : Sec84 → Nat) (nh : Nat)
    (p : Leg → Nat → Nat) (ps : Sec84 → Nat → Nat) (spd : Leg → Nat → Nat)
    (spds : Sec84 → Nat → Nat)
    (hnf : ∀ l, l ∈ routePrefix → l.frozen ≤ n l)
    (hspd0 : ∀ l, l ∈ routePrefix → spd l 0 ≤ 0)
    (hstep : ∀ l, l ∈ routePrefix → ∀ k, spd l (k + 1) ≤ spd l k + 2)
    (hcap : ∀ l, l ∈ routePrefix → ∀ k, spd l k ≤ spdCap)
    (hadv : ∀ l, l ∈ routePrefix → ∀ k, p l (k + 1) ≤ p l k + 16 * spd l (k + 1))
    (hfrozen : ∀ l, l ∈ routePrefix → ∀ k, n l - l.frozen ≤ k → k < n l → p l (k + 1) ≤ p l k)
    (hcover : ∀ l, l ∈ routePrefix → p l 0 + legD l * 256 ≤ p l (n l))
    (hscap : ∀ s, s ∈ SEC84 → 0 < s.cap)
    (hsadv : ∀ s, s ∈ SEC84 → ∀ k, k < ns s → ps s (k + 1) ≤ ps s k + s.cap)
    (hscov : ∀ s, s ∈ SEC84 → ps s 0 + secSub s ≤ ps s (ns s))
    (hspos : ∀ s, s ∈ SEC84 → ∀ i, ps s (i + 1) ≤ ps s i + 16 * spds s (i + 1))
    (hsspd0 : ∀ s, s ∈ SEC84 → spds s 0 ≤ 0)
    (hsstep : ∀ s, s ∈ SEC84 → ∀ i, spds s (i + 1) ≤ spds s i + 2)
    (hscap40 : ∀ s, s ∈ SEC84 → ∀ i, spds s i ≤ spdCap)
    (h84 : HANDRUNG_PROVEN.sum ≤ nh)
    (hK : K = (routePrefix.map n).sum + (SEC84.map ns).sum + nh) :
    routeBoundRamp84Proven ≤ K := by
  refine routeLowerBoundRamp84Proven K n ns nh ?_ ?_ h84 hK
  · intro l hl
    exact legBoundRampFrozen_le l (p l) (spd l) (n l) (hnf l hl) (hspd0 l hl) (hstep l hl)
      (hcap l hl) (hadv l hl) (hfrozen l hl) (hcover l hl)
  · intro s hs
    exact secBoundRamp_le s (ps s) (spds s) (ns s) (hscap s hs) (hsadv s hs) (hscov s hs)
      (hspos s hs) (hsspd0 s hs) (hsstep s hs) (hscap40 s hs)

/-! ## Adding rung A1 -/

/-- **`total_of_parts`** — the generic join for the headline. `K` is the travel frame count,
`E` the end-of-level frame count, `D` the run's total; a frame is either a travel frame
(`ges 3/7/8`) or an end-of-level frame (`ges 5`), never both, so `K + E = D` (`hD`) and the two
parts add. `routeBoundRamp84Proven + endLevelBound = 12265`. -/
theorem total_of_parts (A B K E D : Nat) (hA : A ≤ K) (hB : B ≤ E) (hD : K + E = D) :
    A + B ≤ D := by omega

/-- The headline number as a theorem instance: travel `11735` + end-of-level `530`. -/
theorem headline_bound : routeBoundRamp84Proven + endLevelBound = 12265 :=
  routeBound_plus_endLevel

/-- The gap form of the headline: 5,406 frames of the reference run remain unaccounted for. -/
theorem headline_gap : 17671 - (routeBoundRamp84Proven + endLevelBound) = 5406 :=
  routeBound_plus_endLevel_gap

end NesMario.Bounds

/-! ## Axiom audit -/

#print axioms NesMario.Bounds.legBoundRampFrozen_le
#print axioms NesMario.Bounds.handoff_sum_le
#print axioms NesMario.Bounds.routeBoundRamp84Proven_decomp
#print axioms NesMario.Bounds.routeLowerBoundRamp84Proven
#print axioms NesMario.Bounds.routeLowerBoundRamp84
#print axioms NesMario.Bounds.total_of_parts
#print axioms NesMario.Bounds.headline_bound
#print axioms NesMario.Bounds.headline_gap
