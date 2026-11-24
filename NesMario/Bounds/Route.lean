import NesMario.Bounds.Level

/-!
  `NesMario/Bounds/Route.lean` — the composed, **input-independent** route lower bound (task S2,
  `notes/44-route-lower-bound.md`).

  `Level.lean` decodes the ROM's level data and pins, per leg of the HappyLee route, the spawn
  column and the trigger column; `Physics.lean`'s `advance_le` bounds the per-frame horizontal
  advance of `MovePlayerHorizontally` (`$bf11`–`$bf45`) by 640 subpixels (2.5 pixels) when
  `|Player_X_Speed| ≤ 40`.  This file joins the two:

  * `advance_telescope` / `frames_ge_of_advance` — `n` frames can cover at most `640 n`
    subpixels, so covering `D` subpixels needs at least `⌈D / 640⌉` frames.
  * `frames_ge_of_advance_frozen` — the same, plus `f` frames during which the position cannot
    advance at all (the ROM's `ChangeAreaTimer` `$06de`, started at `$30` by `HandlePipeEntry`
    `$defa`, must run out before the area changes).
  * `routeLowerBound` / `routeLowerBoundFrozen` — the two composed bounds over the route.
-/

namespace NesMario.Bounds

/-! ## Telescoping the per-frame advance bound -/

/-- **`advance_telescope`** — if each of the first `m` frames advances by at most `640`
subpixels then the position after `m` frames is at most `p 0 + 640 m`. -/
theorem advance_telescope (p : Nat → Nat) (m : Nat)
    (hstep : ∀ k, k < m → p (k + 1) ≤ p k + 640) : p m ≤ p 0 + m * 640 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : p (m + 1) ≤ p m + 640 := hstep m (Nat.lt_succ_self m)
    have h2 : p m ≤ p 0 + m * 640 :=
      ih (fun k hk => hstep k (Nat.lt_trans hk (Nat.lt_succ_self m)))
    omega

/-- **`frames_ge_of_advance`** — covering `D` subpixels at no more than `640` subpixels per
frame takes at least `⌈D / 640⌉` frames. -/
theorem frames_ge_of_advance (p : Nat → Nat) (n D : Nat)
    (hstep : ∀ k, k < n → p (k + 1) ≤ p k + 640) (hend : p 0 + D ≤ p n) :
    (D + 639) / 640 ≤ n := by
  have h := advance_telescope p n hstep
  have hD : D ≤ n * 640 := by omega
  rw [Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 640)] at *
  omega

/-- **`frames_ge_of_advance_frozen`** — the same bound, plus `f` frames at the end of the leg
during which the position cannot advance (the area-change timer). -/
theorem frames_ge_of_advance_frozen (p : Nat → Nat) (n D f : Nat)
    (hf : f ≤ n)
    (hstep : ∀ k, k < n - f → p (k + 1) ≤ p k + 640)
    (hfrozen : ∀ k, n - f ≤ k → k < n → p (k + 1) ≤ p k)
    (hend : p 0 + D ≤ p n) : (D + 639) / 640 + f ≤ n := by
  have h1 : p (n - f) ≤ p 0 + (n - f) * 640 := advance_telescope p (n - f) hstep
  have h2 : p n ≤ p (n - f) := by
    have key : ∀ j, j ≤ f → p (n - f + j) ≤ p (n - f) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 : p (n - f + (j + 1)) ≤ p (n - f + j) :=
          hfrozen (n - f + j) (by omega) (by omega)
        have h2 := ih (by omega)
        omega
    have := key f (Nat.le_refl f)
    rwa [Nat.sub_add_cancel hf] at this
  have hD : D ≤ (n - f) * 640 := by omega
  have hf' : (D + 639) / 640 ≤ n - f := by
    rw [Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 640)]
    omega
  omega

/-! ## From legs to the whole route -/

/-- Generic composition: if every leg of `ls` needs at least `b l` frames and `n l` frames are
available, the whole list needs at least the sum of `b l`. -/
theorem sum_bound_gen (b : Leg → Nat) : ∀ (ls : List Leg) (n : Leg → Nat),
    (∀ l ∈ ls, b l ≤ n l) → (ls.map b).sum ≤ (ls.map n).sum
  | [], _ => by simp
  | l :: ls, n => by
    intro h
    have hl : b l ≤ n l := h l (List.mem_cons_self ..)
    have hls : (ls.map b).sum ≤ (ls.map n).sum :=
      sum_bound_gen b ls n (fun m hm => h m (List.mem_cons_of_mem _ hm))
    simp only [List.map_cons, List.sum_cons]
    omega

/-! ## The route theorems -/

/-- **Route lower bound, travel only.**  Any run that follows the HappyLee route — spawning where
the ROM's entrance data puts the player and reaching, in each area, the column at which that
area's exit trigger can fire — needs at least **11192** frames from the first control frame of
1-1 to the axe in 8-4.

`p l k` is the 24-bit x position (`Player_PageLoc : Player_X_Position : Player_X_MoveForce`,
`pos24`) at frame `k` of leg `l`; `n l` is the number of frames of leg `l`; `K` is the total. -/
theorem routeLowerBound (K : Nat) (n : Leg → Nat) (p : Leg → Nat → Nat)
    (hadv : ∀ l, l ∈ route → ∀ k, k < n l → p l (k + 1) ≤ p l k + 640)
    (hcover : ∀ l, l ∈ route → p l 0 + legD l * 256 ≤ p l (n l))
    (hK : K = (route.map n).sum) : 11192 ≤ K := by
  have hleg : ∀ l, l ∈ route → legBound l ≤ n l := by
    intro l hl
    have := frames_ge_of_advance (p l) (n l) (legD l * 256) (hadv l hl) (hcover l hl)
    simpa [legBound] using this
  have := sum_bound_gen legBound route n hleg
  have hb : (route.map legBound).sum = 11192 := routeBound_eq
  omega

/-- **Route lower bound with the ROM's pipe timer.**  The same route, additionally using that
every area change on it goes through a pipe whose `ChangeAreaTimer` is started at `$30` and
ticked down once per frame by `$b090`/`$b20b`, during which the player's x cannot advance:
at least **11576** frames. -/
theorem routeLowerBoundFrozen (K : Nat) (n : Leg → Nat) (p : Leg → Nat → Nat)
    (hf : ∀ l, l ∈ route → l.frozen ≤ n l)
    (hadv : ∀ l, l ∈ route → ∀ k, k < n l - l.frozen → p l (k + 1) ≤ p l k + 640)
    (hfrozen : ∀ l, l ∈ route → ∀ k, n l - l.frozen ≤ k → k < n l → p l (k + 1) ≤ p l k)
    (hcover : ∀ l, l ∈ route → p l 0 + legD l * 256 ≤ p l (n l))
    (hK : K = (route.map n).sum) : 11576 ≤ K := by
  have hleg : ∀ l, l ∈ route → legBoundFrozen l ≤ n l := by
    intro l hl
    have := frames_ge_of_advance_frozen (p l) (n l) (legD l * 256) l.frozen (hf l hl)
      (hadv l hl) (hfrozen l hl) (hcover l hl)
    simpa [legBoundFrozen, legBound] using this
  have hleg' : ∀ l, l ∈ route → legBoundFrozen l ≤ n l := hleg
  have := sum_bound_gen legBoundFrozen route n hleg'
  have hb : (route.map legBoundFrozen).sum = 11576 := routeBoundFrozen_eq
  omega

end NesMario.Bounds

/-! ## Axiom audit -/

#print axioms NesMario.Bounds.routeLowerBound
#print axioms NesMario.Bounds.routeLowerBoundFrozen
#print axioms NesMario.Bounds.legTable
#print axioms NesMario.Bounds.routeBound_eq
#print axioms NesMario.Bounds.routeBoundFrozen_eq
#print axioms NesMario.Bounds.pageTable
