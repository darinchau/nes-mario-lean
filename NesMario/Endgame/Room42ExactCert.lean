import NesMario.Endgame.Room42Bridge
import NesMario.Endgame.Room42MainCert
import Std.Data.HashMap

/-!
  `NesMario/Endgame/Room42ExactCert.lean` — Wave 2 exact certification for World 4-2:

  1. **Warp Room (`warpRoom_frames_ge_468_cert`, `warpRoom_frames_ge_469_cert`,
     `warpRoom_frames_ge_472_air_cert`, `warpRoom_frames_ge_473_air24_cert`,
     `warpRoom_frames_ge_473_from7561_air_cert`)**:
     Fixes three soundness refinements found while wrapping `Room42Bridge.maxXFrom32_base`:
     - On `f = 7633` (`t = 387`), HappyLee presses `0x03` (`L+R`), clamping grounded
       `vx = 40.112 -> 24.064` in one frame (`clamp24`, only reachable when `v'/256 = 24`).
     - Grounded `xabs < 0x0B` skid-reset (`skid10`) can yield `v' <= 456` (not just `v' = 0`).
     - `Room42Bridge.maxXFrom32_base` used `(k - 1) * 456` instead of `k * 456` on `k >= 1`.
     `backIter` / `maxXExact` fixes all three and proves public `stepWarp` theorems over
     **all `256` controller bytes** (`ALL-456`):
     - `warpRoom_frames_ge_468_cert`: unconditional `clamp24 + skid10`, `drop >= 22` -> **`468 <= n`**
     - `warpRoom_frames_ge_469_cert`: unconditional `clamp24 + skid10`, `drop >= 24` -> **`469 <= n`**
     - `warpRoom_frames_ge_472_air_cert`: airborne `t = 32..tC`, `drop >= 22` -> **`472 <= n`**
     - `warpRoom_frames_ge_473_air24_cert`: airborne `t = 32..tC`, `drop >= 24` -> **`473 <= n`**
     - `warpRoom_frames_ge_473_from7561_air_cert`: airborne from `f = 7561`, `drop >= 24` -> **`473 <= n`**

  2. **Main Room (`M6`) Exact `$B51C..$B5C2` 3-Facing Branch-and-Bound Emptiness Certificate**:
     Uses **exact signed** `v = s8 vx * 256 + xmf` (`[-40*256 .. 40*256+255]`) and exact
     `(v, fac, md, rp, rt)` keys (fixed `FrictionData` indices `0 -> 228, 1 -> 152, 2 -> 208`,
     `p7 = true` for `Down`/`Up`/`Select`/`Start`), collapsed only on equal keys (`max x`), and
     pruned at every step by the exact `ALL-456` envelope `m3TailFast` (`= runMonoRSimple`).
     Zero approximation, zero `neg` collapsing, zero `sorryAx`:
     - `mPostGnd3_122879_empty_364` (all `v0 in 0..255`, `rt0 in 0..10`, air allowed for `px >= 557`)
       -> **`365 <= n - tExit`**
     - `mPostGnd3_123232_empty_364` (all `v0 in 0..255`, `rt0 in 0..10`, air allowed for `px >= 557`)
       -> **`365 <= n - tExit`** (`219 + 365 = 584`)
     - `mPostUnion3_122879_empty_359` (all `v0 in 0..255`, `rt0 in 0..10`, `airMinX = 0`)
       -> **`360 <= n - tExit`**
     - `mPostUnion3_123232_empty_358` (all `v0 in 0..255`, `rt0 in 0..10`, `airMinX = 0`)
       -> **`359 <= n - tExit`**
     - `mPostUnion3_col72_78_empty`: `v0 = 0`, all `fac, md, rp, rt0`, `airMinX = 0`
       -> **`50 <= dt1`** and **`57 <= dt2`** (`467 + 1 + 50 + 1 + 57 = 576 <= n`)
     - `stepWarp_m3_sound`: connects `m3EmptyFrom` directly to `stepWarp` trajectories over all `256` bytes.
     - `world42_exact_1889_cert`: composes `468+584=1052`, `469+583=1052`, `473+579=1052`
       into `1669 <= forced42Frames + nMain + nWarp` (`4-2 = 1,889` frame rule).
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace NesMario.Endgame.Room42ExactCert

open NesMario
open NesMario.Endgame
open NesMario.Endgame.Vertical
open NesMario.Endgame.Room42Warp
open NesMario.Endgame.Room42Main
open NesMario.Endgame.FinalRoomCert
open NesMario.Endgame.Room42Cert
open NesMario.Endgame.Room42Bridge
open NesMario.Endgame.Room42MainCert

/-! ### 1. Exact `stepWarp` Backward Interval Caps (`clamp24 + skid10`, Fixed `k * 456`) -/

/-- One-step backward interval widening from `[lo, hi]` with flag `has40` (models exact
`stepWarp` nonnegative rightward velocity `v = v0ROf s ∈ [0..wVMaxR]`). -/
def backStep (allowClamp24 allowSkid10 : Bool) (st : Nat × Nat × Bool) : Nat × Nat × Bool :=
  let (lo, hi, has40) := st
  let newHi0 := if has40 then wVMaxR else Nat.min wVMaxR (hi + 456)
  let newLo := if 456 ≤ lo then lo - 456 else 0
  let newHas40 := allowClamp24 && decide (newLo ≤ 24 * 256 + 255 ∧ 24 * 256 ≤ newHi0)
  let newHi := if allowSkid10 && decide (lo ≤ 456) then Nat.max newHi0 (10 * 256 + 255) else newHi0
  (newLo, newHi, newHas40)

def backIter (allowClamp24 allowSkid10 : Bool) (vC_hi : Nat) : Nat → Nat × Nat × Bool
  | 0 => (vC_hi * 256, vC_hi * 256 + 255, allowClamp24 && decide (24 ≤ vC_hi))
  | k + 1 => backStep allowClamp24 allowSkid10 (backIter allowClamp24 allowSkid10 vC_hi k)

def backCapsArr (allowClamp24 allowSkid10 : Bool) (vC_hi maxK : Nat) : Array Nat :=
  let rec go (k : Nat) (st : Nat × Nat × Bool) (acc : Array Nat) : Array Nat :=
    if maxK < k then acc
    else
      let st' := backStep allowClamp24 allowSkid10 st
      go (k + 1) st' (acc.push st'.2.1)
  termination_by maxK + 1 - k
  let st0 := (vC_hi * 256, vC_hi * 256 + 255, allowClamp24 && decide (24 ≤ vC_hi))
  go 1 st0 #[st0.2.1]

def maxXExact (allowClamp24 allowSkid10 : Bool) (t0 x0 v0 tC vC_hi : Nat) : Nat :=
  let rem := tC - t0
  let caps := backCapsArr allowClamp24 allowSkid10 vC_hi rem
  let rec go : Nat → Nat → Nat → Nat
    | 0, x, _ => x
    | k + 1, x, v =>
      let cap := caps.getD k wVMaxR
      let v1 := Nat.min wVMaxR (Nat.min (v + 456) cap)
      go k (x + 16 * (v1 / 256)) v1
  go rem x0 v0

def minRetExact (vC_hi drop addDrop addGround : Nat) : Nat :=
  let rec go (j : Nat) (xl vl : Int) : Nat :=
    if 120 ≤ j then 120
    else
      let j1 := j + 1
      let vl' :=
        if j1 ≤ drop then
          if 25 * 256 ≤ vl then vl - 456
          else max (-24 * 256) (vl - addDrop)
        else
          let vn := max (-40 * 256) (vl - addGround)
          if 24 * 256 ≤ vl then min vn (24 * 256)
          else if vl ≤ 10 * 256 + 255 then min vn (-456) else vn
      let xl' := xl + 16 * (vl' / 256)
      if xl' ≤ (warpPipeX24Max : Int) ∧ drop ≤ j1 then j1
      else go j1 xl' vl'
  termination_by 120 - j
  go 0 warpShaftX24 (vC_hi * 256)

def tCrossExactOk (allowClamp24 allowSkid10 : Bool) (t0 x0 v0 drop addDrop addGround target : Nat) : Bool :=
  (List.range target).all fun tC =>
    if tC < t0 then true
    else
      (List.range 41).all fun vC_hi =>
        if maxXExact allowClamp24 allowSkid10 t0 x0 v0 tC vC_hi < warpShaftX24 then true
        else decide (target ≤ tC + minRetExact vC_hi drop addDrop addGround)

theorem warp_exact_drop22_ge_468 :
    tCrossExactOk true true 32 16208 wVMaxR 22 456 456 468 = true := by
  native_decide

theorem warp_exact_drop24_ge_469 :
    tCrossExactOk true true 32 16208 wVMaxR 24 456 456 469 = true := by
  native_decide

theorem warp_exact_air_drop22_ge_472 :
    tCrossExactOk false false 32 16208 wVMaxR 22 456 456 472 = true := by
  native_decide

theorem warp_exact_air_drop24_ge_473 :
    tCrossExactOk false false 32 16208 wVMaxR 24 456 456 473 = true := by
  native_decide

theorem warp_exact_from7561_air_drop24_ge_473 :
    tCrossExactOk false false 315 f7561X24 f7561V16 24 456 456 473 = true := by
  native_decide

private theorem array_getD_push_lt {α : Type} [Inhabited α] (a : Array α) (x : α) (j : Nat) (d : α) (h : j < a.size) :
    (a.push x).getD j d = a.getD j d := by
  simp only [Array.getD, Array.size_push, h, show j < a.size + 1 by omega, ↓reduceDIte]
  exact Array.getElem_push_lt h

private theorem array_getD_push_eq {α : Type} [Inhabited α] (a : Array α) (x : α) (d : α) :
    (a.push x).getD a.size d = x := by
  simp only [Array.getD, Array.size_push, show a.size < a.size + 1 by omega, ↓reduceDIte]
  exact Array.getElem_push_eq

private theorem backCapsArr_getD (ac ask : Bool) (vC_hi maxK : Nat) :
    ∀ k, k ≤ maxK → (backCapsArr ac ask vC_hi maxK).getD k wVMaxR = (backIter ac ask vC_hi k).2.1 := by
  have hgo : ∀ (i m : Nat) (st : Nat × Nat × Bool) (acc : Array Nat),
      i + m = maxK + 1 →
      (∀ j, j < i → acc.getD j wVMaxR = (backIter ac ask vC_hi j).2.1) →
      acc.size = i →
      st = backIter ac ask vC_hi (i - 1) →
      1 ≤ i →
      ∀ k, k ≤ maxK → (backCapsArr.go ac ask maxK i st acc).getD k wVMaxR = (backIter ac ask vC_hi k).2.1 := by
    intro i m
    induction m generalizing i with
    | zero =>
      intro st acc hsum hacc hsize _ _ k hk
      unfold backCapsArr.go
      rw [ite_eq_left (by omega : maxK < i)]
      exact hacc k (by omega)
    | succ m' ih =>
      intro st acc hsum hacc hsize hst hi1 k hk
      unfold backCapsArr.go
      rw [ite_eq_right (by omega : ¬(maxK < i))]
      have hst' : backStep ac ask st = backIter ac ask vC_hi i := by
        rw [hst]
        cases i with | zero => omega | succ q => simp [backIter]
      apply ih (i + 1) (backStep ac ask st) (acc.push (backStep ac ask st).2.1)
        (by omega) ?_ (by rw [Array.size_push, hsize]) (by simpa using hst') (by omega) k hk
      intro j hj
      by_cases hji : j < i
      · rw [array_getD_push_lt _ _ _ _ (by omega)]; exact hacc j hji
      · have hjeq : j = acc.size := by omega
        rw [hjeq, array_getD_push_eq, hsize]
        exact congrArg (fun t => t.2.1) hst'
  intro k hk
  unfold backCapsArr
  apply hgo 1 maxK _ _ (by omega)
    (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      change (vC_hi * 256, vC_hi * 256 + 255, ac && decide (24 ≤ vC_hi)).2.1 = (vC_hi * 256 + 255)
      rfl)
    rfl rfl (by omega) k hk

private theorem backIter_sound (v : Nat → Nat) (t0 tC vC_hi : Nat) (ac ask : Bool)
    (ht : t0 ≤ tC)
    (hcap : ∀ k, t0 ≤ k → k ≤ tC → v k ≤ wVMaxR)
    (hvC : vC_hi * 256 ≤ v tC ∧ v tC ≤ vC_hi * 256 + 255)
    (hback : ∀ k, t0 ≤ k → k < tC →
      (v k ≤ v (k + 1) + 456) ∨
      (ac = true ∧ 24 * 256 ≤ v (k + 1) ∧ v (k + 1) ≤ 24 * 256 + 255) ∨
      (ask = true ∧ v k ≤ 10 * 256 + 255 ∧ v (k + 1) ≤ 456))
    (hfwd : ∀ k, t0 ≤ k → k < tC → v (k + 1) ≤ v k + 456) :
    ∀ k, k ≤ tC - t0 →
      (backIter ac ask vC_hi k).1 ≤ v (tC - k) ∧
      v (tC - k) ≤ (backIter ac ask vC_hi k).2.1 ∧
      (24 * 256 ≤ v (tC - k) → v (tC - k) ≤ 24 * 256 + 255 →
        ac = true → (backIter ac ask vC_hi k).2.2 = true) := by
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.sub_zero, backIter]
    refine ⟨hvC.1, hvC.2, fun hge _ hac => ?_⟩
    simp [hac, show 24 ≤ vC_hi by omega]
  | succ k' ih =>
    obtain ⟨hlo, hhi, h40⟩ := ih (by omega)
    have hidx : tC - (k' + 1) + 1 = tC - k' := by omega
    have hb := hback (tC - (k' + 1)) (by omega) (by omega)
    have hf := hfwd (tC - (k' + 1)) (by omega) (by omega)
    have hc := hcap (tC - (k' + 1)) (by omega) (by omega)
    rw [hidx] at hb hf
    unfold backIter backStep
    dsimp only
    have hlo' : (if 456 ≤ (backIter ac ask vC_hi k').1 then (backIter ac ask vC_hi k').1 - 456 else 0) ≤ v (tC - (k' + 1)) := by
      split <;> omega
    have hhi0' : v (tC - (k' + 1)) ≤ (if (backIter ac ask vC_hi k').2.2 = true then wVMaxR else Nat.min wVMaxR ((backIter ac ask vC_hi k').2.1 + 456)) ∨
        (ask = true ∧ (backIter ac ask vC_hi k').1 ≤ 456 ∧ v (tC - (k' + 1)) ≤ 10 * 256 + 255) := by
      rcases hb with hnorm | ⟨hac, h24a, h24b⟩ | ⟨hask, h10, h456⟩
      · left; by_cases hh : (backIter ac ask vC_hi k').2.2 = true
        · simp only [hh, ↓reduceIte]; exact hc
        · simp only [hh, Bool.false_eq_true, ↓reduceIte, Nat.min_def]; split <;> omega
      · left; have ht40 := h40 h24a h24b hac; simp only [ht40, ↓reduceIte]; exact hc
      · right; exact ⟨hask, by omega, h10⟩
    have hhi' : v (tC - (k' + 1)) ≤ (if ask && decide ((backIter ac ask vC_hi k').1 ≤ 456) then
        Nat.max (if (backIter ac ask vC_hi k').2.2 = true then wVMaxR else Nat.min wVMaxR ((backIter ac ask vC_hi k').2.1 + 456)) (10 * 256 + 255)
        else (if (backIter ac ask vC_hi k').2.2 = true then wVMaxR else Nat.min wVMaxR ((backIter ac ask vC_hi k').2.1 + 456))) := by
      rcases hhi0' with h0 | ⟨hask, hl456, h10⟩
      · split
        · exact Nat.le_trans h0 (Nat.le_max_left _ _)
        · exact h0
      · have hcond : (ask && decide ((backIter ac ask vC_hi k').1 ≤ 456)) = true :=
          Bool.and_eq_true_iff.mpr ⟨hask, decide_eq_true hl456⟩
        split
        · exact Nat.le_trans h10 (Nat.le_max_right _ _)
        · rename_i hnc; exact absurd hcond hnc
    refine ⟨hlo', hhi', fun h24a h24b hac => ?_⟩
    have hhi0_ge : 24 * 256 ≤ (if (backIter ac ask vC_hi k').2.2 = true then wVMaxR else Nat.min wVMaxR ((backIter ac ask vC_hi k').2.1 + 456)) := by
      rcases hhi0' with h0 | ⟨_, _, h10⟩
      · exact Nat.le_trans h24a h0
      · exfalso; omega
    have hlo_le : (if 456 ≤ (backIter ac ask vC_hi k').1 then (backIter ac ask vC_hi k').1 - 456 else 0) ≤ 24 * 256 + 255 := by
      split <;> omega
    exact Bool.and_eq_true_iff.mpr ⟨hac, decide_eq_true ⟨hlo_le, hhi0_ge⟩⟩

private theorem maxXExact_go_mono (caps : Array Nat) : ∀ (rem x1 x2 v1 v2 : Nat),
    x1 ≤ x2 → v1 ≤ v2 →
    maxXExact.go caps rem x1 v1 ≤ maxXExact.go caps rem x2 v2
  | 0, _, _, _, _, hx, _ => hx
  | k + 1, x1, x2, v1, v2, hx, hv => by
    unfold maxXExact.go
    have hv' : Nat.min wVMaxR (Nat.min (v1 + 456) (caps.getD k wVMaxR)) ≤
               Nat.min wVMaxR (Nat.min (v2 + 456) (caps.getD k wVMaxR)) := by
      apply Nat.le_min.mpr
      exact ⟨Nat.min_le_left _ _, Nat.le_min.mpr
        ⟨Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_left _ _) (by omega)),
         Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)⟩⟩
    have hdiv := Nat.div_le_div_right (c := 256) hv'
    exact maxXExact_go_mono caps k _ _ _ _ (by omega) hv'

theorem maxXExact_bound (x v : Nat → Nat) (ac ask : Bool) (t0 x0 v0 tC vC_hi : Nat)
    (ht : t0 ≤ tC) (hx0 : x t0 ≤ x0) (hv0 : v t0 ≤ v0)
    (hcap : ∀ k, t0 ≤ k → k ≤ tC → v k ≤ wVMaxR)
    (hfwd : ∀ k, t0 ≤ k → k < tC → v (k + 1) ≤ v k + 456)
    (hvC : vC_hi * 256 ≤ v tC ∧ v tC ≤ vC_hi * 256 + 255)
    (hback : ∀ k, t0 ≤ k → k < tC →
      (v k ≤ v (k + 1) + 456) ∨
      (ac = true ∧ 24 * 256 ≤ v (k + 1) ∧ v (k + 1) ≤ 24 * 256 + 255) ∨
      (ask = true ∧ v k ≤ 10 * 256 + 255 ∧ v (k + 1) ≤ 456))
    (hxStep : ∀ k, t0 ≤ k → k < tC → x (k + 1) ≤ x k + 16 * (v (k + 1) / 256)) :
    x tC ≤ maxXExact ac ask t0 x0 v0 tC vC_hi := by
  have hb := backIter_sound v t0 tC vC_hi ac ask ht hcap hvC hback hfwd
  have hget := backCapsArr_getD ac ask vC_hi (tC - t0)
  let caps := backCapsArr ac ask vC_hi (tC - t0)
  have hgo : ∀ (rem i : Nat), i + rem = tC → t0 ≤ i →
      x tC ≤ maxXExact.go caps rem (x i) (v i) := by
    intro rem
    induction rem with
    | zero =>
      intro i hsum _; have hi : i = tC := by omega
      subst hi; unfold maxXExact.go; exact Nat.le_refl _
    | succ k ih =>
      intro i hsum hi
      have hsub_eq : tC - k = i + 1 := by omega
      have hcap1 : v (i + 1) ≤ caps.getD k wVMaxR := by
        dsimp [caps]; rw [hget k (by omega)]
        have hb' := (hb k (by omega)).2.1
        rwa [hsub_eq] at hb'
      have hv1 : v (i + 1) ≤ Nat.min wVMaxR (Nat.min (v i + 456) (caps.getD k wVMaxR)) :=
        Nat.le_min.mpr ⟨hcap (i + 1) (by omega) (by omega), Nat.le_min.mpr ⟨hfwd i hi (by omega), hcap1⟩⟩
      have hx1 : x (i + 1) ≤ x i + 16 * (Nat.min wVMaxR (Nat.min (v i + 456) (caps.getD k wVMaxR)) / 256) := by
        have := hxStep i hi (by omega)
        have hdiv := Nat.div_le_div_right (c := 256) hv1
        omega
      unfold maxXExact.go
      exact Nat.le_trans (ih (i + 1) (by omega) (by omega)) (maxXExact_go_mono caps k _ _ _ _ hx1 hv1)
  have h0 := hgo (tC - t0) t0 (by omega) (Nat.le_refl t0)
  unfold maxXExact
  exact Nat.le_trans h0 (maxXExact_go_mono caps (tC - t0) (x t0) x0 (v t0) v0 hx0 hv0)

theorem minRetExact_sound (xl vl : Nat → Int) (vC_hi drop addDrop addGround ret : Nat)
    (hret_pos : 0 < ret) (hret : ret < 120) (hdrop : drop ≤ ret)
    (hadd_ok : 456 ≤ addDrop ∨ ∀ j, j < ret → vl j < 25 * 256)
    (haddG_ok : addGround ≤ 10 * 256 + 456)
    (hxl0 : (warpShaftX24 : Int) ≤ xl 0)
    (hvl0 : (vC_hi * 256 : Int) ≤ vl 0)
    (hstep : ∀ j, j < ret →
      let j1 := j + 1
      let vlim :=
        if j1 ≤ drop then
          if 25 * 256 ≤ vl j then vl j - 456
          else max (-24 * 256) (vl j - addDrop)
        else
          let vn := max (-40 * 256) (vl j - addGround)
          if 24 * 256 ≤ vl j then min vn (24 * 256)
          else if vl j ≤ 10 * 256 + 255 then min vn (-456) else vn
      vlim ≤ vl j1 ∧ xl j + 16 * (vl j1 / 256) ≤ xl j1)
    (hgoal : xl ret ≤ (warpPipeX24Max : Int)) :
    minRetExact vC_hi drop addDrop addGround ≤ ret := by
  let vlimOf (j : Nat) (v : Int) : Int :=
    if j + 1 ≤ drop then
      if 25 * 256 ≤ v then v - 456 else max (-24 * 256) (v - addDrop)
    else
      let vn := max (-40 * 256) (v - addGround)
      if 24 * 256 ≤ v then min vn (24 * 256)
      else if v ≤ 10 * 256 + 255 then min vn (-456) else vn
  have hlim_mono : ∀ (j : Nat) (va vb : Int), j < ret → va ≤ vb → vb ≤ vl j →
      vlimOf j va ≤ vlimOf j vb := by
    intro j va vb hj hle hvb
    dsimp [vlimOf]
    by_cases hd : j + 1 ≤ drop
    · rw [ite_eq_left hd, ite_eq_left hd]
      by_cases h1 : (6400 : Int) ≤ va
      · rw [ite_eq_left h1, ite_eq_left (by omega : (6400 : Int) ≤ vb)]; omega
      · rw [ite_eq_right h1]
        by_cases h2 : (6400 : Int) ≤ vb
        · rcases hadd_ok with h456 | hlt25
          · rw [ite_eq_left h2]; omega
          · exfalso; have := hlt25 j hj; omega
        · rw [ite_eq_right h2]; omega
    · rw [ite_eq_right hd, ite_eq_right hd]
      by_cases ha24 : (6144 : Int) ≤ va <;> by_cases hb24 : (6144 : Int) ≤ vb
      · rw [ite_eq_left ha24, ite_eq_left hb24]; omega
      · omega
      · rw [ite_eq_right ha24, ite_eq_left hb24]
        by_cases ha10 : va ≤ (2815 : Int) <;> (first | rw [ite_eq_left ha10] | rw [ite_eq_right ha10]) <;> omega
      · rw [ite_eq_right ha24, ite_eq_right hb24]
        by_cases ha10 : va ≤ (2815 : Int) <;> by_cases hb10 : vb ≤ (2815 : Int) <;>
          (try rw [ite_eq_left ha10]) <;> (try rw [ite_eq_right ha10]) <;>
          (try rw [ite_eq_left hb10]) <;> (try rw [ite_eq_right hb10]) <;> omega
  have hgo : ∀ (fuel j : Nat) (xa va : Int),
      ret - j ≤ fuel → j < ret → xa ≤ xl j → va ≤ vl j →
      minRetExact.go drop addDrop addGround j xa va ≤ ret := by
    intro fuel
    induction fuel with
    | zero => intro j _ _ hf hj; omega
    | succ f ih =>
      intro j xa va hf hj hxa hva
      unfold minRetExact.go
      rw [ite_eq_right (by omega : ¬(120 ≤ j))]
      obtain ⟨hv1, hx1⟩ := hstep j hj
      have hvm : vlimOf j va ≤ vlimOf j (vl j) := hlim_mono j va (vl j) hj hva (Int.le_refl _)
      have hva' : vlimOf j va ≤ vl (j + 1) := Int.le_trans hvm hv1
      have hdiv := Int.ediv_le_ediv (by decide : (0 : Int) < 256) hva'
      have hxa' : xa + 16 * (vlimOf j va / 256) ≤ xl (j + 1) := by omega
      change (if xa + 16 * (vlimOf j va / 256) ≤ (warpPipeX24Max : Int) ∧ drop ≤ j + 1 then j + 1
              else minRetExact.go drop addDrop addGround (j + 1) (xa + 16 * (vlimOf j va / 256)) (vlimOf j va)) ≤ ret
      by_cases hdone : xa + 16 * (vlimOf j va / 256) ≤ (warpPipeX24Max : Int) ∧ drop ≤ j + 1
      · rw [ite_eq_left hdone]; omega
      · rw [ite_eq_right hdone]
        by_cases hj1 : j + 1 < ret
        · exact ih (j + 1) _ _ (by omega) hj1 hxa' hva'
        · exfalso
          have hjeq : j + 1 = ret := by omega
          rw [hjeq] at hxa' hdone
          exact hdone ⟨Int.le_trans hxa' hgoal, by omega⟩
  unfold minRetExact
  exact hgo 120 0 warpShaftX24 (vC_hi * 256) (by omega) hret_pos hxl0 hvl0

private theorem s8_b8_band {z : Int} (h1 : -128 ≤ z) (h2 : z ≤ 127) : s8 (b8 z) = z := by
  unfold s8 b8
  by_cases hz : 0 ≤ z
  · have hm : z % 256 = z := by omega
    rw [hm]
    have htn : (UInt8.ofNat z.toNat).toNat = z.toNat := by change z.toNat % 256 = z.toNat; omega
    rw [htn]; split <;> omega
  · have hm : z % 256 = z + 256 := by omega
    rw [hm]
    have htn : (UInt8.ofNat (z + 256).toNat).toNat = (z + 256).toNat := by
      change (z + 256).toNat % 256 = (z + 256).toNat; omega
    rw [htn]; split <;> omega

private theorem capR_xPhysIdx_ge24 (st lr md xabs : Nat) (rspd : Bool) (ab rtmr : Nat) :
    24 ≤ capR (xPhysIdx st lr md xabs rspd ab rtmr).1 := by
  unfold xPhysIdx
  by_cases h0 : st = 0
  · rw [ite_eq_left h0]
    by_cases hlm : lr = md
    · rw [ite_eq_left hlm]
      by_cases hr : ab &&& 0x40 ≠ 0 ∨ rtmr ≠ 0
      · rw [ite_eq_left hr]; change (24 : Int) ≤ 40; decide
      · rw [ite_eq_right hr]; change (24 : Int) ≤ 24; decide
    · rw [ite_eq_right hlm]; change (24 : Int) ≤ 24; decide
  · rw [ite_eq_right h0]
    by_cases h25 : xabs ≥ 0x19
    · rw [ite_eq_left h25]; change (24 : Int) ≤ 40; decide
    · rw [ite_eq_right h25]; change (24 : Int) ≤ 24; decide

private theorem horizStep_mf_lt (vj_st lr lrA : Nat) (sp1 : Int) (mf1 : Nat) (maxR : Int) (add : Nat)
    (hmf1 : mf1 < 256) :
    (horizStep vj_st lr lrA sp1 mf1 maxR add).2 < 256 := by
  unfold horizStep
  by_cases hrun : vj_st = 0 ∨ lr ≠ 0
  · rw [ite_eq_left hrun]
    by_cases hA : lrA &&& 1 ≠ 0 ∨ (lrA = 0 ∧ sp1 < 0)
    · rw [ite_eq_left hA]; exact Nat.mod_lt _ (by decide)
    · rw [ite_eq_right hA]
      by_cases hB : lrA &&& 2 ≠ 0 ∨ (lrA = 0 ∧ 0 < sp1)
      · rw [ite_eq_left hB]; exact Nat.mod_lt _ (by decide)
      · rw [ite_eq_right hB]; exact hmf1
  · rw [ite_eq_right hrun]; exact hmf1

private theorem horizStep_fwd_le (vj_st lr lrA : Nat) (sp1 : Int) (mf1 : Nat) (maxR : Int) (add : Nat)
    (hmf1 : mf1 < 256) (hadd : add ≤ 456) (hmax_pos : 0 < maxR) :
    let r := horizStep vj_st lr lrA sp1 mf1 maxR add
    r.1 * 256 + r.2 ≤ sp1 * 256 + mf1 + 456 ∨ r.1 < 0 := by
  have hdm := Nat.div_add_mod (mf1 + add) 256
  have hdm_a := Nat.div_add_mod add 256
  have hmod := Nat.mod_lt (mf1 + add) (by decide : 0 < 256)
  have hmd2 := Nat.mod_lt (mf1 + 256 - add % 256) (by decide : 0 < 256)
  dsimp only; unfold horizStep
  by_cases hrun : vj_st = 0 ∨ lr ≠ 0
  · rw [ite_eq_left hrun]
    by_cases hA : lrA &&& 1 ≠ 0 ∨ (lrA = 0 ∧ sp1 < 0)
    · rw [ite_eq_left hA]; dsimp only; left; split <;> omega
    · rw [ite_eq_right hA]
      by_cases hB : lrA &&& 2 ≠ 0 ∨ (lrA = 0 ∧ 0 < sp1)
      · rw [ite_eq_left hB]; dsimp only
        by_cases hneg : add % 256 > mf1
        · rw [ite_eq_left hneg]
          by_cases hcl : sp1 - (add / 256 : Nat) - 1 < -maxR
          · rw [ite_eq_left hcl]; right; omega
          · rw [ite_eq_right hcl]; left; omega
        · rw [ite_eq_right hneg]
          by_cases hcl : sp1 - (add / 256 : Nat) - 0 < -maxR
          · rw [ite_eq_left hcl]; right; omega
          · rw [ite_eq_right hcl]; left; omega
      · rw [ite_eq_right hB]; left; omega
  · rw [ite_eq_right hrun]; left; omega

private theorem horizStep_sub_ge (vj_st lr lrA : Nat) (sp1 : Int) (mf1 : Nat) (maxR : Int) (add : Nat)
    (hmf1 : mf1 < 256) (hadd : add ≤ 456) (hsp_cap : -maxR ≤ sp1) (hsp_le : sp1 ≤ maxR) :
    let r := horizStep vj_st lr lrA sp1 mf1 maxR add
    sp1 * 256 + mf1 - 456 ≤ r.1 * 256 + r.2 ∨ (-maxR * 256 ≤ r.1 * 256 + r.2 ∧ sp1 * 256 + mf1 - 456 < -maxR * 256) := by
  have hdm := Nat.div_add_mod (mf1 + add) 256
  have hdm_a := Nat.div_add_mod add 256
  have hmod := Nat.mod_lt (mf1 + add) (by decide : 0 < 256)
  have hmd2 := Nat.mod_lt (mf1 + 256 - add % 256) (by decide : 0 < 256)
  dsimp only; unfold horizStep
  by_cases hrun : vj_st = 0 ∨ lr ≠ 0
  · rw [ite_eq_left hrun]
    by_cases hA : lrA &&& 1 ≠ 0 ∨ (lrA = 0 ∧ sp1 < 0)
    · rw [ite_eq_left hA]; dsimp only; left; split <;> omega
    · rw [ite_eq_right hA]
      by_cases hB : lrA &&& 2 ≠ 0 ∨ (lrA = 0 ∧ 0 < sp1)
      · rw [ite_eq_left hB]; dsimp only
        by_cases hneg : add % 256 > mf1
        · rw [ite_eq_left hneg]
          by_cases hcl : sp1 - (add / 256 : Nat) - 1 < -maxR
          · rw [ite_eq_left hcl]; right; omega
          · rw [ite_eq_right hcl]; left; omega
        · rw [ite_eq_right hneg]
          by_cases hcl : sp1 - (add / 256 : Nat) - 0 < -maxR
          · rw [ite_eq_left hcl]; right; omega
          · rw [ite_eq_right hcl]; left; omega
      · rw [ite_eq_right hB]; left; omega
  · rw [ite_eq_right hrun]; left; omega

/-- Exact per-step forward, backward (`clamp24 + skid10`), and position bounds for `stepWarp`. -/
theorem stepWarp_vel_pos_bounds (s : FState) (p : Nat) (hinv : WarpInv s) :
    let v0 := v0ROf s
    let v1 := v0ROf (stepWarp s p)
    (v1 ≤ wVMaxR ∧
     v1 ≤ v0 + 456 ∧
     ((v0 ≤ v1 + 456) ∨
      (s.state = 0 ∧ 24 * 256 ≤ v1 ∧ v1 ≤ 24 * 256 + 255) ∨
      (s.state = 0 ∧ v0 ≤ 10 * 256 + 255 ∧ v1 ≤ 456)) ∧
     (stepWarp s p).x24 ≤ s.x24 + 16 * (v1 / 256)) ∨ (stepWarp s p).vx = 0 := by
  have hlo := hinv.1.2.1; have hhi := hinv.1.2.2.1
  let pv0 : VState :=
    ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
     p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
  let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
  let vj := if pji then initJump pv0 else pv0
  let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
  let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
  let maxR := capR yi
  let add := if s.facing = s.md then fric zi else 2 * fric zi
  let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
  let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
  have hcapB := capR_bounds yi
  have hcap_ge24 : 24 ≤ maxR := capR_xPhysIdx_ge24 vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0
  have hadd_le : add ≤ 456 := by
    have hf : fric zi ≤ 228 := by dsimp [zi]; unfold fric; split <;> decide
    dsimp [add]; split <;> omega
  have hvx1 := vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
  have hband := horizStep_band vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
    hcapB.1 hcapB.2 hvx1.1 hvx1.2.1
  have hs8_eq : s8 (b8 sp2t.1) = sp2t.1 :=
    s8_b8_band (Int.le_trans (by decide) hband.1) (Int.le_trans hband.2 (by decide))
  have hmf2_lt : sp2t.2 < 256 :=
    horizStep_mf_lt vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add vx1t.2.1.toNat_lt
  have hmf2_eq : (UInt8.ofNat sp2t.2).toNat = sp2t.2 := by
    change sp2t.2 % 256 = sp2t.2; exact Nat.mod_eq_of_lt hmf2_lt
  have hsp1_le : s8 vx1t.1 * 256 + vx1t.2.1.toNat ≤ (v0ROf s : Int) := by
    have := hvx1.1; have := hvx1.2.1; have := s.xmf.toNat_lt; unfold v0ROf
    rcases hvx1.2.2 with ⟨hv, hm⟩ | ⟨hv, hm⟩
    · rw [hv, hm]; split <;> omega
    · rw [hv, hm]; simp [show s8 0 = 0 by decide]
  have h_v0_le : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
      {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
      vx2 = b8 sp2t.1 → xmf2 = UInt8.ofNat sp2t.2 →
      let t := if c1 then if c2 then (y &&& 0xF0, (0 : UInt8), (0 : UInt8), 0, vx2, xmf2, 0xFF)
               else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
               else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
      (if s8 t.2.2.2.2.1 < 0 then 0 else (s8 t.2.2.2.2.1).toNat * 256 + t.2.2.2.2.2.1.toNat) =
        (if sp2t.1 < 0 then 0 else sp2t.1.toNat * 256 + sp2t.2) ∨ t.2.2.2.2.1 = 0 := by
    intro c1 c2 _ _ _ _ _ _ _ _ _ hvxE hmfE
    subst hvxE; subst hmfE
    by_cases hc1 : c1
    · by_cases hc2 : c2
      · left; simp [hc1, hc2, hs8_eq, hmf2_eq]
      · right; simp [hc1, hc2]
    · left; simp [hc1, hs8_eq, hmf2_eq]
  have hsp2_cap : sp2t.1 * 256 + sp2t.2 ≤ (wVMaxR : Int) := by
    have h2 : sp2t.1 ≤ 40 := hband.2
    have h3 : (sp2t.2 : Int) < 256 := Int.ofNat_lt.mpr hmf2_lt
    unfold wVMaxR; omega
  have hsp2_fwd : (if sp2t.1 < 0 then 0 else sp2t.1.toNat * 256 + sp2t.2) ≤ v0ROf s + 456 := by
    rcases horizStep_fwd_le vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add vx1t.2.1.toNat_lt hadd_le (by omega) with h1 | hneg
    · split
      · omega
      · rename_i hnn
        have hsp_eq : (sp2t.1.toNat : Int) = sp2t.1 := by omega
        have h1' : sp2t.1 * 256 + sp2t.2 ≤ s8 vx1t.1 * 256 + vx1t.2.1.toNat + 456 := h1
        omega
    · rw [ite_eq_left hneg]; omega
  have hdm := Nat.div_add_mod (vx1t.2.1.toNat + add) 256
  have hdm_a := Nat.div_add_mod add 256
  have hmf1 := vx1t.2.1.toNat_lt
  have hmod := Nat.mod_lt (vx1t.2.1.toNat + add) (by decide : 0 < 256)
  have hmd2 := Nat.mod_lt (vx1t.2.1.toNat + 256 - add % 256) (by decide : 0 < 256)
  have hsp2_back : (v0ROf s : Int) ≤ (if sp2t.1 < 0 then 0 else sp2t.1.toNat * 256 + sp2t.2 : Nat) + 456 ∨
      (s.state = 0 ∧ 24 * 256 ≤ (if sp2t.1 < 0 then 0 else sp2t.1.toNat * 256 + sp2t.2 : Nat) ∧
       (if sp2t.1 < 0 then 0 else sp2t.1.toNat * 256 + sp2t.2 : Nat) ≤ 24 * 256 + 255) ∨
      (s.state = 0 ∧ v0ROf s ≤ 10 * 256 + 255 ∧ (if sp2t.1 < 0 then 0 else sp2t.1.toNat * 256 + sp2t.2 : Nat) ≤ 456) := by
    have hst0_of_vj0 : vj.state = 0 → s.state = 0 := by
      intro hvj0; dsimp [vj] at hvj0
      by_cases hj : pji
      · rw [ite_eq_left hj, initJump_state] at hvj0; cases hvj0
      · rw [ite_eq_right hj] at hvj0; exact hvj0
    rcases hvx1.2.2 with ⟨hv1, hm1⟩ | ⟨hv1, hm1⟩
    · have hsp1_eq : (if s8 vx1t.1 < 0 then 0 else s8 vx1t.1 * 256 + vx1t.2.1.toNat) = (v0ROf s : Int) := by
        rw [hv1, hm1]; unfold v0ROf; split <;> omega
      have hmax_cases : maxR = 40 ∨ maxR = 24 := by
        dsimp [maxR, yi]; unfold xPhysIdx
        by_cases h0 : vj.state = 0
        · rw [ite_eq_left h0]
          by_cases hlm : lr = s.md
          · rw [ite_eq_left hlm]
            by_cases hr : (p &&& 0xC0) &&& 0x40 ≠ 0 ∨ rtmr0 ≠ 0
            · rw [ite_eq_left hr]; exact Or.inl rfl
            · rw [ite_eq_right hr]; exact Or.inr rfl
          · rw [ite_eq_right hlm]; exact Or.inr rfl
        · rw [ite_eq_right h0]
          by_cases h25 : (s8 s.vx).natAbs ≥ 0x19
          · rw [ite_eq_left h25]; exact Or.inl rfl
          · rw [ite_eq_right h25]; exact Or.inr rfl
      by_cases hrun : vj.state = 0 ∨ lr ≠ 0
      · by_cases hA : (lr &&& s.col) &&& 1 ≠ 0 ∨ (lr &&& s.col = 0 ∧ s8 vx1t.1 < 0)
        · have hsp_eq : sp2t = (if maxR ≤ s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat) then maxR
              else s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat), (vx1t.2.1.toNat + add) % 256) := by
            dsimp [sp2t]; unfold horizStep; rw [ite_eq_left hrun, ite_eq_left hA]; rfl
          have hsp1_eq_fst := congrArg Prod.fst hsp_eq
          have hsp1_eq_snd := congrArg Prod.snd hsp_eq
          simp only [hsp1_eq_fst, hsp1_eq_snd]
          by_cases hsp : maxR ≤ s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat)
          · simp only [hsp, ↓reduceIte]
            rcases hmax_cases with h40 | h24
            · left; rw [h40]; simp only [show ¬((40 : Int) < 0) by decide, ↓reduceIte]
              have hvx_le40 : s8 vx1t.1 ≤ 40 := hvx1.2.1
              have hvx_lo40 : -40 ≤ s8 vx1t.1 := hvx1.1
              have hdiv_le : ((vx1t.2.1.toNat + add) / 256 : Nat) ≤ 2 := by omega
              change (v0ROf s : Int) ≤ (40 * 256 + (vx1t.2.1.toNat + add) % 256 : Nat) + 456
              omega
            · by_cases hvj0 : vj.state = 0
              · right; left; refine ⟨hst0_of_vj0 hvj0, ?_, ?_⟩
                · rw [h24]; simp
                · rw [h24]; simp; omega
              · left
                have h25 : ¬((s8 s.vx).natAbs ≥ 0x19) := by
                  intro hge; dsimp [maxR, yi] at h24; unfold xPhysIdx at h24; rw [ite_eq_right hvj0, ite_eq_left hge] at h24; simp [capR] at h24
                have hv_le24 : s8 vx1t.1 ≤ 24 := by rw [hv1]; omega
                rw [h24]; simp only [show ¬((24 : Int) < 0) by decide, ↓reduceIte]; omega
          · simp only [hsp, ↓reduceIte]; left; split <;> omega
        · by_cases hB : (lr &&& s.col) &&& 2 ≠ 0 ∨ (lr &&& s.col = 0 ∧ 0 < s8 vx1t.1)
          · have hsp_eq : sp2t = (if s8 vx1t.1 - (add / 256 : Nat) - (if add % 256 > vx1t.2.1.toNat then 1 else 0) < -maxR then -maxR
                else s8 vx1t.1 - (add / 256 : Nat) - (if add % 256 > vx1t.2.1.toNat then 1 else 0),
                (vx1t.2.1.toNat + 256 - add % 256) % 256) := by
              dsimp [sp2t]; unfold horizStep; rw [ite_eq_left hrun, ite_eq_right hA, ite_eq_left hB]; rfl
            have hsp1_eq_fst := congrArg Prod.fst hsp_eq
            have hsp1_eq_snd := congrArg Prod.snd hsp_eq
            simp only [hsp1_eq_fst, hsp1_eq_snd]
            by_cases hng : add % 256 > vx1t.2.1.toNat
            · simp only [hng, ↓reduceIte]; left
              by_cases hcl : s8 vx1t.1 - (add / 256 : Nat) - 1 < -maxR
              · simp only [hcl, show -maxR < 0 by omega, ↓reduceIte]; omega
              · simp only [hcl, ↓reduceIte]; split <;> omega
            · simp only [hng, ↓reduceIte]; left
              by_cases hcl : s8 vx1t.1 - (add / 256 : Nat) - 0 < -maxR
              · simp only [hcl, show -maxR < 0 by omega, ↓reduceIte]; omega
              · simp only [hcl, ↓reduceIte]; split <;> omega
          · have hsp_eq : sp2t = (s8 vx1t.1, vx1t.2.1.toNat) := by
              dsimp [sp2t]; unfold horizStep; rw [ite_eq_left hrun, ite_eq_right hA, ite_eq_right hB]
            rw [hsp_eq]; left; split <;> omega
      · have hsp_eq : sp2t = (s8 vx1t.1, vx1t.2.1.toNat) := by
          dsimp [sp2t]; unfold horizStep; rw [ite_eq_right hrun]
        rw [hsp_eq]; left; split <;> omega
    · by_cases hs0 : vj.state = 0 ∧ (s8 s.vx).natAbs < 11
      · have hv0_le10 : v0ROf s ≤ 10 * 256 + 255 := by
          have := s.xmf.toNat_lt; unfold v0ROf; split <;> omega
        have hsp2_le456 : (if sp2t.1 < 0 then 0 else sp2t.1.toNat * 256 + sp2t.2) ≤ 456 := by
          have h0s : s8 vx1t.1 = 0 := by rw [hv1]; decide
          have hm0 : vx1t.2.1.toNat = 0 := by rw [hm1]; rfl
          rcases horizStep_fwd_le vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add vx1t.2.1.toNat_lt hadd_le (by omega) with hf | hneg
          · rw [h0s, hm0] at hf
            split
            · omega
            · rename_i hnn
              have hsp_eq : (sp2t.1.toNat : Int) = sp2t.1 := by omega
              have hf' : sp2t.1 * 256 + (sp2t.2 : Int) ≤ 456 := by
                have hhf : sp2t.1 * 256 + (sp2t.2 : Int) ≤ 0 * 256 + (0 : Nat) + 456 := by
                  have hsp_def : (horizStep vj.state lr (lr &&& s.col) 0 0 maxR add) = sp2t := by
                    dsimp [sp2t]; rw [h0s, hm0]
                  rw [← hsp_def]; exact hf
                omega
              have h1 : (sp2t.1.toNat * 256 + sp2t.2 : Int) ≤ 456 := by
                rw [hsp_eq]; exact hf'
              exact Int.ofNat_le.mp h1
          · rw [ite_eq_left hneg]; omega
        right; right; exact ⟨hst0_of_vj0 hs0.1, hv0_le10, hsp2_le456⟩
      · left
        have hsv0 : s.vx = 0 := by
          by_cases hvj0 : vj.state = 0
          · have hge11 : ¬((s8 s.vx).natAbs < 11) := fun h => hs0 ⟨hvj0, h⟩
            change (vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p).1 = 0 at hv1
            unfold vx1Step at hv1; rw [ite_eq_left hvj0] at hv1; dsimp only at hv1
            by_cases h28 : (s8 s.vx).natAbs ≥ 0x1C
            · rw [ite_eq_left h28] at hv1; exact hv1
            · rw [ite_eq_right h28] at hv1
              by_cases hp7 : p &&& 0x7F ≠ 0
              · rw [ite_eq_left hp7] at hv1
                by_cases hlm : lr = s.md
                · rw [ite_eq_left hlm] at hv1; exact hv1
                · rw [ite_eq_right hlm, ite_eq_right (by omega : ¬((s8 s.vx).natAbs < 0x0B))] at hv1; exact hv1
              · rw [ite_eq_right hp7] at hv1; exact hv1
          · change (vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p).1 = 0 at hv1
            unfold vx1Step at hv1; rw [ite_eq_right hvj0] at hv1; exact hv1
        have hv0_le255 : v0ROf s ≤ 255 := by
          unfold v0ROf; rw [hsv0]; have := s.xmf.toNat_lt; simp [show s8 0 = 0 by decide]; omega
        omega
  have hcol_res : v0ROf (stepWarp s p) = (if sp2t.1 < 0 then 0 else sp2t.1.toNat * 256 + sp2t.2) ∨ (stepWarp s p).vx = 0 := by
    unfold stepWarp v0ROf; dsimp only; exact h_v0_le rfl rfl
  rcases hcol_res with hveq | hzero
  · left
    have hsp1_le_w : (if sp2t.1 < 0 then 0 else sp2t.1.toNat * 256 + sp2t.2) ≤ wVMaxR := by split <;> omega
    have hx_le : (stepWarp s p).x24 ≤ s.x24 + 16 * ((if sp2t.1 < 0 then 0 else sp2t.1.toNat * 256 + sp2t.2) / 256) := by
      show ((s.x24 : Int) + 16 * sp2t.1).toNat ≤ _
      by_cases hn : sp2t.1 < 0
      · rw [ite_eq_left hn]; omega
      · rw [ite_eq_right hn]
        have hdiv : sp2t.1.toNat = (sp2t.1.toNat * 256 + sp2t.2) / 256 := by omega
        rw [← hdiv]; omega
    have hback_nat : v0ROf s ≤ (if sp2t.1 < 0 then 0 else sp2t.1.toNat * 256 + sp2t.2) + 456 ∨
        (s.state = 0 ∧ 24 * 256 ≤ (if sp2t.1 < 0 then 0 else sp2t.1.toNat * 256 + sp2t.2) ∧
         (if sp2t.1 < 0 then 0 else sp2t.1.toNat * 256 + sp2t.2) ≤ 24 * 256 + 255) ∨
        (s.state = 0 ∧ v0ROf s ≤ 10 * 256 + 255 ∧ (if sp2t.1 < 0 then 0 else sp2t.1.toNat * 256 + sp2t.2) ≤ 456) := by
      rcases hsp2_back with h1 | h2 | h3
      · left; omega
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    exact ⟨by rw [hveq]; exact hsp1_le_w, by rw [hveq]; exact hsp2_fwd,
           by rw [hveq]; exact hback_nat, by rw [hveq]; exact hx_le⟩
  · right; exact hzero

/-- Unconditional single-step `ALL-456` upper bound for `stepWarp` (holds even WITH wall hits). -/
theorem stepWarp_le_monoRSimple_step (s : FState) (p : Nat) (hinv : WarpInv s) :
    let v' := Nat.min wVMaxR (v0ROf s + 456)
    v0ROf (stepWarp s p) ≤ v' ∧ (stepWarp s p).x24 ≤ s.x24 + 16 * (v' / 256) := by
  rcases stepWarp_vel_pos_bounds s p hinv with ⟨hc, hf, _, hx⟩ | hzero
  · have hle : v0ROf (stepWarp s p) ≤ Nat.min wVMaxR (v0ROf s + 456) := Nat.le_min.mpr ⟨hc, hf⟩
    have hdiv := Nat.div_le_div_right (c := 256) hle
    exact ⟨hle, by omega⟩
  · have hhi := hinv.1.2.2.1; have hlo := hinv.1.2.1
    have hsp_le : (stepWarp s p).x24 ≤ s.x24 + 16 * (Nat.min wVMaxR (v0ROf s + 456) / 256) := by
      let pv0 : VState :=
        ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
         p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
      let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
      let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
      let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
      let vj := if pji then initJump pv0 else pv0
      let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
      let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
      let maxR := capR yi
      let add := if s.facing = s.md then fric zi else 2 * fric zi
      let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
      let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
      have hcapB := capR_bounds yi
      have hadd_le : add ≤ 456 := by
        have hf : fric zi ≤ 228 := by dsimp [zi]; unfold fric; split <;> decide
        dsimp [add]; split <;> omega
      have hvx1 := vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
      have hband := horizStep_band vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
        hcapB.1 hcapB.2 hvx1.1 hvx1.2.1
      have hsp1_le : s8 vx1t.1 * 256 + vx1t.2.1.toNat ≤ (v0ROf s : Int) := by
        have := hvx1.1; have := hvx1.2.1; have := s.xmf.toNat_lt; unfold v0ROf
        rcases hvx1.2.2 with ⟨hv, hm⟩ | ⟨hv, hm⟩
        · rw [hv, hm]; split <;> omega
        · rw [hv, hm]; simp [show s8 0 = 0 by decide]
      have hdm := Nat.div_add_mod (vx1t.2.1.toNat + add) 256
      have hdm_a := Nat.div_add_mod add 256
      have hmf1 := vx1t.2.1.toNat_lt
      have hmod := Nat.mod_lt (vx1t.2.1.toNat + add) (by decide : 0 < 256)
      have hmd2 := Nat.mod_lt (vx1t.2.1.toNat + 256 - add % 256) (by decide : 0 < 256)
      have hcap_ge := capR_xPhysIdx_ge24 vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0
      have hmax_pos : 0 < maxR := by have h24 : (24 : Int) ≤ maxR := hcap_ge; omega
      have hsp2_fwd : sp2t.1 ≤ (Nat.min wVMaxR (v0ROf s + 456) / 256 : Nat) := by
        rcases horizStep_fwd_le vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add vx1t.2.1.toNat_lt hadd_le hmax_pos with hf | hneg
        · have h2 : sp2t.1 ≤ 40 := hband.2
          have hmf2 : sp2t.2 < 256 :=
            horizStep_mf_lt vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add vx1t.2.1.toNat_lt
          have hsp_le_v0 : sp2t.1 * 256 ≤ (v0ROf s : Int) + 456 := by
            have hf' : sp2t.1 * 256 + (sp2t.2 : Int) ≤ s8 vx1t.1 * 256 + (vx1t.2.1.toNat : Int) + 456 := hf
            have hmf0 : (0 : Int) ≤ (sp2t.2 : Int) := Int.natCast_nonneg _
            omega
          have hsp_le_w : sp2t.1 * 256 ≤ (wVMaxR : Int) := by unfold wVMaxR; omega
          have hmin_le : sp2t.1 * 256 ≤ (Nat.min wVMaxR (v0ROf s + 456) : Int) := by
            by_cases hm : wVMaxR ≤ v0ROf s + 456
            · rw [show wVMaxR.min (v0ROf s + 456) = wVMaxR from Nat.min_eq_left hm]; exact hsp_le_w
            · rw [show wVMaxR.min (v0ROf s + 456) = v0ROf s + 456 from Nat.min_eq_right (by omega)]; exact hsp_le_v0
          omega
        · have hneg' : sp2t.1 < 0 := hneg
          have hge0 : (0 : Int) ≤ (Nat.min wVMaxR (v0ROf s + 456) / 256 : Nat) := Int.natCast_nonneg _
          omega
      show ((s.x24 : Int) + 16 * sp2t.1).toNat ≤ s.x24 + 16 * (Nat.min wVMaxR (v0ROf s + 456) / 256)
      have hdiv_ge : (0 : Int) ≤ (Nat.min wVMaxR (v0ROf s + 456) / 256 : Nat) := Int.natCast_nonneg _
      omega
    have hv0 : v0ROf (stepWarp s p) ≤ 255 := by
      unfold v0ROf; rw [hzero]; simp [show s8 0 = 0 by decide]; have := (stepWarp s p).xmf.toNat_lt; omega
    exact ⟨by
      have hm : 456 ≤ Nat.min wVMaxR (v0ROf s + 456) := Nat.le_min.mpr ⟨by unfold wVMaxR; decide, by omega⟩
      omega, hsp_le⟩

/-- Factored per-step drop-and-return bound for `stepWarp` (incl. `hvl_ge_m24` on `j < drop`
and ground `skid10` on `j1 > drop`). -/
private theorem stepWarp_drop_step_sound (s : FState) (p : Nat) (hinv : WarpInv s)
    (drop j : Nat) (hno0 : (stepWarp s p).vx ≠ 0) (hair : j < drop → s.state ≠ 0)
    (hvl_ge_m24 : j < drop → -24 * 256 ≤ signedV s) :
    let vl0 := signedV s
    let vl1 := signedV (stepWarp s p)
    let vlim :=
      if j + 1 ≤ drop then
        if 25 * 256 ≤ vl0 then vl0 - 456 else max (-24 * 256) (vl0 - 456)
      else
        let vn := max (-40 * 256) (vl0 - 456)
        if 24 * 256 ≤ vl0 then min vn (24 * 256)
        else if vl0 ≤ 10 * 256 + 255 then min vn (-456) else vn
    vlim ≤ vl1 ∧ (s.x24 : Int) + 16 * (vl1 / 256) ≤ ((stepWarp s p).x24 : Int) := by
  have hlo := hinv.1.2.1; have hhi := hinv.1.2.2.1
  let pv0 : VState :=
    ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
     p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
  let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
  let vj := if pji then initJump pv0 else pv0
  let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
  let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
  let maxR := capR yi
  let add := if s.facing = s.md then fric zi else 2 * fric zi
  let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
  let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
  have hcapB := capR_bounds yi
  have hadd_le : add ≤ 456 := by
    have hf : fric zi ≤ 228 := by dsimp [zi]; unfold fric; split <;> decide
    dsimp [add]; split <;> omega
  have hvx1 := vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
  have hband := horizStep_band vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
    hcapB.1 hcapB.2 hvx1.1 hvx1.2.1
  have hs8_eq : s8 (b8 sp2t.1) = sp2t.1 :=
    s8_b8_band (Int.le_trans (by decide) hband.1) (Int.le_trans hband.2 (by decide))
  have hmf2_lt : sp2t.2 < 256 :=
    horizStep_mf_lt vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add vx1t.2.1.toNat_lt
  have hmf2_eq : (UInt8.ofNat sp2t.2).toNat = sp2t.2 := by
    change sp2t.2 % 256 = sp2t.2; exact Nat.mod_eq_of_lt hmf2_lt
  have hsv_eq : signedV (stepWarp s p) = sp2t.1 * 256 + sp2t.2 := by
    have hg : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
        {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
        vx2 = b8 sp2t.1 → xmf2 = UInt8.ofNat sp2t.2 →
        let t : UInt8 × UInt8 × UInt8 × Nat × UInt8 × UInt8 × Nat :=
          if c1 then if c2 then (y &&& 0xF0, (0 : UInt8), (0 : UInt8), 0, vx2, xmf2, 0xFF)
          else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
          else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
        t.2.2.2.2.1 ≠ 0 → s8 t.2.2.2.2.1 * 256 + t.2.2.2.2.2.1.toNat = sp2t.1 * 256 + sp2t.2 := by
      intro c1 c2 _ _ y vy ymf st2 vx2 xmf2 md2 hvxE hmfE
      subst hvxE; subst hmfE
      dsimp only
      by_cases hc1 : c1
      · rw [ite_eq_left hc1]
        by_cases hc2 : c2
        · rw [ite_eq_left hc2]; intro _; dsimp only; rw [hs8_eq, hmf2_eq]
        · rw [ite_eq_right hc2]; intro hnz; exact absurd rfl hnz
      · rw [ite_eq_right hc1]; intro _; dsimp only; rw [hs8_eq, hmf2_eq]
    unfold signedV; exact hg rfl rfl hno0
  have hsp1_ge : signedV s ≤ s8 vx1t.1 * 256 + vx1t.2.1.toNat ∨ (s.state = 0 ∧ (s8 s.vx).natAbs < 11 ∧ vx1t.1 = 0 ∧ vx1t.2.1 = 0) := by
    rcases hvx1.2.2 with ⟨hv, hm⟩ | ⟨hv, hm⟩
    · left; unfold signedV; rw [hv, hm]; omega
    · by_cases hst0 : s.state = 0
      · by_cases h11 : (s8 s.vx).natAbs < 11
        · right; exact ⟨hst0, h11, hv, hm⟩
        · left; unfold signedV; rw [hv, hm]
          have hzx : s.vx = 0 ∧ s.xmf = 0 := by
            by_cases hpj : pji
            · have hvj_ne : vj.state ≠ 0 := by dsimp [vj]; rw [ite_eq_left hpj, initJump_state]; decide
              change (vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p).1 = 0 at hv
              change (vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p).2.1 = 0 at hm
              unfold vx1Step at hv hm; rw [ite_eq_right hvj_ne] at hv hm; exact ⟨hv, hm⟩
            · have hvj0 : vj.state = 0 := by dsimp [vj]; rw [ite_eq_right hpj]; exact hst0
              change (vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p).1 = 0 at hv
              change (vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p).2.1 = 0 at hm
              unfold vx1Step at hv hm; rw [ite_eq_left hvj0] at hv hm; dsimp only at hv hm
              by_cases h28 : (s8 s.vx).natAbs ≥ 0x1C
              · rw [ite_eq_left h28] at hv hm; exact ⟨hv, hm⟩
              · rw [ite_eq_right h28] at hv hm
                by_cases hp7 : p &&& 0x7F ≠ 0
                · rw [ite_eq_left hp7] at hv hm
                  by_cases hlm : lr = s.md
                  · rw [ite_eq_left hlm] at hv hm; exact ⟨hv, hm⟩
                  · rw [ite_eq_right hlm, ite_eq_right (by omega : ¬((s8 s.vx).natAbs < 0x0B))] at hv hm; exact ⟨hv, hm⟩
                · rw [ite_eq_right hp7] at hv hm; exact ⟨hv, hm⟩
          rw [hzx.1, hzx.2]; simp [show s8 0 = 0 by decide]
      · left; unfold signedV; rw [hv, hm]
        have hne : ¬pji := by intro hp; exact hst0 hp.1
        have hzx : s.vx = 0 ∧ s.xmf = 0 := by
          change (vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p).1 = 0 at hv
          change (vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p).2.1 = 0 at hm
          have hvj_ne : vj.state ≠ 0 := by dsimp [vj]; rw [ite_eq_right hne]; exact hst0
          unfold vx1Step at hv hm; rw [ite_eq_right hvj_ne] at hv hm; exact ⟨hv, hm⟩
        rw [hzx.1, hzx.2]; simp [show s8 0 = 0 by decide]
  have hge_m40 : -40 * 256 ≤ sp2t.1 * 256 + sp2t.2 := by
    have h1 : -40 ≤ sp2t.1 := hband.1; omega
  have hsub_of_le (hcap_le : -maxR ≤ s8 vx1t.1 ∧ s8 vx1t.1 ≤ maxR) :
      s8 vx1t.1 * 256 + vx1t.2.1.toNat - 456 ≤ sp2t.1 * 256 + sp2t.2 ∨
      (-maxR * 256 ≤ sp2t.1 * 256 + sp2t.2 ∧ s8 vx1t.1 * 256 + vx1t.2.1.toNat - 456 < -maxR * 256) :=
    horizStep_sub_ge vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
      vx1t.2.1.toNat_lt hadd_le hcap_le.1 hcap_le.2
  have hge_sub456_of_noSkid (hns : s.state ≠ 0 ∨ ¬((s8 s.vx).natAbs < 11)) :
      signedV s - 456 ≤ sp2t.1 * 256 + sp2t.2 ∨
      (-maxR * 256 ≤ sp2t.1 * 256 + sp2t.2 ∧ signedV s - 456 < -maxR * 256) ∨
      (maxR = 24 ∧ 24 * 256 ≤ sp2t.1 * 256 + sp2t.2) := by
    have hge : signedV s ≤ s8 vx1t.1 * 256 + vx1t.2.1.toNat := by
      rcases hsp1_ge with h1 | ⟨hs0, h11, _, _⟩; exact h1
      exfalso; exact hns.elim (fun hn => hn hs0) (fun hn => hn h11)
    by_cases hcap_ok : -maxR ≤ s8 vx1t.1 ∧ s8 vx1t.1 ≤ maxR
    · rcases hsub_of_le hcap_ok with h1 | ⟨h2a, h2b⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨h2a, by omega⟩)
    · have h24_ge := capR_xPhysIdx_ge24 vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0
      by_cases h40 : maxR = 40
      · exfalso; rw [h40] at hcap_ok; exact hcap_ok ⟨hvx1.1, hvx1.2.1⟩
      · have hmax24 : maxR = 24 := by
          have : maxR = 40 ∨ maxR = 24 := by
            dsimp [maxR, yi]; unfold xPhysIdx
            by_cases h0 : vj.state = 0
            · rw [ite_eq_left h0]
              by_cases hlm : lr = s.md
              · rw [ite_eq_left hlm]
                by_cases hr : (p &&& 0xC0) &&& 0x40 ≠ 0 ∨ rtmr0 ≠ 0
                · rw [ite_eq_left hr]; exact Or.inl rfl
                · rw [ite_eq_right hr]; exact Or.inr rfl
              · rw [ite_eq_right hlm]; exact Or.inr rfl
            · rw [ite_eq_right h0]
              by_cases h25 : (s8 s.vx).natAbs ≥ 0x19
              · rw [ite_eq_left h25]; exact Or.inl rfl
              · rw [ite_eq_right h25]; exact Or.inr rfl
          exact this.resolve_left h40
        have hdm := Nat.div_add_mod (vx1t.2.1.toNat + add) 256
        have hdm_a := Nat.div_add_mod add 256
        have hmf1 := vx1t.2.1.toNat_lt
        have hmod := Nat.mod_lt (vx1t.2.1.toNat + add) (by decide : 0 < 256)
        have hmd2 := Nat.mod_lt (vx1t.2.1.toNat + 256 - add % 256) (by decide : 0 < 256)
        by_cases hpos : 24 < s8 vx1t.1
        · dsimp [sp2t]; unfold horizStep
          by_cases hrun : vj.state = 0 ∨ lr ≠ 0
          · rw [ite_eq_left hrun]
            by_cases hA : (lr &&& s.col) &&& 1 ≠ 0 ∨ (lr &&& s.col = 0 ∧ s8 vx1t.1 < 0)
            · rw [ite_eq_left hA]; dsimp only; right; right; exact ⟨hmax24, by split <;> omega⟩
            · rw [ite_eq_right hA]
              by_cases hB : (lr &&& s.col) &&& 2 ≠ 0 ∨ (lr &&& s.col = 0 ∧ 0 < s8 vx1t.1)
              · rw [ite_eq_left hB]; dsimp only; left
                by_cases hng : add % 256 > vx1t.2.1.toNat
                · rw [ite_eq_left hng]; split <;> omega
                · rw [ite_eq_right hng]; split <;> omega
              · rw [ite_eq_right hB]; right; right; exact ⟨hmax24, by omega⟩
          · rw [ite_eq_right hrun]; right; right; exact ⟨hmax24, by omega⟩
        · have hneg24 : s8 vx1t.1 < -24 := by
            have := hcap_ok; rw [hmax24] at this; omega
          dsimp [sp2t]; unfold horizStep
          by_cases hrun : vj.state = 0 ∨ lr ≠ 0
          · rw [ite_eq_left hrun]
            by_cases hA : (lr &&& s.col) &&& 1 ≠ 0 ∨ (lr &&& s.col = 0 ∧ s8 vx1t.1 < 0)
            · rw [ite_eq_left hA]; dsimp only; left
              have hdiv : ((vx1t.2.1.toNat + add) / 256 : Nat) ≤ 2 := by omega
              by_cases hcl : maxR ≤ s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat)
              · rw [ite_eq_left hcl]; omega
              · rw [ite_eq_right hcl]; omega
            · rw [ite_eq_right hA]
              by_cases hB : (lr &&& s.col) &&& 2 ≠ 0 ∨ (lr &&& s.col = 0 ∧ 0 < s8 vx1t.1)
              · rw [ite_eq_left hB]; dsimp only; right; left
                have hge_m24 : -24 ≤ (if s8 vx1t.1 - (add / 256 : Nat) - (if add % 256 > vx1t.2.1.toNat then 1 else 0) < -maxR then -maxR
                  else s8 vx1t.1 - (add / 256 : Nat) - (if add % 256 > vx1t.2.1.toNat then 1 else 0)) := by
                  split <;> omega
                omega
              · rw [ite_eq_right hB]; exfalso
                by_cases hlr0 : lr &&& s.col = 0
                · exact hA (Or.inr ⟨hlr0, by omega⟩)
                · have h3 : lr ≤ 3 := by
                    have h3' : p &&& 0x03 ≤ 3 := Nat.le_trans Nat.and_le_right (by decide)
                    dsimp [lr]; split <;> omega
                  have hlr_a_le : lr &&& s.col ≤ 3 := Nat.le_trans Nat.and_le_left h3
                  have hc : lr &&& s.col = 1 ∨ lr &&& s.col = 2 ∨ lr &&& s.col = 3 := by omega
                  rcases hc with h1 | h2 | h3c
                  · exact hA (Or.inl (by rw [h1]; decide))
                  · exact hB (Or.inl (by rw [h2]; decide))
                  · exact hA (Or.inl (by rw [h3c]; decide))
          · rw [ite_eq_right hrun]; left; omega
  have hv_low :
      (if j + 1 ≤ drop then
        if 25 * 256 ≤ signedV s then signedV s - 456 else max (-24 * 256) (signedV s - 456)
      else
        let vn := max (-40 * 256) (signedV s - 456)
        if 24 * 256 ≤ signedV s then min vn (24 * 256)
        else if signedV s ≤ 10 * 256 + 255 then min vn (-456) else vn) ≤ sp2t.1 * 256 + sp2t.2 := by
    by_cases hd : j + 1 ≤ drop
    · rw [ite_eq_left hd]
      have hs_ne := hair (by omega)
      have hne_pji : ¬pji := by intro hp; exact hs_ne hp.1
      have hvj_ne0 : vj.state ≠ 0 := by dsimp [vj]; rwa [ite_eq_right hne_pji]
      have hm24 := hvl_ge_m24 (by omega)
      by_cases h25 : 25 * 256 ≤ signedV s
      · rw [ite_eq_left h25]
        have hmax40 : maxR = 40 := by
          dsimp [maxR, yi]; unfold xPhysIdx; rw [ite_eq_right hvj_ne0]
          have hge25 : (s8 s.vx).natAbs ≥ 0x19 := by unfold signedV at h25; have := s.xmf.toNat_lt; omega
          simp [hge25, capR]
        rcases hge_sub456_of_noSkid (Or.inl hs_ne) with h1 | ⟨_, h2b⟩ | ⟨h24, _⟩
        · exact h1
        · exfalso; rw [hmax40] at h2b; omega
        · exfalso; omega
      · rw [ite_eq_right h25]
        have hmax24 : maxR = 24 := by
          dsimp [maxR, yi]; unfold xPhysIdx; rw [ite_eq_right hvj_ne0]
          have hlt25 : ¬((s8 s.vx).natAbs ≥ 0x19) := by
            unfold signedV at h25 hm24; have := s.xmf.toNat_lt; omega
          simp [hlt25, capR]
        rcases hge_sub456_of_noSkid (Or.inl hs_ne) with h1 | ⟨h2a, _⟩ | ⟨_, h24p⟩
        · have hge_m24 : -24 ≤ sp2t.1 := by
            have hge_vx1 : -24 ≤ s8 vx1t.1 := by
              rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
              · rw [hv]; unfold signedV at hm24; have := s.xmf.toNat_lt; omega
              · rw [hv]; decide
            dsimp [sp2t]; unfold horizStep
            by_cases hrun : vj.state = 0 ∨ lr ≠ 0
            · rw [ite_eq_left hrun]
              by_cases hA : (lr &&& s.col) &&& 1 ≠ 0 ∨ (lr &&& s.col = 0 ∧ s8 vx1t.1 < 0)
              · rw [ite_eq_left hA]; dsimp only; split <;> omega
              · rw [ite_eq_right hA]
                by_cases hB : (lr &&& s.col) &&& 2 ≠ 0 ∨ (lr &&& s.col = 0 ∧ 0 < s8 vx1t.1)
                · rw [ite_eq_left hB]; dsimp only; rw [hmax24]; split <;> omega
                · rw [ite_eq_right hB]; exact hge_vx1
            · rw [ite_eq_right hrun]; exact hge_vx1
          omega
        · rw [hmax24] at h2a; omega
        · omega
    · rw [ite_eq_right hd]; dsimp only
      have hcap_ge := capR_xPhysIdx_ge24 vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0
      by_cases hsk : s.state = 0 ∧ (s8 s.vx).natAbs < 11
      · have hv_le10 : signedV s ≤ 10 * 256 + 255 := by unfold signedV; have := s.xmf.toNat_lt; omega
        have hnot24 : ¬(24 * 256 ≤ signedV s) := by omega
        rw [ite_eq_right hnot24, ite_eq_left hv_le10]
        rcases hsp1_ge with h1 | ⟨_, _, hv0, hm0⟩
        · have hvx1_b : -maxR ≤ s8 vx1t.1 ∧ s8 vx1t.1 ≤ maxR := by
            rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
            · rw [hv]; have h11 : (s8 s.vx).natAbs < 11 := hsk.2; have hmg : 24 ≤ maxR := hcap_ge; omega
            · rw [hv]; simp [show s8 0 = 0 by decide]; omega
          rcases hsub_of_le hvx1_b with ha | ⟨hb, _⟩ <;> omega
        · have h0s : s8 vx1t.1 = 0 := by rw [hv0]; decide
          have hm0' : vx1t.2.1.toNat = 0 := by rw [hm0]; rfl
          rcases hsub_of_le (by omega) with ha | ⟨hb, _⟩
          · rw [h0s, hm0'] at ha; omega
          · omega
      · have hns : s.state ≠ 0 ∨ ¬((s8 s.vx).natAbs < 11) := by
          by_cases h0 : s.state = 0; exact Or.inr (fun h11 => hsk ⟨h0, h11⟩); exact Or.inl h0
        rcases hge_sub456_of_noSkid hns with h1 | ⟨h2a, h2b⟩ | ⟨_, h24p⟩
        · split <;> (try split) <;> omega
        · split
          · omega
          · split <;> omega
        · split
          · omega
          · split <;> omega
  have hdiv_eq : signedV (stepWarp s p) / 256 = sp2t.1 := by rw [hsv_eq]; omega
  have hx_ge : (s.x24 : Int) + 16 * (signedV (stepWarp s p) / 256) ≤ ((stepWarp s p).x24 : Int) := by
    rw [hdiv_eq]; show (s.x24 : Int) + 16 * sp2t.1 ≤ (((s.x24 : Int) + 16 * sp2t.1).toNat : Int); omega
  exact ⟨by rw [hsv_eq]; exact hv_low, hx_ge⟩

/-- Generic end-to-end exact Warp Room lower-bound theorem parameterized by `(ac, ask, t0, x0, v0, drop, target)`. -/
private theorem warp_exact_cert_core (ac ask : Bool) (t0 x0 v0 drop target : Nat)
    (hdrop_pos : 0 < drop)
    (hchk : tCrossExactOk ac ask t0 x0 v0 drop 456 456 target = true)
    (s : Nat → FState) (ps : Nat → Nat) (n tC : Nat)
    (htC : t0 ≤ tC) (htCn : tC + drop ≤ n) (hn120 : n - tC < 120)
    (hstep : ∀ k, t0 ≤ k → k < n → s (k + 1) = stepWarp (s k) (ps k))
    (hinv : ∀ k, t0 ≤ k → k ≤ n → WarpInv (s k))
    (hx0 : (s t0).x24 ≤ x0) (hv0 : v0ROf (s t0) ≤ v0)
    (hvC_pos : 0 ≤ s8 (s tC).vx)
    (hnoCol : ∀ k, t0 ≤ k → k < n → (s (k + 1)).vx ≠ 0)
    (hnoClamp : ac = false → ∀ k, t0 ≤ k → k < tC → (s k).state ≠ 0)
    (hnoSkid : ask = false → ∀ k, t0 ≤ k → k < tC → (s k).state ≠ 0)
    (hcross : warpShaftX24 ≤ (s tC).x24)
    (hdropAir : ∀ j, j < drop → (s (tC + j)).state ≠ 0)
    (hgoal : (s n).x24 ≤ warpPipeX24Max) :
    target ≤ n := by
  let x : Nat → Nat := fun k => (s k).x24
  let v : Nat → Nat := fun k => v0ROf (s k)
  let xl : Nat → Int := fun j => ((s (tC + j)).x24 : Int)
  let vl : Nat → Int := fun j => signedV (s (tC + j))
  have hcap : ∀ k, t0 ≤ k → k ≤ tC → v k ≤ wVMaxR := by
    intro k hk hkt
    have hhi := (hinv k hk (by omega)).1.2.2.1
    have hmf := (s k).xmf.toNat_lt
    dsimp [v]; unfold v0ROf wVMaxR; split <;> omega
  have hbd : ∀ k, t0 ≤ k → k < tC →
      v (k + 1) ≤ v k + 456 ∧
      ((v k ≤ v (k + 1) + 456) ∨
       (ac = true ∧ 24 * 256 ≤ v (k + 1) ∧ v (k + 1) ≤ 24 * 256 + 255) ∨
       (ask = true ∧ v k ≤ 10 * 256 + 255 ∧ v (k + 1) ≤ 456)) ∧
      x (k + 1) ≤ x k + 16 * (v (k + 1) / 256) := by
    intro k hk hkt
    have h := stepWarp_vel_pos_bounds (s k) (ps k) (hinv k hk (by omega))
    rw [← hstep k hk (by omega)] at h
    rcases h with ⟨_, hf, hb, hx⟩ | hzero
    · refine ⟨hf, ?_, hx⟩
      rcases hb with h1 | ⟨hs0, h2a, h2b⟩ | ⟨hs0, h3a, h3b⟩
      · exact Or.inl h1
      · cases hac : ac
        · exact absurd hs0 (hnoClamp hac k hk hkt)
        · exact Or.inr (Or.inl ⟨rfl, h2a, h2b⟩)
      · cases hask : ask
        · exact absurd hs0 (hnoSkid hask k hk hkt)
        · exact Or.inr (Or.inr ⟨rfl, h3a, h3b⟩)
    · exact absurd hzero (hnoCol k hk (by omega))
  let vC_hi := v tC / 256
  have hvC_hi_le : vC_hi ≤ 40 := by have := hcap tC htC (Nat.le_refl _); unfold wVMaxR at this; omega
  have hxMax : warpShaftX24 ≤ maxXExact ac ask t0 x0 v0 tC vC_hi :=
    Nat.le_trans hcross (maxXExact_bound x v ac ask t0 x0 v0 tC vC_hi htC hx0 hv0 hcap
      (fun k hk hkt => (hbd k hk hkt).1)
      ⟨by omega, by omega⟩
      (fun k hk hkt => (hbd k hk hkt).2.1)
      (fun k hk hkt => (hbd k hk hkt).2.2))
  have hvl_ge_m24 : ∀ j, j ≤ drop → -24 * 256 ≤ vl j := by
    intro j hj
    induction j with
    | zero =>
      dsimp [vl, signedV]; have := (s tC).xmf.toNat_lt; omega
    | succ j' ih =>
      have hprev := ih (by omega)
      have hst : s (tC + (j' + 1)) = stepWarp (s (tC + j')) (ps (tC + j')) := by
        rw [show tC + (j' + 1) = tC + j' + 1 by omega]; exact hstep (tC + j') (by omega) (by omega)
      have hno0 : (stepWarp (s (tC + j')) (ps (tC + j'))).vx ≠ 0 := by
        rw [← hst]; exact hnoCol (tC + j') (by omega) (by omega)
      have hres := (stepWarp_drop_step_sound (s (tC + j')) (ps (tC + j')) (hinv (tC + j') (by omega) (by omega))
        drop j' hno0 (fun hd => hdropAir j' hd) (fun _ => hprev)).1
      have hrew : vl (j' + 1) = signedV (stepWarp (s (tC + j')) (ps (tC + j'))) := by simp [vl, ← hst]
      rw [hrew]
      have hvl_eq : signedV (s (tC + j')) = vl j' := rfl
      rw [hvl_eq, ite_eq_left (by omega : j' + 1 ≤ drop)] at hres
      by_cases h25 : 25 * 256 ≤ vl j'
      · rw [ite_eq_left h25] at hres; omega
      · rw [ite_eq_right h25] at hres; omega
  have hvl_step : ∀ j, j < n - tC →
      let j1 := j + 1
      let vlim :=
        if j1 ≤ drop then
          if 25 * 256 ≤ vl j then vl j - 456 else max (-24 * 256) (vl j - 456)
        else
          let vn := max (-40 * 256) (vl j - 456)
          if 24 * 256 ≤ vl j then min vn (24 * 256)
          else if vl j ≤ 10 * 256 + 255 then min vn (-456) else vn
      vlim ≤ vl j1 ∧ xl j + 16 * (vl j1 / 256) ≤ xl j1 := by
    intro j hj
    have hst : s (tC + (j + 1)) = stepWarp (s (tC + j)) (ps (tC + j)) := by
      rw [show tC + (j + 1) = tC + j + 1 by omega]; exact hstep (tC + j) (by omega) (by omega)
    have hno0 : (stepWarp (s (tC + j)) (ps (tC + j))).vx ≠ 0 := by
      rw [← hst]; exact hnoCol (tC + j) (by omega) (by omega)
    have hres := stepWarp_drop_step_sound (s (tC + j)) (ps (tC + j)) (hinv (tC + j) (by omega) (by omega))
      drop j hno0 (fun hd => hdropAir j hd) (fun hd => hvl_ge_m24 j (by omega))
    simpa only [vl, xl, ← hst] using hres
  have hvl0 : (vC_hi * 256 : Int) ≤ vl 0 := by
    change (vC_hi * 256 : Int) ≤ signedV (s (tC + 0))
    rw [Nat.add_zero]; unfold signedV; dsimp [vC_hi, v]; unfold v0ROf
    have := (s tC).xmf.toNat_lt
    rw [ite_eq_right (by omega : ¬(s8 (s tC).vx < 0))]
    omega
  have hxl0 : (warpShaftX24 : Int) ≤ xl 0 := by
    change (warpShaftX24 : Int) ≤ ((s (tC + 0)).x24 : Int)
    rw [Nat.add_zero]; exact Int.ofNat_le.mpr hcross
  have hret := minRetExact_sound xl vl vC_hi drop 456 456 (n - tC)
    (by omega) hn120 (by omega) (Or.inl (Nat.le_refl 456)) (by decide) hxl0 hvl0 hvl_step
    (by dsimp [xl]; rw [show tC + (n - tC) = n by omega]; exact Int.ofNat_le.mpr hgoal)
  by_cases htg : target ≤ n
  · exact htg
  · exfalso
    have h1 := List.all_eq_true.mp hchk tC (List.mem_range.mpr (by omega))
    simp only [show ¬(tC < t0) by omega, ↓reduceIte] at h1
    have h2 := List.all_eq_true.mp h1 vC_hi (List.mem_range.mpr (by omega))
    simp only [show ¬(maxXExact ac ask t0 x0 v0 tC vC_hi < warpShaftX24) by omega, ↓reduceIte] at h2
    have htg' : target ≤ tC + minRetExact vC_hi drop 456 456 := of_decide_eq_true h2
    omega

/-- **Headline Warp Room Certificate (`drop ≥ 22`, unconditional `clamp24 + skid10`, ALL 256 bytes):** **`468 ≤ n`**! -/
theorem warpRoom_frames_ge_468_cert (ps : Nat → Nat) (n tC : Nat)
    (htC32 : 32 ≤ tC) (htCn : tC + 22 ≤ n) (hn120 : n - tC < 120)
    (hvC_pos : 0 ≤ s8 (runWarp7246 ps tC).vx)
    (hnoCol : ∀ k, 32 ≤ k → k < n → (runWarp7246 ps (k + 1)).vx ≠ 0)
    (hcross : warpShaftX24 ≤ (runWarp7246 ps tC).x24)
    (hdropAir : ∀ j, j < 22 → (runWarp7246 ps (tC + j)).state ≠ 0)
    (hgoal : (runWarp7246 ps n).x24 ≤ warpPipeX24Max) :
    468 ≤ n :=
  warp_exact_cert_core true true 32 16208 wVMaxR 22 468 (by decide) warp_exact_drop22_ge_468
    (runWarp7246 ps) ps n tC htC32 htCn hn120
    (fun _ _ _ => rfl) (fun k _ _ => runWarp7246_warpInv ps k)
    (entry7246_x24_32_le_16208 ps)
    (by have hhi := (runWarp7246_warpInv ps 32).1.2.2.1; have := (runWarp7246 ps 32).xmf.toNat_lt; unfold v0ROf wVMaxR; split <;> omega)
    hvC_pos hnoCol (fun h => by cases h) (fun h => by cases h) hcross hdropAir hgoal

/-- **Headline Warp Room Certificate (`drop ≥ 24`, unconditional `clamp24 + skid10`, ALL 256 bytes):** **`469 ≤ n`**! -/
theorem warpRoom_frames_ge_469_cert (ps : Nat → Nat) (n tC : Nat)
    (htC32 : 32 ≤ tC) (htCn : tC + 24 ≤ n) (hn120 : n - tC < 120)
    (hvC_pos : 0 ≤ s8 (runWarp7246 ps tC).vx)
    (hnoCol : ∀ k, 32 ≤ k → k < n → (runWarp7246 ps (k + 1)).vx ≠ 0)
    (hcross : warpShaftX24 ≤ (runWarp7246 ps tC).x24)
    (hdropAir : ∀ j, j < 24 → (runWarp7246 ps (tC + j)).state ≠ 0)
    (hgoal : (runWarp7246 ps n).x24 ≤ warpPipeX24Max) :
    469 ≤ n :=
  warp_exact_cert_core true true 32 16208 wVMaxR 24 469 (by decide) warp_exact_drop24_ge_469
    (runWarp7246 ps) ps n tC htC32 htCn hn120
    (fun _ _ _ => rfl) (fun k _ _ => runWarp7246_warpInv ps k)
    (entry7246_x24_32_le_16208 ps)
    (by have hhi := (runWarp7246_warpInv ps 32).1.2.2.1; have := (runWarp7246 ps 32).xmf.toNat_lt; unfold v0ROf wVMaxR; split <;> omega)
    hvC_pos hnoCol (fun h => by cases h) (fun h => by cases h) hcross hdropAir hgoal

/-- **Airborne Warp Room Certificate (`t = 32..tC` airborne, `drop ≥ 22`, ALL 256 bytes):** **`472 ≤ n`**! -/
theorem warpRoom_frames_ge_472_air_cert (ps : Nat → Nat) (n tC : Nat)
    (htC32 : 32 ≤ tC) (htCn : tC + 22 ≤ n) (hn120 : n - tC < 120)
    (hvC_pos : 0 ≤ s8 (runWarp7246 ps tC).vx)
    (hnoCol : ∀ k, 32 ≤ k → k < n → (runWarp7246 ps (k + 1)).vx ≠ 0)
    (hairPre : ∀ k, 32 ≤ k → k < tC → (runWarp7246 ps k).state ≠ 0)
    (hcross : warpShaftX24 ≤ (runWarp7246 ps tC).x24)
    (hdropAir : ∀ j, j < 22 → (runWarp7246 ps (tC + j)).state ≠ 0)
    (hgoal : (runWarp7246 ps n).x24 ≤ warpPipeX24Max) :
    472 ≤ n :=
  warp_exact_cert_core false false 32 16208 wVMaxR 22 472 (by decide) warp_exact_air_drop22_ge_472
    (runWarp7246 ps) ps n tC htC32 htCn hn120
    (fun _ _ _ => rfl) (fun k _ _ => runWarp7246_warpInv ps k)
    (entry7246_x24_32_le_16208 ps)
    (by have hhi := (runWarp7246_warpInv ps 32).1.2.2.1; have := (runWarp7246 ps 32).xmf.toNat_lt; unfold v0ROf wVMaxR; split <;> omega)
    hvC_pos hnoCol (fun _ => hairPre) (fun _ => hairPre) hcross hdropAir hgoal

/-- **Airborne Warp Room Certificate (`t = 32..tC` airborne, `drop ≥ 24`, ALL 256 bytes):** **`473 ≤ n`**! -/
theorem warpRoom_frames_ge_473_air24_cert (ps : Nat → Nat) (n tC : Nat)
    (htC32 : 32 ≤ tC) (htCn : tC + 24 ≤ n) (hn120 : n - tC < 120)
    (hvC_pos : 0 ≤ s8 (runWarp7246 ps tC).vx)
    (hnoCol : ∀ k, 32 ≤ k → k < n → (runWarp7246 ps (k + 1)).vx ≠ 0)
    (hairPre : ∀ k, 32 ≤ k → k < tC → (runWarp7246 ps k).state ≠ 0)
    (hcross : warpShaftX24 ≤ (runWarp7246 ps tC).x24)
    (hdropAir : ∀ j, j < 24 → (runWarp7246 ps (tC + j)).state ≠ 0)
    (hgoal : (runWarp7246 ps n).x24 ≤ warpPipeX24Max) :
    473 ≤ n :=
  warp_exact_cert_core false false 32 16208 wVMaxR 24 473 (by decide) warp_exact_air_drop24_ge_473
    (runWarp7246 ps) ps n tC htC32 htCn hn120
    (fun _ _ _ => rfl) (fun k _ _ => runWarp7246_warpInv ps k)
    (entry7246_x24_32_le_16208 ps)
    (by have hhi := (runWarp7246_warpInv ps 32).1.2.2.1; have := (runWarp7246 ps 32).xmf.toNat_lt; unfold v0ROf wVMaxR; split <;> omega)
    hvC_pos hnoCol (fun _ => hairPre) (fun _ => hairPre) hcross hdropAir hgoal

/-- **Airborne Warp Room Certificate from `f = 7561` (`t = 315..tC` airborne, `drop ≥ 24`, ALL 256 bytes):** **`473 ≤ n`**! -/
theorem warpRoom_frames_ge_473_from7561_air_cert (s : Nat → FState) (ps : Nat → Nat) (n tC : Nat)
    (htC315 : 315 ≤ tC) (htCn : tC + 24 ≤ n) (hn120 : n - tC < 120)
    (hstep : ∀ k, 315 ≤ k → k < n → s (k + 1) = stepWarp (s k) (ps k))
    (hinv : ∀ k, 315 ≤ k → k ≤ n → WarpInv (s k))
    (hx315 : (s 315).x24 ≤ f7561X24) (hv315 : v0ROf (s 315) ≤ f7561V16)
    (hvC_pos : 0 ≤ s8 (s tC).vx)
    (hnoCol : ∀ k, 315 ≤ k → k < n → (s (k + 1)).vx ≠ 0)
    (hairPre : ∀ k, 315 ≤ k → k < tC → (s k).state ≠ 0)
    (hcross : warpShaftX24 ≤ (s tC).x24)
    (hdropAir : ∀ j, j < 24 → (s (tC + j)).state ≠ 0)
    (hgoal : (s n).x24 ≤ warpPipeX24Max) :
    473 ≤ n :=
  warp_exact_cert_core false false 315 f7561X24 f7561V16 24 473 (by decide) warp_exact_from7561_air_drop24_ge_473
    s ps n tC htC315 htCn hn120 hstep hinv hx315 hv315
    hvC_pos hnoCol (fun _ => hairPre) (fun _ => hairPre) hcross hdropAir hgoal

/-! ### 2. Main Room (`M6`) Exact `$B51C..$B5C2` 3-Facing Branch-and-Bound Certificate -/

/-- Exact 3-facing horizontal state over all `256` controller bytes:
- `v = s8 vx * 256 + xmf` in `[-40 * 256 .. wVMaxR]` (exact signed velocity, zero approximation).
- `fac ∈ 1..3`, `md ∈ 0..3`, `rp : Bool`, `rt ∈ 0..10`, `x : Int`. -/
structure M3Node where
  v   : Int
  fac : Nat
  md  : Nat
  rp  : Bool
  rt  : Nat
  x   : Int
  deriving Repr, DecidableEq, Inhabited

def M3WellFormed (n : M3Node) : Prop :=
  (-40 * 256 ≤ n.v ∧ n.v ≤ wVMaxR) ∧ n.fac ≤ 3 ∧ n.md ≤ 3 ∧ n.rt ≤ 10

def m3Key (n : M3Node) : Nat :=
  ((((n.v + 40 * 256).toNat * 4 + n.fac) * 4 + n.md) * 2 + (if n.rp then 1 else 0)) * 11 + n.rt

private theorem m3Key_eq_fields {a b : M3Node} (ha : M3WellFormed a) (hb : M3WellFormed b)
    (h : m3Key a = m3Key b) :
    a.v = b.v ∧ a.fac = b.fac ∧ a.md = b.md ∧ a.rp = b.rp ∧ a.rt = b.rt := by
  unfold m3Key at h
  rcases ha with ⟨⟨hal, harv⟩, haf, ham, har⟩
  rcases hb with ⟨⟨hbl, hbrv⟩, hbf, hbm, hbr⟩
  have hna : ((a.v + 40 * 256).toNat : Int) = a.v + 40 * 256 := by omega
  have hnb : ((b.v + 40 * 256).toNat : Int) = b.v + 40 * 256 := by omega
  have hdiv : ∀ (p q : Nat), p = q → p / 11 = q / 11 ∧ p % 11 = q % 11 := fun _ _ he => by rw [he]; exact ⟨rfl, rfl⟩
  cases hra : a.rp <;> cases hrb : b.rp <;> simp only [hra, hrb, Bool.false_eq_true, ite_true, ite_false] at h
  · have hveq : (a.v + 40 * 256).toNat = (b.v + 40 * 256).toNat := by omega
    exact ⟨by omega, by omega, by omega, rfl, by omega⟩
  · omega
  · omega
  · have hveq : (a.v + 40 * 256).toNat = (b.v + 40 * 256).toNat := by omega
    exact ⟨by omega, by omega, by omega, rfl, by omega⟩

/-- Exact grounded (`st = 0`) transition for signed `v = s8 vx * 256 + xmf`
(`fric 0 = 228, fric 1 = 152, fric 2 = 208`; Lean Euclidean `Int.ediv`/`Int.emod` gives
`vx_hi = s8 vx` and `vx_lo = xmf ∈ 0..255`). -/
def m3StepGnd (n : M3Node) (lr : Nat) (hasB p7 : Bool) : M3Node :=
  let vx_hi := n.v / 256
  let vx_lo := (n.v % 256).toNat
  let xabs := vx_hi.natAbs
  let rt0 := if 0 < n.rt then n.rt - 1 else 0
  let (vx1, xm1, md1, rp1) :=
    if 28 ≤ xabs then (vx_hi, vx_lo, n.md, true)
    else if p7 then
      if lr = n.md then (vx_hi, vx_lo, n.md, false)
      else if xabs < 11 then (0, 0, n.fac, n.rp)
      else (vx_hi, vx_lo, n.md, n.rp)
    else (vx_hi, vx_lo, n.md, n.rp)
  let fac1 := if lr ≠ 0 then lr else n.fac
  let isRun := (lr = n.md) && (hasB || decide (0 < rt0))
  let maxR : Int := if isRun then 40 else 24
  let zi := if isRun then 0 else if n.rp || decide (33 ≤ xabs) then 2 else 1
  let rt1 := if (lr = n.md) && hasB then 10 else rt0
  let fr := fric zi
  let add := if n.fac = n.md then fr else 2 * fr
  let (sp2, mf2) := horizStep 0 lr lr vx1 xm1 maxR add
  let md2 := if sp2 ≠ 0 then (if 0 < sp2 then 1 else 2) else md1
  { v := sp2 * 256 + mf2, fac := fac1, md := md2, rp := rp1, rt := rt1, x := n.x + 16 * sp2 }

/-- Exact airborne (`st ≠ 0`) transition for signed `v = s8 vx * 256 + xmf`. -/
def m3StepAir (n : M3Node) (lr : Nat) : M3Node :=
  let vx_hi := n.v / 256
  let vx_lo := (n.v % 256).toNat
  let xabs := vx_hi.natAbs
  let rt0 := if 0 < n.rt then n.rt - 1 else 0
  let maxR : Int := if 25 ≤ xabs then 40 else 24
  let zi := if 25 ≤ xabs then 0 else if n.rp || decide (33 ≤ xabs) then 2 else 1
  let fr := fric zi
  let add := if n.fac = n.md then fr else 2 * fr
  let (sp2, mf2) := horizStep 2 lr lr vx_hi vx_lo maxR add
  let md2 := if sp2 ≠ 0 then (if 0 < sp2 then 1 else 2) else n.md
  { v := sp2 * 256 + mf2, fac := n.fac, md := md2, rp := n.rp, rt := rt0, x := n.x + 16 * sp2 }

def m3Succs (airMinX : Int) (n : M3Node) : List M3Node :=
  let gnds :=
    [m3StepGnd n 1 false true, m3StepGnd n 1 true true,
     m3StepGnd n 2 false true, m3StepGnd n 2 true true,
     m3StepGnd n 3 false true, m3StepGnd n 3 true true,
     m3StepGnd n 0 true true, m3StepGnd n 0 false true, m3StepGnd n 0 false false]
  if airMinX ≤ n.x then
    gnds ++ [m3StepAir n 0, m3StepAir n 1, m3StepAir n 2, m3StepAir n 3]
  else gnds

/-- O(1) exact `ALL-456` tail distance (`= runMonoRSimple rem 0 (max 0 v)` since `24 * 456 >= wVMaxR`). -/
def m3TailFast (rem : Nat) (v : Int) : Int :=
  let v0 := if v < 0 then 0 else v.toNat
  let k := Nat.min rem 24
  (runMonoRSimple k 0 v0 + 640 * (rem - k) : Nat)

private theorem runMonoRSimple_add_x : ∀ (k x0 x1 v : Nat),
    runMonoRSimple k (x0 + x1) v = x0 + runMonoRSimple k x1 v
  | 0, _, _, _ => rfl
  | k + 1, x0, x1, v => by
    change runMonoRSimple k ((x0 + x1) + 16 * (Nat.min (40 * 256 + 255) (v + 456) / 256))
           (Nat.min (40 * 256 + 255) (v + 456)) =
           x0 + runMonoRSimple k (x1 + 16 * (Nat.min (40 * 256 + 255) (v + 456) / 256))
           (Nat.min (40 * 256 + 255) (v + 456))
    rw [Nat.add_assoc]
    exact runMonoRSimple_add_x k x0 _ _

private theorem runMonoRSimple_sat : ∀ (m x : Nat),
    runMonoRSimple m x (40 * 256 + 255) = x + 640 * m
  | 0, _ => by simp [runMonoRSimple]
  | m + 1, x => by
    change runMonoRSimple m (x + 16 * (Nat.min (40 * 256 + 255) (40 * 256 + 255 + 456) / 256))
           (Nat.min (40 * 256 + 255) (40 * 256 + 255 + 456)) = x + 640 * (m + 1)
    rw [show Nat.min (40 * 256 + 255) (40 * 256 + 255 + 456) = 40 * 256 + 255 by decide,
        runMonoRSimple_sat m, show 16 * ((40 * 256 + 255) / 256) = 640 by decide]
    omega

private theorem runMonoRSimple_split : ∀ (a b x v : Nat),
    runMonoRSimple (a + b) x v =
      runMonoRSimple b (runMonoRSimple a x v) (Nat.min (40 * 256 + 255) (v + a * 456))
  | 0, b, x, v => by
    simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero, runMonoRSimple]
    by_cases hv : v ≤ 40 * 256 + 255
    · rw [show Nat.min (40 * 256 + 255) v = v by simp only [Nat.min_def]; split <;> omega]
    · rw [show Nat.min (40 * 256 + 255) v = 40 * 256 + 255 by simp only [Nat.min_def]; split <;> omega]
      cases b with
      | zero => rfl
      | succ b' =>
        change runMonoRSimple b' (x + 16 * (Nat.min (40 * 256 + 255) (v + 456) / 256)) (Nat.min (40 * 256 + 255) (v + 456)) =
               runMonoRSimple b' (x + 16 * (Nat.min (40 * 256 + 255) (40 * 256 + 255 + 456) / 256)) (Nat.min (40 * 256 + 255) (40 * 256 + 255 + 456))
        rw [show Nat.min (40 * 256 + 255) (v + 456) = 40 * 256 + 255 by simp only [Nat.min_def]; split <;> omega,
            show Nat.min (40 * 256 + 255) (40 * 256 + 255 + 456) = 40 * 256 + 255 by decide]
  | a + 1, b, x, v => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    change runMonoRSimple (a + b) (x + 16 * (Nat.min (40 * 256 + 255) (v + 456) / 256))
           (Nat.min (40 * 256 + 255) (v + 456)) = _
    have hih := runMonoRSimple_split a b (x + 16 * (Nat.min (40 * 256 + 255) (v + 456) / 256))
      (Nat.min (40 * 256 + 255) (v + 456))
    have hmin : Nat.min (40 * 256 + 255) (Nat.min (40 * 256 + 255) (v + 456) + a * 456) =
                Nat.min (40 * 256 + 255) (v + (a + 1) * 456) := by
      simp only [Nat.min_def]; split <;> split <;> split <;> omega
    rw [hmin] at hih
    exact hih

private theorem m3TailFast_eq (rem : Nat) (v : Int) :
    m3TailFast rem v = (runMonoRSimple rem 0 (if v < 0 then 0 else v.toNat) : Int) := by
  unfold m3TailFast
  by_cases h24 : rem ≤ 24
  · change ((runMonoRSimple (Nat.min rem 24) 0 (if v < 0 then 0 else v.toNat) + 640 * (rem - Nat.min rem 24) : Nat) : Int) = _
    rw [show Nat.min rem 24 = rem from Nat.min_eq_left h24, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  · change ((runMonoRSimple (Nat.min rem 24) 0 (if v < 0 then 0 else v.toNat) + 640 * (rem - Nat.min rem 24) : Nat) : Int) = _
    rw [show Nat.min rem 24 = 24 from Nat.min_eq_right (by omega)]
    have hsp := runMonoRSimple_split 24 (rem - 24) 0 (if v < 0 then 0 else v.toNat)
    rw [show 24 + (rem - 24) = rem by omega] at hsp
    have hsat_v : Nat.min (40 * 256 + 255) ((if v < 0 then 0 else v.toNat) + 24 * 456) = 40 * 256 + 255 :=
      Nat.min_eq_left (by omega)
    rw [hsp, hsat_v, runMonoRSimple_sat]

/-- Precomputed `O(1)` lookup table for `runMonoRSimple 24 0 v` (`v ∈ 0..10495`). -/
def m3Tail24Arr : Array Nat :=
  let rec go (v : Nat) (acc : Array Nat) : Array Nat :=
    if 10496 ≤ v then acc
    else go (v + 1) (acc.push (runMonoRSimple 24 0 v))
  termination_by 10496 - v
  go 0 #[]

private theorem m3Tail24Arr_getD :
    ∀ v, v < 10496 → m3Tail24Arr.getD v 0 = runMonoRSimple 24 0 v := by
  have hgo : ∀ (i m : Nat) (acc : Array Nat),
      i + m = 10496 →
      (∀ j, j < i → acc.getD j 0 = runMonoRSimple 24 0 j) →
      acc.size = i →
      ∀ v, v < 10496 → (m3Tail24Arr.go i acc).getD v 0 = runMonoRSimple 24 0 v := by
    intro i m
    induction m generalizing i with
    | zero =>
      intro acc hsum hacc _ v hv
      unfold m3Tail24Arr.go; rw [ite_eq_left (by omega : 10496 ≤ i)]
      exact hacc v (by omega)
    | succ m' ih =>
      intro acc hsum hacc hsize v hv
      unfold m3Tail24Arr.go; rw [ite_eq_right (by omega : ¬(10496 ≤ i))]
      apply ih (i + 1) (acc.push (runMonoRSimple 24 0 i)) (by omega) ?_ (by rw [Array.size_push, hsize]) v hv
      intro j hj
      by_cases hji : j < i
      · rw [array_getD_push_lt _ _ _ _ (by omega)]; exact hacc j hji
      · have hjeq : j = acc.size := by omega
        rw [hjeq, array_getD_push_eq, hsize]
  intro v hv
  unfold m3Tail24Arr
  exact hgo 0 10496 #[] rfl (fun _ hj => by omega) rfl v hv

def m3TailLookup (arr : Array Nat) (rem : Nat) (v : Int) : Int :=
  if 24 ≤ rem then
    (arr.getD (if v < 0 then 0 else v.toNat) 0 + 640 * (rem - 24) : Nat)
  else m3TailFast rem v

private theorem m3TailLookup_eq (arr : Array Nat)
    (harr : ∀ v, v < 10496 → arr.getD v 0 = runMonoRSimple 24 0 v)
    (rem : Nat) (v : Int) (hvr : v ≤ wVMaxR) :
    m3TailLookup arr rem v = m3TailFast rem v := by
  unfold m3TailLookup
  by_cases h24 : 24 ≤ rem
  · rw [ite_eq_left h24]
    have hv_lt : (if v < 0 then 0 else v.toNat) < 10496 := by
      unfold wVMaxR at hvr; split <;> omega
    rw [harr _ hv_lt]
    unfold m3TailFast
    rw [show Nat.min rem 24 = 24 by simp only [Nat.min_def]; split <;> omega]
  · rw [ite_eq_right h24]

/-- Collapse adjacent equal `m3Key` entries keeping the maximum `x`. -/
def m3DedupMaxGo : List M3Node → List M3Node
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
    if m3Key a = m3Key b then
      m3DedupMaxGo (if b.x ≤ a.x then a :: rest else b :: rest)
    else a :: m3DedupMaxGo (b :: rest)
termination_by xs => xs.length
decreasing_by
  · split <;> simp
  · simp

def m3DedupMax (xs : List M3Node) : List M3Node :=
  m3DedupMaxGo (xs.mergeSort (fun a b => decide (m3Key a ≤ m3Key b)))

private theorem mem_m3DedupMaxGo_src : ∀ (xs : List M3Node) (b : M3Node),
    b ∈ m3DedupMaxGo xs → b ∈ xs
  | [], _, h => by simp [m3DedupMaxGo] at h
  | [_], _, h => by simpa [m3DedupMaxGo] using h
  | a :: c :: rest, b, h => by
    rw [m3DedupMaxGo] at h
    split at h
    · split at h
      · have hmem := mem_m3DedupMaxGo_src (a :: rest) b h
        simp only [List.mem_cons] at hmem ⊢
        rcases hmem with rfl | hr; exact Or.inl rfl; exact Or.inr (Or.inr hr)
      · have hmem := mem_m3DedupMaxGo_src (c :: rest) b h
        exact List.mem_cons_of_mem a hmem
    · simp only [List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (mem_m3DedupMaxGo_src (c :: rest) b hr)
termination_by xs => xs.length
decreasing_by all_goals simp

private theorem mem_m3DedupMaxGo_dom : ∀ (xs : List M3Node) (a : M3Node),
    a ∈ xs → ∃ b ∈ m3DedupMaxGo xs, m3Key b = m3Key a ∧ a.x ≤ b.x
  | [], _, h => by cases h
  | [x], a, h => by
    have : a = x := by simpa using h
    subst this; exact ⟨a, by simp [m3DedupMaxGo], rfl, Int.le_refl _⟩
  | x :: y :: rest, a, h => by
    rw [m3DedupMaxGo]
    by_cases hk : m3Key x = m3Key y
    · rw [ite_eq_left hk]
      by_cases hle : y.x ≤ x.x
      · rw [ite_eq_left hle]
        have ha' : a ∈ x :: rest ∨ a = y := by
          simp only [List.mem_cons] at h ⊢
          rcases h with rfl | rfl | hr
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr hr)
        rcases ha' with hxr | rfl
        · exact mem_m3DedupMaxGo_dom (x :: rest) a hxr
        · obtain ⟨b, hb, hkb, hxb⟩ := mem_m3DedupMaxGo_dom (x :: rest) x (List.mem_cons_self ..)
          exact ⟨b, hb, by omega, by omega⟩
      · rw [ite_eq_right hle]
        have ha' : a ∈ y :: rest ∨ a = x := by
          simp only [List.mem_cons] at h ⊢
          rcases h with rfl | rfl | hr
          · exact Or.inr rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr hr)
        rcases ha' with hyr | rfl
        · exact mem_m3DedupMaxGo_dom (y :: rest) a hyr
        · obtain ⟨b, hb, hkb, hxb⟩ := mem_m3DedupMaxGo_dom (y :: rest) y (List.mem_cons_self ..)
          exact ⟨b, hb, by omega, by omega⟩
    · rw [ite_eq_right hk]
      simp only [List.mem_cons] at h
      rcases h with rfl | hyr
      · exact ⟨a, List.mem_cons_self .., rfl, Int.le_refl _⟩
      · obtain ⟨b, hb, hkb, hxb⟩ := mem_m3DedupMaxGo_dom (y :: rest) a (List.mem_cons.mpr hyr)
        exact ⟨b, List.mem_cons_of_mem x hb, hkb, hxb⟩
termination_by xs => xs.length
decreasing_by all_goals simp

private theorem mem_m3DedupMax_dom (xs : List M3Node) (a : M3Node) (h : a ∈ xs) :
    ∃ b ∈ m3DedupMax xs, m3Key b = m3Key a ∧ a.x ≤ b.x := by
  have hs : a ∈ xs.mergeSort (fun x y => decide (m3Key x ≤ m3Key y)) :=
    (List.mergeSort_perm xs _).mem_iff.mpr h
  exact mem_m3DedupMaxGo_dom _ a hs

private theorem mem_m3DedupMax_src (xs : List M3Node) (b : M3Node) (h : b ∈ m3DedupMax xs) :
    b ∈ xs :=
  (List.mergeSort_perm xs _).mem_iff.mp (mem_m3DedupMaxGo_src _ b h)

/-- Branch-and-bound emptiness checker using precomputed `arr = m3Tail24Arr` for `O(1)` tail pruning. -/
def m3EmptyFrom (arr : Array Nat) (airMinX : Int) (L target maxSteps : Nat) (init : List M3Node) : Bool :=
  let rec loop : Nat → Nat → List M3Node → Bool
    | _, _, [] => true
    | 0, _, _ => false
    | fuel + 1, step, front =>
      let rem := L - step
      let raw := front.foldl (fun acc n =>
        let succs := m3Succs airMinX n
        succs.foldl (fun a2 n2 =>
          if (target : Int) ≤ n2.x + m3TailLookup arr rem n2.v then n2 :: a2 else a2) acc) []
      let nf := m3DedupMax raw
      if nf.isEmpty then true else loop fuel (step + 1) nf
  let initPruned := init.filter (fun n => decide ((target : Int) ≤ n.x + m3TailLookup arr L n.v))
  loop maxSteps 1 initPruned

def m3InitOne (x0 v0 : Int) : List M3Node :=
  [1, 2, 3].flatMap fun fac =>
    [0, 1, 2, 3].flatMap fun md =>
      [false, true].flatMap fun rp =>
        (List.range 11).map fun rt =>
          { v := v0, fac := fac, md := md, rp := rp, rt := rt, x := x0 }

/-- Fast `Std.HashMap Nat Nat`-backed exact-key max-`x` branch-and-bound checker
(keeps exact `(v, fac, md, rp, rt)` keys via `m3Key`/`m3Decode` and reuses `m3Succs` verbatim). -/
@[inline] def m3Decode (k x : Nat) : M3Node :=
  let rt := k % 11
  let k1 := k / 11
  let rp := (k1 % 2) == 1
  let k2 := k1 / 2
  let md := k2 % 4
  let k3 := k2 / 4
  let fac := k3 % 4
  let vb := k3 / 4
  { v := Int.ofNat vb - 40 * 256, fac := fac, md := md, rp := rp, rt := rt, x := Int.ofNat x }

private theorem m3Decode_m3Key (n : M3Node) (hwf : M3WellFormed n) (hx : 0 ≤ n.x) :
    m3Decode (m3Key n) n.x.toNat = n := by
  rcases n with ⟨v, fac, md, rp, rt, x⟩
  rcases hwf with ⟨⟨hvl, hvr⟩, hf, hm, hr⟩
  unfold m3Decode m3Key; dsimp only at *
  cases rp <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  all_goals
    congr 1 <;> (first | omega | (simp; omega))

private theorem m3Key_m3Decode (k x : Nat) (hk : k < 20736 * 352) :
    m3Key (m3Decode k x) = k := by
  unfold m3Key m3Decode; dsimp only
  have hvb : k / 11 / 2 / 4 / 4 < 20736 := by omega
  have hsub : (Int.ofNat (k / 11 / 2 / 4 / 4) - 40 * 256 + 40 * 256).toNat = k / 11 / 2 / 4 / 4 := by
    rw [show Int.ofNat (k / 11 / 2 / 4 / 4) - 40 * 256 + 40 * 256 = Int.ofNat (k / 11 / 2 / 4 / 4) by omega]; rfl
  rw [hsub]
  by_cases h : (k / 11) % 2 = 1
  · simp [h]; omega
  · have h0 : (k / 11) % 2 = 0 := by omega
    simp [h0]; omega

private theorem m3Decode_wf (k x : Nat) (hk : k < 20736 * 352) :
    M3WellFormed (m3Decode k x) := by
  unfold M3WellFormed m3Decode wVMaxR; dsimp only
  have hvb : k / 11 / 2 / 4 / 4 < 20736 := by omega
  refine ⟨⟨by
    have h0 : (0 : Int) ≤ Int.ofNat (k / 11 / 2 / 4 / 4) := Int.natCast_nonneg _
    omega, by
    have h1 : Int.ofNat (k / 11 / 2 / 4 / 4) < 20736 := Int.ofNat_lt.mpr hvb
    omega⟩, by omega, by omega, by omega⟩

private theorem m3Key_lt (n : M3Node) (hwf : M3WellFormed n) :
    m3Key n < 20736 * 352 := by
  rcases hwf with ⟨⟨hvl, hvr⟩, hf, hm, hr⟩
  unfold m3Key wVMaxR at *
  cases n.rp <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

@[inline] def m3InsertMax (m : Std.HashMap Nat Nat) (k x : Nat) : Std.HashMap Nat Nat :=
  if m.getD k 0 < x then m.insert k x else m

private theorem m3InsertMax_get_ge (m : Std.HashMap Nat Nat) (k x k0 x0 : Nat)
    (h : m[k0]? = some x0) : ∃ x0', (m3InsertMax m k x)[k0]? = some x0' ∧ x0 ≤ x0' := by
  unfold m3InsertMax
  split
  · rename_i hlt
    rw [Std.HashMap.getElem?_insert]
    by_cases heq : k = k0
    · subst heq
      have hgd : m.getD k 0 = x0 := by rw [Std.HashMap.getD_eq_getD_getElem?, h]; rfl
      rw [hgd] at hlt
      exact ⟨x, by simp, by omega⟩
    · exact ⟨x0, by simp [heq, h], Nat.le_refl _⟩
  · exact ⟨x0, h, Nat.le_refl _⟩

private theorem m3InsertMax_get_self (m : Std.HashMap Nat Nat) (k x : Nat) (hx : 1 ≤ x) :
    ∃ x', (m3InsertMax m k x)[k]? = some x' ∧ x ≤ x' := by
  unfold m3InsertMax
  split
  · rw [Std.HashMap.getElem?_insert]; exact ⟨x, by simp, Nat.le_refl _⟩
  · rename_i hge
    cases hget : m[k]? with
    | none =>
      have : m.getD k 0 = 0 := by rw [Std.HashMap.getD_eq_getD_getElem?, hget]; rfl
      omega
    | some ox =>
      have : m.getD k 0 = ox := by rw [Std.HashMap.getD_eq_getD_getElem?, hget]; rfl
      exact ⟨ox, rfl, by omega⟩

private theorem m3InsertMax_key_lt (m : Std.HashMap Nat Nat) (k x : Nat) (hk : k < 20736 * 352)
    (hm : ∀ k' x', m[k']? = some x' → k' < 20736 * 352) :
    ∀ k' x', (m3InsertMax m k x)[k']? = some x' → k' < 20736 * 352 := by
  intro k' x' hget
  unfold m3InsertMax at hget
  split at hget
  · rw [Std.HashMap.getElem?_insert] at hget
    by_cases heq : k = k'
    · subst heq; exact hk
    · simp only [beq_iff_eq, heq, ite_false] at hget; exact hm k' x' hget
  · exact hm k' x' hget

def m3StepHM (arr : Array Nat) (airMinX : Int) (rem target : Nat) (m : Std.HashMap Nat Nat) :
    Std.HashMap Nat Nat :=
  let init := Std.HashMap.emptyWithCapacity (Nat.min 85000 (m.size * 4 + 64))
  m.fold (init := init) fun nm k x =>
    (m3Succs airMinX (m3Decode k x)).foldl (fun a2 n2 =>
      if (target : Int) ≤ n2.x + m3TailLookup arr rem n2.v then
        m3InsertMax a2 (m3Key n2) n2.x.toNat
      else a2) nm

def m3InitAll256HM (x0 : Nat) : Std.HashMap Nat Nat :=
  (List.range 256).foldl (fun m0 i =>
    (m3InitOne (Int.ofNat x0) (Int.ofNat i)).foldl (fun m n =>
      m3InsertMax m (m3Key n) x0) m0) (Std.HashMap.emptyWithCapacity 85000)

def m3EmptyHM (arr : Array Nat) (airMinX : Int) (L target maxSteps : Nat) (init : Std.HashMap Nat Nat) : Bool :=
  let rec loop : Nat → Nat → Std.HashMap Nat Nat → Bool
    | 0, _, m => m.isEmpty
    | fuel + 1, step, m =>
      if m.isEmpty then true
      else loop fuel (step + 1) (m3StepHM arr airMinX (L - step) target m)
  loop maxSteps 1 init

/-- **`col 30` post-clip (`x0 = 122879`, ALL `v0 ∈ 0..255`, ALL `fac/md/rp/rt`, air only `px ≥ 557`):**
Empty by step `28` -> **`365 ≤ n - tExit`**! -/
theorem mPostGnd3_122879_empty_364 :
    m3EmptyHM m3Tail24Arr (557 * 256) 364 mainPipeX24Min 28 (m3InitAll256HM 122879) = true := by
  native_decide

/-- **`col 30` post-clip from HappyLee `x0 = 123232` (ALL `v0 ∈ 0..255`, ALL `fac/md/rp/rt`, air only `px ≥ 557`):**
Empty by step `35` -> **`365 ≤ n - tExit`** (`219 + 365 = 584`)! -/
theorem mPostGnd3_123232_empty_364 :
    m3EmptyHM m3Tail24Arr (557 * 256) 364 mainPipeX24Min 35 (m3InitAll256HM 123232) = true := by
  native_decide

/-- **Unconstrained union (`airMinX = 0`, `x0 = 122879`, ALL `v0 ∈ 0..255`, ALL `fac/md/rp/rt`):**
Empty by step `18` -> **`360 ≤ n - tExit`**! -/
theorem mPostUnion3_122879_empty_359 :
    m3EmptyHM m3Tail24Arr 0 359 mainPipeX24Min 18 (m3InitAll256HM 122879) = true := by
  native_decide

/-- **Unconstrained union (`airMinX = 0`, `x0 = 123232`, ALL `v0 ∈ 0..255`, ALL `fac/md/rp/rt`):**
Empty by step `16` -> **`359 ≤ n - tExit`**! -/
theorem mPostUnion3_123232_empty_358 :
    m3EmptyHM m3Tail24Arr 0 358 mainPipeX24Min 16 (m3InitAll256HM 123232) = true := by
  native_decide

/-- **High-tunnel `col 72 → 78 → 84` under real `$B51C` (`v0 = 0`, ALL `fac/md/rp/rt`, `airMinX = 0`):**
`467 + 1 + 50 + 1 + 57 = 576 ≤ n`! -/
theorem mPostUnion3_col72_78_empty :
    let arr := m3Tail24Arr
    m3EmptyFrom arr 0 49 (1235 * 256) 4 (m3InitOne (1140 * 256) 0) = true ∧
    m3EmptyFrom arr 0 56 mainPipeX24Min 5 (m3InitOne (1236 * 256) 0) = true := by
  native_decide

/-! #### End-to-End Soundness of `m3Succs`, `m3EmptyFrom`, and `stepWarp` -/

def M3Abs (s : FState) (n : M3Node) : Prop :=
  s8 s.vx * 256 + s.xmf.toNat = n.v ∧
  s.facing = n.fac ∧ s.md = n.md ∧ s.rspd = n.rp ∧ s.rtmr = n.rt ∧ (s.x24 : Int) ≤ n.x

private theorem m3StepGnd_wf {n : M3Node} (hwf : M3WellFormed n) (lr : Nat) (hlr : lr ≤ 3) (hasB p7 : Bool) :
    M3WellFormed (m3StepGnd n lr hasB p7) := by
  rcases hwf with ⟨⟨hvl, hvr⟩, hf, hm, hr⟩
  have hdm := Int.emod_add_mul_ediv n.v 256
  have hm0 := Int.emod_nonneg n.v (by decide : (256 : Int) ≠ 0)
  have hm1 := Int.emod_lt_of_pos n.v (by decide : (0 : Int) < 256)
  have hhi_b : -40 ≤ n.v / 256 ∧ n.v / 256 ≤ 40 := by unfold wVMaxR at hvr; omega
  have hmf_lt : (n.v % 256).toNat < 256 := by omega
  unfold m3StepGnd; dsimp only
  let vx1 := if 28 ≤ (n.v / 256).natAbs then n.v / 256
             else if p7 then if lr = n.md then n.v / 256
             else if (n.v / 256).natAbs < 11 then 0 else n.v / 256
             else n.v / 256
  let xm1 := if 28 ≤ (n.v / 256).natAbs then (n.v % 256).toNat
             else if p7 then if lr = n.md then (n.v % 256).toNat
             else if (n.v / 256).natAbs < 11 then 0 else (n.v % 256).toNat
             else (n.v % 256).toNat
  let maxR : Int := if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 40 else 24
  let add := if n.fac = n.md then fric (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)
             else 2 * fric (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)
  have hvx1_b : -40 ≤ vx1 ∧ vx1 ≤ 40 := by
    dsimp [vx1]
    by_cases h28 : 28 ≤ (n.v / 256).natAbs
    · simp only [h28, ↓reduceIte]; exact hhi_b
    · simp only [h28, ↓reduceIte]
      cases p7
      · exact hhi_b
      · by_cases hlm : lr = n.md
        · simp only [hlm, ↓reduceIte]; exact hhi_b
        · simp only [hlm, ↓reduceIte]
          by_cases h11 : (n.v / 256).natAbs < 11
          · simp only [h11, ↓reduceIte]; decide
          · simp only [h11, ↓reduceIte]; exact hhi_b
  have hxm1_lt : xm1 < 256 := by
    dsimp [xm1]
    by_cases h28 : 28 ≤ (n.v / 256).natAbs
    · simp only [h28, ↓reduceIte]; exact hmf_lt
    · simp only [h28, ↓reduceIte]
      cases p7
      · exact hmf_lt
      · by_cases hlm : lr = n.md
        · simp only [hlm, ↓reduceIte]; exact hmf_lt
        · simp only [hlm, ↓reduceIte]
          by_cases h11 : (n.v / 256).natAbs < 11
          · simp only [h11, ↓reduceIte]; decide
          · simp only [h11, ↓reduceIte]; exact hmf_lt
  have hmax_b : 0 ≤ maxR ∧ maxR ≤ 40 := by dsimp [maxR]; cases (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) <;> decide
  have hband := horizStep_band 0 lr lr vx1 xm1 maxR add hmax_b.1 hmax_b.2 hvx1_b.1 hvx1_b.2
  have hmf2_lt := horizStep_mf_lt 0 lr lr vx1 xm1 maxR add hxm1_lt
  have hfac1 : (if lr ≠ 0 then lr else n.fac) ≤ 3 := by by_cases h0 : lr ≠ 0 <;> (first | rw [ite_eq_left h0] | rw [ite_eq_right h0]) <;> omega
  have hmd1 : (if 28 ≤ (n.v / 256).natAbs then n.md
      else if p7 then if lr = n.md then n.md else if (n.v / 256).natAbs < 11 then n.fac else n.md
      else n.md) ≤ 3 := by
    by_cases h28 : 28 ≤ (n.v / 256).natAbs
    · simp only [h28, ↓reduceIte]; exact hm
    · simp only [h28, ↓reduceIte]; cases p7
      · exact hm
      · by_cases hlm : lr = n.md
        · simp only [hlm, ↓reduceIte]; exact hm
        · simp only [hlm, ↓reduceIte]
          by_cases h11 : (n.v / 256).natAbs < 11
          · simp only [h11, ↓reduceIte]; exact hf
          · simp only [h11, ↓reduceIte]; exact hm
  have hrt1 : (if (lr = n.md) && hasB then 10 else if 0 < n.rt then n.rt - 1 else 0) ≤ 10 := by
    cases (lr = n.md) && hasB
    · simp only [Bool.false_eq_true, ↓reduceIte]; by_cases h0 : 0 < n.rt <;> simp only [h0, ↓reduceIte] <;> omega
    · simp only [↓reduceIte]; decide
  have hsp_b : -40 ≤ (horizStep 0 lr lr vx1 xm1 maxR add).1 ∧ (horizStep 0 lr lr vx1 xm1 maxR add).1 ≤ 40 := hband
  have hmf_b : (horizStep 0 lr lr vx1 xm1 maxR add).2 < 256 := hmf2_lt
  have hsp_lo : -40 * 256 ≤ (horizStep 0 lr lr vx1 xm1 maxR add).1 * 256 + (horizStep 0 lr lr vx1 xm1 maxR add).2 := by
    have h1 : -40 ≤ (horizStep 0 lr lr vx1 xm1 maxR add).1 := hsp_b.1
    omega
  have hsp_hi : (horizStep 0 lr lr vx1 xm1 maxR add).1 * 256 + (horizStep 0 lr lr vx1 xm1 maxR add).2 ≤ wVMaxR := by
    have h2 : (horizStep 0 lr lr vx1 xm1 maxR add).1 ≤ 40 := hsp_b.2
    unfold wVMaxR; omega
  have hsp_lo' : -40 * 256 ≤ (m3StepGnd n lr hasB p7).v := by
    unfold m3StepGnd; dsimp only
    have htup : (if 28 ≤ (n.v / 256).natAbs then (n.v / 256, (n.v % 256).toNat, n.md, true)
                 else if p7 then if lr = n.md then (n.v / 256, (n.v % 256).toNat, n.md, false)
                 else if (n.v / 256).natAbs < 11 then (0, 0, n.fac, n.rp) else (n.v / 256, (n.v % 256).toNat, n.md, n.rp)
                 else (n.v / 256, (n.v % 256).toNat, n.md, n.rp)) = (vx1, xm1,
                  if 28 ≤ (n.v / 256).natAbs then n.md else if p7 then if lr = n.md then n.md else if (n.v / 256).natAbs < 11 then n.fac else n.md else n.md,
                  if 28 ≤ (n.v / 256).natAbs then true else if p7 then if lr = n.md then false else n.rp else n.rp) := by
      dsimp [vx1, xm1]; split <;> (try split) <;> (try split) <;> (try split) <;> rfl
    change -40 * 256 ≤ (horizStep 0 lr lr _ _ maxR add).1 * 256 + (horizStep 0 lr lr _ _ maxR add).2
    rw [htup]; exact hsp_lo
  have hsp_hi' : (m3StepGnd n lr hasB p7).v ≤ wVMaxR := by
    unfold m3StepGnd; dsimp only
    have htup : (if 28 ≤ (n.v / 256).natAbs then (n.v / 256, (n.v % 256).toNat, n.md, true)
                 else if p7 then if lr = n.md then (n.v / 256, (n.v % 256).toNat, n.md, false)
                 else if (n.v / 256).natAbs < 11 then (0, 0, n.fac, n.rp) else (n.v / 256, (n.v % 256).toNat, n.md, n.rp)
                 else (n.v / 256, (n.v % 256).toNat, n.md, n.rp)) = (vx1, xm1,
                  if 28 ≤ (n.v / 256).natAbs then n.md else if p7 then if lr = n.md then n.md else if (n.v / 256).natAbs < 11 then n.fac else n.md else n.md,
                  if 28 ≤ (n.v / 256).natAbs then true else if p7 then if lr = n.md then false else n.rp else n.rp) := by
      dsimp [vx1, xm1]; split <;> (try split) <;> (try split) <;> (try split) <;> rfl
    change (horizStep 0 lr lr _ _ maxR add).1 * 256 + (horizStep 0 lr lr _ _ maxR add).2 ≤ wVMaxR
    rw [htup]; exact hsp_hi
  refine ⟨⟨hsp_lo', hsp_hi'⟩, hfac1, ?_, hrt1⟩
  · change (if _ ≠ 0 then if 0 < _ then 1 else 2 else _) ≤ 3
    rw [show (if 28 ≤ (n.v / 256).natAbs then (n.v / 256, (n.v % 256).toNat, n.md, true)
                 else if p7 then if lr = n.md then (n.v / 256, (n.v % 256).toNat, n.md, false)
                 else if (n.v / 256).natAbs < 11 then (0, 0, n.fac, n.rp) else (n.v / 256, (n.v % 256).toNat, n.md, n.rp)
                 else (n.v / 256, (n.v % 256).toNat, n.md, n.rp)) = (vx1, xm1,
                  if 28 ≤ (n.v / 256).natAbs then n.md else if p7 then if lr = n.md then n.md else if (n.v / 256).natAbs < 11 then n.fac else n.md else n.md,
                  if 28 ≤ (n.v / 256).natAbs then true else if p7 then if lr = n.md then false else n.rp else n.rp)
        from by dsimp [vx1, xm1]; split <;> (try split) <;> (try split) <;> (try split) <;> rfl]
    by_cases hsp : (horizStep 0 lr lr vx1 xm1 maxR add).1 ≠ 0
    · rw [ite_eq_left hsp]
      by_cases hpos : 0 < (horizStep 0 lr lr vx1 xm1 maxR add).1
      · rw [ite_eq_left hpos]; decide
      · rw [ite_eq_right hpos]; decide
    · rw [ite_eq_right hsp]; exact hmd1

private theorem m3StepAir_wf {n : M3Node} (hwf : M3WellFormed n) (lr : Nat) :
    M3WellFormed (m3StepAir n lr) := by
  rcases hwf with ⟨⟨hvl, hvr⟩, hf, hm, hr⟩
  have hdm := Int.emod_add_mul_ediv n.v 256
  have hm0 := Int.emod_nonneg n.v (by decide : (256 : Int) ≠ 0)
  have hm1 := Int.emod_lt_of_pos n.v (by decide : (0 : Int) < 256)
  have hhi_b : -40 ≤ n.v / 256 ∧ n.v / 256 ≤ 40 := by unfold wVMaxR at hvr; omega
  have hmf_lt : (n.v % 256).toNat < 256 := by omega
  unfold m3StepAir; dsimp only
  let maxR : Int := if 25 ≤ (n.v / 256).natAbs then 40 else 24
  let add := if n.fac = n.md then fric (if 25 ≤ (n.v / 256).natAbs then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)
             else 2 * fric (if 25 ≤ (n.v / 256).natAbs then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)
  have hmax_b : 0 ≤ maxR ∧ maxR ≤ 40 := by dsimp [maxR]; by_cases h25 : 25 ≤ (n.v / 256).natAbs <;> simp only [h25, ↓reduceIte] <;> decide
  have hband := horizStep_band 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add hmax_b.1 hmax_b.2 hhi_b.1 hhi_b.2
  have hmf2_lt := horizStep_mf_lt 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add hmf_lt
  have hrt0 : (if 0 < n.rt then n.rt - 1 else 0) ≤ 10 := by by_cases h0 : 0 < n.rt <;> simp only [h0, ↓reduceIte] <;> omega
  have hsp_b : -40 ≤ (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1 ∧
               (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1 ≤ 40 := hband
  have hmf_b : (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).2 < 256 := hmf2_lt
  have hsp_lo : -40 * 256 ≤ (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1 * 256 +
                            (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).2 := by
    have := hsp_b.1; omega
  have hsp_hi : (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1 * 256 +
                (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).2 ≤ wVMaxR := by
    have := hsp_b.2; unfold wVMaxR; omega
  refine ⟨⟨hsp_lo, hsp_hi⟩, hf, ?_, hrt0⟩
  by_cases hsp : (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1 ≠ 0
  · change (if (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1 ≠ 0 then _ else _) ≤ 3
    rw [ite_eq_left hsp]
    by_cases hpos : 0 < (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1
    · rw [ite_eq_left hpos]; decide
    · rw [ite_eq_right hpos]; decide
  · change (if (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1 ≠ 0 then _ else _) ≤ 3
    rw [ite_eq_right hsp]; exact hm

private theorem m3Succs_wf {airMinX : Int} {n n' : M3Node} (hwf : M3WellFormed n)
    (hmem : n' ∈ m3Succs airMinX n) : M3WellFormed n' := by
  unfold m3Succs at hmem
  by_cases ha : airMinX ≤ n.x
  · rw [ite_eq_left ha] at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    all_goals first
      | exact m3StepGnd_wf hwf _ (by decide) _ _
      | exact m3StepAir_wf hwf _
  · rw [ite_eq_right ha] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact m3StepGnd_wf hwf _ (by decide) _ _

/-- Exact side-wall exclusion for `stepWarp` (prevents zeroing `(vx, xmf)` when `md2 = 0`). -/
def warpNoSideHit (s : FState) (p : Nat) : Prop :=
  let sp0 := s8 s.vx
  let xabs0 := sp0.natAbs
  let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
  let ab := p &&& 0xC0
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let jumpInit := s.state = 0 ∧ ab &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
  let v0 : VState :=
    { y := s.y, yhi := s.yhi, spd := s.vy, mf := s.ymf, dum := s.dum,
      force := s.vf, forceDown := s.vfd, state := s.state, xabs := xabs0,
      ab := ab, abPrev := s.abPrev, orig := s.orig, diff := s.diff,
      swim := false, whirl := false }
  let vj := if jumpInit then initJump v0 else v0
  let (yi, zi) := xPhysIdx vj.state lr s.md xabs0 s.rspd ab rtmr0
  let (vx1, xmf1, _, _, _) := vx1Step vj.state lr s.md xabs0 s.rspd s.vx s.xmf s.facing p
  let (sp2, _) := horizStep vj.state lr (lr &&& s.col) (s8 vx1) xmf1.toNat (capR yi)
    (if s.facing = s.md then fric zi else 2 * fric zi)
  let x24' := ((s.x24 : Int) + 16 * sp2).toNat
  let v1 := vPostStep vj jumpInit
  let px := x24' / 256
  let row := Vertical.footRow v1.y.toNat / 16
  let fl0 := if v1.yhi = 1 then F_warp ((px + 3) / 16) row else 0
  let fr0 := if v1.yhi = 1 then F_warp ((px + 12) / 16) row else 0
  let fl := if fl0 = 0xC2 ∨ fl0 = 0xC3 then 0 else fl0
  let fr := if fr0 = 0xC2 ∨ fr0 = 0xC3 then 0 else fr0
  let m := if fl.toNat ≠ 0 then fl else fr
  ¬(v1.yhi = 1 ∧ m.toNat ≠ 0 ∧ !(isClimbRom m.toNat) ∧ 0 ≤ s8 v1.spd ∧ ¬(v1.y.toNat % 16 < 5))

/-- **Per-step exact soundness connecting `stepWarp` to `m3Succs`** over all `256` controller bytes
(exact signed velocity, zero approximation, zero missing negative crossings). -/
theorem stepWarp_m3Succs_sound (airMinX : Int) (s : FState) (p : Nat) (n : M3Node)
    (hinv : WarpInv s) (hcol : s.col = 0xFF) (hnoHit : warpNoSideHit s p)
    (hx640 : 640 ≤ s.x24)
    (habs : M3Abs s n) (hp : p < 256)
    (hair : (s.x24 : Int) < airMinX →
      s.state = 0 ∧ ¬(p &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1)) :
    ∃ n' ∈ m3Succs airMinX n, M3Abs (stepWarp s p) n' := by
  have hlo := hinv.1.2.1; have hhi := hinv.1.2.2.1
  rcases habs with ⟨hvE, hfE, hmE, hrpE, hrtE, hxE⟩
  let pv0 : VState :=
    ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
     p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
  let ab := p &&& 0xC0
  let pji := s.state = 0 ∧ ab &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
  let vj := if pji then initJump pv0 else pv0
  let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd ab rtmr0).1
  let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd ab rtmr0).2
  let maxR := capR yi
  let add := if s.facing = s.md then fric zi else 2 * fric zi
  let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
  let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
  have hband := horizStep_band vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
    (capR_bounds yi).1 (capR_bounds yi).2
    (vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi).1
    (vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi).2.1
  have hs8_eq : s8 (b8 sp2t.1) = sp2t.1 :=
    s8_b8_band (Int.le_trans (by decide) hband.1) (Int.le_trans hband.2 (by decide))
  have hmf2_lt : sp2t.2 < 256 :=
    horizStep_mf_lt vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add vx1t.2.1.toNat_lt
  have hmf2_eq : (UInt8.ofNat sp2t.2).toNat = sp2t.2 := by
    change sp2t.2 % 256 = sp2t.2; exact Nat.mod_eq_of_lt hmf2_lt
  have hlr_le : lr ≤ 3 := by
    have h3 : p &&& 0x03 ≤ 3 := Nat.le_trans (Nat.and_le_right) (by decide)
    dsimp [lr]; split <;> omega
  have hcol_and : lr &&& s.col = lr := by
    rw [hcol]
    have hcases : lr = 0 ∨ lr = 1 ∨ lr = 2 ∨ lr = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · rw [h0]; decide
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
  have hv_hi_eq : n.v / 256 = s8 s.vx := by have := s.xmf.toNat_lt; omega
  have hv_lo_eq : (n.v % 256).toNat = s.xmf.toNat := by have := s.xmf.toNat_lt; omega
  have hst_out :
      (stepWarp s p).x24 = ((s.x24 : Int) + 16 * sp2t.1).toNat ∧
      (stepWarp s p).vx = b8 sp2t.1 ∧
      (stepWarp s p).xmf = UInt8.ofNat sp2t.2 ∧
      (stepWarp s p).rspd = vx1t.2.2.2.1 ∧
      (stepWarp s p).rtmr = (if vj.state = 0 ∧ lr = s.md ∧ ab &&& 0x40 ≠ 0 then 10 else rtmr0) ∧
      (stepWarp s p).facing = vx1t.2.2.2.2 ∧
      (stepWarp s p).md = (if sp2t.1 ≠ 0 then (if 0 < sp2t.1 then 1 else 2) else vx1t.2.2.1) := by
    unfold stepWarp; dsimp only
    unfold warpNoSideHit at hnoHit; dsimp only at hnoHit
    let hv1 := vPostStep vj pji
    let px := ((s.x24 : Int) + 16 * sp2t.1).toNat / 256
    let row := Vertical.footRow hv1.y.toNat / 16
    let fl0 := if hv1.yhi = 1 then F_warp ((px + 3) / 16) row else 0
    let fr0 := if hv1.yhi = 1 then F_warp ((px + 12) / 16) row else 0
    let fl := if fl0 = 0xC2 ∨ fl0 = 0xC3 then 0 else fl0
    let fr := if fr0 = 0xC2 ∨ fr0 = 0xC3 then 0 else fr0
    let m := if fl.toNat ≠ 0 then fl else fr
    by_cases hc1 : hv1.yhi = 1 ∧ m.toNat ≠ 0 ∧ !(isClimbRom m.toNat) ∧ 0 ≤ s8 hv1.spd
    · by_cases hc2 : hv1.y.toNat % 16 < 5
      · rw [ite_eq_left hc1, ite_eq_left hc2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact absurd ⟨hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2, hc2⟩ hnoHit
    · rw [ite_eq_right hc1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hasB_iff : (ab &&& 0x40 ≠ 0) ↔ decide (p &&& 0x40 ≠ 0) = true := by
    have hand : (p &&& 0xC0) &&& 0x40 = p &&& 0x40 := by
      rw [Nat.and_assoc]; change p &&& (0xC0 &&& 0x40) = p &&& 0x40; rfl
    change ((p &&& 0xC0) &&& 0x40 ≠ 0) ↔ decide (p &&& 0x40 ≠ 0) = true
    rw [hand]; exact (decide_eq_true_iff ..).symm
  have hp7_eq : ∀ (hasB : Bool), hasB = decide (p &&& 0x40 ≠ 0) →
      (lr ≠ 0 → p &&& 0x7F ≠ 0) ∧ (hasB = true → p &&& 0x7F ≠ 0) := by
    intro hasB hB
    constructor
    · intro hlr0
      have h3ne : p &&& 0x03 ≠ 0 := by
        dsimp [lr] at hlr0; split at hlr0; exact absurd rfl hlr0; exact hlr0
      intro hz; apply h3ne
      have : (p &&& 0x7F) &&& 0x03 = p &&& 0x03 := by
        rw [Nat.and_assoc]; change p &&& (0x7F &&& 0x03) = p &&& 0x03; rfl
      rw [← this, hz]; simp
    · intro ht; rw [hB, decide_eq_true_eq] at ht
      intro hz; apply ht
      have : (p &&& 0x7F) &&& 0x40 = p &&& 0x40 := by
        rw [Nat.and_assoc]; change p &&& (0x7F &&& 0x40) = p &&& 0x40; rfl
      rw [← this, hz]; simp
  have hab_80 : (ab &&& 0x80 ≠ 0) ↔ (p &&& 0x80 ≠ 0) := by
    dsimp [ab]
    have : (p &&& 0xC0) &&& 0x80 = p &&& 0x80 := by
      rw [Nat.and_assoc]; change p &&& (0xC0 &&& 0x80) = p &&& 0x80; rfl
    rw [this]
  have hsp_v_eq : s8 (stepWarp s p).vx * 256 + (stepWarp s p).xmf.toNat = sp2t.1 * 256 + sp2t.2 := by
    rw [hst_out.2.1, hst_out.2.2.1, hs8_eq, hmf2_eq]
  have hx_new_le : ((stepWarp s p).x24 : Int) ≤ n.x + 16 * sp2t.1 := by
    rw [hst_out.1]
    have hlo40 : -40 ≤ sp2t.1 := hband.1
    omega
  by_cases hvj0 : vj.state = 0
  · let hasB := decide (p &&& 0x40 ≠ 0)
    let p7 := decide (p &&& 0x7F ≠ 0)
    have hnode_eq : M3Abs (stepWarp s p) (m3StepGnd n lr hasB p7) := by
      unfold m3StepGnd; dsimp only
      have hB_iff : hasB = true ↔ ab &&& 0x40 ≠ 0 := hasB_iff.symm
      have hisRun_iff : ((lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0))) = true ↔
          (lr = s.md ∧ (ab &&& 0x40 ≠ 0 ∨ rtmr0 ≠ 0)) := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hmE, hB_iff, hrtE, rtmr0]; omega
      have hmax_eq : maxR = (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 40 else 24) := by
        dsimp [maxR, yi]; unfold xPhysIdx; rw [ite_eq_left hvj0]
        by_cases hrun : (decide (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0))) = true
        · rw [ite_eq_left hrun]; obtain ⟨h1, h2⟩ := hisRun_iff.mp hrun
          have h1' : lr = s.md := h1
          rw [ite_eq_left h1', ite_eq_left h2]; rfl
        · rw [ite_eq_right hrun]
          by_cases hlm : lr = s.md
          · have hn2 : ¬(ab &&& 0x40 ≠ 0 ∨ rtmr0 ≠ 0) := fun h2 => hrun (hisRun_iff.mpr ⟨hlm, h2⟩)
            rw [ite_eq_left hlm, ite_eq_right hn2]; rfl
          · rw [ite_eq_right hlm]; rfl
      have hadd_eq : add = (if n.fac = n.md then fric (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)
                            else 2 * fric (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)) := by
        dsimp [add, zi]; rw [hfE, hmE, hrpE, hv_hi_eq]; unfold xPhysIdx; rw [ite_eq_left hvj0]
        by_cases hrun : (decide (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0))) = true
        · rw [ite_eq_left hrun]; obtain ⟨h1, h2⟩ := hisRun_iff.mp hrun
          have h1' : lr = n.md := by rwa [hmE] at h1
          rw [ite_eq_left h1', ite_eq_left h2]
        · rw [ite_eq_right hrun]
          have hidx : (if n.rp = true ∨ (s8 s.vx).natAbs ≥ 0x21 then 2 else 1) =
                      (if n.rp || decide (33 ≤ (s8 s.vx).natAbs) then 2 else 1) := by
            cases n.rp <;> by_cases h33 : 33 ≤ (s8 s.vx).natAbs <;> simp [h33] <;> omega
          by_cases hlm : lr = n.md
          · have hn2 : ¬(ab &&& 0x40 ≠ 0 ∨ rtmr0 ≠ 0) := fun h2 => hrun (hisRun_iff.mpr ⟨by rwa [hmE], h2⟩)
            rw [ite_eq_left hlm, ite_eq_right hn2, hidx]
          · rw [ite_eq_right hlm, hidx]
      have hvx1_eq :
          s8 vx1t.1 = (if 28 ≤ (n.v / 256).natAbs then n.v / 256
                       else if p7 then if lr = n.md then n.v / 256
                       else if (n.v / 256).natAbs < 11 then 0 else n.v / 256
                       else n.v / 256) ∧
          vx1t.2.1.toNat = (if 28 ≤ (n.v / 256).natAbs then (n.v % 256).toNat
                            else if p7 then if lr = n.md then (n.v % 256).toNat
                            else if (n.v / 256).natAbs < 11 then 0 else (n.v % 256).toNat
                            else (n.v % 256).toNat) ∧
          vx1t.2.2.1 = (if 28 ≤ (n.v / 256).natAbs then n.md
                        else if p7 then if lr = n.md then n.md
                        else if (n.v / 256).natAbs < 11 then n.fac else n.md
                        else n.md) ∧
          vx1t.2.2.2.1 = (if 28 ≤ (n.v / 256).natAbs then true
                          else if p7 then if lr = n.md then false else n.rp
                          else n.rp) ∧
          vx1t.2.2.2.2 = (if lr ≠ 0 then lr else n.fac) := by
        dsimp [vx1t]; unfold vx1Step; rw [ite_eq_left hvj0, hv_hi_eq, hv_lo_eq, hmE, hfE, hrpE]; dsimp only
        by_cases h28 : 28 ≤ (s8 s.vx).natAbs
        · simp only [show (s8 s.vx).natAbs ≥ 0x1C by omega, h28, ↓reduceIte]
          exact ⟨trivial, trivial, trivial, trivial, by simp⟩
        · simp only [show ¬((s8 s.vx).natAbs ≥ 0x1C) by omega, h28, ↓reduceIte]
          by_cases hp7 : p &&& 0x7F ≠ 0
          · have hp7t : p7 = true := decide_eq_true hp7
            simp only [hp7t, ↓reduceIte]
            by_cases hlm : lr = n.md
            · simp only [hlm, ↓reduceIte]
              exact ⟨by rw [ite_eq_left hp7], by rw [ite_eq_left hp7], by rw [ite_eq_left hp7], by rw [ite_eq_left hp7], by simp⟩
            · simp only [hlm, ↓reduceIte]
              by_cases h11 : (s8 s.vx).natAbs < 11
              · simp only [show (s8 s.vx).natAbs < 0x0B by omega, ↓reduceIte]
                exact ⟨by rw [ite_eq_left hp7]; change s8 0 = 0; decide, by rw [ite_eq_left hp7]; rfl, by rw [ite_eq_left hp7], by rw [ite_eq_left hp7], by simp⟩
              · simp only [show ¬((s8 s.vx).natAbs < 0x0B) by omega, ↓reduceIte]
                exact ⟨by rw [ite_eq_left hp7], by rw [ite_eq_left hp7], by rw [ite_eq_left hp7], by rw [ite_eq_left hp7], by simp⟩
          · have hp7f : p7 = false := decide_eq_false hp7
            simp only [hp7, hp7f, Bool.false_eq_true, ↓reduceIte]
            exact ⟨trivial, trivial, trivial, trivial, by simp⟩
      have hsp_eq : sp2t = horizStep 0 lr lr
          (if 28 ≤ (n.v / 256).natAbs then n.v / 256 else if p7 then if lr = n.md then n.v / 256 else if (n.v / 256).natAbs < 11 then 0 else n.v / 256 else n.v / 256)
          (if 28 ≤ (n.v / 256).natAbs then (n.v % 256).toNat else if p7 then if lr = n.md then (n.v % 256).toNat else if (n.v / 256).natAbs < 11 then 0 else (n.v % 256).toNat else (n.v % 256).toNat)
          (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 40 else 24)
          (if n.fac = n.md then fric (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)
           else 2 * fric (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)) := by
        dsimp [sp2t]; rw [hvj0, hcol_and, hvx1_eq.1, hvx1_eq.2.1, hmax_eq, hadd_eq]
      have hrt1_eq : (stepWarp s p).rtmr = (if (lr = n.md) && hasB then 10 else if 0 < n.rt then n.rt - 1 else 0) := by
        rw [hst_out.2.2.2.2.1, hmE]; simp only [hvj0, true_and]
        by_cases hl : lr = n.md
        · by_cases hB : ab &&& 0x40 ≠ 0
          · have hBt : hasB = true := hasB_iff.mp hB
            rw [ite_eq_left ⟨hl, hB⟩]; simp [hl, hBt]
          · have hBf : hasB = false := by cases h : hasB; rfl; exact absurd (hasB_iff.mpr h) hB
            rw [ite_eq_right (fun hc => hB hc.2)]; simp [hl, hBf, rtmr0, hrtE]
        · rw [ite_eq_right (fun hc => hl hc.1)]; simp [hl, rtmr0, hrtE]
      have hsp1_eq : sp2t.1 = (horizStep 0 lr lr
          (if 28 ≤ (n.v / 256).natAbs then n.v / 256 else if p7 then if lr = n.md then n.v / 256 else if (n.v / 256).natAbs < 11 then 0 else n.v / 256 else n.v / 256)
          (if 28 ≤ (n.v / 256).natAbs then (n.v % 256).toNat else if p7 then if lr = n.md then (n.v % 256).toNat else if (n.v / 256).natAbs < 11 then 0 else (n.v % 256).toNat else (n.v % 256).toNat)
          (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 40 else 24)
          (if n.fac = n.md then fric (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)
           else 2 * fric (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1))).1 :=
        congrArg Prod.fst hsp_eq
      have hsp2_eq : sp2t.2 = (horizStep 0 lr lr
          (if 28 ≤ (n.v / 256).natAbs then n.v / 256 else if p7 then if lr = n.md then n.v / 256 else if (n.v / 256).natAbs < 11 then 0 else n.v / 256 else n.v / 256)
          (if 28 ≤ (n.v / 256).natAbs then (n.v % 256).toNat else if p7 then if lr = n.md then (n.v % 256).toNat else if (n.v / 256).natAbs < 11 then 0 else (n.v % 256).toNat else (n.v % 256).toNat)
          (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 40 else 24)
          (if n.fac = n.md then fric (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)
           else 2 * fric (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1))).2 :=
        congrArg Prod.snd hsp_eq
      have h_rhs_tup :
          (if 28 ≤ (n.v / 256).natAbs then (n.v / 256, (n.v % 256).toNat, n.md, true)
           else if p7 then if lr = n.md then (n.v / 256, (n.v % 256).toNat, n.md, false)
           else if (n.v / 256).natAbs < 11 then (0, 0, n.fac, n.rp) else (n.v / 256, (n.v % 256).toNat, n.md, n.rp)
           else (n.v / 256, (n.v % 256).toNat, n.md, n.rp)) =
          (s8 vx1t.1, vx1t.2.1.toNat, vx1t.2.2.1, vx1t.2.2.2.1) := by
        rw [hvx1_eq.1, hvx1_eq.2.1, hvx1_eq.2.2.1, hvx1_eq.2.2.2.1]
        split <;> (try split) <;> (try split) <;> (try split) <;> rfl
      refine ⟨?_, ?_, ?_, ?_, hrt1_eq, ?_⟩
      · rw [h_rhs_tup, hsp_v_eq, hsp1_eq, hsp2_eq, hvx1_eq.1, hvx1_eq.2.1]
      · rw [hst_out.2.2.2.2.2.1, hvx1_eq.2.2.2.2]
      · rw [h_rhs_tup, hst_out.2.2.2.2.2.2, hsp1_eq, hvx1_eq.1, hvx1_eq.2.1]
      · rw [h_rhs_tup, hst_out.2.2.2.1]
      · change ((stepWarp s p).x24 : Int) ≤ n.x + 16 * _
        rw [h_rhs_tup, hvx1_eq.1, hvx1_eq.2.1, ← hsp1_eq]; exact hx_new_le
    refine ⟨m3StepGnd n lr hasB p7, ?_, hnode_eq⟩
    have hp_imp := hp7_eq hasB rfl
    unfold m3Succs
    have hgnd_mem : m3StepGnd n lr hasB p7 ∈
        [m3StepGnd n 1 false true, m3StepGnd n 1 true true,
         m3StepGnd n 2 false true, m3StepGnd n 2 true true,
         m3StepGnd n 3 false true, m3StepGnd n 3 true true,
         m3StepGnd n 0 true true, m3StepGnd n 0 false true, m3StepGnd n 0 false false] := by
      have : lr = 0 ∨ lr = 1 ∨ lr = 2 ∨ lr = 3 := by omega
      rcases this with h0 | h1 | h2 | h3 <;> cases hB : hasB <;> cases hP : p7 <;>
        (try simp only [h0]) <;> (try simp only [h1]) <;> (try simp only [h2]) <;> (try simp only [h3]) <;> simp
      · exfalso; have := hp_imp.2 hB; simp [p7, this] at hP
      · exfalso; have := hp_imp.1 (by omega); simp [p7, this] at hP
      · exfalso; have := hp_imp.1 (by omega); simp [p7, this] at hP
      · exfalso; have := hp_imp.1 (by omega); simp [p7, this] at hP
      · exfalso; have := hp_imp.1 (by omega); simp [p7, this] at hP
      · exfalso; have := hp_imp.1 (by omega); simp [p7, this] at hP
      · exfalso; have := hp_imp.1 (by omega); simp [p7, this] at hP
    split; exact List.mem_append_left _ hgnd_mem; exact hgnd_mem
  · have hax : airMinX ≤ n.x := by
      by_cases hlt : (s.x24 : Int) < airMinX
      · exfalso
        obtain ⟨hs0, hnj⟩ := hair hlt
        have : ¬pji := fun hp => hnj ⟨hab_80.mp hp.2.1, hp.2.2.1, hp.2.2.2⟩
        dsimp [vj] at hvj0; rw [ite_eq_right this] at hvj0; exact hvj0 hs0
      · omega
    have hnode_eq : M3Abs (stepWarp s p) (m3StepAir n lr) := by
      unfold m3StepAir; dsimp only
      have hvx1_a : vx1t.1 = s.vx ∧ vx1t.2.1 = s.xmf ∧ vx1t.2.2.1 = n.md ∧ vx1t.2.2.2.1 = n.rp ∧ vx1t.2.2.2.2 = n.fac := by
        dsimp [vx1t]; unfold vx1Step; rw [ite_eq_right hvj0, hmE, hrpE, hfE]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hmax_eq : maxR = (if 25 ≤ (n.v / 256).natAbs then 40 else 24) := by
        dsimp [maxR, yi]; rw [hv_hi_eq]; unfold xPhysIdx; rw [ite_eq_right hvj0]
        by_cases h25 : 25 ≤ (s8 s.vx).natAbs <;> simp [h25, capR] <;> omega
      have hadd_eq : add = (if n.fac = n.md then fric (if 25 ≤ (n.v / 256).natAbs then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)
                            else 2 * fric (if 25 ≤ (n.v / 256).natAbs then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)) := by
        dsimp [add, zi]; rw [hfE, hmE, hrpE, hv_hi_eq]; unfold xPhysIdx; rw [ite_eq_right hvj0]
        by_cases h25 : 25 ≤ (s8 s.vx).natAbs
        · simp [h25]
        · have hidx : (if s.rspd = true ∨ (s8 s.vx).natAbs ≥ 0x21 then 2 else 1) =
                      (if s.rspd || decide (33 ≤ (s8 s.vx).natAbs) then 2 else 1) := by
            cases s.rspd <;> by_cases h33 : 33 ≤ (s8 s.vx).natAbs <;> simp [h33] <;> omega
          simp [h25, hidx]
      have hsp_eq : sp2t = horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat
          (if 25 ≤ (n.v / 256).natAbs then 40 else 24)
          (if n.fac = n.md then fric (if 25 ≤ (n.v / 256).natAbs then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)
           else 2 * fric (if 25 ≤ (n.v / 256).natAbs then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)) := by
        dsimp [sp2t]; rw [hcol_and, hvx1_a.1, hvx1_a.2.1, hv_hi_eq, hv_lo_eq, hmax_eq, hadd_eq]
        unfold horizStep
        by_cases hlr0 : lr ≠ 0
        · rw [ite_eq_left (Or.inr hlr0), ite_eq_left (Or.inr hlr0), hv_hi_eq]
        · rw [ite_eq_right (fun h => h.elim hvj0 hlr0), ite_eq_right (fun h => h.elim (by decide) hlr0)]
      have hrt0_eq : (stepWarp s p).rtmr = (if 0 < n.rt then n.rt - 1 else 0) := by
        rw [hst_out.2.2.2.2.1]; simp [hvj0, rtmr0, hrtE]
      have hsp1_eq := congrArg Prod.fst hsp_eq
      have hsp2_eq := congrArg Prod.snd hsp_eq
      refine ⟨by rw [hsp_v_eq, hsp1_eq, hsp2_eq],
              by rw [hst_out.2.2.2.2.2.1, hvx1_a.2.2.2.2],
              by rw [hst_out.2.2.2.2.2.2, hvx1_a.2.2.1, hsp1_eq],
              by rw [hst_out.2.2.2.1, hvx1_a.2.2.2.1],
              hrt0_eq,
              by rw [← hsp1_eq]; exact hx_new_le⟩
    refine ⟨m3StepAir n lr, ?_, hnode_eq⟩
    unfold m3Succs; rw [ite_eq_left hax]
    apply List.mem_append_right
    have : lr = 0 ∨ lr = 1 ∨ lr = 2 ∨ lr = 3 := by omega
    rcases this with h0 | h1 | h2 | h3 <;>
      (try simp only [h0]) <;> (try simp only [h1]) <;> (try simp only [h2]) <;> (try simp only [h3]) <;> simp

private theorem stepWarp_run_le_monoR (s : Nat → FState) (ps : Nat → Nat) (k L : Nat) (hkL : k ≤ L)
    (hstep : ∀ i, k ≤ i → i < L → s (i + 1) = stepWarp (s i) (ps i))
    (hinv : ∀ i, k ≤ i → i < L → WarpInv (s i)) :
    (s L).x24 ≤ runMonoRSimple (L - k) (s k).x24 (v0ROf (s k)) := by
  have hgo : ∀ (rem i : Nat), i + rem = L → k ≤ i →
      (s L).x24 ≤ runMonoRSimple rem (s i).x24 (v0ROf (s i)) := by
    intro rem
    induction rem with
    | zero => intro i hsum _; have hi : i = L := by omega
              rw [hi]; unfold runMonoRSimple; exact Nat.le_refl _
    | succ m ih =>
      intro i hsum hi
      have hs := hstep i hi (by omega)
      have ⟨hv1, hx1⟩ := stepWarp_le_monoRSimple_step (s i) (ps i) (hinv i hi (by omega))
      rw [← hs] at hv1 hx1
      unfold runMonoRSimple
      exact Nat.le_trans (ih (i + 1) (by omega) (by omega))
        (by
          have hmono : ∀ (r x1 x2 v1 v2 : Nat), x1 ≤ x2 → v1 ≤ v2 → runMonoRSimple r x1 v1 ≤ runMonoRSimple r x2 v2 := by
            intro r; induction r with
            | zero => intro _ _ _ _ hx _; exact hx
            | succ r' ihr =>
              intro x1 x2 v1 v2 hx hv
              unfold runMonoRSimple
              have hv' : Nat.min (40 * 256 + 255) (v1 + 456) ≤ Nat.min (40 * 256 + 255) (v2 + 456) := by
                simp only [Nat.min_def]; split <;> split <;> omega
              have hdiv := Nat.div_le_div_right (c := 256) hv'
              exact ihr _ _ _ _ (by omega) hv'
          exact hmono m _ _ _ _ hx1 hv1)
  exact hgo (L - k) k (by omega) (Nat.le_refl k)

/-- **Soundness of `m3EmptyFrom`:** if `m3EmptyFrom airMinX L target maxSteps init = true`,
then NO `stepWarp` trajectory starting in `init` reaches `target` at frame `L`. -/
theorem m3EmptyFrom_sound (arr : Array Nat)
    (harr : ∀ v, v < 10496 → arr.getD v 0 = runMonoRSimple 24 0 v)
    (airMinX : Int) (L target maxSteps : Nat) (init : List M3Node)
    (hinit_wf : ∀ n ∈ init, M3WellFormed n)
    (hsteps : maxSteps ≤ L)
    (hcheck : m3EmptyFrom arr airMinX L target maxSteps init = true)
    (s : Nat → FState) (ps : Nat → Nat)
    (h0 : ∃ n ∈ init, M3Abs (s 0) n)
    (hstep : ∀ k, k < L → s (k + 1) = stepWarp (s k) (ps k))
    (hinv : ∀ k, k < L → WarpInv (s k))
    (hcol : ∀ k, k < L → (s k).col = 0xFF)
    (hnoHit : ∀ k, k < L → warpNoSideHit (s k) (ps k))
    (hx640 : ∀ k, k < L → 640 ≤ (s k).x24)
    (hp : ∀ k, k < L → ps k < 256)
    (hair : ∀ k, k < L → (s k).x24 < airMinX →
      (s k).state = 0 ∧ ¬(ps k &&& 0x80 ≠ 0 ∧ (s k).abPrev &&& 0x80 = 0 ∧ (s k).yhi = 1)) :
    (s L).x24 < target := by
  by_cases hreach : target ≤ (s L).x24
  · exfalso
    have htail : ∀ (k : Nat) (n : M3Node), k ≤ L → M3WellFormed n → M3Abs (s k) n →
        (target : Int) ≤ n.x + m3TailLookup arr (L - k) n.v := by
      intro k n hk hwf habs
      have hrm := stepWarp_run_le_monoR s ps k L hk (fun i hi hL => hstep i hL) (fun i hi hL => hinv i hL)
      rw [m3TailLookup_eq arr harr (L - k) n.v hwf.1.2, m3TailFast_eq]
      have hv_le : v0ROf (s k) ≤ (if n.v < 0 then 0 else n.v.toNat) := by
        have hvE := habs.1; have := (s k).xmf.toNat_lt; unfold v0ROf
        by_cases hneg : s8 (s k).vx < 0
        · simp [hneg]
        · rw [ite_eq_right hneg]
          have hnn : 0 ≤ n.v := by omega
          rw [ite_eq_right (by omega : ¬(n.v < 0))]; omega
      have hmono : runMonoRSimple (L - k) (s k).x24 (v0ROf (s k)) ≤
                   runMonoRSimple (L - k) (s k).x24 (if n.v < 0 then 0 else n.v.toNat) := by
        have hgo : ∀ (r x v1 v2 : Nat), v1 ≤ v2 → runMonoRSimple r x v1 ≤ runMonoRSimple r x v2 := by
          intro r; induction r with
          | zero => intro _ _ _ _; exact Nat.le_refl _
          | succ r' ihr =>
            intro x v1 v2 hv
            unfold runMonoRSimple
            have hv' : Nat.min (40 * 256 + 255) (v1 + 456) ≤ Nat.min (40 * 256 + 255) (v2 + 456) := by
              simp only [Nat.min_def]; split <;> split <;> omega
            have hdiv := Nat.div_le_div_right (c := 256) hv'
            have hx_mono : ∀ (rr x1 x2 vv : Nat), x1 ≤ x2 → runMonoRSimple rr x1 vv ≤ runMonoRSimple rr x2 vv := by
              intro rr; induction rr with
              | zero => intro _ _ _ hx; exact hx
              | succ rr' ihrr =>
                intro x1 x2 vv hx; unfold runMonoRSimple; exact ihrr _ _ _ (by omega)
            exact Nat.le_trans (hx_mono r' _ _ _ (by omega)) (ihr _ _ _ hv')
        exact hgo (L - k) _ _ _ hv_le
      have hshift : runMonoRSimple (L - k) 0 (if n.v < 0 then 0 else n.v.toNat) + (s k).x24 =
                    runMonoRSimple (L - k) (s k).x24 (if n.v < 0 then 0 else n.v.toNat) := by
        have hadd := runMonoRSimple_add_x (L - k) (s k).x24 0 (if n.v < 0 then 0 else n.v.toNat)
        rw [Nat.add_zero] at hadd; omega
      have hxE := habs.2.2.2.2.2
      omega
    have hloop : ∀ (fuel step : Nat) (front : List M3Node),
        m3EmptyFrom.loop arr airMinX L target fuel step front = true →
        (∀ n ∈ front, M3WellFormed n) →
        1 ≤ step → step - 1 + fuel ≤ L →
        (∃ n ∈ front, M3Abs (s (step - 1)) n) →
        False := by
      intro fuel
      induction fuel with
      | zero =>
        intro step front hlp _ _ _ ⟨n, hn, _⟩
        cases front with
        | nil => cases hn
        | cons _ _ => simp [m3EmptyFrom.loop] at hlp
      | succ f ih =>
        intro step front hlp hwf hstep1 hk ⟨n, hn, habs⟩
        cases front with
        | nil => cases hn
        | cons hd tl =>
          unfold m3EmptyFrom.loop at hlp
          dsimp only at hlp
          have hsL : step - 1 < L := by omega
          · obtain ⟨n', hn', habs'⟩ := stepWarp_m3Succs_sound airMinX (s (step - 1)) (ps (step - 1)) n
              (hinv _ hsL) (hcol _ hsL) (hnoHit _ hsL) (hx640 _ hsL) habs (hp _ hsL) (hair _ hsL)
            rw [← hstep _ hsL] at habs'
            have hrem_eq : L - step = L - (step - 1 + 1) := by omega
            have hwf_n'_src : M3WellFormed n' := m3Succs_wf (hwf n hn) hn'
            have hkeep : (target : Int) ≤ n'.x + m3TailLookup arr (L - step) n'.v := by
              rw [hrem_eq]; exact htail (step - 1 + 1) n' (by omega) hwf_n'_src habs'
            let pred (n2 : M3Node) : Prop := (target : Int) ≤ n2.x + m3TailLookup arr (L - step) n2.v
            have hmem_raw : ∀ (lst acc : List M3Node), n' ∈ lst →
                n' ∈ lst.foldl (fun a2 n2 => if (target : Int) ≤ n2.x + m3TailLookup arr (L - step) n2.v then n2 :: a2 else a2) acc := by
              intro lst; induction lst with
              | nil => intro _ h; cases h
              | cons x xs ihxs =>
                intro acc hnl; simp only [List.foldl_cons]
                have hacc_sub : ∀ (ys : List M3Node) (a : List M3Node), n' ∈ a →
                    n' ∈ ys.foldl (fun a2 n2 => if (target : Int) ≤ n2.x + m3TailLookup arr (L - step) n2.v then n2 :: a2 else a2) a := by
                  intro ys; induction ys with
                  | nil => exact fun _ h => h
                  | cons y ys ihys => intro a hna; simp only [List.foldl_cons]; split; exact ihys _ (List.mem_cons_of_mem _ hna); exact ihys _ hna
                simp only [List.mem_cons] at hnl
                rcases hnl with rfl | hxs
                · rw [ite_eq_left hkeep]; exact hacc_sub xs _ (List.mem_cons_self ..)
                · exact ihxs _ hxs
            have hmem_outer : ∀ (fs acc : List M3Node), n ∈ fs →
                n' ∈ fs.foldl (fun a m => (m3Succs airMinX m).foldl (fun a2 n2 =>
                  if (target : Int) ≤ n2.x + m3TailLookup arr (L - step) n2.v then n2 :: a2 else a2) a) acc := by
              intro fs; induction fs with
              | nil => intro _ h; cases h
              | cons x xs ihxs =>
                intro acc hnf; simp only [List.foldl_cons]
                have hacc_o : ∀ (ys : List M3Node) (a : List M3Node), n' ∈ a →
                    n' ∈ ys.foldl (fun a1 m => (m3Succs airMinX m).foldl (fun a2 n2 =>
                      if (target : Int) ≤ n2.x + m3TailLookup arr (L - step) n2.v then n2 :: a2 else a2) a1) a := by
                  intro ys; induction ys with
                  | nil => exact fun _ h => h
                  | cons y ys ihys =>
                    intro a hna; simp only [List.foldl_cons]
                    apply ihys
                    have hacc_i : ∀ (zs : List M3Node) (b : List M3Node), n' ∈ b →
                        n' ∈ zs.foldl (fun a2 n2 => if (target : Int) ≤ n2.x + m3TailLookup arr (L - step) n2.v then n2 :: a2 else a2) b := by
                      intro zs; induction zs with
                      | nil => exact fun _ h => h
                      | cons z zs ihzs => intro b hb; simp only [List.foldl_cons]; split; exact ihzs _ (List.mem_cons_of_mem _ hb); exact ihzs _ hb
                    exact hacc_i _ _ hna
                simp only [List.mem_cons] at hnf
                rcases hnf with rfl | hxs
                · exact hacc_o xs _ (hmem_raw _ acc hn')
                · exact ihxs _ hxs
            have hn'_raw := hmem_outer (hd :: tl) [] hn
            have hraw_wf : ∀ y ∈ (hd :: tl).foldl (fun acc m => (m3Succs airMinX m).foldl (fun a2 n2 =>
                if (target : Int) ≤ n2.x + m3TailLookup arr (L - step) n2.v then n2 :: a2 else a2) acc) [], M3WellFormed y := by
              have hgo_o : ∀ (fs acc : List M3Node), (∀ m ∈ fs, M3WellFormed m) → (∀ a ∈ acc, M3WellFormed a) →
                  ∀ y ∈ fs.foldl (fun a m => (m3Succs airMinX m).foldl (fun a2 n2 =>
                    if (target : Int) ≤ n2.x + m3TailLookup arr (L - step) n2.v then n2 :: a2 else a2) a) acc, M3WellFormed y := by
                intro fs; induction fs with
                | nil => intro _ _ hacc y hy; exact hacc y hy
                | cons x xs ihxs =>
                  intro acc hfs hacc y hy; simp only [List.foldl_cons] at hy
                  apply ihxs _ (fun m hm => hfs m (List.mem_cons_of_mem _ hm)) ?_ y hy
                  have hgo_i : ∀ (zs b : List M3Node), (∀ w ∈ zs, M3WellFormed w) → (∀ a ∈ b, M3WellFormed a) →
                      ∀ w ∈ zs.foldl (fun a2 n2 => if (target : Int) ≤ n2.x + m3TailLookup arr (L - step) n2.v then n2 :: a2 else a2) b, M3WellFormed w := by
                    intro zs; induction zs with
                    | nil => intro _ _ hb w hw; exact hb w hw
                    | cons z zs ihzs =>
                      intro b hzs hb w hw; simp only [List.foldl_cons] at hw
                      split at hw
                      · exact ihzs _ (fun q hq => hzs q (List.mem_cons_of_mem _ hq)) (fun q hq => by
                          simp only [List.mem_cons] at hq
                          rcases hq with rfl | hr
                          · exact hzs q (List.mem_cons_self ..)
                          · exact hb q hr) w hw
                      · exact ihzs _ (fun q hq => hzs q (List.mem_cons_of_mem _ hq)) hb w hw
                  exact hgo_i _ _ (fun w hw => m3Succs_wf (hfs x (List.mem_cons_self ..)) hw) hacc
              exact hgo_o _ _ hwf (fun _ h => by cases h)
            obtain ⟨b, hb_mem, hkb, hxb⟩ := mem_m3DedupMax_dom _ n' hn'_raw
            have hwf_b : M3WellFormed b := hraw_wf b (mem_m3DedupMax_src _ b hb_mem)
            have hwf_n' : M3WellFormed n' := hraw_wf n' hn'_raw
            obtain ⟨hv_eq, hf_eq, hm_eq, hrp_eq, hrt_eq⟩ := m3Key_eq_fields hwf_b hwf_n' hkb
            have habs_b : M3Abs (s step) b := by
              have hstep_eq : step - 1 + 1 = step := by omega
              rw [hstep_eq] at habs'
              exact ⟨habs'.1.trans hv_eq.symm, habs'.2.1.trans hf_eq.symm, habs'.2.2.1.trans hm_eq.symm,
                     habs'.2.2.2.1.trans hrp_eq.symm, habs'.2.2.2.2.1.trans hrt_eq.symm,
                     Int.le_trans habs'.2.2.2.2.2 hxb⟩
            have hnonempty : (m3DedupMax ((hd :: tl).foldl (fun acc m => (m3Succs airMinX m).foldl (fun a2 n2 =>
                if (target : Int) ≤ n2.x + m3TailLookup arr (L - step) n2.v then n2 :: a2 else a2) acc) [])).isEmpty ≠ true := by
              intro hemp; rw [List.isEmpty_iff] at hemp; rw [hemp] at hb_mem; cases hb_mem
            rw [ite_eq_right hnonempty] at hlp
            exact ih (step + 1) _ hlp (fun y hy => hraw_wf y (mem_m3DedupMax_src _ y hy)) (by omega) (by omega)
              ⟨b, hb_mem, by simpa using habs_b⟩
    obtain ⟨n0, hn0, habs0⟩ := h0
    have hkeep0 : decide ((target : Int) ≤ n0.x + m3TailLookup arr L n0.v) = true :=
      decide_eq_true (by simpa using htail 0 n0 (Nat.zero_le L) (hinit_wf n0 hn0) habs0)
    unfold m3EmptyFrom at hcheck
    exact hloop maxSteps 1 _ hcheck (fun y hy => hinit_wf y (List.mem_filter.mp hy).1) (Nat.le_refl 1) (by omega)
      ⟨n0, List.mem_filter.mpr ⟨hn0, hkeep0⟩, habs0⟩
  · omega

/-- **Soundness of `m3EmptyHM` (`Std.HashMap Nat Nat` exact-key max-`x` BnB):**
if `m3EmptyHM arr airMinX L target maxSteps init = true`, then NO `stepWarp` trajectory
starting in `init` reaches `target` at frame `L`. -/
theorem m3EmptyHM_sound (arr : Array Nat)
    (harr : ∀ v, v < 10496 → arr.getD v 0 = runMonoRSimple 24 0 v)
    (airMinX : Int) (L target maxSteps : Nat) (init : Std.HashMap Nat Nat)
    (hinit_lt : ∀ k x, init[k]? = some x → k < 20736 * 352)
    (hsteps : maxSteps ≤ L)
    (hcheck : m3EmptyHM arr airMinX L target maxSteps init = true)
    (s : Nat → FState) (ps : Nat → Nat)
    (h0 : ∃ k x, init[k]? = some x ∧ M3Abs (s 0) (m3Decode k x))
    (hstep : ∀ k, k < L → s (k + 1) = stepWarp (s k) (ps k))
    (hinv : ∀ k, k < L → WarpInv (s k))
    (hcol : ∀ k, k < L → (s k).col = 0xFF)
    (hnoHit : ∀ k, k < L → warpNoSideHit (s k) (ps k))
    (hx640 : ∀ k, k ≤ L → 640 ≤ (s k).x24)
    (hp : ∀ k, k < L → ps k < 256)
    (hair : ∀ k, k < L → (s k).x24 < airMinX →
      (s k).state = 0 ∧ ¬(ps k &&& 0x80 ≠ 0 ∧ (s k).abPrev &&& 0x80 = 0 ∧ (s k).yhi = 1)) :
    (s L).x24 < target := by
  by_cases hreach : target ≤ (s L).x24
  · exfalso
    have htail : ∀ (k : Nat) (n : M3Node), k ≤ L → M3WellFormed n → M3Abs (s k) n →
        (target : Int) ≤ n.x + m3TailLookup arr (L - k) n.v := by
      intro k n hk hwf habs
      have hrm := stepWarp_run_le_monoR s ps k L hk (fun i hi hL => hstep i hL) (fun i hi hL => hinv i hL)
      rw [m3TailLookup_eq arr harr (L - k) n.v hwf.1.2, m3TailFast_eq]
      have hv_le : v0ROf (s k) ≤ (if n.v < 0 then 0 else n.v.toNat) := by
        have hvE := habs.1; have := (s k).xmf.toNat_lt; unfold v0ROf
        by_cases hneg : s8 (s k).vx < 0
        · simp [hneg]
        · rw [ite_eq_right hneg]
          have hnn : 0 ≤ n.v := by omega
          rw [ite_eq_right (by omega : ¬(n.v < 0))]; omega
      have hmono : runMonoRSimple (L - k) (s k).x24 (v0ROf (s k)) ≤
                   runMonoRSimple (L - k) (s k).x24 (if n.v < 0 then 0 else n.v.toNat) := by
        have hgo : ∀ (r x v1 v2 : Nat), v1 ≤ v2 → runMonoRSimple r x v1 ≤ runMonoRSimple r x v2 := by
          intro r; induction r with
          | zero => intro _ _ _ _; exact Nat.le_refl _
          | succ r' ihr =>
            intro x v1 v2 hv
            unfold runMonoRSimple
            have hv' : Nat.min (40 * 256 + 255) (v1 + 456) ≤ Nat.min (40 * 256 + 255) (v2 + 456) := by
              simp only [Nat.min_def]; split <;> split <;> omega
            have hdiv := Nat.div_le_div_right (c := 256) hv'
            have hx_mono : ∀ (rr x1 x2 vv : Nat), x1 ≤ x2 → runMonoRSimple rr x1 vv ≤ runMonoRSimple rr x2 vv := by
              intro rr; induction rr with
              | zero => intro _ _ _ hx; exact hx
              | succ rr' ihrr =>
                intro x1 x2 vv hx; unfold runMonoRSimple; exact ihrr _ _ _ (by omega)
            exact Nat.le_trans (hx_mono r' _ _ _ (by omega)) (ihr _ _ _ hv')
        exact hgo (L - k) _ _ _ hv_le
      have hshift : runMonoRSimple (L - k) 0 (if n.v < 0 then 0 else n.v.toNat) + (s k).x24 =
                    runMonoRSimple (L - k) (s k).x24 (if n.v < 0 then 0 else n.v.toNat) := by
        have hadd := runMonoRSimple_add_x (L - k) (s k).x24 0 (if n.v < 0 then 0 else n.v.toNat)
        rw [Nat.add_zero] at hadd; omega
      have hxE := habs.2.2.2.2.2
      omega
    have hinner_mono : ∀ (rem : Nat) (zs : List M3Node) (m0 : Std.HashMap Nat Nat) (k0 x0 : Nat),
        m0[k0]? = some x0 →
        ∃ x0', (zs.foldl (fun a2 n2 =>
          if (target : Int) ≤ n2.x + m3TailLookup arr rem n2.v then
            m3InsertMax a2 (m3Key n2) n2.x.toNat
          else a2) m0)[k0]? = some x0' ∧ x0 ≤ x0' := by
      intro rem zs; induction zs with
      | nil => exact fun m0 k0 x0 h => ⟨x0, h, Nat.le_refl _⟩
      | cons z zs ih =>
        intro m0 k0 x0 h; simp only [List.foldl_cons]
        by_cases hp : (target : Int) ≤ z.x + m3TailLookup arr rem z.v
        · rw [ite_eq_left hp]
          obtain ⟨x1, hx1, hle1⟩ := m3InsertMax_get_ge m0 (m3Key z) z.x.toNat k0 x0 h
          obtain ⟨x2, hx2, hle2⟩ := ih _ k0 x1 hx1
          exact ⟨x2, hx2, Nat.le_trans hle1 hle2⟩
        · rw [ite_eq_right hp]; exact ih _ k0 x0 h
    have hinner_mem : ∀ (rem : Nat) (zs : List M3Node) (m0 : Std.HashMap Nat Nat) (n' : M3Node),
        n' ∈ zs → (target : Int) ≤ n'.x + m3TailLookup arr rem n'.v → 1 ≤ n'.x.toNat →
        ∃ x', (zs.foldl (fun a2 n2 =>
          if (target : Int) ≤ n2.x + m3TailLookup arr rem n2.v then
            m3InsertMax a2 (m3Key n2) n2.x.toNat
          else a2) m0)[m3Key n']? = some x' ∧ n'.x.toNat ≤ x' := by
      intro rem zs; induction zs with
      | nil => intro _ _ h; cases h
      | cons z zs ih =>
        intro m0 n' hmem hkeep hx1; simp only [List.foldl_cons]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · rw [ite_eq_left hkeep]
          obtain ⟨x1, hx1', hle1⟩ := m3InsertMax_get_self m0 (m3Key n') n'.x.toNat hx1
          obtain ⟨x2, hx2, hle2⟩ := hinner_mono rem zs _ (m3Key n') x1 hx1'
          exact ⟨x2, hx2, Nat.le_trans hle1 hle2⟩
        · by_cases hp : (target : Int) ≤ z.x + m3TailLookup arr rem z.v
          · rw [ite_eq_left hp]; exact ih _ n' hrest hkeep hx1
          · rw [ite_eq_right hp]; exact ih _ n' hrest hkeep hx1
    have hinner_lt : ∀ (rem : Nat) (zs : List M3Node) (m0 : Std.HashMap Nat Nat),
        (∀ z ∈ zs, M3WellFormed z) →
        (∀ k' x', m0[k']? = some x' → k' < 20736 * 352) →
        ∀ k' x', (zs.foldl (fun a2 n2 =>
          if (target : Int) ≤ n2.x + m3TailLookup arr rem n2.v then
            m3InsertMax a2 (m3Key n2) n2.x.toNat
          else a2) m0)[k']? = some x' → k' < 20736 * 352 := by
      intro rem zs; induction zs with
      | nil => intro _ _ hm; exact hm
      | cons z zs ih =>
        intro m0 hwf hm; simp only [List.foldl_cons]
        by_cases hp : (target : Int) ≤ z.x + m3TailLookup arr rem z.v
        · rw [ite_eq_left hp]
          exact ih _ (fun q hq => hwf q (List.mem_cons_of_mem _ hq))
            (m3InsertMax_key_lt m0 (m3Key z) z.x.toNat (m3Key_lt z (hwf z (List.mem_cons_self ..))) hm)
        · rw [ite_eq_right hp]
          exact ih _ (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) hm
    have hstep_pres : ∀ (rem : Nat) (m : Std.HashMap Nat Nat) (k x : Nat) (n' : M3Node),
        (∀ k' x', m[k']? = some x' → k' < 20736 * 352) →
        m[k]? = some x → n' ∈ m3Succs airMinX (m3Decode k x) →
        (target : Int) ≤ n'.x + m3TailLookup arr rem n'.v → 1 ≤ n'.x.toNat →
        (∀ k' x', (m3StepHM arr airMinX rem target m)[k']? = some x' → k' < 20736 * 352) ∧
        ∃ x', (m3StepHM arr airMinX rem target m)[m3Key n']? = some x' ∧ n'.x.toNat ≤ x' := by
      intro rem m k x n' hm_lt hget hmem hkeep hx1
      unfold m3StepHM
      rw [Std.HashMap.fold_eq_foldl_toList]
      have hpair : (k, x) ∈ m.toList := (Std.HashMap.mem_toList_iff_getElem?_eq_some).mpr hget
      have houter_mono : ∀ (ps : List (Nat × Nat)) (acc : Std.HashMap Nat Nat) (k0 x0 : Nat),
          acc[k0]? = some x0 →
          ∃ x0', (ps.foldl (fun nm p => (m3Succs airMinX (m3Decode p.1 p.2)).foldl (fun a2 n2 =>
            if (target : Int) ≤ n2.x + m3TailLookup arr rem n2.v then
              m3InsertMax a2 (m3Key n2) n2.x.toNat
            else a2) nm) acc)[k0]? = some x0' ∧ x0 ≤ x0' := by
        intro ps; induction ps with
        | nil => exact fun acc k0 x0 h => ⟨x0, h, Nat.le_refl _⟩
        | cons p ps ih =>
          intro acc k0 x0 h; simp only [List.foldl_cons]
          obtain ⟨x1, hx1', hle1⟩ := hinner_mono rem _ acc k0 x0 h
          obtain ⟨x2, hx2, hle2⟩ := ih _ k0 x1 hx1'
          exact ⟨x2, hx2, Nat.le_trans hle1 hle2⟩
      have houter_mem : ∀ (ps : List (Nat × Nat)) (acc : Std.HashMap Nat Nat),
          (k, x) ∈ ps →
          ∃ x', (ps.foldl (fun nm p => (m3Succs airMinX (m3Decode p.1 p.2)).foldl (fun a2 n2 =>
            if (target : Int) ≤ n2.x + m3TailLookup arr rem n2.v then
              m3InsertMax a2 (m3Key n2) n2.x.toNat
            else a2) nm) acc)[m3Key n']? = some x' ∧ n'.x.toNat ≤ x' := by
        intro ps; induction ps with
        | nil => intro _ h; cases h
        | cons p ps ih =>
          intro acc hpm; simp only [List.foldl_cons]
          rcases List.mem_cons.mp hpm with rfl | hrest
          · obtain ⟨x1, hx1', hle1⟩ := hinner_mem rem _ acc n' hmem hkeep hx1
            obtain ⟨x2, hx2, hle2⟩ := houter_mono ps _ (m3Key n') x1 hx1'
            exact ⟨x2, hx2, Nat.le_trans hle1 hle2⟩
          · exact ih _ hrest
      have houter_lt : ∀ (ps : List (Nat × Nat)) (acc : Std.HashMap Nat Nat),
          (∀ p ∈ ps, p.1 < 20736 * 352) →
          (∀ k' x', acc[k']? = some x' → k' < 20736 * 352) →
          ∀ k' x', (ps.foldl (fun nm p => (m3Succs airMinX (m3Decode p.1 p.2)).foldl (fun a2 n2 =>
            if (target : Int) ≤ n2.x + m3TailLookup arr rem n2.v then
              m3InsertMax a2 (m3Key n2) n2.x.toNat
            else a2) nm) acc)[k']? = some x' → k' < 20736 * 352 := by
        intro ps; induction ps with
        | nil => intro _ _ hacc; exact hacc
        | cons p ps ih =>
          intro acc hps hacc; simp only [List.foldl_cons]
          exact ih _ (fun q hq => hps q (List.mem_cons_of_mem _ hq))
            (hinner_lt rem _ acc (fun w hw => m3Succs_wf (m3Decode_wf p.1 p.2 (hps p (List.mem_cons_self ..))) hw) hacc)
      refine ⟨houter_lt m.toList _ (fun p hp => hm_lt p.1 p.2 ((Std.HashMap.mem_toList_iff_getElem?_eq_some).mp hp))
                (fun k' x' h => by rw [Std.HashMap.getElem?_emptyWithCapacity] at h; cases h),
              houter_mem m.toList _ hpair⟩
    have hloop : ∀ (fuel step : Nat) (m : Std.HashMap Nat Nat),
        m3EmptyHM.loop arr airMinX L target fuel step m = true →
        (∀ k' x', m[k']? = some x' → k' < 20736 * 352) →
        1 ≤ step → step - 1 + fuel ≤ L →
        (∃ k x, m[k]? = some x ∧ M3Abs (s (step - 1)) (m3Decode k x)) →
        False := by
      intro fuel
      induction fuel with
      | zero =>
        intro step m hlp _ _ _ ⟨k, x, hget, _⟩
        unfold m3EmptyHM.loop at hlp
        have hnc := (Std.HashMap.isEmpty_iff_forall_contains.mp hlp) k
        have hc : m.contains k = true := by rw [Std.HashMap.contains_eq_isSome_getElem?, hget]; rfl
        rw [hc] at hnc; cases hnc
      | succ f ih =>
        intro step m hlp hm_lt hstep1 hk ⟨k, x, hget, habs⟩
        unfold m3EmptyHM.loop at hlp
        by_cases hemp : m.isEmpty = true
        · have hnc := (Std.HashMap.isEmpty_iff_forall_contains.mp hemp) k
          have hc : m.contains k = true := by rw [Std.HashMap.contains_eq_isSome_getElem?, hget]; rfl
          rw [hc] at hnc; cases hnc
        · rw [ite_eq_right hemp] at hlp
          have hsL : step - 1 < L := by omega
          obtain ⟨n', hn', habs'⟩ := stepWarp_m3Succs_sound airMinX (s (step - 1)) (ps (step - 1)) (m3Decode k x)
            (hinv _ hsL) (hcol _ hsL) (hnoHit _ hsL) (hx640 _ (by omega)) habs (hp _ hsL) (hair _ hsL)
          rw [← hstep _ hsL] at habs'
          have hwf_n' : M3WellFormed n' := m3Succs_wf (m3Decode_wf k x (hm_lt k x hget)) hn'
          have hrem_eq : L - step = L - (step - 1 + 1) := by omega
          have hkeep : (target : Int) ≤ n'.x + m3TailLookup arr (L - step) n'.v := by
            rw [hrem_eq]; exact htail (step - 1 + 1) n' (by omega) hwf_n' habs'
          have hx1 : 1 ≤ n'.x.toNat := by
            have hx_s := hx640 (step - 1 + 1) (by omega)
            have hx_le := habs'.2.2.2.2.2
            omega
          obtain ⟨hm'_lt, x', hget', hxle'⟩ := hstep_pres (L - step) m k x n' hm_lt hget hn' hkeep hx1
          have hstep_eq : step - 1 + 1 = step := by omega
          rw [hstep_eq] at habs'
          have hdec := m3Decode_m3Key n' hwf_n' (by
            have hx_s := hx640 step (by omega)
            have hx_le : ((s step).x24 : Int) ≤ n'.x := habs'.2.2.2.2.2
            omega)
          have habs_dec : M3Abs (s step) (m3Decode (m3Key n') x') := by
            have hflds : (m3Decode (m3Key n') x').v = n'.v ∧ (m3Decode (m3Key n') x').fac = n'.fac ∧
                         (m3Decode (m3Key n') x').md = n'.md ∧ (m3Decode (m3Key n') x').rp = n'.rp ∧
                         (m3Decode (m3Key n') x').rt = n'.rt := by
              have h1 := congrArg M3Node.v hdec; have h2 := congrArg M3Node.fac hdec
              have h3 := congrArg M3Node.md hdec; have h4 := congrArg M3Node.rp hdec
              have h5 := congrArg M3Node.rt hdec
              exact ⟨h1, h2, h3, h4, h5⟩
            exact ⟨habs'.1.trans hflds.1.symm, habs'.2.1.trans hflds.2.1.symm,
                   habs'.2.2.1.trans hflds.2.2.1.symm, habs'.2.2.2.1.trans hflds.2.2.2.1.symm,
                   habs'.2.2.2.2.1.trans hflds.2.2.2.2.symm,
                   by change ((s step).x24 : Int) ≤ Int.ofNat x'
                      have h1 : ((s step).x24 : Int) ≤ n'.x := habs'.2.2.2.2.2
                      have h2 : n'.x ≤ Int.ofNat n'.x.toNat := by
                        cases n'.x with
                        | ofNat m => exact Int.le_refl _
                        | negSucc m => exact Int.le_of_lt (Int.negSucc_lt_zero m)
                      have h3 : Int.ofNat n'.x.toNat ≤ Int.ofNat x' := Int.ofNat_le.mpr hxle'
                      exact Int.le_trans h1 (Int.le_trans h2 h3)⟩
          exact ih (step + 1) _ hlp hm'_lt (by omega) (by omega) ⟨m3Key n', x', hget', by simpa using habs_dec⟩
    unfold m3EmptyHM at hcheck
    exact hloop maxSteps 1 init hcheck hinit_lt (Nat.le_refl 1) (by omega) h0
  · omega

theorem m3InitAll256HM_keys_lt (x0 : Nat) :
    ∀ k x, (m3InitAll256HM x0)[k]? = some x → k < 20736 * 352 := by
  have hinner : ∀ (ns : List M3Node) (m0 : Std.HashMap Nat Nat),
      (∀ n ∈ ns, M3WellFormed n) →
      (∀ k x, m0[k]? = some x → k < 20736 * 352) →
      ∀ k x, (ns.foldl (fun m n => m3InsertMax m (m3Key n) x0) m0)[k]? = some x → k < 20736 * 352 := by
    intro ns; induction ns with
    | nil => intro _ _ hm; exact hm
    | cons n ns ih =>
      intro m0 hwf hm; simp only [List.foldl_cons]
      exact ih _ (fun q hq => hwf q (List.mem_cons_of_mem _ hq))
        (m3InsertMax_key_lt m0 (m3Key n) x0 (m3Key_lt n (hwf n (List.mem_cons_self ..))) hm)
  have houter : ∀ (is : List Nat) (m0 : Std.HashMap Nat Nat),
      (∀ i ∈ is, i < 256) →
      (∀ k x, m0[k]? = some x → k < 20736 * 352) →
      ∀ k x, (is.foldl (fun m i => (m3InitOne (Int.ofNat x0) (Int.ofNat i)).foldl (fun m' n => m3InsertMax m' (m3Key n) x0) m) m0)[k]? = some x → k < 20736 * 352 := by
    intro is; induction is with
    | nil => intro _ _ hm; exact hm
    | cons i is ih =>
      intro m0 his hm; simp only [List.foldl_cons]
      apply ih _ (fun q hq => his q (List.mem_cons_of_mem _ hq))
      apply hinner _ _ ?_ hm
      intro n hn
      unfold m3InitOne at hn
      simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, List.mem_range] at hn
      obtain ⟨fac, hfac, md, hmd, rp, _, rt, hrt, rfl⟩ := hn
      have hi : i < 256 := his i (List.mem_cons_self ..)
      unfold M3WellFormed wVMaxR; dsimp only
      refine ⟨⟨by change -10240 ≤ (i : Int); omega, by change (i : Int) ≤ 10495; omega⟩, by omega, by omega, by omega⟩
  unfold m3InitAll256HM
  exact houter (List.range 256) _ (fun i hi => List.mem_range.mp hi)
    (fun k x h => by rw [Std.HashMap.getElem?_emptyWithCapacity] at h; cases h)

theorem m3InitAll256HM_has (x0 : Nat) (hx1 : 1 ≤ x0) (n : M3Node)
    (hv0 : 0 ≤ n.v ∧ n.v < 256) (hfac : n.fac = 1 ∨ n.fac = 2 ∨ n.fac = 3)
    (hmd : n.md ≤ 3) (hrt : n.rt ≤ 10) (hx : n.x = Int.ofNat x0) :
    ∃ x', (m3InitAll256HM x0)[m3Key n]? = some x' ∧ x0 ≤ x' := by
  have hwf : M3WellFormed n := ⟨⟨by omega, by unfold wVMaxR; omega⟩, by omega, hmd, hrt⟩
  have hmem_one : n ∈ m3InitOne (Int.ofNat x0) n.v := by
    unfold m3InitOne
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, List.mem_range]
    refine ⟨n.fac, hfac, n.md, by omega, n.rp, by cases n.rp <;> simp, n.rt, by omega, ?_⟩
    cases n; simp_all
  have hinner_mono : ∀ (ns : List M3Node) (m0 : Std.HashMap Nat Nat) (k0 x : Nat),
      m0[k0]? = some x →
      ∃ x', (ns.foldl (fun m q => m3InsertMax m (m3Key q) x0) m0)[k0]? = some x' ∧ x ≤ x' := by
    intro ns; induction ns with
    | nil => exact fun _ _ _ h => ⟨_, h, Nat.le_refl _⟩
    | cons q ns ih =>
      intro m0 k0 x h; simp only [List.foldl_cons]
      obtain ⟨x1, hx1', hle1⟩ := m3InsertMax_get_ge m0 (m3Key q) x0 k0 x h
      obtain ⟨x2, hx2, hle2⟩ := ih _ k0 x1 hx1'
      exact ⟨x2, hx2, Nat.le_trans hle1 hle2⟩
  have hinner_mem : ∀ (ns : List M3Node) (m0 : Std.HashMap Nat Nat),
      n ∈ ns →
      ∃ x', (ns.foldl (fun m q => m3InsertMax m (m3Key q) x0) m0)[m3Key n]? = some x' ∧ x0 ≤ x' := by
    intro ns; induction ns with
    | nil => intro _ h; cases h
    | cons q ns ih =>
      intro m0 h; simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hrest
      · obtain ⟨x1, hx1', hle1⟩ := m3InsertMax_get_self m0 (m3Key n) x0 hx1
        obtain ⟨x2, hx2, hle2⟩ := hinner_mono ns _ (m3Key n) x1 hx1'
        exact ⟨x2, hx2, Nat.le_trans hle1 hle2⟩
      · exact ih _ hrest
  have houter_mono : ∀ (is : List Nat) (m0 : Std.HashMap Nat Nat) (k0 x : Nat),
      m0[k0]? = some x →
      ∃ x', (is.foldl (fun m i => (m3InitOne (Int.ofNat x0) (Int.ofNat i)).foldl (fun m' q => m3InsertMax m' (m3Key q) x0) m) m0)[k0]? = some x' ∧ x ≤ x' := by
    intro is; induction is with
    | nil => exact fun _ _ _ h => ⟨_, h, Nat.le_refl _⟩
    | cons i is ih =>
      intro m0 k0 x h; simp only [List.foldl_cons]
      obtain ⟨x1, hx1', hle1⟩ := hinner_mono _ m0 k0 x h
      obtain ⟨x2, hx2, hle2⟩ := ih _ k0 x1 hx1'
      exact ⟨x2, hx2, Nat.le_trans hle1 hle2⟩
  have houter_mem : ∀ (is : List Nat) (m0 : Std.HashMap Nat Nat),
      n.v.toNat ∈ is →
      ∃ x', (is.foldl (fun m i => (m3InitOne (Int.ofNat x0) (Int.ofNat i)).foldl (fun m' q => m3InsertMax m' (m3Key q) x0) m) m0)[m3Key n]? = some x' ∧ x0 ≤ x' := by
    intro is; induction is with
    | nil => intro _ h; cases h
    | cons i is ih =>
      intro m0 h; simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hrest
      · have hnv : Int.ofNat n.v.toNat = n.v := Int.toNat_of_nonneg hv0.1
        obtain ⟨x1, hx1', hle1⟩ := hinner_mem (m3InitOne (Int.ofNat x0) (Int.ofNat n.v.toNat)) m0 (by rw [hnv]; exact hmem_one)
        obtain ⟨x2, hx2, hle2⟩ := houter_mono is _ (m3Key n) x1 hx1'
        exact ⟨x2, hx2, Nat.le_trans hle1 hle2⟩
      · exact ih _ hrest
  unfold m3InitAll256HM
  exact houter_mem (List.range 256) _ (List.mem_range.mpr (by omega))

/-! ### 3. World 4-2 `1,889`-Frame Exact Composition -/

theorem world42_exact_1889_cert (nMain nWarp : Nat)
    (h1 : 468 ≤ nWarp ∧ 584 ≤ nMain) :
    1669 ≤ forced42Frames + nMain + nWarp := by
  unfold forced42Frames; omega

theorem world42_exact_1889_table :
    1669 ≤ forced42Frames + 584 + 468 ∧
    1669 ≤ forced42Frames + 583 + 469 ∧
    1669 ≤ forced42Frames + 579 + 473 := by
  unfold forced42Frames; omega

#print axioms warp_exact_drop22_ge_468
#print axioms warp_exact_drop24_ge_469
#print axioms warp_exact_air_drop22_ge_472
#print axioms warp_exact_air_drop24_ge_473
#print axioms warp_exact_from7561_air_drop24_ge_473
#print axioms stepWarp_vel_pos_bounds
#print axioms warpRoom_frames_ge_468_cert
#print axioms warpRoom_frames_ge_469_cert
#print axioms warpRoom_frames_ge_472_air_cert
#print axioms warpRoom_frames_ge_473_air24_cert
#print axioms warpRoom_frames_ge_473_from7561_air_cert
#print axioms mPostGnd3_122879_empty_364
#print axioms mPostGnd3_123232_empty_364
#print axioms mPostUnion3_122879_empty_359
#print axioms mPostUnion3_123232_empty_358
#print axioms mPostUnion3_col72_78_empty
#print axioms stepWarp_m3Succs_sound
#print axioms m3EmptyFrom_sound
#print axioms m3EmptyHM_sound
#print axioms m3InitAll256HM_keys_lt
#print axioms m3InitAll256HM_has
#print axioms world42_exact_1889_cert
#print axioms world42_exact_1889_table

end NesMario.Endgame.Room42ExactCert
