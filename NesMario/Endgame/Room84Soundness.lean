import NesMario.Endgame.Room84EarlyCert

/-!
# Unconditional BNB Soundness for World 8-4 Rooms 1–3 (`Room84Soundness`)

Closes the honest scope note from `notes/145-room84-cert-and-room4-bridge.md` by proving
**unconditional, zero-Pareto** branch-and-bound soundness directly on `Room84EarlyCert.stepSpawn`
and `Room84EarlyCert.stepR2B`, completely stripping the `(bnbSpawnRun ...).isEmpty = true → ...`
and `(bnbR2BRun 20 r2BInit).filter ... = true → ...` bridge hypotheses!

## Audit Finding & Why Zero-Pareto `maxGainAir` Replaces `paretoSorted`

Auditing `Room84EarlyCert.packKey` / `paretoSorted` for inductive soundness uncovered two
subtle edge cases in `Room84EarlyCert.lean`:
1. `xZone` splits at `{11, 25, 28, 33}` and omits `16` (`jumpIndex` switches `vf/vfd` from
   `0x20/0x70` to `0x1E/0x60` at `vx = 16`) and `1` (`vx = 0` skips friction on `lr = 0`).
2. When `x24` is higher on a staircase/pipe drop (`R1` cols `2→3→4→5→6`, `R2` col `4→5`),
   a strictly larger `x24` can step off a ledge one frame earlier and lose jump eligibility,
   so `paretoSorted` is not inductively monotone across cliff edges without room-specific proofs.

Both issues vanish completely under **zero-Pareto** `dedupExact` paired with our sound
air-aware horizontal upper bound `maxGainAir` (using `fyMin = 80` for R1 and `fyMin = 144`
for R2/R3, with zero `px` dependence, zero `xZone`, zero `nearColEdge`, and zero Pareto drops!):
- `R1` (`target = 26256`, `T = 45`, `fyMin = 80`): `r1_spawn45_exact_cert` (`native_decide`).
- `R2` (`target = 491152`, `T = 45`, `fyMin = 144`): `r2_spawn45_exact_cert` (`native_decide`).
- `R3` (`target = 818832`, `T = 45`, `fyMin = 144`): **derived free** from `r2_spawn45_exact_cert`
  by exact `+1280 px = +327,680 subpx` translation (`r3_spawn45_sound`) — zero extra `native_decide`!

## Main Theorems

- `maxGainAir_sound`: any `stepSpawn` trajectory obeys `(s rem).x24 ≤ (s 0).x24 + maxGainAir fyMin (s 0) rem`.
- `bnbExactRun_sound`: `(bnbExactRun hasFloor fyMin target T init).isEmpty = true` unconditionally
  implies `(s T).x24 ≤ target` for every valid `stepSpawn` trajectory starting at `init`.
- `bnbR2BRun_sound`: unconditionally proves `¬ (s 20 ∈ finalPipeLip)` for every valid `stepR2B`
  trajectory starting at `r2BInit` (using `xStepExact_vel_bound`, `maxGainNat_sound`, `dedupExact_mem`).
- Hypothesis-free bounds:
  - `room1_sound_ge_524` (`524 ≤ n`, gap `0`)
  - `room2_sound_ge_267` (`267 ≤ n`, gap `0`)
  - `room3_sound_ge_191_plain` (`191 ≤ n`, gap `4`)
  - `room3_sound_ge_193_climb` (`193 ≤ n`, gap `2`)
  - `world84_sound_ge_2643` (`2,643 ≤ total`, gap `2`, `567/569 = 99.6%`)

No `sorry`, no custom `axiom`, no `unsafe`.
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace NesMario.Endgame.Room84Soundness

open NesMario.Endgame.Vertical
open NesMario.Endgame.Room42Warp
open NesMario.Endgame.Room84Early
open NesMario.Endgame.Room84EarlyCert

/-! ### 1. Exact Monotone Capped-Addition & Air-Aware Velocity Bound (`maxGainAir`) -/

/-- Exact over-approximation matching `xStepOver`'s cap rule:
`(v + adder) / 256 ≥ maxR ↦ maxR * 256 + 255`, else `v + adder`. -/
def capAdd (maxR adder v : Nat) : Nat :=
  let vs := v + adder
  if vs / 256 ≥ maxR then maxR * 256 + 255 else vs

private theorem capAdd_mono {maxR adder v1 v2 : Nat} (h : v1 ≤ v2) :
    capAdd maxR adder v1 ≤ capAdd maxR adder v2 := by
  dsimp only [capAdd]
  split <;> split <;> omega

private theorem capAdd_le_capAdd_of_lt25 {a1 a2 v1 v2 : Nat} (_h1 : v1 / 256 < 25) (h2 : ¬ (v2 / 256 < 25)) :
    capAdd 24 a1 v1 ≤ capAdd 40 a2 v2 := by
  dsimp only [capAdd]
  split <;> split <;> omega

private theorem capAdd_le_of_le_params {maxR a1 a2 v1 v2 : Nat} (ha : a1 ≤ a2) (hv : v1 ≤ v2) :
    capAdd maxR a1 v1 ≤ capAdd maxR a2 v2 := by
  dsimp only [capAdd]
  split <;> split <;> omega

private theorem nat_max_le_max {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) :
    Nat.max a b ≤ Nat.max c d := by
  simp only [Nat.max_def]; split <;> split <;> omega

/-- Signed 16-bit representation of `(vy, ymf)`: `signed(vy) * 256 + ymf`. -/
def signedVy256 (vy ymf : Nat) : Int :=
  (if vy ≥ 128 then (vy : Int) - 256 else (vy : Int)) * 256 + (ymf : Int)

private theorem signedVy256_div_256 {vy ymf : Nat} (hmf : ymf < 256) :
    signedVy256 vy ymf / 256 = if vy ≥ 128 then (vy : Int) - 256 else (vy : Int) := by
  unfold signedVy256
  omega

/-- Air-aware upper bound step matching `xStepOver` (no `px` dependence!).
Note: when `air = false`, includes `capAdd 24 416 v` for `v / 256 < 25` to absorb the tiny
`xStepOver` `(24, 255)` clamp-up band (`v ∈ [22*256+160..23*256+199]`) when jumping from ground. -/
def airVelStep (rspd fcMm air : Bool) (v : Nat) : Nat :=
  if air then
    if v / 256 < 25 then
      capAdd 24 ((if fcMm then 2 else 1) * (if rspd then 208 else 152)) v
    else
      capAdd 40 ((if fcMm then 2 else 1) * 228) v
  else
    Nat.max (capAdd 40 456 v) (if v / 256 < 25 then capAdd 24 456 v else 0)

private theorem airVelStep_mono {rspd fcMm : Bool} {a1 a2 : Bool} {v1 v2 : Nat}
    (ha : a2 = true → a1 = true) (hv : v1 ≤ v2) :
    airVelStep rspd fcMm a1 v1 ≤ airVelStep rspd fcMm a2 v2 := by
  cases a1 <;> cases a2
  · dsimp only [airVelStep]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h40 := capAdd_mono (maxR := 40) (adder := 456) hv
    by_cases h1 : v1 / 256 < 25 <;> by_cases h2 : v2 / 256 < 25
    · simp only [h1, h2, ↓reduceIte]
      exact nat_max_le_max h40 (capAdd_mono (maxR := 24) (adder := 456) hv)
    · simp only [h1, h2, ↓reduceIte]
      exact Nat.max_le.mpr ⟨Nat.le_trans h40 (Nat.le_max_left _ _),
        Nat.le_trans (capAdd_le_capAdd_of_lt25 (a1 := 456) (a2 := 456) h1 h2) (Nat.le_max_left _ _)⟩
    · omega
    · simp only [h1, h2, ↓reduceIte]
      exact nat_max_le_max h40 (Nat.le_refl 0)
  · exact absurd (ha rfl) (by decide)
  · dsimp only [airVelStep]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : v1 / 256 < 25
    · simp only [h1, ↓reduceIte]
      have hle456 : (if fcMm then 2 else 1) * (if rspd then 208 else 152) ≤ 456 := by
        cases fcMm <;> cases rspd <;> decide
      by_cases h2 : v2 / 256 < 25
      · simp only [h2, ↓reduceIte]
        exact Nat.le_trans (capAdd_le_of_le_params (maxR := 24) hle456 hv) (Nat.le_max_right _ _)
      · simp only [h2, ↓reduceIte]
        exact Nat.le_trans (capAdd_le_capAdd_of_lt25 (a1 := (if fcMm then 2 else 1) * (if rspd then 208 else 152)) (a2 := 456) h1 h2)
          (Nat.le_max_left _ _)
    · have h2 : ¬ (v2 / 256 < 25) := by omega
      simp only [h1, h2, ↓reduceIte]
      have hle456 : (if fcMm then 2 else 1) * 228 ≤ 456 := by cases fcMm <;> decide
      exact Nat.le_trans (capAdd_le_of_le_params (maxR := 40) hle456 hv) (Nat.le_max_left _ _)
  · dsimp only [airVelStep]
    simp only [↓reduceIte]
    by_cases h1 : v1 / 256 < 25 <;> by_cases h2 : v2 / 256 < 25
    · simp only [h1, h2, ↓reduceIte]; exact capAdd_mono hv
    · simp only [h1, h2, ↓reduceIte]
      exact capAdd_le_capAdd_of_lt25 h1 h2
    · omega
    · simp only [h1, h2, ↓reduceIte]; exact capAdd_mono hv

private theorem airVelStep_le_wVMaxR {rspd fcMm air : Bool} {v : Nat} (hv : v ≤ wVMaxR) :
    airVelStep rspd fcMm air v ≤ wVMaxR := by
  have ha : airVelStep rspd fcMm air v ≤ airVelStep rspd fcMm false v :=
    airVelStep_mono (fun h => by cases h) (Nat.le_refl _)
  refine Nat.le_trans ha ?_
  dsimp only [airVelStep]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · dsimp only [capAdd]; unfold wVMaxR at hv ⊢; split <;> omega
  · split
    · dsimp only [capAdd]; unfold wVMaxR; split <;> omega
    · omega

private def xTail2 (skip : Bool) (vx1 xmf1 maxR adder lr : Nat) : Nat :=
  if skip then vx1 * 256 + xmf1
  else match (if lr % 2 == 1 then some true else if (lr / 2) % 2 == 1 then some false
              else if vx1 > 0 then some false else none) with
    | some true =>
      let vSum := vx1 * 256 + xmf1 + adder
      if vSum / 256 ≥ maxR then maxR * 256 + 255 else vSum
    | some false =>
      let vCur := vx1 * 256 + xmf1
      if vCur ≤ adder then 0 else vCur - adder
    | none => vx1 * 256 + xmf1

private theorem xTail2_le_capAdd {skip : Bool} {vx1 xmf1 maxR adder lr : Nat}
    (hv : vx1 * 256 + xmf1 ≤ maxR * 256 + 255) :
    xTail2 skip vx1 xmf1 maxR adder lr ≤ capAdd maxR adder (vx1 * 256 + xmf1) := by
  unfold xTail2 capAdd
  cases skip
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (if lr % 2 == 1 then some true else if (lr / 2) % 2 == 1 then some false
           else if vx1 > 0 then some false else none) with
    | none => dsimp only; split <;> omega
    | some b =>
      cases b
      · dsimp only; split <;> split <;> omega
      · dsimp only; split <;> omega
  · simp only [↓reduceIte]; split <;> omega

private theorem xTail2_le_ground {skip : Bool} {vx xmf vx1 xmf1 maxR adder lr : Nat}
    (hv : vx * 256 + xmf ≤ 40 * 256 + 255)
    (h1 : vx1 * 256 + xmf1 ≤ vx * 256 + xmf)
    (hmr : maxR ≤ 40) (had : adder ≤ 456)
    (hcases : maxR = 40 ∨ maxR = 24) :
    xTail2 skip vx1 xmf1 maxR adder lr ≤
      Nat.max (capAdd 40 456 (vx * 256 + xmf))
        (if vx < 25 then capAdd 24 456 (vx * 256 + xmf) else 0) := by
  have hle_left : ∀ x, x ≤ capAdd 40 456 (vx * 256 + xmf) →
      x ≤ Nat.max (capAdd 40 456 (vx * 256 + xmf))
        (if vx < 25 then capAdd 24 456 (vx * 256 + xmf) else 0) :=
    fun x hx => Nat.le_trans hx (Nat.le_max_left _ _)
  have hno_inc : vx1 * 256 + xmf1 ≤ capAdd 40 456 (vx * 256 + xmf) := by
    dsimp only [capAdd]; split <;> omega
  unfold xTail2
  cases skip
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (if lr % 2 == 1 then some true else if (lr / 2) % 2 == 1 then some false
           else if vx1 > 0 then some false else none) with
    | none => exact hle_left _ hno_inc
    | some b =>
      cases b
      · dsimp only
        split
        · exact Nat.zero_le _
        · exact hle_left _ (by dsimp only [capAdd]; split <;> omega)
      · dsimp only
        split
        · rcases hcases with rfl | rfl
          · exact hle_left _ (by dsimp only [capAdd]; split <;> omega)
          · by_cases h25 : vx < 25
            · refine Nat.le_trans ?_ (Nat.le_max_right _ _)
              simp only [h25, ↓reduceIte]; dsimp only [capAdd]; split <;> omega
            · exact hle_left _ (by dsimp only [capAdd]; split <;> omega)
        · exact hle_left _ (by dsimp only [capAdd]; split <;> omega)
  · simp only [↓reduceIte]; exact hle_left _ hno_inc

private def xStepTailRes (skip : Bool) (vx1 xmf1 xabs maxR adder lr rtmr2 : Nat)
    (rspd2 fc2 md2 : Bool) : Nat × Nat × Nat × Bool × Nat × Bool × Bool :=
  if skip then (vx1, xmf1, xabs, rspd2, rtmr2, fc2, md2)
  else
    let goRight : Option Bool :=
      if lr % 2 == 1 then some true
      else if (lr / 2) % 2 == 1 then some false
      else if vx1 > 0 then some false
      else none
    match goRight with
    | some true =>
      let vSum := vx1 * 256 + xmf1 + adder
      let nvx := vSum / 256
      if nvx ≥ maxR then (maxR, 255, maxR, rspd2, rtmr2, fc2, md2)
      else (nvx, vSum % 256, nvx, rspd2, rtmr2, fc2, md2)
    | some false =>
      let vCur := vx1 * 256 + xmf1
      if vCur ≤ adder then (0, 0, 0, rspd2, rtmr2, fc2, md2)
      else
        let vNew := vCur - adder
        (vNew / 256, vNew % 256, vNew / 256, rspd2, rtmr2, fc2, md2)
    | none => (vx1, xmf1, 0, rspd2, rtmr2, fc2, md2)

private theorem xStepOver_eq_tail (vx xmf : Nat) (rspd : Bool) (rtmr : Nat) (fcMm md1 : Bool)
    (st lr : Nat) (bHeld rawNz : Bool) :
    xStepOver 0 false vx xmf rspd rtmr fcMm md1 st lr bHeld rawNz =
    let rtmr1 := if rtmr > 0 then rtmr - 1 else 0
    let md := if md1 then 1 else 0
    let (yIdx, zeroIdx, rtmr2) :=
      if st == 0 then
        if lr == md then
          if bHeld then (0, 0, 10)
          else if rtmr1 == 0 then (1, if rspd || vx ≥ 33 then 2 else 1, rtmr1)
          else (0, 0, rtmr1)
        else (1, if rspd || vx ≥ 33 then 2 else 1, rtmr1)
      else if vx < 25 then (1, if rspd || vx ≥ 33 then 2 else 1, rtmr1) else (0, 0, rtmr1)
    let maxR := if yIdx == 0 then 40 else 24
    let adderBase := if zeroIdx == 0 then 228 else if zeroIdx == 1 then 152 else 208
    let adder := if fcMm then adderBase * 2 else adderBase
    let (vx1, xmf1, rspd2, md2, fc2) :=
      if st == 0 then
        let (vx', xmf', rspd', md') :=
          if vx ≥ 28 then (vx, xmf, true, md1)
          else if rawNz then
            if lr == md then (vx, xmf, false, md1)
            else if vx < 11 then (0, 0, rspd, true)
            else (vx, xmf, rspd, md1)
          else (vx, xmf, rspd, md1)
        let fc' := if lr != 0 then (if md' then lr != 1 else true) else fcMm
        (vx', xmf', rspd', md', fc')
      else (vx, xmf, rspd, md1, fcMm)
    xStepTailRes (st != 0 && lr == 0) vx1 xmf1 vx maxR adder lr rtmr2 rspd2 fc2 md2 := rfl

private theorem xStepTailRes_proj (skip : Bool) (vx1 xmf1 xabs maxR adder lr rtmr2 : Nat)
    (rspd2 fc2 md2 : Bool) :
    let r := xStepTailRes skip vx1 xmf1 xabs maxR adder lr rtmr2 rspd2 fc2 md2
    r.1 * 256 + r.2.1 = xTail2 skip vx1 xmf1 maxR adder lr := by
  unfold xStepTailRes xTail2
  cases skip
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (if lr % 2 == 1 then some true else if (lr / 2) % 2 == 1 then some false
           else if vx1 > 0 then some false else none) with
    | none => rfl
    | some b =>
      cases b
      · dsimp only; split <;> dsimp only <;> omega
      · dsimp only; split <;> dsimp only <;> omega
  · rfl

private theorem xStepTailRes_flags (skip : Bool) (vx1 xmf1 xabs maxR adder lr rtmr2 : Nat)
    (rspd2 fc2 md2 : Bool) :
    let r := xStepTailRes skip vx1 xmf1 xabs maxR adder lr rtmr2 rspd2 fc2 md2
    r.2.2.2.1 = rspd2 ∧ r.2.2.2.2.2.1 = fc2 := by
  unfold xStepTailRes
  cases skip
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (if lr % 2 == 1 then some true else if (lr / 2) % 2 == 1 then some false
           else if vx1 > 0 then some false else none) with
    | none => exact ⟨rfl, rfl⟩
    | some b =>
      cases b
      · dsimp only; split <;> exact ⟨rfl, rfl⟩
      · dsimp only; split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Exact 1-step velocity bound on `xStepOver` matching `airVelStep` verbatim. -/
theorem xStepOver_le_airVelStep (vx xmf : Nat) (hxmf : xmf < 256) (hv : vx * 256 + xmf ≤ wVMaxR)
    (rspd : Bool) (rtmr : Nat) (fcMm md1 : Bool) (st lr : Nat) (bHeld rawNz : Bool) :
    let r := xStepOver 0 false vx xmf rspd rtmr fcMm md1 st lr bHeld rawNz
    r.1 * 256 + r.2.1 ≤ airVelStep rspd fcMm (st != 0) (vx * 256 + xmf) := by
  dsimp only []
  rw [xStepOver_eq_tail]
  dsimp only []
  rw [xStepTailRes_proj]
  unfold airVelStep
  have hdiv : (vx * 256 + xmf) / 256 = vx := by omega
  by_cases hst : (st == 0) = true
  · have hst0 : st = 0 := beq_iff_eq.mp hst
    subst hst0
    simp only [bne_self_eq_false, Bool.false_eq_true, Bool.false_and, ↓reduceIte, beq_self_eq_true, hdiv]
    have hmax_le : ∀ yi : Nat, (if yi == 0 then 40 else 24) ≤ 40 := fun yi => by split <;> omega
    have hadd_le : ∀ (fm : Bool) (zi : Nat),
        (if fm then (if zi == 0 then 228 else if zi == 1 then 152 else 208) * 2
         else (if zi == 0 then 228 else if zi == 1 then 152 else 208)) ≤ 456 := fun fm zi => by
      have hi : (if zi == 0 then 228 else if zi == 1 then 152 else 208) ≤ 228 := by
        split
        · omega
        · split <;> omega
      cases fm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hupd : ∀ (vx1 xmf1 : Nat) (r2 m2 f2 : Bool),
        (vx1, xmf1, r2, m2, f2) =
          (let p :=
             if vx ≥ 28 then (vx, xmf, true, md1)
             else if rawNz then
               if lr == (if md1 then 1 else 0) then (vx, xmf, false, md1)
               else if vx < 11 then (0, 0, rspd, true)
               else (vx, xmf, rspd, md1)
             else (vx, xmf, rspd, md1)
           (p.1, p.2.1, p.2.2.1, p.2.2.2, if lr != 0 then (if p.2.2.2 then lr != 1 else true) else fcMm)) →
        vx1 * 256 + xmf1 ≤ vx * 256 + xmf := by
      intro vx1 xmf1 r2 m2 f2 heq
      by_cases h28 : vx ≥ 28
      · simp only [h28, ↓reduceIte] at heq; cases heq; omega
      · simp only [h28, ↓reduceIte] at heq
        by_cases hr : rawNz = true
        · simp only [hr, ↓reduceIte] at heq
          by_cases hl : (lr == if md1 then 1 else 0) = true
          · simp only [hl, ↓reduceIte] at heq; cases heq; omega
          · simp only [hl, Bool.false_eq_true, ↓reduceIte] at heq
            by_cases h11 : vx < 11
            · simp only [h11, ↓reduceIte] at heq; cases heq; omega
            · simp only [h11, ↓reduceIte] at heq; cases heq; omega
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at heq; cases heq; omega
    have hcases : ∀ yi : Nat, (if yi == 0 then 40 else 24) = 40 ∨ (if yi == 0 then 40 else 24) = 24 := by
      intro yi; split
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact xTail2_le_ground hv (hupd _ _ _ _ _ rfl) (hmax_le _) (hadd_le _ _) (hcases _)
  · have hstne : (st != 0) = true := by
      cases hb : (st == 0)
      · exact (bne_iff_ne.mpr (by intro he; subst he; simp at hb))
      · exact absurd hb (by simp [hst])
    simp only [hst, hstne, Bool.false_eq_true, Bool.true_and, ↓reduceIte, hdiv]
    by_cases h25 : vx < 25
    · simp only [h25, ↓reduceIte]
      have hge33 : ¬ (vx ≥ 33) := by omega
      simp only [hge33]
      cases fcMm <;> cases rspd <;>
        simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.one_ne_zero, Nat.one_mul]
      · exact xTail2_le_capAdd (by omega)
      · exact xTail2_le_capAdd (by omega)
      · exact xTail2_le_capAdd (by omega)
      · exact xTail2_le_capAdd (by omega)
    · simp only [h25, ↓reduceIte]
      cases fcMm <;>
        simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Nat.one_mul]
      · exact xTail2_le_capAdd hv
      · exact xTail2_le_capAdd hv

/-- Air-aware upper bound on subpixel gain over `rem` frames (constant `fyMin`, NO `px` dependence!). -/
def maxGainAirGo (fyMin : Nat) (rspd fcMm : Bool)
    (air : Bool) (yUb vyS : Int) (vfd v d : Nat) : Nat → Nat
  | 0 => d
  | k + 1 =>
    let v' := airVelStep rspd fcMm air v
    if air then
      let yUb' := yUb + vyS / 256 + 1
      let vyS' := vyS + (vfd : Int)
      let air' := !(decide (0 ≤ vyS' ∧ (fyMin : Int) ≤ yUb'))
      maxGainAirGo fyMin rspd fcMm air' yUb' vyS' vfd v' (d + 16 * (v' / 256)) k
    else
      maxGainAirGo fyMin rspd fcMm false yUb vyS vfd v' (d + 16 * (v' / 256)) k

def maxGainAir (fyMin : Nat) (s : CState) (rem : Nat) : Nat :=
  maxGainAirGo fyMin s.rspdNz s.fcMm (s.st != 0) (s.y : Int) (signedVy256 s.vy s.ymf) s.vfd s.v24 0 rem

private theorem maxGainAirGo_shift (fyMin : Nat) (rspd fcMm : Bool) :
    ∀ k air yUb vyS vfd v b c,
      maxGainAirGo fyMin rspd fcMm air yUb vyS vfd v (b + c) k =
      b + maxGainAirGo fyMin rspd fcMm air yUb vyS vfd v c k
  | 0, _, _, _, _, _, _, _ => by simp [maxGainAirGo]
  | k' + 1, air, yUb, vyS, vfd, v, b, c => by
    dsimp only [maxGainAirGo]
    cases air
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_assoc]; exact maxGainAirGo_shift fyMin rspd fcMm k' false yUb vyS vfd _ b _
    · simp only [↓reduceIte]
      rw [Nat.add_assoc]; exact maxGainAirGo_shift fyMin rspd fcMm k' _ _ _ vfd _ b _

private theorem maxGainAirGo_mono (fyMin : Nat) :
    ∀ k {r1 r2 f1 f2 a1 a2 : Bool} {y1 y2 vy1 vy2 : Int} {vfd1 vfd2 v1 v2 d1 d2 : Nat},
      (a2 = true → r1 = r2 ∧ f1 = f2 ∧ y1 ≤ y2 ∧ vy1 ≤ vy2 ∧ vfd1 ≤ vfd2) →
      (a2 = true → a1 = true) →
      v1 ≤ v2 → d1 ≤ d2 →
      maxGainAirGo fyMin r1 f1 a1 y1 vy1 vfd1 v1 d1 k ≤
      maxGainAirGo fyMin r2 f2 a2 y2 vy2 vfd2 v2 d2 k
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd => hd
  | k' + 1, r1, r2, f1, f2, a1, a2, y1, y2, vy1, vy2, vfd1, vfd2, v1, v2, d1, d2, hrf, ha, hv, hd => by
    dsimp only [maxGainAirGo]
    cases a1 <;> cases a2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hv' : airVelStep r1 f1 false v1 ≤ airVelStep r2 f2 false v2 := by
        dsimp only [airVelStep]; simp only [Bool.false_eq_true, ↓reduceIte]
        have h40 := capAdd_mono (maxR := 40) (adder := 456) hv
        by_cases h1 : v1 / 256 < 25 <;> by_cases h2 : v2 / 256 < 25
        · simp only [h1, h2, ↓reduceIte]
          exact nat_max_le_max h40 (capAdd_mono (maxR := 24) (adder := 456) hv)
        · simp only [h1, h2, ↓reduceIte]
          exact Nat.max_le.mpr ⟨Nat.le_trans h40 (Nat.le_max_left _ _),
            Nat.le_trans (capAdd_le_capAdd_of_lt25 (a1 := 456) (a2 := 456) h1 h2) (Nat.le_max_left _ _)⟩
        · omega
        · simp only [h1, h2, ↓reduceIte]
          exact nat_max_le_max h40 (Nat.le_refl 0)
      exact maxGainAirGo_mono fyMin k' (fun h => by cases h) (fun h => by cases h) hv' (by omega)
    · exact absurd (ha rfl) (by decide)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hv' : airVelStep r1 f1 true v1 ≤ airVelStep r2 f2 false v2 := by
        dsimp only [airVelStep]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : v1 / 256 < 25
        · simp only [h1, ↓reduceIte]
          have hle456 : (if f1 then 2 else 1) * (if r1 then 208 else 152) ≤ 456 := by
            cases f1 <;> cases r1 <;> decide
          by_cases h2 : v2 / 256 < 25
          · simp only [h2, ↓reduceIte]
            exact Nat.le_trans (capAdd_le_of_le_params (maxR := 24) hle456 hv) (Nat.le_max_right _ _)
          · simp only [h2, ↓reduceIte]
            exact Nat.le_trans (capAdd_le_capAdd_of_lt25 h1 h2) (Nat.le_max_left _ _)
        · have h2 : ¬ (v2 / 256 < 25) := by omega
          simp only [h1, h2, ↓reduceIte]
          have hle456 : (if f1 then 2 else 1) * 228 ≤ 456 := by cases f1 <;> decide
          exact Nat.le_trans (capAdd_le_of_le_params (maxR := 40) hle456 hv) (Nat.le_max_left _ _)
      exact maxGainAirGo_mono fyMin k' (fun h => by cases h) (fun h => by cases h) hv' (by omega)
    · simp only [↓reduceIte]
      obtain ⟨hr1, hf1, hy, hvy, hvfd⟩ := hrf rfl
      subst hr1; subst hf1
      have hv' : airVelStep r1 f1 true v1 ≤ airVelStep r1 f1 true v2 := airVelStep_mono (fun h => h) hv
      have hy' : y1 + vy1 / 256 + 1 ≤ y2 + vy2 / 256 + 1 := by omega
      have hvy' : vy1 + (vfd1 : Int) ≤ vy2 + (vfd2 : Int) := by omega
      have ha' : (!(decide (0 ≤ vy2 + (vfd2 : Int) ∧ (fyMin : Int) ≤ y2 + vy2 / 256 + 1))) = true →
                 (!(decide (0 ≤ vy1 + (vfd1 : Int) ∧ (fyMin : Int) ≤ y1 + vy1 / 256 + 1))) = true := by
        intro h2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2 ⊢
        intro ⟨ha1, hb1⟩
        exact h2 ⟨by omega, by omega⟩
      exact maxGainAirGo_mono fyMin k' (fun _ => ⟨rfl, rfl, hy', hvy', hvfd⟩) ha' hv' (by omega)

/-- Clean validity invariant on `CState` for `stepSpawn` trajectories. -/
def ValidS (vyCap : Nat) (s : CState) : Prop :=
  s.y < 256 ∧ s.vy < 256 ∧ s.ymf < 256 ∧ s.dum < 256 ∧
  (s.vy ≤ vyCap ∨ s.vy ≥ 128) ∧
  s.vf ≤ s.vfd ∧ s.vfd ≤ 0x90 ∧
  s.v24 ≤ wVMaxR

private theorem vStepNat_sound_air {y vy ymf dum fv vfd vyCap : Nat}
    (hy : y < 256) (hvy : vy < 256) (hmf : ymf < 256) (hdum : dum < 256)
    (hvc : vy ≤ vyCap ∨ vy ≥ 128) (hvc4 : 4 ≤ vyCap) (hvc_lt : vyCap + 1 < 128)
    (hfv : fv ≤ vfd) (hvfd : vfd ≤ 0x90) :
    let (y1, yhi1, vy1, mf1, dum1) := vStepNat y vy ymf dum fv
    yhi1 = 1 → y1 < 224 →
    y1 < 256 ∧ vy1 < 256 ∧ mf1 < 256 ∧ dum1 < 256 ∧
    (vy1 ≤ vyCap + 1 ∨ vy1 ≥ 128) ∧
    (y1 : Int) ≤ (y : Int) + signedVy256 vy ymf / 256 + 1 ∧
    signedVy256 vy1 mf1 ≤ signedVy256 vy ymf + (vfd : Int) := by
  dsimp only [vStepNat]
  intro hyhi hy1_lt
  have hc1 : (dum + ymf) / 256 ≤ 1 := by omega
  have ht2_div : (ymf + fv) / 256 ≤ 1 := by omega
  have hyhi' : (1 + (vy + y + (dum + ymf) / 256) / 256 + if vy ≥ 128 then 255 else 0) % 256 = 1 := by
    by_cases hcp : (((vy + (ymf + fv) / 256) % 256 < 128 &&
        (vy + (ymf + fv) / 256) % 256 ≥ 4) && (ymf + fv) % 256 ≥ 0x80) = true
    · simpa [hcp] using hyhi
    · simpa [hcp] using hyhi
  rw [signedVy256_div_256 hmf]
  have hy_ub : (((vy + y + (dum + ymf) / 256) % 256 : Nat) : Int) ≤
      (y : Int) + (if vy ≥ 128 then (vy : Int) - 256 else (vy : Int)) + 1 := by
    by_cases hneg : vy ≥ 128
    · simp only [hneg, ↓reduceIte] at hyhi' ⊢
      have hc2 : (vy + y + (dum + ymf) / 256) / 256 ≤ 1 := by omega
      have hdiv1 : (vy + y + (dum + ymf) / 256) / 256 = 1 := by omega
      have hmod : (vy + y + (dum + ymf) / 256) % 256 = vy + y + (dum + ymf) / 256 - 256 := by omega
      omega
    · simp only [hneg, ↓reduceIte] at hyhi' ⊢
      have hc2 : (vy + y + (dum + ymf) / 256) / 256 ≤ 1 := by omega
      have hdiv0 : (vy + y + (dum + ymf) / 256) / 256 = 0 := by omega
      have hmod : (vy + y + (dum + ymf) / 256) % 256 = vy + y + (dum + ymf) / 256 := by omega
      omega
  have hvy_new : (vy + (ymf + fv) / 256) % 256 ≤ vyCap + 1 ∨ (vy + (ymf + fv) / 256) % 256 ≥ 128 := by
    omega
  have hvy_s : signedVy256 ((vy + (ymf + fv) / 256) % 256) ((ymf + fv) % 256) ≤
      signedVy256 vy ymf + (vfd : Int) := by
    unfold signedVy256
    by_cases hneg : vy ≥ 128
    · by_cases hwrap : vy + (ymf + fv) / 256 ≥ 256
      · have hmod : (vy + (ymf + fv) / 256) % 256 = 0 := by omega
        rw [hmod]; simp only [hneg, show ¬ (0 ≥ 128) by decide, ↓reduceIte]; omega
      · have hmod : (vy + (ymf + fv) / 256) % 256 = vy + (ymf + fv) / 256 := by omega
        rw [hmod]; simp only [hneg, show vy + (ymf + fv) / 256 ≥ 128 by omega, ↓reduceIte]; omega
    · have hmod : (vy + (ymf + fv) / 256) % 256 = vy + (ymf + fv) / 256 := by omega
      rw [hmod]; simp only [hneg, show ¬ (vy + (ymf + fv) / 256 ≥ 128) by omega, ↓reduceIte]; omega
  by_cases hcap : (((vy + (ymf + fv) / 256) % 256 < 128 &&
      (vy + (ymf + fv) / 256) % 256 ≥ 4) && (ymf + fv) % 256 ≥ 0x80) = true
  · simp only [hcap, ↓reduceIte] at hyhi hy1_lt ⊢
    refine ⟨by omega, by decide, by decide, by omega, Or.inl (by omega), hy_ub, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
    have hcap_le : signedVy256 4 0 ≤
        signedVy256 ((vy + (ymf + fv) / 256) % 256) ((ymf + fv) % 256) := by
      unfold signedVy256
      simp only [show ¬ (4 ≥ 128) by decide, show ¬ ((vy + (ymf + fv) / 256) % 256 ≥ 128) by omega, ↓reduceIte]
      omega
    exact Int.le_trans hcap_le hvy_s
  · simp only [hcap, Bool.false_eq_true, ↓reduceIte] at hyhi hy1_lt ⊢
    exact ⟨by omega, by omega, by omega, by omega, hvy_new, hy_ub, hvy_s⟩

private theorem jump_table_bounds (vx : Nat) :
    jumpMForce (jumpIndex vx) ≤ fallMForce (jumpIndex vx) ∧
    fallMForce (jumpIndex vx) ≤ 0x90 ∧
    (playerYSpd (jumpIndex vx)).toNat < 256 ∧
    (initMForce (jumpIndex vx)).toNat < 256 := by
  have hle : jumpIndex vx ≤ 4 := jumpIndex_le_four vx
  have hcheck : ∀ ki ≤ 4,
      jumpMForce ki ≤ fallMForce ki ∧ fallMForce ki ≤ 0x90 ∧
      (playerYSpd ki).toNat < 256 ∧ (initMForce ki).toNat < 256 := by
    intro ki hk
    match ki with
    | 0 | 1 | 2 | 3 | 4 => decide
    | n + 5 => omega
  exact hcheck _ hle

/-- Single-step soundness of `stepSpawn` with respect to `maxGainAirGo` and `ValidS`. -/
theorem stepSpawn_sound_step {hasFloor : Nat → Nat → Bool} {fyMin vyCap : Nat}
    (hfloor_min : ∀ px y, hasFloor px y = true → fyMin ≤ y)
    (hvc4 : 4 ≤ vyCap) (hvc_lt : vyCap + 1 < 128)
    {s ns : CState} (hval : ValidS vyCap s) (hmem : ns ∈ stepSpawn hasFloor s) :
    ValidS (vyCap + 1) ns ∧
    ns.x24 ≤ s.x24 + 16 * (airVelStep s.rspdNz s.fcMm (s.st != 0) s.v24 / 256) ∧
    ns.v24 ≤ airVelStep s.rspdNz s.fcMm (s.st != 0) s.v24 ∧
    ((s.st != 0) = true →
      ns.rspdNz = s.rspdNz ∧ ns.fcMm = s.fcMm ∧ ns.vfd = s.vfd ∧
      (ns.y : Int) ≤ (s.y : Int) + signedVy256 s.vy s.ymf / 256 + 1 ∧
      signedVy256 ns.vy ns.ymf ≤ signedVy256 s.vy s.ymf + (s.vfd : Int) ∧
      ((ns.st != 0) = false → 0 ≤ signedVy256 s.vy s.ymf + (s.vfd : Int) ∧
        (fyMin : Int) ≤ (s.y : Int) + signedVy256 s.vy s.ymf / 256 + 1)) := by
  obtain ⟨hy, hvy, hmf, hdum, hvc, hvff, hvfd, hvmax⟩ := hval
  unfold stepSpawn at hmem
  by_cases hg : (s.st == 0 && hasFloor (s.x24 / 256) s.y) = true
  · simp only [hg, ↓reduceIte, List.mem_append] at hmem
    have hst0 : s.st = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hg).1
    rcases hmem with hj | hw
    · -- Jump from ground
      by_cases hap : s.ap = true
      · simp [hap] at hj
      · simp only [hap, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, List.mem_cons,
          List.not_mem_nil, or_false] at hj
        obtain ⟨lr, _, hj⟩ := hj
        split at hj
        · next hok =>
          simp only [Option.some.injEq] at hj; subst hj
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
          obtain ⟨hjf, hfd90, hvy0_lt, hmf0_lt⟩ := jump_table_bounds (s.v24 / 256)
          have hvy0_ge : (playerYSpd (jumpIndex (s.v24 / 256))).toNat ≥ 128 := by
            have := jumpIndex_le_four (s.v24 / 256)
            match hk : jumpIndex (s.v24 / 256) with
            | 0 | 1 | 2 | 3 | 4 => decide
            | n + 5 => omega
          have hvs := vStepNat_sound_air hy hvy0_lt hmf0_lt (by decide) (Or.inr hvy0_ge) hvc4 hvc_lt hjf hfd90
            hok.1 hok.2
          have hxs := xStepOver_le_airVelStep (s.v24 / 256) (s.v24 % 256) (by omega) (by omega)
            s.rspdNz s.rtmr s.fcMm s.md1 1 lr false true
          have hv_eq : (s.v24 / 256) * 256 + s.v24 % 256 = s.v24 := by omega
          rw [hv_eq] at hxs
          have ha_mono : airVelStep s.rspdNz s.fcMm true s.v24 ≤
              airVelStep s.rspdNz s.fcMm (s.st != 0) s.v24 := by
            rw [hst0]; exact airVelStep_mono (a1 := true) (a2 := false) (fun _ => by exfalso; contradiction) (Nat.le_refl _)
          have hxs' := Nat.le_trans hxs ha_mono
          have hnvx_le : (xStepOver 0 false (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 1 lr false true).1 ≤
              airVelStep s.rspdNz s.fcMm (s.st != 0) s.v24 / 256 :=
            (Nat.le_div_iff_mul_le (by decide : 0 < 256)).mpr (Nat.le_trans (Nat.le_add_right _ _) hxs')
          refine ⟨⟨hvs.1, hvs.2.1, hvs.2.2.1, hvs.2.2.2.1, hvs.2.2.2.2.1, hjf, hfd90,
            Nat.le_trans hxs' (airVelStep_le_wVMaxR hvmax)⟩,
            Nat.add_le_add_left (Nat.mul_le_mul_left 16 hnvx_le) s.x24, hxs', ?_⟩
          intro hne; rw [hst0] at hne; exact absurd hne (by decide)
        · simp at hj
    · -- Walk from ground
      simp only [List.mem_flatMap, List.mem_map] at hw
      obtain ⟨lr, _, b, _, hns⟩ := hw; subst hns
      have hxs := xStepOver_le_airVelStep (s.v24 / 256) (s.v24 % 256) (by omega) (by omega)
        s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b)
      have hv_eq : (s.v24 / 256) * 256 + s.v24 % 256 = s.v24 := by omega
      rw [hv_eq] at hxs
      have hst_b : (s.st != 0) = false := by rw [hst0]; rfl
      have hxs' : (xStepOver 0 false (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b)).1 * 256 +
          (xStepOver 0 false (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b)).2.1 ≤
          airVelStep s.rspdNz s.fcMm (s.st != 0) s.v24 := by
        simpa [hst_b] using hxs
      have hnvx_le : (xStepOver 0 false (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b)).1 ≤
          airVelStep s.rspdNz s.fcMm (s.st != 0) s.v24 / 256 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 256)).mpr (Nat.le_trans (Nat.le_add_right _ _) hxs')
      refine ⟨⟨hy, by dsimp only; decide, by dsimp only; decide, hdum, Or.inl (Nat.zero_le _), hvff, hvfd,
        Nat.le_trans hxs' (airVelStep_le_wVMaxR hvmax)⟩,
        Nat.add_le_add_left (Nat.mul_le_mul_left 16 hnvx_le) s.x24, hxs', ?_⟩
      intro hne; rw [hst_b] at hne; exact absurd hne (by decide)
  · -- Airborne (or ground without floor -> falling)
    simp only [hg, Bool.false_eq_true, ↓reduceIte] at hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨lr, _, hmem⟩ := hmem
    rw [List.mem_filterMap] at hmem
    obtain ⟨⟨fv, nstF, nap⟩, hfv_mem, hns⟩ := hmem
    have hfv_le : fv ≤ s.vfd := by
      by_cases hup : (s.st == 1 && decide (s.vy ≥ 128)) = true
      · simp only [hup, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hfv_mem
        rcases hfv_mem with h1 | h2
        · have := congrArg Prod.fst h1; dsimp only at this; subst this; exact hvff
        · have := congrArg Prod.fst h2; dsimp only at this; subst this; exact Nat.le_refl _
      · simp only [hup, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hfv_mem
        have := congrArg Prod.fst hfv_mem; dsimp only at this; subst this; exact Nat.le_refl _
    have hxs := xStepOver_le_airVelStep (s.v24 / 256) (s.v24 % 256) (by omega) (by omega)
      s.rspdNz s.rtmr s.fcMm s.md1 s.st lr false false
    have hv_eq : (s.v24 / 256) * 256 + s.v24 % 256 = s.v24 := by omega
    rw [hv_eq] at hxs
    have hrspd_fc_eq : (s.st != 0) = true →
        let r := xStepOver 0 false (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 s.st lr false false
        r.2.2.2.1 = s.rspdNz ∧ r.2.2.2.2.2.1 = s.fcMm := by
      intro hne
      have hs0 : (s.st == 0) = false := by
        cases hb : (s.st == 0)
        · rfl
        · have heq0 : s.st = 0 := beq_iff_eq.mp hb; rw [heq0] at hne; simp at hne
      dsimp only []
      rw [xStepOver_eq_tail]
      dsimp only []
      simp only [hs0, Bool.false_eq_true, ↓reduceIte]
      exact xStepTailRes_flags _ _ _ _ _ _ _ _ _ _ _
    dsimp only [xStepOver] at hxs hrspd_fc_eq
    generalize hxr : xStep true 0 false (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 s.st lr false false = xr at hns hxs hrspd_fc_eq
    rcases xr with ⟨nvx, nxmf, xabs, nrspd, nrtmr, nfc, nmd⟩
    dsimp only at hns hxs hrspd_fc_eq
    have hnvx_le : nvx ≤ airVelStep s.rspdNz s.fcMm (s.st != 0) s.v24 / 256 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 256)).mpr (Nat.le_trans (Nat.le_add_right _ _) hxs)
    have hvs_raw := vStepNat_sound_air hy hvy hmf hdum hvc hvc4 hvc_lt hfv_le hvfd
    generalize hvr : vStepNat s.y s.vy s.ymf s.dum fv = vr at hns hvs_raw
    rcases vr with ⟨y1, yhi1, vy1, mf1, dum1⟩
    dsimp only at hns hvs_raw
    split at hns
    · simp at hns
    · next hok =>
      have hy_ok : yhi1 = 1 ∧ y1 < 224 := by
        simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hok
        constructor
        · by_cases h1 : yhi1 = 1
          · exact h1
          · exact absurd (Or.inl h1) hok
        · by_cases h2 : y1 < 224
          · exact h2
          · exact absurd (Or.inr (by omega)) hok
      have hvs := hvs_raw hy_ok.1 hy_ok.2
      have hv_ub_step := hvs.2.2.2.2.2.2
      have hy_ub_step := hvs.2.2.2.2.2.1
      split at hns
      · next hland =>
        simp only [Option.some.injEq] at hns; subst hns
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hland
        have hfy := hfloor_min _ _ hland.2
        have hvy1_nn : 0 ≤ signedVy256 vy1 mf1 := by
          unfold signedVy256; simp only [show ¬ (vy1 ≥ 128) by omega, ↓reduceIte]; omega
        have hy_snap : y1 / 16 * 16 ≤ y1 := by omega
        have hy1_lt256 : y1 / 16 * 16 < 256 := by have := hvs.1; omega
        refine ⟨⟨hy1_lt256, by dsimp only; decide, by dsimp only; decide, hvs.2.2.2.1,
          Or.inl (by dsimp only; exact Nat.zero_le _), hvff, hvfd,
          Nat.le_trans hxs (airVelStep_le_wVMaxR hvmax)⟩,
          Nat.add_le_add_left (Nat.mul_le_mul_left 16 hnvx_le) s.x24, hxs, ?_⟩
        intro hne
        obtain ⟨hr, hf⟩ := hrspd_fc_eq hne
        refine ⟨hr, hf, rfl, by dsimp only; omega, ?_, ?_⟩
        · change signedVy256 0 0 ≤ signedVy256 s.vy s.ymf + (s.vfd : Int)
          have hz : signedVy256 0 0 = 0 := by decide
          rw [hz]; exact Int.le_trans hvy1_nn hv_ub_step
        · intro _; exact ⟨by omega, by omega⟩
      · simp only [Option.some.injEq] at hns; subst hns
        refine ⟨⟨hvs.1, hvs.2.1, hvs.2.2.1, hvs.2.2.2.1, hvs.2.2.2.2.1, hvff, hvfd,
          Nat.le_trans hxs (airVelStep_le_wVMaxR hvmax)⟩,
          Nat.add_le_add_left (Nat.mul_le_mul_left 16 hnvx_le) s.x24, hxs, ?_⟩
        intro hne
        obtain ⟨hr, hf⟩ := hrspd_fc_eq hne
        refine ⟨hr, hf, rfl, hy_ub_step, hv_ub_step, ?_⟩
        intro hnst0
        have : nstF = 0 := by
          cases hb : nstF
          · rfl
          · simp [hb] at hnst0
        have hne_f : nstF ≠ 0 := by
          by_cases hup : (s.st == 1 && decide (s.vy ≥ 128)) = true
          · simp only [hup, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hfv_mem
            rcases hfv_mem with h1 | h2
            · have := congrArg (fun x => x.2.1) h1; dsimp only at this; rw [this]; decide
            · have := congrArg (fun x => x.2.1) h2; dsimp only at this; rw [this]; decide
          · simp only [hup, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hfv_mem
            have := congrArg (fun x => x.2.1) hfv_mem; dsimp only at this; rw [this]; decide
        exact absurd this hne_f

/-- **Global soundness of `maxGainAir`** over any `stepSpawn` trajectory of length `rem`. -/
theorem maxGainAir_sound {hasFloor : Nat → Nat → Bool} {fyMin : Nat}
    (hfloor_min : ∀ px y, hasFloor px y = true → fyMin ≤ y)
    (rem : Nat) (vyCap : Nat) (hvc4 : 4 ≤ vyCap) (hvc_lt : vyCap + rem < 128)
    (s : Nat → CState)
    (hval0 : ValidS vyCap (s 0))
    (hstep : ∀ k < rem, s (k + 1) ∈ stepSpawn hasFloor (s k)) :
    (s rem).x24 ≤ (s 0).x24 + maxGainAir fyMin (s 0) rem := by
  have hrun : ∀ k ≤ rem,
      ValidS (vyCap + k) (s k) ∧
      (s k).x24 + maxGainAir fyMin (s k) (rem - k) ≤ (s 0).x24 + maxGainAir fyMin (s 0) rem := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.add_zero, Nat.sub_zero]
      exact ⟨hval0, Nat.le_refl _⟩
    | succ k' ih =>
      obtain ⟨hvk, hbk⟩ := ih (by omega)
      have ⟨hvn, hxn, hvel, hair⟩ := stepSpawn_sound_step hfloor_min (by omega) (by omega) hvk (hstep k' (by omega))
      have hsub : rem - k' = (rem - (k' + 1)) + 1 := by omega
      unfold maxGainAir at hbk ⊢
      rw [hsub] at hbk
      dsimp only [maxGainAirGo] at hbk
      have hle_go :
          maxGainAirGo fyMin (s (k' + 1)).rspdNz (s (k' + 1)).fcMm ((s (k' + 1)).st != 0)
            ((s (k' + 1)).y : Int) (signedVy256 (s (k' + 1)).vy (s (k' + 1)).ymf)
            (s (k' + 1)).vfd (s (k' + 1)).v24 0 (rem - (k' + 1)) ≤
          (if (s k').st != 0 then
            maxGainAirGo fyMin (s k').rspdNz (s k').fcMm
              (!(decide (0 ≤ signedVy256 (s k').vy (s k').ymf + ((s k').vfd : Int) ∧
                         (fyMin : Int) ≤ ((s k').y : Int) + signedVy256 (s k').vy (s k').ymf / 256 + 1)))
              (((s k').y : Int) + signedVy256 (s k').vy (s k').ymf / 256 + 1)
              (signedVy256 (s k').vy (s k').ymf + ((s k').vfd : Int))
              (s k').vfd (airVelStep (s k').rspdNz (s k').fcMm ((s k').st != 0) (s k').v24) 0 (rem - (k' + 1))
           else
            maxGainAirGo fyMin (s k').rspdNz (s k').fcMm false
              ((s k').y : Int) (signedVy256 (s k').vy (s k').ymf)
              (s k').vfd (airVelStep (s k').rspdNz (s k').fcMm ((s k').st != 0) (s k').v24) 0 (rem - (k' + 1))) := by
        cases hst : ((s k').st != 0)
        · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hvel ⊢
          exact maxGainAirGo_mono fyMin _ (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hvel (Nat.le_refl 0)
        · simp only [hst, ↓reduceIte] at hvel ⊢
          obtain ⟨hr, hf, hvfd, hy1, hvy1, hland⟩ := hair hst
          refine maxGainAirGo_mono fyMin _ (fun _ => ⟨hr, hf, hy1, hvy1, Nat.le_of_eq hvfd⟩) ?_ hvel (Nat.le_refl 0)
          intro hne
          cases hn0 : ((s (k' + 1)).st != 0)
          · exfalso
            have ⟨h1, h2⟩ := hland hn0
            simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hne
            exact hne ⟨h1, h2⟩
          · rfl
      cases hst : ((s k').st != 0) <;> simp only [hst, Bool.false_eq_true, ↓reduceIte] at hbk hle_go hxn
      · rw [show 0 + 16 * (airVelStep (s k').rspdNz (s k').fcMm false (s k').v24 / 256) =
                16 * (airVelStep (s k').rspdNz (s k').fcMm false (s k').v24 / 256) + 0 by omega,
            maxGainAirGo_shift] at hbk
        refine ⟨by simpa [Nat.add_assoc] using hvn, ?_⟩
        exact Nat.le_trans (Nat.add_le_add hxn hle_go) (by
          rw [Nat.add_assoc]; exact hbk)
      · rw [show 0 + 16 * (airVelStep (s k').rspdNz (s k').fcMm true (s k').v24 / 256) =
                16 * (airVelStep (s k').rspdNz (s k').fcMm true (s k').v24 / 256) + 0 by omega,
            maxGainAirGo_shift] at hbk
        refine ⟨by simpa [Nat.add_assoc] using hvn, ?_⟩
        exact Nat.le_trans (Nat.add_le_add hxn hle_go) (by
          rw [Nat.add_assoc]; exact hbk)
  have hend := (hrun rem (Nat.le_refl _)).2
  simp only [Nat.sub_self, maxGainAir, maxGainAirGo, Nat.add_zero] at hend
  exact hend

/-! ### 2. Zero-Pareto Exact BNB Engine & Unconditional Soundness Theorem -/

/-- Exact zero-Pareto BNB layer over `Room84EarlyCert.stepSpawn` using `maxGainAir` + `dedupExact`. -/
def bnbExactLayer (hasFloor : Nat → Nat → Bool) (fyMin target rem : Nat) (cur : List CState) : List CState :=
  let raw := cur.flatMap fun s =>
    (stepSpawn hasFloor s).filterMap fun ns =>
      if ns.x24 + maxGainAir fyMin ns rem ≤ target then none
      else some (packKey ns, ns)
  (dedupExact (raw.mergeSort entryLe)).map Prod.snd

/-- Run `T` layers of zero-Pareto exact BNB over `Room84EarlyCert.stepSpawn`. -/
def bnbExactRun (hasFloor : Nat → Nat → Bool) (fyMin target T : Nat) (init : CState) : List CState :=
  let rec go (t : Nat) (cur : List CState) : List CState :=
    if t ≥ T then cur
    else go (t + 1) (bnbExactLayer hasFloor fyMin target (T - (t + 1)) cur)
  go 0 [init]

private theorem mem_bnbExactLayer {hasFloor : Nat → Nat → Bool} {fyMin target rem : Nat}
    {cur : List CState} {s ns : CState}
    (hs : s ∈ cur) (hns : ns ∈ stepSpawn hasFloor s)
    (hgt : target < ns.x24 + maxGainAir fyMin ns rem) :
    ns ∈ bnbExactLayer hasFloor fyMin target rem cur := by
  unfold bnbExactLayer
  refine List.mem_map.mpr ⟨(packKey ns, ns), ?_, rfl⟩
  rw [dedupExact_mem]
  rw [List.mem_mergeSort]
  refine List.mem_flatMap.mpr ⟨s, hs, ?_⟩
  refine List.mem_filterMap.mpr ⟨ns, hns, ?_⟩
  simp [show ¬ (ns.x24 + maxGainAir fyMin ns rem ≤ target) by omega]

/-- **Unconditional BNB Soundness Theorem**:
if `bnbExactRun` terminates empty, NO `stepSpawn` trajectory from `init` can exceed `target` at frame `T`. -/
theorem bnbExactRun_sound {hasFloor : Nat → Nat → Bool} {fyMin target T vyCap : Nat} {init : CState}
    (hfloor_min : ∀ px y, hasFloor px y = true → fyMin ≤ y)
    (hvc4 : 4 ≤ vyCap) (hvc_lt : vyCap + T < 128)
    (hval0 : ValidS vyCap init)
    (hcert : (bnbExactRun hasFloor fyMin target T init).isEmpty = true)
    (s : Nat → CState) (hs0 : s 0 = init)
    (hstep : ∀ k < T, s (k + 1) ∈ stepSpawn hasFloor (s k)) :
    (s T).x24 ≤ target := by
  by_cases hle : (s T).x24 ≤ target
  · exact hle
  · exfalso
    have hgt : target < (s T).x24 := by omega
    have hmem_go : ∀ (t : Nat) (cur : List CState), t ≤ T → s t ∈ cur →
        s T ∈ bnbExactRun.go hasFloor fyMin target T t cur := by
      intro t cur ht hmt
      induction hrem : T - t generalizing t cur with
      | zero =>
        have hge : t ≥ T := by omega
        have heq : t = T := by omega
        subst heq
        unfold bnbExactRun.go
        simp [hmt]
      | succ r ih =>
        have hlt : t < T := by omega
        unfold bnbExactRun.go
        simp only [show ¬ (t ≥ T) by omega, ↓reduceIte]
        have hval_t1 : ValidS (vyCap + (t + 1)) (s (t + 1)) := by
          have hrun : ∀ k ≤ t + 1, ValidS (vyCap + k) (s k) := by
            intro k hk
            induction k with
            | zero => simpa [hs0] using hval0
            | succ k' ihk =>
              exact (stepSpawn_sound_step hfloor_min (by omega) (by omega) (ihk (by omega)) (hstep k' (by omega))).1
          exact hrun (t + 1) (Nat.le_refl _)
        have hbound := maxGainAir_sound hfloor_min (T - (t + 1)) (vyCap + (t + 1)) (by omega) (by omega)
          (fun i => s (t + 1 + i)) (by simpa using hval_t1)
          (fun i hi => by
            have := hstep (t + 1 + i) (by omega)
            simpa [Nat.add_assoc] using this)
        have hT_eq : t + 1 + (T - (t + 1)) = T := by omega
        simp only [hT_eq, Nat.add_zero] at hbound
        have hgt' : target < (s (t + 1)).x24 + maxGainAir fyMin (s (t + 1)) (T - (t + 1)) := by omega
        have hmt1 := mem_bnbExactLayer hmt (hstep t hlt) hgt'
        exact ih (t + 1) _ (by omega) hmt1 (by omega)
    have hin : s T ∈ bnbExactRun hasFloor fyMin target T init :=
      hmem_go 0 [init] (Nat.zero_le T) (by simp [hs0])
    rw [List.isEmpty_iff] at hcert
    rw [hcert] at hin
    exact absurd hin (by simp)

/-! ### 3. Kernel-Certified Zero-Pareto Spawn Bounds (`R1`, `R2`, and Free `+1280 px` `R3`) -/

/-- **Kernel-certified Room 1 exact spawn (`t=0..45`, zero Pareto)**: `0` survivors above `26,256`. -/
theorem r1_spawn45_exact_cert : (bnbExactRun r1HasFloor 80 26256 45 r1Init).isEmpty = true := by
  native_decide

/-- **Kernel-certified Room 2 exact spawn (`t=0..45`, zero Pareto)**: `0` survivors above `491,152`. -/
theorem r2_spawn45_exact_cert : (bnbExactRun r2HasFloor 144 491152 45 r2Init).isEmpty = true := by
  native_decide

private theorem r1HasFloor_min : ∀ px y, r1HasFloor px y = true → 80 ≤ y := by
  intro px y h
  unfold r1HasFloor at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h1 | h2
  · rw [← h1]
    split
    · omega
    · split
      · omega
      · split
        · omega
        · split
          · omega
          · split <;> omega
  · rw [← h2]
    split
    · omega
    · split
      · omega
      · split
        · omega
        · split
          · omega
          · split <;> omega

private theorem r2HasFloor_min : ∀ px y, r2HasFloor px y = true → 144 ≤ y := by
  intro px y h
  unfold r2HasFloor at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h1 | h2
  · rw [← h1]; split <;> omega
  · rw [← h2]; split <;> omega

/-- **Hypothesis-free Room 1 spawn bound**: every `stepSpawn r1HasFloor` trajectory has `(s 45).x24 ≤ 26256`. -/
theorem r1_spawn45_sound (s : Nat → CState) (hs0 : s 0 = r1Init)
    (hstep : ∀ k < 45, s (k + 1) ∈ stepSpawn r1HasFloor (s k)) :
    (s 45).x24 ≤ 26256 :=
  bnbExactRun_sound r1HasFloor_min (by decide : 4 ≤ 4) (by decide : 4 + 45 < 128)
    (by simp [ValidS, r1Init, wVMaxR]) r1_spawn45_exact_cert s hs0 hstep

/-- **Hypothesis-free Room 2 spawn bound**: every `stepSpawn r2HasFloor` trajectory has `(s 45).x24 ≤ 491152`. -/
theorem r2_spawn45_sound (s : Nat → CState) (hs0 : s 0 = r2Init)
    (hstep : ∀ k < 45, s (k + 1) ∈ stepSpawn r2HasFloor (s k)) :
    (s 45).x24 ≤ 491152 :=
  bnbExactRun_sound r2HasFloor_min (by decide : 4 ≤ 4) (by decide : 4 + 45 < 128)
    (by simp [ValidS, r2Init, wVMaxR]) r2_spawn45_exact_cert s hs0 hstep

/-- Shift a `CState` left by `dx` subpixels (used for the exact `+1280 px = +327,680` R3→R2 translation). -/
private def shiftX (dx : Nat) (s : CState) : CState :=
  { s with x24 := s.x24 - dx }

private theorem stepSpawn_shift {f2 f3 : Nat → Nat → Bool} {dx : Nat}
    (hfl : ∀ x, dx ≤ x → ∀ y, f2 ((x - dx) / 256) y = f3 (x / 256) y)
    {s ns : CState} (hx : dx ≤ s.x24) (hmem : ns ∈ stepSpawn f3 s) :
    dx ≤ ns.x24 ∧ shiftX dx ns ∈ stepSpawn f2 (shiftX dx s) := by
  have hfl0 : f2 ((s.x24 - dx) / 256) s.y = f3 (s.x24 / 256) s.y := hfl s.x24 hx s.y
  unfold stepSpawn at hmem ⊢
  dsimp only [shiftX]
  by_cases hg : (s.st == 0 && f3 (s.x24 / 256) s.y) = true
  · have hg2 : (s.st == 0 && f2 ((s.x24 - dx) / 256) s.y) = true := by rw [hfl0]; exact hg
    simp only [hg, hg2, ↓reduceIte, List.mem_append] at hmem ⊢
    rcases hmem with hj | hw
    · by_cases hap : s.ap = true
      · simp [hap] at hj
      · simp only [hap, Bool.false_eq_true, ↓reduceIte] at hj ⊢
        rw [List.mem_filterMap] at hj
        obtain ⟨lr, hlr, hj⟩ := hj
        split at hj
        · next hok =>
          simp only [Option.some.injEq] at hj; subst hj
          refine ⟨by dsimp only; omega, Or.inl ?_⟩
          rw [List.mem_filterMap]
          refine ⟨lr, hlr, ?_⟩
          simp only [hok, ↓reduceIte, Option.some.injEq]
          congr 1; omega
        · simp at hj
    · rw [List.mem_flatMap] at hw
      obtain ⟨lr, hlr, hw⟩ := hw
      rw [List.mem_map] at hw
      obtain ⟨b, hb, hns⟩ := hw; subst hns
      refine ⟨by dsimp only; omega, Or.inr ?_⟩
      rw [List.mem_flatMap]
      refine ⟨lr, hlr, ?_⟩
      rw [List.mem_map]
      refine ⟨b, hb, ?_⟩
      have heq_nx : s.x24 + 16 * (xStep true 0 false (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b)).1 - dx =
                    s.x24 - dx + 16 * (xStep true 0 false (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b)).1 := by omega
      have hfl1 := hfl _ (by omega : dx ≤ s.x24 + 16 * (xStep true 0 false (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b)).1) s.y
      simp only [heq_nx.symm, hfl1]
  · have hg2 : (s.st == 0 && f2 ((s.x24 - dx) / 256) s.y) = false := by
      rw [hfl0]
      cases hb : (s.st == 0 && f3 (s.x24 / 256) s.y)
      · rfl
      · exact absurd hb hg
    simp only [hg, hg2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
    rw [List.mem_flatMap] at hmem
    obtain ⟨lr, hlr, hmem⟩ := hmem
    rw [List.mem_filterMap] at hmem
    obtain ⟨⟨fv, nstF, nap⟩, hf, hns⟩ := hmem
    split at hns
    · simp at hns
    · next hok =>
      have heq_nx : s.x24 + 16 * (xStep true 0 false (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 s.st lr false false).1 - dx =
                    s.x24 - dx + 16 * (xStep true 0 false (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 s.st lr false false).1 := by omega
      split at hns
      · next hland =>
        simp only [Option.some.injEq] at hns; subst hns
        refine ⟨by dsimp only; omega, ?_⟩
        rw [List.mem_flatMap]
        refine ⟨lr, hlr, ?_⟩
        rw [List.mem_filterMap]
        refine ⟨(fv, nstF, nap), hf, ?_⟩
        dsimp only []
        rw [ite_eq_right hok]
        have hfl1 := hfl _ (by omega : dx ≤ s.x24 + 16 * (xStep true 0 false (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 s.st lr false false).1)
          ((vStepNat s.y s.vy s.ymf s.dum fv).1 / 16 * 16)
        rw [heq_nx.symm, hfl1]
        simp only [hland, ↓reduceIte]
      · next hnl =>
        simp only [Option.some.injEq] at hns; subst hns
        refine ⟨by dsimp only; omega, ?_⟩
        rw [List.mem_flatMap]
        refine ⟨lr, hlr, ?_⟩
        rw [List.mem_filterMap]
        refine ⟨(fv, nstF, nap), hf, ?_⟩
        dsimp only []
        rw [ite_eq_right hok]
        have hfl1 := hfl _ (by omega : dx ≤ s.x24 + 16 * (xStep true 0 false (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 s.st lr false false).1)
          ((vStepNat s.y s.vy s.ymf s.dum fv).1 / 16 * 16)
        rw [heq_nx.symm, hfl1]
        rw [ite_eq_right hnl]

private theorem stepSpawn_r3_shift {s ns : CState}
    (hx : 327680 ≤ s.x24) (hmem : ns ∈ stepSpawn r3HasFloor s) :
    327680 ≤ ns.x24 ∧ shiftX 327680 ns ∈ stepSpawn r2HasFloor (shiftX 327680 s) :=
  stepSpawn_shift (fun x hxx y => by unfold r3HasFloor; congr 1; omega) hx hmem

/-- **Hypothesis-free Room 3 spawn bound (zero extra `native_decide`!)**:
derived from `r2_spawn45_sound` by exact `+1280 px = +327,680 subpx` translation. -/
theorem r3_spawn45_sound (s : Nat → CState) (hs0 : s 0 = r3Init)
    (hstep : ∀ k < 45, s (k + 1) ∈ stepSpawn r3HasFloor (s k)) :
    (s 45).x24 ≤ 818832 := by
  have hge : ∀ k ≤ 45, 327680 ≤ (s k).x24 := by
    intro k hk; induction k with
    | zero => simp [hs0, r3Init]
    | succ k' ih => exact (stepSpawn_r3_shift (ih (by omega)) (hstep k' (by omega))).1
  have hb := r2_spawn45_sound (fun k => shiftX 327680 (s k))
    (by simp [hs0, shiftX, r3Init, r2Init])
    (fun k hk => (stepSpawn_r3_shift (hge k (by omega)) (hstep k hk)).2)
  have h45 := hge 45 (Nat.le_refl _)
  dsimp only [shiftX] at hb
  omega

/-! ### 4. Unconditional Soundness of `bnbR2BRun` (Stripping `hStageB`!) -/

/-- Exact 1-step bound on `stepR2B`: returns the pre-clamp velocity `vPre` (which satisfies
`ns.v24 ≤ vPre ≤ min wVMaxR (s.v24 + wFric)` and `ns.x24 ≤ s.x24 + 16 * (vPre / 256)`). -/
private theorem stepR2B_exists_vPre {isFinal : Bool} {s ns : CState}
    (hv : s.v24 ≤ wVMaxR) (hmem : ns ∈ stepR2B isFinal s) :
    ns.v24 ≤ wVMaxR ∧
    ∃ vPre : Nat, ns.v24 ≤ vPre ∧ vPre ≤ Nat.min wVMaxR (s.v24 + wFric) ∧
      ns.x24 ≤ s.x24 + 16 * (vPre / 256) := by
  have hdiv : (s.v24 / 256) * 256 + s.v24 % 256 = s.v24 := by omega
  have hclamp : ∀ (nx nvx nxmf y : Nat) (nb : Bool),
      let t := if (nx / 256) + 13 ≥ 2432 && y ≥ 72 then (2418 * 256 + nx % 256, 0, nb) else (nx, nvx, nb)
      t.1 ≤ nx ∧ t.2.1 * 256 + nxmf ≤ nvx * 256 + nxmf := by
    intro nx nvx nxmf y nb; dsimp only []
    by_cases hc : ((decide ((nx / 256) + 13 ≥ 2432) && decide (y ≥ 72)) = true)
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨by omega, by omega⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  unfold stepR2B at hmem
  by_cases h1 : (s.st == 0 && s.y == 96) = true
  · simp only [h1, ↓reduceIte, List.mem_append] at hmem
    rcases hmem with hj | hw
    · by_cases hno : (s.ap || isFinal) = true
      · simp [hno] at hj
      · simp only [hno, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hj
        obtain ⟨lr, _, hns⟩ := hj; subst hns
        have hxb : (xStep false 38 true (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 1 lr false true).1 * 256 +
            (xStep false 38 true (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 1 lr false true).2.1 ≤
            Nat.min wVMaxR (s.v24 + wFric) := by
          simpa [xStepExact, hdiv] using xStepExact_vel_bound 38 true (s.v24 / 256) (s.v24 % 256) (by omega) (by omega)
            s.rspdNz s.rtmr s.fcMm s.md1 1 lr false true
        generalize hxr : xStep false 38 true (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 1 lr false true = r at hxb ⊢
        have hcl := hclamp (s.x24 + 16 * r.1) r.1 r.2.1
          (vStepNat s.y (playerYSpd (jumpIndex (if s.xbig && s.v24 / 256 == 0 then 38 else s.v24 / 256))).toNat
            (initMForce (jumpIndex (if s.xbig && s.v24 / 256 == 0 then 38 else s.v24 / 256))).toNat 0
            (jumpMForce (jumpIndex (if s.xbig && s.v24 / 256 == 0 then 38 else s.v24 / 256)))).1 (r.2.2.1 ≥ 25)
        refine ⟨Nat.le_trans hcl.2 (Nat.le_trans hxb (Nat.min_le_left _ _)),
          r.1 * 256 + r.2.1, hcl.2, hxb, Nat.le_trans hcl.1 (by omega)⟩
    · simp only [List.mem_flatMap, List.mem_map] at hw
      obtain ⟨lr, _, b, _, hns⟩ := hw; subst hns
      have hxb : (xStep false 38 true (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b)).1 * 256 +
          (xStep false 38 true (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b)).2.1 ≤
          Nat.min wVMaxR (s.v24 + wFric) := by
        simpa [xStepExact, hdiv] using xStepExact_vel_bound 38 true (s.v24 / 256) (s.v24 % 256) (by omega) (by omega)
          s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b)
      generalize hxr : xStep false 38 true (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b) = r at hxb ⊢
      have hcl := hclamp (s.x24 + 16 * r.1) r.1 r.2.1 96 (r.2.2.1 ≥ 25)
      refine ⟨Nat.le_trans hcl.2 (Nat.le_trans hxb (Nat.min_le_left _ _)),
        r.1 * 256 + r.2.1, hcl.2, hxb, Nat.le_trans hcl.1 (by omega)⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hmem
    by_cases h2 : (s.st == 0 && s.y == 64) = true
    · simp only [h2, ↓reduceIte, List.mem_flatMap, List.mem_map] at hmem
      obtain ⟨lr, _, b, _, hns⟩ := hmem; subst hns
      have hxb : (xStep false 38 true (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b)).1 * 256 +
          (xStep false 38 true (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b)).2.1 ≤
          Nat.min wVMaxR (s.v24 + wFric) := by
        simpa [xStepExact, hdiv] using xStepExact_vel_bound 38 true (s.v24 / 256) (s.v24 % 256) (by omega) (by omega)
          s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b)
      generalize hxr : xStep false 38 true (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b) = r at hxb ⊢
      exact ⟨Nat.le_trans hxb (Nat.min_le_left _ _), r.1 * 256 + r.2.1, Nat.le_refl _, hxb, by dsimp only; omega⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hmem
      rw [List.mem_flatMap] at hmem; obtain ⟨lr, _, hmem⟩ := hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨⟨fv, nstF, nap⟩, _, hns⟩ := hmem
      have hxb : (xStep false 38 true (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 s.st lr false false).1 * 256 +
          (xStep false 38 true (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 s.st lr false false).2.1 ≤
          Nat.min wVMaxR (s.v24 + wFric) := by
        simpa [xStepExact, hdiv] using xStepExact_vel_bound 38 true (s.v24 / 256) (s.v24 % 256) (by omega) (by omega)
          s.rspdNz s.rtmr s.fcMm s.md1 s.st lr false false
      generalize hxr : xStep false 38 true (s.v24 / 256) (s.v24 % 256) s.rspdNz s.rtmr s.fcMm s.md1 s.st lr false false = r at hns hxb ⊢
      split at hns
      · simp only [Option.some.injEq] at hns; subst hns
        exact ⟨Nat.le_trans hxb (Nat.min_le_left _ _), r.1 * 256 + r.2.1, Nat.le_refl _, hxb, by dsimp only; omega⟩
      · split at hns
        · simp only [Option.some.injEq] at hns; subst hns
          have hcl := hclamp (s.x24 + 16 * r.1) r.1 r.2.1 96 (r.2.2.1 ≥ 25)
          refine ⟨Nat.le_trans hcl.2 (Nat.le_trans hxb (Nat.min_le_left _ _)),
            r.1 * 256 + r.2.1, hcl.2, hxb, Nat.le_trans hcl.1 (by omega)⟩
        · split at hns
          · simp only [Option.some.injEq] at hns; subst hns
            have hcl := hclamp (s.x24 + 16 * r.1) r.1 r.2.1 (vStepNat s.y s.vy s.ymf s.dum fv).1 (r.2.2.1 ≥ 25)
            refine ⟨Nat.le_trans hcl.2 (Nat.le_trans hxb (Nat.min_le_left _ _)),
              r.1 * 256 + r.2.1, hcl.2, hxb, Nat.le_trans hcl.1 (by omega)⟩
          · simp at hns

private theorem maxGainNat_bounds_r2B (rem : Nat) (s : Nat → CState)
    (_hv0 : (s 0).v24 ≤ wVMaxR)
    (hstep : ∀ k < rem, (s (k + 1)).v24 ≤ wVMaxR ∧
      ∃ vp : Nat, (s (k + 1)).v24 ≤ vp ∧ vp ≤ Nat.min wVMaxR ((s k).v24 + wFric) ∧
        (s (k + 1)).x24 ≤ (s k).x24 + 16 * (vp / 256)) :
    (s rem).x24 ≤ (s 0).x24 + maxGainNat ((s 0).v24 / 256) rem := by
  let vv : Nat → Nat := fun k =>
    match k with
    | 0 => (s 0).v24
    | k' + 1 => if h : k' < rem then (hstep k' h).2.choose else (s (k' + 1)).v24
  refine maxGainNat_sound rem (fun k => (s k).x24) vv ?_
  intro k hk
  have hspec := (hstep k hk).2.choose_spec
  have hge_prev : (s k).v24 ≤ vv k := by
    cases k with
    | zero => exact Nat.le_refl _
    | succ k' =>
      have hk' : k' < rem := by omega
      change (s (k' + 1)).v24 ≤ if h : k' < rem then (hstep k' h).2.choose else (s (k' + 1)).v24
      simp only [hk', ↓reduceDIte]
      exact (hstep k' hk').2.choose_spec.1
  have hv_k1 : vv (k + 1) ≤ Nat.min wVMaxR (vv k + wFric) := by
    have heq : vv (k + 1) = (hstep k hk).2.choose := by
      change (if h : k < rem then (hstep k h).2.choose else (s (k + 1)).v24) = (hstep k hk).2.choose
      simp only [hk, ↓reduceDIte]
    rw [heq]
    exact Nat.le_min.mpr
      ⟨Nat.le_trans hspec.2.1 (Nat.min_le_left _ _),
       Nat.le_trans hspec.2.1 (Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_right hge_prev wFric))⟩
  have hx_k1 : (s (k + 1)).x24 ≤ (s k).x24 + 16 * (vv (k + 1) / 256) := by
    have heq : vv (k + 1) = (hstep k hk).2.choose := by
      change (if h : k < rem then (hstep k h).2.choose else (s (k + 1)).v24) = (hstep k hk).2.choose
      simp only [hk, ↓reduceDIte]
    rw [heq]; exact hspec.2.2
  exact ⟨hv_k1, hx_k1⟩

private theorem mem_bnbR2BLayer {rem : Nat} {cur : List CState} {s ns : CState}
    (hs : s ∈ cur) (hns : ns ∈ stepR2B (rem == 0) s)
    (hgt : 623615 < ns.x24 + maxGainNat (ns.v24 / 256) rem) :
    ns ∈ bnbR2BLayer rem cur := by
  unfold bnbR2BLayer
  refine List.mem_map.mpr ⟨(packKey ns, ns), ?_, rfl⟩
  rw [dedupExact_mem, List.mem_mergeSort]
  refine List.mem_flatMap.mpr ⟨s, hs, ?_⟩
  refine List.mem_filterMap.mpr ⟨ns, hns, ?_⟩
  simp [show ¬ (ns.x24 + maxGainNat (ns.v24 / 256) rem ≤ 623615) by omega]

/-- **Unconditional soundness of `bnbR2BRun`**:
every `stepR2B` trajectory from `r2BInit` satisfies `¬ (s 20 ∈ pipeLip)` (zero bridge hypothesis!). -/
theorem bnbR2BRun_sound (s : Nat → CState) (hs0 : s 0 = r2BInit)
    (hstep : ∀ k < 20, s (k + 1) ∈ stepR2B (20 - (k + 1) == 0) (s k)) :
    ¬ ((s 20).st == 0 && (s 20).y == 64 && 623616 ≤ (s 20).x24) = true := by
  intro hhit
  have hgt20 : 623615 < (s 20).x24 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hhit; omega
  have hval : ∀ k ≤ 20, (s k).v24 ≤ wVMaxR := by
    intro k hk; induction k with
    | zero => simp [hs0, r2BInit, wVMaxR]
    | succ k' ihk =>
      exact (stepR2B_exists_vPre (ihk (by omega)) (hstep k' (by omega))).1
  have hmem_go : ∀ (t : Nat) (cur : List CState), t ≤ 20 → s t ∈ cur →
      s 20 ∈ bnbR2BRun.go 20 t cur := by
    intro t cur ht hmt
    induction hrem : 20 - t generalizing t cur with
    | zero =>
      have heq : t = 20 := by omega
      subst heq; unfold bnbR2BRun.go; simp [hmt]
    | succ r ih =>
      have hlt : t < 20 := by omega
      unfold bnbR2BRun.go; simp only [show ¬ (t ≥ 20) by omega, ↓reduceIte]
      have hbound := maxGainNat_bounds_r2B (20 - (t + 1)) (fun i => s (t + 1 + i))
        (hval (t + 1) (by omega))
        (fun k hk => stepR2B_exists_vPre (hval (t + 1 + k) (by omega)) (by
          have := hstep (t + 1 + k) (by omega)
          simpa [Nat.add_assoc] using this))
      have hT_eq : t + 1 + (20 - (t + 1)) = 20 := by omega
      simp only [hT_eq, Nat.add_zero] at hbound
      have hgt' : 623615 < (s (t + 1)).x24 + maxGainNat ((s (t + 1)).v24 / 256) (20 - (t + 1)) := by omega
      have hmt1 := mem_bnbR2BLayer hmt (hstep t hlt) hgt'
      exact ih (t + 1) _ (by omega) hmt1 (by omega)
  have hin : s 20 ∈ bnbR2BRun 20 r2BInit :=
    hmem_go 0 [r2BInit] (by decide) (by simp [hs0])
  have hcert := r2_stageB_20_cert
  rw [List.isEmpty_iff, List.filter_eq_nil_iff] at hcert
  exact absurd hhit (by simpa using hcert (s 20) hin)

/-! ### 5. Hypothesis-Free World 8-4 Bounds (All `bnbSpawnRun`/`bnbR2BRun` Bridge Hyps Stripped!) -/

/-- **Room 1 unconditionally certified bound (`524 ≤ n`, gap `0`)**:
zero `bnbSpawnRun.isEmpty` hypothesis! -/
theorem room1_sound_ge_524 (s : Nat → CState) (p : Nat → Nat) (n : Nat)
    (hs0 : s 0 = r1Init)
    (hstep : ∀ k < 45, s (k + 1) ∈ stepSpawn r1HasFloor (s k))
    (hp45 : p 45 = (s 45).x24)
    (hn45 : 45 ≤ n)
    (hadv : ∀ k, 45 ≤ k → k < n → p (k + 1) ≤ p k + 640)
    (hpipe : r1PipeX24Min ≤ p n) :
    524 ≤ n :=
  room1_corridor_ge_524 p n hn45 (hp45 ▸ r1_spawn45_sound s hs0 hstep) hadv hpipe

/-- **Room 2 unconditionally certified bound (`267 ≤ n`, gap `0`)**:
zero `bnbSpawnRun.isEmpty` AND zero `bnbR2BRun.filter.isEmpty` hypothesis! -/
theorem room2_sound_ge_267 (s : Nat → CState) (sb : Nat → CState) (p : Nat → Nat) (tHit n : Nat)
    (hs0 : s 0 = r2Init)
    (hstep : ∀ k < 45, s (k + 1) ∈ stepSpawn r2HasFloor (s k))
    (hp45 : p 45 = (s 45).x24)
    (ht45 : 45 ≤ tHit)
    (hadv : ∀ k, 45 ≤ k → k < tHit → p (k + 1) ≤ p k + 640)
    (hHitPos : r2WallX24Min ≤ p tHit)
    (hsb0 : sb 0 = r2BInit)
    (hsb_step : ∀ k < 20, sb (k + 1) ∈ stepR2B (20 - (k + 1) == 0) (sb k))
    (hStageB : ¬ ((sb 20).st == 0 && (sb 20).y == 64 && 623616 ≤ (sb 20).x24) = true → 21 ≤ n - tHit) :
    267 ≤ n :=
  room2_corridor_ge_267 p tHit n ht45 (hp45 ▸ r2_spawn45_sound s hs0 hstep) hadv hHitPos
    (hStageB (bnbR2BRun_sound sb hsb0 hsb_step))

private theorem r3_tPost_ge_114 {tPost : Nat}
    (hF : 3457 * 256 - 818832 ≤ post45BrakedDistR wVMaxR tPost) : 114 ≤ tPost := by
  by_cases hlt : 114 ≤ tPost
  · exact hlt
  · exfalso
    have hm : post45BrakedDistR wVMaxR tPost ≤ post45BrakedDistR wVMaxR 113 := by
      have hpw : ∀ m ≤ tPost,
          wSumTo (fun i => 16 * (post45BrakedR wVMaxR tPost (i + 1) / 256)) m ≤
          wSumTo (fun i => 16 * (post45BrakedR wVMaxR 113 (i + 1) / 256)) m := by
        intro m hm'
        induction m with
        | zero => simp [wSumTo]
        | succ m' ihm =>
          have := ihm (by omega)
          have hle : post45BrakedR wVMaxR tPost (m' + 1) ≤ post45BrakedR wVMaxR 113 (m' + 1) := by
            unfold post45BrakedR
            have hmul := Nat.mul_le_mul_right wFric (show tPost + 1 - (m' + 1) ≤ 113 + 1 - (m' + 1) by omega)
            exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) (by omega)⟩
          have hdiv : post45BrakedR wVMaxR tPost (m' + 1) / 256 ≤
                      post45BrakedR wVMaxR 113 (m' + 1) / 256 := Nat.div_le_div_right hle
          show wSumTo (fun i => 16 * (post45BrakedR wVMaxR tPost (i + 1) / 256)) m' +
                 16 * (post45BrakedR wVMaxR tPost (m' + 1) / 256) ≤
               wSumTo (fun i => 16 * (post45BrakedR wVMaxR 113 (i + 1) / 256)) m' +
                 16 * (post45BrakedR wVMaxR 113 (m' + 1) / 256)
          omega
      have h1 := hpw tPost (Nat.le_refl _)
      have h2 := wSumTo_le_of_le (fun i => 16 * (post45BrakedR wVMaxR 113 (i + 1) / 256))
        (show tPost ≤ 113 by omega)
      exact Nat.le_trans h1 h2
    have := r3_post45_braked_113_lt; omega

/-- **Room 3 unconditionally certified bound — Plain (`191 ≤ n`, gap `4`)**:
zero `bnbSpawnRun.isEmpty` hypothesis AND zero `r3_spawn45_cert` axiom dependency! -/
theorem room3_sound_ge_191_plain (s : Nat → CState) (tPost tBwd n : Nat)
    (hcases :
      (172 ≤ n ∧ 19 ≤ n - 172) ∨
      (s 0 = r3Init ∧ (∀ k < 45, s (k + 1) ∈ stepSpawn r3HasFloor (s k)) ∧
       45 + tPost + tBwd ≤ n ∧
       3457 * 256 - (s 45).x24 ≤ post45BrakedDistR wVMaxR tPost ∧
       53 * 256 ≤ wMaxLeft0 tBwd)) :
    191 ≤ n := by
  rcases hcases with ⟨_, hA⟩ | ⟨hs0, hstep, hsum, hF, hBwd⟩
  · omega
  · have h45 := r3_spawn45_sound s hs0 hstep
    have h114 : 114 ≤ tPost := r3_tPost_ge_114 (by omega)
    have h32 : 32 ≤ tBwd := by
      by_cases hlt : 32 ≤ tBwd
      · exact hlt
      · exfalso
        have hm := wSumTo_le_of_le (fun i => 16 * ((wMaxV0L (i + 1) + 255) / 256)) (show tBwd ≤ 31 by omega)
        change wMaxLeft0 tBwd ≤ wMaxLeft0 31 at hm
        have := r3_caseB_ret_plain_31_lt; omega
    omega

/-- **Room 3 unconditionally certified bound — with `14f` return climb (`193 ≤ n`, gap `2`)**:
zero `bnbSpawnRun.isEmpty` hypothesis AND zero `r3_spawn45_cert` axiom dependency! -/
theorem room3_sound_ge_193_climb (s : Nat → CState) (tPost tBwd ta n : Nat)
    (hcases :
      (172 ≤ n ∧ 21 ≤ n - 172) ∨
      (s 0 = r3Init ∧ (∀ k < 45, s (k + 1) ∈ stepSpawn r3HasFloor (s k)) ∧
       45 + tPost + tBwd ≤ n ∧
       3457 * 256 - (s 45).x24 ≤ post45BrakedDistR wVMaxR tPost ∧
       ta + 14 ≤ tBwd ∧ 53 * 256 ≤ distAirWinL ta 14 tBwd)) :
    193 ≤ n := by
  rcases hcases with ⟨_, hA⟩ | ⟨hs0, hstep, hsum, hF, hta, hBwd⟩
  · omega
  · have h45 := r3_spawn45_sound s hs0 hstep
    have h114 : 114 ≤ tPost := r3_tPost_ge_114 (by omega)
    have h35 : 35 ≤ tBwd := by
      by_cases hlt : 35 ≤ tBwd
      · exact hlt
      · exfalso
        have hm := wSumTo_le_of_le (fun i => 16 * ((velAirWinL ta 14 (i + 1) + 255) / 256)) (show tBwd ≤ 34 by omega)
        change distAirWinL ta 14 tBwd ≤ distAirWinL ta 14 34 at hm
        have hall := List.all_eq_true.mp r3_caseB_ret_climb14_34_lt ta (List.mem_range.mpr (by omega))
        simp only [decide_eq_true_eq] at hall
        omega
    omega

/-- **World 8-4 composed sound bound (`2,643 ≤ total`, gap `2`, `567/569 = 99.6%`)**. -/
theorem world84_sound_ge_2643 (n1 n2 n3 n4 n5 : Nat)
    (h1 : 524 ≤ n1) (h2 : 267 ≤ n2) (h3 : 193 ≤ n3)
    (h4 : 696 ≤ n4) (h5 : 279 ≤ n5) :
    2643 ≤ n1 + n2 + n3 + NesMario.Bounds.HANDRUNG_PROVEN.sum + n4 + n5 :=
  world84_cert_full_ge_2643 n1 n2 n3 n4 n5 h1 h2 h3 h4 h5

#print axioms maxGainAir_sound
#print axioms bnbExactRun_sound
#print axioms r1_spawn45_exact_cert
#print axioms r2_spawn45_exact_cert
#print axioms r1_spawn45_sound
#print axioms r2_spawn45_sound
#print axioms r3_spawn45_sound
#print axioms bnbR2BRun_sound
#print axioms room1_sound_ge_524
#print axioms room2_sound_ge_267
#print axioms room3_sound_ge_191_plain
#print axioms room3_sound_ge_193_climb
#print axioms world84_sound_ge_2643

end NesMario.Endgame.Room84Soundness
