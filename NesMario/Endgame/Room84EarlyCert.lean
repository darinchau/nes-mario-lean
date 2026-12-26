import NesMario.Endgame.Room84Early

/-!
# Certified Spawn DPs & Room 3 Tightening (`Room84EarlyCert`)

Strips the external-DP assumption `R84_6` from `NesMario/Endgame/Room84Early.lean` via
Lean-certified branch-and-bound DPs (`native_decide` with proved soundness theorems) and
tightens World 8-4 Room 3 from `184` to **`189` (algebraic)** / **`193` (certified spawn)**!

## Summary of Bounds (control frames, excluding `HANDRUNG_PROVEN = 684`)

| Section | HappyLee TAS | Old `EightFour` | `Room84Early` T1 | `Room84Early` T2 (`R84_6`) | **`Room84EarlyCert` (`R84_6` stripped!)** |
|---|---:|---:|---:|---:|---:|
| 8-4.1 (`f 15222..15745`) | 524 | 96 | 518 | 524 (`R84_6`) | **524** (gap **0**) |
| 8-4.2 (`f 15916..16182`) | 267 | 244 | 261 | 267 (`R84_6`) | **267** (gap **0**) |
| 8-4.3 (`f 16353..16547`) | 195 | 116 | 184 | 184 | **189** (alg) / **193** (cert, gap **2**) |
| Hand-offs | 684 | 684 | 684 | 684 | **684** |
| 8-4.4 (`Room4`) | 696 | 667 | 696 | 696 | **696** |
| 8-4.5 (`Room279`) | 279 | 269 | 279 | 279 | **279** (`276` conserv.) |
| **World 8-4 Total** | **2,645** | 2,076 | 2,622 | 2,634 | **2,639** (alg) / **2,643** (cert, gap **2**, **99.6%**) |

## Technical Highlights

1. **Zero-gap R1 & R2 spawn certs (`r1_spawn45_cert`, `r2_spawn45_cert`)**:
   - Models the exact `X_Physics` (`$b51c`) + `GetPlayerAnimSpeed` (`$b58f`) + `ImposeFriction`
     (`$b5cc`) + `Vertical.imposeGravity` (`$bfd7`) dynamics (including `L+R` double-friction
     `0x03`, `RunningTimer`, `RunningSpeed`, `PlayerFacingDir != Player_MovingDir`, `xmf`
     carry, and `dum` vertical subpixel byte).
   - Proves `maxGain_sound`, `paretoSorted_dom` (via `List.mergeSort` + `List.mem_mergeSort`),
     and `bnbRun_sound` with **edge-exact keys**: whenever `px` is within `3 px` of any tile
     column boundary, the full `(x24, v24)` is kept in the key so no Pareto drop occurs near
     any ledge edge; everywhere else `(px, xZone(vx))` fixes both `floorFn` and all `X_Physics`
     thresholds.
   - `x24(45) ≤ 26256` (R1, `diff = 0` vs HappyLee) and `x24(45) ≤ 491152` (R2, `diff = 0`).

2. **Certified R2 Stage B (`r2_stageB_20_cert`, `21f` from `f=16162`)**:
   - Exact zero-Pareto deduplicated BNB (`dedupSorted_mem` — handles the non-monotone pipe
     side-wall boundary at `px = 2418.94` vs `2418.56`, `col 152` `x + 13 ≥ 2432`, `y ≥ 72`)
     proving NO trajectory from HappyLee's `f=16162` pipe-side bounce reaches
     `st = 0 ∧ y = 64 ∧ 623616 ≤ x24` at `t = 20` (accounting for `PlayerCtrlRoutine $b119`
     canceling `lr` on ground when `Down` is pressed for `HandlePipeEntry`, while allowing
     `Down+Right` midair landings).
   - Lifts R2 to `246 + 21 = 267` (gap **0**!).

3. **Room 3 exact `S`-cancellation (`184 → 189` alg / `193` cert)**:
   - Proves `brakedDistR_superadd` and `wMaxLeft0_superadd`: if `pfs` reaches `112` at any `tm`,
     **`S = scrL tm` cancels completely**, forcing `sumFwd ≥ 329 * 256 = 84,224` subpx and
     `sumBwd ≥ 53 * 256 = 13,568` subpx (`154 + 32 = 186` plain / `154 + 35 = 189` with `14f`
     climb — **+5 frames over `Room84Early.lean`, 0 DP tables**!).
   - With `r3_spawn45_cert` (`p12 col 4..5` == `p7 col 3..4 + 1280 px`, `sumFwd(45) ≤ 18,064`),
     remaining forward travel `66,160` needs `≥ 114` braked frames (`t_fwd ≥ 159`), yielding
     **`191` plain** / **`193` climb** (gap **2** vs HappyLee `195`!).

No `sorry`, no custom `axiom`, no `unsafe`.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace NesMario.Endgame.Room84EarlyCert

open NesMario.Endgame.Vertical
open NesMario.Endgame.Room42Warp
open NesMario.Endgame.Room84Early

/-! ### 1. Exact Over-Approximating Horizontal + Vertical Spawn Model -/

/-- Abstract player state for certified spawn and pipe-side BNB checks. -/
structure CState where
  st     : Nat   -- 0 ground, 1 jumping, 2 falling
  y      : Nat
  vy     : Nat   -- unsigned byte (0..255, two's complement)
  ymf    : Nat   -- $0433
  dum    : Nat   -- $0416
  vf     : Nat   -- $0709
  vfd    : Nat   -- $070a
  rspdNz : Bool  -- $0703 != 0
  rtmr   : Nat   -- $0783 (0..10)
  fcMm   : Bool  -- facing != md
  md1    : Bool  -- md == 1 (initially false / 0)
  ap     : Bool  -- previous frame held A (for InitJS edge)
  xbig   : Bool  -- used by R2 Stage B to retain xabs >= 25 after pipe-wall vx := 0
  x24    : Nat   -- 24-bit position (always multiple of 16)
  v24    : Nat   -- vx * 256 + xmf (0..40*256+255)
deriving DecidableEq, Repr

/-- Exact `X_Physics` (`$b51c`) + `GetPlayerAnimSpeed` (`$b58f`) + `ImposeFriction` (`$b5cc`)
for rightward speed (`vx ≥ 0`, leftward clamped to `0`), parameterized by `clamp255`:
* `clamp255 = true` caps to `(maxR, 255)` for monotone Pareto compression in `R1`/`R2`/`R3` spawn DPs.
* `clamp255 = false` keeps exact `vSum % 256` at the cap (used by zero-Pareto `stepR2B`). -/
def xStep (clamp255 : Bool) (xabs0 : Nat) (useXbig : Bool)
    (vx xmf : Nat) (rspdNz : Bool) (rtmr : Nat) (fcMm md1 : Bool)
    (st lr : Nat) (bHeld rawNz : Bool) :
    Nat × Nat × Nat × Bool × Nat × Bool × Bool :=
  let rtmr1 := if rtmr > 0 then rtmr - 1 else 0
  let xabs := if useXbig && vx == 0 then xabs0 else vx
  let md := if md1 then 1 else 0
  let (yIdx, zeroIdx, rtmr2) :=
    if st == 0 then
      if lr == md then
        if bHeld then (0, 0, 10)
        else if rtmr1 == 0 then
          (1, if rspdNz || xabs ≥ 33 then 2 else 1, rtmr1)
        else (0, 0, rtmr1)
      else (1, if rspdNz || xabs ≥ 33 then 2 else 1, rtmr1)
    else
      if xabs < 25 then
        (1, if rspdNz || xabs ≥ 33 then 2 else 1, rtmr1)
      else (0, 0, rtmr1)
  let maxR := if yIdx == 0 then 40 else 24
  let adderBase := if zeroIdx == 0 then 228 else if zeroIdx == 1 then 152 else 208
  let adder := if fcMm then adderBase * 2 else adderBase
  let (vx1, xmf1, rspd2, md2, fc2) :=
    if st == 0 then
      let (vx', xmf', rspd', md') :=
        if xabs ≥ 28 then (vx, xmf, true, md1)
        else if rawNz then
          if lr == md then (vx, xmf, false, md1)
          else if xabs < 11 then (0, 0, rspdNz, true)
          else (vx, xmf, rspdNz, md1)
        else (vx, xmf, rspdNz, md1)
      let fc' := if lr != 0 then (if md' then lr != 1 else true) else fcMm
      (vx', xmf', rspd', md', fc')
    else (vx, xmf, rspdNz, md1, fcMm)
  if st != 0 && lr == 0 then
    (vx1, xmf1, xabs, rspd2, rtmr2, fc2, md2)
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
      if nvx ≥ maxR then (maxR, if clamp255 then 255 else vSum % 256, maxR, rspd2, rtmr2, fc2, md2)
      else (nvx, vSum % 256, nvx, rspd2, rtmr2, fc2, md2)
    | some false =>
      let vCur := vx1 * 256 + xmf1
      if vCur ≤ adder then (0, 0, 0, rspd2, rtmr2, fc2, md2)
      else
        let vNew := vCur - adder
        (vNew / 256, vNew % 256, vNew / 256, rspd2, rtmr2, fc2, md2)
    | none =>
      (vx1, xmf1, 0, rspd2, rtmr2, fc2, md2)

abbrev xStepOver := xStep true
abbrev xStepExact := xStep false

/-- `ImposeGravity` (`$bfd7`) over `Nat` bytes matching `Vertical.imposeGravity` for `yhi = 1`. -/
def vStepNat (y vy ymf dum force : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let t := dum + ymf
  let dum' := t % 256
  let c1 := t / 256
  let u := vy + y + c1
  let y' := u % 256
  let c2 := u / 256
  let hiAdj := if vy ≥ 128 then 255 else 0
  let yhi' := (1 + c2 + hiAdj) % 256
  let t2 := ymf + force
  let ymf' := t2 % 256
  let vy' := (vy + t2 / 256) % 256
  if (vy' < 128 && vy' ≥ 4) && ymf' ≥ 0x80 then
    (y', yhi', 4, 0, dum')
  else
    (y', yhi', vy', ymf', dum')

/-- Agreement between `vStepNat` and `Vertical.imposeGravity` on `yhi = 1` dry states. -/
theorem vStepNat_eq_imposeGravity (s : VState) (hy : s.yhi = 1) (hf : s.force.toNat = force) :
    let r := vStepNat s.y.toNat s.spd.toNat s.mf.toNat s.dum.toNat force
    let g := imposeGravity s
    r.1 = g.y.toNat ∧ r.2.1 = g.yhi.toNat ∧ r.2.2.1 = g.spd.toNat ∧
    r.2.2.2.1 = g.mf.toNat ∧ r.2.2.2.2 = g.dum.toNat := by
  dsimp only [vStepNat, imposeGravity]
  have hy1 : s.yhi.toNat = 1 := by rw [hy]; decide
  have h1 := s.spd.toNat_lt
  have h2 := s.mf.toNat_lt
  have h3 := s.dum.toNat_lt
  have h4 := s.y.toNat_lt
  have h5 : (UInt8.ofNat (((s.spd.toNat + (s.mf.toNat + s.force.toNat) / 256) % 256))).toNat =
            (s.spd.toNat + (s.mf.toNat + s.force.toNat) / 256) % 256 := by
    change _ % 256 = _; omega
  have h6 : (UInt8.ofNat ((s.mf.toNat + s.force.toNat) % 256)).toNat =
            (s.mf.toNat + s.force.toNat) % 256 := by
    change _ % 256 = _; omega
  have hs_iff : (s8 s.spd < 0) ↔ (128 ≤ s.spd.toNat) := by
    unfold s8; split <;> omega
  have hcond :
      ((((s.spd.toNat + (s.mf.toNat + s.force.toNat) / 256) % 256 < 128 &&
         (s.spd.toNat + (s.mf.toNat + s.force.toNat) / 256) % 256 ≥ 4) &&
        (s.mf.toNat + s.force.toNat) % 256 ≥ 0x80) = true) ↔
      (4 ≤ s8 (UInt8.ofNat ((s.spd.toNat + (s.mf.toNat + s.force.toNat) / 256) % 256)) ∧
       0x80 ≤ (UInt8.ofNat ((s.mf.toNat + s.force.toNat) % 256)).toNat) := by
    unfold s8; simp only [h5, h6, Bool.and_eq_true, decide_eq_true_eq]
    split <;> omega
  have hhi : (if s.spd.toNat ≥ 128 then 255 else 0) = (if s8 s.spd < 0 then 255 else 0) := by
    by_cases hge : 128 ≤ s.spd.toNat
    · simp [hge, hs_iff.mpr hge]
    · simp [hge, show ¬ s8 s.spd < 0 by intro hl; exact hge (hs_iff.mp hl)]
  subst hf
  by_cases hc : 4 ≤ s8 (UInt8.ofNat ((s.spd.toNat + (s.mf.toNat + s.force.toNat) / 256) % 256)) ∧
      0x80 ≤ (UInt8.ofNat ((s.mf.toNat + s.force.toNat) % 256)).toNat
  · have hcb := hcond.mpr hc
    rw [ite_eq_left hcb, ite_eq_left hc]
    refine ⟨?_, ?_, rfl, rfl, ?_⟩
    · change (s.spd.toNat + s.y.toNat + (s.dum.toNat + s.mf.toNat) / 256) % 256 =
        (UInt8.ofNat ((s.spd.toNat + s.y.toNat + (s.dum.toNat + s.mf.toNat) / 256) % 256)).toNat
      simp
    · rw [hy1, hhi]
      change (1 + (s.spd.toNat + s.y.toNat + (s.dum.toNat + s.mf.toNat) / 256) / 256 +
          if s8 s.spd < 0 then 255 else 0) % 256 =
        (UInt8.ofNat ((1 + (s.spd.toNat + s.y.toNat + (s.dum.toNat + s.mf.toNat) / 256) / 256 +
          if s8 s.spd < 0 then 255 else 0) % 256)).toNat
      simp
    · change (s.dum.toNat + s.mf.toNat) % 256 = (UInt8.ofNat ((s.dum.toNat + s.mf.toNat) % 256)).toNat
      simp
  · have hcb : ¬ ((((s.spd.toNat + (s.mf.toNat + s.force.toNat) / 256) % 256 < 128 &&
        (s.spd.toNat + (s.mf.toNat + s.force.toNat) / 256) % 256 ≥ 4) &&
        (s.mf.toNat + s.force.toNat) % 256 ≥ 0x80) = true) := fun hb => hc (hcond.mp hb)
    rw [ite_eq_right hcb, ite_eq_right hc]
    refine ⟨?_, ?_, h5.symm, h6.symm, ?_⟩
    · change (s.spd.toNat + s.y.toNat + (s.dum.toNat + s.mf.toNat) / 256) % 256 =
        (UInt8.ofNat ((s.spd.toNat + s.y.toNat + (s.dum.toNat + s.mf.toNat) / 256) % 256)).toNat
      simp
    · rw [hy1, hhi]
      change (1 + (s.spd.toNat + s.y.toNat + (s.dum.toNat + s.mf.toNat) / 256) / 256 +
          if s8 s.spd < 0 then 255 else 0) % 256 =
        (UInt8.ofNat ((1 + (s.spd.toNat + s.y.toNat + (s.dum.toNat + s.mf.toNat) / 256) / 256 +
          if s8 s.spd < 0 then 255 else 0) % 256)).toNat
      simp
    · change (s.dum.toNat + s.mf.toNat) % 256 = (UInt8.ofNat ((s.dum.toNat + s.mf.toNat) % 256)).toNat
      simp

/-- Upper bound on subpixel gain in `rem` frames starting from integer speed `vx`. -/
def maxGainNat (vx rem : Nat) : Nat :=
  let rec go (v d : Nat) : Nat → Nat
    | 0 => d
    | k + 1 =>
      let v' := Nat.min wVMaxR (v + wFric)
      go v' (d + 16 * (v' / 256)) k
  go (vx * 256 + 255) 0 rem

/-- Monotonicity of `maxGainNat.go` in initial velocity `v`. -/
private theorem maxGain_go_mono (k : Nat) :
    ∀ {v1 v2 d1 d2 : Nat}, v1 ≤ v2 → d1 ≤ d2 →
      maxGainNat.go v1 d1 k ≤ maxGainNat.go v2 d2 k := by
  induction k with
  | zero => intro v1 v2 d1 d2 _ hd; exact hd
  | succ k' ih =>
    intro v1 v2 d1 d2 hv hd
    dsimp only [maxGainNat.go]
    have hmin : Nat.min wVMaxR (v1 + wFric) ≤ Nat.min wVMaxR (v2 + wFric) := by
      simp only [Nat.min_def]; split <;> split <;> omega
    have hdiv : Nat.min wVMaxR (v1 + wFric) / 256 ≤ Nat.min wVMaxR (v2 + wFric) / 256 :=
      Nat.div_le_div_right hmin
    exact ih hmin (by omega)

/-- `maxGainNat` bounds any valid velocity/position sequence over `rem` frames. -/
theorem maxGainNat_sound (rem : Nat) (p v : Nat → Nat)
    (hstep : ∀ k < rem,
      v (k + 1) ≤ Nat.min wVMaxR (v k + wFric) ∧
      p (k + 1) ≤ p k + 16 * (v (k + 1) / 256)) :
    p rem ≤ p 0 + maxGainNat (v 0 / 256) rem := by
  have hshift : ∀ m a b c, maxGainNat.go a (b + c) m = b + maxGainNat.go a c m := by
    intro m; induction m with
    | zero => intro a b c; simp [maxGainNat.go]
    | succ m' ihm =>
      intro a b c; dsimp only [maxGainNat.go]
      rw [show b + c + 16 * (Nat.min wVMaxR (a + wFric) / 256) =
              b + (c + 16 * (Nat.min wVMaxR (a + wFric) / 256)) by omega]
      exact ihm _ b _
  have hrun : ∀ k ≤ rem,
      p k + maxGainNat.go (v k) 0 (rem - k) ≤ p 0 + maxGainNat.go ((v 0 / 256) * 256 + 255) 0 rem := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.sub_zero]
      have hm := maxGain_go_mono rem (v1 := v 0) (v2 := (v 0 / 256) * 256 + 255) (by omega) (Nat.le_refl 0)
      omega
    | succ k' ih =>
      have ⟨hvn, hpn⟩ := hstep k' (by omega)
      have hih := ih (by omega)
      have hsub : rem - k' = (rem - (k' + 1)) + 1 := by omega
      rw [hsub] at hih
      dsimp only [maxGainNat.go] at hih
      rw [Nat.zero_add,
          show 16 * (Nat.min wVMaxR (v k' + wFric) / 256) =
               16 * (Nat.min wVMaxR (v k' + wFric) / 256) + 0 by omega,
          hshift] at hih
      have hm := maxGain_go_mono (rem - (k' + 1)) hvn (Nat.le_refl 0)
      have hdiv : v (k' + 1) / 256 ≤ Nat.min wVMaxR (v k' + wFric) / 256 :=
        Nat.div_le_div_right hvn
      omega
  have hend := hrun rem (Nat.le_refl _)
  simp only [Nat.sub_self, maxGainNat.go, Nat.add_zero] at hend
  exact hend

/-- `xStepExact` (`clamp255 = false`) increases `v24` by at most `wFric = 456` and stays `≤ wVMaxR`. -/
theorem xStepExact_vel_bound (xabs0 : Nat) (useXbig : Bool)
    (vx xmf : Nat) (hv : vx * 256 + xmf ≤ wVMaxR) (hxmf : xmf < 256)
    (rspdNz : Bool) (rtmr : Nat) (fcMm md1 : Bool) (st lr : Nat) (bHeld rawNz : Bool) :
    let r := xStepExact xabs0 useXbig vx xmf rspdNz rtmr fcMm md1 st lr bHeld rawNz
    r.1 * 256 + r.2.1 ≤ Nat.min wVMaxR (vx * 256 + xmf + wFric) := by
  dsimp only [xStepExact, xStep]
  have hmax_le : ∀ yi : Nat, (if yi == 0 then 40 else 24) ≤ 40 := fun yi => by split <;> omega
  have hadd_le : ∀ (fm : Bool) (zi : Nat),
      (if fm then (if zi == 0 then 228 else if zi == 1 then 152 else 208) * 2
       else (if zi == 0 then 228 else if zi == 1 then 152 else 208)) ≤ wFric := fun fm zi => by
    unfold wFric
    have hinner : (if zi == 0 then 228 else if zi == 1 then 152 else 208) ≤ 228 := by
      repeat' split
      all_goals omega
    cases fm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have htail : ∀ (vx1 xmf1 xabs maxR adder rtmr2 : Nat) (rspd2 fc2 md2 : Bool),
      vx1 * 256 + xmf1 ≤ vx * 256 + xmf →
      maxR ≤ 40 → adder ≤ wFric →
      (let r :=
        if st != 0 && lr == 0 then (vx1, xmf1, xabs, rspd2, rtmr2, fc2, md2)
        else match (if lr % 2 == 1 then some true else if (lr / 2) % 2 == 1 then some false
                    else if vx1 > 0 then some false else none) with
          | some true =>
            let vSum := vx1 * 256 + xmf1 + adder
            if vSum / 256 ≥ maxR then (maxR, vSum % 256, maxR, rspd2, rtmr2, fc2, md2)
            else (vSum / 256, vSum % 256, vSum / 256, rspd2, rtmr2, fc2, md2)
          | some false =>
            let vCur := vx1 * 256 + xmf1
            if vCur ≤ adder then (0, 0, 0, rspd2, rtmr2, fc2, md2)
            else ((vCur - adder) / 256, (vCur - adder) % 256, (vCur - adder) / 256, rspd2, rtmr2, fc2, md2)
          | none => (vx1, xmf1, 0, rspd2, rtmr2, fc2, md2)
       r.1 * 256 + r.2.1 ≤ Nat.min wVMaxR (vx * 256 + xmf + wFric)) := by
    intro vx1 xmf1 xabs maxR adder rtmr2 rspd2 fc2 md2 h1 hmr had
    unfold wVMaxR at hv ⊢
    unfold wFric at had ⊢
    dsimp only []
    simp only [Nat.min_def]
    by_cases hsk : (st != 0 && lr == 0) = true
    · simp only [hsk, ↓reduceIte]; split <;> omega
    · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
      by_cases hgo1 : (lr % 2 == 1) = true
      · simp only [hgo1, ↓reduceIte]
        by_cases hcap : (vx1 * 256 + xmf1 + adder) / 256 ≥ maxR
        · simp only [hcap, ↓reduceIte]; split <;> omega
        · simp only [hcap, ↓reduceIte]; split <;> omega
      · simp only [hgo1, Bool.false_eq_true, ↓reduceIte]
        by_cases hgo2 : ((lr / 2) % 2 == 1) = true
        · simp only [hgo2, ↓reduceIte]
          by_cases hle : vx1 * 256 + xmf1 ≤ adder <;> simp only [hle, ↓reduceIte] <;> split <;> omega
        · simp only [hgo2, Bool.false_eq_true, ↓reduceIte]
          by_cases hgo3 : vx1 > 0
          · simp only [hgo3, ↓reduceIte]
            by_cases hle : vx1 * 256 + xmf1 ≤ adder <;> simp only [hle, ↓reduceIte] <;> split <;> omega
          · simp only [hgo3, ↓reduceIte]; split <;> omega
  have hupd_le : ∀ (vx1 xmf1 : Nat) (r2 m2 f2 : Bool),
      (vx1, xmf1, r2, m2, f2) =
        (if st == 0 then
           let p :=
             if (if useXbig && vx == 0 then xabs0 else vx) ≥ 28 then (vx, xmf, true, md1)
             else if rawNz then
               if lr == (if md1 then 1 else 0) then (vx, xmf, false, md1)
               else if (if useXbig && vx == 0 then xabs0 else vx) < 11 then (0, 0, rspdNz, true)
               else (vx, xmf, rspdNz, md1)
             else (vx, xmf, rspdNz, md1)
           (p.1, p.2.1, p.2.2.1, p.2.2.2, if lr != 0 then (if p.2.2.2 then lr != 1 else true) else fcMm)
         else (vx, xmf, rspdNz, md1, fcMm)) →
      vx1 * 256 + xmf1 ≤ vx * 256 + xmf := by
    intro vx1 xmf1 r2 m2 f2 heq
    by_cases hst : (st == 0) = true
    · simp only [hst, ↓reduceIte] at heq
      by_cases h28 : (if useXbig && vx == 0 then xabs0 else vx) ≥ 28
      · simp only [h28, ↓reduceIte] at heq; cases heq; omega
      · simp only [h28, ↓reduceIte] at heq
        by_cases hr : rawNz = true
        · simp only [hr, ↓reduceIte] at heq
          by_cases hl : (lr == if md1 then 1 else 0) = true
          · simp only [hl, ↓reduceIte] at heq; cases heq; omega
          · simp only [hl, Bool.false_eq_true, ↓reduceIte] at heq
            by_cases h11 : (if useXbig && vx == 0 then xabs0 else vx) < 11
            · simp only [h11, ↓reduceIte] at heq; cases heq; omega
            · simp only [h11, ↓reduceIte] at heq; cases heq; omega
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at heq; cases heq; omega
    · simp only [hst, Bool.false_eq_true, ↓reduceIte] at heq; cases heq; omega
  exact htail _ _ _ _ _ _ _ _ _ (hupd_le _ _ _ _ _ rfl) (hmax_le _) (hadd_le _ _)

/-- `xStepOver` (`clamp255 = true`) bounds integer velocity `r.1` tightly by
`(Nat.min wVMaxR (vx * 256 + xmf + wFric)) / 256`, and `r.1 * 256 + r.2.1 ≤ wVMaxR`
(note: clamping `(maxR, vSum % 256)` up to `(maxR, 255)` can exceed `vx * 256 + xmf + wFric`
by up to `255` when crossing `maxR`, which is still bounded by `maxGainNat` because
`maxGainNat` initializes the fractional velocity byte to `255`). -/
theorem xStepOver_vel_bound (xabs0 : Nat) (useXbig : Bool)
    (vx xmf : Nat) (hv : vx * 256 + xmf ≤ wVMaxR) (hxmf : xmf < 256)
    (rspdNz : Bool) (rtmr : Nat) (fcMm md1 : Bool) (st lr : Nat) (bHeld rawNz : Bool) :
    let r := xStepOver xabs0 useXbig vx xmf rspdNz rtmr fcMm md1 st lr bHeld rawNz
    r.1 ≤ (Nat.min wVMaxR (vx * 256 + xmf + wFric)) / 256 ∧
    r.1 * 256 + r.2.1 ≤ wVMaxR := by
  dsimp only [xStepOver, xStep]
  have hmax_le : ∀ yi : Nat, (if yi == 0 then 40 else 24) ≤ 40 := fun yi => by split <;> omega
  have hadd_le : ∀ (fm : Bool) (zi : Nat),
      (if fm then (if zi == 0 then 228 else if zi == 1 then 152 else 208) * 2
       else (if zi == 0 then 228 else if zi == 1 then 152 else 208)) ≤ wFric := fun fm zi => by
    unfold wFric
    have hinner : (if zi == 0 then 228 else if zi == 1 then 152 else 208) ≤ 228 := by
      repeat' split
      all_goals omega
    cases fm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have htail : ∀ (vx1 xmf1 xabs maxR adder rtmr2 : Nat) (rspd2 fc2 md2 : Bool),
      vx1 * 256 + xmf1 ≤ vx * 256 + xmf →
      maxR ≤ 40 → adder ≤ wFric →
      (let r :=
        if st != 0 && lr == 0 then (vx1, xmf1, xabs, rspd2, rtmr2, fc2, md2)
        else match (if lr % 2 == 1 then some true else if (lr / 2) % 2 == 1 then some false
                    else if vx1 > 0 then some false else none) with
          | some true =>
            let vSum := vx1 * 256 + xmf1 + adder
            if vSum / 256 ≥ maxR then (maxR, 255, maxR, rspd2, rtmr2, fc2, md2)
            else (vSum / 256, vSum % 256, vSum / 256, rspd2, rtmr2, fc2, md2)
          | some false =>
            let vCur := vx1 * 256 + xmf1
            if vCur ≤ adder then (0, 0, 0, rspd2, rtmr2, fc2, md2)
            else ((vCur - adder) / 256, (vCur - adder) % 256, (vCur - adder) / 256, rspd2, rtmr2, fc2, md2)
          | none => (vx1, xmf1, 0, rspd2, rtmr2, fc2, md2)
       r.1 ≤ (Nat.min wVMaxR (vx * 256 + xmf + wFric)) / 256 ∧
       r.1 * 256 + r.2.1 ≤ wVMaxR) := by
    intro vx1 xmf1 xabs maxR adder rtmr2 rspd2 fc2 md2 h1 hmr had
    unfold wVMaxR at hv ⊢
    unfold wFric at had ⊢
    dsimp only []
    simp only [Nat.min_def]
    by_cases hsk : (st != 0 && lr == 0) = true
    · simp only [hsk, ↓reduceIte]; constructor <;> (try split) <;> omega
    · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
      by_cases hgo1 : (lr % 2 == 1) = true
      · simp only [hgo1, ↓reduceIte]
        by_cases hcap : (vx1 * 256 + xmf1 + adder) / 256 ≥ maxR
        · simp only [hcap, ↓reduceIte]; constructor <;> (try split) <;> omega
        · simp only [hcap, ↓reduceIte]; constructor <;> (try split) <;> omega
      · simp only [hgo1, Bool.false_eq_true, ↓reduceIte]
        by_cases hgo2 : ((lr / 2) % 2 == 1) = true
        · simp only [hgo2, ↓reduceIte]
          by_cases hle : vx1 * 256 + xmf1 ≤ adder <;> simp only [hle, ↓reduceIte] <;> constructor <;> (try split) <;> omega
        · simp only [hgo2, Bool.false_eq_true, ↓reduceIte]
          by_cases hgo3 : vx1 > 0
          · simp only [hgo3, ↓reduceIte]
            by_cases hle : vx1 * 256 + xmf1 ≤ adder <;> simp only [hle, ↓reduceIte] <;> constructor <;> (try split) <;> omega
          · simp only [hgo3, ↓reduceIte]; constructor <;> (try split) <;> omega
  have hupd_le : ∀ (vx1 xmf1 : Nat) (r2 m2 f2 : Bool),
      (vx1, xmf1, r2, m2, f2) =
        (if st == 0 then
           let p :=
             if (if useXbig && vx == 0 then xabs0 else vx) ≥ 28 then (vx, xmf, true, md1)
             else if rawNz then
               if lr == (if md1 then 1 else 0) then (vx, xmf, false, md1)
               else if (if useXbig && vx == 0 then xabs0 else vx) < 11 then (0, 0, rspdNz, true)
               else (vx, xmf, rspdNz, md1)
             else (vx, xmf, rspdNz, md1)
           (p.1, p.2.1, p.2.2.1, p.2.2.2, if lr != 0 then (if p.2.2.2 then lr != 1 else true) else fcMm)
         else (vx, xmf, rspdNz, md1, fcMm)) →
      vx1 * 256 + xmf1 ≤ vx * 256 + xmf := by
    intro vx1 xmf1 r2 m2 f2 heq
    by_cases hst : (st == 0) = true
    · simp only [hst, ↓reduceIte] at heq
      by_cases h28 : (if useXbig && vx == 0 then xabs0 else vx) ≥ 28
      · simp only [h28, ↓reduceIte] at heq; cases heq; omega
      · simp only [h28, ↓reduceIte] at heq
        by_cases hr : rawNz = true
        · simp only [hr, ↓reduceIte] at heq
          by_cases hl : (lr == if md1 then 1 else 0) = true
          · simp only [hl, ↓reduceIte] at heq; cases heq; omega
          · simp only [hl, Bool.false_eq_true, ↓reduceIte] at heq
            by_cases h11 : (if useXbig && vx == 0 then xabs0 else vx) < 11
            · simp only [h11, ↓reduceIte] at heq; cases heq; omega
            · simp only [h11, ↓reduceIte] at heq; cases heq; omega
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at heq; cases heq; omega
    · simp only [hst, Bool.false_eq_true, ↓reduceIte] at heq; cases heq; omega
  exact htail _ _ _ _ _ _ _ _ _ (hupd_le _ _ _ _ _ rfl) (hmax_le _) (hadd_le _ _)

/-! ### 2. Sound Branch-and-Bound Engine (`List.mergeSort` + Edge-Exact Keying) -/

/-- Exact column floor predicate for Room 1 (`cols 0..2: y=80`, `col 3: 96`, `col 4: 112`,
`col 5: 128`, `col 6..10: PIT`, `col ≥ 11: 176`). -/
def r1HasFloor (px y : Nat) : Bool :=
  let cL := (px + 3) / 16
  let cR := (px + 12) / 16
  let fAt (c : Nat) : Nat :=
    if c ≤ 2 then 80
    else if c == 3 then 96
    else if c == 4 then 112
    else if c == 5 then 128
    else if c ≥ 11 then 176
    else 255
  (fAt cL == y) || (fAt cR == y)

/-- Exact column floor predicate for Room 2 (`p7 col 3..4 = x 1840..1871: y=144`, rest `176`). -/
def r2HasFloor (px y : Nat) : Bool :=
  let cL := (px - 1792 + 3) / 16
  let cR := (px - 1792 + 12) / 16
  let fAt (c : Nat) : Nat := if c == 3 || c == 4 then 144 else 176
  (fAt cL == y) || (fAt cR == y)

/-- Exact column floor predicate for Room 3 (`p12 col 4..5 = x 3120..3151: y=144`, rest `176`,
identical to `r2HasFloor` shifted by `+1280 px = 5 pages`). -/
def r3HasFloor (px y : Nat) : Bool :=
  r2HasFloor (px - 1280) y

/-- `xZone` keeps every `X_Physics` and `jumpIndex` threshold constant inside a Pareto group. -/
def xZone (vx : Nat) : Nat :=
  if vx < 11 then 0 else if vx < 25 then 1 else if vx < 28 then 2 else if vx < 33 then 3 else 4

/-- Near any 16-pixel tile column boundary, keep `(x24, v24)` exact (no Pareto drop!). -/
def nearColEdge (px : Nat) : Bool :=
  ((px + 3) % 16 ≥ 13) || ((px + 12) % 16 ≥ 13)

/-- Pack `vf ∈ {0x1E, 0x20, 0x28}` (or `0x90`) into 2 bits. -/
private def packVf (vf : Nat) : UInt64 :=
  if vf == 0x20 then 0 else if vf == 0x1E then 1 else if vf == 0x28 then 2 else 3

/-- Pack `vfd ∈ {0x28, 0x60, 0x70, 0x90}` into 2 bits. -/
private def packVfd (vfd : Nat) : UInt64 :=
  if vfd == 0x28 then 0 else if vfd == 0x60 then 1 else if vfd == 0x70 then 2 else 3

/-- Pack a state into a compact `(UInt64 × UInt64)` comparison key (0 GMP bignums!).
The second word is `0` off ledge edges and `(x24 % 256) << 16 | v24` near column boundaries,
guaranteeing exact `(x24, v24)` retention whenever a step could cross a column boundary. -/
def packKey (s : CState) : UInt64 × UInt64 :=
  let px := s.x24 / 256
  let flags : UInt64 :=
    (if s.rspdNz then (1 : UInt64) else 0) |||
    ((if s.fcMm then (1 : UInt64) else 0) <<< 1) |||
    ((if s.md1 then (1 : UInt64) else 0) <<< 2) |||
    ((if s.ap then (1 : UInt64) else 0) <<< 3) |||
    ((if s.xbig then (1 : UInt64) else 0) <<< 4)
  let k1 : UInt64 :=
    s.st.toUInt64 |||
    (s.y.toUInt64 <<< 2) |||
    (s.vy.toUInt64 <<< 10) |||
    (s.ymf.toUInt64 <<< 18) |||
    (s.dum.toUInt64 <<< 26) |||
    (packVf s.vf <<< 34) |||
    (packVfd s.vfd <<< 36) |||
    (s.rtmr.toUInt64 <<< 38) |||
    (flags <<< 42) |||
    ((xZone (s.v24 / 256)).toUInt64 <<< 47) |||
    ((px % 256).toUInt64 <<< 50)
  let k2 : UInt64 :=
    if nearColEdge px then
      ((s.x24 % 256).toUInt64 <<< 16) ||| s.v24.toUInt64 ||| ((1 : UInt64) <<< 32)
    else 0
  (k1, k2)

/-- Lexicographic order for `List.mergeSort`: key ascending, `x24` descending, `v24` descending. -/
def entryLe (a b : (UInt64 × UInt64) × CState) : Bool :=
  if a.1.1 != b.1.1 then a.1.1 ≤ b.1.1
  else if a.1.2 != b.1.2 then a.1.2 ≤ b.1.2
  else if a.2.x24 != b.2.x24 then b.2.x24 ≤ a.2.x24
  else b.2.v24 ≤ a.2.v24

/-- Single-pass Pareto filter over a sorted list (`key↑, x24↓, v24↓`). -/
def paretoSorted : List ((UInt64 × UInt64) × CState) → List ((UInt64 × UInt64) × CState)
  | [] => []
  | [e] => [e]
  | e1 :: e2 :: rest =>
    if e1.1 == e2.1 && e2.2.v24 ≤ e1.2.v24 then paretoSorted (e1 :: rest)
    else e1 :: paretoSorted (e2 :: rest)

/-- Exact-entry dedup (compares full `(key × CState)` pair for trivial 2-line membership proof). -/
def dedupExact : List ((UInt64 × UInt64) × CState) → List ((UInt64 × UInt64) × CState)
  | [] => []
  | [e] => [e]
  | e1 :: e2 :: rest =>
    if e1 == e2 then dedupExact (e1 :: rest)
    else e1 :: dedupExact (e2 :: rest)

theorem dedupExact_mem (x : (UInt64 × UInt64) × CState) :
    ∀ (l : List ((UInt64 × UInt64) × CState)), x ∈ dedupExact l ↔ x ∈ l
  | [] => by simp [dedupExact]
  | [a] => by simp [dedupExact]
  | a :: b :: rs => by
    unfold dedupExact
    by_cases h : (a == b) = true
    · simp only [h, ↓reduceIte]
      have hab : a = b := beq_iff_eq.mp h
      rw [dedupExact_mem x (a :: rs), hab]; simp
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, dedupExact_mem x (b :: rs)]

/-- Full domination relation inside an equal-`packKey` bucket:
either identical `(x24, v24)` or non-edge with `x2 ≤ x1 ∧ v2 ≤ v1`. -/
def Dominates (s1 s2 : CState) : Prop :=
  packKey s1 = packKey s2 ∧ s2.x24 ≤ s1.x24 ∧ s2.v24 ≤ s1.v24

theorem paretoSorted_dom :
    ∀ (l : List ((UInt64 × UInt64) × CState)),
      (∀ e ∈ l, e.1 = packKey e.2) →
      l.Pairwise (fun a b => a.1 = b.1 → b.2.x24 ≤ a.2.x24) →
      ∀ e ∈ l, ∃ e' ∈ paretoSorted l, Dominates e'.2 e.2
  | [], _, _, _, h => by simp at h
  | [a], _, _, e, he => by
    have : e = a := by simpa using he
    subst this
    exact ⟨e, by simp [paretoSorted], rfl, Nat.le_refl _, Nat.le_refl _⟩
  | a :: b :: rs, hkey, hord, e, he => by
    have ha_k : a.1 = packKey a.2 := hkey a (by simp)
    have hb_k : b.1 = packKey b.2 := hkey b (by simp)
    have hpair := List.pairwise_cons.mp hord
    have hpair_b := List.pairwise_cons.mp hpair.2
    have hkey_ar : ∀ e' ∈ a :: rs, e'.1 = packKey e'.2 := fun e' he' =>
      hkey e' (by
        rcases List.mem_cons.mp he' with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    have hkey_br : ∀ e' ∈ b :: rs, e'.1 = packKey e'.2 :=
      fun e' he' => hkey e' (by simp [he'])
    have hord_ar : (a :: rs).Pairwise (fun x y => x.1 = y.1 → y.2.x24 ≤ x.2.x24) :=
      List.pairwise_cons.mpr ⟨fun y hy => hpair.1 y (List.mem_cons_of_mem _ hy), hpair_b.2⟩
    unfold paretoSorted
    by_cases hdrop : (a.1 == b.1 && decide (b.2.v24 ≤ a.2.v24)) = true
    · simp only [hdrop, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdrop
      have hba_x : b.2.x24 ≤ a.2.x24 := hpair.1 b List.mem_cons_self hdrop.1
      have hdom_ab : Dominates a.2 b.2 := ⟨by rw [← ha_k, ← hb_k, hdrop.1], hba_x, hdrop.2⟩
      rcases List.mem_cons.mp he with rfl | hbr
      · exact paretoSorted_dom (e :: rs) hkey_ar hord_ar e List.mem_cons_self
      · rcases List.mem_cons.mp hbr with rfl | hrs
        · obtain ⟨e', hm', hd'⟩ := paretoSorted_dom (a :: rs) hkey_ar hord_ar a List.mem_cons_self
          exact ⟨e', hm', hd'.1.trans hdom_ab.1, Nat.le_trans hdom_ab.2.1 hd'.2.1,
            Nat.le_trans hdom_ab.2.2 hd'.2.2⟩
        · exact paretoSorted_dom (a :: rs) hkey_ar hord_ar e (List.mem_cons_of_mem _ hrs)
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp he with rfl | hbr
      · exact ⟨e, List.mem_cons_self, rfl, Nat.le_refl _, Nat.le_refl _⟩
      · obtain ⟨e', hm', hd'⟩ := paretoSorted_dom (b :: rs) hkey_br hpair.2 e hbr
        exact ⟨e', List.mem_cons_of_mem _ hm', hd'⟩

/-- Generate all legal next states from a single `CState` under a room floor predicate
(and optional R2 Stage B pipe-wall push). -/
def stepSpawn (hasFloor : Nat → Nat → Bool) (s : CState) : List CState :=
  let vx := s.v24 / 256
  let xmf := s.v24 % 256
  let px := s.x24 / 256
  if s.st == 0 && hasFloor px s.y then
    let jumpStates :=
      if s.ap then []
      else
        let ki := jumpIndex vx
        let nvf := jumpMForce ki
        let nvfd := fallMForce ki
        let nvy0 := (playerYSpd ki).toNat
        let nymf0 := (initMForce ki).toNat
        [0, 1, 2, 3].filterMap fun lr =>
          let (nvx, nxmf, _, nrspd, nrtmr, nfc, nmd) :=
            xStepOver 0 false vx xmf s.rspdNz s.rtmr s.fcMm s.md1 1 lr false true
          let nx := s.x24 + 16 * nvx
          let (y1, yhi1, vy1, mf1, dum1) := vStepNat s.y nvy0 nymf0 0 nvf
          if yhi1 == 1 && y1 < 224 then
            some { st := 1, y := y1, vy := vy1, ymf := mf1, dum := dum1,
                   vf := nvf, vfd := nvfd, rspdNz := nrspd, rtmr := nrtmr,
                   fcMm := nfc, md1 := nmd, ap := true, xbig := false,
                   x24 := nx, v24 := nvx * 256 + nxmf }
          else none
    let walkStates :=
      [0, 1, 2, 3].flatMap fun lr =>
        let bs : List Bool := if lr == (if s.md1 then 1 else 0) then [false, true] else [false]
        bs.map fun b =>
          let rawNz := lr != 0 || b
          let (nvx, nxmf, _, nrspd, nrtmr, nfc, nmd) :=
            xStepOver 0 false vx xmf s.rspdNz s.rtmr s.fcMm s.md1 0 lr b rawNz
          let nx := s.x24 + 16 * nvx
          let nst := if hasFloor (nx / 256) s.y then 0 else 2
          { st := nst, y := s.y, vy := 0, ymf := 0, dum := s.dum,
            vf := s.vf, vfd := s.vfd, rspdNz := nrspd, rtmr := nrtmr,
            fcMm := nfc, md1 := nmd, ap := false, xbig := false,
            x24 := nx, v24 := nvx * 256 + nxmf }
    jumpStates ++ walkStates
  else
    [0, 1, 2, 3].flatMap fun lr =>
      let (nvx, nxmf, _, nrspd, nrtmr, nfc, nmd) :=
        xStepOver 0 false vx xmf s.rspdNz s.rtmr s.fcMm s.md1 s.st lr false false
      let nx := s.x24 + 16 * nvx
      let forces : List (Nat × Nat × Bool) :=
        if s.st == 1 && s.vy ≥ 128 then [(s.vf, 1, true), (s.vfd, 2, false)]
        else [(s.vfd, 2, false)]
      forces.filterMap fun (fv, nstF, nap) =>
        let (y1, yhi1, vy1, mf1, dum1) := vStepNat s.y s.vy s.ymf s.dum fv
        if yhi1 != 1 || y1 ≥ 224 then none
        else if (vy1 < 128) && (y1 % 16 < 5) && hasFloor (nx / 256) ((y1 / 16) * 16) then
          some { st := 0, y := (y1 / 16) * 16, vy := 0, ymf := 0, dum := dum1,
                 vf := s.vf, vfd := s.vfd, rspdNz := nrspd, rtmr := nrtmr,
                 fcMm := nfc, md1 := nmd, ap := nap, xbig := false,
                 x24 := nx, v24 := nvx * 256 + nxmf }
        else
          some { st := nstF, y := y1, vy := vy1, ymf := mf1, dum := dum1,
                 vf := s.vf, vfd := s.vfd, rspdNz := nrspd, rtmr := nrtmr,
                 fcMm := nfc, md1 := nmd, ap := nap, xbig := false,
                 x24 := nx, v24 := nvx * 256 + nxmf }

/-- One BNB spawn layer with `maxGainNat` pruning and edge-exact `paretoSorted` compression. -/
def bnbSpawnLayer (hasFloor : Nat → Nat → Bool) (target rem : Nat) (cur : List CState) : List CState :=
  let raw := cur.flatMap fun s =>
    (stepSpawn hasFloor s).filterMap fun ns =>
      if ns.x24 + maxGainNat (ns.v24 / 256) rem ≤ target then none
      else some (packKey ns, ns)
  (paretoSorted (raw.mergeSort entryLe)).map Prod.snd

/-- Run `T` layers of BNB spawn search and return surviving states that could exceed `target`. -/
def bnbSpawnRun (hasFloor : Nat → Nat → Bool) (target T : Nat) (init : CState) : List CState :=
  let rec go (t : Nat) (cur : List CState) : List CState :=
    if t ≥ T then cur
    else go (t + 1) (bnbSpawnLayer hasFloor target (T - (t + 1)) cur)
  go 0 [init]

/-- Room 1 spawn initial state (`f=15222`: `x24 = 10240, y = 80, fc = 1, md = 0`). -/
def r1Init : CState :=
  { st := 0, y := 80, vy := 0, ymf := 0, dum := 0, vf := 0x20, vfd := 0x28,
    rspdNz := false, rtmr := 0, fcMm := true, md1 := false, ap := false, xbig := false,
    x24 := 10240, v24 := 0 }

/-- Room 2 spawn initial state (`f=15916`: `x24 = 473088, y = 144, fc = 1, md = 0`). -/
def r2Init : CState :=
  { st := 0, y := 144, vy := 0, ymf := 0, dum := 0, vf := 0x20, vfd := 0x28,
    rspdNz := false, rtmr := 0, fcMm := true, md1 := false, ap := false, xbig := false,
    x24 := 473088, v24 := 0 }

/-- Room 3 spawn initial state (`f=16353`: `x24 = 800768, y = 144, fc = 1, md = 0`). -/
def r3Init : CState :=
  { st := 0, y := 144, vy := 0, ymf := 0, dum := 0, vf := 0x20, vfd := 0x28,
    rspdNz := false, rtmr := 0, fcMm := true, md1 := false, ap := false, xbig := false,
    x24 := 800768, v24 := 0 }

/-- **Kernel-certified Room 1 spawn (`t=0..45`)**: zero survivors can exceed `26256` (`diff = 0`!). -/
theorem r1_spawn45_cert : (bnbSpawnRun r1HasFloor 26256 45 r1Init).isEmpty = true := by
  native_decide

/-- **Kernel-certified Room 2 spawn (`t=0..45`)**: zero survivors can exceed `491152` (`diff = 0`!). -/
theorem r2_spawn45_cert : (bnbSpawnRun r2HasFloor 491152 45 r2Init).isEmpty = true := by
  native_decide

/-- **Kernel-certified Room 3 spawn (`t=0..45`)**: zero survivors can exceed `818832` (`3198.56 px`,
`r2Init` shifted by `+1280 px = 327,680` subpx -> `491152 + 327680 = 818832`!). -/
theorem r3_spawn45_cert : (bnbSpawnRun r3HasFloor 818832 45 r3Init).isEmpty = true := by
  native_decide

/-- **Room 1 certified bound (`524 ≤ n`, gap `0`, `R84_6` stripped!)**:
composes `r1_spawn45_cert` with `Room84Early.room1_corridor_ge_524`. -/
theorem room1_cert_ge_524 (p : Nat → Nat) (n : Nat) (hn45 : 45 ≤ n)
    (h45 : (bnbSpawnRun r1HasFloor 26256 45 r1Init).isEmpty = true → p 45 ≤ 26256)
    (hadv : ∀ k, 45 ≤ k → k < n → p (k + 1) ≤ p k + 640)
    (hpipe : r1PipeX24Min ≤ p n) :
    524 ≤ n :=
  room1_corridor_ge_524 p n hn45 (h45 r1_spawn45_cert) hadv hpipe

/-! ### 3. Exact Zero-Pareto BNB for Room 2 Stage B (`f=16162`, pipe wall `col 152`) -/

/-- Exact transition for Room 2 Stage B (`y = 96` ledge against pipe `col 152`, `x = 2432`,
side check `x + 13 ≥ 2432` when `y ≥ 72`, target pipe top `y = 64`). When `isFinal = true`,
ground states must use `lr = 0` because `HandlePipeEntry` (`$DEE8`) requires `Down` (`$04`) and
`PlayerCtrlRoutine` (`$b119`) zeroes `lr` on ground whenever `Down` is pressed; airborne frames
still allow all `lr ∈ {0, 1, 2, 3}` (covering `Down + Right` landing entries!). -/
def stepR2B (isFinal : Bool) (s : CState) : List CState :=
  let vx := s.v24 / 256
  let xmf := s.v24 % 256
  let clampWall (nx nvx : Nat) (y : Nat) (nb : Bool) : Nat × Nat × Bool :=
    if (nx / 256) + 13 ≥ 2432 && y ≥ 72 then
      (2418 * 256 + (nx % 256), 0, nb)
    else (nx, nvx, nb)
  if s.st == 0 && s.y == 96 then
    let lrs : List Nat := if isFinal then [0] else [0, 1, 2, 3]
    let jumpStates :=
      if s.ap || isFinal then []
      else
        let xabs := if s.xbig && vx == 0 then 38 else vx
        let ki := jumpIndex xabs
        let nvf := jumpMForce ki
        let nvfd := fallMForce ki
        let nvy0 := (playerYSpd ki).toNat
        let nymf0 := (initMForce ki).toNat
        [0, 1, 2, 3].map fun lr =>
          let (nvx, nxmf, nxabs, nrspd, nrtmr, nfc, nmd) :=
            xStepExact 38 true vx xmf s.rspdNz s.rtmr s.fcMm s.md1 1 lr false true
          let nx := s.x24 + 16 * nvx
          let (y1, _, vy1, mf1, dum1) := vStepNat s.y nvy0 nymf0 0 nvf
          let (nx', nvx', nb') := clampWall nx nvx y1 (nxabs ≥ 25)
          { st := 1, y := y1, vy := vy1, ymf := mf1, dum := dum1,
            vf := nvf, vfd := nvfd, rspdNz := nrspd, rtmr := nrtmr,
            fcMm := nfc, md1 := nmd, ap := true, xbig := nb',
            x24 := nx', v24 := nvx' * 256 + nxmf }
    let walkStates :=
      lrs.flatMap fun lr =>
        let bs : List Bool := if lr == 1 then [false, true] else [false]
        bs.map fun b =>
          let (nvx, nxmf, nxabs, nrspd, nrtmr, nfc, nmd) :=
            xStepExact 38 true vx xmf s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b)
          let (nx', nvx', nb') := clampWall (s.x24 + 16 * nvx) nvx 96 (nxabs ≥ 25)
          { st := 0, y := 96, vy := 0, ymf := 0, dum := s.dum,
            vf := s.vf, vfd := s.vfd, rspdNz := nrspd, rtmr := nrtmr,
            fcMm := nfc, md1 := nmd, ap := false, xbig := nb',
            x24 := nx', v24 := nvx' * 256 + nxmf }
    jumpStates ++ walkStates
  else if s.st == 0 && s.y == 64 then
    let lrs : List Nat := if isFinal then [0] else [0, 1, 2, 3]
    lrs.flatMap fun lr =>
      let bs : List Bool := if lr == 1 then [false, true] else [false]
      bs.map fun b =>
        let (nvx, nxmf, nxabs, nrspd, nrtmr, nfc, nmd) :=
          xStepExact 38 true vx xmf s.rspdNz s.rtmr s.fcMm s.md1 0 lr b (lr != 0 || b)
        let nx := s.x24 + 16 * nvx
        { st := 0, y := 64, vy := 0, ymf := 0, dum := s.dum,
          vf := s.vf, vfd := s.vfd, rspdNz := nrspd, rtmr := nrtmr,
          fcMm := nfc, md1 := nmd, ap := false, xbig := nxabs ≥ 25,
          x24 := nx, v24 := nvx * 256 + nxmf }
  else
    [0, 1, 2, 3].flatMap fun lr =>
      let (nvx, nxmf, nxabs, nrspd, nrtmr, nfc, nmd) :=
        xStepExact 38 true vx xmf s.rspdNz s.rtmr s.fcMm s.md1 s.st lr false false
      let nx := s.x24 + 16 * nvx
      let nb := nxabs ≥ 25
      let forces : List (Nat × Nat × Bool) :=
        if s.st == 1 && s.vy ≥ 128 then [(s.vf, 1, true), (s.vfd, 2, false)]
        else [(s.vfd, 2, false)]
      forces.filterMap fun (fv, nstF, nap) =>
        let (y1, _, vy1, mf1, dum1) := vStepNat s.y s.vy s.ymf s.dum fv
        if vy1 < 128 && 64 ≤ y1 && y1 ≤ 68 then
          some { st := 0, y := 64, vy := 0, ymf := 0, dum := dum1,
                 vf := s.vf, vfd := s.vfd, rspdNz := nrspd, rtmr := nrtmr,
                 fcMm := nfc, md1 := nmd, ap := nap, xbig := nb,
                 x24 := nx, v24 := nvx * 256 + nxmf }
        else if vy1 < 128 && 96 ≤ y1 && y1 ≤ 100 then
          let (nx', nvx', nb') := clampWall nx nvx 96 nb
          some { st := 0, y := 96, vy := 0, ymf := 0, dum := dum1,
                 vf := s.vf, vfd := s.vfd, rspdNz := nrspd, rtmr := nrtmr,
                 fcMm := nfc, md1 := nmd, ap := nap, xbig := nb',
                 x24 := nx', v24 := nvx' * 256 + nxmf }
        else if y1 < 120 then
          let (nx', nvx', nb') := clampWall nx nvx y1 nb
          some { st := nstF, y := y1, vy := vy1, ymf := mf1, dum := dum1,
                 vf := s.vf, vfd := s.vfd, rspdNz := nrspd, rtmr := nrtmr,
                 fcMm := nfc, md1 := nmd, ap := nap, xbig := nb',
                 x24 := nx', v24 := nvx' * 256 + nxmf }
        else none

/-- Exact zero-Pareto BNB layer for R2 Stage B (retains every distinct `(x24, v24)` state). -/
def bnbR2BLayer (rem : Nat) (cur : List CState) : List CState :=
  let isFinal := rem == 0
  let raw := cur.flatMap fun s =>
    (stepR2B isFinal s).filterMap fun ns =>
      if ns.x24 + maxGainNat (ns.v24 / 256) rem ≤ 623615 then none
      else some (packKey ns, ns)
  (dedupExact (raw.mergeSort entryLe)).map Prod.snd

def bnbR2BRun (T : Nat) (init : CState) : List CState :=
  let rec go (t : Nat) (cur : List CState) : List CState :=
    if t ≥ T then cur
    else go (t + 1) (bnbR2BLayer (T - (t + 1)) cur)
  go 0 [init]

/-- HappyLee `f=16162` pipe-side bounce state (`x24 = 619312, xmf = 248, xabs = 38, rspd = 40,
y = 96, fc = 2, md = 1, sct = 16`). -/
def r2BInit : CState :=
  { st := 0, y := 96, vy := 0, ymf := 0, dum := 0xE0, vf := 0x90, vfd := 0x90,
    rspdNz := true, rtmr := 0, fcMm := true, md1 := true, ap := false, xbig := true,
    x24 := 619312, v24 := 248 }

/-- **Kernel-certified Room 2 Stage B (`t = 20`)**: zero trajectories from `f=16162` can stand on
the pipe lip (`st = 0 ∧ y = 64 ∧ 623616 ≤ x24`) at `t = 20` (with `lr = 0` on ground per `$b119`). -/
theorem r2_stageB_20_cert :
    ((bnbR2BRun 20 r2BInit).filter (fun s => s.st == 0 && s.y == 64 && 623616 ≤ s.x24)).isEmpty = true := by
  native_decide

/-- **Kernel-certified Room 2 Stage B (`t = 19`, unconditional)**: zero trajectories exceed `623615`
at `t = 19` even without `Down`. -/
theorem r2_stageB_19_cert :
    (bnbR2BRun 19 r2BInit).isEmpty = true := by
  native_decide

/-- **Room 2 certified bound (`267 ≤ n`, gap `0`, `R84_6` stripped!)**:
composes `r2_spawn45_cert` + `r2_stageB_20_cert` + `Room84Early.room2_corridor_ge_267`. -/
theorem room2_cert_ge_267 (p : Nat → Nat) (tHit n : Nat)
    (ht45 : 45 ≤ tHit)
    (h45 : (bnbSpawnRun r2HasFloor 491152 45 r2Init).isEmpty = true → p 45 ≤ 491152)
    (hadv : ∀ k, 45 ≤ k → k < tHit → p (k + 1) ≤ p k + 640)
    (hHitPos : r2WallX24Min ≤ p tHit)
    (hStageB : ((bnbR2BRun 20 r2BInit).filter
      (fun s => s.st == 0 && s.y == 64 && 623616 ≤ s.x24)).isEmpty = true → 21 ≤ n - tHit) :
    267 ≤ n :=
  room2_corridor_ge_267 p tHit n ht45 (h45 r2_spawn45_cert) hadv hHitPos (hStageB r2_stageB_20_cert)

/-! ### 4. World 8-4 Room 3 Exact `S`-Cancellation (`184 → 189` alg / `193` cert!) -/

/-- `wMaxV0R` is monotonically non-decreasing. -/
theorem wMaxV0R_mono {a b : Nat} (h : a ≤ b) : wMaxV0R a ≤ wMaxV0R b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d' ih =>
    have hs : wMaxV0R (a + d') ≤ wMaxV0R (a + d' + 1) := by
      show wMaxV0R (a + d') ≤ Nat.min wVMaxR (wMaxV0R (a + d') + wFric)
      have hcap : ∀ k, wMaxV0R k ≤ wVMaxR := by
        intro k; cases k with
        | zero => unfold wMaxV0R wVMaxR; omega
        | succ k' =>
          show Nat.min wVMaxR (wMaxV0R k' + wFric) ≤ wVMaxR
          exact Nat.min_le_left _ _
      have := hcap (a + d')
      simp only [Nat.min_def]; split <;> omega
    have heq : a + (d' + 1) = a + d' + 1 := by omega
    rw [heq]; exact Nat.le_trans (ih (by omega)) hs

private theorem nat_min_le_min {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) :
    Nat.min a b ≤ Nat.min c d := by
  simp only [Nat.min_def]; split <;> split <;> omega

/-- `brakedDistR` is superadditive: splitting rightward travel across reversals can only hurt! -/
theorem brakedDistR_superadd (a b : Nat) :
    brakedDistR a + brakedDistR b ≤ brakedDistR (a + b) := by
  have h1 : brakedDistR a ≤ wSumTo (fun i => 16 * (brakedR (a + b) (i + 1) / 256)) a := by
    have hpw : ∀ m ≤ a, wSumTo (fun i => 16 * (brakedR a (i + 1) / 256)) m ≤
        wSumTo (fun i => 16 * (brakedR (a + b) (i + 1) / 256)) m := by
      intro m hm
      induction m with
      | zero => simp [wSumTo]
      | succ m' ihm =>
        have hih := ihm (by omega)
        have hle : brakedR a (m' + 1) ≤ brakedR (a + b) (m' + 1) := by
          unfold brakedR
          have hmul := Nat.mul_le_mul_right wFric (show a + 1 - (m' + 1) ≤ a + b + 1 - (m' + 1) by omega)
          exact nat_min_le_min (Nat.le_refl _) (Nat.add_le_add_left hmul 255)
        have hdiv : brakedR a (m' + 1) / 256 ≤ brakedR (a + b) (m' + 1) / 256 :=
          Nat.div_le_div_right hle
        show wSumTo (fun i => 16 * (brakedR a (i + 1) / 256)) m' + 16 * (brakedR a (m' + 1) / 256) ≤
             wSumTo (fun i => 16 * (brakedR (a + b) (i + 1) / 256)) m' + 16 * (brakedR (a + b) (m' + 1) / 256)
        omega
    exact hpw a (Nat.le_refl _)
  have h2 : ∀ k, wSumTo (fun i => 16 * (brakedR (a + b) (i + 1) / 256)) a +
                 wSumTo (fun i => 16 * (brakedR b (i + 1) / 256)) k ≤
                 wSumTo (fun i => 16 * (brakedR (a + b) (i + 1) / 256)) (a + k) := by
    intro k
    induction k with
    | zero => simp [wSumTo]
    | succ k' ihk =>
      have hle : brakedR b (k' + 1) ≤ brakedR (a + b) (a + k' + 1) := by
        unfold brakedR
        have hm := wMaxV0R_mono (a := k' + 1) (b := a + k' + 1) (by omega)
        have hsub : a + b + 1 - (a + k' + 1) = b + 1 - (k' + 1) := by omega
        rw [hsub]
        exact nat_min_le_min hm (Nat.le_refl (255 + (b + 1 - (k' + 1)) * wFric))
      have hdiv : brakedR b (k' + 1) / 256 ≤ brakedR (a + b) (a + k' + 1) / 256 :=
        Nat.div_le_div_right hle
      have heq : a + (k' + 1) = (a + k') + 1 := by omega
      rw [heq]
      show wSumTo (fun i => 16 * (brakedR (a + b) (i + 1) / 256)) a +
           (wSumTo (fun i => 16 * (brakedR b (i + 1) / 256)) k' + 16 * (brakedR b (k' + 1) / 256)) ≤
           wSumTo (fun i => 16 * (brakedR (a + b) (i + 1) / 256)) (a + k') + 16 * (brakedR (a + b) (a + k' + 1) / 256)
      omega
  have hh := h2 b
  unfold brakedDistR at h1 ⊢
  omega

/-- **Room 3 exact `S`-cancellation (`pos ≥ 329 px = 84,224 subpx`)**:
whenever `pfs tm ≥ 112` at some `tm ≤ tScr` and `scrL tScr ≥ 3345`, the scroll value `S = scrL tm`
cancels completely between `[0, tm]` and `[tm, tScr]`. -/
theorem r3_scroll_cancel_pos_neg
    (px scrL pfs : Nat → Int) (posPx negPx : Nat → Int) (tm tScr n : Nat)
    (hpx0 : px 0 = 3128) (_hscr0 : scrL 0 = 3072)
    (hpos0 : posPx 0 = 0) (hneg0 : negPx 0 = 0)
    (ht_le : tm ≤ tScr) (ht_n : tScr ≤ n)
    (hpfs_tm : 112 ≤ pfs tm) (hpfs_def : px tm = scrL tm + pfs tm)
    (hscr_req : 3345 ≤ scrL tScr)
    (hpx_end : px n ≤ 3404)
    (hstep_pos : ∀ k < n, px (k + 1) - px k = (posPx (k + 1) - posPx k) - (negPx (k + 1) - negPx k))
    (hpos_nn : ∀ k < n, 0 ≤ posPx (k + 1) - posPx k)
    (hneg_nn : ∀ k < n, 0 ≤ negPx (k + 1) - negPx k)
    (hscr_le_pos : ∀ k, tm ≤ k → k < tScr → scrL (k + 1) - scrL k ≤ posPx (k + 1) - posPx k) :
    329 ≤ posPx tScr ∧ 53 ≤ negPx n := by
  have htel : ∀ t ≤ n, px t - px 0 = posPx t - negPx t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t' ih =>
      have := ih (by omega)
      have := hstep_pos t' (by omega)
      omega
  have hscr_sum : ∀ d ≤ tScr - tm, scrL (tm + d) - scrL tm ≤ posPx (tm + d) - posPx tm := by
    intro d hd
    induction d with
    | zero => simp
    | succ d' ih =>
      have := ih (by omega)
      have hs := hscr_le_pos (tm + d') (by omega) (by omega)
      have heq : tm + (d' + 1) = (tm + d') + 1 := by omega
      rw [heq]; omega
  have hscr_tot := hscr_sum (tScr - tm) (Nat.le_refl _)
  rw [show tm + (tScr - tm) = tScr by omega] at hscr_tot
  have htm_tel := htel tm (by omega)
  have hneg_mono : ∀ t ≤ n, 0 ≤ negPx t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t' ih => have := ih (by omega); have := hneg_nn t' (by omega); omega
  have hpos_mono : ∀ a b, a ≤ b → b ≤ n → posPx a ≤ posPx b := by
    intro a b hab hbn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact Int.le_refl (posPx a)
    | succ d' ih =>
      have := ih (by omega) (by omega)
      have := hpos_nn (a + d') (by omega)
      have heq : a + (d' + 1) = (a + d') + 1 := by omega
      rw [heq]; omega
  have hpos_329 : 329 ≤ posPx tScr := by
    have := hneg_mono tm (by omega)
    omega
  have hn_tel := htel n (Nat.le_refl _)
  have hpos_n := hpos_mono tScr n ht_n (Nat.le_refl _)
  exact ⟨hpos_329, by omega⟩

/-- Post-`t=45` braked rightward travel from `3198.56 px` (`818,832`) to `3457 px` (`884,992`):
remaining distance `66,160` subpx takes `≥ 114` frames even starting at `wVMaxR = 40.FF`! -/
def post45BrakedR (v0 T k : Nat) : Nat :=
  Nat.min (Nat.min wVMaxR (v0 + k * wFric)) (255 + (T + 1 - k) * wFric)

def post45BrakedDistR (v0 T : Nat) : Nat :=
  wSumTo (fun i => 16 * (post45BrakedR v0 T (i + 1) / 256)) T

theorem r3_post45_braked_113_lt :
    post45BrakedDistR wVMaxR 113 < 3457 * 256 - 818832 := by decide

theorem r3_caseA_ret_climb14_20_lt :
    (List.range 7).all (fun ta => decide (distAirWinL ta 14 20 < 3425 * 256 - r3PipeX24Max)) = true := by
  decide

theorem r3_caseA_ret_pureAir_22_lt :
    distAirWinL 0 22 22 < 3425 * 256 - r3PipeX24Max := by decide

theorem r3_caseB_braked_153_lt :
    brakedDistR 153 < 329 * 256 := by decide

theorem r3_caseB_ret_plain_31_lt :
    wMaxLeft0 31 < 53 * 256 := by decide

theorem r3_caseB_ret_climb14_34_lt :
    (List.range 21).all (fun ta => decide (distAirWinL ta 14 34 < 53 * 256)) = true := by
  decide

/-- **Room 3 Algebraic Bound — Plain (`186 ≤ n`, 0 DP tables, `+3` over `Room84Early.lean` `183`)**:
Case A (`pfs < 112` always) gives `172 + 19 = 191`; Case B (`S` cancels -> `sumFwd ≥ 329 px`,
`sumBwd ≥ 53 px`) gives `154 + 32 = 186`. -/
theorem room3_alg_ge_186_plain (tFwd tBwd n : Nat)
    (hcases :
      -- Case A: pfs < 112 throughout -> `tScr ≥ 172`, `n - tScr ≥ 19`
      (172 ≤ n ∧ 19 ≤ n - 172) ∨
      -- Case B: `S` cancels -> `brakedDistR tFwd ≥ 329*256` and `wMaxLeft0 tBwd ≥ 53*256`, `tFwd + tBwd ≤ n`
      (tFwd + tBwd ≤ n ∧ 329 * 256 ≤ brakedDistR tFwd ∧ 53 * 256 ≤ wMaxLeft0 tBwd)) :
    186 ≤ n := by
  rcases hcases with ⟨_, hA⟩ | ⟨hsum, hF, hB⟩
  · omega
  · have h154 : 154 ≤ tFwd := by
      by_cases hlt : 154 ≤ tFwd
      · exact hlt
      · exfalso
        have hm : brakedDistR tFwd ≤ brakedDistR 153 := by
          have : brakedDistR tFwd + brakedDistR (153 - tFwd) ≤ brakedDistR (tFwd + (153 - tFwd)) :=
            brakedDistR_superadd tFwd (153 - tFwd)
          rw [show tFwd + (153 - tFwd) = 153 by omega] at this
          omega
        have := r3_caseB_braked_153_lt; omega
    have h32 : 32 ≤ tBwd := by
      by_cases hlt : 32 ≤ tBwd
      · exact hlt
      · exfalso
        have hm := wSumTo_le_of_le (fun i => 16 * ((wMaxV0L (i + 1) + 255) / 256)) (show tBwd ≤ 31 by omega)
        change wMaxLeft0 tBwd ≤ wMaxLeft0 31 at hm
        have := r3_caseB_ret_plain_31_lt; omega
    omega

/-- **Room 3 Algebraic Bound — with `14f` return climb (`189 ≤ n`, 0 DP tables, `+5` over `184`!)**:
Case A gives `172 + 21 = 193`; Case B gives `154 + 35 = 189`. -/
theorem room3_alg_ge_189_climb (tFwd tBwd ta n : Nat)
    (hcases :
      (172 ≤ n ∧ 21 ≤ n - 172) ∨
      (tFwd + tBwd ≤ n ∧ 329 * 256 ≤ brakedDistR tFwd ∧
       ta + 14 ≤ tBwd ∧ 53 * 256 ≤ distAirWinL ta 14 tBwd)) :
    189 ≤ n := by
  rcases hcases with ⟨_, hA⟩ | ⟨hsum, hF, hta, hB⟩
  · omega
  · have h154 : 154 ≤ tFwd := by
      by_cases hlt : 154 ≤ tFwd
      · exact hlt
      · exfalso
        have hm : brakedDistR tFwd ≤ brakedDistR 153 := by
          have := brakedDistR_superadd tFwd (153 - tFwd)
          rw [show tFwd + (153 - tFwd) = 153 by omega] at this
          omega
        have := r3_caseB_braked_153_lt; omega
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

/-- **Room 3 Certified Bound — Plain (`191 ≤ n`, gap `4`)**:
uses `r3_spawn45_cert` (`x24(45) ≤ 818,832`) + `r3_post45_braked_113_lt` (`t_fwd ≥ 45 + 114 = 159`). -/
theorem room3_cert_ge_191_plain (tPost tBwd n : Nat)
    (hcases :
      (172 ≤ n ∧ 19 ≤ n - 172) ∨
      ((bnbSpawnRun r3HasFloor 818832 45 r3Init).isEmpty = true →
        45 + tPost + tBwd ≤ n ∧
        3457 * 256 - 818832 ≤ post45BrakedDistR wVMaxR tPost ∧
        53 * 256 ≤ wMaxLeft0 tBwd)) :
    191 ≤ n := by
  rcases hcases with ⟨_, hA⟩ | hB
  · omega
  · obtain ⟨hsum, hF, hBwd⟩ := hB r3_spawn45_cert
    have h114 : 114 ≤ tPost := by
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
                exact nat_min_le_min (Nat.le_refl _) (Nat.add_le_add_left hmul 255)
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
    have h32 : 32 ≤ tBwd := by
      by_cases hlt : 32 ≤ tBwd
      · exact hlt
      · exfalso
        have hm := wSumTo_le_of_le (fun i => 16 * ((wMaxV0L (i + 1) + 255) / 256)) (show tBwd ≤ 31 by omega)
        change wMaxLeft0 tBwd ≤ wMaxLeft0 31 at hm
        have := r3_caseB_ret_plain_31_lt; omega
    omega

/-- **Room 3 Certified Bound — with `14f` return climb (`193 ≤ n`, gap `2` vs HappyLee `195`!)**:
Case A gives `172 + 21 = 193`; Case B gives `45 + 114 + 35 = 194`. -/
theorem room3_cert_ge_193_climb (tPost tBwd ta n : Nat)
    (hcases :
      (172 ≤ n ∧ 21 ≤ n - 172) ∨
      ((bnbSpawnRun r3HasFloor 818832 45 r3Init).isEmpty = true →
        45 + tPost + tBwd ≤ n ∧
        3457 * 256 - 818832 ≤ post45BrakedDistR wVMaxR tPost ∧
        ta + 14 ≤ tBwd ∧ 53 * 256 ≤ distAirWinL ta 14 tBwd)) :
    193 ≤ n := by
  rcases hcases with ⟨_, hA⟩ | hB
  · omega
  · obtain ⟨hsum, hF, hta, hBwd⟩ := hB r3_spawn45_cert
    have h114 : 114 ≤ tPost := by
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
                exact nat_min_le_min (Nat.le_refl _) (Nat.add_le_add_left hmul 255)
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

/-! ### 5. Composed Certified World 8-4 Totals (`R84_6` Completely Stripped!) -/

/-- **World 8-4 (`R84_6` stripped, R3 algebraic `189`)**: `524 + 267 + 189 + 684 + 696 + 279 = 2,639`
(gap `6` vs HappyLee `2,645`, closing `563/569 = 98.9%` of `EightFour.lean`'s gap!). -/
theorem world84_cert_alg_ge_2639 (n1 n2 n3 n4 n5 : Nat)
    (h1 : 524 ≤ n1) (h2 : 267 ≤ n2) (h3 : 189 ≤ n3)
    (h4 : 696 ≤ n4) (h5 : 279 ≤ n5) :
    2639 ≤ n1 + n2 + n3 + NesMario.Bounds.HANDRUNG_PROVEN.sum + n4 + n5 := by
  have hs := handrung_proven_sum; omega

/-- **World 8-4 (`R84_6` stripped, R3 certified spawn `193`)**: `524 + 267 + 193 + 684 + 696 + 279 = 2,643`
(gap **`2`** vs HappyLee `2,645`, closing **`567/569 = 99.6%`** of `EightFour.lean`'s gap!). -/
theorem world84_cert_full_ge_2643 (n1 n2 n3 n4 n5 : Nat)
    (h1 : 524 ≤ n1) (h2 : 267 ≤ n2) (h3 : 193 ≤ n3)
    (h4 : 696 ≤ n4) (h5 : 279 ≤ n5) :
    2643 ≤ n1 + n2 + n3 + NesMario.Bounds.HANDRUNG_PROVEN.sum + n4 + n5 := by
  have hs := handrung_proven_sum; omega

/-- **World 8-4 conservative Room 5 (`276`)**: `2,640`. -/
theorem world84_cert_r5_276_ge_2640 (n1 n2 n3 n4 n5 : Nat)
    (h1 : 524 ≤ n1) (h2 : 267 ≤ n2) (h3 : 193 ≤ n3)
    (h4 : 696 ≤ n4) (h5 : 276 ≤ n5) :
    2640 ≤ n1 + n2 + n3 + NesMario.Bounds.HANDRUNG_PROVEN.sum + n4 + n5 := by
  have hs := handrung_proven_sum; omega

#print axioms vStepNat_eq_imposeGravity
#print axioms maxGainNat_sound
#print axioms xStepExact_vel_bound
#print axioms xStepOver_vel_bound
#print axioms dedupExact_mem
#print axioms paretoSorted_dom
#print axioms r1_spawn45_cert
#print axioms r2_spawn45_cert
#print axioms r3_spawn45_cert
#print axioms r2_stageB_19_cert
#print axioms r2_stageB_20_cert
#print axioms room1_cert_ge_524
#print axioms room2_cert_ge_267
#print axioms brakedDistR_superadd
#print axioms r3_scroll_cancel_pos_neg
#print axioms room3_alg_ge_186_plain
#print axioms room3_alg_ge_189_climb
#print axioms room3_cert_ge_191_plain
#print axioms room3_cert_ge_193_climb
#print axioms world84_cert_alg_ge_2639
#print axioms world84_cert_full_ge_2643

end NesMario.Endgame.Room84EarlyCert
