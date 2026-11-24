import NesMario.Bounds.Physics
import NesMario.Bounds.Level

/-!
  `NesMario/Bounds/Accel.lean` — the **acceleration lemma** and the resulting **ramp bound**
  (task S5a, `notes/48-accel-bound.md`).

  ## What is proved here

  `Physics.lean` bounds the *per-frame horizontal advance* by `640` subpixels (2.5 px) whenever
  `|Player_X_Speed| ≤ 40`.  That bound assumes the player is already at top speed on every
  frame.  This file proves the finer statement that the speed itself can only *ramp*:

  * `accel_step` — one frame of `ImposeFriction` (`$b5cc`) raises the rightward speed byte by at
    most **2** (`2/16 = 0.125 px/frame`, the `L+R` "double adder" case), for *every* value of
    the friction registers and of the `Left_Right_Buttons` byte `lrc`.
  * `accel_step_pad` — the same for all 256 pad bytes: `ImposeFriction` only ever sees
    `Left_Right_Buttons &&& Player_CollisionBits`, i.e. the low two bits `pad &&& 3`, so both
    `L+R` and `U+D` are inside the statement (ruleset: `notes/46`).
  * `speed_le_ramp` / `dist_le_ramp` — from `speed (n+1) ≤ speed n + a` plus the per-frame
    advance bound `pos (n+1) ≤ pos n + 16 · speed (n+1)` (`movePos_mod`/`advance_le` supply it
    from the *same* frame's post-friction speed), the distance covered in `n` frames is at most
    `rampDist v0 a n` = `16 · Σ_{i=1..n} (v0 + a·i)`.
  * `rampBound_le` — if the ramp sum for `n` frames already covers `D` subpixels then
    `rampBound v0 a D ≤ n`: the least frame count compatible with the ramp.
  * `ramp_weaker_than_flat` / `rampTotal_eq` — on the S2 route the ramp bound is **smaller** than
    the flat `⌈256·D/640⌉` bound for every leg, and `2287` against `routeBound = 11192`.

  ## Why it does not replace the flat bounds

  `ramp_weaker_than_flat` is the point of the last section: replacing `legBound` by the ramp
  bound would drop the composed bound from `11192` to `2287`.  The acceleration constraint is
  *not* the binding constraint of a distance-only relaxation; see `notes/48-accel-bound.md` §4.
-/

namespace NesMario.Bounds

/-! ## The rightward speed projection -/

/-- Rightward speed magnitude of a `Player_X_Speed` (`$0057`) byte.  The game keeps the speed in
`[-40, 40]` (`friction_keeps_abs_le_40`), as a signed 4.4 byte: `0…40` rightward, `216…255`
leftward.  The projection is `0` on every byte that is not a rightward speed, which is the
permissive direction for an upper bound on `spdR (friction …)`. -/
def spdR (b : Nat) : Nat := if b ≤ 40 then b else 0

theorem spdR_of_le (b : Nat) (h : b ≤ 40) : spdR b = b := by unfold spdR; simp [h]

theorem spdR_of_gt (b : Nat) (h : ¬ b ≤ 40) : spdR b = 0 := by unfold spdR; simp [h]

theorem spdR_le_40 (b : Nat) : spdR b ≤ 40 := by unfold spdR; split <;> omega

theorem spdR_le_self (b : Nat) : spdR b ≤ b := by unfold spdR; split <;> omega

/-! ## One frame of acceleration

`ImposeFriction` `$b5cc` has two halves; both are modelled in `Physics.lean`
(`rghtFrict`, `leftFrict`) and both were checked against the ROM by `boundstool physgate`.

* `rghtFrict` accelerates *leftward* (`speed := speed - FrictionAdderHigh - borrow`), so on a
  rightward speed it only ever decelerates.
* `leftFrict` accelerates *rightward* (`speed := speed + FrictionAdderHigh + carry`), so it is
  the only half that can raise the rightward speed.  It adds at most `FrictionAdderHigh + 1`;
  `FrictionAdderHigh = FrictionData >> 4` with `FrictionData ∈ $e4,$98,$d0` gives
  `FrictionAdderHigh ∈ {0xe, 0x9, 0xd} >> 4 = {0, 1}`, and the carry is at most `1`
  (`Player_X_MoveForce < 256`, `FrictionAdderLow < 256`), hence at most `+2` per frame.

The helper lemmas are case analyses on the two clamps.  The interesting part is the polarity of
`cmp MaximumSpeed` / `bpl` vs `bmi`: the clamp is taken exactly when the N flag of
`speed - clamp` is clear, i.e. when `speed ≥ clamp` (signed), which is what makes the `+2`
survive the clamp branches.
-/

theorem mod256_sub (x : Nat) (h : 256 ≤ x) (h' : x < 512) : x % 256 = x - 256 := by
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 256 := ⟨x - 256, by omega⟩
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A borrow (`Player_X_MoveForce < FrictionAdderLow`) is at most `1` — `#b5de`'s `rol` of a
`V` carry. -/
theorem borrow_le_one (mf fl : Nat) : (if mf < fl then 1 else 0) ≤ 1 := by
  by_cases h : mf < fl <;> simp [h]

/-- A carry (`Player_X_MoveForce + FrictionAdderLow ≥ 256`) is at most `1`, because both bytes
are `< 256`. -/
theorem carry_le_one (mf fl : Nat) (hmf : mf < 256) (hfl : fl < 256) :
    (mf + fl) / 256 ≤ 1 := by omega

/-- **`rghtSpeed_spdR_all`** — the decelerating clamp, checked exhaustively over the entire
reachable parameter range (`s ∈ [0,40]`, `fh ∈ {0,1}`, `b ∈ {0,1}`, `maxL ∈ [216,256)`; 6560
combinations).  `rghtSpeed` cannot raise a rightward speed: the produced byte is either the
shrunken speed or the leftward clamp `MaximumLeftSpeed ≥ 216`. -/
theorem rghtSpeed_spdR_all :
    ((List.range 41).all fun s => (List.range 2).all fun fh => (List.range 2).all fun b =>
      (List.range 40).all fun k =>
        decide (spdR (rghtSpeed s fh b (216 + k)) ≤ s)) = true := by
  decide

theorem rghtSpeed_spdR (s fh b maxL : Nat) (hs : s ≤ 40) (hfh : fh ≤ 1) (hb : b ≤ 1)
    (hmL : 216 ≤ maxL) (hmL' : maxL < 256) : spdR (rghtSpeed s fh b maxL) ≤ s := by
  have h := rghtSpeed_spdR_all
  simp only [List.all_eq_true, List.mem_range] at h
  have hk : 216 + (maxL - 216) = maxL := by omega
  have h2 := h s (by omega) fh (by omega) b (by omega) (maxL - 216) (by omega)
  rw [hk] at h2
  exact of_decide_eq_true h2

/-- **`rghtSpeed_spdR_left_all`** — and it cannot turn a leftward speed rightward. -/
theorem rghtSpeed_spdR_left_all :
    ((List.range 40).all fun m => (List.range 2).all fun fh => (List.range 2).all fun b =>
      (List.range 40).all fun k =>
        decide (spdR (rghtSpeed (216 + m) fh b (216 + k)) = 0)) = true := by
  decide

theorem rghtSpeed_spdR_left (s fh b maxL : Nat) (hs : 216 ≤ s) (hs' : s < 256) (hfh : fh ≤ 1)
    (hb : b ≤ 1) (hmL : 216 ≤ maxL) (hmL' : maxL < 256) :
    spdR (rghtSpeed s fh b maxL) = 0 := by
  have h := rghtSpeed_spdR_left_all
  simp only [List.all_eq_true, List.mem_range] at h
  have hk : 216 + (maxL - 216) = maxL := by omega
  have h2 := h (s - 216) (by omega) fh (by omega) b (by omega) (maxL - 216) (by omega)
  rw [hk] at h2
  have hs2 : 216 + (s - 216) = s := by omega
  rw [hs2] at h2
  exact of_decide_eq_true h2

/-- **`leftSpeed_spdR_all`** — the accelerating half raises a rightward speed by at most `2`
(`FrictionAdderHigh ≤ 1` plus at most one carry), exhaustively over the reachable range. -/
theorem leftSpeed_spdR_all :
    ((List.range 41).all fun s => (List.range 2).all fun fh => (List.range 2).all fun c =>
      (List.range 41).all fun maxR =>
        decide (spdR (leftSpeed s fh c maxR) ≤ s + 2)) = true := by
  decide

theorem leftSpeed_spdR (s fh c maxR : Nat) (hs : s ≤ 40) (hfh : fh ≤ 1) (hc : c ≤ 1)
    (hmR : maxR ≤ 40) : spdR (leftSpeed s fh c maxR) ≤ s + 2 := by
  have h := leftSpeed_spdR_all
  simp only [List.all_eq_true, List.mem_range] at h
  exact of_decide_eq_true (h s (by omega) fh (by omega) c (by omega) maxR (by omega))

/-- **`leftSpeed_spdR_left_all`** — and it cannot raise a leftward speed above `1` (the wrap
`255 -> 0` / `256 -> 1` cases). -/
theorem leftSpeed_spdR_left_all :
    ((List.range 40).all fun m => (List.range 2).all fun fh => (List.range 2).all fun c =>
      (List.range 41).all fun maxR =>
        decide (spdR (leftSpeed (216 + m) fh c maxR) ≤ 1)) = true := by
  decide

theorem leftSpeed_spdR_left (s fh c maxR : Nat) (hs : 216 ≤ s) (hs' : s < 256) (hfh : fh ≤ 1)
    (hc : c ≤ 1) (hmR : maxR ≤ 40) : spdR (leftSpeed s fh c maxR) ≤ 1 := by
  have h := leftSpeed_spdR_left_all
  simp only [List.all_eq_true, List.mem_range] at h
  have h2 := h (s - 216) (by omega) fh (by omega) c (by omega) maxR (by omega)
  have hs2 : 216 + (s - 216) = s := by omega
  rw [hs2] at h2
  exact of_decide_eq_true h2

/-- **`rghtFrict_spdR_right`** — decelerating half, rightward entry. -/
theorem rghtFrict_spdR_right (s mf fl fh maxL : Nat) (hs : s ≤ 40) (hfh : fh ≤ 1)
    (hmL : 216 ≤ maxL) (hmL' : maxL < 256) :
    spdR (rghtFrict s mf fl fh maxL).1 ≤ s :=
  rghtSpeed_spdR s fh (if mf < fl then 1 else 0) maxL hs hfh (borrow_le_one mf fl) hmL hmL'

/-- **`rghtFrict_spdR_left`** — decelerating half, leftward entry: no rightward speed appears. -/
theorem rghtFrict_spdR_left (s mf fl fh maxL : Nat) (hs : 216 ≤ s) (hs' : s < 256)
    (hfh : fh ≤ 1) (hmL : 216 ≤ maxL) (hmL' : maxL < 256) :
    spdR (rghtFrict s mf fl fh maxL).1 = 0 :=
  rghtSpeed_spdR_left s fh (if mf < fl then 1 else 0) maxL hs hs' hfh (borrow_le_one mf fl) hmL hmL'

/-- **`leftFrict_spdR_right`** — accelerating half, rightward entry: at most `+2`. -/
theorem leftFrict_spdR_right (s mf fl fh maxR : Nat) (hs : s ≤ 40) (hmf : mf < 256)
    (hfl : fl < 256) (hfh : fh ≤ 1) (hmR : maxR ≤ 40) :
    spdR (leftFrict s mf fl fh maxR).1 ≤ s + 2 :=
  leftSpeed_spdR s fh ((mf + fl) / 256) maxR hs hfh (carry_le_one mf fl hmf hfl) hmR

/-- **`leftFrict_spdR_left`** — accelerating half, leftward entry: at most `1`. -/
theorem leftFrict_spdR_left (s mf fl fh maxR : Nat) (hs : 216 ≤ s) (hs' : s < 256)
    (hmf : mf < 256) (hfl : fl < 256) (hfh : fh ≤ 1) (hmR : maxR ≤ 40) :
    spdR (leftFrict s mf fl fh maxR).1 ≤ 1 :=
  leftSpeed_spdR_left s fh ((mf + fl) / 256) maxR hs hs' hfh (carry_le_one mf fl hmf hfl) hmR

/-- **`accel_step`** — the acceleration lemma.  One frame of `ImposeFriction` raises the
rightward speed byte by at most `2`, for **all** inputs: no hypothesis relates `lrc` to `mf`,
`fl`, or the direction of travel, and `lrc` may be any byte at all (so this covers `L+R` and
every other pad combination). -/
theorem accel_step (s mf lrc fl fh maxL maxR : Nat) (hs : s ≤ 40 ∨ 216 ≤ s) (hs' : s < 256)
    (hmf : mf < 256) (hfl : fl < 256) (hfh : fh ≤ 1) (hmR : maxR ≤ 40)
    (hmL : 216 ≤ maxL) (hmL' : maxL < 256) :
    spdR (imposeFriction s mf lrc fl fh maxL maxR).1 ≤ spdR s + 2 := by
  rcases hs with hs | hs
  · have hsR : spdR s = s := spdR_of_le s hs
    rw [hsR]
    unfold imposeFriction
    split
    · split
      · exact Nat.le_trans (rghtFrict_spdR_right s mf fl fh maxL hs hfh hmL hmL') (by omega)
      · exact leftFrict_spdR_right s mf fl fh maxR hs hmf hfl hfh hmR
    · split
      · rw [spdR_of_le 0 (by decide)]
        omega
      · split
        · exact Nat.le_trans (rghtFrict_spdR_right s mf fl fh maxL hs hfh hmL hmL') (by omega)
        · exact leftFrict_spdR_right s mf fl fh maxR hs hmf hfl hfh hmR
  · have hsR : spdR s = 0 := spdR_of_gt s (by omega)
    rw [hsR]
    unfold imposeFriction
    split
    · split
      · rw [rghtFrict_spdR_left s mf fl fh maxL hs hs' hfh hmL hmL']
        omega
      · exact Nat.le_trans (leftFrict_spdR_left s mf fl fh maxR hs hs' hmf hfl hfh hmR) (by omega)
    · split
      · rw [spdR_of_le 0 (by decide)]
        omega
      · split
        · rw [rghtFrict_spdR_left s mf fl fh maxL hs hs' hfh hmL hmL']
          omega
        · exact Nat.le_trans (leftFrict_spdR_left s mf fl fh maxR hs hs' hmf hfl hfh hmR) (by omega)

/-- **`accel_step_pad`** — the same statement for the *whole ruleset*: `pad` is any of the 256
pad bytes (`R=1 L=2 D=4 U=8 St=0x10 Sel=0x20 B=0x40 A=0x80`).  `ImposeFriction` only ever reads
`Left_Right_Buttons` through the collision mask, i.e. the low two bits `pad &&& 3`, so `L+R`
(`pad &&& 3 = 3`) and `U+D` are both instances. -/
theorem accel_step_pad (pad s mf fl fh maxL maxR : Nat) (_hpad : pad < 256)
    (hs : s ≤ 40 ∨ 216 ≤ s) (hs' : s < 256) (hmf : mf < 256) (hfl : fl < 256)
    (hfh : fh ≤ 1) (hmR : maxR ≤ 40) (hmL : 216 ≤ maxL) (hmL' : maxL < 256) :
    spdR (imposeFriction s mf (pad &&& 3) fl fh maxL maxR).1 ≤ spdR s + 2 :=
  accel_step s mf (pad &&& 3) fl fh maxL maxR hs hs' hmf hfl hfh hmR hmL hmL'

/-! ## The ramp arithmetic -/

/-- Speed upper bound at the end of frame `i` (`1`-based) when the player enters the leg with
`v0` and gains at most `a` per frame. -/
def rampSpeed (v0 a i : Nat) : Nat := v0 + a * i

/-- The sum of `rampSpeed v0 a i` over `i = 1..n`, by recursion (no division). -/
def rampSum (v0 a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rampSum v0 a n + rampSpeed v0 a (n + 1)

/-- Subpixels coverable in `n` frames by a speed ramp starting at `v0` growing by at most `a`. -/
def rampDist (v0 a n : Nat) : Nat := 16 * rampSum v0 a n

/-- **`speed_le_ramp`** — a speed sequence that starts at `v0` and grows by at most `a` per
frame stays under `rampSpeed`. -/
theorem speed_le_ramp (spd : Nat → Nat) (v0 a : Nat) (h0 : spd 0 ≤ v0)
    (hstep : ∀ i, spd (i + 1) ≤ spd i + a) : ∀ n, spd n ≤ rampSpeed v0 a n := by
  intro n
  induction n with
  | zero => simpa [rampSpeed] using h0
  | succ k ih =>
    have h1 := hstep k
    have h2 : rampSpeed v0 a (k + 1) = rampSpeed v0 a k + a := by
      unfold rampSpeed; rw [Nat.mul_succ]; omega
    omega

/-- **`dist_le_ramp`** — if each frame advances by at most `16 · speed` and the speed follows
the ramp, then `n` frames cover at most `rampDist`. -/
theorem dist_le_ramp (pos : Nat → Nat) (spd : Nat → Nat) (v0 a : Nat)
    (h0 : spd 0 ≤ v0) (hstep : ∀ i, spd (i + 1) ≤ spd i + a)
    (hadv : ∀ i, pos (i + 1) ≤ pos i + 16 * spd (i + 1)) :
    ∀ n, pos n ≤ pos 0 + rampDist v0 a n := by
  intro n
  induction n with
  | zero => simp [rampDist]
  | succ k ih =>
    have hspd : spd (k + 1) ≤ rampSpeed v0 a (k + 1) := speed_le_ramp spd v0 a h0 hstep (k + 1)
    have h1 := hadv k
    have h2 : rampDist v0 a (k + 1) = rampDist v0 a k + 16 * rampSpeed v0 a (k + 1) := by
      show 16 * rampSum v0 a (k + 1) = 16 * rampSum v0 a k + 16 * rampSpeed v0 a (k + 1)
      rw [rampSum, Nat.mul_add]
    have h3 : 16 * spd (k + 1) ≤ 16 * rampSpeed v0 a (k + 1) :=
      Nat.mul_le_mul_left 16 hspd
    omega

/-! ## The least frame count: `rampBound` -/

/-- Search for the least `m ≥ m₀` with `256 D ≤ rampDist v0 a m`, with a fuel argument so the
recursion is structural.  If the fuel runs out the current counter is returned; callers pass
enough fuel for the answer they want (`rampBound_le`). -/
def rampBoundFuel : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, m => m
  | fuel + 1, v0, a, D, m =>
    if 256 * D ≤ rampDist v0 a m then m else rampBoundFuel fuel v0 a D (m + 1)

/-- The `v0`-`a` ramp frame count for a distance of `D` pixels, with fuel `D + 2`.  For the
stock game `v0 = 0`, `a = 2` this sums to `2287` over the S2 route — a factor `4.9` *below* the
flat `640`-subpixels-per-frame bound. -/
def rampBound (v0 a D : Nat) : Nat := rampBoundFuel (D + 2) v0 a D 0

/-- **`rampSum_mono`** — the ramp sum grows with the frame count. -/
theorem rampSum_mono (v0 a : Nat) : ∀ m n, m ≤ n → rampSum v0 a m ≤ rampSum v0 a n := by
  intro m n h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ]
    refine Nat.le_trans ih ?_
    show rampSum v0 a (m + j) ≤ rampSum v0 a (m + j) + rampSpeed v0 a (m + j + 1)
    omega

theorem rampDist_mono (v0 a : Nat) {m n : Nat} (h : m ≤ n) :
    rampDist v0 a m ≤ rampDist v0 a n :=
  Nat.mul_le_mul_left 16 (rampSum_mono v0 a m n h)

/-- **`rampBoundFuel_min`** — if the ramp sum for `n` frames already covers `D`, and the search
has not run out of fuel before `n`, then the search returns a counter `≤ n`. -/
theorem rampBoundFuel_min (fuel v0 a D n : Nat) :
    ∀ m, m ≤ n → 256 * D ≤ rampDist v0 a n → n - m < fuel →
      rampBoundFuel fuel v0 a D m ≤ n := by
  induction fuel with
  | zero => intro m _ _ hf; omega
  | succ f ih =>
    intro m hmn hcov hf
    show (if 256 * D ≤ rampDist v0 a m then m else rampBoundFuel f v0 a D (m + 1)) ≤ n
    split
    · omega
    · rename_i hlt
      have hmn' : m < n := by
        rcases Nat.lt_or_ge m n with h | h
        · exact h
        · exfalso
          have := rampDist_mono v0 a h
          omega
      exact ih (m + 1) (by omega) hcov (by omega)

/-- **`rampBound_le`** — the ramp frame count is a lower bound: any run of `n ≤ D + 1` frames
whose distance is compatible with the ramp needs at least `rampBound v0 a D` frames. -/
theorem rampBound_le (v0 a D n : Nat) (hcov : 256 * D ≤ rampDist v0 a n) (hn : n ≤ D + 1) :
    rampBound v0 a D ≤ n :=
  rampBoundFuel_min (D + 2) v0 a D n 0 (Nat.zero_le n) hcov (by omega)

/-! ## Ramp bounds on the S2 route -/

/-- The ramp frame count of a route leg (`v0 = 0`, `a = 2`). -/
def rampLeg (l : Leg) : Nat := rampBound 0 2 (legD l)

set_option maxRecDepth 1000000 in
/-- **`ramp_weaker_than_flat`** — on every leg of the S2 route the ramp bound is `≤` the flat
`640`-subpixel bound, i.e. *replacing* `legBound` by the ramp bound weakens the theorem. -/
theorem ramp_weaker_than_flat :
    (route.map fun l => decide (rampLeg l ≤ legBound l)).all id = true := by decide

set_option maxRecDepth 1000000 in
/-- The ramp bound summed over the route: `2287`, against `routeBound = 11192`. -/
theorem rampTotal_eq : (route.map rampLeg).sum = 2287 := by decide

set_option maxRecDepth 1000000 in
/-- The composed bound these lemmas *cannot* improve: `11192`, the flat-bound total. -/
theorem flatTotal_eq : routeBound = 11192 := by decide

end NesMario.Bounds
