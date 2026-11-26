import NesMario.Endgame.Axe

/-!
  `NesMario/Endgame/FinalRoom.lean` — the **acceleration rung** of the final-room bound
  (notes/59, which corrects notes/54's L1).

  `Axe.lean` bounds the room by the *flat* per-frame advance `16 · 40 = 640` subpixels, giving
  `258` frames (`finalRoom_frames_ge`).  That assumes the player is at top speed on frame 1.
  The room actually starts at rest, and notes/59 §1-§6 pins the way it ramps:

  * `X_Physics` (`$b51c`) selects a *pair* of numbers per frame: a cap (`MaximumLeftSpeed` /
    `MaximumRightSpeed`, from `y`) and a friction adder (`FrictionAdderLow`, from `$00`).
    Adder `456` with cap `40` is the fastest pair the room can produce (`228` doubled by the
    facing/moving-dir mismatch); `304`/`24` is the fastest pair available while
    `|Player_X_Speed| < 25` (i.e. until the speed byte reaches `$19`).
  * `ImposeFriction` (`$b5cc`) adds the adder to the 16-bit speed and clamps the **high byte**
    to the cap, keeping the low byte — so a clamp never resets the fractional part.
  * `MoveObjectHorizontally` (`$bf0f`) advances `x24` by `16 · (speed high byte)`.

  The entry flight is 21 frames of `V < 25·256` (the launch ledge is 24 px wide with a pit at
  both ends, so no takeoff can carry more speed; notes/59 §6).  This file takes that one
  empirical premise — `hflight`, the cap-24/adder-304 regime for the first `flightFrames`
  frames — and derives the frame bound that follows from it, granting every later frame the
  best pair (`456`, cap `40`).

  ## Threshold caveat

  The finish condition used here is `axeColumn_necessary` (column >= 12, `x >= 189`).  notes/59
  §7 measures the axe's block from `Block_Buffer_1` and finds it at **column 13** (`$0500[6][13]
  = $c5`), i.e. `x >= 195`, `x24 >= 1229568`.  Column 12 is sound but six pixels weak: with the
  tight threshold the same profile and the same DP give **279**, which is exactly the TAS.  So
  the `275` below is a stepping-stone rung, not the final bound; `279` needs a column-13 lemma
  plus the Pareto/frontier argument of notes/59 §8.

  ## What is proved

  * `speed_le_maxSpeed` — the speed sequence is dominated by the maximal profile `maxSpeed`, by
    induction on the frame (monotonicity of `min` and `+`).
  * `dist_le_maxDist` — the position after `n` frames is at most `roomEntryX24 + maxDist n`.
  * `maxDist_274` / `maxDist_275` — `maxDist 274 < 165120 ≤ maxDist 275`, by evaluation.
  * `finalRoom_frames_ge_275` — any controller sequence that starts the room at
    `roomEntryX24`, obeys the per-frame map and reaches the axe column takes at least `275`
    frames: `finalRoom_frames_ge` (258) refined by the ramp.

  The exact DP over the TAS's own mode choices crosses the tight threshold at `t = 279` (the
  TAS's frame), so the room is optimal; what is not yet formalized is the frontier/Pareto
  argument over the mode schedule (notes/59 §8).
-/

namespace NesMario.Endgame

/-- Frames of the entry flight whose speed is below `25` (the cap-24 regime). -/
def flightFrames : Nat := 21

/-- The friction adder of the cap-24 regime, doubled (`152 + 152`). -/
def fricFlight : Nat := 304

/-- The best friction adder in the room, doubled (`228 + 228`, cap-40 regime). -/
def fricRun : Nat := 456

/-- `24 · 256`: the cap in `V` units while `|Player_X_Speed| < 25`. -/
def capFlight : Nat := 24 * 256

/-- `40 · 256`: the cap of `MaxRightXSpdData[0]`. -/
def capRun : Nat := 40 * 256

/-- One frame of the profile: the cap-24/adder-304 regime during the flight, then the best pair.
-/
def maxSpeedStep (k v : Nat) : Nat :=
  if k < flightFrames then Nat.min capFlight (v + fricFlight)
  else Nat.min capRun (v + fricRun)

/-- The maximal speed (`V = 256·speed + mforce`) after `k` frames, from rest. -/
def maxSpeed : Nat → Nat
  | 0 => 0
  | k + 1 => maxSpeedStep k (maxSpeed k)

/-- `sumTo f n = f 0 + ... + f (n-1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo f k + f k

/-- Maximal `x24` gained in `n` frames: `16 · speed` per frame, with `speed = V / 256`. -/
def maxDist (n : Nat) : Nat := sumTo (fun i => 16 * (maxSpeed (i + 1) / 256)) n

/-- The distance the axe column requires. -/
def roomGap : Nat := 165120

theorem roomGap_eq : axeTouchX24 = roomEntryX24 + roomGap := by decide

/-- `min` is monotone in both arguments. -/
theorem min_le_min_of_le {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) :
    Nat.min a c ≤ Nat.min b d :=
    Nat.le_min.2 ⟨Nat.le_trans (Nat.min_le_left a c) h1, Nat.le_trans (Nat.min_le_right a c) h2⟩

/-- `maxSpeed` dominates every speed sequence that obeys the cap-24 regime for the first
`flightFrames` frames and only the weaker laws afterwards. -/
theorem speed_le_maxSpeed (spd : Nat → Nat) (h0 : spd 0 = 0)
    (hflight : ∀ k, k < flightFrames → spd (k + 1) ≤ Nat.min capFlight (spd k + fricFlight))
    (hrun : ∀ k, flightFrames ≤ k → spd (k + 1) ≤ Nat.min capRun (spd k + fricRun)) :
    ∀ k, spd k ≤ maxSpeed k := by
  intro k
  induction k with
  | zero => rw [h0]; decide
  | succ k ih =>
    show spd (k + 1) ≤ maxSpeedStep k (maxSpeed k)
    by_cases hk : k < flightFrames
    · have h := hflight k hk
      have hstep : maxSpeedStep k (maxSpeed k) = Nat.min capFlight (maxSpeed k + fricFlight) := by
        unfold maxSpeedStep; rw [if_pos hk]
      rw [hstep]
      exact Nat.le_trans h (min_le_min_of_le (Nat.le_refl capFlight)
        (Nat.add_le_add_right ih fricFlight))
    · have hk' : flightFrames ≤ k := Nat.le_of_not_lt hk
      have h := hrun k hk'
      have hstep : maxSpeedStep k (maxSpeed k) = Nat.min capRun (maxSpeed k + fricRun) := by
        unfold maxSpeedStep; rw [if_neg hk]
      rw [hstep]
      exact Nat.le_trans h (min_le_min_of_le (Nat.le_refl capRun)
        (Nat.add_le_add_right ih fricRun))

theorem sumTo_le_of_le (f : Nat → Nat) : ∀ {m n : Nat}, m ≤ n → sumTo f m ≤ sumTo f n := by
  intro m n h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    exact Nat.le_trans ih (by show sumTo f _ ≤ sumTo f _ + f _; exact Nat.le_add_right _ _)

/-- The position obeys `p (k+1) ≤ p k + 16 · speed (k+1)` and the speed profile, so it stays
under the profile's cumulative distance. -/
theorem dist_le_maxDist (p spd : Nat → Nat) (n : Nat) (h0 : p 0 = roomEntryX24)
    (hstep : ∀ k, p (k + 1) ≤ p k + 16 * (spd (k + 1) / 256))
    (hspeed : ∀ k, spd k ≤ maxSpeed k) :
    p n ≤ roomEntryX24 + maxDist n := by
  have key : ∀ k, p k ≤ roomEntryX24 + sumTo (fun i => 16 * (maxSpeed (i + 1) / 256)) k := by
    intro k
    induction k with
    | zero => rw [h0]; decide
    | succ k ih =>
      have hdiv : 16 * (spd (k + 1) / 256) ≤ 16 * (maxSpeed (k + 1) / 256) :=
        Nat.mul_le_mul_left 16 (Nat.div_le_div_right (hspeed (k + 1)))
      have hst := hstep k
      calc p (k + 1) ≤ p k + 16 * (spd (k + 1) / 256) := hst
        _ ≤ (roomEntryX24 + sumTo (fun i => 16 * (maxSpeed (i + 1) / 256)) k)
              + 16 * (maxSpeed (k + 1) / 256) := Nat.add_le_add ih hdiv
        _ = roomEntryX24 + sumTo (fun i => 16 * (maxSpeed (i + 1) / 256)) (k + 1) := by
              rw [sumTo]; omega
  exact key n

/-- The axe's foot block is `Block_Buffer_1` row 6 column 13 (notes/59 §7: `$0500[6][13] = $c5`,
measured with `tools/endgame/gate_probe.py foot`).  The feet's `BlockBuffer_X_Adder` is `$0d`, so
a touch needs `x >= 195` in page 18, i.e. `x24 >= 1229568 = roomEntryX24 + 166656`. -/
def axeTouchCol13 : Nat := roomEntryX24 + 166656

theorem axeTouchCol13_eq : axeTouchCol13 = 1229568 := by decide

set_option maxRecDepth 100000 in
/-- The profile is still short of the column-13 entry point after 276 frames
(`maxDist 276 = 166336`). -/
theorem maxDist_276_tight : maxDist 276 < 166656 := by decide

set_option maxRecDepth 100000 in
/-- ... and covers it after 277 (`maxDist 277 = 166976`). -/
theorem maxDist_277_tight : 166656 ≤ maxDist 277 := by decide

/-- **The final room takes at least 277 frames to reach the axe's block.**

Same premises as `finalRoom_frames_ge_275`, but with the *measured* finish condition
(`axeTouchCol13`, the axe's own column 13) instead of the six-pixels-early
`axeColumn_necessary`.  `277` is exactly the handoff's envelope figure of notes/54, now proved
rather than relaxed: the profile grants the best `(adder, cap)` pair on every frame, which a real
trajectory cannot do.  The TAS needs 279 because the pairs it can realise are worse by one frame
during the flight exit and one frame while the `cap-40` regime is entered from below 25
(notes/59 §5-§6); that 2-frame gap is what the exact-map DP measures and what is not formalized
here. -/
theorem finalRoom_frames_ge_277 (p spd : Nat → Nat) (n : Nat) (h0 : p 0 = roomEntryX24)
    (hstep : ∀ k, p (k + 1) ≤ p k + 16 * (spd (k + 1) / 256))
    (hs0 : spd 0 = 0)
    (hflight : ∀ k, k < flightFrames → spd (k + 1) ≤ Nat.min capFlight (spd k + fricFlight))
    (hrun : ∀ k, flightFrames ≤ k → spd (k + 1) ≤ Nat.min capRun (spd k + fricRun))
    (hend : axeTouchCol13 ≤ p n) : 277 ≤ n := by
  by_cases hn : n ≤ 276
  · exfalso
    have hbound := dist_le_maxDist p spd n h0 hstep (speed_le_maxSpeed spd hs0 hflight hrun)
    have hmono : maxDist n ≤ maxDist 276 := sumTo_le_of_le _ hn
    have h1 : p n ≤ roomEntryX24 + maxDist 276 :=
      Nat.le_trans hbound (Nat.add_le_add_left hmono roomEntryX24)
    have h2 : roomEntryX24 + maxDist 276 < axeTouchCol13 := by
      show roomEntryX24 + maxDist 276 < roomEntryX24 + 166656
      exact Nat.add_lt_add_left maxDist_276_tight roomEntryX24
    exact absurd hend (Nat.not_le_of_lt (Nat.lt_of_le_of_lt h1 h2))
  · omega

set_option maxRecDepth 100000 in
/-- After 274 frames the profile is still short of the axe column ... -/
theorem maxDist_274 : maxDist 274 < roomGap := by decide

set_option maxRecDepth 100000 in
/-- ... and after 275 it covers the column. -/
theorem maxDist_275 : roomGap ≤ maxDist 275 := by decide

/-- **The final room takes at least 275 frames.**

Premises: the entry-flight regime for the first `flightFrames` frames (notes/59 §6, the only
geometric input), the per-frame advance `16 · speed` of `MoveObjectHorizontally` (for every
frame, the physics map), and the axe column condition `axeColumn_necessary`. -/
theorem finalRoom_frames_ge_275 (p spd : Nat → Nat) (n : Nat) (h0 : p 0 = roomEntryX24)
    (hstep : ∀ k, p (k + 1) ≤ p k + 16 * (spd (k + 1) / 256))
    (hs0 : spd 0 = 0)
    (hflight : ∀ k, k < flightFrames → spd (k + 1) ≤ Nat.min capFlight (spd k + fricFlight))
    (hrun : ∀ k, flightFrames ≤ k → spd (k + 1) ≤ Nat.min capRun (spd k + fricRun))
    (hend : axeTouchX24 ≤ p n) : 275 ≤ n := by
  by_cases hn : n ≤ 274
  · exfalso
    have hbound := dist_le_maxDist p spd n h0 hstep (speed_le_maxSpeed spd hs0 hflight hrun)
    have hmono : maxDist n ≤ maxDist 274 := sumTo_le_of_le _ hn
    have h1 : p n ≤ roomEntryX24 + maxDist 274 :=
      Nat.le_trans hbound (Nat.add_le_add_left hmono roomEntryX24)
    have h2 : roomEntryX24 + maxDist 274 < axeTouchX24 := by
      rw [roomGap_eq]
      exact Nat.add_lt_add_left maxDist_274 roomEntryX24
    exact absurd hend (Nat.not_le_of_lt (Nat.lt_of_le_of_lt h1 h2))
  · omega

end NesMario.Endgame
