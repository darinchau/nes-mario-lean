/-
  # The §7 two-regime split of `hprof` is one frame short

  Note 96 §7 proposed to discharge `hprof` as a 24-frame vertical prefix (where only `|V| < 25`
  is possible) followed by a `y`-free cap phase, using the two regimes

    `|V| ≤ 24`, adder `≤ 304`   for the first 24 frames,
    `|V| ≤ 40`, adder `≤ 456`   afterwards.

  Both regimes are sound consequences of `Horizontal.rom_le_profile`, and the whole shape is a
  1-dimensional recurrence, so it is decidable.  This file runs it and shows the result: with a
  24-frame prefix the profile reaches the axe column at `t = 278`, i.e. it only reproves the `278`
  rung of `NesMario/Endgame/FinalRoom.lean`; with a 25-frame prefix it reaches at `t = 279`, but a
  25-frame prefix is *not* sound (the fastest trajectory is already at `V = 26` by `t = 24`).

  Conclusion (note 98): A6 cannot be a two-regime profile.  The cap phase has to carry the
  alternating `+1 / +2` speed ramp that `X_MoveForce` produces (`456 = 1·256 + 200`, so the carry
  fires every other frame), which is what `maxDistY` already encodes frame by frame.
-/
import NesMario.Endgame.Horizontal

namespace NesMario.Endgame

open NesMario

set_option maxRecDepth 400000

/-- Speed ceiling and adder of the prefix regime (§7). -/
def preCap : Nat := 24 * 256
def preAdd : Nat := 304
/-- Speed ceiling and adder of the cap regime (§7). -/
def postCap : Nat := 40 * 256
def postAdd : Nat := 456
/-- The axe column, relative to the room entry (`Room279.roomGap13`). -/
def gateGap : Nat := 166656

/-- The §7 profile: `pre` prefix frames under `(preCap, preAdd)`, then `(postCap, postAdd)`.
    `prof pre k` is `(speed, distance)` after `k` frames. -/
def prof (pre : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 =>
    let s := (prof pre k).1
    let x := (prof pre k).2
    let v := if k < pre then min preCap (s + preAdd) else min postCap (s + postAdd)
    (v, x + 16 * (v / 256))

/-- The profile's distance after `k` frames. -/
def profD (pre k : Nat) : Nat := (prof pre k).2

-- The numbers the note quotes.
example : profD 24 277 = 166208 := by decide
example : profD 24 278 = 166848 := by decide
example : profD 25 278 = 166592 := by decide
example : profD 25 279 = 167232 := by decide
example : profD 0 277 = 170240 := by decide

/-- A 24-frame prefix crosses before `t = 279`: the split cannot give 279. -/
theorem prof24_crosses_278 : gateGap ≤ profD 24 278 := by decide

/-- Only a 25-frame prefix makes the profile cross exactly at `t = 279`. -/
theorem prof25_crosses_279 : profD 25 278 < gateGap ∧ gateGap ≤ profD 25 279 := by decide

end NesMario.Endgame
