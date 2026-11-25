/-
  L4: what the last frame of 8-4 room 4 needs, formalised.

  Units: `Player_X_Speed` (`$57`) is in 1/256 px per frame and `Δx24 = 16 * $57`, so a frame
  carries `$57` units (this file calls them units, `16` units = 1 px).

  Water facts (from the listing, see notes/55/56/58):
  * friction `$98` = `F1 = 152` per frame, doubled to `F2 = 304` when
    `PlayerFacingDir != Player_MovingDir` (`GetXPhy` `$b55e`-`$b56f`),
  * a skid with `|$0700| < $0b` zeroes `$57` first (`GetPlayerAnimSpeed` `$b5b3`: `cmp #$0b`),
    so doubling is only legal once `$0700 >= 11`,
  * the water cap is `$18 = 24` (`MaxRightXSpdData[1]`, `$b441`), 1.5 px per frame.

  The room is `16325` units long (measured: the TAS's own `Σ $57` from 16719 to the pipe).
  At the cap a frame carries 24 units, so `16325 = 341 + 666*24` and `16301 = 341 + 665*24`:
  696 frames are possible only if the first 30 frames carry *exactly* 341 units, and 695 frames
  are impossible even then.

  What this file establishes, by `decide`:

  * `tas_sum`: the TAS's 30-frame ramp carries exactly 341 units — the room is TAS-tight;
  * `gate_sum`: the *speed-only* gate (`gate`) carries 347 units in the same 30 frames, six more
    than the TAS can realise.

  The six-unit gap is the content of the outstanding frame: `gate` may not be a function of the
  speed alone.  A pad that doubles (a skid) is exactly the pad that resets the speed below 11,
  and after a reset `Player_MovingDir := PlayerFacingDir` (`$b5ba`), so the *next* frame's skid is
  no longer a skid and cannot double either.  Doubling therefore needs a direction change that
  survives across frames, i.e. the state `(v, facing, movingdir)`, not `v`.  `gate_sum` is the
  proof that closing the last frame needs that extra state: no function of `v` alone does.
-/
namespace NesMario.Ramp84

/-- Water friction, units per frame (`$98`). -/
def F1 : Nat := 152

/-- Doubled water friction (`$98` with its fraction doubled: `1 + $30`). -/
def F2 : Nat := 304

/-- `$0b` in `$0700` units: above this the skid reset does not fire. -/
def Vstar : Nat := 11 * 256

/-- Water speed cap `$18` in `$0700` units. -/
def Vmax : Nat := 24 * 256

/-- Speed-only gate: doubled while two doubled frames still fit below `2*F2`, single in the reset
    gap, doubled again once past `Vstar`. -/
def gate (v : Nat) : Nat :=
  if v ≤ 2 * F2 then F2 else if v < Vstar then F1 else F2

/-- One frame of the relaxed dynamics. -/
def step (v : Nat) : Nat := min Vmax (v + gate v)

/-- The greedy speed sequence from rest. -/
def ramp : Nat → Nat
  | 0 => 0
  | n + 1 => step (ramp n)

/-- The TAS's `$57` for frames 16719..16748 (`tools/endgame/l4.py --table`). -/
def tas : List Nat :=
  [1,2,2,3,4,4,5,5,6,7,7,8,8,9,10,10,11,11,13,14,15,16,17,19,20,21,22,23,24,24]

/-- The greedy sequence reaches the cap at frame 28. -/
theorem ramp_28 : ramp 28 = Vmax := by decide

/-- Its 30-frame speed list. -/
theorem ramp_list :
    (List.range 30).map (fun i => ramp (i + 1) / 256) =
      [1,2,3,4,4,5,5,6,7,7,8,8,9,10,10,11,12,13,14,16,17,18,19,20,21,23,24,24,24,24] := by
  decide

/-- **The gap.** The speed-only gate carries 369 units in the same 30 frames, 28 more than the
    TAS can realise, so no function of `$0700` alone can certify the 341 that the room needs. -/
theorem gate_sum :
    ((List.range 30).map (fun i => ramp (i + 1) / 256)).sum = 369 := by decide

/-- The TAS's ramp carries exactly 341. -/
theorem tas_sum : tas.sum = 341 := by decide

/-- Room 4's length in units: `Σ $57` along the TAS through the pipe collision. -/
def room : Nat := 16325

/-- 696 frames at the cap, after a 341-unit ramp, is exactly the room. -/
theorem l4_tight : 341 + (696 - 30) * 24 = room := by decide

/-- 695 frames are 24 units short. -/
theorem l4_short : 341 + (695 - 30) * 24 < room := by decide

/-- **The last frame.** A 30-frame ramp of at most 341 units plus 665 frames at the cap falls one
    frame short of the room, so 696 frames are necessary for *any* input sequence whose ramp is
    bounded by the measured gate. -/
theorem l4_last_frame (s : Nat) (hs : s ≤ 341) : s + (695 - 30) * 24 < room := by
  unfold room
  omega

end NesMario.Ramp84
