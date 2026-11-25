/-
  The room-4 ramp as a finite automaton, and its 30-frame optimum.

  `speed84.py` (tools/endgame/model84.py) measures that one frame of 8-4 room 4 is fully
  described by four bytes: `$57` (speed, clamped to <= 24), `$0705` (its fraction), `$45`
  (moving direction) and `$33` (facing).  Three rules, each verified against single emulated
  steps at W16719-W16737 and reproduced for all 30 frames of the TAS ramp:

  * a real skid (a held direction against the motion, at speed < 11) zeroes the speed and the
    frame advances 0;
  * friction is added only when a direction is held, and doubled exactly when the *frame-start*
    facing differs from the moving direction;
  * the clamp to `MaximumRightSpeed` touches `$57` only, so the pair can sit at 24 + f/256, but
    the level advances by 16*$57.

  The DP below expands this automaton over the four direction pads.  All pads are mapped to
  "accelerate right" (a left pad from rest is modelled as a rightward kick), so the DP is an
  over-approximation of what the game can do and its maximum is a valid upper bound.
-/
namespace NesMario.L4DP

structure St where
  s : Nat      -- $57, 0 .. 24
  f : Nat      -- $0705, 0 .. 255
  md : Nat     -- $45
  face : Nat   -- $33
  deriving DecidableEq, Repr

def F1 : Nat := 152
def F2 : Nat := 304

/-- One frame: the state and the distance the level advances (16*$57', i.e. `$57'` in units). -/
def step (x : St) (pad : Nat) : St × Nat :=
  let v0 := x.s * 256 + x.f
  let d := pad % 4
  let moving := v0 != 0
  let against := decide (d = 3 ∧ moving) ∨ decide (d = 2 ∧ moving)
  let v1 := if against ∧ v0 < 11 * 256 then 0 else v0
  let v2 := if d = 0 then v1 else v1 + (if x.face = x.md then F1 else F2)
  let f2 := v2 % 256
  let s2 := if v2 / 256 > 24 then 24 else v2 / 256
  let face2 := if d = 0 then x.face else d
  let md2 := if s2 * 256 + f2 > 0 then 1 else x.md
  ({ s := s2, f := f2, md := md2, face := face2 }, s2)

def pads : List Nat := [0, 1, 2, 3]

/-- One DP layer: every state/pad pair, keeping only the best score per state. -/
def merge (acc : List (St × Nat)) (e : St × Nat) : List (St × Nat) :=
  match acc.find? (fun p => p.1 = e.1) with
  | some p => if p.2 < e.2 then acc.map (fun q => if q.1 = e.1 then e else q) else acc
  | none => acc ++ [e]

def expand (xs : List (St × Nat)) : List (St × Nat) :=
  (xs.flatMap (fun p => pads.map (fun k =>
    let r := step p.1 k
    (r.1, p.2 + r.2)))).foldl merge []

def dp : Nat → List (St × Nat)
  | 0 => [({ s := 0, f := 0, md := 0, face := 1 }, 0)]
  | k + 1 => expand (dp k)

def dpMax (k : Nat) : Nat := (dp k).foldl (fun m p => max m p.2) 0

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
/-- The 30-frame ramp optimum: the TAS's own 341 is the maximum, so room 4 cannot reach the
    pipe sooner than it does. -/
theorem l4_dp_max : dpMax 30 = 341 := by decide

end NesMario.L4DP
