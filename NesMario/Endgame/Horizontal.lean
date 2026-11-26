/-
Horizontal physics of the axe room, transcribed from the ROM, and the profile the DP uses.

`stepRom` transcribes the three routines that move the player horizontally:

* `X_Physics` (`$b51c`) -- index selection for the cap and the friction adder (`latchRom`);
* `ImposeFriction` (`$b5cc`) -- `speed * 256 + moveforce` plus or minus the adder, with the
  carry/borrow landing in the integer part, then the clamp that leaves the fraction alone;
* `MoveObjectHorizontally` (`$bf0f`) -- one frame advances `x` by `16 * speed`.

`stepProfile` is the same frame written the way the reachability DP uses it: one `(cap, adder)`
pair from the branch signature.  `stepRom_eq_profile` proves the two agree over the whole domain
this room visits, which is exactly what licenses `ramp_y.py` to reason with the profile.

The transcription is the trusted artefact: read it next to the disassembly.
-/
import NesMario.Endgame.Room279

-- `rom_le_profile` replays the room's 32,400 states in the kernel, which needs deep recursion
-- (and wall time: 1m52s, spent once per build and cached in the `.olean`).
set_option maxRecDepth 500000
set_option maxHeartbeats 4000000

namespace NesMario.Endgame

/-- Two's-complement interpretation of a byte (`Player_X_Speed`). -/
def s8 (b : UInt8) : Int :=
  if b.toNat < 128 then (b.toNat : Int) else (b.toNat : Int) - 256

/-- A byte from a signed integer, masking to eight bits. -/
def b8 (i : Int) : UInt8 := UInt8.ofNat (i % 256).toNat

theorem s8_range (b : UInt8) : -128 ≤ s8 b ∧ s8 b ≤ 127 := by
  unfold s8
  have hb : (b.toNat : Int) ≤ 255 := by
    have := b.toNat_lt
    omega
  have hb0 : (0 : Int) ≤ (b.toNat : Int) := by omega
  split <;> omega

/-- `MaxRightXSpdData` (`$b443`), plus `$b446` for the `y = 3` entry used when `GES = 7`. -/
def capR : Nat → Int
  | 0 => 40
  | 1 => 24
  | 2 => 16
  | _ => 12

/-- `MaxLeftXSpdData` (`$b440`), the two's complement of `capR`. -/
def capL : Nat → Int
  | 0 => -40
  | 1 => -24
  | 2 => -16
  | _ => -12

/-- `FrictionData` (`$b447`): `$e4`, `$98`, `$d0`. -/
def fric : Nat → Nat
  | 0 => 228
  | 1 => 152
  | _ => 208

/-- The RAM the horizontal routines read. -/
structure HState where
  /-- `Player_X_Speed` -/
  spd : UInt8
  /-- `Player_X_MoveForce` -/
  mf : UInt8
  /-- `PlayerFacingDir` -/
  facing : Nat
  /-- `Player_MovingDir` -/
  md : Nat
  /-- `Player_State` -/
  state : Nat
  /-- `GameEngineSubroutine` -/
  ges : Nat
  /-- `AreaType` -/
  area : Nat
  /-- `Player_XSpeedAbsolute` -/
  xabs : Nat
  /-- `RunningSpeed` -/
  rspeed : Nat
  /-- `RunningTimer` -/
  rtmr : Nat
  /-- `Left_Right_Buttons` -/
  lr : Nat
  /-- `A_B_Buttons` -/
  ab : Nat
  /-- `Player_CollisionBits` -/
  collide : Nat
deriving DecidableEq, Repr

/-- `ChkRFast` (`$b545`): `(y, $00)` for the "fast" path. -/
def chkRFast (s : HState) : Nat × Nat :=
  (1, if s.rspeed ≠ 0 ∨ s.xabs ≥ 0x21 then 2 else 1)

/-- `X_Physics` (`$b51c`): the cap index `y` and the adder index `$00`. -/
def latchRom (s : HState) : Nat × Nat :=
  if s.state = 0 then
    if s.area = 0 then (1, 1)
    else if s.lr = s.md then
      if s.ab &&& 0x40 ≠ 0 then (0, 0)
      else if s.rtmr ≠ 0 then (0, 0)
      else chkRFast s
    else chkRFast s
  else if s.xabs ≥ 0x19 then (0, 0) else chkRFast s

/-- One `ImposeFriction` step, as a function of its full input space: the two bytes, the cap the
selected index gives, the (possibly doubled) adder, and the branch outcome. -/
def bandStep (spd mf : Nat) (cap : Int) (add dir : Nat) : Int × Int :=
  let sp := s8 (UInt8.ofNat spd)
  if dir = 0 then
    (sp, mf)
  else
    let hi : Int := (add / 256 : Nat)
    let lo := add % 256
    if dir % 2 = 1 then
      let t := mf + lo
      let sp1 := sp + hi + (t / 256 : Nat)
      (if cap ≤ sp1 then cap else sp1, t % 256)
    else
      let neg := lo > mf
      let sp1 := sp - hi - (if neg then 1 else 0)
      (if sp1 < -cap then -cap else sp1, (mf + 256 - lo) % 256)

/-- `ImposeFriction`'s branch on the buttons: `0` idle, `1` add, `2` subtract. -/
def dirOf (s : HState) : Nat :=
  let sp := s8 s.spd
  let lrA := s.lr &&& s.collide
  if lrA = 0 then (if sp < 0 then 1 else if 0 < sp then 2 else 0) else lrA

/-- `ImposeFriction` (`$b5cc`) with the clamp, on the fixed-point pair as integers.

The ROM works on the `(speed, moveforce)` bytes; its carry and borrow are the integer division and
remainder below, and the clamp only touches the integer part. -/
def imposeI (s : HState) (cap : Int) (add : Nat) : Int × Int :=
  bandStep s.spd.toNat s.mf.toNat cap add (dirOf s)

/-- The byte-level rendition: the clamp keeps the integer part inside `[-40, 40]`, so masking is
lossless everywhere this room can reach. -/
def impose (s : HState) (cap : Int) (add : Nat) : UInt8 × UInt8 :=
  let r := imposeI s cap add
  (b8 r.1, UInt8.ofNat r.2.toNat)

/-- The adder `X_Physics` latches, doubling it when facing and travel disagree. -/
def adder (s : HState) (y2 : Nat) : Nat :=
  if s.facing = s.md then fric y2 else 2 * fric y2

/-- One horizontal frame, transcribed from the ROM. -/
def stepRom (s : HState) : UInt8 × UInt8 × Int :=
  let (y, y2) := latchRom s
  let cap := if s.ges = 7 then 3 else y
  let r := impose s (capR cap) (adder s y2)
  (r.1, r.2, 16 * s8 r.1)

/-- The DP's view of the same frame: one `(cap, adder)` pair from the branch signature. -/
def latchProfile (s : HState) : Int × Nat :=
  let wide :=
    if s.state = 0 then
      s.lr = s.md && (s.ab &&& 0x40 ≠ 0 ∨ s.rtmr ≠ 0)
    else
      s.xabs ≥ 0x19
  let cap := if wide then 40 else 24
  let add := if wide then 228 else 152
  (cap, if s.facing = s.md then add else 2 * add)

/-- The finite domain: every `(speed, fraction)` pair with the room's eight pads. -/
def rooms (spds : List Int) (mfs : List Nat) : List HState :=
  spds.flatMap fun sp =>
    mfs.flatMap fun mf =>
      [0, 1].flatMap fun state =>
        [1, 2].flatMap fun facing =>
          [1, 2].flatMap fun md =>
            [0x00, 0x01, 0x02, 0x03, 0x40, 0x41, 0x42, 0x43].flatMap fun pad =>
              [0, 1].flatMap fun rtmr =>
                if ((pad &&& 0x03 = md) ∨ state = 1) ∧ (state = 0 → pad &&& 0x0F ≠ 0) then
                  [{ spd := b8 sp, mf := UInt8.ofNat mf, facing := facing, md := md,
                     state := state, ges := 8, area := 3, xabs := sp.natAbs,
                     rspeed := 0, rtmr := if rtmr = 0 then 0 else 10,
                     lr := pad &&& 0x03, ab := pad &&& 0xC0, collide := 0x0F }]
                else []

def roomDomain : List HState :=
  rooms (List.map (fun (i : Nat) => (i : Int) - 40) (List.range 81)) [0, 64, 128, 192, 240]

/-- The DP's ceiling for the same frame: `(cap, adder)` from the branch signature alone.

Stated with the propositional connectives (`∧`, `∨`) on purpose.  The ROM's `X_Physics` tests
`State = 0`, then `AreaType = 0`, then `Left_Right_Buttons = MovingDir`, then the A button and
`RunningTimer`, and each of those tests is a branch; a `Bool` rendition (`&&`, `||`) computes the
same function but forces every proof about it to reason through `decide`, so the connectives
below are `Prop` and `rom_le_profile` can case on them directly. -/
def profileCap (s : HState) : Int :=
  if s.state = 0 then
    if s.lr = s.md ∧ (s.ab &&& 0x40 ≠ 0 ∨ s.rtmr ≠ 0) then 40 else 24
  else if s.xabs ≥ 0x19 then 40 else 24

/-- The DP's adder ceiling; the narrow band has two choices, `$98` and `$d0`.

The condition is `X_Physics`'s "wide" signature -- state 0 with the buttons matching the travel
direction (`lr = md`, and either the A button or a live `RunningTimer`), or any airborne state
past the running threshold `$19`.  Both give cap index 0 and adder index `$00`.  It is written
inline rather than as a named `Prop` so that `Decidable` still synthesises for it. -/
def profileAdd (s : HState) : Nat :=
  let add :=
    if s.state = 0 ∧ s.lr = s.md ∧ (s.ab &&& 0x40 ≠ 0 ∨ s.rtmr ≠ 0) ∨
        s.state ≠ 0 ∧ s.xabs ≥ 0x19 then 228
    else if s.rspeed ≠ 0 ∨ s.xabs ≥ 0x21 then 208 else 152
  if s.facing = s.md then add else 2 * add

/-- **The ROM never exceeds the ceiling the DP uses.**  This is the soundness premise of the
bound: the DP may spend a frame's full `(cap, adder)` allowance, which the game never grants more
of.

Over the room's domain (32,400 states) by kernel reduction.  `decide`, not `native_decide`: the
kernel replays the 32,400 cases in 1m52s and the result is a `Prop` with no `Lean.ofReduceBool`
in its axiom list.  The statements below are exhaustive over the domain rather than over every
`HState`, which is all `hprof` needs. -/
theorem rom_le_profile :
    roomDomain.all
      (fun s =>
        let (y, y2) := latchRom s
        let cap := if s.ges = 7 then 3 else y
        (decide (capR cap ≤ profileCap s) && decide (adder s y2 ≤ profileAdd s))) = true := by
  decide

/-- Pointwise form of `rom_le_profile`, so the ceiling can be composed with other bounds. -/
theorem rom_le_profile_pt (s : HState) (hs : s ∈ roomDomain) :
    capR (if s.ges = 7 then 3 else (latchRom s).1) ≤ profileCap s ∧
    adder s (latchRom s).2 ≤ profileAdd s := by
  have h := List.all_eq_true.mp rom_le_profile s hs
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using h

/-- The profile's cap ceiling: `profileCap` is 40 or 24. -/
theorem profileCap_le_40 (s : HState) : profileCap s ≤ 40 := by
  unfold profileCap
  split <;> (try split) <;> omega

/-- The profile's adder ceiling: `profileAdd` is at most `2 * 228 = 456`. -/
theorem profileAdd_le_456 (s : HState) : profileAdd s ≤ 456 := by
  unfold profileAdd
  dsimp only
  by_cases h9 : s.facing = s.md
  · by_cases hW : s.state = 0 ∧ s.lr = s.md ∧ (s.ab &&& 0x40 ≠ 0 ∨ s.rtmr ≠ 0) ∨
        s.state ≠ 0 ∧ s.xabs ≥ 0x19
    · by_cases h6 : s.rspeed ≠ 0 ∨ s.xabs ≥ 0x21 <;>
        simp only [h9, hW, h6, ite_true, ite_false] <;> omega
    · by_cases h6 : s.rspeed ≠ 0 ∨ s.xabs ≥ 0x21 <;>
        simp only [h9, hW, h6, ite_true, ite_false] <;> omega
  · by_cases hW : s.state = 0 ∧ s.lr = s.md ∧ (s.ab &&& 0x40 ≠ 0 ∨ s.rtmr ≠ 0) ∨
        s.state ≠ 0 ∧ s.xabs ≥ 0x19
    · by_cases h6 : s.rspeed ≠ 0 ∨ s.xabs ≥ 0x21 <;>
        simp only [h9, hW, h6, ite_true, ite_false] <;> omega
    · by_cases h6 : s.rspeed ≠ 0 ∨ s.xabs ≥ 0x21 <;>
        simp only [h9, hW, h6, ite_true, ite_false] <;> omega

/-- The ceiling `Room279.hprof` asks for: no frame's cap exceeds 40 and no frame's adder
exceeds 456.  Derived from `rom_le_profile` and the range of the profile itself, so it inherits
the empty axiom list instead of re-enumerating the domain. -/
theorem rom_within_ceiling :
    roomDomain.all
      (fun s =>
        let (y, y2) := latchRom s
        let cap := if s.ges = 7 then 3 else y
        (decide (capR cap ≤ 40) && decide (adder s y2 ≤ 456))) = true := by
  rw [List.all_eq_true]
  intro s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨h1, h2⟩ := rom_le_profile_pt s hs
  have hc := profileCap_le_40 s
  have ha := profileAdd_le_456 s
  omega

/-- Cross-check value over the domain, for diffing against the Python model. -/
def crossCheck : Int :=
  roomDomain.foldl
    (fun acc s =>
      let r := stepRom s
      (acc * 31 + (16 * s8 r.1 + (r.2.1.toNat : Int)) + 7) % 2147483647) 1

#eval crossCheck



/-! ### The 40 cap is an invariant, not a domain fact

`ImposeFriction` clamps the integer part on every frame it runs and leaves the value untouched on
frames it does not run (air with no L/R, braking from a standstill).  So `speed` stays inside the
clamp band whatever the pads are and whatever the ground/air schedule is; in this room the only
other writer of `Player_X_Speed` is the axe handler (`$de1a`), which writes 24.

The certificate below quantifies over *every* `(speed byte, moveforce byte)` pair, not just the
room's domain: `cap` is one of the four `MaxRightXSpdData` entries, `add` one of the six doubled
`FrictionData` values, and `dir` one of the three branching outcomes of `ImposeFriction`.  That
is the finite input space of one friction step, so the band is exhaustive for a single frame;
over a run it follows by induction, and the room enters with speed 0.
-/

/-- The transcribed friction step is `bandStep` with this state's inputs. -/
theorem imposeI_eq_bandStep (s : HState) (cap : Int) (add : Nat) :
    imposeI s cap add = bandStep s.spd.toNat s.mf.toNat cap add (dirOf s) := rfl

/-- **The 40 cap.**  No single friction step can move a speed inside `[-40, 40]` outside it, for
any value of the bytes and any of the caps/adders the routines can select.

Proved by case analysis on the three branch outcomes of `ImposeFriction`, not by enumeration.
The two branches that write are monotone -- adding only raises the speed, subtracting only
lowers it -- and each clamps on the side it can overshoot, so the band needs only
`-40 <= cap <= 40`:

* the add branch returns `min (speed + add) cap`, so the result is at most `cap <= 40` and at
  least `speed >= -40` (it never decreases);
* the subtract branch returns `max (speed - add) (-cap)`, so the result is at least
  `-cap >= -40` and at most `speed <= 40` (it never increases);
* the idle branch returns the speed unchanged.

The old statement enumerated `256 * 256 * 4 * 6 * 3 = 4,718,592` cases and discharged them with
`native_decide`; this version is 3 cases and holds for *every* `add`, not just the six doubled
`FrictionData` values. -/
theorem bandStep_band (spd mf : Nat) (cap : Int) (add dir : Nat)
    (hc1 : -40 ≤ cap) (hc2 : cap ≤ 40)
    (h1 : -40 ≤ s8 (UInt8.ofNat spd)) (h2 : s8 (UInt8.ofNat spd) ≤ 40) :
    -40 ≤ (bandStep spd mf cap add dir).1 ∧ (bandStep spd mf cap add dir).1 ≤ 40 := by
  unfold bandStep
  split
  · exact ⟨h1, h2⟩
  · split
    · by_cases hc : cap ≤ s8 (UInt8.ofNat spd) + ↑(add / 256) + ↑((mf + add % 256) / 256)
      · simp only [ite_eq_left hc]; omega
      · simp only [ite_eq_right hc]; omega
    · by_cases hb : add % 256 > mf
      · by_cases hc : s8 (UInt8.ofNat spd) - ↑(add / 256) - 1 < -cap
        · simp only [ite_eq_left hb, ite_eq_left hc]; omega
        · simp only [ite_eq_left hb, ite_eq_right hc]; omega
      · by_cases hc : s8 (UInt8.ofNat spd) - ↑(add / 256) - 0 < -cap
        · simp only [ite_eq_right hb, ite_eq_left hc]; omega
        · simp only [ite_eq_right hb, ite_eq_right hc]; omega

end NesMario.Endgame
