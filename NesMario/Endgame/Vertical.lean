/-
The vertical half of the axe room, transcribed from the ROM.

`NesMario/Endgame/Vertical.lean` used to hold placeholder tables (`jumpForce = [4,4,4,4]`,
`jumpSpeed` = `MaxLeftXSpdData`, `fallForce` all zero, a `landRule` that no ROM path reaches).
This module is the real transcription.  Every routine that can move `Player_Y_Position` ($0CE)
in the final room is here:

* `InitJS` (`$b4a0`) -- the jump frame: `VerticalForce`/`VerticalForceDown`/`Player_Y_Speed`/
  `Player_Y_MoveForce` from the table selected by `Player_XSpeedAbsolute` (`jumpIndex`);
* `JumpSwimSub` (`$b376`) and `FallingSub` (`$b36d`) -- which `VerticalForce` the frame uses
  (the impulse survives while A is held on two consecutive frames or while the player is still
  within `DiffToHaltJump` of the jump origin, otherwise the falling force);
* `MovePlayerVertically` (`$bf4d`) -- `$02 = 4`, the player's vertical speed cap;
* `ImposeGravity` (`$bfd7`) -- the 16.8 mover, including the borrow correction `$07` that
  `tools/endgame/vertical.py` omits;
* `PlayerBGCollision` (`$dc64`) -- the state default (`0 -> 2`, "set fall") that makes the foot
  cell load-bearing on every ground frame;
* `DoFootCheck` (`$dcf6`) and `LandPlyr` (`$dd44`) -- the foot probes, the climb/axe/coin tests,
  the `y &&& $0f < 5` rule, and the snap.

Tables are pinned to their ROM bytes by `decide` theorems (`jumpMForce_rom` and friends), so a
typo in a table fails the build instead of drifting.

See notes/96-final-room-assumption-ledger.md (A3) and notes/97-vertical-model.md.
-/

namespace NesMario.Endgame.Vertical

-- The domain checks below replay thousands of mover steps in the kernel.
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-! ### Bytes -/

/-- Two's-complement interpretation of a byte (`Player_Y_Speed`). -/
def s8 (b : UInt8) : Int :=
  if b.toNat < 128 then (b.toNat : Int) else (b.toNat : Int) - 256

/-- A byte from an integer, masking to eight bits. -/
def b8 (i : Int) : UInt8 := UInt8.ofNat (i % 256).toNat

theorem s8_range (b : UInt8) : -128 ≤ s8 b ∧ s8 b ≤ 127 := by
  unfold s8
  have hb : (b.toNat : Int) ≤ 255 := by
    have := b.toNat_lt
    omega
  have hb0 : (0 : Int) ≤ (b.toNat : Int) := by omega
  split <;> omega

/-! ### The impulse tables

`$b424 JumpMForceData`, `$b42b FallMForceData`, `$b432 PlayerYSpdData`,
`$b439 InitMForceData`, seven entries each: the jump index is `0-4` for dry jumps and
`5-6` for swimming (`5`) and whirlpools (`6`). -/

/-- `JumpMForceData` (`$b424`): the upward impulse per frame. -/
def jumpMForce : Nat → Nat
  | 0 => 0x20
  | 1 => 0x20
  | 2 => 0x1e
  | 3 => 0x28
  | 4 => 0x28
  | 5 => 0x0d
  | _ => 0x04

/-- `FallMForceData` (`$b42b`): the impulse once the jump is released. -/
def fallMForce : Nat → Nat
  | 0 => 0x70
  | 1 => 0x70
  | 2 => 0x60
  | 3 => 0x90
  | 4 => 0x90
  | 5 => 0x0a
  | _ => 0x09

/-- `PlayerYSpdData` (`$b432`): the vertical speed the jump starts with (`$fc = -4`). -/
def playerYSpd : Nat → UInt8
  | 0 => 0xfc
  | 1 => 0xfc
  | 2 => 0xfc
  | 3 => 0xfb
  | 4 => 0xfb
  | 5 => 0xfe
  | _ => 0xff

/-- `InitMForceData` (`$b439`): the sub-pixel part the jump starts with. -/
def initMForce : Nat → UInt8
  | 5 => 0x80
  | _ => 0

theorem jumpMForce_rom : (List.range 7).map jumpMForce = [0x20, 0x20, 0x1e, 0x28, 0x28, 0x0d, 0x04] := by
  decide

theorem fallMForce_rom : (List.range 7).map fallMForce = [0x70, 0x70, 0x60, 0x90, 0x90, 0x0a, 0x09] := by
  decide

theorem playerYSpd_rom : (List.range 7).map playerYSpd = [0xfc, 0xfc, 0xfc, 0xfb, 0xfb, 0xfe, 0xff] := by
  decide

theorem initMForce_rom : (List.range 7).map initMForce = [0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x00] := by
  decide

/-! ### The jump index (`$b4bb`) -/

/-- `$b4bb-$b4d1`: `Player_XSpeedAbsolute` selects the arc, one `iny` per threshold passed. -/
def jumpIndex (xabs : Nat) : Nat :=
  (if 0x09 ≤ xabs then 1 else 0) + (if 0x10 ≤ xabs then 1 else 0) +
    (if 0x19 ≤ xabs then 1 else 0) + (if 0x1c ≤ xabs then 1 else 0)

theorem jumpIndex_le_four (xabs : Nat) : jumpIndex xabs ≤ 4 := by
  unfold jumpIndex; split <;> split <;> split <;> split <;> omega

theorem jumpIndex_0 (h : _root_.Not (0x09 ≤ 1)) : jumpIndex 1 = 0 := by
  unfold jumpIndex; simp [h]

/-! ### The state -/

/-- The RAM the vertical routines read.  `pos` is the 16-bit `Y_HighPos:Y_Position` pair. -/
structure VState where
  /-- `Player_Y_Position` `$00ce` -/
  y : UInt8
  /-- `Player_Y_HighPos` `$00b5` -/
  yhi : UInt8
  /-- `Player_Y_Speed` `$009f` -/
  spd : UInt8
  /-- `Player_Y_MoveForce` `$0433` -/
  mf : UInt8
  /-- `Player_YMF_Dummy` `$0416` -/
  dum : UInt8
  /-- `VerticalForce` `$0709` -/
  force : UInt8
  /-- `VerticalForceDown` `$070a` -/
  forceDown : UInt8
  /-- `Player_State` `$001d`: `0` ground, `1` jumping, `2` falling, `3` climbing -/
  state : Nat
  /-- `Player_XSpeedAbsolute` `$0700` -/
  xabs : Nat
  /-- `A_B_Buttons` `$000a` -/
  ab : Nat
  /-- `PreviousA_B_Buttons` `$000d` -/
  abPrev : Nat
  /-- `JumpOrigin_Y_Position` `$0708` (low byte only; the ROM's test is 8-bit) -/
  orig : UInt8
  /-- `DiffToHaltJump` `$0706` -/
  diff : UInt8
  /-- `SwimmingFlag` `$0704` -/
  swim : Bool
  /-- `Whirlpool_Flag` `$047d` -/
  whirl : Bool
deriving DecidableEq, Repr

/-- The 16-bit vertical position. -/
def VState.pos (s : VState) : Nat := s.y.toNat + 256 * s.yhi.toNat

/-! ### The jump frame -/

/-- `InitJS` (`$b4a0`): the registers a jump starts with.  `Player_State` becomes `1`,
`DiffToHaltJump` is `1`, and the impulse tables are indexed by `jumpIndex` (or `5`/`6` in
water). -/
def initJump (s : VState) : VState :=
  let k := if s.swim then (if s.whirl then 6 else 5) else jumpIndex s.xabs
  { s with
    dum := 0
    mf := initMForce k
    orig := s.y
    diff := 1
    state := 1
    force := UInt8.ofNat (jumpMForce k)
    forceDown := UInt8.ofNat (fallMForce k)
    spd := playerYSpd k }

theorem initJump_state (s : VState) : (initJump s).state = 1 := rfl

/-- The dry-jump speeds sit in `[-5, -1]`: indices `3` and `4` (the fast arcs, selected at
`Player_XSpeedAbsolute ≥ $19`) start at `$fb = -5`, the others at `$fc = -4`. -/
theorem playerYSpd_bounds (k : Nat) (h : k ≤ 4) :
    -5 ≤ s8 (playerYSpd k) ∧ s8 (playerYSpd k) ≤ -1 := by
  obtain rfl | rfl | rfl | rfl | rfl := (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4)
  all_goals decide

/-- The jump's speed is the table byte, so a dry jump starts inside `[-5, -1]` (and a fast jump
inside `[-5, -5]`, i.e. exactly `$fb`). -/
theorem initJump_spd (s : VState) (h : s.swim = false) :
    -5 ≤ s8 (initJump s).spd ∧ s8 (initJump s).spd ≤ -1 := by
  have hk := jumpIndex_le_four s.xabs
  unfold initJump
  rw [h]
  simp only [Bool.false_eq_true, ite_false]
  exact playerYSpd_bounds _ hk

/-! ### Which force the frame runs with -/

/-- `JumpSwimSub` (`$b376`) and `FallingSub` (`$b36d`): the `VerticalForce` the frame is moved
with.  Ground frames never reach the vertical mover, so `state = 0` is not consulted; a falling
player always takes `VerticalForceDown`; a jumping one keeps the impulse while A is held on two
consecutive frames, or while the player has risen less than `DiffToHaltJump` since the jump
origin (the ROM's `sbc`/`cmp`/`bcc` is 8-bit, hence the `% 256`). -/
def forceOf (s : VState) : UInt8 :=
  if s.state = 2 then s.forceDown
  else if s8 s.spd < 0 then
    if s.ab &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 ≠ 0 then s.force
    else if ((s.orig.toNat + 256 - s.y.toNat) % 256) < s.diff.toNat then s.force
    else s.forceDown
  else s.forceDown

/-- A falling player (`state = 2`) always uses the falling force. -/
theorem forceOf_fall (s : VState) (h : s.state = 2) : forceOf s = s.forceDown := by
  unfold forceOf; simp [h]

/-! ### `ImposeGravity` -/

/-- `ImposeGravity` (`$bfd7`) as `MovePlayerVertically` (`$bf4d`) runs it for the player:
`$00 = VerticalForce`, `$02 = 4` (the vertical speed cap).

The ROM's order matters: the dummy byte absorbs `Player_Y_MoveForce` first and *its* carry feeds
the position add; the position add is an 8-bit `adc` of the **unsigned** speed byte, and its
carry goes to the high byte together with `$07`, which is `$ff` when the speed is negative -- the
6502 borrow.  (Reading the position add as signed is equivalent; reading the *carry* as signed
overflow is not: `y = 240`, `speed = $fb` carries, `y = 4`, `speed = $fb` borrows.)

Then the force is added to the fraction, *its* carry to the speed, and the speed is clamped to
`$02 = 4` with the fraction cleared. -/
def imposeGravity (s : VState) : VState :=
  let t := s.dum.toNat + s.mf.toNat                 -- dummy += mf
  let dum := UInt8.ofNat (t % 256)
  let c1 := t / 256
  let u := s.spd.toNat + s.y.toNat + c1             -- y += speed + carry (8-bit)
  let y := UInt8.ofNat (u % 256)
  let c2 := u / 256
  let hiAdj := if s8 s.spd < 0 then 255 else 0      -- $07
  let yhi := UInt8.ofNat ((s.yhi.toNat + c2 + hiAdj) % 256)
  let t2 := s.mf.toNat + s.force.toNat              -- mf += force, speed += carry
  let mf := UInt8.ofNat (t2 % 256)
  let spd := UInt8.ofNat ((s.spd.toNat + t2 / 256) % 256)
  if 4 ≤ s8 spd ∧ 0x80 ≤ mf.toNat then
    { s with y, yhi, spd := 4, mf := 0, dum }
  else
    { s with y, yhi, spd, mf, dum }

/-! ### One airborne frame -/

/-- One frame for a player off the ground: the force rule, then the mover. -/
def stepAir (s : VState) : VState := imposeGravity { s with force := forceOf s }

theorem stepAir_fall (s : VState) (h : s.state = 2) :
    stepAir s = imposeGravity { s with force := s.forceDown } := by
  unfold stepAir; rw [forceOf_fall s h]

/-! ### The foot probes (`BlockBufferCollision` `$e3f0`) -/

/-- `BlockBufferAdderData` (`$e3ad`): the three adder bases (small, swimming, big/crouching). -/
def adderBase : Nat → Nat
  | 0 => 0x00
  | 1 => 0x07
  | _ => 0x0e

/-- `BlockBuffer_X_Adder` (`$e3b0`), 28 bytes: three base blocks of seven, then one more. -/
def xAdder : List Nat :=
  [0x08, 0x03, 0x0c, 0x02, 0x02, 0x0d, 0x0d,
   0x08, 0x03, 0x0c, 0x02, 0x02, 0x0d, 0x0d,
   0x08, 0x03, 0x0c, 0x02, 0x02, 0x0d, 0x0d,
   0x08, 0x00, 0x10, 0x04, 0x14, 0x04, 0x04]

/-- `BlockBuffer_Y_Adder` (`$e3cc`), 28 bytes, same layout. -/
def yAdder : List Nat :=
  [0x04, 0x20, 0x20, 0x08, 0x18, 0x08, 0x18,
   0x02, 0x20, 0x20, 0x08, 0x18, 0x08, 0x18,
   0x12, 0x20, 0x20, 0x18, 0x18, 0x18, 0x18,
   0x18, 0x14, 0x14, 0x06, 0x06, 0x08, 0x10]

theorem xAdder_rom : xAdder = [0x08, 0x03, 0x0c, 0x02, 0x02, 0x0d, 0x0d,
   0x08, 0x03, 0x0c, 0x02, 0x02, 0x0d, 0x0d,
   0x08, 0x03, 0x0c, 0x02, 0x02, 0x0d, 0x0d,
   0x08, 0x00, 0x10, 0x04, 0x14, 0x04, 0x04] := rfl

theorem yAdder_rom : yAdder = [0x04, 0x20, 0x20, 0x08, 0x18, 0x08, 0x18,
   0x02, 0x20, 0x20, 0x08, 0x18, 0x08, 0x18,
   0x12, 0x20, 0x20, 0x18, 0x18, 0x18, 0x18,
   0x18, 0x14, 0x14, 0x06, 0x06, 0x08, 0x10] := rfl

/-- **The foot probes do not depend on the adder base.**  `BlockBufferColli_Feet` (`$e3e8`) is
`iny` twice into the base block, and entries `base+1` / `base+2` are `($03,$20)` / `($0c,$20)`
for the small, swimming and big bases alike: the feet are always read at `x+3` and `x+$0c`, one
row at `y+$20`.  (The head adders *do* differ, `$04`/`$02`/`$12`.) -/
theorem footAdder_rom :
    [0, 7, 14].map (fun b => ((xAdder.getD (b + 1) 0, yAdder.getD (b + 1) 0),
                              (xAdder.getD (b + 2) 0, yAdder.getD (b + 2) 0)))
      = [((3, 32), (12, 32)), ((3, 32), (12, 32)), ((3, 32), (12, 32))] := by
  decide

/-- The column a foot probe reads: `x + adder` with the page carry folded into the low bit,
which `GetBlockBufferAddr` uses to pick `Block_Buffer_1` or `_2`; the column within the buffer is
`(x + adder) & $0f`. -/
def footCol (x : Nat) (add : Nat) : Nat := (x + add) % 256

/-- The row a foot probe reads: `((y + $20) & $f0) - $20`, the buffer's row offset. -/
def footRow (y : Nat) : Nat := ((y + 0x20) &&& 0xf0) - 0x20

/-- The left and right foot cells of a player at `(x, y)`: always `(x+3, y+$20)` and
`(x+$0c, y+$20)`, for every adder base. -/
def footCells (x y : Nat) : (Nat × Nat) × (Nat × Nat) :=
  ((footCol x 0x03, footRow y), (footCol x 0x0c, footRow y))

/-! ### The land test (`DoFootCheck` `$dcf6`) -/

/-- `ClimbMTileUpperExt` (table at `$df96`): climbable iff the metatile is `≤` the entry selected
by its top two bits. -/
def climbUpper : Nat → Nat
  | 0 => 0x24
  | 1 => 0x6d
  | 2 => 0x8a
  | _ => 0xc6

/-- `CheckForClimbMTiles` (`$df9d`). -/
def isClimb (m : Nat) : Bool := m ≤ climbUpper (m &&& 0xc0) >>> 6

theorem climbUpper_rom : [climbUpper 0, climbUpper 1, climbUpper 2, climbUpper 3]
    = [0x24, 0x6d, 0x8a, 0xc6] := by decide

/-- What `DoFootCheck` does with the first non-empty foot metatile. -/
inductive Land where
  /-- nothing under the feet: no landing (`DoPlayerSideCheck`) -/
  | skip
  /-- `LandPlyr` `$dd44` -/
  | land
  /-- `HandleAxeMetatile` -/
  | axe
  /-- a climbable tile: no landing, the player grabs it (`$dd20 bcs`) -/
  | climb
  /-- a hidden coin block (`$5f`) or 1-up (`$60`): no landing -/
  | invisible
  /-- `ImpedePlayerMove`: solid but overshot by 5 or more -/
  | impede
deriving DecidableEq, Repr

/-- `DoFootCheck` (`$dcf6`), in the ROM's order: the first non-empty of (left, right) is the
metatile under test; a climbable tile skips; a rising player skips; the axe fires before the
nybble test; hidden coin blocks skip; and only a low nybble `< 5` lands. -/
def landTest (footL footR : UInt8) (spd : UInt8) (y : Nat) : Land :=
  if footL.toNat == 0 then
    (if footR.toNat == 0 then .skip
     else if isClimb footR.toNat then .climb
     else if s8 spd < 0 then .skip
     else if footR.toNat == 0xc5 then .axe
     else if footR.toNat == 0x5f ∨ footR.toNat == 0x60 then .invisible
     else if y % 16 < 5 then .land else .impede)
  else
    (if isClimb footL.toNat then .climb
     else if s8 spd < 0 then .skip
     else if footL.toNat == 0xc5 then .axe
     else if footL.toNat == 0x5f ∨ footL.toNat == 0x60 then .invisible
     else if y % 16 < 5 then .land else .impede)

/-- `LandPlyr` (`$dd44`): snap the low nybble, clear the vertical velocity, set `state = 0`. -/
def land (s : VState) : VState :=
  { s with y := s.y &&& 0xf0, spd := 0, mf := 0, state := 0 }

theorem land_snap (s : VState) : (land s).y &&& 0x0f = 0 := by
  unfold land
  simp [UInt8.and_assoc, show (0xf0 : UInt8) &&& 0x0f = 0 from rfl]

theorem land_state (s : VState) : (land s).state = 0 := rfl

/-! ### The state default (`PlayerBGCollision` `$dc64`) -/

/-- `PlayerBGCollision`'s default: an on-ground player whose foot cell is empty is set to the
falling state (`SetFallS`), so *every* ground frame re-probes the surface under the feet. -/
def bgDefault (s : VState) : VState :=
  if s.state = 0 then { s with state := 2 } else s

theorem bgDefault_ground (s : VState) (h : s.state = 0) : (bgDefault s).state = 2 := by
  unfold bgDefault; simp [h]

/-! ### Cross-check value

The Python model (`tools/endgame/vertical.py`) and the DP (`notes/scratch/floor_lab.py`) compute
the same one-frame map; `tools/endgame/xcheck_vertical.py` walks the domain below through
`vertical.vstep` with the same checksum, and prints this number.  Both sides must agree.
-/

/-- One mover step on the byte tuple `(y, yhi, spd, mf, dum)` with a given force. -/
def moverTuple (y yhi spd mf dum force : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let s : VState :=
    { y := UInt8.ofNat y, yhi := UInt8.ofNat yhi, spd := UInt8.ofNat spd,
      mf := UInt8.ofNat mf, dum := UInt8.ofNat dum, force := UInt8.ofNat force,
      forceDown := 0x28, state := 2, xabs := 0, ab := 0, abPrev := 0, orig := 0,
      diff := 1, swim := false, whirl := false }
  let r := imposeGravity s
  (r.y.toNat, r.yhi.toNat, r.spd.toNat, r.mf.toNat, r.dum.toNat)

/-- The domain: the states the mover can see in the axe room and at the vertical speed cap. -/
def moverDomain : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  (List.range 5).flatMap fun y =>
    [96, 128, 144, 176, 240].flatMap fun yhi =>
      ([252, 253, 254, 255, 0, 1, 2, 3, 4].flatMap fun spd =>
        [0, 64, 128, 192, 240, 255].flatMap fun mf =>
          [0, 128].flatMap fun dum =>
            [0x1e, 0x20, 0x28, 0x70, 0x90].map fun force => (yhi, y, spd, mf, dum, force))

/-- The 16-bit position of a `(y, yhi)` pair. -/
def posOf (y yhi : Nat) : Nat := y + 256 * yhi

/-- **The mover is a 16-bit addition.**  Over the whole domain, the position advances by the
signed speed plus the dummy carry, modulo `2^16` -- machine-checked, so the `$07` borrow
correction and the carry treatment cannot be off by one anywhere the room can reach. -/
theorem moverDomain_pos :
    moverDomain.all (fun q =>
      let (yhi, y, spd, mf, dum, force) := q
      let r := moverTuple y yhi spd mf dum force
      let p0 : Int := (posOf y yhi : Int)
      let p1 : Int := (posOf r.1 r.2.1 : Int)
      let adv : Int := s8 (UInt8.ofNat spd) + (if 256 ≤ dum + mf then 1 else 0)
      decide ((p1 - p0) % 65536 = adv % 65536)) = true := by
  decide

/-- Checksum over `moverDomain`, in the same shape as `Horizontal.crossCheck`. -/
def crossCheck : Int :=
  moverDomain.foldl (fun acc q =>
    let (yhi, y, spd, mf, dum, force) := q
    let r := moverTuple y yhi spd mf dum force
    let v := r.1 + 256 * r.2.1 + 65536 * r.2.2.1 + 16777216 * r.2.2.2.1
    (acc * 31 + (v % 1000003) + 7) % 2147483647) 1

#eval moverDomain.length
#eval crossCheck

end NesMario.Endgame.Vertical
