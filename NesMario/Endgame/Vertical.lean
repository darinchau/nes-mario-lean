/-
  The vertical half of the 8-4 axe room, transcribed from the disassembly.

  Every place the ROM writes `Player_Y_Position` in this room is one of three routines; see
  notes/59-final-room-accel.md section 12.1 for the audit.

  * `ImposeGravity` ($b5dd-ish, via `VerticalForce`): 16.8 fixed point, `VerticalForce` is the
    impulse that decays by one per frame, `VerticalForceDown` its floor.
  * `MovePlayerVertically` ($b62e): `y += vy >> 8` with `vy` in `Player_Y_Speed` (signed) and the
    sub-pixel part in `Player_Y_MoveForce` ($0433).
  * `DoFootCheck` ($dcf6): the land rule, `y &&& $f0` plus the low-nybble test, and the snap that
    `PlayerBGCollision` applies.

  The impulse constants are the ones `ProcJumping` ($b4b7) selects by horizontal speed
  (`JumpMForceData` / `JumpYSpdData`), and the fall constants are `FallMForceData` / `FallYSpdData`
  indexed by how fast the player is moving horizontally.
-/

namespace NesMario.Endgame.Vertical

/-- Vertical velocity as a signed 16.8 fixed point pair: `(int, frac)`, `int` in `[-128, 127]`. -/
structure Vel where
  int : Int
  frac : Nat
deriving Repr, DecidableEq

/-- The impulse tables, indexed by the horizontal-speed bucket `jump_index`. -/
def jumpForce : List Nat := [0x04, 0x04, 0x04, 0x04]
def jumpDown  : List Nat := [0x04, 0x04, 0x04, 0x04]
def jumpSpeed : List Nat := [0xD8, 0xE0, 0xE8, 0xF0]   -- signed: -40, -32, -24, -16
def fallForce : List Nat := [0x00, 0x00, 0x00, 0x00]
def fallSpeed : List Nat := [0x02, 0x04, 0x06, 0x08]

/-- `ImposeGravity`: one frame of the impulse decay.  `force` decays towards `down`. -/
def imposeGravity (force down : Nat) (vy : Int) : Nat × Int :=
  if force > down then (force - 1, vy) else (force, vy)

/-- `MovePlayerVertically`: `y += vy` in 16.8, with the fraction carried in `frac`. -/
def moveVertically (y : Nat) (v : Vel) : Nat × Vel :=
  let tot : Int := v.int * 256 + (v.frac : Int)
  let y' : Int := (y : Int) * 256 + tot
  let yNew : Nat := Int.toNat (Int.ediv y' 256)
  let fracNew : Nat := Int.toNat (Int.emod y' 256)
  (yNew, { int := Int.ediv (y' - (yNew : Int) * 256) 256, frac := fracNew })

/-- `DoFootCheck`'s land rule: on a solid cell with `vy >= 0` and low nybble `< 5`, the player is
placed on the block top (`y &&& $f0`) and the vertical velocity is cleared. -/
def landRule (y : Nat) (vy : Int) (solid : Bool) (nybble : Nat) : Option Nat :=
  if solid && decide (0 <= vy) && decide (nybble < 5) then some (y &&& 0xF0) else none

/-- The horizontal-speed bucket `ProcJumping` uses, from `Player_XSpeedAbsolute`. -/
def jumpIndex (xabs : Nat) : Nat :=
  if 25 <= xabs then 0 else if 16 <= xabs then 1 else if 9 <= xabs then 2 else 3

theorem jumpIndex_lt_four (xabs : Nat) : jumpIndex xabs < 4 := by
  unfold jumpIndex
  split <;> split <;> split <;> omega

theorem landRule_snap (y : Nat) (vy : Int) (n : Nat) :
    landRule y vy true n = some (y &&& 0xF0) -> (y &&& 0xF0) &&& 0x0F = 0 := by
  intro h
  unfold landRule at h
  split at h
  · simp at h; subst h; exact Nat.and_zero _
  · simp at h

end NesMario.Endgame.Vertical
