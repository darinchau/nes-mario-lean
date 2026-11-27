import NesMario.Endgame.Envelope
import NesMario.Endgame.Horizontal

/-!
  `NesMario/Endgame/Dp.lean` -- the A6a step function: `Horizontal.stepRom` crossed with
  `Vertical`'s vertical model and the foot probe.

  The DP state is the game's own registers: the horizontal latch inputs (`HState`), the vertical
  mover state (`VState`) and the 24-bit position `x`.  `Player_State` (`$001d`) is owned by the
  vertical side (it is what `PlayerBGCollision` writes each frame), so `stepS` feeds it into the
  horizontal latch instead of duplicating it.

  Reading order per frame, following `PlayerCtrlRoutine` / `PlayerMovementSubs`:

  1. `$001d` from the previous frame's collision, `Left_Right_Buttons`/`A_B_Buttons` from the pad.
  2. `stepRom` (`latchRom` `$b51c` + `impose` `$b5cc`), whose third component is the frame's
     `x24` advance `16 * speed'` (`MoveObjectHorizontally` `$bf0f`).
  3. vertical: a jump starts when `A` is newly pressed on the ground (`$b47a`), otherwise gravity
     (`stepAir`); the jump frame itself does not move (the RAM trace of note 97).
  4. the foot probe at the *new* `(x, y)` (`footCells` `$e3a0`), `PlayerBGCollision`'s default
     `state 0 -> 2` (`bgDefault`), then `DoFootCheck` (`landTest`) and `LandPlyr` (`land`).

  The floor is a parameter `F : Nat -> Nat -> UInt8` (buffer column, row) `->` metatile.  That is
  the only data A6a consumes, and it is A4: `notes/96` §6 derives it from the block buffers, the
  room loader will replace it.
-/

namespace NesMario.Endgame

open NesMario
open NesMario.Endgame.Vertical

set_option maxRecDepth 400000

/-- The DP's abstract state: the horizontal latch inputs, the vertical mover, and `x24`. -/
structure S where
  /-- the horizontal registers (`$0057`, `$0400`, `$0033`, `$0045`, `$0700`, `$0705`, ...) -/
  h : HState
  /-- the vertical mover (`$00ce`, `$0433`, `$0416`, `$0709`, `$0706`, `$0708`, ...) -/
  v : VState
  /-- `Player_PageLoc : Player_X_Position : Player_X_MoveForce`, i.e. `x` in `x24` units -/
  x : Nat
deriving DecidableEq, Repr

/-- The cells under the player's feet, in **world** coordinates.

    `Vertical.footCells` returns the *buffer* column (`& 15`), because that is what
    `GetBlockBufferAddr` addresses.  The buffer is a 16-column window that scrolls with the screen,
    so a floor table indexed that way is only meaningful for one screen -- the room spans pages
    16-18.  World addressing drops the `& 15`: the room, not the screen, is the reference, and
    there is no wrap to be careful about. -/
def footOf (F : Nat → Nat → UInt8) (x24 : Nat) (y : Nat) : UInt8 × UInt8 :=
  let px := x24 / 256
  let row := footRow y
  (F ((px + 0x03) / 16) row, F ((px + 0x0c) / 16) row)

/-- One frame of the machine, over the pads the DP explores. -/
def stepS (F : Nat → Nat → UInt8) (p : Nat) (s : S) : S :=
  -- 1. pad and the previous frame's `Player_State`
  let h : HState := { s.h with state := s.v.state, lr := p &&& 3, ab := p &&& 0xf0 }
  -- 2. horizontal
  let ⟨spd', mf', adv⟩ := stepRom h
  let spdI := s8 spd'
  let xabs' := if spdI < 0 then (-spdI).toNat else spdI.toNat
  -- `RunningTimer` `$0705` counts down, refreshed by B with a matching direction
  let rtmr' :=
    if h.lr = h.md ∧ p &&& 0x40 ≠ 0 then 8 else (if 0 < s.h.rtmr then s.h.rtmr - 1 else 0)
  let rspeed' := if h.lr = h.md then xabs' else 0
  let h' : HState := { h with spd := spd', mf := mf', xabs := xabs', rtmr := rtmr',
                               rspeed := rspeed' }
  let x' := ((s.x : Int) + adv).toNat
  -- 3. vertical: jump on a newly pressed A on the ground, else gravity
  let v0 : VState := { s.v with ab := p &&& 0xf0, xabs := xabs' }
  let jump := s.v.state = 0 ∧ p &&& 0x80 ≠ 0 ∧ s.v.abPrev &&& 0x80 = 0
  let v1 := if jump then initJump v0 else stepAir v0
  -- 4. the foot probe, `PlayerBGCollision`'s default, then `DoFootCheck`
  let (footL, footR) := footOf F x' v1.y.toNat
  let v2 := bgDefault v1
  let v3 := match landTest footL footR v2.spd v2.y.toNat with
    | .land => land v2
    | _ => v2
  { h := h', v := { v3 with abPrev := p &&& 0xf0 }, x := x' }

/-- The DP's per-frame `x24` advance, i.e. the `speed` that `Envelope.hstep_of_dp` asks for. -/
def dpSpeed (F : Nat → Nat → UInt8) (p : Nat) (s : S) : Nat :=
  (stepS F p s).x - s.x

/-- The entry state of note 96 §14: `x24 = roomEntryX24`, speed `0`, grounded at `y = 144`. -/
def entryS : S :=
  { h := { spd := 0, mf := 0, facing := 1, md := 0, state := 0, ges := 8, area := 0,
           xabs := 0, rspeed := 0, rtmr := 0, lr := 0, ab := 0, collide := 3 }
    v := { y := 144, yhi := 1, spd := 0, mf := 0, dum := 0, force := 0, forceDown := 0x70,
           state := 0, xabs := 0, ab := 0, abPrev := 0, orig := 0, diff := 1,
           swim := false, whirl := false }
    x := roomEntryX24 }

end NesMario.Endgame
