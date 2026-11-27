# Note 101 — A6a's step function: prerequisites read, skeleton fixed

Status: design + prerequisites. **Not** landed as Lean code, because the step function cannot be
validated without the attested pad sequence inside Lean, and shipping an unvalidated `f` behind
`native_decide` is the one failure mode that would look like progress and not be.

## Prerequisites, confirmed in-tree

* `Horizontal.stepRom (s : HState) : UInt8 × UInt8 × Int` — returns `(spd', mf', 16 * s8 spd')`.
  It reads `spd, mf, facing, md, state, ges, area, xabs, rspeed, rtmr, lr, ab, collide`, so the DP
  has to maintain the auxiliaries itself (`accel_abs.frame` does exactly that, outside `latch`).
* `Vertical.initJump / stepAir / land / landTest / bgDefault / footCells`, `Land := skip | land |
  axe | climb | invisible | impede`; `landTest (footL footR : UInt8) (spd : UInt8) (y : Nat) : Land`
  is the ROM's order already (climb → rising → axe → invisible → nybble `< 5`).
* the auxiliaries the latches need, from `accel_abs.frame` (verbatim rules, now in context):
  `pad := 0` if `yhi ≥ 0xd0`; `jump := (pad & $80) ≠ 0 ∧ state = 0` lifts `state := 1` *before*
  `X_Physics`; `xabs := |s8 spd|`; `rspeed := xabs` if `xabs ≥ $1c`, `0` if `lr = md`, unchanged if
  `(pad & $7f) = 0`; `md := 0` and `spd := 0` if `xabs < $0b` and `lr ≠ md` (ProcSkid); `facing := lr`
  on a ground frame with `lr ≠ 0`; `rtmr := max (rtmr' - 1) 0`.

## The skeleton (next round's first commit)

```lean
abbrev Floor := Nat → Nat → UInt8          -- (col, row) → metatile, from the buffer / parser

structure AState where
  h : HState
  v : VState
  x : Nat                                  -- x24
deriving DecidableEq, Repr

def footMetal (fl : Floor) (x y : Nat) : UInt8 × UInt8 :=
  let (l, r) := Vertical.footCells x y
  (fl l.1 l.2, fl r.1 r.2)

def stepMach (fl : Floor) (a : AState) (pad : Nat) : AState :=
  -- ($b0f9) no input on a death frame; then the jump lift, X_Physics, the vertical mover,
  -- the foot check / landing, and the `PlayerBGCollision` ground default -- in that order.
  sorry
```

`f := stepMach fl`, `speed := fun a => 16 * |s8 a.h.spd|` (the advance `stepRom` returns, as a
`Nat`), `x24 := AState.x`, and `hx : x24 (f a p) = x24 a + speed (f a p)` holds by construction if
`stepMach` adds `adv`.  Then

```lean
theorem a6a : dpCeil (stepMach fl) pads8 entry speed velTab = true := by native_decide
```

## The validation gate (why the skeleton alone is not enough)

A wrong `f` can make `dpCeil` return `true` and silently prove nothing about the machine, and it can
also return `false` for a merely *sloppy* `f`.  The cheap discriminator is the attested trajectory:
run `stepMach` on the TAS's own 279 pads and check the advances are exactly `maxDistY`'s
differences (`velTab`).  If the model reproduces the attested trajectory frame for frame, the
auxiliary-register reconstruction is almost certainly right, because every one of those 279 frames
touches a different latch path (idle ramp, wide `B` adder, the `t≈22` jump, the airborne stretch
`t=34..37`, the `t≈38` hop-cancel).

So the order is: (1) pad list + trajectory check, (2) `dpCeil` under `native_decide`, (3) A4's floor
table verified against the buffer, (4) A1/A5.

## Data needed for (1)

The 279 pads of the axe room (`17588..17866`) as a `List Nat` — recoverable from the FM2 / the CSV
trace with `accel_abs.load_csv()`, i.e. generated, not typed by hand.
