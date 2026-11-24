/-
# `NesMario.Bounds.Physics` — extracted horizontal physics, and the per-frame advance bound

This file extracts, as pure functions over the bytes they read, the two horizontal-physics
routines that determine *how fast the player can move right*, cites the ROM addresses they come
from, and proves the per-frame bound on the advance of the player's x position.

## Cited ROM code (`decompiled.html`; text copy `.cache/smb.asm`)

`MoveObjectHorizontally` (`$bf0f`–`$bf4c`), reached from `MovePlayerHorizontally` (`$bf09`) for
object slot 0 (the player, `x = 0`):

```
bf0f  lda SprObject_X_Speed,x      ; $0057 for the player
bf11  asl a (x4)                   ; A = (s << 4) & $ff   == 16 * (s % 16)     -> "lo"
bf15  sta $01
bf17  lda SprObject_X_Speed,x
bf19  lsr a (x4)                   ; A = s >>> 4          (0 .. 15)
bf1d  cmp #$08
bf1f  bcc SaveXSpd
bf21  ora #$F0                     ; negative speed: A |= $f0
bf23  SaveXSpd: sta $00            ; "hi" pixel adder
bf25  ldy #$00
bf27  cmp #$00
bf29  bpl UseAdder
bf2b  dey                          ; y = $ff  <=> hi >= $80  <=> signed speed < 0
bf2c  UseAdder: sty $02            ; "pd" page adder ($00 / $ff)
bf2e  lda SprObject_X_MoveForce,x  ; $0400: position subpixel of the player
bf31  clc
bf32  adc $01
bf33  sta SprObject_X_MoveForce,x  ; M' = (M + lo) & $ff, carry c
bf37  lda #$00
bf39  rol a
bf3b  pha                          ; push c
bf3c  ror a                        ; A = c
bf3d  lda Player_X_Position,x      ; $0086
bf3f  adc $00
bf40  sta Player_X_Position,x      ; X' = (X + hi + c) & $ff, carry c2
bf42  lda Player_PageLoc,x         ; $006d
bf44  adc $02
bf45  sta Player_PageLoc,x         ; P' = (P + pd + c2) & $ff
bf48  pla
bf49  clc
bf4a  adc $00                      ; A = c + hi   (stored in Player_X_Scroll $0709)
bf4c  ExXMove: rts
```

One frame of horizontal movement therefore adds the 24-bit quantity
`pd * 65536 + hi * 256 + lo` to the 24-bit position `P * 65536 + X * 256 + M`, with
`lo = 16 * (s % 16)`, `hi = s / 16` (`s < 128`) or `s / 16 + 240` (`s >= 128`), `pd = 0` / `255`.
By `quad_fwd`/`quad_bwd` below that quantity is `16 * s` for `s < 128` and
`2^24 - (4096 - 16 * s)` for `s >= 128`, i.e. **the 24-bit x position advances by exactly
`16 * sigma` subpixels per frame, where `sigma` is the signed `Player_X_Speed` byte**
(`pos24 / 256` is the absolute x coordinate in pixels). Note the position subpixel is `$0400`
(`SprObject_X_MoveForce`), *not* `$0705` (`Player_X_MoveForce`, the velocity fraction used by
`ImposeFriction`).

`ImposeFriction` (`$b5cc`–`$b623`), called with `A = Left_Right_Buttons` (`$000c`) from `GndMove`
(`$b363`) and `LRAir` (`$b3ac`):

```
b5cc  and Player_CollisionBits     ; $0490
b5cf  cmp #$00
b5d1  bne JoypFrict
b5d3  lda Player_X_Speed           ; $0057
b5d6  beq SetAbsSpd
b5d8  bpl RghtFrict                ; speed > 0
b5da  bmi LeftFrict                ; speed < 0
b5dc  JoypFrict: lsr a             ; carry = bit0 of (buttons & collision bits)
b5dd  bcc RghtFrict
b5de  LeftFrict:                   ; M += FrictionAdderLow, speed += FrictionAdderHigh + c
b5e2  adc FrictionAdderLow         ; $0702
b5e5  sta Player_X_MoveForce       ; $0705
b5e9  adc FrictionAdderHigh        ; $0701
b5ec  sta Player_X_Speed
b5ef  cmp MaximumRightSpeed        ; $0456
b5f1  bmi XSpdSign                 ; keep if signed(speed) < MaximumRightSpeed
b5f3  lda MaximumRightSpeed
b5f5  sta Player_X_Speed           ; else clamp
b5f7  jmp SetAbsSpd
b5fb  RghtFrict:                   ; M -= FrictionAdderLow, speed -= FrictionAdderHigh + borrow
b60c  cmp MaximumLeftSpeed         ; $0450
b60e  bpl XSpdSign                 ; keep if signed(speed) >= MaximumLeftSpeed
b60f  lda MaximumLeftSpeed
b611  sta Player_X_Speed           ; else clamp
b614  jmp SetAbsSpd
b617  XSpdSign: cmp #$00
b619  bpl SetAbsSpd
b61a  eor #$ff
b61c  clc
b61d  adc #$01                     ; A = -speed  (two's complement)
b620  SetAbsSpd: sta Player_XSpeedAbsolute   ; $0700
b623  rts
```

`GetXPhy` (`$b55e`–`$b58b`) fills `MaximumLeftSpeed`, `MaximumRightSpeed`, `FrictionAdderLow`,
`FrictionAdderHigh` from the tables at `$b440` (reproduced as `maxLeftTable`, `maxRightTable`,
`frictionTable` below), doubling the friction adder when `PlayerFacingDir` (`$0033`) differs from
`Player_MovingDir` (`$0045`) — the skid case.

## Scope of what is proven

The theorems in this file are unconditional statements about the extracted functions. Turning them
into a *time* bound on playing a level additionally assumes (`notes/38-lower-bounds.md`):
no wall clip / out-of-bounds ejection, no wrong warp, no pipe-free area skip, no ACE, and the
signed speed stays within `[-40, 40]` (which is what `ImposeFriction`'s clamp enforces, see
`friction_keeps_abs_le_40`, and which is measured to hold on every frame of the HappyLee TAS).
-/
namespace NesMario.Bounds

/-! ## The extracted primitives -/

/-- `$bf11`: `asl` ×4 of the speed byte, i.e. `16 * (s % 16)`: the subpixel adder. -/
def mfLo (s : Nat) : Nat := 16 * s % 256

/-- `$bf17`–`$bf21`: the pixel adder `hi` (high nibble, sign-extended). -/
def velHi (s : Nat) : Nat := if s / 16 < 8 then s / 16 else s / 16 + 0xF0

/-- `$bf25`–`$bf2c`: the page adder `pd` (`$00` / `$ff`). -/
def pageAdder (s : Nat) : Nat := if s / 16 < 8 then 0 else 0xFF

/-- A 24-bit position split into its three ROM bytes. -/
structure P3 where
  page : Nat
  x : Nat
  mf : Nat
  /-- carry out of the page byte (0 or 1) -/
  carry : Nat

/-- The 24-bit `.position` of the player's x axis, `Player_PageLoc : Player_X_Position : M`;
`pos24 / 256` is the absolute x coordinate in pixels (subpixel = `$0400`). -/
def pos24 (page x mf : Nat) : Nat := page * 65536 + x * 256 + mf

/-- Three-byte addition with carries — the shape of `$bf2e`–`$bf45`. -/
def add24 (page x mf a b c : Nat) : P3 :=
  let t := mf + c
  let t2 := x + b + t / 256
  let t3 := page + a + t2 / 256
  ⟨t3 % 256, t2 % 256, t % 256, t3 / 256⟩

/-- `MoveObjectHorizontally` `$bf0f` as a pure function of the speed byte and the player's
`(page, x, mf)` triple. -/
def moveObjectHorizontally (s page x mf : Nat) : P3 :=
  add24 page x mf (pageAdder s) (velHi s) (mfLo s)

/-- The 24-bit x position after one frame of `MovePlayerHorizontally`. -/
def movePos (s page x mf : Nat) : Nat :=
  let r := moveObjectHorizontally s page x mf
  pos24 r.page r.x r.mf

/-- The value `$bf4a` leaves in `A` (`Player_X_Scroll` `$0709`): `(carry of M) + hi`. -/
def xScroll (s mf : Nat) : Nat := ((mf + mfLo s) / 256 + velHi s) % 256

/-- Signed interpretation of a byte, in `[-128, 127]`. -/
def signed (b : Nat) : Int := if b < 128 then (b : Int) else (b : Int) - 256

/-- Absolute value of the signed interpretation of a byte. -/
def absSpd (b : Nat) : Nat := if b < 128 then b else 256 - b

/-- The byte-level `cmp`/`bmi` semantics of the 6502: the N flag is bit 7 of `(a - b) % 256`. -/
def cmpNeg (a b : Nat) : Bool := 128 ≤ (a + 256 - b) % 256

/-- The speed byte produced by the `RghtFrict` half of `ImposeFriction` (`$b5fb`–`$b617`):
`M -= FrictionAdderLow`, `speed -= FrictionAdderHigh + borrow`, then `cmp MaximumLeftSpeed`,
`bpl XSpdSign` -- the clamp `speed := MaximumLeftSpeed` is executed only when the N flag of
`speed - MaximumLeftSpeed` is **set** (the `bpl` jumps past the clamp otherwise). The left-friction
half (`$b5e6`) has the opposite polarity (`bmi`), so the two halves are the easiest place to get the
model wrong; both were found wrong once and fixed only because the ROM gate (§3.3) caught it. -/
def rghtSpeed (s fh b maxL : Nat) : Nat :=
  if 128 ≤ ((s + 256 - fh - b) % 256 + 256 - maxL) % 256 then maxL
  else (s + 256 - fh - b) % 256

/-- The speed byte produced by the `LeftFrict` half (`$b5de`–`$b5f2`): `M += FrictionAdderLow`,
`speed += FrictionAdderHigh + carry`, then `cmp MaximumRightSpeed`, `bmi XSpdSign` -- i.e. the
clamp to `MaximumRightSpeed` happens exactly when `speed - MaximumRightSpeed` has bit 7 clear. -/
def leftSpeed (s fh c maxR : Nat) : Nat :=
  if 128 ≤ ((s + fh + c) % 256 + 256 - maxR) % 256 then (s + fh + c) % 256 else maxR

/-- `RghtFrict` as a pure function: `(speed', moveForce', |speed'|)`. -/
def rghtFrict (s mf fl fh maxL : Nat) : Nat × Nat × Nat :=
  let v := rghtSpeed s fh (if mf < fl then 1 else 0) maxL
  (v, (mf + 256 - fl) % 256, absSpd v)

/-- `LeftFrict` as a pure function: `(speed', moveForce', |speed'|)`. -/
def leftFrict (s mf fl fh maxR : Nat) : Nat × Nat × Nat :=
  let t := mf + fl
  let v := leftSpeed s fh (t / 256) maxR
  (v, t % 256, absSpd v)

/-- `ImposeFriction` `$b5cc` as a pure function of the bytes it reads:
`s` = `Player_X_Speed` `$0057`, `mf` = `Player_X_MoveForce` `$0705`,
`lrc` = `Left_Right_Buttons &&& Player_CollisionBits` (`A` *after* the `and` at `$b5cc`),
`fl`, `fh` = `FrictionAdderLow` `$0702`, `FrictionAdderHigh` `$0701`,
`maxL`, `maxR` = `MaximumLeftSpeed` `$0450`, `MaximumRightSpeed` `$0456`.
Returns `(speed', moveForce', Player_XSpeedAbsolute)`. -/
def imposeFriction (s mf lrc fl fh maxL maxR : Nat) : Nat × Nat × Nat :=
  if lrc != 0 then
    if lrc % 2 == 0 then rghtFrict s mf fl fh maxL else leftFrict s mf fl fh maxR
  else if s == 0 then (0, mf, 0)
  else if s < 128 then rghtFrict s mf fl fh maxL else leftFrict s mf fl fh maxR

/-! ### `GetXPhy` tables at `$b440` -/

/-- `MaxLeftXSpdData` `$b440` = `d8 e8 f0` (`-40, -24, -16`), indexed by the physics index `y`. -/
def maxLeftTable : List Nat := [0xD8, 0xE8, 0xF0]
/-- `MaxRightXSpdData` `$b443` = `28 18 10` (`40, 24, 16`). -/
def maxRightTable : List Nat := [0x28, 0x18, 0x10]
/-- `$b446` = `0c` (`12`): the right clamp used for pipe/climb entry (`ldy #$03`). -/
def maxRightClimb : Nat := 0x0C
/-- `FrictionData` `$b447` = `e4 98 d0` (`-28, -104, -48`), as unsigned bytes. -/
def frictionTable : List Nat := [0xE4, 0x98, 0xD0]

/-- Every entry of the clamp tables is within `±40`: the maximum `|speed|` the player can reach. -/
theorem tables_le_40 : (maxLeftTable.map absSpd).all (fun v => v ≤ 40) = true ∧
    (maxRightTable.map absSpd).all (fun v => v ≤ 40) = true ∧ maxRightClimb ≤ 40 := by
  decide

/-! ## `add24` is 24-bit addition modulo `2^24` -/

/-- **`add24_spec`**: the three-byte add of `$bf2e`–`$bf45` is addition modulo `2^24`:
`pos24' + 2^24 * q = pos24 + (a * 65536 + b * 256 + c)`, with `pos24' < 2^24` and `q ≤ 1`. -/
theorem add24_spec (page x mf a b c : Nat)
    (hp : page < 256) (hx : x < 256) (hm : mf < 256)
    (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    pos24 (add24 page x mf a b c).page (add24 page x mf a b c).x
          (add24 page x mf a b c).mf + 2 ^ 24 * (add24 page x mf a b c).carry
        = pos24 page x mf + (a * 65536 + b * 256 + c) ∧
      pos24 (add24 page x mf a b c).page (add24 page x mf a b c).x
          (add24 page x mf a b c).mf < 2 ^ 24 ∧
      (add24 page x mf a b c).carry ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [add24, pos24] <;> omega

/-- The 24-bit position of any `(page, x, mf)` triple of bytes is below `2^24`. -/
theorem pos24_lt (page x mf : Nat) (hp : page < 256) (hx : x < 256) (hm : mf < 256) :
    pos24 page x mf < 2 ^ 24 := by
  show pos24 page x mf < 16777216
  simp only [pos24]
  omega

/-- Any three-byte adder value is below `2^24`. -/
theorem adder_lt (a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    a * 65536 + b * 256 + c < 2 ^ 24 := by
  show a * 65536 + b * 256 + c < 16777216
  omega

/-- **`mod_add_of_bytes`**: if `p' + 2^24 * c = p + k` with `p'` already reduced and
`k` not wrapping the 24-bit space, then `p'` is `p + k` modulo `2^24`. -/
theorem mod_add_of_bytes (p p' k c : Nat) (h1 : p' + 2 ^ 24 * c = p + k) (h2 : p' < 2 ^ 24)
    (h3 : c ≤ 1) (hp : p < 2 ^ 24) (hk : k < 2 ^ 24) : p' = (p + k) % 2 ^ 24 := by
  omega

/-- **`mod_add_bwd`**: subtracting `d` from a 24-bit position by adding `2^24 - d`. -/
theorem mod_add_bwd (p d : Nat) (hd : d ≤ p) (hd1 : d ≤ 4096) (hp : p < 2 ^ 24) :
    (p + (2 ^ 24 - d)) % 2 ^ 24 = p - d := by
  omega

/-- **`add24_mod`**: the three-byte add is `pos24`-addition modulo `2^24`. -/
theorem add24_mod (page x mf a b c : Nat)
    (hp : page < 256) (hx : x < 256) (hm : mf < 256)
    (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    pos24 (add24 page x mf a b c).page (add24 page x mf a b c).x (add24 page x mf a b c).mf
      = (pos24 page x mf + (a * 65536 + b * 256 + c)) % 2 ^ 24 := by
  have hK : a * 65536 + b * 256 + c < 2 ^ 24 := adder_lt a b c ha hb hc
  have hp24 : pos24 page x mf < 2 ^ 24 := pos24_lt page x mf hp hx hm
  obtain ⟨h1, h2, h3⟩ := add24_spec page x mf a b c hp hx hm ha hb hc
  exact mod_add_of_bytes _ _ _ _ h1 h2 h3 hp24 hK

/-- **`movePos_mod`**: one frame of `MoveObjectHorizontally` is `pos24`-addition of the
three-byte adder, modulo `2^24`. -/
theorem movePos_mod (s page x mf : Nat) (hs : s < 256) (hp : page < 256) (hx : x < 256)
    (hm : mf < 256) :
    movePos s page x mf
      = (pos24 page x mf + (pageAdder s * 65536 + velHi s * 256 + mfLo s)) % 2 ^ 24 := by
  have h := add24_mod page x mf (pageAdder s) (velHi s) (mfLo s) hp hx hm
    (by simp only [pageAdder]; split <;> omega)
    (by simp only [velHi]; split <;> omega)
    (by simp only [mfLo]; omega)
  simpa only [movePos, moveObjectHorizontally] using h

/-! ## The adder is `16 * sigma` -/

/-- For a non-negative speed byte the adder is exactly `16 * s`. -/
theorem quad_fwd (s : Nat) (hs : s < 128) :
    pageAdder s * 65536 + velHi s * 256 + mfLo s = 16 * s := by
  have hq : s / 16 < 8 := by omega
  have hd : s = 16 * (s / 16) + s % 16 := by
    have h := Nat.div_add_mod s 16; omega
  have hr : s % 16 < 16 := Nat.mod_lt _ (by decide)
  have h16 : 16 * s % 256 = 16 * (s % 16) := by rw [hd]; omega
  simp only [pageAdder, velHi, mfLo]
  rw [if_pos hq, if_pos hq, h16]
  omega

/-- For a negative speed byte the adder is `2^24 - (4096 - 16 * s)`. -/
theorem quad_bwd (s : Nat) (hs : 128 ≤ s) (hs' : s < 256) :
    pageAdder s * 65536 + velHi s * 256 + mfLo s = 2 ^ 24 - (4096 - 16 * s) := by
  have hq : ¬ s / 16 < 8 := by omega
  have hd : s = 16 * (s / 16) + s % 16 := by
    have h := Nat.div_add_mod s 16; omega
  have hr : s % 16 < 16 := Nat.mod_lt _ (by decide)
  have hq16 : s / 16 ≤ 15 := by omega
  have h16 : 16 * s % 256 = 16 * (s % 16) := by rw [hd]; omega
  have hhi : s / 16 + 0xF0 < 256 := by omega
  simp only [pageAdder, velHi, mfLo]
  rw [if_neg hq, if_neg hq, h16]
  omega

/-! ## Main theorems about one frame of horizontal movement -/

/-- **`movePos_fwd`** — with a non-negative speed the 24-bit x position increases by exactly
`16 * s` subpixels, provided the page byte does not overflow (the player is not at the top of the
24-bit space). -/
theorem movePos_fwd (s page x mf : Nat) (hs : s < 128) (hp : page < 256) (hx : x < 256)
    (hm : mf < 256) (hnw : pos24 page x mf + 16 * s < 2 ^ 24) :
    movePos s page x mf = pos24 page x mf + 16 * s := by
  rw [movePos_mod s page x mf (by omega) hp hx hm, quad_fwd s hs, Nat.mod_eq_of_lt hnw]

/-- **`movePos_bwd`** — with a negative speed the 24-bit x position decreases by exactly
`4096 - 16 * s` subpixels (`= -16 * sigma`), provided it does not wrap below zero. -/
theorem movePos_bwd (s page x mf : Nat) (hs : 128 ≤ s) (hs' : s < 256) (hp : page < 256)
    (hx : x < 256) (hm : mf < 256) (hge : 4096 - 16 * s ≤ pos24 page x mf) :
    movePos s page x mf = pos24 page x mf - (4096 - 16 * s) := by
  rw [movePos_mod s page x mf hs' hp hx hm, quad_bwd s hs hs']
  have hd : 4096 - 16 * s ≤ 4096 := by omega
  have hp24 : pos24 page x mf < 2 ^ 24 := pos24_lt page x mf hp hx hm
  exact mod_add_bwd _ _ hge hd hp24

/-! ## The per-frame advance bound -/

/-- **`advance_le`** — in normal gameplay (`|sigma| ≤ 40`) the 24-bit x position can increase by
at most `640` subpixels = `2.5` pixels per frame. -/
theorem advance_le (s page x mf : Nat) (hs : s ≤ 40) (hp : page < 256) (hx : x < 256)
    (hm : mf < 256) (hnw : pos24 page x mf + 640 < 2 ^ 24) :
    movePos s page x mf ≤ pos24 page x mf + 640 := by
  have h16 : 16 * s ≤ 640 :=
    Nat.le_trans (Nat.mul_le_mul_left 16 hs) (by decide : 16 * 40 ≤ 640)
  have hq : pos24 page x mf + (pageAdder s * 65536 + velHi s * 256 + mfLo s) < 2 ^ 24 := by
    rw [quad_fwd s (by omega)]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left h16 _) hnw
  rw [movePos_mod s page x mf (by omega) hp hx hm, Nat.mod_eq_of_lt hq, quad_fwd s (by omega)]
  exact Nat.add_le_add_left h16 _

/-- **`retreat_le`** — with `-40 ≤ sigma < 0` the x position decreases by at most `640`
subpixels per frame. -/
theorem retreat_le (s page x mf : Nat) (hs : 216 ≤ s) (hs' : s < 256) (hp : page < 256)
    (hx : x < 256) (hm : mf < 256) (hge : 4096 - 16 * s ≤ pos24 page x mf) :
    pos24 page x mf ≤ movePos s page x mf + 640 := by
  rw [movePos_bwd s page x mf (by omega) hs' hp hx hm hge]
  omega

/-! ## `ImposeFriction` keeps `|speed| ≤ 40` -/

/-- For `x < 512` the byte-modulus is either `x` itself or, when `x ≥ 256`, `x - 256`. -/
theorem mod256_of_lt512 (x : Nat) (h2 : x < 512) :
    x % 256 = x ∨ (256 ≤ x ∧ x % 256 = x - 256) := by
  rcases Nat.lt_or_ge x 256 with h | h
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · refine Or.inr ⟨h, ?_⟩
    have hx : (x - 256) + 256 = x := by omega
    have hlt : x - 256 < 256 := by omega
    rw [← hx, Nat.add_mod, Nat.mod_eq_of_lt hlt, Nat.mod_self, Nat.add_zero,
      Nat.mod_eq_of_lt hlt]
    omega

/-- **`rghtSpeed_bound`** — the `RghtFrict` branch never leaves `[-40, 40]` (signed byte). -/
theorem rghtSpeed_bound (s fh b maxL : Nat) (hs : s ≤ 40 ∨ 216 ≤ s) (hs' : s < 256)
    (hfh : fh ≤ 1) (hb : b ≤ 1) (hmaxL : 216 ≤ maxL) (hmaxL' : maxL < 256) :
    rghtSpeed s fh b maxL ≤ 40 ∨ 216 ≤ rghtSpeed s fh b maxL := by
  have hrange : (s + 256 - fh - b) % 256 ≤ 40 ∨ 216 ≤ (s + 256 - fh - b) % 256 ∨
      (s + 256 - fh - b) % 256 = 214 ∨ (s + 256 - fh - b) % 256 = 215 := by
    obtain h | ⟨-, h⟩ := mod256_of_lt512 (s + 256 - fh - b) (by omega)
    · rw [h]; omega
    · rw [h]; rcases hs with h40 | h40 <;> omega
  unfold rghtSpeed
  split
  · omega
  · rename_i hc
    rcases hrange with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      rw [h] at hc
      rw [Nat.mod_eq_of_lt (by omega : 214 + 256 - maxL < 256)] at hc
      omega
    · exfalso
      rw [h] at hc
      rw [Nat.mod_eq_of_lt (by omega : 215 + 256 - maxL < 256)] at hc
      omega

/-- **`leftSpeed_bound`** — the `LeftFrict` branch never leaves `[-40, 40]` (signed byte). -/
theorem leftSpeed_bound (s fh c maxR : Nat) (hs : s ≤ 40 ∨ 216 ≤ s) (hs' : s < 256)
    (hfh : fh ≤ 1) (hc : c ≤ 1) (hmaxR : maxR ≤ 40) :
    leftSpeed s fh c maxR ≤ 40 ∨ 216 ≤ leftSpeed s fh c maxR := by
  have hrange : (s + fh + c) % 256 ≤ 40 ∨ 216 ≤ (s + fh + c) % 256 ∨
      (s + fh + c) % 256 = 41 ∨ (s + fh + c) % 256 = 42 := by
    obtain h | ⟨-, h⟩ := mod256_of_lt512 (s + fh + c) (by omega)
    · rw [h]; rcases hs with h40 | h40 <;> omega
    · rw [h]; omega
  unfold leftSpeed
  split
  · rename_i hc'
    rcases hrange with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      rw [h] at hc'
      obtain h' | ⟨-, h'⟩ := mod256_of_lt512 (41 + 256 - maxR) (by omega)
      · rw [h'] at hc'; omega
      · rw [h'] at hc'; omega
    · exfalso
      rw [h] at hc'
      obtain h' | ⟨-, h'⟩ := mod256_of_lt512 (42 + 256 - maxR) (by omega)
      · rw [h'] at hc'; omega
      · rw [h'] at hc'; omega
  · exact Or.inl (by omega)

/-- **`friction_keeps_abs_le_40`** — `ImposeFriction` (`$b5cc`) never produces a speed outside
`[-40, 40]`, given it starts inside and the clamp registers hold the `GetXPhy` table values
(`MaximumLeftSpeed ∈ [-40,-16]` as a signed byte, `MaximumRightSpeed ≤ 40`,
`FrictionAdderHigh ≤ 1`). This is what makes `advance_le` applicable on every frame of a run. -/
theorem friction_keeps_abs_le_40 (s mf lrc fl fh maxL maxR : Nat)
    (hs : s ≤ 40 ∨ 216 ≤ s) (hs' : s < 256) (hmf : mf < 256) (hfl : fl < 256)
    (hmaxR : maxR ≤ 40) (hmaxL : 216 ≤ maxL) (hmaxL' : maxL < 256) (hfh : fh ≤ 1) :
    (imposeFriction s mf lrc fl fh maxL maxR).1 ≤ 40 ∨
      216 ≤ (imposeFriction s mf lrc fl fh maxL maxR).1 := by
  unfold imposeFriction
  split
  · split
    · exact rghtSpeed_bound s fh _ maxL hs hs' hfh (by split <;> omega) hmaxL hmaxL'
    · exact leftSpeed_bound s fh _ maxR hs hs' hfh (by omega) hmaxR
  · split
    · omega
    · split
      · exact rghtSpeed_bound s fh _ maxL hs hs' hfh (by split <;> omega) hmaxL hmaxL'
      · exact leftSpeed_bound s fh _ maxR hs hs' hfh (by omega) hmaxR

end NesMario.Bounds
