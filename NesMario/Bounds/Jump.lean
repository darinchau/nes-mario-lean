/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# The vertical half of the player physics, extracted from the 6502 ROM

`NesMario/Bounds/Physics.lean` models `MoveObjectHorizontally $bf0f` and `ImposeFriction $b5cc`,
i.e. *how fast the player can move right*.  This file models the vertical counterpart:

* `ImposeGravity $bfd7` — the gravity/subpixel accumulator step and the speed clamp
  `$c004`–`$c015`, as reached by the player through `MovePlayerVertically $bf4d` →
  `ImposeGravitySprObj $bfad` (force `$0709`, maximum `$04`);
* the jump impulse `InitJS $b4a0`–`$b4f9` and its four tables `$b424`–`$b43f`;
* the float/fall force selection `JumpSwimSub $b376` / `FallingSub $b36d`;
* the airborne horizontal clamp index `X_Physics $b51c`–`$b545`.

Everything is stated as arithmetic on the bytes the ROM reads, in the style of `Physics.lean`:
decimal tables, the derived equation in the docstring, proofs by `omega`/`decide`.

`tools/lemtest/` re-runs the same equations as Python against cynes and the ROM; see
`notes/59-l3-jump-lean.md` for the differential-testing numbers and for the list of what stays
unmodelled (block collision, `ImpedePlayerMove` depenetration, sprite carry).

Byte-level vocabulary (`.cache/smb.asm`):

    Player_Y_Speed      $009f   signed pixels/frame, **positive downwards**
    Player_Y_MoveForce  $0433   subpixel accumulator, positive downwards
    Player_YMF_Dummy    $0416   second subpixel accumulator
    Player_Y_Position   $00ce   low byte of the vertical sprite coordinate
    Player_Y_HighPos    $00b5   high byte of that coordinate
    VerticalForce       $0709   downward force added to `$0433` every frame
    Player_State        $001d   0 on the ground, 1 jumped, 2 falling, 3 climbing

A jump is `Y_Speed := -4` (walking/surfaced) or `-5` (`XSpeedAbsolute ≥ $19`), with `$0709` set to
`JumpMForceData[y]` while `A` is held and `FallMForceData[y]` once it is released.
-/

import NesMario.Bounds.Physics

namespace NesMario.Bounds

/-! ## `ImposeGravity` as a pure function of the bytes it reads

`MovePlayerVertically $bf4d` loads `A ← $0709`, `ImposeGravitySprObj $bfad` sets the maximum
`$02 := $04` and `A := $00`, and jumps into `ImposeGravity $bfd7`.  The player-relevant code is

```
bfd8  lda YMF_Dummy / clc / adc Y_MoveForce / sta YMF_Dummy  ; dm += m            (carry c₁)
bfe2  ldy #$00 / lda Y_Speed / bpl AlterYP / dey             ; $07 = $00 if s < $80,
bfe9  sty $07                                                ;       $ff if s >= $80
bfeb  adc Y_Position / sta Y_Position                        ; pos += s + c₁      (carry c₂)
bfef  lda Y_HighPos / adc $07 / sta Y_HighPos                ; high += $07 + c₂
bff5  lda Y_MoveForce / clc / adc $00 / sta Y_MoveForce      ; m += d             (carry c₃)
bffe  lda Y_Speed / adc #$00 / sta Y_Speed                    ; s += c₃
c004  cmp $02 / bmi ChkUpM                                   ; keep if s' is signed < 4
c008  lda Y_MoveForce / cmp #$80 / bcc ChkUpM                 ; keep if m' < $80
c00f  lda $02 / sta Y_Speed / lda #$00 / sta Y_MoveForce     ; else clamp to (4, 0)
c018  pla / c019 beq ExVMove                                 ; A = 0 for the player -> leave
```

with `d = $00` (= `$0709`) and `$02 = 4`, i.e. exactly `vDummy`/`vPos`/`vHigh`/`vMF`/`vSpd` below;
the `pla`/`beq ExVMove` pair at `$c018`/`$c019` skips the upward-force half `$c01b`–`$c043` entirely
for the player, because the pushed value is `$00` (`$bfaf`/`$bfb1`).  That is what makes `$0709`
the *only* vertical force the player experiences. -/

/-- `$bfd8`–`$bfdf`: `YMF_Dummy` after one frame. -/
def vDummy (du m : Nat) : Nat := (du + m) % 256

/-- Carry out of `$bfdc`, always `0` or `1`. -/
def vCarryMF (du m : Nat) : Nat := (du + m) / 256

/-- `$bfeb`–`$bfed`: `Y_Position` after one frame. -/
def vPos (pos s du m : Nat) : Nat := (pos + s + vCarryMF du m) % 256

/-- Carry out of `$bfef`–`$bff3`, which `$bfef` adds into `Y_HighPos`. -/
def vPosCarry (pos s du m : Nat) : Nat := (pos + s + vCarryMF du m) / 256

/-- `$bfef`–`$bff3`: `Y_HighPos` after one frame.  The `$07` adder is `0` for a downward and `$ff`
for an upward speed, i.e. exactly the borrow of the signed speed byte. -/
def vHigh (high pos s du m : Nat) : Nat :=
  (high + (if s < 128 then 0 else 0xFF) + vPosCarry pos s du m) % 256

/-- `$bff5`–`$bffb`: `MoveForce` after the force add. -/
def vMF (m d : Nat) : Nat := (m + d) % 256

/-- Carry out of `$bff9`. -/
def vMFCarry (m d : Nat) : Nat := (m + d) / 256

/-- `$bffe`–`$c002`: `Y_Speed` after the force add, before the clamp. -/
def vSpdRaw (s m d : Nat) : Nat := (s + vMFCarry m d) % 256

/-- The predicate of `$c004`–`$c00d`: `cmp $02; bmi` fails (so the signed byte is `≥ $02`; `$83` is
the largest byte whose signed value is still negative) **and** `MoveForce ≥ $80` (`$c00b`). -/
abbrev vClamped (mx s m d : Nat) : Prop :=
  mx ≤ vSpdRaw s m d ∧ vSpdRaw s m d ≤ 0x83 ∧ 0x80 ≤ vMF m d

/-- `$c011`: `Y_Speed` after the clamp (`$02 := 4` for the player). -/
def vSpd (mx s m d : Nat) : Nat := if vClamped mx s m d then mx else vSpdRaw s m d

/-- `$c015`: `MoveForce` after the clamp. -/
def vMF' (mx s m d : Nat) : Nat := if vClamped mx s m d then 0 else vMF m d

/-- The signed displacement of one vertical frame in 1/256 px (`Y_MoveForce` units); negative is
upwards, towards the ceiling. -/
def vyMove (s m : Nat) : Int := 256 * signed s + (m : Int)

/-! ### The displacement identity

`$bfd8`–`$bff3` changes `Y_HighPos:Y_Position:YMF_Dummy` by exactly `vyMove`, up to the carry `pc`
that the ROM folds into the high byte (both statements below have the same shape — the `$ff` adder
of the upward branch compensates the `-256` inside `signed`). -/

/-- **`vyMove_spec`** — the byte identity of `$bfd8`–`$bff3`: one frame adds
`256·speed + MoveForce` subpixels to the 16-bit pair `Y_Position:YMF_Dummy`, and the carry `pc` that
`$bfef` folds into `Y_HighPos` leaves on the side.  The carries `c₁` (out of `Dummy`) and `pc` (out
of `Y_Position`) are explicit parameters, so no modular arithmetic is needed. -/
theorem vyMove_spec (s pos du m c₁ pc pos' du' : Nat)
    (_hp : pos < 256) (_hd : du < 256) (_hm : m < 256)
    (hmf : du + m = 256 * c₁ + du') (_hd' : du' < 256)
    (hpos : pos + s + c₁ = 256 * pc + pos') :
    256 * (pos' : Int) + (du' : Int) + 65536 * (pc : Int)
      = 256 * (pos : Int) + (du : Int) + 256 * (s : Int) + (m : Int) := by
  have h1 : (du' : Int) = (du : Int) + (m : Int) - 256 * (c₁ : Int) := by
    have hc := congrArg (fun x : Nat => (x : Int)) hmf
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul] at hc
    omega
  have h2 : (pos' : Int) = (pos : Int) + (s : Int) + (c₁ : Int) - 256 * (pc : Int) := by
    have hc := congrArg (fun x : Nat => (x : Int)) hpos
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_add, Int.natCast_mul] at hc
    omega
  rw [h1, h2]
  omega

/-- **`vyMove_signed`** — the same frame seen from `Y_HighPos`.  `$bfe2`–`$bfe9` puts `$00` into
`$07` for a downward and `$ff` for an upward speed, and `$bfef` adds `$07` into `Y_HighPos`, so
*reading the high byte as a signed addend* `adder = 0` or `adder = -1` reproduces `vyMove` exactly;
`z` is the number of times the byte rolls over (`$bfef` wraps at 256), i.e.
`high' + 256·z = high + ($07) + pc`. -/
theorem vyMove_signed (s high high' pos du m c₁ pc pos' du' z : Nat) (adder : Int)
    (hadd : adder = if s < 128 then 0 else -1)
    (_hp : pos < 256) (_hd : du < 256) (_hm : m < 256)
    (hmf : du + m = 256 * c₁ + du') (_hd' : du' < 256)
    (hpos : pos + s + c₁ = 256 * pc + pos')
    (hhigh : (high' : Int) + 256 * (z : Int) = (high : Int) + adder + (pc : Int)) :
    (65536 * (high' : Int) + 256 * (pos' : Int) + (du' : Int)) + 65536 * 256 * (z : Int)
      = 65536 * (high : Int) + 256 * (pos : Int) + (du : Int) + vyMove s m := by
  have hb := vyMove_spec s pos du m c₁ pc pos' du' _hp _hd _hm hmf _hd' hpos
  have hs2 : signed s = (s : Int) + 256 * adder := by
    rw [hadd]
    by_cases h : s < 128
    · have hs' : signed s = (s : Int) := by unfold signed; rw [if_pos h]
      rw [hs', if_pos h]; omega
    · have hs' : signed s = (s : Int) - 256 := by unfold signed; rw [if_neg h]
      rw [hs', if_neg h]; omega
  unfold vyMove
  rw [hs2]
  omega

/-! ### One-frame bounds

`vyMove` is the only thing that changes the vertical coordinate during a jump: the collision
routines rewrite the *velocity* (`Y_Speed`, `$0709`), never the position — see `notes/59` §6. -/

/-- The rise of one frame is bounded by the speed alone, because `Y_MoveForce` only ever *subtracts*
from the rise: `-vyMove ≤ 256·|speed|`. -/
theorem vyMove_up_le (s m : Nat) (hm : m < 256) : -(vyMove s m) ≤ 256 * absSpd s := by
  by_cases h : s < 128
  · have hs' : signed s = (s : Int) := by unfold signed; rw [if_pos h]
    have ha : absSpd s = s := by unfold absSpd; rw [if_pos h]
    unfold vyMove; rw [hs', ha]
    have hm0 : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
    omega
  · have hs' : signed s = (s : Int) - 256 := by unfold signed; rw [if_neg h]
    have ha : absSpd s = 256 - s := by unfold absSpd; rw [if_neg h]
    unfold vyMove; rw [hs', ha]
    have hm0 : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
    push_cast [Nat.sub_eq]
    omega

/-- The fall of one frame is bounded by `256·|speed| + 255`. -/
theorem vyMove_down_le (s m : Nat) (hs : s < 256) (hm : m < 256) :
    vyMove s m ≤ 256 * absSpd s + 255 := by
  by_cases h : s < 128
  · have hs' : signed s = (s : Int) := by unfold signed; rw [if_pos h]
    have ha : absSpd s = s := by unfold absSpd; rw [if_pos h]
    unfold vyMove; rw [hs', ha]
    have hm1 : (m : Int) ≤ 255 := by omega
    omega
  · have hs' : signed s = (s : Int) - 256 := by unfold signed; rw [if_neg h]
    have ha : absSpd s = 256 - s := by unfold absSpd; rw [if_neg h]
    unfold vyMove; rw [hs', ha]
    have hm1 : (m : Int) ≤ 255 := by omega
    push_cast [Nat.sub_eq]
    omega

/-- **`vyMove_per_frame_le`** — inside the reachable box `|Y_Speed| ≤ 5` a frame moves the player by
at most `1535` subpixels (`5` px `+ 255/256`) either way.  This is the vertical analogue of
`advance_le`; it is what a jump's height is built from. -/
theorem vyMove_per_frame_le (s m : Nat) (hs : absSpd s ≤ 5) (hs' : s < 256) (hm : m < 256) :
    -(1535 : Int) ≤ vyMove s m ∧ vyMove s m ≤ 1535 := by
  have h1 := vyMove_up_le s m hm
  have h2 := vyMove_down_le s m hs' hm
  constructor <;> omega

/-! ### The speed box

The clamp `$c004` zeroes the accumulator and pins `Y_Speed` to the maximum, but only when the
accumulator is `≥ $80` (`$c00b` `cmp #$80; bcc ChkUpM`).  So "the speed never exceeds 4" is not a
one-frame statement: it needs the hypothesis `hfrac` below, which says the accumulator is already
`≥ $80` whenever the speed sits at the cap.  That hypothesis is not gratuitous — it is what the
ROM's own reset (`$c015` `MoveForce := 0`, followed by `+d` per frame with `d ≥ 30`) maintains, and
`tools/lemtest/` checks it on every frame of the TAS (`notes/59` §5). -/

/-- **`ySpeed_le_cap`**: with the accumulator at `≥ $80`, the clamp fires as soon as the speed byte
tries to pass `$04`, so the speed stays `≤ 4`. -/
theorem ySpeed_le_cap (s m d : Nat) (hs : s ≤ 4) (hm : m < 256) (hd : d < 256)
    (hfrac : 0x80 ≤ vMF m d) : vSpd 4 s m d ≤ 4 := by
  have hq : (m + d) / 256 ≤ 1 := by omega
  have hx : (s + (m + d) / 256) % 256 ≤ 5 := Nat.le_trans (Nat.mod_le _ _) (by omega)
  unfold vSpd
  by_cases hcl : vClamped 4 s m d
  · rw [if_pos hcl]; omega
  · rw [if_neg hcl]
    have hne : (s + (m + d) / 256) % 256 ≠ 5 := by
      intro h
      have hcl' : vClamped 4 s m d := by
        unfold vClamped vSpdRaw vMFCarry
        exact ⟨by omega, by omega, hfrac⟩
      exact hcl hcl'
    unfold vSpdRaw vMFCarry
    omega

/-- **`ySpeed_impulse_box`** — every value `InitJS $b4f6` can write into `Y_Speed` has signed value
in `[-5, -1]`; `$b432` `PlayerYSpdData` is `fc fc fc fb fb fe ff`. -/
def playerYSpdTable : List Nat := [0xFC, 0xFC, 0xFC, 0xFB, 0xFB, 0xFE, 0xFF]

theorem ySpeed_impulse_box :
    playerYSpdTable.all (fun b => decide (-5 ≤ signed b ∧ signed b ≤ -1)) = true := by
  decide

/-! ### The jump tables at `$b424`–`$b43f` -/

/-- `JumpMForceData $b424` = `20 20 1e 28 28 0d 04`. -/
def jumpMForceTable : List Nat := [0x20, 0x20, 0x1E, 0x28, 0x28, 0x0D, 0x04]

/-- `FallMForceData $b42b` = `70 70 60 90 90 0a 09`. -/
def fallMForceTable : List Nat := [0x70, 0x70, 0x60, 0x90, 0x90, 0x0A, 0x09]

/-- `InitMForceData $b439` = `00 00 00 00 00 80 00`. -/
def initMForceTable : List Nat := [0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x00]

/-- A *jump* (as opposed to a swim or a whirlpool) uses indices `0`–`4`: `$b4d7` branches past the
swimming entries whenever `SwimmingFlag` is clear, and `$4` is the largest index `$b4d1` can leave. -/
def jumpMAir : List Nat := [0x20, 0x20, 0x1E, 0x28, 0x28]
def fallMAir : List Nat := [0x70, 0x70, 0x60, 0x90, 0x90]

/-- The smallest force the game ever writes into `$0709` while the player is *rising* is `30`
(`JumpMForceData[2]`); the smallest falling force is `96` (`FallMForceData[2]`).  Releasing `A` can
only *increase* the force, so `30` is the weakest gravity any jump can have. -/
theorem forces_ge : jumpMAir.all (fun d => decide (30 ≤ d)) = true ∧
    fallMAir.all (fun d => decide (96 ≤ d)) = true := by
  decide

/-- `$b4bb`–`$b4d1`: the table index from `Player_XSpeedAbsolute`, thresholds `9, 16, 25, 28`.
The fourth threshold is `$1c`, not `$1d`. -/
def jumpIndex (xabs : Nat) : Nat :=
  (if 0x09 ≤ xabs then 1 else 0) + (if 0x10 ≤ xabs then 1 else 0)
    + (if 0x19 ≤ xabs then 1 else 0) + (if 0x1C ≤ xabs then 1 else 0)

theorem jumpIndex_le (xabs : Nat) (h : xabs ≤ 40) : jumpIndex xabs ≤ 4 := by
  unfold jumpIndex
  split <;> split <;> split <;> split <;> omega

/-! ### The apex of a jump

The force `$0709` that `ImposeGravity` reads is set once per frame by `JumpSwimSub $b376`:

```
b376  ldy Player_Y_Speed / bpl DumpFall        ; s >= 0  -> falling force
b37a  lda A_B_Buttons / and #$80               ; A button
b37e  and PreviousA_B_Buttons / bne ProcSwim   ; A held two frames -> keep $0709
b382  lda JumpOrigin_Y_Position / sec          ; otherwise, if the player has already
b386  sbc Player_Y_Position / cmp DiffToHaltJump  ; risen more than DiffToHaltJump,
b38b  bcc ProcSwim                             ; keep $0709 (short-hop grace)
b38d  DumpFall  lda VerticalForceDown / sta VerticalForce   ; else $0709 := $070a
```

So while the player rises the force is constant: either the `JumpMForceData` byte written at
takeoff (`InitJS $b4e4`, index `y` from `$b4bb`–`$b4d1`), or `VerticalForceDown`, which is the same
`FallMForceData` byte (`InitJS $b4ed`) once `A` is released.  Indices `0`–`4` (a jump, not a swim
or whirlpool) have `JumpMForceData ≥ 30` and `FallMForceData ≥ 96` (`forces_ge`), so `d ≥ 30`
always.

`InitJS` sets `Y_Speed := PlayerYSpdData[index]` — `−A` with `A = 4` or `5` (`ySpeed_impulse_box`)
— and `Y_MoveForce := InitMForceData[index] = 0`.  With a constant `d`, `ImposeGravity` then gives
`v_{k+1} = v_k + d` exactly (`v_k = −256·A + k·d`, no clamping while `v_k < 0`), and the frame-`k`
move is `v_k`, so the height gained after `n` frames is

    rise A d n = Σ_{k<n} (A − k·d)   subpixels

with the Nat truncation `A − k·d = 0` for `k·d ≥ A` being exactly the stopping rule (`Y_Speed` has
reached `0`, nothing rises any more).  Keeping `A` held is optimal: `DumpFall` only ever *raises*
`d` to `≥ 96`, which makes every term smaller. -/

/-- The rise of the first `n` frames of a jump with initial speed `A`/256 px per frame upwards and
constant force `d`, in `1/256` px.  Once `k·d ≥ A` the term is `0`: the velocity is no longer
negative and the frame does not rise. -/
def rise (A d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rise A d n + (A - n * d)

/-- `rise` is monotone in the number of frames: every frame contributes a `Nat`. -/
theorem rise_mono (A d : Nat) : ∀ {n m : Nat}, n ≤ m → rise A d n ≤ rise A d m := by
  intro n m h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- `rise` is monotone in the launch speed. -/
theorem rise_mono_A (d n A A' : Nat) (h : A ≤ A') : rise A d n ≤ rise A' d n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    show rise A d k + (A - k * d) ≤ rise A' d k + (A' - k * d)
    exact Nat.add_le_add ih (Nat.sub_le_sub_right h (k * d))

/-- `rise` is antitone in the force: a stronger gravity rises less. -/
theorem rise_anti_d (A n d d' : Nat) (h : d ≤ d') : rise A d' n ≤ rise A d n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    show rise A d' k + (A - k * d') ≤ rise A d k + (A - k * d)
    exact Nat.add_le_add ih (Nat.sub_le_sub_left (Nat.mul_le_mul_left k h) A)

/-- Once the velocity has reached zero (`A ≤ k·d`), further frames add nothing, so `rise` at `n`
equals `rise` at any `k ≥ n` — in particular it is bounded by `rise A d N` as soon as `A ≤ N·d`. -/
theorem rise_stable (A d k : Nat) (h : A ≤ k * d) : rise A d (k + 1) = rise A d k := by
  show rise A d k + (A - k * d) = rise A d k
  rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]

theorem rise_eq_of_le (A d N n : Nat) (hN : A ≤ N * d) (h : N ≤ n) : rise A d n = rise A d N := by
  have key : ∀ k, rise A d (N + k) = rise A d N := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      have hs : rise A d (N + j + 1) = rise A d (N + j) :=
        rise_stable A d (N + j)
          (Nat.le_trans hN (Nat.mul_le_mul_right d (Nat.le_add_right N j)))
      rw [← Nat.add_assoc, hs, ih]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk]
  exact key k

/-- The frame the rise stops at, `N = ⌈A/d⌉`, for the rows of `PlayerYSpdData`/`JumpMForceData`:
`(A, d, N)` gives `(1024, 32, 32)`, `(1024, 30, 35)` and `(1280, 40, 32)`.
The `d = 30` row (`JumpMForceData[2]`, `XSpeedAbsolute` in `16`–`24`) rises **more** than the
`d = 32` rows, because gravity is weakest there. -/
def apexRows : List (Nat × Nat × Nat) :=
  [(1024, 32, 32), (1024, 32, 32), (1024, 30, 35), (1280, 40, 32), (1280, 40, 32)]

/-- Every row's rise is at most `21120` subpixels (`82.5` px). -/
theorem apexRows_le : apexRows.all (fun r => decide (rise r.1 r.2.1 r.2.2 ≤ 21120)) = true := by
  decide

/-- In every row the rise has already stopped at the tabulated `N` (`rise` at `40` frames is the
same as at `N`), which checks that `N = ⌈A/d⌉` and not one frame less. -/
theorem apexRows_stable : apexRows.all (fun r => decide (rise r.1 r.2.1 r.2.2 = rise r.1 r.2.1 40)) = true := by
  decide

/-- The standing/slow jump: `Y_Speed := −4` (`PlayerYSpdData` index `0`–`2`, i.e.
`XSpeedAbsolute < 25`) with the float force `32` rises `16896` subpixels = `66` px. -/
theorem jump_apex_le_walk : rise 1024 32 32 = 16896 := by decide

/-- The row `JumpMForceData[2] = 30`: the same `−4` launch rises `17990` subpixels = `70.27` px,
*more* than the `d = 32` rows — this is why the apex bound must use the weakest force, not
`levelRise`-style arithmetic with `32`. -/
theorem jump_apex_row_weak : rise 1024 30 35 = 17990 := by decide

/-- The running jump: `Y_Speed := −5` (index `3`/`4`, `XSpeedAbsolute ≥ 25`) with
`JumpMForceData = 40` rises `21120` subpixels = `82.5` px.  This is the highest jump the ROM can
start, and the only one `jump_apex_le` has to cover from the `A = 5` side. -/
theorem jump_apex_le_run : rise 1280 40 32 = 21120 := by decide

/-- `A ≤ 1024` with any force `d ≥ 30` (indices `0`–`2`): at most `17990` subpixels. -/
theorem jump_apex_le_slow (A d n : Nat) (hA : A ≤ 1024) (hd : 30 ≤ d) :
    rise A d n ≤ 17990 := by
  have h1 : rise A d n ≤ rise 1024 d n := rise_mono_A d n A 1024 hA
  have h2 : rise 1024 d n ≤ rise 1024 30 n := rise_anti_d 1024 n 30 d hd
  have hw := jump_apex_row_weak
  have he : rise 1024 30 (n + 35) = rise 1024 30 35 :=
    rise_eq_of_le 1024 30 35 (n + 35) (by decide) (Nat.le_add_left 35 n)
  have h3 : rise 1024 30 n ≤ 17990 := by
    have hm := rise_mono 1024 30 (Nat.le_add_right n 35)
    omega
  omega

/-- `A ≤ 1280` with any force `d ≥ 40` (indices `3`/`4`): at most `21120` subpixels. -/
theorem jump_apex_le_fast (A d n : Nat) (hA : A ≤ 1280) (hd : 40 ≤ d) :
    rise A d n ≤ 21120 := by
  have h1 : rise A d n ≤ rise 1280 d n := rise_mono_A d n A 1280 hA
  have h2 : rise 1280 d n ≤ rise 1280 40 n := rise_anti_d 1280 n 40 d hd
  have hw := jump_apex_le_run
  have he : rise 1280 40 (n + 32) = rise 1280 40 32 :=
    rise_eq_of_le 1280 40 32 (n + 32) (by decide) (Nat.le_add_left 32 n)
  have h3 : rise 1280 40 n ≤ 21120 := by
    have hm := rise_mono 1280 40 (Nat.le_add_right n 32)
    omega
  omega

/-- The jumpspring (`$b8ef` `lda #$f4` → `$b8f1` `sta JumpspringForce` → `$b8fb`
`sta Player_Y_Speed`) launches the player at `Y_Speed := $f4 = −12`, far outside the jump box:
`A = 12·256 = 3072`.  With the float force `32` it rises `148992` subpixels (`582` px, nine tiles).
A jumpspring is a *level-design* device, not a jump; `jump_apex_le` does not cover it, and a route
bound through a level that has one (4-2 does, at column 24 of the first room) must either use this
row or show the spring is not touched. -/
theorem jumpspring_apex : rise 3072 32 96 = 148992 := by decide

/-- Every other writer of `Y_Speed` inside the player's own routines, as bytes: `BumpBlock $bda9`
(`$00`, head bump into a block), `$be0f` (`$fe`, brick shatter), `SBnce $d9f1` and `$d95d` (`$fc`,
enemy-stomp bounce), `$d9ae` (`$fd`), `MYSpd $dcf2` (`$01`, platform/ceiling).  All of them are
inside the box `[-5, 4]` that `vyMove_per_frame_le` needs, so no collision response can move the
player more than `1535` subpixels in a frame. -/
def ySpdWriters : List Nat := [0x00, 0xFE, 0xFC, 0xFD, 0x01]

theorem ySpdWriters_box : ySpdWriters.all (fun b => decide (-5 ≤ signed b ∧ signed b ≤ 4)) = true := by
  decide

/-- **`jump_apex_le`** — no jump of the ROM rises more than `21120` subpixels (`82.5` px).  The
hypothesis is the pairing of the two tables: the `−4` impulse (`A = 1024`) comes with
`JumpMForceData ∈ {32, 32, 30}` and the `−5` impulse (`A = 1280`) with `40` (`jumpIndex` selects
the index; `PlayerYSpdData`/`JumpMForceData` are indexed together at `$b4e4`/`$b4f6`).  `n` is any
number of frames: `rise` has already stopped rising by frame `32`/`35`. -/
theorem jump_apex_le (A d n : Nat)
    (h : (A ≤ 1024 ∧ 30 ≤ d) ∨ (A ≤ 1280 ∧ 40 ≤ d)) : rise A d n ≤ 21120 := by
  rcases h with ⟨hA, hd⟩ | ⟨hA, hd⟩
  · have h1 := jump_apex_le_slow A d n hA hd
    omega
  · exact jump_apex_le_fast A d n hA hd

/-- **`jump_apex_with_warmup`** — a whole airborne segment rises at most `22400` subpixels
(`87.5` px).  `MovePlayerVertically $bf4d` runs *before* `PlayerCtrlRoutine`, so the frame on which
`InitJS` (or a stomp `SBnce`) rewrites `Y_Speed` still moves at the **old** speed, bounded by
`256 · 5 = 1280` (`vyMove_per_frame_le`).  So one segment = one warm-up frame + one impulse
≤ `1280 + 21120 = 22400`.  `tools/lemtest/apex.py` measures exactly this quantity over the TAS:
max `21360` over `379` impulses, best case `21360 ≤ 22400`. -/
theorem jump_apex_with_warmup : rise 1280 40 32 + 256 * 5 = 22400 := by decide

/-- The general form of the same bound: whatever the impulse row, a whole airborne segment (one
warm-up frame plus the rise of §`jump_apex_le`) rises at most `22400` subpixels. -/
theorem jump_apex_segment_le (A d n w : Nat) (hw : w ≤ 1280)
    (h : (A ≤ 1024 ∧ 30 ≤ d) ∨ (A ≤ 1280 ∧ 40 ≤ d)) : w + rise A d n ≤ 22400 := by
  have h1 := jump_apex_le A d n h
  omega

/-! ### The ceiling and the head bump

The ceiling is handled by `PlayerBGCollision $dc64`, after `MovePlayerVertically` has already moved
the player:

```
dcc1  jsr BlockBufferColli_Head          ; metatile above the head
dccb  ldy Player_Y_Speed / bpl DoFootCheck ; only while rising
dccf  ldy $04 / cpy #$04                 ; and only when the low nybble is >= 4
dcd5  jsr CheckForSolidMTiles
dce4  jsr PlayerHeadCollision           ; brick/question block -> BumpBlock $bd9b
dcf2  MYSpd  lda #$01 / dcf4 sta Player_Y_Speed   ; nullify the jump: +1, downward
dc7c  ... beq SetFallS -> dc82 lda #$02 / dc84 sta Player_State   ; state := 2 (falling)
```

so a head bump ends the rise on that frame: `Y_Speed := $01` (downward), and `Player_State := 2` on
the next pass through `PlayerBGCollision`.  In the model that is a positive `vyMove` on the bump
frame (`ceilingHit = 1`), which is exactly what stops `rise`: no correction to `jump_apex_le` is
needed.  The *horizontal* push `ImpedePlayerMove $df4b` — reached from `$dd41` and from
`StopPlayerMove $ddff` — is **not** modelled here; it moves `Player_X_Position` without going through
`MoveObjectHorizontally`, and is on the list of what a route bound still needs.
-/

/-- `$dcf2`–`$dcf4`: the head bump's vertical response is the speed byte `+1`, downward. -/
def ceilingHit : Nat := 1

/-- After a head bump the player moves down on that very frame, so the rise ends — the ingredient
`jump_apex_le` needs for trajectories that hit a ceiling: `vyMove 1 m > 0` for every force byte
`m < 256`. -/
theorem ceilingHit_falls (m : Nat) (hm : m < 256) : 0 < vyMove ceilingHit m := by
  have h1 : ceilingHit < 128 := by decide
  have hs : signed ceilingHit = (ceilingHit : Int) := by simp [signed, h1]
  unfold vyMove
  rw [hs]
  have hm0 : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
  unfold ceilingHit
  omega

/-! ### The airborne horizontal clamp (`X_Physics $b51c`–`$b545`, air half `$b545`–`$b566`)

In the air the cap depends on `Player_XSpeedAbsolute $0700`: `≥ $19` (25) keeps the full `40`, below
that the index is bumped to `1`, i.e. cap `$18 = 24` (`MaxRightXSpdData $b443 = 28 18 10`).  The
same table is `tables_le_40` in `Physics.lean`, so an airborne frame advances at most `640`
subpixels however the cap switches, which is the composition step needed to chain `advance_le` over
a jump. -/

/-- `$b545`–`$b566`: the airborne index — `0` (cap `40`) when `|X_Speed| ≥ 25`, else `1` (cap `24`). -/
def airIdx (xabs : Nat) : Nat := if 0x19 ≤ xabs then 0 else 1

/-- The airborne cap, `MaxRightXSpdData[airIdx]`. -/
def airCap (xabs : Nat) : Nat := if airIdx xabs = 0 then 0x28 else 0x18

theorem airCap_le_40 (xabs : Nat) : airCap xabs ≤ 40 := by
  unfold airCap airIdx
  split <;> split <;> omega

/-- One horizontal frame of the player as an abstract step (`pos` is the 24-bit x coordinate). -/
def iterAdv (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, pos => pos
  | n + 1, pos => f n (iterAdv f n pos)

/-- `n` frames that each advance by at most `640` subpixels advance by at most `640·n`. -/
theorem iterAdv_zero (f : Nat → Nat → Nat) (pos : Nat) : iterAdv f 0 pos = pos := rfl

theorem iterAdv_succ (f : Nat → Nat → Nat) (n pos : Nat) :
    iterAdv f (n + 1) pos = f n (iterAdv f n pos) := rfl

theorem iterAdv_le (f : Nat → Nat → Nat) (n : Nat) : ∀ pos : Nat,
    (∀ i p, f i p ≤ p + 640) → iterAdv f n pos ≤ pos + 640 * n := by
  induction n with
  | zero =>
    intro pos h
    rw [iterAdv_zero]
    omega
  | succ k ih =>
    intro pos h
    rw [iterAdv_succ]
    have h1 : f k (iterAdv f k pos) ≤ iterAdv f k pos + 640 := h k _
    have h2 : iterAdv f k pos + 640 ≤ (pos + 640 * k) + 640 :=
      Nat.add_le_add_right (ih pos h) 640
    have h3 : (pos + 640 * k) + 640 = pos + 640 * (k + 1) := by
      rw [Nat.mul_succ, Nat.add_assoc]
    rw [← h3]
    exact Nat.le_trans h1 h2

/-- **`jump_advance_le`** — over `n` airborne frames the x position advances at most `640·n`
subpixels (`40·n` px).  Airborne frames are no cheaper than grounded ones: the airborne cap is
`airCap ≤ 40` (`airCap_le_40`, from `$b545`–`$b566` and `MaxRightXSpdData $b443 = 28 18 10`), and
`advance_le` (`Physics.lean`) bounds *every* frame with `|X_Speed| ≤ 40` by `640`.  This is the
composition step that lets the route bound treat a jump as "at least as slow as walking". -/
theorem jump_advance_le (f : Nat → Nat → Nat) (n pos : Nat)
    (h : ∀ i p, f i p ≤ p + 640) : iterAdv f n pos ≤ pos + 640 * n :=
  iterAdv_le f n pos h

/-! ### Deliverable names

The route bound refers to these four lemmas by the names below; each is a thin wrapper so the
statement is greppable and so its proof lives in exactly one place.  The fifth deliverable,
`clear_needs`, is **not** here: it needs the block-collision model (`PlayerBGCollision $dc64`,
`CheckForSolidMTiles`, `ImpedePlayerMove $df4b`), which does not exist yet; `notes/59-l3-jump-lean.md`
§6 states the lemma it will become and lists the missing pieces.
-/

/-- **`ySpeed_bound`** — every byte the ROM's player routines can put into `Y_Speed` is in
`[-5, 4]`: the gravity clamp (`ySpeed_le_cap`), the jump/swim impulses (`ySpeed_impulse_box`,
`[-5,-1]`) and the collision responses (`ySpdWriters_box`, `[-5,4]`).  The only larger writer is
the jumpspring launch `$f4 = −12` (`jumpspring_apex`), a level device rather than a jump. -/
theorem ySpeed_bound :
    (playerYSpdTable ++ ySpdWriters).all (fun b => decide (-5 ≤ signed b ∧ signed b ≤ 4)) = true := by
  decide

/-- **`ymove_per_frame_le`** — `vyMove_per_frame_le` under the name the route bound uses: one
vertical frame moves the player by at most `1535` subpixels (`5` px `+ 255/256`) either way. -/
theorem ymove_per_frame_le (s m : Nat) (hs : absSpd s ≤ 5) (hs' : s < 256) (hm : m < 256) :
    -(1535 : Int) ≤ vyMove s m ∧ vyMove s m ≤ 1535 :=
  vyMove_per_frame_le s m hs hs' hm

end NesMario.Bounds
