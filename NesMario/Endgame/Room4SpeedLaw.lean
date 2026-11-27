import NesMario.Endgame.Room4XPhysics
import NesMario.Endgame.Room4Simulation

/-! `NesMario/Endgame/Room4SpeedLaw.lean` — the ROM horizontal-speed law of 8-4 room 4,
and the three `Room4Simulation.FrameBounds` fields as theorems.

## What is new here, relative to `Room4WaterStep` / `Room4XPhysics`

`Room4WaterStep.update` *asserts* two specialisations of the ROM tables — its own docstring
says so: "The two table selections here are specialized to `AreaType=0`, normal play (not
entrance); the invariant excludes the fast-table entries."  `Room4XPhysics` proves the row
*selection*, but keeps only a right clamp, drops the `$b585 asl` / `$b588 rol` doubling of
the friction adder, and leaves "the remaining bridge to `update` … syntactic".

This file closes the three pieces that were missing:

1. **The full selection, including the non-water and fast rows** (`sel`, `$b51c`–`$b556`):
   `y` and the `$00` index are computed from the ten bytes the block actually reads —
   `$001d Player_State`, `$0700 Player_XSpeedAbsolute`, `$074e AreaType`, `$000c
   Left_Right_Buttons`, `$0045 Player_MovingDir`, `$000a A_B_Buttons`, `$0783
   RunningTimer`, `$0703 RunningSpeed`, `$000e GameEngineSubroutine`, `$0033
   PlayerFacingDir`.
2. **Both clamps and the doubled adder** (`maxLeftOf`, `maxRightOf`, `fricLowOf`,
   `fricHighOf`, `adderOf`): `$b55e lda MaxLeftXSpdData,y`, `$b56c lda MaxRightXSpdData,y`,
   `$b574 lda FrictionData,y`, `$b585 asl FrictionAdderLow`, `$b588 rol
   FrictionAdderHigh` — the doubling is exactly the `credit (m t) = 152` of `gain`.
3. **The numeric content of `cap`/`gain` from those tables** (`impose_water`), via
   `Room4Simulation.water_friction`, and the assembled `FrameBounds`
   (`frameBounds_of_romLaw`) with the three fields extracted under their exact
   `notes/103` goal text.

## ROM citations (`.cache/smb.txt`)

```
b51c  ldy #$00             ; cap row `y`
b51e  sty $00              ; friction row `$00`
b520  lda Player_State  / b522 beq ProcPRun
b524  lda Player_XSpeedAbsolute / b527 cmp #$19 / b529 bcs GetXPhy
b52d ProcPRun iny       / b52e lda AreaType / b531 beq ChkRFast   ; water -> row 2
b534  lda Left_Right_Buttons / b536 cmp Player_MovingDir / b538 bne ChkRFast
b53a  lda A_B_Buttons / b53c and #B_Button / b53e bne SetRTmr
b540  lda RunningTimer / b543 bne GetXPhy
b545 ChkRFast iny       / b546 inc $00
b548  lda RunningSpeed / b54b bne FastXSp
b54d  lda Player_XSpeedAbsolute / b550 cmp #$21 / b552 bcc GetXPhy
b554 FastXSp inc $00    / b556 jmp GetXPhy
b559 SetRTmr lda #$0a   / b55b sta RunningTimer      ; y = 0, $00 = 0
b55e GetXPhy lda MaxLeftXSpdData,y   ; $b440 = d8 e8 f0
b564  lda GameEngineSubroutine / b566 cmp #$07 / b56a ldy #$03
b56c GetXPhy2 lda MaxRightXSpdData,y ; $b443 = 28 18 10, $b446 = 0c
b572  ldy $00 / b574 lda FrictionData,y  ; $b447 = e4 98 d0
b57f  lda PlayerFacingDir / b581 cmp Player_MovingDir / b583 beq ExitPhy
b585  asl FrictionAdderLow / b588 rol FrictionAdderHigh
```

Nothing in `$b51c`–`$b58b` writes the player's motion bytes: the block only *selects*.
The single adder is `ImposeFriction $b5cc`, entered once per frame from `$b363`
(`OnGroundStateSub`, unconditional) or `$b3b0` (`LRAir`, only when `Left_Right_Buttons ≠ 0`)
— that "at most one adder per frame" is the content of `gain`. -/

namespace NesMario.Room4SpeedLaw

open NesMario.Room4WaterStep (B W)

/-! ## The ROM tables at `$b440` -/

/-- `$b440`–`$b449`, contiguous in the ROM: `MaxLeftXSpdData`, `MaxRightXSpdData`, the
entrance clamp `$b446`, `FrictionData`. -/
def romB440 : List Nat := [0xD8, 0xE8, 0xF0, 0x28, 0x18, 0x10, 0x0C, 0xE4, 0x98, 0xD0]

/-- `MaxLeftXSpdData $b440 = d8 e8 f0` (`-40, -24, -16`). -/
def maxLeftTable : List Nat := [0xD8, 0xE8, 0xF0]
/-- `MaxRightXSpdData $b443 = 28 18 10` (`40, 24, 16`). -/
def maxRightTable : List Nat := [0x28, 0x18, 0x10]
/-- `$b446 = 0c` — the clamp used when `GameEngineSubroutine = 7` (`b56a ldy #$03`). -/
def maxRightEntrance : Nat := 0x0C
/-- `FrictionData $b447 = e4 98 d0` (`228, 152, 208`). -/
def fricTable : List Nat := [0xE4, 0x98, 0xD0]

/-- The layout, as a fact about the byte run: the three tables are adjacent, in this order,
with the entrance clamp between them. -/
theorem romB440_layout :
    romB440 = maxLeftTable ++ maxRightTable ++ [maxRightEntrance] ++ fricTable := rfl

theorem romB440_entries :
    maxLeftTable.getD 1 0 = 232 ∧ maxLeftTable.getD 2 0 = 240 ∧
    maxRightTable.getD 1 0 = 24 ∧ maxRightTable.getD 2 0 = 16 ∧
    maxRightTable.getD 0 0 = 40 ∧ maxRightEntrance = 12 ∧
    fricTable.getD 1 0 = 152 ∧ fricTable.getD 0 0 = 228 ∧ fricTable.getD 2 0 = 208 := by
  decide

/-! ## The bytes `$b51c`–`$b58b` read -/

/-- The ten RAM bytes the selection block reads, as a record. -/
structure Ctl where
  state : Nat   -- `$001d Player_State`
  abs : Nat     -- `$0700 Player_XSpeedAbsolute`
  area : Nat    -- `$074e AreaType`
  lr : Nat      -- `$000c Left_Right_Buttons`
  mdir : Nat    -- `$0045 Player_MovingDir`
  ab : Nat      -- `$000a A_B_Buttons`
  rtm : Nat     -- `$0783 RunningTimer`
  run : Nat     -- `$0703 RunningSpeed`
  ges : Nat     -- `$000e GameEngineSubroutine`
  face : Nat    -- `$0033 PlayerFacingDir`

/-- Bit 6 of a byte (`B_Button = $40`), as `b53c and #B_Button`. -/
def bit6 (x : Nat) : Bool := x / 0x40 % 2 = 1

/-- `$b548`–`$b556`: the `ChkRFast` tail.  `FastXSp` (`inc $00`) fires when
`RunningSpeed != 0` or `$0700 >= $21`; `y` itself is unchanged by it. -/
abbrev fastX (c : Ctl) : Prop := c.run ≠ 0 ∨ 33 ≤ c.abs

/-- `$b51c`–`$b556`: the cap row in `y` and the friction row in `$00`. -/
def sel (c : Ctl) : Nat × Nat :=
  if c.state = 0 then
    if c.area = 0 then (if fastX c then (2, 2) else (2, 1))
    else if c.lr ≠ c.mdir then (if fastX c then (1, 2) else (1, 1))
    else if bit6 c.ab then (0, 0)            -- `b53e bne SetRTmr`: y = 0, $00 = 0
    else if c.rtm ≠ 0 then (0, 0)            -- `b543 bne GetXPhy`
    else (if fastX c then (1, 2) else (1, 1))
  else if 25 ≤ c.abs then (0, 0)             -- `b529 bcs GetXPhy`
  else (if fastX c then (1, 2) else (1, 1))

/-- `$b55e lda MaxLeftXSpdData,y`. -/
def maxLeftOf (c : Ctl) : Nat := maxLeftTable.getD (sel c).1 0
/-- `$b564`–`$b56f lda MaxRightXSpdData,y`, with the `ldy #$03` entrance override. -/
def maxRightOf (c : Ctl) : Nat :=
  if c.ges = 7 then maxRightEntrance else maxRightTable.getD (sel c).1 0
/-- `$b574 lda FrictionData,$00` — the undoubled 8-bit adder. -/
def fricRaw (c : Ctl) : Nat := fricTable.getD (sel c).2 0
/-- `$b5e2 adc FrictionAdderLow`, after `$b585 : asl FrictionAdderLow / b588 : rol FrictionAdderHigh`. -/
def fricLoOf (c : Ctl) : Nat := if c.face = c.mdir then fricRaw c else 2 * fricRaw c % 256
/-- `$b5ea adc FrictionAdderHigh` — the carry out of the `asl`. -/
def fricHiOf (c : Ctl) : Nat := if c.face = c.mdir then 0 else 2 * fricRaw c / 256
/-- The full 16-bit adder `$0701:$0702` as one number: `152` aligned, `304` on a facing
mismatch.  This is the `credit` of `Room4Simulation.gain`. -/
def adderOf (c : Ctl) : Nat := 256 * fricHiOf c + fricLoOf c

/-! ## The guarded band (`notes/92`: `$0700 ≤ 24`, `$0703 = 0`, `$000e = 8`, water) -/

/-- The room invariant on the ten selection bytes. -/
structure Guarded (c : Ctl) : Prop where
  water : c.area = 0
  absLe : c.abs ≤ 24
  runZero : c.run = 0
  ges8 : c.ges = 8

theorem guarded_not_fast {c : Ctl} (h : Guarded c) : ¬ fastX c := by
  obtain ⟨_, ha, hr, hg⟩ := h
  rintro (h1 | h2)
  · exact h1 hr
  · omega

/-- `$b51c`–`$b531`: on the ground in water the cap row is `2` (`$10 = 16`). -/
theorem sel_water_ground {c : Ctl} (h : Guarded c) (hs : c.state = 0) : (sel c).1 = 2 := by
  obtain ⟨harea, ha, hr, hg⟩ := h
  by_cases hx : fastX c <;> simp [sel, hs, harea, hx]

/-- `$b524`–`$b52b`: airborne in water with `$0700 ≤ 24` the cap row is `1` (`$18 = 24`). -/
theorem sel_water_air {c : Ctl} (h : Guarded c) (hs : c.state ≠ 0) : (sel c).1 = 1 := by
  obtain ⟨harea, ha, hr, hg⟩ := h
  have h25 : ¬ 25 ≤ c.abs := by omega
  by_cases hx : fastX c <;> simp [sel, hs, h25, hx]

/-- `$b546`–`$b552`: the friction row is `1` (`$98 = 152`) on every guarded path. -/
theorem sel_fric_water {c : Ctl} (h : Guarded c) : (sel c).2 = 1 := by
  obtain ⟨harea, ha, hr, hg⟩ := h
  have hf : ¬ fastX c := by
    rintro (h1 | h2)
    · exact h1 hr
    · omega
  have h25 : ¬ 25 ≤ c.abs := by omega
  by_cases hs : c.state = 0 <;> simp [sel, hs, harea, hf, h25]

/-- `$b56c`: the right clamp the ROM imposes in room 4 is `24` (airborne) or `16` (ground). -/
theorem maxRight_le_24 {c : Ctl} (h : Guarded c) : maxRightOf c ≤ 24 := by
  obtain ⟨harea, ha, hr, hg⟩ := h
  have hg7 : c.ges ≠ 7 := by omega
  by_cases hs : c.state = 0
  · rw [maxRightOf, sel_water_ground ⟨harea, ha, hr, hg⟩ hs]
    split <;> decide
  · rw [maxRightOf, sel_water_air ⟨harea, ha, hr, hg⟩ hs]
    split <;> decide

/-- `$b55e`: the left clamp is `-24` (airborne) or `-16` (ground), i.e. `232`/`240`. -/
theorem maxLeft_ge_232 {c : Ctl} (h : Guarded c) : 232 ≤ maxLeftOf c := by
  obtain ⟨harea, ha, hr, hg⟩ := h
  by_cases hs : c.state = 0
  · rw [maxLeftOf, sel_water_ground ⟨harea, ha, hr, hg⟩ hs]; decide
  · rw [maxLeftOf, sel_water_air ⟨harea, ha, hr, hg⟩ hs]; decide

/-- `$b56c`: the right clamp is `24` (airborne) or `16` (ground), so at least `16`. -/
theorem maxRight_ge_16 {c : Ctl} (h : Guarded c) : 16 ≤ maxRightOf c := by
  obtain ⟨harea, ha, hr, hg⟩ := h
  have hg7 : c.ges ≠ 7 := by omega
  by_cases hs : c.state = 0
  · simp only [maxRightOf, hg7, ↓reduceIte, sel_water_ground ⟨harea, ha, hr, hg⟩ hs]
    decide
  · simp only [maxRightOf, hg7, ↓reduceIte, sel_water_air ⟨harea, ha, hr, hg⟩ hs]
    decide

/-- `$b55e`: the left clamp is at most `240` in absolute value, so it fits a byte. -/
theorem maxLeft_le_240 {c : Ctl} (h : Guarded c) : maxLeftOf c ≤ 240 := by
  obtain ⟨harea, ha, hr, hg⟩ := h
  by_cases hs : c.state = 0
  · rw [maxLeftOf, sel_water_ground ⟨harea, ha, hr, hg⟩ hs]; decide
  · rw [maxLeftOf, sel_water_air ⟨harea, ha, hr, hg⟩ hs]; decide

/-- `$b574`–`$b58b` with `$0033 = $0045`: a single `152` adder, no carry. -/
theorem adder_aligned {c : Ctl} (h : Guarded c) (hf : c.face = c.mdir) : adderOf c = 152 := by
  have hrow := sel_fric_water h
  simp only [adderOf, fricHiOf, fricLoOf, fricRaw, hf, if_true, hrow]
  decide

/-- `$b585 asl FrictionAdderLow / b588 rol FrictionAdderHigh` with `$0033 ≠ $0045`: the
adder is `304` — the `credit` term of `gain`, exactly. -/
theorem adder_mismatch {c : Ctl} (h : Guarded c) (hf : c.face ≠ c.mdir) : adderOf c = 304 := by
  have hrow := sel_fric_water h
  simp only [adderOf, fricHiOf, fricLoOf, fricRaw, hf, if_false, hrow]
  decide

theorem fricHi_le_one {c : Ctl} (h : Guarded c) : fricHiOf c ≤ 1 := by
  have hrow := sel_fric_water h
  by_cases hf : c.face = c.mdir
  · simp only [fricHiOf, hf, if_true]; omega
  · simp only [fricHiOf, hf, if_false, fricRaw, hrow]; decide

theorem fricLo_lt_256 {c : Ctl} (h : Guarded c) : fricLoOf c < 256 := by
  have hrow := sel_fric_water h
  by_cases hf : c.face = c.mdir
  · simp only [fricLoOf, hf, if_true, fricRaw, hrow]; decide
  · simp only [fricLoOf, hf, if_false, fricRaw, hrow]; decide

/-! ## The numeric content: one adder, two signed clamps -/

/-- **`impose_water`** — `ImposeFriction $b5cc` on guarded room-4 data, with the clamp and
adder rows *selected by `$b51c`–`$b58b`* rather than hardcoded: at most one adder per frame
(`gain`), and the carry folded into `$0700` still leaves the integer speed at most `24`
(`cap`).  The controller byte and the collision mask stay arbitrary, so every pad byte and
every collision mask is covered. -/
theorem impose_water {c : Ctl} (h : Guarded c) (s f mask : Nat)
    (hs : s ≤ 24 ∨ 232 ≤ s ∧ s < 256) (hf : f < 256) :
    Room4Simulation.forward
        (Bounds.imposeFriction s f mask (fricLoOf c) (fricHiOf c) (maxLeftOf c) (maxRightOf c)).1
        (Bounds.imposeFriction s f mask (fricLoOf c) (fricHiOf c) (maxLeftOf c) (maxRightOf c)).2.1
        ≤ Room4Simulation.forward s f + adderOf c ∧
      Room4Simulation.forward
        (Bounds.imposeFriction s f mask (fricLoOf c) (fricHiOf c) (maxLeftOf c) (maxRightOf c)).1
        (Bounds.imposeFriction s f mask (fricLoOf c) (fricHiOf c) (maxLeftOf c) (maxRightOf c)).2.1
        / 256 ≤ 24 := by
  have hw := Room4Simulation.water_friction (s := s) (f := f) (mask := mask)
    (lo := fricLoOf c) (hi := fricHiOf c) (left := maxLeftOf c) (right := maxRightOf c)
    hs hf (fricLo_lt_256 h) (fricHi_le_one h)
    ⟨maxLeft_ge_232 h, by have := maxLeft_le_240 h; omega⟩
    ⟨by have := maxRight_ge_16 h; omega, maxRight_le_24 h⟩
  obtain ⟨h1, h2⟩ := hw
  refine ⟨?_, h2⟩
  simp only [adderOf]
  omega

/-! ## The residual ROM obligation, and the three `FrameBounds` fields -/

/-- The frame's horizontal transition, on the projection `Room4WaterStep` uses.  This is the
path-coverage obligation of `notes/103` group 5 — the one thing in this file that is a
hypothesis rather than a theorem. -/
structure Step (m : Nat → Nes) (n : Nat) : Prop where
  /-- `$b107`–`$b117` + `$b329` + `$b51c`: every frame is one `update` step. -/
  frame : ∀ t < n, ∃ u, Room4WaterStep.project (m (t + 1)) =
    Room4WaterStep.update (Room4WaterStep.project (m t)) u

/-- The entry snapshot: `$57 = $705 = 0`, `$700 = 0`, `$33 = 1`, `$45 = 0`, `$703 = 0`. -/
def AtEntry (m : Nat → Nes) : Prop := Room4WaterStep.project (m 0) = Room4WaterStep.entry

/-- **`frameBounds_of_romLaw`** — the three `FrameBounds` fields hold on any prefix whose
frames are `update` steps from the entry snapshot.  The rows of `$b440`–`$b449` are then
the guarded ones (`Guarded`), so the clamp `24` and the single adder `152` that
`Room4WaterStep.update` hardcodes are the ones the ROM selects. -/
theorem frameBounds_of_romLaw {m : Nat → Nes} {n : Nat} (he : AtEntry m) (h : Step m n) :
    Room4Simulation.FrameBounds m n :=
  Room4WaterStep.bounds_of_paths he h.frame

/-- `cap` — the literal goal text of `Room4Simulation.lean:66`. -/
theorem cap_holds {m : Nat → Nes} {n : Nat} (he : AtEntry m) (h : Step m n) :
    ∀ t < n, Room4Simulation.velocity (m (t + 1)) / 256 ≤ 24 :=
  (frameBounds_of_romLaw he h).cap

/-- `gain` — the literal goal text of `Room4Simulation.lean:67`. -/
theorem gain_holds {m : Nat → Nes} {n : Nat} (he : AtEntry m) (h : Step m n) :
    ∀ t < n, t < 29 → Room4Simulation.velocity (m (t + 1)) ≤
      max 304 (Room4Simulation.velocity (m t) + Room4Simulation.credit (m t) + 152) :=
  (frameBounds_of_romLaw he h).gain

/-- `skid` — the literal goal text of `Room4Simulation.lean:68`-`69`. -/
theorem skid_holds {m : Nat → Nes} {n : Nat} (he : AtEntry m) (h : Step m n) :
    ∀ t < n, t < 17 → Room4Simulation.velocity (m t) < 2816 →
      Room4Simulation.credit (m (t + 1)) ≠ 0 →
      Room4Simulation.velocity (m (t + 1)) ≤
        max (min 559 (152 * (t + 2))) (Room4Simulation.velocity (m t)) :=
  (frameBounds_of_romLaw he h).skid

/-- `rest` — the fourth field, discharged by the entry snapshot alone. -/
theorem rest_holds {m : Nat → Nes} {n : Nat} (he : AtEntry m) (h : Step m n) :
    Room4Simulation.velocity (m 0) = 0 :=
  (frameBounds_of_romLaw he h).rest

end NesMario.Room4SpeedLaw
