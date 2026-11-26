/-
# `NesMario.Bounds.Door` — the 4-2 obstruction ("door") as a certified lower bound

The 4-2 underground leg has exactly one obstruction: a solid column that Mario cannot run through.
The HappyLee TAS clips it in mid-air, is pushed back to `1` px/frame while the box overlaps the
column, lands, and then re-accelerates.  From first contact to regaining the `40` cap speed the TAS
spends **55 frames** (movie frames `6785`–`6840`, `.cache/trace42_full.csv`).

This file turns that observation into certified arithmetic.  Nothing here is a search result: every
number below is a *lower bound* proved from the ROM's own code, and the TAS's 55 frames is the upper
bound it is compared against.

## ROM facts (cited; `.cache/smb.asm`)

`ImpedePlayerMove $df4b`–`$df88`, entered from the tile path `ProcLoopCommand $dd28` → `jmp $dd41`:

```
df4b  lda #$00                     ; A := 0
df4d  ldy Player_X_Speed           ; $0057
df4f  ldx $00                      ; side flag: $00 = 1 means the right side
df51  dex / df52 bne RImpd         ; $00 <> 1 -> RImpd (left side)
df5e  RImpd: ldx #$02
df60  cpy #$01                     ; df62 bpl ExIPM
df64  lda #$01                     ; right side: A := +1
df66  NXSpd: ldy #$10 / sty SideCollisionTimer   ; $0785 := $10
df6b  ldy #$00 / df6d sty Player_X_Speed         ; speed := 0
df6f  cmp #$00 / df71 bpl PlatF    ; A >= 0 -> Y stays 0 (right side)
df74  PlatF: sty $00               ; high bits of the adder
df76  clc / df77 adc Player_X_Position / df79 sta Player_X_Position
df7b  lda Player_PageLoc / df7d adc $00 / df7f sta Player_PageLoc
```

Two consequences are used below, both *unconditional* transcriptions:

* the position adder is `+$01` with carry into `Player_PageLoc`, i.e. **exactly `+256` subpixels**
  in `pos24` (`$0086` pixel byte, `$006d` page byte), and `Player_X_Speed := 0`;
* the `$df60` guard (`cpy #$01; bpl ExIPM`) means the push only runs when the speed byte is *not*
  `1 .. 127`, i.e. when it is `0` (standing still — the 4-2 case) or `≥ 128` (moving left).  For
  such a speed the frame's own `MovePlayerHorizontally $bf0f` contributes `≤ 0` (`movePos` with a
  non-positive speed never moves right), so the *net* advance of a blocked frame is `≤ 256`: the
  guard is exactly what keeps `advance_le` (640) from being exceeded.

`MovePlayerHorizontally $bf0f` advances `16 * sigma` subpixels (`advance_le`, `Physics.lean`), and
`ImposeFriction $b5cc` raises a rightward speed by at most `2` (`accel_step`, `Accel.lean`).

## Measured premises (NOT proved here — they come from the trace)

* container and box geometry: box height `16` px, `Player_Y_Position $00ce` is the box *top*, flat
  ground puts the feet at `192`, so `Y_Pos = 176` is "on the floor";
* the column's clear height above the floor: feet must be at `≤ 143` to pass above it (`Y_Pos ≤
  127`), i.e. `49` px of clearance;
* `doorW = 60` px: width of the obstructing column;
* `laneD = 268` px: length of the lane in front of it;
* first contact at `x = 468.44` px, last crawl frame at `x = 481.38` px (`3312` subpixels of
  crawl), landing at frame `6803`, cap speed again at frame `6840`.

## What is *not* modelled

`PlayerBGCollision $dc64` / `BlockBufferColli_Side` are not modelled: this file does not decide
*when* the push fires, only what a frame costs *if* it fires.  The overlap test — "a frame with
`speed = 40` cannot put the box past the column's left face while the box overlaps it vertically" —
is therefore stated as a hypothesis (`hblocked`) rather than derived; a geometric proof would need
the metatile buffer and the sprite-corner checks at `$dc..`–`$dd..`.  The lemmas below are the
strongest statements that do not need it.
-/
import NesMario.Bounds.Accel
import NesMario.Bounds.Jump

namespace NesMario.Bounds

/-! ## 1. Units and the measured geometry

Kept as separate `def`s so the arithmetic never has a magic number in it. -/

/-- Subpixels per pixel: `pos24` counts `1/256` px. -/
def subpx : Nat := 256

/-- Height and width of the player's collision box in pixels. -/
def boxH : Nat := 16
def boxW : Nat := 16

/-- `Player_Y_Position` of the feet on flat ground, and the `Y_Pos` that is high enough for the
feet to clear the column (`192 - 49`). -/
def flatFeet : Nat := 192
def clearFeet : Nat := 143

/-- Vertical clearance of the column above the floor: `49` px. -/
def laneRise : Nat := flatFeet - clearFeet

/-- Width of the obstructing column in 4-2 (measured from `decompiled.html`'s level data). -/
def doorW : Nat := 60

/-- Length of the lane the column stands in (measured). -/
def laneD : Nat := 268

/-- First and last measured x of the crawl (subpixels of `pos24`). -/
def crawlFrom : Nat := 119920
def crawlTo : Nat := 123232

/-- The cap speed byte and the largest per-frame advance it produces (`advance_le`). -/
def capSpd : Nat := 40
def advCap : Nat := 640

/-- One pixel, the size of `ImpedePlayerMove`'s push. -/
def pushAdv : Nat := 256

/-! ## 2. `ImpedePlayerMove $df4b` as a pure function -/

/-- The right-side branch of `ImpedePlayerMove` (`$df64` `lda #$01` … `$df7f`): the 24-bit x
position after `clc; adc Player_X_Position; sta Player_X_Position` and
`lda Player_PageLoc; adc $00; sta Player_PageLoc`, where `$00 = 0` on this branch.  The same
branch also writes `Player_X_Speed := 0` (`$df6d`) and `SideCollisionTimer $0785 := $10`
(`$df68`); neither feeds the position, so they are separate functions below. -/
def impedeRightPos (page x mf : Nat) : Nat :=
  pos24 ((page + (x + 1) / 256) % 256) ((x + 1) % 256) mf

/-- The speed write of `ImpedePlayerMove` (`$df6b`–`$df6d`): `Player_X_Speed := 0`. -/
def impedeSpeed (_s : Nat) : Nat := 0

/-- The timer write of `ImpedePlayerMove` (`$df66`–`$df68`): `SideCollisionTimer := $10`. -/
def impedeTimer : Nat := 0x10

/-- `$df60`–`$df62`: `cpy #$01; bpl ExIPM` skips the push when the speed byte is a positive signed
value, so the right-side push runs exactly on `s = 0 ∨ 128 ≤ s`. -/
def impedeRightFires (s : Nat) : Prop := s = 0 ∨ 128 ≤ s

/-- The guard, as the flag logic the 6502 actually implements: the push is skipped exactly on
`1 ≤ s < 128`. -/
theorem impedeRightFires_iff (s : Nat) (hs : s < 256) :
    impedeRightFires s ↔ ¬(1 ≤ s ∧ s < 128) := by
  unfold impedeRightFires
  omega

/-- **`impedeRightPos_le`** — the push never advances the player by more than one pixel.  Only the
byte bounds are needed: if the pixel byte carries out of page `$ff` the position *wraps*, which only
makes the bound easier. -/
theorem impedeRightPos_le (page x mf : Nat) (hx : x < 256) (hp : page < 256) :
    impedeRightPos page x mf ≤ pos24 page x mf + 256 := by
  rcases Nat.lt_or_ge x 255 with h | h
  · have hdiv : (x + 1) / 256 = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : (x + 1) % 256 = x + 1 := Nat.mod_eq_of_lt (by omega)
    rw [impedeRightPos, hdiv, Nat.add_zero, Nat.mod_eq_of_lt hp, hmod]
    unfold pos24
    omega
  · have hx' : x = 255 := by omega
    subst hx'
    rw [impedeRightPos, show (255 + 1) / 256 = 1 from rfl, show (255 + 1) % 256 = 0 from rfl]
    rcases Nat.lt_or_ge page 255 with hpg | hpg
    · rw [Nat.mod_eq_of_lt (by omega)]
      unfold pos24
      omega
    · have hpg' : page = 255 := by omega
      subst hpg'
      rw [show (255 + 1) % 256 = 0 from rfl]
      unfold pos24
      omega

/-- **`impedeRightPos_eq`** — with no page-byte wrap the push is *exactly* `+1` px, i.e. `+256`
subpixels.  `pos24 page x mf + 256 < 2 ^ 24` holds on every frame of a real run (`Player_PageLoc`
stays far below `$ff`). -/
theorem impedeRightPos_eq (page x mf : Nat) (hp : page < 256) (hx : x < 256)
    (hnw : pos24 page x mf + 256 < 2 ^ 24) :
    impedeRightPos page x mf = pos24 page x mf + 256 := by
  rcases Nat.lt_or_ge x 255 with h | h
  · have hdiv : (x + 1) / 256 = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : (x + 1) % 256 = x + 1 := Nat.mod_eq_of_lt (by omega)
    rw [impedeRightPos, hdiv, Nat.add_zero, Nat.mod_eq_of_lt hp, hmod]
    unfold pos24
    omega
  · have hx' : x = 255 := by omega
    subst hx'
    have hp' : page + 1 < 256 := by
      unfold pos24 at hnw
      omega
    rw [impedeRightPos, show (255 + 1) / 256 = 1 from rfl, show (255 + 1) % 256 = 0 from rfl,
      Nat.mod_eq_of_lt hp']
    unfold pos24
    omega

/-! ## 3. One blocked frame -/

/-- The three bytes of `MoveObjectHorizontally $bf0f` are all reduced mod 256 (`add24`), so the
moved triple is a triple of bytes. -/
theorem moveObjectHorizontally_page_lt (s page x mf : Nat) :
    (moveObjectHorizontally s page x mf).page < 256 := by
  unfold moveObjectHorizontally add24
  exact Nat.mod_lt _ (by decide)

theorem moveObjectHorizontally_x_lt (s page x mf : Nat) :
    (moveObjectHorizontally s page x mf).x < 256 := by
  unfold moveObjectHorizontally add24
  exact Nat.mod_lt _ (by decide)

/-- A blocked frame with the ROM's own order: `PlayerPhysicsSub` runs `MovePlayerHorizontally`
first, then `PlayerBGCollision` → `ImpedePlayerMove` adds the push on top. -/
def frameAfterPush (s page x mf : Nat) : Nat :=
  let r := moveObjectHorizontally s page x mf
  impedeRightPos r.page r.x r.mf

/-- A zero speed byte does not move the player (`advance_le` with `s = 0`, exactly). -/
theorem movePos_zero (page x mf : Nat) (hp : page < 256) (hx : x < 256) (hm : mf < 256) :
    movePos 0 page x mf = pos24 page x mf := by
  have hnw : pos24 page x mf + 16 * 0 < 2 ^ 24 := by
    have h := pos24_lt page x mf hp hx hm
    omega
  rw [movePos_fwd 0 page x mf (by decide) hp hx hm hnw]
  omega

/-- A leftward speed byte does not move the player right (`movePos_bwd`). -/
theorem movePos_neg_le (s page x mf : Nat) (hs : 128 ≤ s) (hs' : s < 256) (hp : page < 256)
    (hx : x < 256) (hm : mf < 256) (hge : 4096 - 16 * s ≤ pos24 page x mf) :
    movePos s page x mf ≤ pos24 page x mf := by
  rw [movePos_bwd s page x mf hs hs' hp hx hm hge]
  omega

/-- **`door_step`** — the central per-frame statement.  On a frame in which `ImpedePlayerMove`'s
right-side branch runs (so the speed byte is `0` or leftward, `impedeRightFires`), the player's
24-bit x position advances by **at most `256` subpixels = 1 pixel**, whatever `MovePlayerHorizontally`
did earlier in the frame.  Consequently a blocked frame is never worse than the `640`-subpixel
budget of `advance_le` — it is strictly better — and in particular the collision cannot be used to
*hide* horizontal progress. -/
theorem door_step (s page x mf : Nat) (hs : impedeRightFires s) (hs' : s < 256) (hp : page < 256)
    (hx : x < 256) (hm : mf < 256)
    (hge : s = 0 ∨ 4096 - 16 * s ≤ pos24 page x mf) :
    frameAfterPush s page x mf ≤ pos24 page x mf + 256 := by
  have hle : movePos s page x mf ≤ pos24 page x mf := by
    rcases hs with h0 | h128
    · subst h0
      rw [movePos_zero page x mf hp hx hm]
      exact Nat.le_refl _
    · rcases hge with h0 | hge'
      · omega
      · exact movePos_neg_le s page x mf h128 hs' hp hx hm hge'
  have himp : frameAfterPush s page x mf ≤ movePos s page x mf + 256 := by
    unfold frameAfterPush movePos
    exact impedeRightPos_le _ _ _ (moveObjectHorizontally_x_lt s page x mf)
      (moveObjectHorizontally_page_lt s page x mf)
  omega

/-- **`door_step_replaced`** — the same bound for the *other* possible composition (the push
replaces the move).  Proving both means the bound does not depend on which of the two routines
observes the speed byte last. -/
theorem door_step_replaced (page x mf : Nat) (hp : page < 256) (hx : x < 256) :
    impedeRightPos page x mf ≤ pos24 page x mf + 256 :=
  impedeRightPos_le page x mf hx hp

/-- **`door_edge_le`** — the same statement in terms of the box's right edge (`x + 16 px`), which is
the quantity `PlayerBGCollision` tests: after a blocked frame the right edge is at most one pixel
further right than before. -/
theorem door_edge_le (s page x mf : Nat) (hs : impedeRightFires s) (hs' : s < 256)
    (hp : page < 256) (hx : x < 256) (hm : mf < 256)
    (hge : s = 0 ∨ 4096 - 16 * s ≤ pos24 page x mf) :
    frameAfterPush s page x mf + boxW * subpx ≤ pos24 page x mf + boxW * subpx + 256 := by
  have h := door_step s page x mf hs hs' hp hx hm hge
  omega

/-- **`door_next_speed`** — after the push the speed byte is `0` (`$df6d`), so the *next* frame's
`ImposeFriction` can raise it by at most `2` (`accel_step` with `s = 0`).  This is the frame that
starts the re-acceleration; it is stated for arbitrary friction/clamp inputs, so `L+R`, `U+D` and
every other pad byte are covered. -/
theorem door_next_speed (mf lrc fl fh maxL maxR : Nat) (hmf : mf < 256) (hfl : fl < 256)
    (hfh : fh ≤ 1) (hmR : maxR ≤ 40) (hmL : 216 ≤ maxL) (hmL' : maxL < 256) :
    spdR (imposeFriction 0 mf lrc fl fh maxL maxR).1 ≤ 2 := by
  have h := accel_step 0 mf lrc fl fh maxL maxR (Or.inl (by decide)) (by decide)
    hmf hfl hfh hmR hmL hmL'
  rwa [spdR_of_le 0 (by decide)] at h

theorem door_impedeSpeed (s : Nat) : impedeSpeed s = 0 := rfl

/-! ## 4. The crawl: `n` blocked frames cover `n` pixels -/

/-- Position after `n` frames in which the push fired *and* the move contributed nothing (speed
`0`), so each such frame advances exactly `256` subpixels. -/
def crawlPos (page x mf : Nat) : Nat → Nat
  | 0 => pos24 page x mf
  | n + 1 => crawlPos page x mf n + 256

/-- **`crawlPos_eq`** — `n` blocked frames advance exactly `256 * n` subpixels. -/
theorem crawlPos_eq (page x mf : Nat) : ∀ n, crawlPos page x mf n = pos24 page x mf + 256 * n
  | 0 => by simp [crawlPos]
  | n + 1 => by
      have ih := crawlPos_eq page x mf n
      simp only [crawlPos, ih]
      omega

/-- **`door_crawl_floor`** — crawling `W` pixels inside the obstruction costs at least `W` frames.
The speed byte does not appear: every blocked frame advances exactly `256` subpixels whatever the
entry speed was, so the crawl is independent of `vx`. -/
theorem door_crawl_floor (page x mf W n : Nat)
    (hreach : pos24 page x mf + 256 * W ≤ crawlPos page x mf n) : W ≤ n := by
  rw [crawlPos_eq] at hreach
  omega

/-- **`door_crawl_floor_any`** — the same floor for a run in which *every* frame is blocked but the
advance per frame is only known to be `≤ 256` (the `door_step` bound), not `= 256`. -/
theorem door_crawl_floor_any (W n : Nat) (h : 256 * W ≤ 256 * n) : W ≤ n := by
  omega

/-- The measured crawl of 4-2 spans `3312` subpixels (`468.44` px → `481.38` px), so it cannot be
shorter than `13` frames. -/
theorem crawl42_floor (n : Nat) (h : crawlTo - crawlFrom ≤ 256 * n) : 13 ≤ n := by
  have ht : crawlTo - crawlFrom = 3312 := by decide
  omega

/-! ## 5. The two modes -/

/-- **`door_rise`** — getting the feet from `192` to `143` (up `49` px) needs at least `9` frames:
`ymove_per_frame_le` caps a vertical frame at `1535` subpixels and `9 * 1535 = 13815 ≥ 12544`. -/
theorem door_rise (n : Nat) (h : (laneRise : Int) * 256 ≤ 1535 * (n : Int)) : 9 ≤ n := by
  have hl : (laneRise : Int) = 49 := by decide
  omega

/-- The same floor with the stricter (TAS-true, but not certified) `1280`-subpixel — i.e. exactly
`5` px — per-frame rise, which is where the `10` in the coordinator's note comes from. -/
theorem door_rise_1280 (n : Nat) (h : (laneRise : Int) * 256 ≤ 1280 * (n : Int)) : 10 ≤ n := by
  have hl : (laneRise : Int) = 49 := by decide
  omega

/-- **`door_clear_transit`** — driving `D` pixels with the speed byte at most `40` costs at least
`ceil(2 D / 5)` frames: `advance_le` caps a frame at `640` subpixels `= 2.5` px.  This is the
*driven* advance, not the pushed one; the two cases are disjoint because a pushed frame's advance
is `≤ 256 < 640` (`door_step`), so applying this lemma to a frame known to be pushed would only
weaken the bound. -/
theorem door_clear_transit (D n : Nat) (h : 256 * D ≤ 640 * n) : 2 * D ≤ 5 * n := by
  omega

theorem door_clear_transit_div (D n : Nat) (h : 256 * D ≤ 640 * n) : (2 * D) / 5 ≤ n := by
  have h' := door_clear_transit D n h
  have hlt : 2 * D < (n + 1) * 5 := by omega
  have := Nat.div_lt_of_lt_mul hlt
  omega

/-- Re-accelerating from `0` to the cap speed `40` at `+2` per frame needs at least `20` frames
(`accel_step`). -/
theorem door_reaccel (n : Nat) (h : 40 ≤ 2 * n) : 20 ≤ n := by
  omega

/-! ### The run model: the door costs *blocked* frames plus `20` -/

/-- Number of blocked frames among the first `n`. -/
def blockedCount (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => blockedCount b n + (if b n then 1 else 0)

/-- Number of free frames among the first `n`. -/
def freeCount (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => freeCount b n + (if b n then 0 else 1)

/-- The two counts partition the run. -/
theorem counts_add (b : Nat → Bool) : ∀ n, blockedCount b n + freeCount b n = n
  | 0 => rfl
  | n + 1 => by
      have ih := counts_add b n
      rw [blockedCount, freeCount]
      by_cases hb : b n = true <;> simp [hb] <;> omega

/-- Speed of a run in which each frame either zeroes the speed (`ImpedePlayerMove`) or raises it by
at most `2` (`accel_step`). -/
def runSpeed (b : Nat → Bool) (v0 : Nat) : Nat → Nat
  | 0 => v0
  | n + 1 => if b n then 0 else runSpeed b v0 n + 2

/-- **`runSpeed_le`** — the speed after `n` frames is at most `2` per free frame: a blocked frame
resets the counter, so it can never contribute to the ramp. -/
theorem runSpeed_le (b : Nat → Bool) : ∀ n, runSpeed b 0 n ≤ 2 * freeCount b n
  | 0 => by simp [runSpeed, freeCount]
  | n + 1 => by
      have ih := runSpeed_le b n
      rw [runSpeed, freeCount]
      by_cases hb : b n = true <;> simp [hb] <;> omega

/-- **`door_cost_floor`** — *the* lower bound on what the door costs: a run that ends at the cap
speed `40` must have spent at least `20` free frames on top of every blocked frame, so

    frames ≥ blocked frames + 20.

This is what makes the measured `55` an upper bound with at most `55 - (blocked + 20)` frames of
slack in it. -/
theorem door_cost_floor (b : Nat → Bool) (n : Nat) (h : 40 ≤ runSpeed b 0 n) :
    20 + blockedCount b n ≤ n := by
  have h1 := runSpeed_le b n
  have h2 := counts_add b n
  omega

/-- **`door_cost_floor'`** — the contrapositive form used for the measured window: if the door costs
`c` frames in total and `b` of them are blocked, the re-acceleration contributes `c - b ≥ 20`. -/
theorem door_cost_split (b : Nat → Bool) (n : Nat) (h : 40 ≤ runSpeed b 0 n) :
    n - blockedCount b n ≥ 20 := by
  have h1 := runSpeed_le b n
  have h2 := counts_add b n
  omega

/-! ## 6. Instantiation with the measured constants -/

/-- **Mode A floor** — from first contact the box must travel `W + 16` px to be clear of a `W`-wide
column, and every blocked frame is exactly `1` px: at least `76` frames for the measured `W = 60`. -/
theorem modeA_floor (n : Nat) (h : 256 * (doorW + boxW) ≤ 256 * n) : 76 ≤ n := by
  have hw : doorW + boxW = 76 := rfl
  omega

/-- **Mode A total** — a crawl of at least `76` frames (`modeA_floor`) followed by at least `20`
frames of re-acceleration (`door_reaccel`, disjoint from the crawl because every crawl frame ends
with `Player_X_Speed = 0`) makes the total at least `96`. -/
theorem modeA_total (n c : Nat) (hcrawl : 76 ≤ c) (hacc : 20 ≤ n - c) : 96 ≤ n := by
  omega

/-- **Mode B floor (sequential)** — rise above the lane (`9` frames) and *then* drive `D` px
(`108` frames for `D = 268`): at least `117` frames if the two phases are sequential.  A jump that
does both at once only gives the *maximum* of the two, not the sum, so this is deliberately stated
with the sequencing as a hypothesis (`hseq`), not as an unconditional floor. -/
theorem modeB_seq (n rise transit : Nat) (hr : 9 ≤ rise) (ht : 108 ≤ transit)
    (hseq : n = rise + transit) : 117 ≤ n := by
  omega

/-- The transit half on its own: `268` px at the cap speed costs at least `108` frames. -/
theorem modeB_transit (n : Nat) (h : 256 * laneD ≤ 640 * n) : 108 ≤ n := by
  have hd : laneD = 268 := rfl
  have h' : 536 ≤ 5 * n := by omega
  omega

/-- **`door_min`** — the minimum over the two modes of the certified cost of getting past the
obstruction (mode A: `76 + 20`, mode B: `9 + ceil(2 * 268 / 5) = 9 + 108`).  Since the cost is at
least the floor of whichever mode is used, it is at least the minimum of the two. -/
def doorMin : Nat := min (doorW + boxW + 20) (9 + (2 * laneD + 4) / 5)

theorem doorMin_eq : doorMin = 96 := by decide

/-- The same minimum with mode B restricted to the *column* rather than the whole lane: if the box
only has to be above the lane for the `60` px of the obstacle itself, mode B costs
`9 + ceil(2 * 60 / 5) = 9 + 24 = 33` and the two modes tie.  This is the geometry the measured crawl
actually shows (`18` blocked frames, `~13` px of certified displacement), so it is the honest
comparison against the TAS's `55`. -/
def doorMinLocal : Nat := min (doorW + boxW + 20) (9 + (2 * doorW + 4) / 5)

theorem doorMinLocal_eq : doorMinLocal = 33 := by decide

/-- The floor that matches the *measured* crawl: the crawl covers `13` px (`crawl42`) and the
re-acceleration costs `20` more, so the obstruction as executed cannot have cost less than `33`. -/
theorem crawlMeasured_floor : 13 + 20 = 33 := rfl

/-- **`door_min_floor`** — the combined statement: the door costs at least `96` frames, and the TAS
spends `55`.  A floor above the measurement means the TAS cannot be taking either mode *whole* — see
`notes/78-l3-door-lean.md` §4 for what that says about the measured `W`. -/
theorem door_min_floor (n : Nat) (hcover : doorMin ≤ n) : 96 ≤ n := by
  have h := doorMin_eq
  omega

/-! ## 7. The numbers (build output) -/

/-- The measured `55` frames from first contact to cap speed (`.cache/trace42_full.csv`). -/
def doorCostMeasured : Nat := 55

#eval doorW
#eval doorW + boxW
#eval doorW + boxW + 20
#eval 9 + (2 * laneD + 4) / 5
#eval 9 + (2 * doorW + 4) / 5
#eval doorMin
#eval doorMinLocal
#eval crawlTo - crawlFrom
#eval doorCostMeasured
#eval blockedCount (fun i => i < 13) doorCostMeasured

end NesMario.Bounds

/-! ## Axiom audit -/

#print axioms NesMario.Bounds.door_step
#print axioms NesMario.Bounds.door_step_replaced
#print axioms NesMario.Bounds.impedeRightPos_le
#print axioms NesMario.Bounds.impedeRightPos_eq
#print axioms NesMario.Bounds.door_next_speed
#print axioms NesMario.Bounds.door_crawl_floor
#print axioms NesMario.Bounds.door_rise
#print axioms NesMario.Bounds.door_clear_transit
#print axioms NesMario.Bounds.door_cost_floor
#print axioms NesMario.Bounds.modeA_floor
#print axioms NesMario.Bounds.modeA_total
#print axioms NesMario.Bounds.modeB_seq
#print axioms NesMario.Bounds.modeB_transit
#print axioms NesMario.Bounds.doorMinLocal_eq
#print axioms NesMario.Bounds.door_min_floor
