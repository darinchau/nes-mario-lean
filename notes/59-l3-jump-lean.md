# 59 — L3 jump: the vertical half of the player physics in Lean

Status: **current**. Code: `NesMario/Bounds/Jump.lean` (builds clean, no `sorry`, no new axioms).
Harness: `tools/lemtest/` (`lemmodel.py`, `grid.py`, `sweep.py`, `apex.py`, `runall.py`; captured
output in `tools/lemtest/out/`).
Result: `lemtest: 12673/12673 states matched` (8909/8909 airborne frames of the HappyLee TAS,
3764/3764 injected states, 335/335 jump apexes).

This note is the companion of `NesMario/Bounds/Physics.lean` (horizontal half, notes 38/48): the
same style — the equation exactly as the 6502 computes it, the decimal table, the lemma that the
route bound consumes — but for `ImposeGravity`/`InitJS`/`JumpSwimSub` instead of
`MoveObjectHorizontally`/`ImposeFriction`.

## 1. What the ROM does, and where

All addresses in `.cache/smb.asm` (= `decompiled.html`).

| Address | Code | Meaning |
|---|---|---|
| `$bf4d` | `MovePlayerVertically` | `ldy #$00`, `lda VerticalForce` (`$0709`), `jsr ImposeGravitySprObj`, then `$0416/$0433/$00ce` bookkeeping |
| `$bfad` | `ImposeGravitySprObj` | `lda #$02 / sta $02` (max speed = 4), `lda #$00 / pha`, fall into `ImposeGravity` |
| `$bfd7` | `ImposeGravity` | the accumulator step below |
| `$bfd8`–`$bfdf` | | `YMF_Dummy += Y_MoveForce` (carry `c₁`) |
| `$bfe2`–`$bfe9` | | `$07 := $00` if `Y_Speed < $80`, else `$ff` |
| `$bfeb`–`$bfed` | | `Y_Position += Y_Speed + c₁` (carry `c₂`) |
| `$bfef`–`$bff3` | | `Y_HighPos += $07 + c₂` |
| `$bff5`–`$bffb` | | `Y_MoveForce += force` (carry `c₃`) |
| `$bffe`–`$c002` | | `Y_Speed += c₃` |
| `$c004`–`$c00d` | | clamp test: `cmp $02 / bmi` and `MoveForce cmp #$80 / bcc` |
| `$c00f`–`$c015` | | clamp: `Y_Speed := $02`, `Y_MoveForce := 0` |
| `$c018`/`$c019` | | `pla / beq ExVMove` — the pushed `$00` of `$bfaf` skips `$c01b`–`$c043` (the upward-force half), so `$0709` is the **only** force the player feels |
| `$b424` | `JumpMForceData` | `20 20 1e 28 28 0d 04` |
| `$b42b` | `FallMForceData` | `70 70 60 90 90 0a 09` |
| `$b432` | `PlayerYSpdData` | `fc fc fc fb fb fe ff` (jump impulse, index → `Y_Speed`) |
| `$b439` | `InitMForceData` | `00 00 00 00 00 80 00` (`Y_MoveForce` at the impulse) |
| `$b4bb`–`$b4d1` | | `jumpIndex`: `XSpeedAbsolute` thresholds `9, 16, 25, 28` (the fourth is `$1c`, not `$1d`) |
| `$b4d7` | | `SwimmingFlag` clear ⇒ index `≤ 4` (a jump, not a swim/whirlpool) |
| `$b4e4`/`$b4f6` | `InitJS` | `Y_Speed := PlayerYSpdData[y]`, `Y_MoveForce := InitMForceData[y]`, `VerticalForce := JumpMForceData[y]`, `VerticalForceDown := FallMForceData[y]` |
| `$b376` | `JumpSwimSub` | `ldy Y_Speed / bpl DumpFall`; `A` pressed & held → keep `$0709`; `JumpOrigin_Y_Position - Y_Position < DiffToHaltJump` → keep `$0709`; else `$0709 := $070a` |
| `$b36d` | `FallingSub` | `$0709 := $070a` unconditionally |
| `$dcf2`–`$dcf4` | `MYSpd` | head bump: `Y_Speed := $01`, `Player_State := 2` (`$dc82`/`$dc84`) |
| `$b545`–`$b566` | `X_Physics` air half | `MaxRightXSpdData` index `0` if `XSpeedAbsolute ≥ $19`, else `1` (cap `$28` = 40 vs `$18` = 24) |

Decimal tables (the ones the proofs use):

```
JumpMForceData  32 32 30 40 40 13  4      (player: 32 32 30 40 40)
FallMForceData 112 112 96 144 144 10 9
PlayerYSpdData  -4 -4 -4 -5 -5 -2 -1
InitMForceData   0  0  0  0  0 128 0
jumpIndex(xabs)  0  1  2  3  4     thresholds 9, 16, 25, 28
```

## 2. The frame equation, as a Lean definition

`Jump.lean` §"`ImposeGravity` as a pure function" defines, byte for byte:

```lean
def vDummy  du m          := (du + m) % 256
def vCarryMF du m         := (du + m) / 256
def vPos    pos s du m    := (pos + s + vCarryMF du m) % 256
def vHigh   high pos s du m := (high + (if s < 128 then 0 else 0xFF) + vPosCarry pos s du m) % 256
def vMF     m d           := (m + d) % 256
def vSpdRaw s m d         := (s + vMFCarry m d) % 256
def vyMove  s m           := 256 * signed s + m        -- signed displacement, up = negative
```

and proves the identity the whole file rests on:

* `vyMove_spec` — `Y_HighPos:Y_Position:YMF_Dummy` changes by exactly `vyMove s m` (up to the
  page carry `pc` that the ROM folds into the high byte);
* `vyMove_signed` — the same statement seen from `Y_HighPos`, including the `$ff` adder of `$bfe2`.

## 3. The speed box

* `ySpeed_le_cap`: **if the accumulator is `≥ $80` when the speed sits at the cap, the clamp
  fires and `Y_Speed ≤ 4`.** The hypothesis `0x80 ≤ vMF m d` is not gratuitous: `$c015` resets
  `Y_MoveForce := 0` and every force byte is `≥ 30`, so two frames after a reset the accumulator is
  back over `$80`; `tools/lemtest/sweep.py` checks the hypothesis on every airborne frame of the TAS.
  Without it the statement is false (`s = 4, m = 0` would go to `s = 5`).
* `ySpeed_impulse_box`: every jump/swim impulse `$b432` (`-4 -4 -4 -5 -5 -2 -1`) is in `[-5,-1]`.
* `ySpdWriters_box`: every other writer of `Y_Speed` in the player's own routines
  (`BumpBlock $bda9` `$00`, `$be0f` `$fe`, stomp bounces `$d9f1`/`$d95d` `$fc`, `$d9ae` `$fd`,
  `MYSpd $dcf2` `$01`) lies in `[-5, 4]`.
* `ySpeed_bound` (deliverable name): the union of those two tables is inside `[-5, 4]`.  The only
  larger writer is the jumpspring (`$b8ef` `lda #$f4` → `Y_Speed := -12`), which is a level device,
  not a jump — `jumpspring_apex` covers it separately.

## 4. Per-frame displacement

* `vyMove_up_le`: a rising frame moves up by at most `256·|Y_Speed|` (`Y_MoveForce` only *subtracts*
  from a rise), so `≤ 1024` subpixels at `|s| ≤ 4`.
* `vyMove_down_le`: a falling frame moves down by at most `256·|Y_Speed| + 255`.
* `vyMove_per_frame_le` / `ymove_per_frame_le` (deliverable name): inside `|Y_Speed| ≤ 5` a frame
  moves the player by at most **1535 subpixels** (`5 px + 255/256`) either way. This is the vertical
  analogue of `advance_le` and the only per-frame fact the jump-height induction needs.

## 5. The apex — `jump_apex_le`

The rise of a jump is modelled by the closed form (`rise A d n`, `A` = initial upward speed in
1/256 px/frame, `d` = force per frame):

```lean
def rise (A d : Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => rise A d n + (A - n * d)
```

i.e. `Σ_{k<n} max 0 (A - k·d)`, which is exact for a constant force (the ROM adds `d` to the
accumulator each frame and never clamps during a rise).  Lemmas: `rise_mono` (monotone in `n`),
`rise_mono_A`, `rise_anti_d` (stronger gravity ⇒ less rise), `rise_stable`/`rise_eq_of_le` (once
`A ≤ N·d` the rise stops).

Table `apexRows` (impulse, force, frame the rise stops at) and the three closed forms, all by
`decide`:

| Jump | `A` | `d` | frames | rise (subpx) | px |
|---|---|---|---|---|---|
| walk/slow, force `32` | 1024 | 32 | 32 | 16896 | 66.00 |
| walk/slow, force `30` (`JumpMForceData[2]`) | 1024 | 30 | 35 | 17990 | 70.27 |
| running (`XSpeedAbsolute ≥ 25`), force `40` | 1280 | 40 | 32 | 21120 | **82.50** |
| jumpspring (`Y_Speed = -12`) | 3072 | 32 | 96 | 148992 | 582.00 |

**`jump_apex_le`**: for *any* number of frames `n`, `rise A d n ≤ 21120` given
`(A ≤ 1024 ∧ 30 ≤ d) ∨ (A ≤ 1280 ∧ 40 ≤ d)`.  The pairing is the ROM's: `PlayerYSpdData` and
`JumpMForceData` are indexed together (`$b4e4`/`$b4f6`), so `-4` always comes with `32/32/30` and
`-5` with `40`.  Releasing `A` only *increases* the force (`30 → 96`, `40 → 144`), so the bound
holds for every hold pattern, and the `$c004` clamp never triggers while rising.

Consequence for the route bound: **a jump lifts the player at most 82.5 px = 5.16 tiles**, so it
cannot clear a 6-tile (96 px) obstruction, and 5 tiles (80 px) only from a running jump.  A standing
jump tops out at 70.27 px = 4.39 tiles.


Ceiling: `ceilingHit = 1`, `ceilingHit_falls` — after `$dcf2` the player moves *down* on the bump
frame, so a ceiling ends the rise and `jump_apex_le` needs no correction.

**`jump_apex_with_warmup`** (the arithmetic row `rise 1280 40 32 + 256·5 = 22400`) and its general
form **`jump_apex_segment_le`**: a whole airborne *segment* rises at most `22400` subpixels (87.5 px),
because `MovePlayerVertically $bf4d` runs before `PlayerCtrlRoutine`: the frame on which `InitJS`
(or a stomp `SBnce`) rewrites `Y_Speed` still moves at the old speed, bounded by `256·5 = 1280`
(`vyMove_per_frame_le`).  So `22400 = 1280 + 21120`.  This is exactly the quantity `tools/lemtest/apex.py`
measures: **max observed rise 21360** over 379 impulses.

## 6. Composition — `jump_advance_le`

* `airCap_le_40`: the airborne cap is `40` when `|X_Speed| ≥ 25` and `24` below (`$b545`–`$b566`,
  `MaxRightXSpdData $b443 = 28 18 10`), hence `≤ 40`.
* `jump_advance_le`: `n` airborne frames with `|X_Speed| ≤ 40` advance at most `640·n` subpixels
  (`40·n` px) — the same budget as walking, so a jump is never *cheaper* than a walk over the same
  horizontal distance.

### `clear_needs` — stated, not proved

The collision model does not exist yet, so the deliverable's `clear_needs` is **not** in
`Jump.lean`.  What is proved is what it will consume: `jump_apex_le` (how high a jump can reach,
from a `Y_Speed` the tables can produce) and `jump_advance_le` (what a jump costs horizontally).
The missing lemma has this shape (for whoever writes `PlayerBGCollision $dc64`):

```
given   terrain : Nat → Nat → Bool            -- solid(x, row), row counted in 16-px tiles
        h x0 x1 : Nat, F : Nat                -- wall height h tiles, columns [x0, x1), floor row F
        hwall : ∀ x ∈ [x0, x1), terrain x (F - h) = true
        traj : Nat → PlayerState              -- a run of the model, one entry per frame
        hstay : ∀ n, rowOf (traj n) > F - h   -- the trajectory stays above the wall's top row
prove   jump_apex_le would be contradicted unless the run leaves the ground at some x
        with `y24(takeoff) - 256*F*16 ≤ 21120` and `x(takeoff) ≤ x0 - 640 * (frames to apex)`
        (and, for `h ≥ 6` tiles, that it must leave the level's floor at all).
```

The two ingredients it needs beyond this file: (i) the head check `BlockBufferColli_Head
$dcc1`–`$dce4` + `CheckForSolidMTiles`, i.e. "rising into a solid metatile ends the rise at that
metatile's bottom row"; (ii) the foot check `BlockBufferColli_Feet`, i.e. "landing snaps
`Y_Position` to the tile top".  Both rewrite `Y_Position` and `Y_Speed` after
`MovePlayerVertically` ran, so they compose with `vyMove_*` rather than modify it.

## 7. Differential testing — `tools/lemtest/`

`lemmodel.py` is a line-by-line Python transcription of the Lean definitions
(`grav_step`, `grav_step_pos`, `mv`, `ypos24`, `jump_table_index`, `impulse`), and the harnesses
boot cynes with the recipe from `tools/replay.py` / `tools/fm2.py`.

* **`grid.py`** (injection) — from the first mid-jump frame of the TAS in 1-1, put the player at
  `Y_HighPos = 1, Y_Position = $40` (empty sky), write
  `(Y_Speed, Y_MoveForce, YMF_Dummy = 0, VerticalForce = VerticalForceDown = d, Player_State)`,
  step one frame, compare the four bytes the routine writes plus `Y_Position`.  Grid: 13 speeds
  (`$fa`–`$06`) × 6 accumulators (`00 01 7F 80 BF FF`) × 11 forces (`04 09 0A 0D 18 1E 20 28 60 70 90`)
  × 2 states = 1716, plus 8 representative triples × all 128 non-`Start` pads × 2 states = 2048.
  (`Start` = bit 4 pauses the game and the player routine never runs — `sweep` counts those frames
  separately.)  **3764/3764 states matched.**
* **`sweep.py`** (whole movie) — replays the four-movie FM2 frame by frame and checks, on every
  frame where the player is airborne (`Player_State ∈ {1,2}`), (a) `Δ(Y_HighPos:Y_Position:YMF_Dummy)
  = vyMove s m` and (b) the new `(Y_Speed, Y_MoveForce, YMF_Dummy)` equals the model, with the force
  identified as whichever of `$0709`/`$070a` reproduces the bytes (the byte in memory at the start of
  a frame is *not* the byte `ImposeGravity` uses: `JumpSwimSub` rewrites `$0709` just before the
  move).  **8909/8909 in-domain frames matched**, out of 17868 frames total:
  8544 ground/scripted, 323 collision (land/bump snaps `Y`), 92 frames where another routine
  rewrote `Y_Speed` after gravity ran (observed values `00`×23, `01`×5, `fc`×54, `fd`×10 — wall
  bump/`ImpedePlayerMove`, ceiling, stomp bounce/`InitJS`, springboard).
* **`apex.py`** (integral of the law) — replays the movie, splits the airborne frames at every
  *impulse* (a frame on which `Y_Speed` was rewritten more-negative than the previous frame's value;
  gravity alone can only add `+1` per frame), and for each segment measures
  `y24(start) - min y24` with `y24 = Y_HighPos·65536 + Y_Position·256 + YMF_Dummy` (1 px = 256 units).
  Segments that open with `Y_Speed ≥ 0` (a ledge walk-off, or a `Y_Speed := 0` write from
  `ImpedePlayerMove`) carry no impulse: their rise belongs to the previous window, so they are
  counted as *drop segments* and not checked.  **335/335 jump windows within
  `jump_apex_segment_le`**, max rise **21360 ≤ 22400** (`83.4 px`) over 379 segments (44 drops).
  The largest rises are `21360, 21320 ×3, 21312 ×3` (`A = 1280, d = 40`, i.e. the running jump) =
  `21120 + 240`, the warm-up frame.
* **`runall.py`** — all three, one line: `lemtest: 13008/13008 states matched` (exit 0).

The `hfrac` hypothesis of `ySpeed_le_cap` was checked on the same frames (the accumulator is `≥ $80`
whenever the speed is at the cap).  Notes:
`.cache/smb.asm` is 2.6 MB of HTML-ish text: anchor every `grep` (`^bf`, label names), an unanchored
pattern match dumps the whole file into the context.

## 8. What remains unmodelled

1. **Block collision** — `PlayerBGCollision $dc64`, `BlockBufferColli_Head $dcc1`,
   `CheckForSolidMTiles`, `BlockBufferColli_Feet`.  Until they exist, `clear_needs` (above) cannot be
   stated: `jump_apex_le` bounds how high a jump *can* reach, not what stops it.
2. **Depenetration push `ImpedePlayerMove $df4b`** (also reached from `StopPlayerMove $ddff`) — moves
   `Player_X_Position` outside `MoveObjectHorizontally`, i.e. outside `Physics.advance_le`.  It can
   only *reduce* horizontal progress, but a route bound that ignores it must say so.
3. **Sprite carry** — stomping/bouncing (`$d9f1`/`$d95d` write `Y_Speed := $fc`), being carried by a
   platform, `PlayerBounce`, and the `$d9ae` `$fd`.  All are inside the `[-5,4]` box used by
   `ymove_per_frame_le`, so per-frame bounds survive; what is missing is the *gain* they can give a
   route (a stomp bounce is a free jump impulse).
4. **Jumpspring** — `Y_Speed := $f4` (`-12`) and a 582 px rise; `jumpspring_apex` gives the number,
   but a route bound through a level that contains a jumpspring needs a case split (touch it or not);
   `notes/55`/`56` are the place where the 4-2 object list is settled.
5. **Swimming / whirlpool** — indices `5`/`6` of the tables (`JumpMForceData[5] = 13`,
   `FallMForceData[6] = 9`, `InitMForceData[5] = 128`) are *weaker* forces, so every bound here still
   holds if a water level is treated as a jump.
6. **`Player_State` 3–5** (climbing, transforming, flagpole) and the `$06` script states — the
   player routine is elsewhere; `sweep.py` excludes them explicitly.
