# 55 — 8-4 room 4: the water cap is 24, and what a saved frame is actually worth

> **Superseded (bound + cap proof):** see [56-room4-cap-proof.md](56-room4-cap-proof.md).
> The cap-24 argument here is replaced by an induction over the `$0057` writers, and the room-4
> floor here (681) was cap-40 arithmetic on `x24` units; the certified floor is **690** frames.
> The room-transition result (a saved frame propagates 1:1) still stands.

Lead **L2** of [54-handoff.md](54-handoff.md): "room 4 is water, so the cap is 24, not 40; the
bound becomes 681 (691 with the speed-up at the start) against the TAS's 696 … before searching,
test whether a frame saved there reaches the axe."  This note answers all three parts, and
corrects the middle one: **691 is not a lower bound** — 681 is, and the 29-frame speed ramp is
mostly forced, so the recoverable amount is 0–7 frames, not "5".

Everything below is measured on the TAS (cynes, `tools/endgame/prop84.py`) or read out of
`.cache/smb.asm`; the source facts are listed so they can be re-checked without the emulator.

## 0. Answer

* **A frame saved in room 4 is not absorbed.**  Deleting a pad shifts the pipe collision 1:1 and
  every later marker with it; inserting one shifts +1.  The room-5 *entry* additionally carries
  the PRNG phase, so the shifted pad tail must be re-timed in room 5 (`$07A7-$07AD`), otherwise
  it dies at room-5 +99.  Details in `notes/scratch/prop84.md` §2–§5.
* **The cap is 24 sixteenths of a pixel per frame (1.5 px/frame) and cannot be exceeded in the
  water section**, because the 40 px/frame row of `X_Physics` requires
  `|Player_XSpeedAbsolute| >= 25`, that byte is only ever written as the post-clamp magnitude of
  `Player_X_Speed`, and the player enters the water section with speed 0 (measured, §5).
* **The floor is 681 frames, but the TAS's 696 = 681 + the whole reachable ramp loss.**
  696 = 29 ramp frames + 667 frames at exactly 384 x24-units/frame.  The measured ramp costs
  15.79 frame-equivalents, of which ≈ 2 (jump 2 frames earlier) to ≈ 7 (swim stroke on the first
  room-4 frame) are plausibly recoverable — that, not "5", is the search budget.

## 1. Units: `$57` is 1/16 px per frame and x is 24-bit in 1/256 px

* `Player_X_Position $86` (integer px), `Player_X_MoveForce $0400` (sub-pixel, 1/256 px),
  `CurrentPageLoc $6D` (256 px pages) ⇒ `x24 = $6D*65536 + $0086*256 + $0400`,
  **256 units per pixel**.
* `Player_X_Speed $57` is in **1/16 px per frame** (`MaxLeftXSpdData = $d8 = -40` = 2.5 px/frame).
* `MoveObjectHorizontally $bf09` decomposes the speed into a high nibble (`$00`, sign-extended
  into `$02` for the page) and a low nibble (`$01`) and adds them straight into the 24-bit x:
  `$0400 += $01`, `$0086 += $00 + carry`, `$006D += $02 + carry`.  There is **no other
  sub-pixel accumulator on the horizontal path** (`Player_X_MoveForce $0705` is the friction
  remainder only), so the per-frame displacement is exactly

      Δx24 = 16 * Player_X_Speed        (measured: all 667 steady-state frames are 384)

  and total travel is `16 * Σ speed`, i.e. the bound is a bound on `Σ speed` alone.

## 2. Every writer of `Player_X_Speed $57` (exhaustive: `grep -n Player_X_Speed .cache/smb.asm`)

| site | value | when |
|---|---|---|
| `$b02c` KeepOnscr | 0 | player offscreen (not reachable in a water room's playfield) |
| `$b221` / `$b22b` EnterSidePipe | 8, or 0 when `x & 0x0F == 0` | side-pipe collision (leaving room 4, or entering it) |
| `$b5c0` | 0 | skid: `\|$0700\| < $0b` and facing ≠ moving direction |
| `$b5ed` / `$b5f7` | ±MaximumRightSpeed / ±MaximumLeftSpeed | ImposeFriction, right/left accelerate |
| `$b60b` / `$b615` | ±MaximumLeftSpeed / ±MaximumRightSpeed | ImposeFriction, right/left decelerate |
| `$d958`, `$df6d` | 2, 0 | death, flagpole |
| `$de1a`, `$de8e` | 0/… | axe/victory (after the goal) |

`Player_XSpeedAbsolute $0700` is written **only** at `$b620` (SetAbsSpd, end of ImposeFriction)
as `|$57|`.  So `$0700` is never stale in a frame where it is read for row selection, and it
never exceeds `|$57|`.

## 3. Which clamp applies: `X_Physics $b51c` → `GetXPhy $b55e`

Row index `y` selects `MaximumLeftSpeed = MaxLeftXSpdData[y]`, `MaximumRightSpeed =
MaxRightXSpdData[y]`, and friction `FrictionAdder = FrictionData[$00]`:

| row | L | R | friction | selected when |
|---|---|---|---|---|
| 0 | `$d8` = −40 | `$28` = +40 | `$e4` | airborne **and** `$0700 >= $19` (25) |
| 1 | `$e8` = −24 | `$18` = +24 | `$98` | airborne, `$0700 < 25`; also `$0700 < 25` **and** ground water (see below) |
| 2 | `$f0` = −16 | `$10` = +16 | `$d0` | grounded, water (`AreaType $074E == 0`) |
| 3 | −16 (kept from row 0) | `$0c` = +12 | row-0 friction | `GameEngineSubroutine == 7` (pipe/level entrance) overrides the right clamp |

Selection order (all in `X_Physics`): `st $00`: grounded → `ProcPRun` → `iny` (row 1) → if
`AreaType == 0` (`$dd4b` stores `AreaType` in `$074E`) jump to `ChkRFast` → `ChkRFast` does
`iny` again (row 2) and *also* bumps the friction index `$00` when `RunningSpeed != 0` or
`$0700 >= $21`.  Non-water ground instead drops to row 0 and only reaches `ChkRFast` when the
input repeats the moving direction, B is not held and `RunningTimer` is 0.  Airborne starts from
row 0 and calls `ChkRFast` (→ row 1) only while `$0700 < $19`.

Friction is doubled (16-bit `asl`) when `PlayerFacingDir $33 != Player_MovingDir $45`, which is
why the measured ramp accelerates at ≈ 1.19/frame once airborne instead of 0.59.

## 4. Why row 0 (the 40 px/frame row) is unreachable in the water section

Row 0's guard is `$0700 >= 25`.  `$0700` is only produced by `$b620` from `|$57|` *after* the
clamp, and every clamp is ≤ 24 unless the guard already held.  So

    |$0700| <= 24  is preserved by every code path that writes $57,

provided the first frame of the water section has `|$0700| <= 24` (invariant base, §5), and
provided no other routine raises `$57` above the clamp (exhaustive list, §2: the only other
writes are 0, 2, 8, or the victory values).  Formally this is a one-line induction per frame with
the invariant `|$0700| <= 24` on both sides; the interesting case is exactly the "looser clamp"
guard, which is the only way the invariant could break.

The `$06DE`-style forks are not involved; the other trap is `$ddc6` (`x & 0x0F == 0` in
EnterSidePipe ⇒ speed 0 ⇒ `$06DE = 255`), which only matters when *leaving* the section.

## 5. What the entry actually does (measured)

`python tools/endgame/entry84.py --lo 16560 --hi 16625`:

    16598  area 3  ges 3   x 0     s 216 ($d8 = full left speed, the TAS backs into the pipe)
    16599  area 0  ges 0   x 0     s 0    abs 0      <- first frame of the water area
    16623  area 0  ges 7   x 56    s 0    abs 0      <- scripted entrance spawn, y24 126976
    16719  area 0  ges 8   x 56    s 0    abs 0      <- traversal starts

Nine pad variants over frames 16585–16615 (all-zero, left, right, both+B, right-then-none,
right+B-then-B, up+right, TAS) **all** flip `AreaType` at 16599 with `s = 0`, `$0700 = 0`,
`x24 = 0`, and stay 0 for the next 10 frames: the area change re-initialises the player, so the
entering speed is 0 regardless of what the player was doing in room 3.  (This is why the s = 8
branch of EnterSidePipe, which a non-multiple-of-16 x would give, is not reachable for this
transition: the entrance sets `x24 = 14336 = 56 px`, and the speed write happened at the area
flip, not at the spawn.)

## 6. Room-4 arithmetic (correct units)

* spawn (frame 16719): `x24 = 14336` (56.0 px), `s = 0`
* pipe collision reached (frame 17415, `GES 2`; state 17416): `x24 = 275680` (1076.875 px)
* last water-traversal frame played: 17414, i.e. **696 frames**, `Σ Δx24 = 261200`
  (1020.3125 px); including the collision frame, 261344 units.
* cap floor: `ceil(261200 / 384) = 681` (680.2) — this is the handoff's 681, confirmed.
* the TAS spends 29 of those frames on the ramp (16719–16747, `x24 = 5072`) and **667 frames
  at exactly 384**: `29 + ceil((261200-5072)/384) = 29 + 667 = 696`.  Its total deficit against
  a constant-384 run is 6064 units = **15.79 frame-equivalents**, all of it in the ramp.
* the ramp is 22 grounded frames (row 2: friction `$d0` = 0.8125/frame, clamp 16; A is pressed
  at 16741) + 7 airborne frames (row 1, friction doubled `$98` ⇒ 1.19/frame, clamp 24).
  Optimal with this code: 20 grounded frames to reach 16, then 7 airborne to 24 ⇒ ≈ 27 frames,
  so ≈ 2 frames are recoverable by advancing the jump by two frames, and ≈ 7 by pressing A on
  the first room-4 frame (airborne immediately, 24/1.19 ≈ 20 frames), if the vertical path and
  the room-5 entry survive that.

So the honest form of the handoff's claim is: **8-4 room 4 has 0–7 frames of horizontal slack,
not 336, and not a comfortable 5** — 691 assumes a free 10-frame ramp discount that the cap-16
grounded row does not give.

## 7. What this means for a search

* The only thing a search can win here is *ramp time*: the moment the first swim stroke (A)
  happens and the exact frame the collision is taken (`k = +1` in `notes/scratch/prop84.md` §3).
  Steady state is already pinned at the cap — 667 of 696 frames are exactly 384.
* A saved frame must be paid for in room 5: the shifted pad tail has to be re-timed for the
  shifted PRNG phase, and a naive shift dies at room-5 +99.  Budget at least the cost of that
  re-timing before claiming a net gain.
* The 24 cap is not the binding constraint any more; the ramp is.  Any future bound for 8-4
  should be stated as `681 + ramp(entry)` with the ramp measured, not as a single number.

## 8. Caveats

* §4 is a source-level induction over an exhaustive writer list, not a machine-checked proof;
  the assumption that no other code writes `$0700` is a `grep` over the listing.
* §5's entry reset is shown on 9 input variants, not on all paths; the code that resets `$57`
  during the area load was not identified (no `sta $57` in the level/area init).
* `MoveObjectHorizontally` also has callers outside the player physics (block bump, pipe pull);
  the bound uses only the player-physics path, which is what the 696-frame trace exercises.
* The native engine (`tools/endgame/gen84.rs`) is **not** trusted yet: its `frame()` never
  returns on a mid-game savestate (step limit), so every number here is cynes-only.
* The `$ddc6` fork (`x & 0x0F == 0` ⇒ speed 0, `$06DE` wraps to 255 ⇒ +203 frames) is still
  unexercised; it is an exit-side hazard, not a horizontal-speed one.

## 9. Reproduce

    python tools/endgame/entry84.py --lo 16560 --hi 16625     # §5 table
    python tools/endgame/prop84.py trace                     # §6 milestones
    python tools/endgame/prop84.py prop --nd 4               # §0 propagation grid
    python tools/endgame/prop84.py speed                     # §0 cap sweep (max 384)
    python tools/endgame/prop84.py replay --lo 16719 --hi 17420   # premise: byte-identical
