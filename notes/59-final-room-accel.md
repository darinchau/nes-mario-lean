# 59 — The final room is optimal: a 279-frame floor (L1)

Closes L1 of notes/54 ("accel abstraction for the final room: 271 proven vs 277 envelope vs
278 TAS"). Files: `tools/endgame/accel_abs.py` (frame-exact horizontal map + TAS replay),
`tools/endgame/ramp.py` (reachability DP), `tools/endgame/ramp_search.py` (schedule sweep),
`tools/endgame/entrance_probe.py`, `tools/endgame/bound_variants.py`.

## 0. Verdict

`277` is **not** reachable.  The final room's horizontal optimum, computed with the *exact*
per-frame map of §1 (no abstraction), is **279 played frames** — the TAS's own number — with
16 sub-units of `x24` (= 0.025 frame) to spare.

The handoff's ladder is bound slack, not TAS slack:

| bound | frames (room length = `17866 - entry`) | what it assumes |
|---|---|---|
| 271 (notes/47/48) | 271 | cap-40 index granted in the air below speed 25 (§4 reproduces 272-273) |
| 277 (envelope) | 277 | the ground/air *mode* of every frame is free — reproduced exactly (§4) |
| **278 (TAS)** | **278** | the modes the ROM actually produces — **proven optimal here** |

So the room contributes **zero** frames to 4:54.032.  The gap between the proven 271 and the TAS
278 is (a) the cap-24 entry flight, which no takeoff timing can avoid (§5), and (b) 1 frame of
"free mode" slack that requires standing on the pit at frames 17590-17610.

## 1. Conventions

* `state_at(f)` is the RAM after `f` emulated frames; the room runs
  `state_at(17588) .. state_at(17866)`; frame 17866 is the frame during which the axe sets
  `OperMode = 2` (first observable at `state_at(17867)`), i.e. **279 played frames**.
  The notes' "room length" is the difference `17866 - 17588 = 278`; notes/47's "TAS 279" is
  played frames.  Both are the same run — one is off by one, so compare played-with-played.
* `x24 = Player_PageLoc*65536 + Player_X_Position*256 + $0400` (1/256 px).  Entry
  `x24 = 1062912` (page 16, pos 56), `y = 145`, speed 0, `GES 7 -> 8`.
  Axe threshold (`notes/47` §6, x-limited): `x24 >= 1229824` (pos 196).  Gap `166912`
  (652 px); the TAS touches at `x24 = 1230096` (margin 272 units = 0.43 frame).
* `Player_X_Speed` is 1/16 px per frame (`40` = 2.5 px/frame); `MoveObjectHorizontally`
  ($bf0f) moves exactly `16 * speed` sub-pixels, i.e. `dx24 = 16 * speed` — no floor, no
  carry between frames beyond the accumulator.

## 2. The exact horizontal map (the physics the DP runs on)

Per frame, `PlayerCtrlRoutine` -> `HandleController` -> `PlayerMovementSubs` ($b1a6):

1. **`HandleController`** ($b0f6): `SavedJoypad1Bits := 0` if `Player_Y_Position >= $d0`;
   `A_B_Buttons := pad & $c0`, `Left_Right_Buttons := pad & $03`,
   `Up_Down_Buttons := pad & $0c`; if `pad & Down` and `Player_State == 0` and `L/R != 0`
   then `L/R := 0`, `U/D := 0` (crouch kills the horizontal input).
2. **`PlayerPhysicsSub`** ($b343) -> **`X_Physics`** ($b51c), which selects two indices:
   `y` — the *cap* index (`MaxLeftXSpdData` / `MaxRightXSpdData`), and `$00` — the *friction*
   index (`FrictionData`).
   * In the air: `y = 0` iff `|speed| >= $19` (25); otherwise `y = 1` and `$00 = 1`.
   * On the ground: if `L/R == Player_MovingDir` and (`B` pressed — which also sets
     `RunningTimer := 10` — or `RunningTimer != 0`) then `y = 0, $00 = 1`; otherwise
     `y = 1, $00 = 1`, and `$00 := 2` if additionally `RunningSpeed != 0` and `|speed| >= $21`.
   * Caps (`$b440`/`$b443`): `y = 0` -> (-40, +40); `y = 1` -> (-24, +24); `y = 2` -> (-16, +16);
     `y = 3` (+12) when `GES == 7`.
     Adders (`$b447`, `FrictionData[$00]`): 228 / 152 / 208 for `$00` = 0 / 1 / 2, **doubled
     when `PlayerFacingDir != Player_MovingDir`** (`asl/rol`) — the only "turbo": 456.
   The indices are latched into `$0702/$0701/$0450/$0456` here and used by the mode update
   below, so they are chosen from the speed *before* this frame's acceleration.
3. **Mode dispatch** (`JumpEngine` $b351 on `Player_State`): 0 -> `OnGroundStateSub`;
   1 -> `JumpSwimSub`; 2 -> `FallingSub`; 3 -> climbing.  1 and 2 both `jmp LRAir` ($b3ac).
   * **Ground**: `GetPlayerAnimSpeed` ($b58f) runs first — it sets the animation timer from
     `xabs` and applies the skid stop (`if pad & $7f != 0 and L/R != MovingDir and
     xabs < $0b: MovingDir := FacingDir, speed := 0, $0705 := 0`) — then
     `if L/R != 0: FacingDir := L/R`, then **`ImposeFriction` always**.
   * **Air** (`LRAir`): `if L/R == 0: skip ImposeFriction entirely`; `FacingDir` is *frozen*.
     (This is why a coasting frame keeps its speed and its facing in the air, and why the same
     pad byte has different effects on the ground and in the air.)
4. **`ImposeFriction`** ($b5cc), `A = L/R & Player_CollisionBits`:
   * `A == 0`: friction without input — `speed == 0` -> nothing; `speed > 0` -> subtract
     `(adder, 0)`, clamp to `MaximumLeftSpeed`; `speed < 0` -> add `(adder, 0)`, clamp to
     `MaximumRightSpeed`;
   * `A != 0`: `lsr A` — carry set (`R` pressed) -> **add** `(adder, 0)`, clamp to
     `MaximumRightSpeed`; else (`L` pressed) -> **subtract**, clamp to `MaximumLeftSpeed`.
   The clamp is on the *high byte* only, so the sub-pixel byte keeps accumulating: the TAS
   reaches `(40, 96)` and the DP `(40, 240)`.
5. **`MoveObjectHorizontally`** ($bf0f): `x24 += 16 * speed` (16-bit add, sign-extended).
6. After the mode update, `ChkMoveDir` ($b141): `MovingDir := 1` if `speed >= 0`, `2` if
   `speed < 0`, unchanged when `speed == 0`.
7. `ProcJumping` ($b4b7) sets `Player_State := 1` **before** X_Physics in the same frame, so a
   ground jump frame already runs the air rules.

### Cap 40 vs cap 24 — the one-line answer

`cap = 40` iff the cap index is 0, i.e. **in the air with `|speed| >= 25`**, or **on the
   ground pressing into the moving direction with B held or the run timer still running** (10
   frames after the last B press).  Otherwise `cap = 24` (`y = 1`), or `16` at the lowest
   speeds and `12` during `GES 7`.

## 3. Validation

`python tools/endgame/accel_abs.py check` replays the TAS from power-on (17588 frames) and
re-runs the map from `state_at(17588)`:

```
replay: 278/279 frames exact, 1 mismatches
  frame 17866: got (40, 32, 2, 1) want (24, 32, 2, 1) (pad 00 st 1 ges 8)
```

The single mismatch is the axe frame itself: `HandleAxeMetatile` ($de0e) sets
`Player_X_Speed := 24` while the axe is being touched, which is not part of the movement map.
Earlier mismatches (the `GES 7 -> 8` room-load frame at 17611 and a `$b81f/$b833` wall
push-back at 17737) were fixed in the map itself.

So the map is exact on every movement frame of the room; the DP below is therefore an exact
search over controllers, not an abstraction.

## 4. The DP

`ramp.dp(rows)` = breadth-first reachability over `(V = 16-bit speed, FacingDir, MovingDir)`
with the room's per-frame mode (`GROUND`/`AIR` from the replay) and the 8 controller classes
`{-, ←, →, ←+→} x {-, B}` per frame (A is irrelevant: it changes the mode, which is an input
to this DP; §6 sweeps it separately).  States are bucket-Pareto-pruned on `(V, x24)`, which is
sound because a larger `V` reaches every future `x24` at least as soon.  Runtime 1.6 s.

```
python tools/endgame/ramp.py
effective schedule: ggaaa...g (279 frames: 232 air, 47 ground)
entry x24 1062912, threshold 1229824, gap 166912
DP over the TAS schedule : first cross t=279 x=1230112
TAS                      : first cross t=279 x=1230096 (margin 272)
free schedule (all modes): first cross t=278 x=1230416
  free x at t=277: 1229776 (short by 48)
slack at TAS crossing frame: 16 units = 0.025 frames at 2.5 px/frame
```

`t` counts played frames; `t = 279` is the axe frame (room length 278).  The DP's maximum is
exactly the TAS's position plus 16 units.  Slack is constant at +16 from `t = 25` onwards
(`state_at(17612)`) — i.e. the TAS is on the DP frontier for the whole room.

**Read: no controller sequence on this schedule can save a frame, and the schedule is 0.025
frame away from being tight.**

## 5. The ladder 271 / 277 / 278 in one DP (`tools/endgame/bound_variants.py`)

| model | frames played | room length |
|---|---|---|
| exact map, TAS (forced) schedule | **279** | **278** |
| exact map, mode of every frame free (`free=True`) | 278 | **277** |
| exact map, modes of 17588-17590 fixed, rest free (`free=3`) | 279 | 278 |
| cap-40 granted in the air below `|speed| 25` (TAS schedule) | 274 | 273 |
| cap-40 granted in the air below 25 (free modes) | 273 | 272 |

Two conclusions:

* The handoff's **277 envelope is reproduced exactly** by freeing the mode of each frame.  It is
  not a different physics model — it is the same map with the schedule relaxed.
* The **271** bound is the same relaxation applied to the cap: notes/47/48's
  `finalRoom_frames_ge`-style argument grants the fast index below 25, worth another 1-2 frames
  (272-273 here).  Neither relaxation is realisable (§6).

## 6. Why the schedule cannot be relaxed: the room is a 25 px island

The room's entry is not a runway.  Walking left from `state_at(17588)` stays grounded from
pos 56 down to pos 35 (21 px) and then falls (`Player_State = 2` at pos 35, `entrance_probe.py`
left-walk probe); walking right falls at pos 60 (the no-entry-jump replay: `y` climbs 144 ->
176 while `x` stays ~pos 59).  So the entry ledge is pos 35-59 (24 px), and the TAS launches the
first jump from pos 56 with speed 1 — two frames after arriving.

The TAS's entrance line is the whole reason the room is 279 and not 278:

| frame | pad | what it does |
|---|---|---|
| 17588 | `00` | `GES 7 -> 8`, room load, `FacingDir := 1`, `speed 0` |
| 17589 | `03` (**L+R**) | `FacingDir := 3` while `MovingDir` stays 0/1 — sets up the doubling |
| 17590 | `81` (A+R) | jump *this* frame (`ProcJumping`: air rules), `FacingDir` frozen at 3 |
| 17591-17610 | `01` | A released -> minimum-height jump; 21-frame flight, `xabs < 25` throughout |
| 17611 | `41` (B+R) | landing, `xabs = 24.9` (`V = 6384`); ground index 0 latches cap 40 |
| 17612 | `02` (L) | walks off the ledge (pos 75); one-frame left tap: `FacingDir := 2`, `MovingDir` still 1 -> adder 152, `speed 26.1` |
| 17613-17620 | `01` | airborne again (falls off the ledge at pos 75): `FacingDir 2 != MovingDir 1` -> adder 456, `xabs >= 25` -> cap 40; `speed 26 -> 40` at 17620 |

Because the flight's `|speed|` never reaches 25, `X_Physics` gives it the `y = 1` index:
cap **24** for all 21 frames.  The escape route "take off at `|speed| >= 25` to get cap 40 in
the air" needs 14 frames / 11 px of ground acceleration from rest (`456` units/frame), i.e. a
run-up from pos 35 — which costs ~20 frames of walking left plus the 14-frame re-acceleration,
to buy **at most 1 frame** (the difference between the forced and free rows of §5).  It loses
by an order of magnitude.

That is the whole 7-frame mystery: the 271/277 bounds are computed as if the 21 forced
cap-24 frames could be cap-40 frames, and as if the two-entry ground frames could be a run-up.

### Search evidence over schedules (not just speeds)

* **279 single-frame mutations** (flip A, or clear `L/R`, on every frame of the room):
  164 still reach the axe at frame 17867 and every one of them has DP optimum 279;
  115 never reach the axe at all (`tools/endgame/ramp_search.py flipA`).
* **72 jump-timing mutations** — move each of the 6 TAS jump starts (17590, 17627, 17643,
  17712, 17784, 17843) by ±1..6 frames (`ramp_search.py shift`): **none** reaches the axe
  (the TAS's remaining pads are tuned to the unshifted timing), and every resulting schedule
  has DP optimum >= 279.
* **13 entrance delays** — hold A from 17590+k, k = 1..12 (`entrance_probe.py`): none reaches
  the axe.  Only k = 0 survives.
* Cross-check with notes/47: a 256-pad beam is on the TAS frontier at all 279 depths and
  70,890 mutations found no faster finish.

## 7. What this settles

1. **L1 is closed.**  The final room is optimal at 279 played frames (278 room length).  Do not
   search it; there is no frame there.
2. The 271/277 numbers must not be used as "the room could be 1-7 frames faster".  They are
   relaxations whose gap to the TAS is exactly the geometry of §6.
3. Remaining known slack in 4:54.032: notes/54 L2 (8-4 room 4, water cap 24, <=5 frames) and
   L3 (4-2 frame rule, needs 13).  The final room is no longer a candidate.

## 8. Open (for the Lean side)

* The map of §2 is currently a Python program validated frame-by-frame against cynes; turning
  `279 / 278` into a theorem needs it extracted and linked to `Machine` (same rung as
  notes/38's `accel_step`, which covers only "speed rises <= 2").
* The essential new lemma is geometric, not arithmetic: *"the entry ledge is 24 px with a pit
  at both ends, so any takeoff has `|speed| < 25`, hence the following 21 frames obey cap 24"*.
  With that, `finalRoom_frames_ge` rises from 258 (notes/47) to 279.
* The DP of §4 is exact for max-`x24`; a Lean version needs the Pareto argument (monotonicity in
  `V`) as a lemma.

## 9. Reproduce

```
python tools/endgame/accel_abs.py check      # 278/279 frames exact (axe frame excepted)
python tools/endgame/accel_abs.py trace      # rebuild .cache/endgame/accel_final.csv (279 rows)
python tools/endgame/ramp.py                 # §4 table + the free-schedule bound
python tools/endgame/bound_variants.py       # §5 ladder
python tools/endgame/ramp_search.py flipA    # 279 single-frame schedule mutations
python tools/endgame/ramp_search.py shift    # 72 jump-timing mutations
python tools/endgame/entrance_probe.py       # entrance delays + the no-jump trajectory
```

Each tool replays the TAS to the room once (~40 s) and then works on savestates.

## 10. Artifacts

| path | what |
|---|---|
| `.cache/endgame/accel_final.csv` | 279 room frames: pad, GES, state, facing, movingdir, speed, moveforce, x24, sub-pixel, y, run timer, collide, saved pad, `p_*` (post-frame) columns |
| `.cache/endgame/ramp_flipA.txt` | per-frame A-flip: frame, pad, base pad, axe frame (or None), DP optimum, air/ground counts |
| `.cache/endgame/ramp_shift.txt` | jump, shift, axe frame, DP optimum |
| `.cache/endgame/ramp_dp.txt` | the §4 report (schedule, DP/TAS/free crossing, slack per frame) |
| `.cache/endgame/symbols.json` | 458 `NAME .eq $addr` symbols parsed from `decompiled.html` |
