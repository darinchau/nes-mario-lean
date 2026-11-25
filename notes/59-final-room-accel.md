# 59 — The final room's horizontal floor is 276 frames (L1)

Reopens and corrects L1 of notes/54 ("accel abstraction for the final room: 271 proven vs 277
envelope vs 278 TAS"). Files: `tools/endgame/accel_abs.py` (frame-exact horizontal map + TAS
replay), `tools/endgame/ramp.py` (reachability DP), `tools/endgame/ramp_search.py` (schedule
sweep), `tools/endgame/entrance_probe.py`, `tools/endgame/bound_variants.py`.

## 0. Verdict

The horizontal floor of the room is **276 played frames**; the TAS spends **279**.  The room is
therefore *not* settled by acceleration alone: three frames separate the proven floor from the
TAS, and they are not in the horizontal dynamics at all (§7).

* The axe's foot block must be in **block column 12**, i.e. `x >= 189` in page 18 —
  `x24 >= 1228032` (`axeColumn_necessary` / `axeTouchX24`, `NesMario/Endgame/Axe.lean`)
* Exact-map DP over `x24` (§4): the first frame with `x24 >= 1228032` is **t = 276**
  (`x24 = 1228192`).  The TAS's own `x24` passes the same bound on the same frame (1228176),
  because DP − TAS is a constant **+16 units (0.025 frame)** from `t = 25` on: the DP and the
  TAS cross *every* threshold on the same frame.
* Freeing the mode of every frame buys one frame: **275**.  The notes/47/48-style relaxation
  (cap 40 granted in the air below speed 25) buys two more.
* Hence **276 <= n** for any controller sequence, and the TAS's `n = 279` leaves 3 frames that
  must come from the axe *gate* (§7), not from `X_Physics`.

### 0.1 Correction (this replaces an earlier "the room is optimal" verdict)

An earlier revision of this note measured the threshold as `x24 >= 1229824` (pos 196) — the
position the TAS itself holds on the touch frame.  Pos 196 is *sufficient* for a foot block on
the axe column but **not necessary** (column 12 starts at pos 189), so a bound built on it is
unsound, and it inflated the floor by 3 frames: at that threshold DP = TAS = 279, which reads as
"the room is optimal" but only says "nothing reaches pos 196 sooner".  With the necessary
threshold the floor is 276 and the TAS sits 3 frames above it.  The handoff's 277-envelope is the
same too-strong threshold applied to the free-mode DP (278 played = 277 room length), so it is
refuted, not proven.

What survives from that revision, threshold-independently: the map (§2), the validation (§3), the
constant +16 units (§4), the entry-ledge geometry (§6) and the schedule sweeps (§6).

## 1. Conventions

* `state_at(f)` is the RAM after `f` emulated frames; the room runs
  `state_at(17588) .. state_at(17866)`; frame 17866 is the frame during which the axe sets
  `OperMode = 2` (first observable at `state_at(17867)`), i.e. **279 played frames**.
  The notes' "room length" is the difference `17866 - 17588 = 278`; notes/47's "TAS 279" is
  played frames.  Both are the same run — one is off by one, so compare played-with-played.
* `x24 = Player_PageLoc*65536 + Player_X_Position*256 + $0400` (1/256 px).  Entry
  `x24 = 1062912` (page 16, pos 56), `y = 145`, speed 0, `GES 7 -> 8`.
  Axe condition: the foot block must be level column 300 = page 18, column 12, hence `x >= 189`,
  hence `x24 >= 1228032` — this is the *necessary* condition (`axeColumn_necessary`).  Gap
  `165120` (645 px).  `notes/47` §6 used pos 196, which is sufficient but not necessary.
  The TAS's foot block is the axe tile from `t = 277` on, but the axe only fires at `t = 279`
  (§7).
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
entry x24 1062912, threshold 1228032, gap 165120
DP over the TAS schedule : first cross t=276 x=1228192
TAS                      : first cross t=276 x=1228176 (margin 144)
free schedule (all modes): first cross t=275 x=1228496
  free from movie 17590 (index 2): cross t=276
slack at TAS crossing frame: 16 units = 0.025 frames at 2.5 px/frame
```

`t` counts played frames; `t = 279` is the axe frame (room length 278).  The DP's maximum is
exactly the TAS's position plus 16 units, and the slack is constant at +16 from `t = 25`
(`state_at(17612)`) — so the TAS is on the DP frontier for the whole room, and the DP's whole
advantage over the TAS is 0.025 frame: a threshold inside that 16-unit window is the only way it
could ever cross a frame earlier, and neither pos 189 nor pos 196 is.

**Read: no controller sequence on this schedule can buy a frame through acceleration.  The DP's
advantage is 0.025 frame and never becomes a whole frame — so any frame the room can be made
faster must come from relaxing the schedule (§6) or from the axe gate (§7), not from speed.**

## 5. The ladder 258 / 271 / 275 / 276 / 277 / 279 in one DP (`tools/endgame/bound_variants.py`)

All rows at the necessary threshold `x24 >= 1228032` where re-measured; the two cap-relaxation
rows keep their `bound_variants.py` figures, which were taken at `1229824` and are therefore 3
frames optimistic (marked `*`).

| model | frames played | room length |
|---|---|---|
| exact map, TAS (forced) schedule | **276** | 275 |
| exact map, mode of every frame free (`free=True`) | **275** | 274 |
| exact map, modes of 17588-17590 fixed, rest free (`free=3`) | 276 | 275 |
| cap 40 granted in the air below `|speed| 25` (TAS schedule) `*` | 274 (-3) = 271 | 270 |
| cap 40 granted in the air below 25 (free modes) `*` | 273 (-3) = 270 | 269 |
| plain `accel_step_pad` (2 speed units/frame, notes/47/48) | 258 | 257 |
| TAS | **279** | 278 |

Three conclusions:

* The handoff's **277 envelope is refuted**: with the necessary threshold, freeing the mode of
  every frame gives 275, not 277.  The 277 figure is the same relaxation at the too-strong
  pos-196 threshold.
* The **271** bound of notes/47/48 is *sound but loose* by 5 frames: it grants cap 40 in the air
  below speed 25, which the ROM does not allow.
* The exact floor is **276**, and the TAS's 279 sits 3 frames above it.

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

That accounts for the horizontal ladder: the 271/277-style bounds are computed as if the 21 forced
cap-24 frames could be cap-40 frames, and as if the two-entry ground frames could be a run-up.
With the necessary threshold the ladder is 258 (640/frame) < 271/270 (cap granted in the air)
< 275 (modes free) < **276 (the exact map)** < 279 (the TAS).  The last 3 frames are *not* a
speed question at all — they are the gate of §7.

### Search evidence over schedules (not just speeds)

These sweeps were run with the threshold at `1229824` (pos 196), so their absolute DP optima read
279; the *relative* comparison between schedules is unaffected, because the DP−TAS surplus is a
constant (+16 units) for every schedule whose crossing frame is the same.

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

## 7. The 3-frame gate: the foot block is already the axe at t = 277

The DP says the horizontal state *permits* a touch from `t = 276` (pos 189, column 12).  The TAS
does not touch until `t = 279`.  The trace rules out the obvious explanations:

| t | frame | x24 | pos | y | foot row `(y+$20)>>4` | col `(x+3)>>4` |
|---|---|---|---|---|---|---|
| 276 | 17864 | 1228192 | 189.0 | 94 | 7 | 12 |
| 277 | 17865 | 1228832 | 192.1 | 98 | 8 | 12 |
| 278 | 17866 | 1229456 | 194.5 | 102 | 8 | 12 |
| 279 | 17867 | 1230096 | 197.1 | 106 | 8 | 12 |

From `t = 277` on the foot block **is** the axe tile (column 12, row 8) and `Y_Speed >= 0` (the
player is falling, `y` 98 -> 106), yet the axe does not fire until `t = 279`.  So the gate is
neither the column, nor the row, nor `Y_Speed`: it is *when* `DoFootCheck` runs.

The strongest candidate is the block buffer.  `Block_Buffer_1/2` ($0500/$05d0) is addressed from
`Player_X_Scroll` ($06FF), and `Player_X_Scroll` is written by `OnGroundStateSub` — ground frames
only — while the TAS is airborne here (`Player_State = 2`).  If the check reads a buffer that has
not yet been shifted to the axe's column, the touch can only fire on a frame where the scroll
updates.

This needs one emulator probe (it decides the true floor, which is in **[276, 279]**): at frames
17864-17867 dump `$06FF` and the foot-buffer byte, and see on which frame the byte becomes `$c5`.
If the buffer is the gate, the TAS is optimal after all and 276 is not attainable; if not, there
are 3 frames in the room and it should be re-searched with the vertical model in the loop.

Negative results that save the next worker time (`tools/endgame/gate_probe.py`):

| probe | what it does | outcome |
|---|---|---|
| `bounce` | hold `R` from the room's second frame, 200 frames | walks right, walks off the entry ledge at `t = 34`, lands at `y = 176` at `t = 55`, keeps walking at cap 24; **no Koopa bounce** (`Y_Speed` never negative), no axe |
| `bounce2` | TAS pads with the first jump traded for `R` | diverges into a slow walk; no axe |
| `noa` | TAS pads with `A` cleared on every room frame | **no axe in 290 frames**, foot block never `0xC5` |
| `posgrid` | `R` for `xf` frames, then `R+Down` (hover), `xf <= 10` | the hover is real (`Player_State = 1`, `y` constant, `x24` frozen) but the sweep only covers pos 40-110 — it is a *local* probe and says nothing about column 12 |

So there is **no known input that reaches the axe earlier than the TAS**, and the "bounce instead of
the first jump" route does not exist: the room's red Koopa is not where the walking player meets
it.

## 8. Open (for the Lean side)

Target statement (the honest one): **`276 <= n`** for every pad sequence that finishes the room
at frame `n` from `roomEntryX24 = 1062912`, with

* `axeColumn_necessary` (`NesMario/Endgame/Axe.lean`) as the finish condition — `x >= 189`, i.e.
  `x24 >= axeTouchX24 = 1228032`;
* the exact fixed-point recurrence `V' = clamp(V + a)` with `a <= 456`, where the cap switches
  `24 -> 40` only on a ground frame with `L/R == MovingDir` and `B` / the run timer — that
  restriction is exactly what makes 276 larger than the 2-per-frame `accel_step_pad` bound 271;
* the entry flight (21 frames with `|V| < 25`) as the only empirically supplied premise (§6);
* `276` is *not* the answer to "when can the room end"; the gate of §7 sits on top of it.

Increments, and what is already in the repo:

1. **Done** — `NesMario/Endgame/FinalRoom.lean` carries the fixed-point speed state
   (`V : Nat`, 1/256 px), the two-regime profile `maxSpeed` (cap 24 / adder 304 for
   `flightFrames = 21` frames, then cap 40 / adder 456), and:
   * `speed_le_maxSpeed` — any sequence obeying those two laws is below the profile;
   * `dist_le_maxDist` — `p n <= roomEntryX24 + maxDist n`, from `Delta x24 = 16 * speed`;
   * `maxDist_274` / `maxDist_275` — `maxDist 274 < 165120 <= maxDist 275` (by evaluation);
   * **`finalRoom_frames_ge_275`** — `275 <= n`.  This is the ramp refinement of the 258-frame
     `finalRoom_frames_ge` of `Axe.lean`, and it is *one frame weaker* than §4's 276 because it
     grants the best pair to every frame after the flight.
2. The missing frame needs the frontier lemma `x24 t <= maxX t` over the Pareto frontier of
   `(V, x24)` pairs — the exchange argument is exactly monotonicity of `stepV` in `V`, which
   `FinalRoom.lean` already isolates.  That would give `finalRoom_frames_ge_276`.
3. The gate (§7) needs `DoFootCheck`'s call site and `Player_X_Scroll`, not more acceleration.

## 9. Reproduce

```
python tools/endgame/accel_abs.py check      # 278/279 frames exact (axe frame excepted)
python tools/endgame/accel_abs.py trace      # rebuild .cache/endgame/accel_final.csv (279 rows)
python tools/endgame/ramp.py                 # §4 table + the free-schedule bound
python tools/endgame/bound_variants.py       # §5 ladder
python tools/endgame/ramp_search.py flipA    # 279 single-frame schedule mutations
python tools/endgame/ramp_search.py shift    # 72 jump-timing mutations
python tools/endgame/entrance_probe.py       # entrance delays + the no-jump trajectory
python tools/endgame/gate_probe.py bounce    # hold R: walks off the ledge, no bounce, no axe
python tools/endgame/gate_probe.py bounce2   # TAS pads minus the first jump
python tools/endgame/gate_probe.py noa       # TAS pads with A cleared everywhere
python tools/endgame/gate_probe.py posgrid    # R-then-R+Down hover sweep (local probe)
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
