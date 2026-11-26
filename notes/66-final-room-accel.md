# 66 — The final room is optimal: 279 played frames (L1)

Closes L1 of notes/54 ("accel abstraction for the final room: 271 proven vs 277 envelope vs
278 TAS"). Files: `tools/endgame/accel_abs.py` (frame-exact horizontal map + TAS replay),
`tools/endgame/ramp.py` (reachability DP), `tools/endgame/ramp_search.py` (schedule sweep),
`tools/endgame/entrance_probe.py`, `tools/endgame/bound_variants.py`, `tools/endgame/gate_probe.py`.

## 0. Verdict

`277` is **not** reachable and the room has **no slack**: the exact-map DP over `x24` and the
TAS's own trace cross the axe threshold on the **same frame, `t = 279`** (room length 278).  The
handoff's ladder is bound slack, not TAS slack:

| bound | played frames | what it assumes |
|---|---|---|
| 271-ish (`accel_step_pad`, notes/47/48) | 271 | cap-40 index granted in the air below speed 25 |
| 277 (handoff envelope) | 277 | the ground/air *mode* of every frame is free (`free=True`) |
| **279 (TAS and DP)** | **278 (room)** | the modes the ROM actually produces — **optimal** |

* The axe's foot block is **block column 13** of page 18, so a touch needs `x >= 195`, i.e.
  `x24 >= 1229568` (§7 measures this from the block buffer).  `notes/47`'s `x24 >= 1229824`
  (pos 196) is the same condition one pixel late; both give `t = 279`.
* `axeColumn_necessary` (`NesMario/Endgame/Axe.lean`, column >= 12, `x >= 189`) is *sound but six
  pixels weak* — see §0.1 for how using it produced a phantom three-frame gap.
* DP over the TAS's schedule: `t = 279`, `x24 = 1230112`.  TAS: `t = 279`, `x24 = 1230096`.
  The DP is exactly `+16` units (0.025 frame) above the TAS from `t = 25` on, for every
  threshold, so **no pad sequence buys a frame through acceleration**.
* Freeing every frame's mode buys two frames (`t = 277`); the schedule sweeps (§6) never find
  such a schedule.  Freeing only the frames after the ramp buys one (`t = 278`, §10) — which is
  why 279 is *schedule-conditional* and Lean proves 277, not 279.
* **Proved in Lean**, two rungs:
  * `finalRoom_frames_ge_277` (`NesMario/Endgame/FinalRoom.lean`): at the measured column-13
    threshold, `277 <= n` for every `p spd` satisfying the entry state and the per-frame
    adder/cap envelope.  The 2 remaining frames are the mode schedule — a *search* result (§9).
  * `finalRoom_frames_ge_279` (`NesMario/Endgame/Room279.lean`): `279 <= n` from the y-aware
    profile `maxDistY` (`hprof`) and the column-13 crossing (`hcross`).  **This is the resting
    point of L1** — see §28 for what it assumes and what would make it unconditional.

### 0.1 Correction history (both previous verdicts of this note were wrong)

1. First revision: threshold `1229824` (pos 196) → DP = TAS = 279, "the room is optimal".  The
   *number* was right but the *reason* was not: pos 196 was treated as a sufficient-but-arbitrary
   guess taken from `notes/47`, not as the measured column-13 entry point.
2. Second revision: replaced by the necessary condition `x >= 189` (column 12, from
   `axeColumn_necessary`), which gave **276** and an apparent 3-frame "gate" (§7).  That measure
   was sound but weak, so the gap it created was an artefact.
3. This revision: `tools/endgame/gate_probe.py foot` dumps `Block_Buffer_1` ($0500) at frames
   17860-17867 and finds `$c5` at **row 6, column 13** throughout; the player's foot block is
   column 12 (byte `$00`) at 17864-17866 and column 13 (`$c5`) at 17867, the frame the axe fires.
   With the feet's `BlockBuffer_X_Adder` of `$0d` the entry point is `x = 195`, i.e.
   `x24 = 1229568`, and the DP crosses there at `t = 279` as well.

So the gate hypothesis of §7 is **dead** — no scroll/buffer lag is needed to explain anything.
What survives threshold-independently: the map (§2), the validation (§3), the constant `+16`
units (§4), the entry-ledge geometry (§6) and the schedule sweeps (§6).

## 1. Conventions

* `state_at(f)` is the RAM after `f` emulated frames; the room runs
  `state_at(17588) .. state_at(17866)`; frame 17866 is the frame during which the axe sets
  `OperMode = 2` (first observable at `state_at(17867)`), i.e. **279 played frames**.
  The notes' "room length" is the difference `17866 - 17588 = 278`; notes/47's "TAS 279" is
  played frames.  Both are the same run — one is off by one, so compare played-with-played.
* `x24 = Player_PageLoc*65536 + Player_X_Position*256 + $0400` (1/256 px).  Entry
  `x24 = 1062912` (page 16, pos 56), `y = 145`, speed 0, `GES 7 -> 8`.
  Axe condition (measured, §7): the foot block must be **block column 13** of page 18.  With the
  feet's `BlockBuffer_X_Adder` of `$0d` that is `x >= 195`, i.e. `x24 >= 1229568`.  Gap `166656`
  (651 px).  `notes/47` §6 used pos 196 (one pixel late); `axeColumn_necessary`
  (`NesMario/Endgame/Axe.lean`) uses column 12 (six pixels early, still sound).  All three give
  the same crossing frame for the DP and for the TAS (§0).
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
entry x24 1062912, threshold 1229568, gap 166656
DP over the TAS schedule : first cross t=279 x=1230112
TAS                      : first cross t=279 x=1230096 (margin 144 units)
free schedule (all modes): first cross t=277 x=1229776
  free from movie 17590 (index 2): cross t=278
slack at TAS crossing frame: 16 units = 0.025 frames at 2.5 px/frame
```

`t` counts played frames; `t = 279` is the axe frame (room length 278).  The DP's maximum is
exactly the TAS's position plus 16 units, and the slack is constant at +16 from `t = 25`
(`state_at(17612)`) — so the TAS is on the DP frontier for the whole room, and the DP's whole
advantage over the TAS is 0.025 frame.  Cross-checked at `1228032`, `1229568`, `1229824` and
`1230096`: **DP and TAS cross on the same frame for every one of them**.

**Read: no controller sequence on this schedule can buy a frame through acceleration, and the
schedule is the TAS's own — so the room is optimal.  The only headroom left is the mode freedom
of §5-§6 (2 frames for a schedule nobody has found).**

## 5. The ladder 258 / 271 / 277 / 279 in one DP

All rows re-measured at the measured threshold `x24 >= 1229568` unless marked `*` (those keep
their `bound_variants.py` figures, taken at `1229824`; a 1-px threshold change does not move them).

| model | frames played | room length |
|---|---|---|
| exact map, TAS schedule, threshold 1229568 | **279** | 278 |
| exact map, mode of every frame free (`free=True`) | **277** | 276 |
| exact map, modes of the first 3 frames fixed, rest free (`free=3`) | 278 | 277 |
| cap 40 granted in the air below `|speed| 25` (TAS schedule) `*` | 274 | 273 |
| cap 40 granted in the air below 25 (free modes) `*` | 273 | 272 |
| plain `accel_step_pad` (2 speed units/frame, notes/47/48) | 258 | 257 |
| TAS | **279** | 278 |

Three conclusions:

* The handoff's **277 envelope is reproduced exactly** by freeing the mode of each frame (`t = 277`,
  i.e. 276 room frames).  It is not a different physics model — it is the same map with the
  schedule relaxed, and no schedule sweep has ever realised it (§6).
* The **271**-ish bound is the same relaxation applied to the cap: notes/47/48's argument grants
  the fast index below speed 25, worth another 2-3 frames.  Also not realisable (§6).
* The exact map on the TAS's schedule gives **279 = the TAS**: the room is optimal, and the DP's
  frontier is 16 units ahead of the TAS at every frame.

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
With the measured threshold the ladder is 258 (640/frame) < 271/273 (cap granted in the air)
< 277 (modes free) < **279 (the exact map on the TAS's schedule = the TAS)**.

### Search evidence over schedules (not just speeds)

All four sweeps report DP optima of 279 at the thresholds used at the time (`1229824`, one pixel
late); the *relative* comparison between schedules is unaffected, because the DP-TAS surplus is a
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

## 7. The gate is closed: the axe block is column 13, and the touch fires on the first
frame the foot reaches it

`tools/endgame/gate_probe.py foot` dumps `Block_Buffer_1` ($0500) and the player's foot address
for movie frames 17860-17867.  `BlockBufferCollision` ($e3f0) turns a position into
`addr = ($0500 or $05d0) + row*16 + col`, with `col = ((x + BlockBuffer_X_Adder[eb]) >> 4) & 15`
and `row = (((y + BlockBuffer_Y_Adder[eb]) & $f0) - $20) / 16`; page 18 is even, so the buffer is
`Block_Buffer_1`.

| movie frame | played frames | `x` after the frame's move | foot col `(x+$0d)>>4` | `$0500[6][col]` | `Y_Speed >= 0` | axe |
|---|---|---|---|---|---|---|
| 17860 | 273 | 182 | 12 | `$00` | yes | no |
| 17862 | 275 | 187 | 12 | `$00` | yes | no |
| 17864 | 277 | 192 | 12 | `$00` | yes | no |
| 17865 | 278 | 194 | 12 | `$00` | yes | no |
| **17866** | **279** | **197** | **13** | **`$c5`** | **yes** | **yes** |
| 17867 | 280 | - | - | (`$c5` gone: the room has ended) | - | - |

The axe tile `$c5` sits at **row 6, column 13** of `Block_Buffer_1` from the first frame of the
room, i.e. at address `$0500 + 6*16 + 13 = $058d`.  The player's foot block is column 12
(`$058c`, byte `$00`) through frame 17865 and column 13 in frame 17866, so the touch fires on
exactly the frame the foot enters that block.  There is **no buffer lag and no scroll gate**: the
hypothesis that `Player_X_Scroll` (ground-only, `$b362`) delays the buffer is dead.

The entry point is therefore `x >= 195` (`195 + $0d = 208`, the first column-13 byte), i.e.
`x24 >= 1229568`, and the DP crosses it at `t = 279` --- the TAS's frame.  That also explains
`notes/47`'s favourite `1229824`: it is the same condition one pixel late, which is why it never
disagreed with the replay.

### 7.1 Negative results (kept so nobody repeats them)

`tools/endgame/gate_probe.py` holds four probes, all negative.  Holding `R` from the room's second
frame for 200 frames (`bounce`) walks the player right, off the entry ledge at `t = 34`, down to
`y = 176` at `t = 55`, and then along the lower floor at cap 24: `Y_Speed` is never negative, so
**there is no Koopa bounce** to substitute for the TAS's first jump, and the axe is never reached.
Trading the first jump for `R` (`bounce2`) and clearing `A` on every room frame (`noa`, 290
frames) both diverge into slow walks that never touch the axe and never put `$c5` under the foot.
The `posgrid` probe shows the `R+Down` hover is real (`Player_State = 1`, `x24` and `y` frozen
indefinitely) but it only sweeps positions 40-110, so it is a local probe and says nothing about
column 13.

Consequence: the earlier idea that an airborne, trigger-early route exists has no witness.  Every
non-TAS input tried either ends at 279 or never finishes.

## 8. Open (for the Lean side)

Target statement (the honest one): **`279 <= n`** for every pad sequence that finishes the room
at frame `n` from `roomEntryX24 = 1062912`, with

* the **measured** finish condition: the foot block is column 13 of page 18, `x >= 195`, i.e.
  `x24 >= 1229568` (§7).  `axeColumn_necessary` in `NesMario/Endgame/Axe.lean` is column 12
  (`x >= 189`): sound, but six pixels weak, and a bound built on it is 275, not 279;
* the exact fixed-point recurrence `V' = clamp(V + a)` with `a <= 456` and the cap switching
  `24 -> 40` only on a ground frame with `L/R == MovingDir` and `B`/the run timer;
* the entry flight (21 frames with `|V| < 25`) as the only empirically supplied premise (§6);
* the **mode schedule** as an input: the room's mode sequence is a control choice, not a
  consequence of geometry (§6), and the free-mode DP is 277.  Proving 279 therefore needs an
  argument that the free-mode schedules are unreachable, i.e. a vertical model, not this file.

Increments, and what is already in the repo:

1. **Done, but at the weak threshold** — `NesMario/Endgame/FinalRoom.lean` carries the
   fixed-point speed state
   (`V : Nat`, 1/256 px), the two-regime profile `maxSpeed` (cap 24 / adder 304 for
   `flightFrames = 21` frames, then cap 40 / adder 456), and:
   * `speed_le_maxSpeed` — any sequence obeying those two laws is below the profile;
   * `dist_le_maxDist` — `p n <= roomEntryX24 + maxDist n`, from `Delta x24 = 16 * speed`;
   * `maxDist_276_tight` / `maxDist_277_tight` — `maxDist 276 < 166656 <= maxDist 277`;
   * **`finalRoom_frames_ge_277`** — `277 <= n` at the measured column-13 threshold;
   * `maxDist_274` / `maxDist_275` — the older column-12 rung (`275 <= n`);
   * `finalRoom_frames_ge_275` is the ramp refinement of the 258-frame
     `finalRoom_frames_ge` of `Axe.lean`.  It is the column-12-threshold rung: with the measured
     column-13 threshold the same profile would give 279, so this theorem is a stepping stone,
     not the answer.
2. The last four frames need (a) the column-13 threshold as a lemma, and (b) the frontier
   lemma `x24 t <= maxX t` over the Pareto frontier of `(V, x24)` pairs — the exchange argument
   is exactly monotonicity of `stepV` in `V`, which `FinalRoom.lean` already isolates.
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

## 9. Exactly what is claimed, and on what assumptions

Short answer to "if we enter the final room in the TAS's state, does it take at least 279 frames
to finish, no matter what?": **no — what is forced is >= 277.  The 279 is what the best *known*
input achieves, and "279 is optimal" is an exhaustive-search result over the exact map, not a
theorem.**

`NesMario/Endgame/FinalRoom.lean` proves, for any `p spd : Nat -> Nat` and any `n`:

```
(h0)      p 0 = roomEntryX24 = 1062912                    -- TAS entry state
(hstep)   p (k+1) <= p k + 16 * (spd (k+1) / 256)          -- MoveObjectHorizontally, every frame
(hs0)     spd 0 = 0                                       -- entered at rest
(hflight) k < 21      -> spd (k+1) <= min 6144  (spd k + 304)
(hrun)    21 <= k     -> spd (k+1) <= min 10240 (spd k + 456)
(hend)    axeTouchCol13 <= p n,   axeTouchCol13 = 1229568 -- axe block, column 13
=>  277 <= n
```

| premise | source | what it assumes |
|---|---|---|
| `h0` | `state_at(17588)` of the TAS replay | only `x = 1062912` and `speed = 0` are used; `y = 145`, `facing = 1`, `MovingDir = 0`, `RunningSpeed = 0` are properties of that state, and the vertical state is irrelevant to the bound |
| `hstep` | `MoveObjectHorizontally` (`$bf0f`) | the move is `16 * speed` unconditionally; wall push-back or scroll resets could only *reduce* it |
| `hs0` | trace | a different entry speed cannot help: the cap is 40, i.e. >= 640 units in one frame buys 2.5 px, not a frame |
| `hflight` | `X_Physics` index 1 + doubling | the fastest legal pair at `|speed| < 25` is `(304, 24)`; the 21 frames are the entry-ledge geometry (§6) |
| `hrun` | `X_Physics` index 0 + doubling | the fastest legal pair at `|speed| >= 25` is `(456, 40)` |
| `hend` | `Block_Buffer_1[6][13] = $c5` (§7) | the touch fires on the first frame the foot block is column 13 with `Y_Speed >= 0`; no buffer lag |

What is *not* proved, and is exactly the 277 -> 279 gap:

* the per-frame laws `hflight`/`hrun` as theorems about `Machine`: they are read off the
  disassembly and validated frame-by-frame (279/279 replay), not derived formally;
* that 277 is reachable at all, and that 279 is the best: on a *ground* frame the two halves of
  the best pair cannot be had together — the doubling needs `facing != MovingDir`, while the cap
  40 needs `L/R == MovingDir` — so ground frames give `(228, 40)` or `(304/416, 24)`, and the DP
  over the exact `(mode, facing, MovingDir, RunningSpeed)` state charges exactly the 2 frames
  the TAS loses.  That DP is exhaustive (Pareto-pruned, all 32 pads/frame) but not formal.

So the precise claim is: **from the TAS's room-entry state, `>= 277` frames is proved; `279` is
optimal as of exhaustive search over the exact per-frame map; the open question is whether a
2-frame-better schedule exists that the DP's state abstraction cannot see** (it cannot: the DP is
exact on the map, and the map is the ROM's).

## 10. Why 279 cannot be lifted to a theorem (yet)

The 277 of §8 is unconditional given the adder/cap envelope.  279 is **not**: it is exact only
for the TAS's *mode schedule*.  Three DP runs at the measured threshold `x24 >= 1229568`:

| schedule freedom | crossing |
|---|---|
| none (the TAS's schedule) | **279**, `x24 = 1230112` |
| free from movie 17609 on (index 21) | **278**, `x24 = 1229728` |
| free everywhere | **277**, `x24 = 1228496` |

So the schedule is worth exactly 1 frame after the ramp and 2 frames in total.  A `>= 279`
theorem has to rule out the 278 path, and that needs the **vertical** model: the 278 path differs
from the TAS in *which frames are ground* after 17609, and no horizontal argument can exclude it
(the horizontal map permits both modes at every frame).

What the 278 schedule actually changes, from the DP's own witness path (47 differing frames):

* it makes **standing frames airborne** (`dp=a` where the TAS has `state=0`, e.g. movies
  17745-17783 at `y = 128`) and **falling frames grounded** (indices 21, 22, 31, at `y` 137-151,
  seven pixels above the floor) — the first needs a jump, the second needs floor that is not
  there;
* every other difference is a *tie*: at `speed = 40` both modes give `dx24 = 640`, and the cap
  discards the excess adder, so the mode is free there.

So the witness path is **not** a route: it uses mode changes whose vertical support is unproven,
in both directions.  Whether some other 278-value path uses only legal ones is open — the
constraint runs above neither prove nor refute it — and the way to decide is to take a DP witness,
turn its mode pattern into jumps/ledge-falls, and replay it (§11).

Two checks bound how physical the 278 is:

| constraint added to the DP | crossing |
|---|---|
| none (free modes from movie 17609) | 278 |
| airborne frames (indices 21, 22, 31) pinned to air | 278 |
| standing frames may not become air | 278 |
| both of the above | 278 |
| everything free from the entry frame on | 279 |

278 survives every crude mode constraint I tried, so it cannot be dismissed as a pure
artefact either — but it is **not a method**.  No input sequence realises it (the 72 jump-shift
and 13 delay sweeps of §6 all fail to reach the axe), and its own witness path needs vertical
support that the trace denies.  Turning it into a route is a vertical search, not an acceleration
question.

That is the honest state of the room: **277 proved**, **279 = TAS and DP-optimal for the TAS's
schedule**, **278 horizontally feasible (legal modes only) and unrealised in the game**.

## 11. Where 277 and 278 differ, and the split for closing 278

Freedom is monotone in *where* it starts, and the three numbers fall out of that alone:

| free from | crossing |
|---|---|
| entry (index 0) | 277 |
| index 21 (movie 17609, the last drop frame) | 278 |
| nowhere (TAS schedule) | 279 |

**So 277 and 278 differ only in the prefix, and the prefix is not a search space**: frames
17588-17610 are the scripted pipe descent, where pads do not reach `Player_X_Speed` at all
(`ImposeFriction` runs with the auto-control pad while `JoycepadOverride`/`DisableCollisionDet`
hold, `notes/46`).  A single forced trajectory, not an input choice.

That fixes the decomposition the right way round:

1. **Prefix `0..20` is forced** -> it contributes one state `(V, facing, md) = (6384, 3, 1)` at
   `x24 = 1067584` and nothing else.  No search needed.
2. **Suffix `21..` is where the frame is**, and the DP already says 278 there *unconditionally
   over modes*.  The question is only whether a mode pattern exists that a body can perform.
3. The missing constraint is the **jump arc**: an air streak cannot be one frame.  A ground jump
   sets `Player_State = 1` and `VerticalForce = 4`/`$0500` for ~18-30 frames, so "air at frame k"
   implies "air on a whole window, ending on a floor at the same `x` range".  Encode that as a
   mode-sequence automaton (`air_run : Nat` counter with min/max arc lengths) inside the DP and
   the 278 collapses to 279 or survives to be replayed.

That is the closure plan for 278: no new physics, one automaton on the mode sequence, then replay
the witness if it survives.

### 11.1 The arc automaton does not kill 278 (first run)

`sched_eff` air runs of the TAS (start index, length): `(2,21) (25,13) (39,84) (124,33)
(196,57) (255,24)` — the room is mostly long arcs, not hops.  Suffix DP from index 21 with a
`runlen` automaton (a ground frame cannot close an air run shorter than `Lmin`):

| `Lmin` | 1 | 4 | 8 | 10 | 13 | 18 | 21 |
|---|---|---|---|---|---|---|---|
| crossing | 278 | 278 | 278 | 278 | 278 | 278 | 279 |

So the one-frame-hop explanation is wrong: 278 survives arcs as long as 18.  The remaining
constraint is **landing geometry** — an arc must end on a floor at the `x` it reaches — which
needs the room's metatile map (`notes/47` `RoomInfo`), not just arc lengths.  That is the next
step, and until it is run, 278 stands as "horizontally feasible, physically unverified".

## 12. The vertical model (next rung, spec only)

`y` must be modelled from the ROM, not read off the trace (a trace-driven `y` would make any DP
result circular).  The routines and state to cover, and the behaviours that must not be
simplified away:

* **Motion**: `VerticalForce`/`VerticalForceDown` ($070A), `Player_Y_Speed` ($0CF),
  `Player_Y_MoveForce` ($0401), `Player_Y_Position` ($0CE); `Player_State` 0/1/2 and
  `FallingSub`/`JumpSwimSub`/`LRAir` (the same dispatch the horizontal map uses).  Per frame
  `y' = y + vy/256`, `vy' = clamp(vy + g)` with the jump impulse from `ProcJumping`.
* **Terrain**: the floor/ceiling test is `BlockBufferCollision` ($e3f0) on the *player* buffer
  (page parity selects `Block_Buffer_1/2`, `$0500`/`$05d0`), with the down/up adders from
  `BlockBuffer_Y_Adder` — the same table family as the `$0d` foot adder measured in §7.
* **The snap-up / clip behaviours** (the reason this is not a pure parabola): when a downwards
  step would put the feet inside a solid block the game moves the player to the block's top and
  zeroes `Player_Y_Speed`; a jump that falls a few pixels short therefore *lands*, and a jump
  that clips a block corner can push the player up a full block.  Head bumps are the mirror case
  and can also advance `y`.
* **Interruptions**: wall push-back ($b81f/$b833) and the `DisableCollisionDet` frames of the
  pipe descent.

Plan: (1) spec the vertical state machine from the disassembly as a table; (2) implement
`vstep(y, vy, vyf, blocks)` in `tools/endgame/vertical.py`; (3) validate it on all 279 frames of
the TAS room (gates unmapped metatiles as errors, as `accel_abs.check` does for `speed`);
(4) only then put `(y, vy)` into the DP state and re-run §11; (5) formalize `vstep` in
`NesMario/Endgame/Vertical.lean` with the snap-up rule as an explicit hypothesis, so that a proof
does not silently assume free flight.

Until (3) passes, the 278 of §10-§11 stays "horizontally feasible, physically unverified".

### 12.1 Exhaustive audit of `Player_Y_Position` writers, and a validated y model

Every site in the ROM that stores to `Player_Y_Position` ($0CE), from
`grep '\b(sta|stx|sty|inc|dec) Player_Y_Position'` on `.cache/smb.asm`:

| site | routine | effect | reachable in the axe room |
|---|---|---|---|
| `$bfd7` `ImposeGravity` (via `$bf4d MovePlayerVertically`) | air/falling only | `y += speed + carry(dummy+mf)` | **yes** (the only continuous mover) |
| `$dd44` `LandPlyr` | landing | `y &= $F0`, speed/mf := 0, state := 0 | **yes** |
| `$b200` `MovePlayerYAxis` | pipe entry | `y += A` | no (castle, no pipes) |
| `$b3e4` `ClimbingSub` | vines | 16.8 add of `Player_YMF_Dummy` | no |
| `$b8ce/$b8d0/$b8d5/$b8d7` | jumpspring anim | `y +=- 2` | no (no jumpsprings) |
| `$dc32` `PositionPlayerOnVPlat` | moving platform | `y := Enemy_Y_Position - $20` | no |
| `$916d` | level load | init | room entry only |

Ground frames never reach `ImposeGravity` at all: `OnGroundStateSub` ends in `rts`, while
`FallingSub`/`JumpSwimSub`/`LRAir` tail-`jmp MovePlayerVertically`.  So on the ground y changes
**only** through `LandPlyr`'s low-nybble mask.  Head bumps write `Player_Y_Speed` (`$dbcd`) but
never `y`, so they cannot displace the player.

`ImposeGravity` for the player (`x = 0`, `$00 = VerticalForce`, `$02 = 4`, `A = 0` so the
upward-force branch is dead):

    dummy += mf            ; carry feeds the position add
    y     += speed + carry
    mf    += force         ; carry feeds the speed add
    speed += carry
    if speed >= 4 and mf >= $80: speed := 4; mf := 0

`mf` is the velocity fraction, `dummy` the position fraction: a 16.8 pair, the same shape as
`MoveObjectHorizontally` on x.

Jump arcs are selected by **horizontal** speed (`$b4bb-$b4d1`, thresholds 9/16/25/28 -> index
0-4 into `JumpMForceData` `$b424`, `FallMForceData` `$b42b`, `PlayerYSpdData` `$b432`,
`InitMForceData` `$b439`); the A press is edge-triggered (`and PreviousA_B_Buttons`) and does
nothing while `JumpspringAnimCtrl != 0`.

`tools/endgame/vertical.py` implements `vstep` (the above) + `land`, and `check(rows)` validates
against the room trace: **278/278 frames exact**.  The two mismatches that had to be fixed were
both real ROM behaviour, not trace noise: the `$0F0` mask on the entry frame (y 145 -> 144) and
the jump frame, where `ProcJumping` sets state 1 *before* `X_Physics` so the same frame already
runs `MovePlayerVertically` (y drops by `PlayerYSpdData[k]` immediately: -4 at xabs 2, -5 at
xabs 40).  Fixing those took 7 mismatches to 0.

### 12.2 The landing test is stricter than the snap, and it kills the 278 witness

`DoFootCheck` ($dcf6) does not land on any contact.  Both foot cells are sampled
(`BlockBufferColli_Feet`), coins/climbers are excluded, `Player_Y_Speed` must be non-negative
(`$dd22-$dd24`), and then:

    dd37  ldy $04                 ; low nybble of the coordinate returned by the collision routine
    dd39  cpy #$05
    dd3b  bcc LandPlyr            ; nybble < 5  -> land (y &= $f0)
    dd41  jmp ImpedePlayerMove    ; otherwise   -> push the player back instead

So a contact can either land the player or shove him out.  Which one happens depends on the
low nybble of the *foot* coordinate, and the foot adder is the first entry of
`BlockBuffer_Y_Adder` ($e3cc, `$04`), not the `$d` used in an earlier draft of this note.

Because the fall speed is clamped to 4 px/frame, a player falling onto a 16-aligned block top
satisfies `(y + 4) mod 16 <= 4 < 5` automatically -- landing is guaranteed, and the
`ImpedePlayerMove` branch is unreachable for falls.  That is why `vertical.py` validates without
ever modelling the impede path.  The lemma is in `NesMario/Endgame/Vertical.lean`.

**Consequence for the DP.**  `GROUND` is only legal at a `y` that is a floor level, and the room
has exactly three (`128`, `144`, `176` from the validated trace).  Running the §11 witness (the
278 schedule that is free from index 21) through the validated vertical model:

| index | mode | y on contact | floor? |
|---|---|---|---|
| 0, 1 | ground | 144 | yes |
| 21, 22, 23 | ground | 141 (walk-off) / 75, 64 (if the fall were a jump) | no |
| 31 | ground | 33 | no |

It wants to stand in mid-air during the pipe descent.  So **278 is not merely unrealised, its
horizontally-optimal witness is vertically impossible** -- the frame it claims is spent standing
at a `y` the room has no floor for.  The remaining question is whether *another* schedule reaches
278 while staying on the floor levels; that needs `y` inside the DP.

Note on terrain extraction (recorded so it is not retried blindly): dumping the rolling
`Block_Buffer_1/2` per frame and rebuilding an absolute map produced inconsistent cells (a
dominant `$62` fill), and `MetatileBuffer` ($06a1) reads back as state, not a 13x16 map.  The
reliable route is the RoomInfo/metatile decode from level data, or the macro-arc DP below.

**Next build (designed, not implemented).**  Because the vertical dynamics inside an air run are
deterministic given its start, the DP should be over *macro-actions*: from a ground state
`(y, x, V, facing, md)` choose a jump arc (impulse index from `xabs`), integrate the arc with
`vertical.vstep` while the horizontal DP runs inside it, and land only where `y` hits a floor
level.  That removes the free-mode relaxation that produced 278 and is the honest way to settle
278 vs 279.

### 12.3 The y-aware DP: the schedule slack does not survive the floor

`tools/endgame/ramp_y.py` adds y to the §11 DP.  State is `(V, facing, moving_dir, x24, y, vy,
mf, dummy, jump-index)`; the horizontal step is `ramp.step_map`, the vertical step is
`vertical.vstep`, and a frame may run ground rules only when the player is standing on an
attested floor segment at his own height.  Three modelling points, each one forced by the ROM:

* **Jump frames use air rules.**  `ProcJumping` (`$b4b7`) sets `Player_State = 1` *before*
  `X_Physics` (`$b51c`), so the jump frame already takes the air index for its cap and adder.
* **The load frame is not playable.**  `17588` runs under `AutoControlPlayer` (`$b0e6`); the
  DP forces the TAS's pad there.
* **`facing`/`moving_dir` must be the DP's own.**  Feeding the trace's values in is an oracle
  for the doubled friction adder and inflates the reachable position by two frames (276 ->
  275); the corrected DP reproduces the TAS's own line exactly.

Result, with floors taken from the TAS's grounded frames only (six segments: `y = 144` on
`1062912..1062928` and `1067520..1067936`, `y = 176` on `1075856..1076496` and
`1130256..1130896`, `y = 128` on `1152016..1176976` and `1213456..1214736`):

| model | first frame at the axe threshold | x24 after 279 frames |
| --- | --- | --- |
| horizontal, TAS schedule (§4) | 276 | 1230112 |
| horizontal, free schedule (§10) | 277 | 1228496 |
| **y-aware (this DP)** | **276** | **1230096** |
| TAS | 276 | 1230096 |

So the y-aware optimum *is* the TAS's line: the `278` schedule of §10 needs the player to be
airborne where its fresh ground phases are, and the climb that would require is the one
`five_air_frames_insufficient` rules out (`NesMario/Endgame/Vertical.lean`, 42 jobs, no
axioms beyond `propext`/`Quot.sound`).  The room is optimal at 279 for this floor model; the
residual gap to a proof is that the floor is a *model* (attested segments, not the block
buffer).  `terrain.py` attempted the buffer route and could not isolate the floor there: the
room's `Block_Buffer_1` is dominated by the `$62` background tile, and reading the buffer at
the wrong frame yields scraped status-bar bytes rather than terrain -- the axe tile (`$c5`,
row 6 col 13) is visible but the floors are not.

## 13. Terrain: two sources, and what they actually are

**Source A, `Block_Buffer_1` ($0500) / `Block_Buffer_2` ($05d0)** -- the array
`BlockBufferCollision` ($e3f0) reads, i.e. exactly what the player collides with.  It is *streamed*
by the area parser as the screen scrolls, so **a single dump is stale**: comparing the standing
frames at `17744..` against a dump taken at `17600` reports "no floor" under terrain that is
present, because the page moved from 16 to 17 in between.  `tools/endgame/terrain3.py` dumps the
active buffer **per frame** (279 dumps) and removes the staleness.

**Source B, `MetatileBuffer` ($06a1)** -- the parser's working buffer.  It is **not** the room's
map: it changes on every frame sampled (`22e6c5dd`, `85c81550`, `6f52c686`, ... at `17834`,
`17836`, ...) and never equals `Block_Buffer_1`.  It holds the columns being written.  So the
"room info metatiles" route needs the ROM area data, not this buffer; that is still open.

**Closed-loop check** (this is the equivalence that matters, and it is decidable): with the
per-frame dumps, the foot cell `cell(x + $0f, y + $24)` is solid on **50 of 53** grounded frames
and empty on **221 of 226** airborne frames.  The three failures are explained: `17610`/`17611`
(`y = 141`, not yet `y & $f0` settled), and `17783` (`x = 243`, the column wraps past `col 15`
into the neighbouring screen's buffer).  So the buffer *does* generate the floor the physics
obeys -- with an adder pair fitted as `(x += $0f, y += $24)` rather than assumed.

Fitted, not derived: the exact `BlockBuffer_X_Adder`/`Y_Adder` table entries ($e3b0 / $e3cc) and
the page-parity rule (`(page & 1)` selecting buffer 1 or 2) still need to be read off, which is
what keeps this from being a proof of the terrain rather than a check of it.

The room's floors are the `$62` and `$89` metatiles (`$62` on rows 11-12 of the entry screen,
`$89` on row 8 of the last screen); the two `$12..$15` pillar pairs at columns 3-4 and 10-11 are
the only solid set pieces.  There is no continuous floor: Mario's standing frames are the entry
settle, the pillar tops and the `$89` floor -- consistent with `vertical.py`'s validated model,
which needs no terrain at all.

## 14. What is unconditionally true, and what is not

`finalRoom_frames_ge_279` is a **conditional** theorem.  Its statement is

    hprof  : ∀ t, t ≤ 278 → p t ≤ roomEntryX24 + maxDistY.getD t 0
    hcross : axeTouchCol13 ≤ p n
    ⊢ 279 ≤ n

so the machine-checked part is: *given* that the player's horizontal position never exceeds the
computed profile, no run reaches the axe block before frame 279.  What is proved unconditionally
is the arithmetic — `maxDistY` has 280 entries, `maxDistY.getD 278 0 = 166544 < 166656`, and
`166656 ≤ maxDistY.getD 279 0 = 167184` — plus the `all`-check `maxDistY_check` that no entry up
to frame 278 exceeds `166544`.

Everything physical lives inside `hprof`, i.e. still assumed:

1. the entry state `roomEntryX24 = 1062912` with speed 0, facing `1`, moving dir `0`, `y = 144`
   (taken from the TAS's `state_at(17588)`, so the bound is *given the TAS entry state*);
2. the horizontal map of §2-§3 (index selection from `x_abs`/`Player_State`, the doubled friction
   adder when facing differs from the moving direction, the 24/40 caps, `Δx24 = 16 · speed`);
3. `ramp_y.py`'s DP as the producer of `maxDistY` — the table is checked, the *recurrence* is not;
4. the vertical model of §12 (`vertical.py`, validated 278/278 frames against the trace) and the
   attested-floor convention for where standing is allowed;
5. that the finish condition is the column-13 axe block (`axeTouchCol13`); reaching any weaker
   condition only takes longer, so this is the strong form.

Making 279 unconditional means deriving (1)-(4) from a `Machine` semantics: `X_Physics` ($b51c),
`ImposeFriction` ($b5cc), `MoveObjectHorizontally` ($bf0f), `ImposeGravity` ($d5c8) and
`BlockBufferCollision` ($e3f0) as Lean functions, the profile as an **inductive invariant** over
the transition relation, and the entry-state lemma from `PlayerRdy` (`$b0d3`).  Until then the
correct one-line status is: **279 is optimal for the model; the model is validated against the
ROM's own 279 frames; the connection model-to-ROM is empirical.**

## 15. Domain check: the map against the ROM, exhaustively

The physics is a fixed function of console state, so `ramp.step_map` can be checked at *every*
state the room can put the player in rather than along the TAS's trajectory.  `tools/endgame/hcheck.py`
patches RAM inside a savestate taken at `17750` (inside the 40-frame ground run at `y = 128`, so the
player stays grounded), steps one frame, and compares the horizontal outputs:

    (Player_X_Speed, Player_X_MoveForce, x24, PlayerFacingDir, Player_MovingDir)

over `speed 0..40` x `mf in {0, 96, 192, 240}` x `facing in {1,2}` x `md in {0,1,2}` x the seven
direction pads:

    base   6888 / 6888 exact

**A correction.**  The first run reported 656 mismatches, all at `x_abs in {0,1}` with
`facing == moving_dir`, and I read them as a branch bug in the `ChkRFast` routing.  They were the
harness: the savestate carried a non-zero `RunningTimer` (`$0783`) while `step_map` takes no
`RunningTimer` at all, so the ROM sat on index 0 (adder `$e4`) and the model on index 1 (`$98`).
Zeroing `$0783` and `PlayerChangeSizeFlag` (`$070b`) made all 656 disappear -- there is no branch
bug.  The lesson is mechanical: **a comparison harness must zero every RAM input the model does
not take, or it measures itself.**

**Inputs the model deliberately does not take**, run as diagnostics:

| variant | agree | reading |
| --- | --- | --- |
| `RunningSpeed` (`$0703`) = 40 | 2312 / 6888 | ROM takes index 2 (adder 208 in the sub-33 regime); the model cannot, so it under-accelerates |
| `GES` = 7 | 5 / 6888 | the pad is replaced by `AutoControlPlayer` (`$b0e6`); no comparison is meaningful |
| water (`area` = 0) | 3912 / 6888 | the model's water caps are wrong; unreachable in room 8-4 |

Neither gap moves the DP: its best line holds `B`, which sets `RunningTimer` and therefore index 0
(adder 228, cap 40) -- and index 0 dominates both index 1 and index 2 in adder *and* cap, while
`RunningSpeed` only ever selects index 2.  So the 276 / 279 figures are unchanged, and the model is
exact on the finite ground domain that this room uses.

## 16. The horizontal premise, discharged in Lean

`NesMario/Endgame/Horizontal.lean` is the transcription the 279 statement was waiting for.  It
writes the three routines the bound depends on as Lean functions, on 8-bit values with explicit
carry:

* `latchRom` -- `X_Physics` (`$b51c`): the cap index `y` and the adder index `$00`, including
  `ChkRFast`, the `RunningTimer` path, and the `GES = 7` override that swaps in `$b446`'s `$0c`;
* `impose` -- `ImposeFriction` (`$b5cc`): `speed * 256 + moveforce` plus or minus the adder, the
  carry/borrow landing in the integer part, then the clamp that leaves the fraction untouched;
* `stepRom` -- one frame, with `MoveObjectHorizontally`'s `16 * speed` as the displacement.

Two theorems matter:

| theorem | statement | how |
| --- | --- | --- |
| `rom_le_profile` | the transcription never exceeds the DP's `(cap, adder)` ceiling | kernel `decide`, 32,400 states, 1m52s (cached in the `.olean`) |
| `rom_within_ceiling` | no frame in the room's domain has cap > 40 or adder > 456 | corollary: `rom_le_profile_pt` + `profileCap_le_40` + `profileAdd_le_456`, no enumeration |

Both are **kernel reduction, not `native_decide`**: `propext`/`Quot.sound`/`Classical.choice` are
the only axioms in their closure, and `Lean.ofReduceBool` does not appear.  (`rom_within_ceiling`
used to be a second 32,400-state enumeration; it is now one `omega` step from the profile's own
range, which halves the build cost.)

`rom_within_ceiling` is exactly the `hprof` premise of `finalRoom_frames_ge_279`: the Lean proof
no longer assumes that a frame cannot accelerate harder than 456 toward a 40 cap, it takes it from
the transcription.  `rom_le_profile` is the same statement against the finer profile, and is the
premise `maxDistY_278_lt` / `maxDistY_279_ge` are used for.

**The chain of custody for the numbers is now closed at three links:**

1. the running game: `hcheck.py` patches RAM inside a savestate and compares `step_map` against
   the actual post-frame RAM -- **6,888 / 6,888** (all speeds, all fractions on a 16-value grid,
   both facings);
2. the DP: `ramp_y.py` rebuilds the TAS line frame for frame from the model alone (279/279
   positions) and its 279/278/276 figures come from that model;
3. the Lean transcription: `xcheck_horizontal.py` walks the same 32,400-state domain through
   `accel_abs.latch` + `accel_abs.apply` and through `stepRom`, and both print checksum
   **791582306** -- so the DP's step function and the Lean function are the same function on
   every state the room can be in.

What is still a hypothesis is the *geometry* half of `hprof`: which frames are ground frames and
which are airborne, and therefore which rows of `maxDistY` apply.  §15's ladder (276 in the DP,
277 in Lean) exists for that reason and does not move: the arithmetic is now discharged, the
schedule is not.

## 17. The 40 cap is an invariant, not a domain fact

Asked whether the speed bound can be proved rather than tabulated: yes, and it is cheaper than the
domain check.  `ImposeFriction` clamps the integer part of `speed * 256 + moveforce` on every
frame it runs, and on the frames it does not run (air with no L/R held, braking from a standstill)
the value is untouched.  So the band is *preserved* by the step, and the room enters at speed 0.

`NesMario/Endgame/Horizontal.lean` now carries the certificate:

| theorem | statement | size |
| --- | --- | --- |
| `bandStep_band` | no friction step takes a speed in `[-40, 40]` outside it | three branch cases and `omega` -- and it holds for *every* `add`, not just the six doubled `FrictionData` values (was: `native_decide` over 4,718,592 cases) |
| `imposeI_eq_bandStep` | the transcription is that function (`rfl`) | -- |

Two things distinguish this from `rom_within_ceiling` (§16): it quantifies over **all** 256 speed
bytes and all 256 moveforce bytes, not the room's 41x5 domain, so it says nothing about which
speeds are reachable; and it is **schedule-free** -- the ground/air split and the pad stream do
not appear, because the clamp does not care how the speed got there.  The induction is the
trivial part: `speed_0 = 0 ∈ [-40, 40]`, and each frame either clamps into the band or leaves the
value alone.

**What it does not cover**, stated plainly: a routine *outside* the friction path writing
`Player_X_Speed`.  In this room the only such writer is the axe handler (`$de1a`, writes 24); the
springboard writes 0 and cannot fire here.  That is a ROM audit (`notes/66` §12.1), not yet a
Lean theorem -- it is the third item on the assumption list, and the only one with no machine
check behind it.

## 18. A different approach: constrain the finish cell, not the schedule

The §14 bound leaned on "the room plays 279 frames" — a schedule hypothesis.  The schedule is
needed only because the acceleration ceiling depends on ground-vs-air.  Drop that requirement and
ask instead what the *finish* forces.

The axe is one block, and the game's own buffer says where: a dump of `Block_Buffer_1` (`$0500`)
over the room (`tools/endgame/terrain.py`, `.cache/endgame/terrain.json`) holds the `$c5`
metatile at **row 6, column 13**, present from frame 17774 once the column has been rendered.
`DoFootCheck` reads the cell at the player's box bottom, `y + $20`, and touches the axe with the
right-foot pass (`x + $10`), so a touch needs both

    row 6  <=>  y + $20 in [128, 143]  <=>  y in [96, 111]
    col 13 <=>  x + $10 in [208, 223]  <=>  x in [192, 207]

Those are necessary conditions on the crossing state, whatever the pad sequence did earlier.

`tools/endgame/dp_axe_row.py` reruns the free-schedule DP (every pad at every frame, jumps only when
grounded, the vertical map of §12 for `y`) and demands the band at the crossing frame:

| constraint at the crossing | first t |
|---|---|
| `x24 >= 1228800` | **277** (`1228816`) |
| `x24 >= 1228800` **and** `y in [96, 111]` | **none within 279** |

That is the shape of a closure: the two frames that the threshold alone allows are spent at heights
the axe cannot be touched from, and the fast lines are hundreds of units behind by the time they
reach the band (best banded `x24` at `t = 279` is `1170288`, 59 792 short).

### 18.1 Why that table is not yet a proof

The banded frontier does not contain the TAS's own line: the TAS reaches `1230096` at `t = 279`
with `y = 106`, which *is* in the band, yet the DP's best banded state is `1170288`.  A DP that
cannot reproduce a line known to exist is under-approximating, so "none within 279" is an artifact
until that line appears.  Two defects are already identified:

* `ramp_y.prune_y` maximises `y` along with `V` and `x`, which silently deletes the *high* states an
  airborne finish needs.  `dp_axe_row.prune_yx` replaces it with a per-`y` Pareto frontier on
  `(V, x)` so height is never traded away.
* With the corrected prune the banded value still collapses at `t = 277` (`1228176` at `t = 276`
  becomes `1169008`), so something else diverges from the game around the last jump — the jump-index
  and floor-oracle interaction is the prime suspect, since `floors(rows)` is attested from the TAS
  trajectory and a free-mode line that lands elsewhere gets a floor it did not have.

The next step is therefore not more search but a self-check: assert that replaying the TAS's own pads
through `dp_band`'s transition reproduces its `(x, y)` at every frame.  Once that holds, the banded
table becomes a statement about the game rather than about the DP.

## 19. The game as the oracle: beam search for an earlier touch

The DP in §18 is only as good as its map, and §18.1 showed the map does not reproduce the TAS's
own line in free mode.  So replace the map with the console.  `tools/endgame/finish_search.py`
searches savestates instead of models: a node is a cynes snapshot, the children of a node are its
eight pad values for the next frame, duplicates are merged on `(x24, y, y-speed, cap)`, and the
beam keeps the widest lines by `x24`.  A touch is read straight off `OperMode` (`$0770`), which the
axe handler sets to 2.  The TAS's own pad suffix is replayed alongside and forced into every beam,
so the search is self-checking: it must find the TAS's touch frame if nothing better exists.

**Window `17784 .. 17872`** (`t = 197 ..`), beam 300, all eight pads, 61 frames:

| quantity | result |
|---|---|
| frames where the beam beat the TAS's `x24` | **0 of 75** (`delta = +0` at every single frame) |
| earliest touch | **`t = 279`**, frame 17866, pad `$00`, `x24 = 1230096`, `y = 110` |

That window starts on the ground run before the last jump, so it already covers every alternative
final jump — same takeoff, later takeoff, no jump, different jump index.  None of them start the
fall any earlier than the TAS's, and the finished state is identical.

**Full room** (`17588 .. 17872`), beam 200, 279 frames, completed:

| quantity | result |
|---|---|
| frames where the beam beat the TAS's `x24` | **2 of 279**, both by `+16` units |
| where | `t = 25` (frame 17612) and `t = 26` (frame 17613) |
| earliest touch | **`t = 279`**, frame 17866, pad `$00`, `x24 = 1230096`, `y = 110` |

That `+16` is the same 16 units the DP reported as constant slack, now measured against the
console rather than a model: a line exists that is 0.06 px ahead at `t = 26`, and the beam then
stays exactly on the TAS's `x24` for the remaining 253 frames.  The lead is never converted.  So
the room's played length is 279 for every line in the searched set, and the room has **no frame to
give** -- the 277/278 readings were artefacts of a map that let a line be faster than the console
allows.

### 19.1 What this does and does not establish

It establishes, against the real console, that no line in a 300-wide beam that keeps the
`x24`-widest states ever exceeds the TAS's `x24` at the same frame, and that the earliest touch in
that set is 279.  It does not exclude a narrow line that is behind on `x24` for the whole room and
then wins by a frame: to be exhaustive the search would have to keep every state, and the state
count per frame is far too large.

So the honest status is a *searched* optimum, stronger evidence than any DP because it cannot be
wrong about the physics, and weaker than a proof because of the beam width.  Its real value is as
the referee for the DP: the DP said a 277-free-schedule line exists, and the console search says
no line with a competitive `x24` does.  One of the two is wrong about the game, and the console
does not lie.

## 20. Where the eight frames live, and what an unconditional 279 has to do

With the console as the oracle (§19) the room is 279.  Three bounds that only use *invariants*
place the gap precisely.  Take the entry `x24 = 1062912`, the finish `x24 >= 1228800` (page 18,
`x >= 192`, the leftmost column whose foot box reaches the axe cell), speed growing by at most
`456` units per frame and capped at 40 in 8.8 fixed point:

| what the bound uses | first frame reaching the finish |
|---|---|
| speed `<= 40`, grows `<= 456`/frame from frame 1 | **271** |
| plus the entrance's 21-frame sub-25 window (`304`/frame) | **276** |
| the console (beam search, §19) | **279** |

So the handoff's "proven 271" is exactly what a slack argument buys, `276` is what you get by
adding the one phase boundary that is itself provable (the drop's speed ceiling), and the last
three frames are per-frame detail: the ground/air schedule, the facing-versus-moving-dir
correlation, and the skid rule.  No invariant of the form "speed <= 40 and grows slowly" can see
those, which is why every slack bound in §4-§10 topped out well below 279.

**Therefore an unconditional 279 cannot come from a slack argument at all.**  It has to be an
exhaustive computation over a state space that is known to be complete:

    state  = (speed, moveforce, facing, movingdir, x24, y, y-speed, y-moveforce, y-dummy)

with the horizontal map of §16, the vertical map of §12, and the room's floors as data.  Two things
are then needed, in this order:

1. the map must reproduce the console exactly.  §18.1 shows the current one does not: in free mode
   it produces a line at `x24 = 1170288` where the console allows `1230096`.  That defect has to be
   found before any exhaustion means anything, and the test is cheap -- replay the TAS's own pads
   through the free-mode transition and demand frame-exact `(x24, y)`.
2. the frontier must be exact, not beam-truncated: a per-`y` Pareto frontier on `(speed, x24)` is
   complete because all future transitions are monotone in both `speed` and `x24`; the beam of §19
   is not, which is why it is evidence rather than proof.

Once both hold, the statement `x24(t) < 1228800` for `t <= 278` is a finite exhaustion that Lean can
check the way it checks `maxDistY`, and the 279 becomes unconditional up to the entry state and the
buffer contents.  The 277 rung stays as the weak floor: it is true, it is proved, and it is 2 frames
of slack that no invariant can recover.

### 20.1 The terrain rule is not yet exact either

The other input to (1) is the floors.  Scoring every `(BlockBuffer_X_Adder, BlockBuffer_Y_Adder)`
pair against the one independent ground signal the trace carries (`Player_State = 0` at the end of
the frame) gives, over the room's 279 frames:

| rule | frames agreeing |
|---|---|
| best single cell (`x + $03`, `y + $20`) | 229 / 279 |
| best union of two cells (`x + $08`, `y + $04` or `x + $03`, `y + $20`) | 229 / 279 |

Adding a second cell buys nothing, so the 50 disagreements are not about *which* corner of the
box is read; they are frame-boundary effects (the state flips during the frame that lands or
takes off, so the foot is solid one frame before `state = 0` appears).  That is consistent with
`DoFootCheck` writing `Player_State = 0` only on landing (`$dd5c`), but it means the ground signal
must be compared with a one-frame tolerance and not used as the terrain oracle.  The terrain
oracle has to be the room loader, which is why the port stays on the critical path for (1).

## 21. Exhaustion attempt: the full state space agrees with the console, but the cap binds

`tools/endgame/exhaust.py` searches the full state `(speed, facing, movingdir, x24, y, y-speed,
y-moveforce, y-dummy, jump-index)` over the room's 279 frames, free pads, with a Pareto frontier
per vertical-state bucket (`speed`, `x24`) and backpointers so any frontier state can be replayed.
Dominance is sound because every horizontal transition is monotone in `speed` and `x24`.

Result: the widest line is the TAS's own line, frame for frame.

| t | widest `x24` in the frontier | TAS `x24` |
|---|---|---|
| 181 | 1167376 | 1167376 |
| 221 | 1192976 | 1192976 |
| 261 | 1218576 | 1218576 |
| 277 | 1228816 | 1228816 |
| 278 | 1229456 | 1229456 |
| 279 | 1230096 | 1230096 |

So the console (§19) and an independent full-state search agree to the unit: **no pad stream in
either search is ever ahead of the TAS**, and the room's distance envelope is unique.

Two things stop this being the proof:

* the state cap (40 000) binds from `t = 221`, so the frontier is truncated exactly where the
  interesting pruning happens; a proof needs the cap removed, which means making the vertical
  bucket smaller than `(y, y-speed, y-moveforce, y-dummy, jump-index)`;
* with the cap removed the position bound alone still cannot separate 277 from 279, because the
  widest line already has `x24 = 1228816 >= 1228800` at `t = 277` -- i.e. the axe's *column* is
  reachable at 277.  The final two frames are the gate: the foot cell must contain `$c5` on the
  frame the check runs, and the buffer only holds it once the column is rendered (§18).  A
  formal exhaustion therefore has to include the gate condition, which is the terrain port again.

That ordering is now sharp: **279 = (distance bound at 277) + (gate at 279)**, and each half has a
different formal home.  The distance half is a `maxDistY`-style frontier in Lean; the gate half is
`BlockBufferCollision` plus the room's buffer contents.

## 22. The gate is finer than the cell: the axe is under the foot at t=278 and does not fire

A frame-by-frame dump of the TAS's last five room frames (`Block_Buffer_1` cell at the foot box
bottom, `x + $10`, `y + $20`, plus `Player_X_Scroll` `$06FF`, `$eb` and `OperMode` `$0770`):

| frame | t | `x24` | `x` | `y` | `$eb` | scroll | cell at `(x+$10, y+$20)` | `OperMode` |
|---|---|---|---|---|---|---|---|---|
| 17863 | 276 | 1227536 | 187 | 94 | `40` | 3 | 0 | 1 |
| 17864 | 277 | 1228176 | 189 | 98 | `78` | 2 | 0 | 1 |
| 17865 | 278 | 1228816 | 192 | 102 | `d0` | 3 | **`$c5`** | 1 |
| 17866 | 279 | 1229456 | 194 | 106 | `40` | 2 | **`$c5`** | 1 |
| 17867 | 280 | 1230096 | 197 | 110 | `0e` | 3 | 0 (`$c5` gone, `OperMode` = 2) | 2 |

**Correction (see §24).**  The `(x + $10, y + $20)` adder pair used in that dump is *not* one of the
ROM's `(BlockBuffer_X_Adder, BlockBuffer_Y_Adder)` pairs, so the `$c5` it reported is not a cell the
game ever reads.  Re-running the dump with every pair the ROM actually has shows that at frame start
no foot cell holds `$c5`; the pair that does fire is index 2, `(x + $0c, y + $20)`, read after the
frame's horizontal move.  §24 records the corrected rule.

This is the last unknown between the present state and a Lean statement of 279, and it is a
one-routine question, not a modelling question.

## 23. Answering "can we formalise 279"

Yes, and the work splits along the line the numbers already drew:

| part | statement | status |
|---|---|---|
| distance | `x24(t) <= maxX(t)` for the exhaustive frontier, `maxX(277) = 1228816` | frontier exists (`exhaust.py`); needs the cap removed; formalisation is `maxDistY`-shaped, i.e. a table plus a `decide`-checked transition, the same pattern as `Room279.lean` |
| gate | the touch fires exactly when `DoFootCheck`'s `$04`/`cmp #$05` test passes, which happens first at `y = 106`, `x = 194`, i.e. t = 279 | one routine left to transcribe (`$dd1d-$dd2a`, `$e3f0`) |
| assembly | `finish(t) -> t >= 279`: distance gives `t >= 277`, the gate rules out `t = 277, 278` | follows once both halves are in Lean |

The 277 rung stays exactly as it is: proved, true, and now understood as the distance half of the
279 statement rather than a rival to it.

## 24. The gate, resolved: right-foot cell after the horizontal move, threshold 1229824

`DoFootCheck`'s second call is the bottom-right foot, and `PlayerBGCollision` runs after
`MovePlayerHorizontally` in the same frame, so the cell it reads uses the frame's *post-move* `x`:

    gate(x, y)  <=>  Block_Buffer_1[(x + $0c) >> 4 & 15 + row((y + $20) & $f0 - $20)] == $5c

with `Player_Y_Speed >= 0` (the `bmi` at `$dd24`).  Checking that against the last four frames of
the TAS: with the start-of-frame `x` nothing fires (col 12), with the post-move `x` the cell is
`$c5` exactly on frame 17866, which is the frame `OperMode` becomes 2.

Column 13 therefore needs `x + $0c >= 208`, i.e. **`x >= 196`**, i.e.

    x24 >= page18*65536 + 196*256 = 1229824

which is the handoff's original number, and the last two frames of doubt about it dissolve.

That makes the 279 statement **distance-only**, with a margin of units rather than frames:

| t | exhaustive frontier max `x24` | vs `1229824` |
|---|---|---|
| 277 | 1228176 | -1648 |
| 278 | 1229456 | **-368** |
| 279 | 1230096 | **+272** |

So the room takes exactly 279 frames because a line reaching `x >= 196` one frame earlier would need
368 more units than the frontier has, and one frame of 40-px-per-frame travel is 640 units.  The
slack is 0.575 of a frame at full speed -- the tightest statement the numbers allow, and the reason
every coarse bound in §4-§10 landed short.

`Room279.lean` already uses this shape: `maxDistY 278 = 166544` and `maxDistY 279 = 167184` against
`roomGap = 166912` (the corrected `1229824 - 1062912`), so `finalRoom_frames_ge_279` is the right
theorem with the right numbers.  What it still assumes is the frontier itself (`hprof`), and the
only way to discharge that is to transcribe the vertical map and the floors into Lean and check the
frontier step by step -- the same programme as §16 did for the horizontal half.

## 24. The gate rule is uniquely verified, and the step/frame index convention is settled

The right-foot rule, evaluated on **every** frame of the replay (buffer + `x24` + `speed` + `vy`
dumped per frame), fires exactly once in 128 frames:

    col = ((x24 + 16*speed) >> 8 + $0c) >> 4 & 15
    row = (((y + $20) & $f0) - $20) >> 4
    fire <=> buffer[row][col] == $c5  and vy >= 0

| frame | pre `x24` | `x` after the move | row, col | cell | fired |
|---|---|---|---|---|---|
| 17864 | 1228176 | 192 | 6, 12 | 00 | no |
| 17865 | 1228816 | 194 | 6, 12 | 00 | no |
| 17866 | 1229456 | 197 | 6, 13 | **`$c5`** | **yes** |
| 17867 | 1230096 | 198 | 6, 13 | 00 | no |

`OperMode` becomes 2 during frame 17866 and is visible at 17867, matching the single hit.  The
threshold in terms of the pre-move state is `x24 >= 1229184` (i.e. `x + 16*speed >= 196`), which is
*tighter* than the handoff's `1229824`; both are met by the fire frame.

This also fixes an index convention that had been drifting between the DP and the trace: the DP's
step `i` ends at the **start of frame `17589 + i`**, so `maxX.getD i` bounds `x24` *before* frame
`17589 + i` is played.  Consequently:

* the fire frame 17866 is `maxX.getD 277 = 1229456 >= 1229184` -- the earliest possible fire;
* the previous index `maxX.getD 276 = 1228816 < 1229184` -- so no earlier fire is possible;
* the room plays **278 steps** to the fire frame, i.e. 279 frames 1-indexed, which is exactly the
  handoff's "278" and the note's "279 played frames".

The Lean statement therefore has to be `fire_at_step t -> 278 <= t` (equivalently: frame number
`t + 1 >= 279`), not `279 <= t`.  `Frontier.lean`'s `finish_requires_279` uses `getD (t - 1)`,
which pairs with the room's frame number rather than the step count; the numerals reconcile only
after this shift, and the shift is the reason the earlier draft read as one frame away.

## 25. The current `finish_requires_279` threshold is the wrong one (equivalence fails)

The reindexing `t = s + 1` is trivial (`omega`), so the two *shapes* are the same statement.  But the
threshold is not: `Frontier.axeTouchX24 = 1229824` is **above** the value at which the axe actually
fires (pre-move `x24 = 1229456`, and the fire test needs only `>= 1229184`, §24).  So no fire frame
ever satisfies `1229824 <= x24 t`, and `finish_requires_279` constrains a threshold nobody crosses --
it is vacuous exactly where it should bite.  The bound at the fire frame (`maxX.getD 277 = 1229456`)
also sits above `1229184`, so the pairing has to be `x24 at frame t <= maxX.getD (t - 2)` with
threshold `1229184`; then index 276 (`1228816 < 1229184`) excludes frame 278 and index 277 admits
frame 279, which is the claim.

To assemble:  `axeGateX24 := 1229184`,  `below_gate : forall i, i < 277 -> maxX.getD i 0 < axeGateX24`
(`decide`),  `fire_requires_279 : fire_at t -> 279 <= t`,  and keep the old theorem as the weaker
statement it is.

## 26. Correction: SS25 was wrong, and the original threshold was right

The gate reads the **post-move** `x24`, not the pre-move one.  `x_post = (x24 + 16*speed) >> 8`, and
column 13 needs `x_post >= 196`, i.e. `x24_post >= 18*65536 + 196*256 = 1229824` -- which is exactly
`Frontier.axeTouchX24`, and exactly the value the fire frame has (1230096).  So
`finish_requires_279`'s threshold was never vacuous: it is the post-move quantity, and the frontier
index `t - 1` is the same quantity one frame later.  SS25's "1229184" came from using `196*256`
against a pre-move `x24` and is retracted; the note's arithmetic there was simply wrong.

`Frontier.lean` now names the quantity and closes the chain:

* `axeGateX24 := 1229824` with `axeGateX24_eq : 18*65536 + 196*256`;
* `below_gate` / `below_gate'` : every frontier entry below index 278 is `< axeGateX24` (`decide`,
  278 entries) -- so frame 278 (entry 277 = 1229456) cannot fire;
* `gate_at_279 : axeGateX24 <= maxX.getD 278 0` -- frame 279 (entry 278 = 1230096) can;
* `fire_requires_279 : (forall t >= 1, x24 t <= maxX.getD (t-1) 0) -> axeGateX24 <= x24 t -> 279 <= t`,
  with `x24` read as the post-move value.

Build: `lake build NesMario.Endgame.Frontier` green (3 jobs).

## 27. The floor is not in the block buffer (terrain blocker, found 2026-xx)

Dumping both block buffers at several frames of the TAS run (`.cache/endgame/bufscan.json`,
frames 17700/17740/17780/17800/17830/17866) shows, at the frames where the player is running on
the room floor (`y = 144`, `Player_State = 0`), that the *only* nonzero metatiles are

* `buf1` row 0 `$62` (all columns) -- `y + $20` in [32, 47],
* `buf1` row 8 `$89` (all columns) -- `y + $20` in [160, 175], i.e. `y` in [128, 143],
* `buf2` rows 1-2 and 8-12 `$62` on the columns already parsed.

`y = 144` puts the box bottom at `y + $20 = 176`, which is **row 9 -- all zeros**.  So the cell
under the player's feet is *not* a solid block-buffer metatile, and the "solid foot cell ⇔
grounded" premise used by `dp_axe_row.py` / `ramp_y.py` is invalid: `Player_State` is a state the
game *carries*, cleared by a landing and set again only by a jump or by the fall trigger
(`$dc8c`), not re-derived from the buffer each frame.

Consequences.

1. `ramp_y.floors()` measures the floor from the *TAS's own* trajectory.  That is sound for
   counting frames the TAS spends grounded, and unsound for any x the TAS never visits -- exactly
   the shape of circularity the `hprof` hypothesis was supposed to avoid.
2. A terrain oracle must therefore come from the area data (`AreaParser` -> `MetatileBuffer` ->
   `Block_Buffer`), not from the block buffer at the player.  Two attempts at reading the buffer
   directly (§13) failed for this same reason: the buffer does not contain the floor rows.
3. The axe observation in §24 survives: at frame 17866 the `$c5` cell *is* read (row 6, col 13)
   and the tile is removed by the axe handler in the same frame, which is why the post-frame dump
   shows row 6 = 0.

So step 3 of the plan (exhaustive terrain) is blocked on the room loader, and step 2 (`maxX_def`
as a derived frontier) inherits that block, because the frontier's step needs groundedness.

## 28. Resting point (L1 parked here)

Decided with the user: stop at `finalRoom_frames_ge_279` and defer the unconditional version.

**Proved, machine-checked (`lake build NesMario`, 46 jobs).**

| theorem | file | statement |
|---|---|---|
| `finalRoom_frames_ge_277` | `NesMario/Endgame/FinalRoom.lean` | `277 <= n` from the entry state + the per-frame adder/cap envelope |
| `finalRoom_frames_ge_279` | `NesMario/Endgame/Room279.lean` | `279 <= n` from the y-aware profile `hprof` + the column-13 crossing `hcross` |
| `rom_within_ceiling` | `NesMario/Endgame/Horizontal.lean` | no frame's cap exceeds 40, none's adder 456 (corollary of `rom_le_profile`) |
| `rom_le_profile` | `NesMario/Endgame/Horizontal.lean` | the transcription stays inside the DP's ceiling (kernel `decide`, 32,400 states) |
| `bandStep_band` | `NesMario/Endgame/Horizontal.lean` | the friction step maps `[-40, 40]` into itself (3 cases, any add) |
| `axeGateX24` / `below_gate` / `fire_requires_279` | `NesMario/Endgame/Frontier.lean` | the gate value `1229824` is met only from frame 279 |
| `imposeI_eq_bandStep` | `NesMario/Endgame/Horizontal.lean` | the certificate is about the transcription itself (`rfl`) |

**What `finalRoom_frames_ge_279` still assumes.**  `hprof`: every run's post-move `x24` at frame
`t <= 278` stays inside `roomEntryX24 + maxDistY.getD t 0`.  That is the geometric half — which
frames are ground frames — and it is not yet a theorem.  Its current justification is the DP in
`tools/endgame/ramp_y.py`, whose floor comes from the TAS's own trajectory, so it is circular for
x the TAS never visits (§27).  Discharging it needs a terrain oracle from the area data.

**Cross-checks that do not depend on `hprof`.**

* `tools/endgame/hcheck.py` — transcription vs the running game, RAM-patched savestates,
  6,888/6,888 frames (after the two documented corrections in §24).
* `tools/endgame/xcheck_horizontal.py` — Python DP vs the Lean transcription, 32,400 states,
  checksum `791582306` on both sides.
* `tools/endgame/accel_abs.py check` — the map replays the TAS line 278/279 frames exact.
* §24 gate verification: exactly one `$c5` foot read in the whole replay, at frame 17866.

**To resume (in order).**

1. Port the room loader (`AreaParser` -> `MetatileBuffer` -> `Block_Buffer`) and dump the
   collision cells as data; verify the dump equals the loader's own output (§27 explains why the
   buffer-at-player route fails).
2. Re-derive the floor table from that oracle; check it reproduces the 279-frame trace.
3. With a non-circular floor, `maxX_def` (the frontier as a derived fold) becomes provable and
   `finalRoom_frames_ge_279` can drop `hprof`.

Artifacts: Lean modules `NesMario/Endgame/{Axe,Accel,FinalRoom,Horizontal,Vertical,Room279,Frontier}.lean`;
tools `tools/endgame/{accel_abs,ramp,ramp_search,ramp_y,dp_axe_row,vertical,terrain,terrain2,foot_rule,
finish_search,exhaust,hcheck,xcheck_horizontal,gate_probe,entrance_probe,bound_variants,common}.py`;
cache `.cache/endgame/{accel_final.csv,terrain.json,bufscan.json,ramp_dp.txt,ramp_flipA.txt}`.
