# 38 — Lower-bound ladder: first machine-checked bounds on the SMB objective

Task R1. Goal: start a *ladder* of Lean theorems that bound how fast the game (or a segment of it) can be
completed, each tied to the real ROM by a validated abstraction, with an honest gap analysis against the
HappyLee TAS (17,671 frames = 4:54.032 on the objective window, see note 35).

Everything below is reproduced by the commands in section 7. Nothing in `NesMario/Bounds/` uses `sorry`,
`native_decide`, `Lean.ofReduceBool`, or any new axiom; `#print axioms` output is in section 6.

## 1. Result summary

| Rung | Theorem(s) | Bound | Validated against the ROM by |
|---|---|---|---|
| 1. Frame-rule hand-off | `outPh_ge`, `outPh_mono`, `fireAtPh_least`, `waitPh_le` | every level-end → control hand-off costs **≥ d ≥ 50** frames, and the resume frame is the unique grid point `fireAtPh φ (arrival + d)` | 14 hand-offs × 11 shifted arrivals = **154/154** exact in the Lean-evaluated model vs cynes on the real ROM (G2) |
| 2. Horizontal physics | `advance_le`, `retreat_le`, `friction_keeps_abs_le_40` | **≤ 640 subpixels = 2.5 px** of x-progress per frame whenever `|sigma| ≤ 40`, which `ImposeFriction` preserves | **1,258,752** ROM-vs-model executions of `$bf0f` / `$b5cc` in the Lean CPU, 0 mismatches (G3) |
| 3. Composition | `boundstool ladder` | **11,456 frames** is a lower bound for the TAS's own area sequence (travel 10,756 + 14 hand-offs × 50 = 700) vs TAS **17,671** | all 16 stretches recomputed from the raw tables, per-row `proven ≤ ctrl`, exit 0 (G4) |

Sanity (G4) holds: 10,756 ≤ 11,740 control frames, every row `proven ≤ ctrl`, and the composed bound
**11,456 ≤ 17,671**. This is a *counting* bound: see section 5 for what it does and does not yet say.

## 2. Rung 1 — the frame-rule hand-off machine (`NesMario/Bounds/Timer.lean`)

### 2.1 Mechanism, from the disassembly

`IntervalTimerControl` `$077f` counts the 21-frame **frame rule** (21 = 3 × 7): it is decremented once per
frame in the engine loop and, when it reaches 0, is reset to 20 and `ScreenTimer`/`WorldEndTimer`-style
counters advance. Two code paths make a level transition wait for the next grid point:

* **Star-flag hand-off** — `PlayerEndLevel` `$b2ca` (GameEngineSubroutine 5) forces `AutoControlPlayer`,
  sets `PlayerAnimationFrame` 3 and jumps to `PlayerEndLevel_Sub` `$b2f0`, which loops until
  `StarFlagTaskControl` `$d2de` finishes its sub-tasks (sub-task 0 → `StarFlag` slides up, sub-task 1/2 →
  the 11-frame `#$0b` delay loop at `$b313`, sub-task 3 → `areatask`/`AreaChange`). The next
  `controlStart` can only happen after that loop, and the engine only advances `StarFlagTaskControl` on
  frame-rule ticks, so the resume frame is *quantized to the 21-frame grid*.
* **DelayToAreaEnd / area-load tasks** — `MoveToNextArea` `$90xx`-family tasks and `DelayToAreaEnd` print
  "COURSE CLEAR"/"WORLD 1-1" through the VRAM buffer, which itself is drained on frame-rule ticks.

Both hand-offs are therefore *timer-driven*: a frame counter that only moves on grid points, plus a fixed
minimum number of grid ticks.

### 2.2 The abstract machine (statements in plain mathematics)

Let `φ` be the phase of the resume grid (the offset of the relevant timer modulo 21) and `d` the fixed
minimum duration of the hand-off in frames. With `P = 21`:

* `periodsTo a = ⌈a / P⌉`, `fireAt a = P · ⌈a / P⌉` — the next grid point at or after `a`.
* `fireAtPh φ a = a + ((P − (a − φ) mod P) mod P)` — the next frame `≡ φ (mod P)` at or after `a`
  (only for `φ ≤ a`, so the residue arithmetic stays in `ℕ`).
* `outPh d φ arrival = fireAtPh φ (arrival + d)` — the frame at which control resumes, given that the
  level-end event happens on frame `arrival`.
* `waitPh d φ arrival = outPh d φ arrival − arrival` — the hand-off duration actually paid.

Proved (Lean names in §6, statements here):

1. **Quantization.** `outPh d φ arrival` is grid-aligned (`fireAtPh_grid`: `≡ φ mod 21`), it is the *least*
   such frame ≥ `arrival + d` (`fireAtPh_least`), and it moves in exact 21-frame steps
   (`fireAtPh_period`): `outPh d φ (arrival + 21) = outPh d φ arrival + 21`. Corollary
   `waitPh_period`: inserting a whole number of grid periods before the level-end event does not change
   the hand-off duration at all.
2. **Monotonicity.** `outPh_mono`: `arrival ≤ arrival' → outPh d φ arrival ≤ outPh d φ arrival'` — an
   earlier arrival never yields a later control frame. (Equality is possible, which is exactly the
   quantization slack.)
3. **Fixed minimum duration.** `outPh_ge` / `waitPh_ge`: `arrival + d ≤ outPh d φ arrival`, i.e.
   `d ≤ waitPh`. Together with the ceiling (`waitPh_le`: `waitPh ≤ d + 20`) every hand-off costs between
   `d` and `d + 20` frames. `min_handoff`/`ladder_handoff` are the grid-free (`φ = 0`) versions:
   `out d arrival = P · ⌈(arrival + d)/P⌉`, `arrival + d ≤ out d arrival`, `fireAt_lt`.

So the hand-off is a hard floor plus at most 20 frames of quantization noise. This is the rung the TAS
itself exploits: HappyLee's run pays the *minimum* at every one of the 14 measured hand-offs.

### 2.3 Gate G2 — model vs ROM

`tools/bounds_shift.py` re-runs the real ROM in cynes, inserts `k = 0…10` idle frames before the
level-end event of the first 14 hand-offs, and records (arrival, observed resume). `tools/bounds_emit.py`
fits `(d, φ)` jointly over all shifted variants of each hand-off and passes the result to

```
boundstool timergate .cache/bounds_timer.txt
```

which *evaluates the Lean function* `outPh` on every observation. Output (verbatim):

```
handoff 0 d 50 phi 3 obs 11 min measured duration 50 mismatches 0
... (14 hand-offs) ...
TOTAL handoffs 14 predictions checked 154 mismatches 0 min measured duration 50
```

Findings:

* Each hand-off has a **unique** phase `φ` consistent with all 11 shifted arrivals, and the consistent
  `d` set is the single 21-wide window `d ∈ [40, 50]`; the largest consistent `d` (50) equals the *measured
  minimum duration*, so the model is exact, not merely an upper envelope.
* The observed resume frames are constant across `k = 0…10` for every hand-off: the ROM absorbs up to 10
  inserted idle frames for free. Consequence for the search side: **the last ≤ 20 frames before a
  level-end trigger are free** — the beam search of note 36 discards ~10 frames of legal slack per level.

Not done (honest gap): the intended *exhaustive* check of the ROM fragment (`$d2de` dispatch run on the
Lean CPU over the full finite domain of `StarFlagTaskControl × IntervalTimerControl × OperMode_Task`)
would need ~60 frames of exact Lean emulation per candidate state (≈ 1 s each); the causal domain is
`21 × 21 × 4 × …  ≫ 10^4` states, i.e. hours. G2 is met by the 154 shifted real-ROM experiments plus the
algebraic theorems instead. A second shift family ("insert the idle frames *before* the source level's
play", `tools/bounds_shift2.py`) was attempted and **abandoned**: it crashed after the first hand-off
(`UnboundLocalError` on the emulator handle after a savestate load) and its partial data was not
consistent enough to fit, so the file was deleted rather than committed as broken evidence. Family A
(insertion immediately before the level-end event, the causally relevant window) is the one reported.

## 3. Rung 2 — the horizontal physics bound (`NesMario/Bounds/Physics.lean`)

### 3.1 Extracted function, with addresses

`MoveObjectHorizontally` `$bf0f` (called for the player as `MovePlayerHorizontally` `$b3xx`/`$bf0f`
operand) — the routine was read from `.cache/smb.asm` line by line:

```
bf0f lda $57,x     ; Player_X_Speed (speed byte, sign in bit 7)
bf11 asl  ×4       ; -> high nibble = integer px/frame, low nibble = subpixels
bf15 sta $00       ; velHi
bf17 lda $57,x
bf19 lsr ×4        ; -> low nibble * 16 = subpixel adder
bf1d cmp #$00 ...  ; sign handling: if speed < 0: $00 |= $F0, add $FF00xx
bf25/bf27          ; bpl/bmi decide the two addends
bf2c $0705         ; Player_X_MoveForce += adder low
bf31..bf48         ; 24-bit add (page,x,$0705) with carry/rol for the page
bf4c rts
```

Extracted as the pure function

```
movePos s page x mf = (pos24(page,x,mf) + (pageAdder s * 65536 + velHi s * 256 + mfLo s)) mod 2^24
mfLo s = 16*s mod 256,  velHi s = if s/16 < 8 then s/16 else s/16 + 0xF0,
pageAdder s = if s/16 < 8 then 0 else 0xFF,  pos24 page x mf = page*65536 + x*256 + mf
```

`ImposeFriction` `$b5cc` (`$0705/…`/`$0450 MaximumLeftSpeed`/`$0456 MaximumRightSpeed`/`$0702`/`$0701`)
was extracted the same way, including the exact `cmp`/`bmi` semantics
(`cmpNeg a b := 128 ≤ (a + 256 − b) mod 256`): for the *right*-friction branch the clamp to
`MaximumLeftSpeed` happens when the N flag is **set** (`bpl XSpdSign`), for the *left*-friction branch the
clamp to `MaximumRightSpeed` happens when N is **clear** (`bmi XSpdSign`). Getting this backwards is the
one place where a naive reading gives a wrong model — the ROM gate ($3.3) caught exactly that.

`GetXPhy` `$b440`: `MaxLeftXSpdData = d8 e8 f0` (−40, −24, −16), `MaxRightXSpdData = 28 18 10`
(+40, +24, +16), `FrictionData = e4 98 d0` (−28, −104, −48) with `FrictionAdderHigh = 0` (and `= 1` after
the `asl/rol` doubling), `MaxRightXSpdClimbData = 0c`.

### 3.2 Theorems

* `movePos_mod` — `movePos` is the 24-bit add mod `2^24` (`add24_spec` proves the 3-byte add equals the
  ℕ-add mod `2^24`).
* **`advance_le`** — for `|sigma| = sigma ≤ 40`: `movePos s page x mf ≤ pos24 page x mf + 640`
  (2.5 px per frame; 640 = 16 · 40 subpixels).
* **`retreat_le`** — for `216 ≤ sigma < 256` (i.e. `−40 ≤ sigma < 0`):
  `pos24 page x mf ≤ movePos s page x mf + 640`. Together: **`|Δx| ≤ 640` subpixels/frame**.
* **`friction_keeps_abs_le_40`** — `ImposeFriction` maps `[-40, 40]` into `[-40, 40]`
  (`rghtSpeed_bound`, `leftSpeed_bound`; the byte-level invariant is `sigma ≤ 40 ∨ 216 ≤ sigma`), given
  the clamp registers hold the `GetXPhy` table values (`tables_le_40`) and `FrictionAdderHigh ≤ 1`.
  Hence `|sigma| ≤ 40` is preserved frame-to-frame, which is what makes `advance_le` applicable *on every
  frame* of a run in which all horizontal speed changes go through `$b5cc`.

### 3.3 Gate G3 — ROM vs model, run in the Lean CPU

```
boundstool physgate super-mario.nes 800000
```

builds a fresh `Nes`, parks the 6502 at the routine entry with `$59 = 0x60` (the `$01` flag word banks
the player slots), writes the input bytes, runs `cpuTick` until `pc` reaches the routine's `rts` address,
and compares the RAM result with the Lean function:

```
MoveObjectHorizontally $bf0f: checked 196608 mismatches 0
ImposeFriction $b5cc (exhaustive): checked 262144 mismatches 0
ImposeFriction $b5cc (random 8-byte): checked 800000 mismatches 0
TOTAL checked 1258752 mismatches 0
```

Domains:

* `$bf0f` — **exhaustive** over the whole `(Player_X_Speed, Player_X_MoveForce)` byte product `2^16`, for
  three `(page, x)` pairs `(0,0)`, `(0,255)`, `(127,255)` that exercise the carry into `x` and the page.
  The position dependence itself is linear and proved (`add24_spec`, `movePos_mod`), so this is the full
  finite input domain of the routine modulo that lemma.
* `$b5cc` — **exhaustive** over `(speed, FrictionAdderLow, FrictionAdderHigh) = 2^17` × the two non-zero
  selector values (`Left_Right_Buttons & Player_CollisionBits` = 1 and 2, the two friction halves), with
  `MaximumLeftSpeed = $d8` (−40) and `MaximumRightSpeed = $28` (+40) set to the real table values and
  `Player_X_MoveForce = $40`. The full read set is 8 bytes = `2^64`, hence in addition **800,000
  pseudo-random 8-byte draws** (deterministic LCG inside the checker) covering arbitrary
  `MaximumLeftSpeed/MaximumRightSpeed/Player_CollisionBits/buttons`.

`$0490 Player_CollisionBits` matters: `imposeFriction`'s selector byte is not the raw controller value
but `Left_Right_Buttons &&& Player_CollisionBits` (the `and` at `$b5cc`), and the zero / odd / even cases
take different branches. A model that receives the raw buttons is wrong; the random gate therefore draws
both bytes independently and passes `btn &&& bits`.

## 4. Rung 3 — composition, and the ladder table

### 4.1 Accounting rule

For a maximal run of *control* frames (`OperMode == 1`, `OperMode_Task == 3`, note 35) inside one
`(WorldNumber, LevelNumber, AreaNumber)` segment, called a **stretch** here:

* break the stretch on any frame whose `Δpos24` exceeds 640 in either direction (a direct position write,
  see §4.3) — such a frame is never credited;
* every remaining frame satisfying the physics model advances by ≤ 640 (`advance_le`, `retreat_le`);
* therefore the stretch needs at least `⌈(max(pos24 during the stretch) − pos24 at its start) / 640⌉`
  frames, and the hand-offs add `14 × 50` (`outPh_ge`).

`boundstool ladder .cache/bounds_ladder.txt` recomputes every stretch bound from the emitted `net` value
(`ceilDiv net 640 = bound`, 0 failures), checks that the per-segment sums of the stretch bounds equal the
segment `proven` value, and checks `proven ≤ ctrl` per row. Exit code 0 = G4.

### 4.2 Table (produced by `tools/bounds_ladder.py`)

| Level | TAS control frames | proven travel frames | gap | TAS segment frames | proven |
|---|---|---|---|---|---|
| 1-1 (+subarea) | 719 | 637 | 82 | 1,943 | 350+69+218 |
| 1-2 | 1,280 | 1,162 | 118 | 1,323 | 1,162 |
| 4-1 | 1,443 | 1,421 | 22 | 2,276 | 1,421 |
| 4-2 | 1,064 | 898 | 166 | 1,182 | 524+374 |
| 8-1 | 2,411 | 2,387 | 24 | 3,090 | 2,387 |
| 8-2 | 1,496 | 1,362 | 134 | 2,143 | 1,362 |
| 8-3 | 1,367 | 1,350 | 17 | 2,101 | 1,350 |
| 8-4 | 1,960 | 1,539 | 421 | 2,812 | 498+5+235+132+408+261 |
| **Σ** | **11,740** | **10,756** | **984** | **16,870** | |

Plus the two 499-frame segments with no player control (1-2 subarea, 4-2 subarea) and the 14 hand-offs
(14 × 50 = 700 frames). Composed lower bound:

```
travel 10,756 + hand-offs 700 = 11,456  ≤  TAS 17,671
```

### 4.3 Exclusions — and what the TAS itself violates

The physics bound applies only to frames where the player's x is written *by the physics update*.
Excluded, and named here explicitly:

* **E1 area loads / pipes / doors** — `Player_X_Position`+`Player_X_MoveForce` written by `AreaChange`,
  `MoveToNextArea`-family tasks, `PlayerPipeEntry`/`PlayerDoorEntry`: 10 frames with
  `Δpos24 = 10,240` (spawn write, page 0 / x 40) and pipe/door writes (`6,144`, `669,696`, …).
* **E2 end-of-level script** — `PlayerEndLevel`/`StarFlag` snap the player, then `AutoControlPlayer` walks
  him into the castle: `Δpos24 = 752 / 3,584 / 1,024` in 1-1, and `784 / 3,584 / 1,024`, `768 / …,`,
  `1,408 / …,`, `1,376 / …` in the other levels (the first value scales with the walk to the castle, the
  other two are fixed). This is *inside* the rung-1 hand-off, not inside the travel.
* **E3 the 8-4 room warps** — `1,062,912`, `-261,504`, `473,088`, `800,768`, `14,336` (the pipe/room
  transitions of the castle).
* **E4 wall ejection / clip** — the horizontal collision routines may write the position directly (up to a
  few px/frame). **The HappyLee TAS triggers no such frame**: every one of the 31 excluded frames has
  `GameEngineSubroutine = 0` (i.e. the frame is *outside* the normal player-movement subroutine), and none
  is a wall push. So the TAS violates only E1–E3, all of which are level-structure transitions the ladder
  accounts for by construction, not physics shortcuts.
* **E5 speed sources outside `ImposeFriction`** — vines, swimming, springs, `AutoControlPlayer` cutscenes,
  conveyor/wind. The TAS's own trace stays inside `|sigma| ≤ 40` on every control frame of every segment
  (`maxAbsSpeed = 40`), which is what `friction_keeps_abs_le_40` needs; segments where the player is on a
  vine (none in this route) would need their own model.

Exclusion frame list (31 frames, `movie frame: Δpos24`): 194:10240, 637:6144, 951:669696, 1287:752,
1311:3584, 1335:1024, 2108:10240, 2468:10240, 3979:10240, 5423:768, 5447:3584, 5471:1024, 6206:10240,
6566:10240, 7245:6144, 7931:10240, 10343:784, 10367:3584, 10391:1024, 10977:10240, 12474:1408,
13120:10240, 14488:1376, 14550:3584, 14574:1024, 15221:10240, 15740:-261504, 15820:473088,
16257:800768, 16622:14336, 17492:1062912.

### 4.4 What the bound does *not* yet say (the honest scope)

The x-distances in the ladder are **measured from the TAS's own RAM trajectory** (`xy`/`x1` per stretch).
So rung 3 currently proves a *counting* statement: *given* that a run visits these areas in this order and
reaches at least these x-positions, it needs ≥ 10,756 frames of player control plus ≥ 700 frames of
hand-off. It is not yet an input-independent lower bound on the game — that needs the level geometry
(`AreaData`/`ObjectData` from the ROM, note 10) as the distance source, so that "how far is the level end
from the spawn" becomes a theorem about the ROM's data tables rather than an observation.

## 5. Gap analysis: where the missing 6,215 frames are

| Component | Frames | Status |
|---|---|---|
| proven travel | 10,756 | **proved** (rungs 2+3) |
| proven hand-offs (14 × 50) | 700 | **proved** (rung 1) |
| travel shortfall = control frames − proven travel | 984 | acceleration ramps (21 frames 0→`MaxRightXSpdData`…), jumps/reversals, wall slowdowns — *not modelled* |
| non-control frames not covered by a hand-off | 5,428 | area loads, pipes/doors, room interiors (1-1/4-2 subareas, 8-4 rooms), end-of-level animation, RNG-driven enemy waits — *not modelled* |
| **total movie** | 17,868 | = 11,456 + 984 + 5,428 |
| objective window (frames 195…17,866) | 17,671 | = 11,456 + 6215 |

So 65 % of the objective is now covered by machine-checked bounds; the remaining 35 % is dominated by
*non-travel* frames, not by the travel term. The largest single rung available is therefore modelling the
pipe/door/area-load pipelines (5,428 frames unresolved), where the same frame-rule arithmetic is likely to
be reusable.

## 6. Axiom check (G1)

`lake build` and `lake build boundstool` succeed with no `sorry`. `#print axioms` (`lake env lean` on a
scratch file importing both modules):

```
'NesMario.Bounds.fireAt_grid' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.fireAt_least' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.fireAt_lt' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.fireAt_mono' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.out_ge' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.out_mono' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.out_period' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.wait_le' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.wait_congr' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.min_handoff' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.ladder_handoff' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.fireAtPh_grid' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.fireAtPh_least' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.fireAtPh_mono' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.fireAtPh_period' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.outPh_ge' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.outPh_mono' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.waitPh_ge' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.waitPh_period' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.waitPh_le' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.add24_spec' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.movePos_mod' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.movePos_fwd' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.movePos_bwd' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.advance_le' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.retreat_le' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.tables_le_40' does not depend on any axioms
'NesMario.Bounds.mod256_of_lt512' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.rghtSpeed_bound' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.leftSpeed_bound' depends on axioms: [propext, Quot.sound]
'NesMario.Bounds.friction_keeps_abs_le_40' depends on axioms: [propext, Quot.sound]
```

Only the two standard axioms (`propext`, `Quot.sound`); not even `Classical.choice`. Reproduction
(`grep -n 'sorry\|^axiom\|native_decide\|ofReduceBool' NesMario/Bounds/*.lean tools/Bounds.lean` returns
nothing):

```bash
cat > .cache/axioms.lean <<'EOF'
import NesMario.Bounds.Timer
import NesMario.Bounds.Physics
open NesMario.Bounds
#print axioms advance_le   # … one line per theorem above
EOF
lake env lean .cache/axioms.lean
```

## 7. Reproduce

```bash
# data (cynes, ~2-4 min): per-frame RAM already cached in .cache/cynes_ram_17868.npy (note 30/35)
PYTHONUTF8=1 python tools/bounds_data.py        # -> .cache/bounds_data.json  (levels, hand-offs, RAM keys)
PYTHONUTF8=1 python tools/bounds_ladder.py      # -> .cache/bounds_ladder.{json,txt}
PYTHONUTF8=1 python tools/bounds_shift.py       # -> .cache/bounds_shift.json  (154 cynes runs, ~3 min)
PYTHONUTF8=1 python tools/bounds_emit.py        # -> .cache/bounds_timer.txt

# gates (Lean)
lake build && lake build boundstool
./.lake/build/bin/boundstool ladder    .cache/bounds_ladder.txt   # G4  (exit 0)
./.lake/build/bin/boundstool timergate .cache/bounds_timer.txt    # G2  (154/154, exit 0)
./.lake/build/bin/boundstool physgate  super-mario.nes 800000     # G3  (1,258,752 checks, exit 0)
```

## 8. Next rungs of the ladder

1. **Acceleration ramp rung** (worth ~60–100 frames/level, i.e. most of the 984 shortfall): prove
   `speed(k) ≤ min(40, speed₀ + k)` from `$b5de`/`$b5fc` (the adder is a constant per physics index), then
   sharpen the travel term from `d/640` to `Σ_k min(40, k)`. Needs `GetXPhy`'s index schedule
   (`Player_XSpeedAbsolute`-driven) as a second extracted function.
2. **Pipe/door/area-load rung** (5,428 frames — the biggest target): model `MoveToNextArea`,
   `PlayerPipeEntry`, `AreaChange` and the `DelayToAreaEnd` VRAM pipeline with the rung-1 frame rule; the
   TAS's own pipe frames (637, 951, 7245, …) are the fixtures.
3. **ROM-data distance rung** (removes the TAS-measured distance): read `AreaData`/`ObjectData` and prove
   "flagpole x − spawn x ≥ D" from the data tables, making rung 3 input-independent.
4. **Exhaustive timer gate**: run the `$d2de` dispatch on the Lean CPU over the finite
   `(StarFlagTaskControl, IntervalTimerControl, OperMode_Task)` domain (needs a faster Lean CPU or a
   memoized fragment interpreter; note 34's fast model is a candidate).
5. **Upper-bound side**: the TAS is the current 17,671-frame witness; note 38's finding that the last
   ≤ 20 frames before each level-end trigger are free means the 14 hand-offs admit ~140 frames of legal
   slack, which is the cheapest place to look for a faster route.
