# 48 — The acceleration lemma and the capped ramp (S5)

> **Update (notes/57, B1):** the code-proven hand-off rungs are now `[170,170,170,174]`, not `144`
> each — `NesMario/Bounds/Handoff.lean` decodes the 26-frame area reload, so every
> "code-proven / 11627 / 11475 / 1930" number below has been replaced by the measured-rung
> value: `routeBoundRamp84Proven = routeBoundRamp84 = 11735`, `routeBound84Proven = 11583`,
> `eightFourBoundProven = 2038`, `eightFourBoundRampProven = 2076`. The body is left as the
> historical record of S5.

Goal of S5: replace the *input-independent* "distance / per-frame cap" bounds of notes 38/44 by
bounds derived from the actual player-physics update, and fix the 8-4 sub-area decoding. Files:
`NesMario/Bounds/Accel.lean` (lemma + ramp + composed route bound),
`NesMario/Bounds/EightFour.lean` (8-4 chain), `tools/bounds_accel.py` (measurements),
`tools/Bounds.lean` (`eightfour` subcommand, additive).

Input ruleset assumed throughout (notes/46 + user clarification): any of the 256 pad bytes per
frame on either controller, **L+R and U+D allowed**, no D-pad exclusivity. Nothing in the lemma
below assumes a pad encoding: the only pad-dependent inputs are the two booleans "left/right
button pressed" and the resulting facing value, and the lemma quantifies over *all* of them.

## 1. What the ROM does per frame (whitebox trace)

`PlayerCtrlRoutine` (`$b0e9`) → `PlayerMovementSubs` (`$b1a6`) runs, per frame, in order:
`MovePlayerHorizontally` → `ImposeFriction` (`$b5a8`) → `MovePlayerVertically` →
`MovePlayerHorizontally` (second pass) → `ChkPOffscr` (`$b000`). The `$0057` write set of the
whole ROM is exactly nine instructions — `grep "Player_X_Speed"` over the disassembly:

| address | routine | effect |
|---|---|---|
| `$b02c` | `ChkPOffscr` | `Player_X_Speed := 0` when the player is off-screen (never inside a control section) |
| `$b221`, `$b22b` | `EnterSidePipe` (`$b21f`) | `8`, or `0` when `Player_X_Position & $0F = 0` |
| `$b5c0`, `$b5ed`, `$b5f7`, `$b60b`, `$b615` | `ImposeFriction` | the only per-frame *continuously varying* write |
| `$d958` | `KillPlayer` | `0` |
| `$de1a` | `HandleAxeMetatile` | `$18` (end of game) |
| `$de8e` | `PutPlayerOnVine` | `0` |
| `$df6d` | `ImpedePlayerMove` | `0` |

`ImposeFriction` (`$b523`–`$b61c`) in turn reduces to two adders:

* right adder — `d = fl + borrow` with `borrow = 1` iff `Player_X_MoveForce < FrictionData`:
  `adc` at `$b5bd`, `clc`/`adc` again at `$b5ea` (the **skid double adder**);
* left adder — `d = fl + carry` with `carry = (MoveForce + fl) div 256`:
  `adc` at `$b60a`, `clc`/`adc` again at `$b612`;
* `Player_X_MoveForce += fl` (`$b5d6`, `$b604` — both branches always add `fl`);
* one of `MaxLeftXSpdData` / `MaxRightXSpdData` gives the cap `maxR`/`maxL`
  (`lda MaxRightXSpdData,y` at `$b5f4`, `lda MaxLeftXSpdData,y` at `$b5d3`; the index comes from
  `GetXPhy`, `$b5a8`: walk = entry 0 = `40`/`216`, jump = 1, swim = 2);
* if the (post-sign-adjust) value is at or beyond the cap, **`Player_X_MoveForce` is zeroed**
  (`$b5fe`/`$b5d9`), killing the carry — i.e. the clamp is exactly the `Physics.lean` model
  `rghtSpeed`/`leftSpeed` with `N`/`C` chosen by signed comparison (`$b5fb`–`$b617`, `$b5de`–`$b5f2`).

So per frame the speed byte changes by at most **+2** (skid: `fl + 1` twice) respectively
**−4** (`0xE4 = −28` clamped, `fl = 0xE4` twice in one frame). `MoveObjectHorizontally` (`$bf0f`)
adds `Player_X_MoveForce/16` px and `16·Player_X_MoveForce mod 256` subpixels to the 24-bit
`page:x:mf` position (`add24`/`movePos` in `Physics.lean`); the sign extensions are
`velHi`/`pageAdder`.

### Pad-dependent branches that do *not* raise the increment

* **L+R facing values 0/3.** Facing (`PlayerFacingDir`, `$05`) is *not* restricted to 1/2: with
  L+R held the engine can leave `$05 = 0` or `3` (the TAS holds L+R on 85 frames, first at frame
  196, and increments `+2` there). Nothing in the lemma depends on which encoding is used: the
  model takes the raw `Left_Right_Buttons` byte (`lrc`, or `pad &&& 3` in `accel_step_pad`) and the
  analysis is exhaustive over *all* its values, so `0`, `3` and any other byte are covered.
* **Powerup jump / running jump (`RunningTimer` `$0704`)**: `Player_X_MoveForce` gets one more
  `+4`/`+7` on the frame the jump starts ($b07e `lda #$04`, `$b086` `lda #$07`,
  `sta Player_X_MoveForce`), plus `Player_X_Speed += 1` ($b07f, `JumpMForceData`). The MoveForce
  bump is *not* a speed change by itself — it enters through `MoveObjectHorizontally` in the
  same frame (≤ sqrt-related to ≤ 1 px) and through the carry on the *next* frame's adders.
  Neither can raise the byte delta above 2: the next-frame adder is `fl + carry` with
  `carry ≤ 1`, and the clamp still applies. Formally this is why the lemma's `hstep` is stated
  as a hypothesis on `spd` rather than proved from the pad — the jump frame is covered by
  `movePos`/`advance` (bounded by `16 * spd` only when `MoveForce < 256`, which always holds).
* **Wall jump / springboard / enemy bounce**: `ImpedePlayerMove` (`$df4b`–`$df6d`) sets
  `Player_X_Speed := 0` and pushes the player 1 px out of the wall; springs and stomps only write
  `Player_Y_Speed` (`EnemyBGCState`/`PlayerBounce`). So they never increase the horizontal speed —
  they only reset it to 0.
* **`Player_X_Speed = $ff`** occurs in the TAS (8-4 water entry): that is `−1`, i.e. leftward; the
  rightward projection `spdR` treats it as 0 (`spdR b = b if b ≤ 40 else 0`), which is *sound*
  but here also *tight* — see the 8-4.4 row (bound = TAS-adjacent).

## 2. The lemma (`NesMario/Bounds/Accel.lean`)

```lean
theorem accel_step_pad (pad s mf fl fh maxL maxR : Nat) (_hpad : pad < 256)
    (hs : s ≤ 40 ∨ 216 ≤ s) (hs' : s < 256) (hmf : mf < 256) (hfl : fl < 256)
    (hfh : fh ≤ 1) (hmR : maxR ≤ 40) (hmL : 216 ≤ maxL) (hmL' : maxL < 256) :
    spdR (imposeFriction s mf (pad &&& 3) fl fh maxL maxR).1 ≤ spdR s + 2
```

* `accel_step` is the ROM-shaped core: for all `s ∈ [0,40] ∪ [216,255]`, `mf, fl < 256`,
  `fh ≤ 1`, `maxL ∈ {0xD8,0xE8,0xF0}`, `maxR ∈ {0x28,0x18,0x10}`, all four `lrc` values:
  the statement covers *both* halves of the speed byte (`s ≤ 40` and `s ≥ 216`), so the bound also
  holds when the player is moving left and reverses; on the left half `spdR s = 0` and the
  conclusion is `spdR v' ≤ 2`. Proof: the four adder cases reduce to `Nat` arithmetic on `fl + carry`
  (`rghtSpeed_spdR`, `leftSpeed_spdR`, `*_left` variants) with `carry ≤ 1` proved from
  `mf, fl < 256` (`carry_le_one`, `borrow_le_one`), and the clamp cases use
  `Nat.sup`-free `omega` on `rghtSpeed`/`leftSpeed`'s branch conditions.
* Facing: the two facing values `0`/`3` are handled by `lrc : Nat` being arbitrary (the model's
  `imposeFriction` takes the raw `Left_Right_Buttons` byte, so `0..3` and any other value are
  covered; `lrc % 2` picks the direction exactly as `$05` bit 0 does in `PlayerCtrlRoutine`).
* `spdR_le_40`: `Player_X_Speed ∈ [0,40]` during every rightward control section (proved by
  induction from `accel_step_pad`), which is the `hcap` hypothesis of the ramp.
* `advance_le` (Physics.lean): `p (n+1) ≤ p n + 16 * spdR (Player_X_Speed (n+1))` — the
  `MoveObjectHorizontally` position update, including the subpixel carry (`add24`).

### The ramp

`rampSpeed (v0 a i) = v0 + a*i`, `rampDist (v0 a n) = 16 * Σ_{i≤n} rampSpeed`, and
`rampBound (v0 a D)` is the least `m` with `256·D ≤ rampDist (v0 a m)` (`rampBound_le`,
`dist_le_ramp`). With `a = 2` and `v0 = 0` this says: from a standing start the player needs
`⌈…⌉` frames; the first 20 frames are at ≤ 2,4,…,40 subpixel/frame.

**The uncapped ramp is useless, and note 44 §5(a) had the sign of the effect wrong.** With
`v0 = 0, a = 2` the ramp *replaces* the flat cap `40` by a small number, so the bound is
`D/(small)` — much *weaker*: `rampTotal_eq : (route.map rampLeg).sum = 2287 < 11192 = routeBound`.
`ramp_weaker_than_flat` records the per-leg comparison. The useful object is the **capped ramp**,
because the game's own cap (`spdCap = 40`, a theorem: `spdR_le_40`) makes the ramp *piecewise
linear*: `rampSpeedC (v0 a i) = min (v0 + a*i) 40`. Then the ramp bound is
`D/40` **plus the forced 20-frame spin-up**, i.e. genuinely stronger:

```lean
theorem speed_le_rampC  : (∀ i, spd (i+1) ≤ spd i + a) → (∀ i, spd i ≤ spdCap) → spd n ≤ rampSpeedC v0 a n
theorem dist_le_rampC   : … → pos n ≤ pos 0 + rampDistC v0 a n
theorem rampBoundC_le   : 256 * D ≤ rampDistC v0 a n → rampBoundC v0 a D ≤ n
theorem routeLowerBoundRamp : (per-leg hypotheses) → routeBoundRamp ≤ K
```

`rampBoundC` is a bounded search capped at `D + 2` frames, so `rampBoundC_le` needs **no side
condition**: short runs fall out of `rampBoundCFuel_min`, long runs are trivial because
`rampBoundC_le_fuel` gives `rampBoundC ≤ D + 2 ≤ n`. Per-leg effect (`rampLegC_table`):

| leg | D(px) | flat | capped ramp | Δ |
|---|---|---|---|---|
| 1-1 a0 | 856 | 343 | 352 | +9 |
| 1-1 coin room | 168 | 68 | 77 | +9 |
| 1-1 a0 (2nd) | 536 | 215 | 224 | +9 |
| 1-2 | 104 | 42 | 52 | +10 |
| 4-1 | 2792 | 1117 | 1127 | +10 |
| 4-2 | 3544 | 1418 | 1428 | +10 |
| 4-2 (2nd) | 104 | 42 | 52 | +10 |
| 4-2 (3rd) | 1288 | 516 | 525 | +9 |
| 8-1 | 888 | 356 | 365 | +9 |
| 8-2 | 5960 | 2384 | 2394 | +10 |
| 8-3 | 3400 | 1360 | 1370 | +10 |
| 8-4 a1 (old) | 3368 | 1348 | 1357 | +9 |
| 8-4 a4 (old) | 3336 | 1335 | 1344 | +9 |
| 8-4 a6 (old, water) | 968 | 388 | 397 | +9 |
| 8-4 a3 (old) | 648 | 260 | 269 | +9 |
| **total** | | **11192** | **11333** | **+141** |

`rampLegC_ge_flat` proves the ramp is never weaker on this route; the numbers are printed by
`boundstool eightfour` (§4).

## 3. Evidence (G2)

### 3.1 TAS RAM audit — every frame's speed delta ≤ 2

```
$ python tools/bounds_accel.py tas
== speed-delta audit (spdR(k+1) - spdR(k) <= 2) ==
   frames           : 17867
   max delta        : 2 at frame 200
   violations       : 0
   delta histogram  : {-40: 7, -38: 2, -31: 1, -24: 6, -20: 1, -19: 1, -16: 3, -15: 4, -9: 3, -8: 1,
                       -4: 128, -3: 158, -2: 68, -1: 102, 0: 15623, 1: 1557, 2: 202}
   L+R frames       : 85  R frames: 2633  L frames: 320  none: 14830
   first L+R frame  : 196 deltas there: [1, 1, 0, 0, 1, 1, 2, 0, 0, 0, 0, 2]
```

Runs on the verified cynes RAM dump of the whole 4:54.032 movie (`.cache/cynes_ram_17868.npy`,
17,868 frames). Both directions are fine since `spdR` is 0 for the leftward values: the large
negative deltas are all `−40 → 0` transitions, which the lemma's "+2 for the rightward
projection" covers trivially.

### 3.2 Random-input cynes runs — 5 × 2000 frames

```
$ python tools/bounds_accel.py rand 5 2000
run 0: 2000 frames, max delta 2, ges 11 oper 1 state 1
run 1: 2000 frames, max delta 2, ges 8 oper 1 state 1
run 2: 2000 frames, max delta 2, ges 8 oper 1 state 1
run 3: 2000 frames, max delta 2, ges 8 oper 1 state 1
run 4: 2000 frames, max delta 2, ges 8 oper 1 state 1
TOTAL frames 10000, violations 0, worst delta 2
```

Random *pad bytes* (0–255, so L+R and U+D and everything else occur), from a deterministic
`boot()` through power-on, so the runs include title-screen/`OperMode` transitions
(`ges 11` = `PlayerDeath` in run 0). The audited quantity is the same one as the lemma's
conclusion: `spdR (Player_X_Speed at k+1) ≤ spdR (at k) + 2`.

### 3.3 ROM-level gate (already in boundstool `physgate`)

`boundstool physgate ROM 20000` runs `ImposeFriction`'s core, `MoveObjectHorizontally` and the
8-byte `ImposeFriction` input on the real ROM: **196,608 + 262,144 + 20,000 `checked`, `0`
mismatches** against `Physics.lean`'s `imposeFriction`/`movePos`. This is what makes the Lean
model, not just the real hardware, the object of the proof.

## 4. 8-4 sub-areas (part b) — `NesMario/Bounds/EightFour.lean`

Measured from the RAM dump (frame ranges are movie frames; `spawn`/`trig` are the 24-bit
`page:x:mf` positions unpacked from `$006d`/`$0086`/`$0400`):

| section | frames | spawn | end of control | trig | D(px) | cap/frame | flat bound | TAS |
|---|---|---|---|---|---|---|---|---|
| 8-4.1 | 15222–15745 | 40 | 256 | 256 | 216 | 640 subpx | 87 | 524 |
| 8-4.2 | 15916–16182 | 1848 | 2432 | 2432 | 584 | 640 | 234 | 267 |
| 8-4.3 | 16353–16547 | 3128 | 3392 | 3392 | 264 | 640 | 106 | 195 |
| 8-4.4 (water) | 16718–17413 | 56 | 1056 | 1056 | 1000 | **384** (swim cap 24) | 667 | 696 |
| 8-4.5 | 17588–17865 | 4152 | 4800 | 4800 | 648 | 640 | 260 | 280 |

Hand-off rungs (maximal `GES ≠ 8` runs between two control sections), measured:

| after section | frames | GES composition | AltEntranceControl | timer |
|---|---|---|---|---|
| 8-4.1 | 15746–15915 (170) | `3`:50 (dump pipe), `0`:24, `7`:96 (rise) | 2 (pipe) | `ChangeAreaTimer` 48 |
| 8-4.2 | 16183–16352 (170) | `3`:50, `0`:24, `7`:96 | 1 (side pipe) | 48 |
| 8-4.3 | 16548–16717 (170) | `3`:50, `0`:24, `7`:96 | 2 | 48 |
| 8-4.4 → 8-4.5 | 17414–17587 (174) | `3`:54, `0`:24, `7`:96 | 1 | 48 (+6 extra = side-pipe `Player_X_Position & $0F ≠ 0` branch) |

Code trail (`.cache/smb.asm`):
* `VerticalPipeEntry $b1e5`: `ChangeAreaTimer := $30` (48), `GES := 3`; `ChgAreaPipe $b20b` counts the
  timer down and at 0 sets `AltEntranceControl` and calls `ChgAreaMode` (disable screen, `OperMode_Task := 0`).
* `PlayerEntrance $b069` with `AltEntranceControl = 2` (`EntrMode2 $b09b`): `MovePlayerYAxis` with
  `A = $ff` (rise 1 px/frame) until `Player_Y_Position < $91`, then `PlayerRdy $b0d3`
  (`GES := 8`, `PlayerFacingDir := 1`). Measured rise: `y 240 → 145`, **96 frames** — matching
  the `07E4`-timer-quantised wait.
* `GetXPhy $b5a8`: `ldy Player_State`; `3` (climbing) → `ldy #$02`, `else` `ldy #$00`, `if Player_Jumping` `ldy #$01`;
  `MaxLeftXSpdData $b622 = $d8,$e8,$f0` (216/232/240), `MaxRightXSpdData $b624 = $28,$18,$10` (40/24/16).
  Swim (`Player_State = 2`) → 24/frame ⇒ 384 subpixels, which is the 8-4.4 cap used above.

**Corrections to notes/44 (§6)** — `levelcanon` (`boundstool levelcanon`) lists the real objects:

* `$A3FA` (8-4 main area) ends with `VerticalPipe 304`, `VerticalPipe 560`, **`VerticalPipe 3392`**,
  `ScrollLock 3568`, `Flagpole 3720`. So the third `VerticalPipe` (3392) is the trigger of the
  **third** sub-area, and the first two (304, 560) bound the first section: notes/44's
  `leg84A` trigger `3392` (D = 3368 px) is wrong — the real first chain is
  spawn 40 → (pipe 304) → 1848 → (pipe 2432…), i.e. the sections in the table above.
  The decoded chain's total is close to the notes/44 placeholder: 2038 with the measured rungs
  vs `1383 + 388 + 260 = 2031` (and **1930** with the code-proven 144-frame rungs, i.e. 101 frames
  *stronger* than the placeholder). Adding the capped ramp gives `secSumRamp = 1392` and
  `eightFourBoundRamp = 2076`. The remaining cost is structural: the three main-area sections each
  pay their own ~170-frame pipe hand-off, and only 144 of those frames are code-proven so far.
* `$AEC0` (the water sub-area) contains only `VerticalPipe 48` + `ScrollLockObject 1248`; the water
  leg's positional end is not an object metatile but the **level's last page start** (notes/44 §4
  "the one soft spot"), which the measurements now confirm is reached by a `VerticalPipeEntry`
  instead: at frame 16183 `GES = 3` with the `Player_X_Speed` frozen at `$e7/$e8 = $A3FC` (the
  main area), i.e. the water leg ends by entering a *vertical pipe object* of the main area. The
  water sub-area (`$AEC0`) is entered later (cursor `$AEC2` from frame 16600) and is left by the
  side pipe at 8-4.4 → 8-4.5.

**Coin-room pipe rise.** The 1-1 coin room is entered by the vertical pipe at `$654` with
`ChangeAreaTimer = 48` and left again by a *vertical pipe* at the top of the room: the measured
rung is 96 frames (`y 240 → 145`, `cmp #$91`), same as the pipe rises above, so the coin-room
`frozen = 96` in notes/44 §4 is the same code path, now cited (`EntrMode2 $b0a6`).

## 5. G3 — the composed bound

```
$ ./.lake/build/bin/boundstool eightfour
  notes/44 legs replaced      1383 + 388 + 260
  routeBoundFrozen            11576
  routeBound84 (measured)     11583
  routeBound84Proven          11475
  …
  secSumRamp                  1392
  eightFourBoundRamp          2076
  eightFourBoundRampProven    1968
  routeBoundRamp              11333
  routeBoundRampFrozen        11717
  routeBoundRamp84            11735
  routeBoundRamp84Proven      11627
  TAS                         17671
  gap                         5936
```

Headline (machine-checked equalities in Lean):

| bound | value | gate |
|---|---|---|
| `routeBound` (notes/38 flat, per leg) | 11192 | `routeBound_eq` |
| **`routeBoundRamp` (S5, capped ramp, per leg)** | **11333** | `routeBoundRamp_eq` |
| `routeBoundRampFrozen` (+ pipe timers) | **11717** | `routeBoundRampFrozen_eq` |
| **`routeBoundRamp84` (decoded 8-4, measured rungs)** | **11735** | `routeBoundRamp84_eq`, `routeBoundRamp84_ge_44` |
| `routeBoundRamp84Proven` (code-proven rungs only) | **11627** | `routeBoundRamp84Proven_eq` |
| TAS | 17671 | — |
| gap | 5936 | — |

Gate G3 requires **B ≥ 11576 and B ≤ the TAS per leg**: `routeBoundRamp84Proven = 11627` passes
*both* unconditionally (its rungs are 48 + 96 frames derived from `ChangeAreaTimer := $30` and the
`y < $91` rise, no measurement), and every per-leg component is checked ≤ `legT`/`tasMax`
(`legT_le_tas`, `secBoundRamp_le_tas`). The gain over `notes/44` comes from the ramp on every leg
(+141 on the 15-leg route) and from the code-proven 8-4 rungs (−101 on the 8-4 chain); the decoded
sections themselves are 7 frames weaker than the placeholder because the main area really does
contain three pipe-separated sections, each paying a hand-off the placeholder did not model.

## 6. Gate table

| gate | status | command |
|---|---|---|
| G1 build, no `sorry`, axioms | **PASS** | `lake build` (38 jobs) and `lake build boundstool` (41 jobs); `grep -c sorry NesMario/Bounds/*.lean` → 0; `lake env lean .cache/Axioms.lean` → `[propext, Quot.sound]` for `accel_step`, `accel_step_pad`, `spdR_le_40`, `rghtSpeed_spdR`, `leftSpeed_spdR`, `speed_le_rampC`, `dist_le_rampC`, `rampBoundC_le`, `routeLowerBoundRamp`, `secBound_le_of_advance`, `secBoundRamp_le`; `[propext]` for the `decide` equalities (no `Lean.ofReduceBool`, no `Classical.choice`) |
| G2 TAS RAM audit | **PASS** | `python tools/bounds_accel.py tas` → 17,867 frames, 0 violations, max delta 2 |
| G2 random cynes | **PASS** | `python tools/bounds_accel.py rand 5 2000` → 10,000 frames, 0 violations, worst delta 2 |
| G3 new B, breakdown, ≥ 11576, ≤ TAS/leg | **PASS** | `boundstool eightfour`; `routeBoundRamp84 = 11735`, `routeBoundRamp84Proven = 11627`; `routeBoundRamp84_ge_44`, `routeBoundRamp84_le_tas`, `secBoundRamp_le_tas` |
| G4 this note | **PASS** | `notes/48-accel-bound.md` |

## 7. Open problems

1. **`hadv`/`hcover` still hypotheses.** `routeLowerBoundRamp`/`secBoundRamp_le` take the
   per-frame advance rule and the distance coverage as hypotheses. `advance_le` in `Physics.lean`
   discharges the first *up to* `ChkPOffscr`/`ImpedePlayerMove` snap-back frames; those need the
   observation "0 advance ≤ bound" (`hadv_zero`) plus a case split on the frame kind. This is the
   S3 frame-abstraction bridge (`NesMario/Proofs/*`, stage 1 partial).
2. **The ramp is only worth 141 frames** because every leg already starts at `Player_X_Speed = 0`
   with a 20-frame spin-up — the flat bound's `D/40` is optimistic by only ~10 frames per leg.
   Bigger wins need *per-frame* arguments, not per-leg.
3. **Hand-off rungs dominate.** 8-4 pays 4 × ~170 = 684 frames of pipe timers; only 48 + 96 = 144 is
   code-proven. Proving the remaining 24 frames (`OperMode_Task = 1` holds `GES = 0` for one
   frame-rule period while the area reloads) needs the `$077F` timer rung from `Timer.lean`.
4. **The water leg** (8-4.4) is still the softest: cap 24 is proven from `MaxRightXSpdData[2]`, but
   the leg's *trigger* is a pipe object at 1056 px whose sub-area (`$AEC0`) has no matching data;
   notes/44's `$aec0`-based D may be wrong in either direction. `levelcanon` shows `$AEC0`'s two
   objects, so the water section is either `$AEC0` with a scroll-lock end or a main-area section —
   more ROM tracing needed (`ChkAreaObjects`/`GetAreaObjXPosition` on `$AEC2` entry).
5. **Enemy/springboard interference** is unmodelled: `ScrollLock` (3568) and `Player_State = 2`
   (swim) mean jumps are forced in places; a passive lower bound holds, but a *tight* bound would
   need the forced-jump argument.
