# 60 — The level-load rung (B2)

Status: **written**, `lake build boundstool` 53 jobs OK, axioms clean (no `sorryAx`).
New file: `NesMario/Bounds/Load.lean`. New tool command: `boundstool load`.

## 0. Result

Every level entry (`OperMode ≠ 0`, `AltEntranceControl = 0`) spends **at least 151 frames** in the
`OperMode_Task` ladder. The route enters seven levels (1-1, 4-1, 4-2, 8-1, 8-2, 8-3, 8-4; 1-2 is
entered through the pipe that `notes/57` covers), so the rung is **7 · 151 = 1,057 frames**:

| part | frames |
|---|---|
| travel theorem (`routeLowerBoundRamp84`) | 11,735 |
| end-of-level (`EndLevel.endLevelBound`, notes/58) | 530 |
| seven level loads (`Load.loadFramesTotal`) | 1,057 |
| **headline** (`headline_with_loads`) | **13,322** |
| TAS | 17,671 |
| gap (`headline_with_loads_gap`) | **4,349** |

```
$ boundstool load
  ScreenTimer armed with    7   (`$88a5` `lda #$07`, one tick per firing frame)
  subtask 7 hold            129 for phase=20 arm=100   (range 126..146)
  ladder per load           task0 1 + srt 0..4 5 + srt6 1 + hold + srt8 12 + srt 9..12 4 + task2 1 + spawn 1
  levelLoadFrames           151
  loads on the route        7
  loadFramesTotal           1057   (measured 1,145)
  travel + end + loads      13322
  gap to TAS                4349
```

## 1. The ROM loop

A level entry has `AltEntranceControl = 0`, so `DisplayIntermediate` (`$86a8`) does **not** take the
`NoInter` short-cut that pipe entries use (B1) — it runs `PlayerInter` (`$86c2`), which arms the
`ScreenTimer` and advances the ladder:

```
86c2  PlayerInter: jsr ResetScreenTimer     ; $86ca
...
88a5  ResetScreenTimer: lda #$07
88a7                   sta ScreenTimer      ; seven ticks
88aa                   inc ScreenRoutineTask ; 6 -> 7
```

Subtask 7 is `ResetSpritesAndScreenTimer` (`$889d`):

```
889d  lda ScreenTimer
88a0  bne NoReset          ; hold while non-zero
88a2  jsr MoveAllSpritesOffscreen
88a5  ResetScreenTimer: lda #$07
88a7                   sta ScreenTimer      ; re-arm for the gameplay countdown
88aa                   inc ScreenRoutineTask ; 7 -> 8
88ad  NoReset: rts
```

`DecTimers` (`$8131`) decrements `ScreenTimer` once per frame-rule period (21 frames,
`NesMario.Bounds.Timer`), the first tick no earlier than one frame after the arming frame:

* tick frames: `fireAtPh phase (arm + 1) + k · 21`, `k = 0..6`;
* the seventh tick lands at `≥ arm + 1 + 6 · 21 = arm + 127` and `≤ arm + 147`;
* the subtask runs on every frame from `arm + 1` up to the frame *before* the tick frame (on the
  tick frame it sees zero, re-arms and advances), so the hold is `tickFrame - arm - 1`, i.e.
  **≥ 126** and **≤ 146** frames.

Lean (`Load.lean`): `loadTicks = 7`, `loadTickFrame`, `loadHoldFrames` with
`loadHoldFrames_ge : 126 ≤ …` and `loadHoldFrames_le : … ≤ 146`; `levelLoadFramesExact` is the
whole ladder as a function of `(phase, arm)`, and `levelLoadFrames_le` proves
`151 ≤ levelLoadFramesExact phase arm` for every phase and arming frame.

## 2. The ladder, frame by frame

| subtask | routine | frames | why forced |
|---|---|---|---|
| task 0 | `ChgAreaMode` | 1 | single pass, sets `OperMode_Task = 0` |
| task 1, srt 0 | `InitScreen` | 1 | one pass |
| srt 1 | `SetupIntermediate` | 1 | `jmp IncSubtask` |
| srt 2 | `WriteTopStatusLine` | 1 | one pass |
| srt 3 | `WriteBottomStatusLine` | 1 | one pass |
| srt 4 | `DisplayTimeUp` | 1 | one pass |
| srt 6 | `DisplayIntermediate` → `PlayerInter` | 1 | arms the timer, 6 → 7 |
| srt 7 | `ResetSpritesAndScreenTimer` | ≥126 | `ScreenTimer` 7 → 0 on the 21-frame grid |
| srt 8 | `AreaParserTaskControl` | 12 | `ColumnSets` 11 → −1 (proved in B1) |
| srt 9–12 | palette / colour / alternate / `DrawTitleScreen` | 4 | one pass each |
| task 2 | `SecondaryGameSetup` | 1 | one pass, `inc OperMode_Task` |
| task 3 | `GameCoreRoutine` → `GameRoutines` 0 (spawn) | 1 | sets `GameEngineSubroutine = 7` |

Also forced: during task 1 and task 2 the player cannot be moved at all — `GameCoreRoutine`
returns before `GameRoutines` unless `OperMode_Task ≥ 3`, and `AreaParserTaskControl` sets
`DisableScreenFlag = 1` for all 12 parser frames.

## 3. Verification against the trace

The measured loads (task-0 frame to the spawn frame, `.cache/trace.csv`) are

| load | measured | rung |
|---|---|---|
| 1-1 | 164 | 151 |
| 4-1 | 165 | 151 |
| 4-2 | 164 | 151 |
| 8-1 | 160 | 151 |
| 8-2 | 164 | 151 |
| 8-3 | 164 | 151 |
| 8-4 | 164 | 151 |
| total | 1,145 | 1,057 |

`loadFramesTotal_le_tas : 1057 ≤ 1145`. The title-screen ladder (152 frames) is the only one that
sits on the rung — its hold is 127 (frame 48 arms, ticks at 50…176), i.e. the tightest alignment
seen in the TAS. The 8-1 load (160) is short because the TAS arrives with a phase that gives a
135-frame hold.

Note these loads are *not* part of the travel legs: the legs start at the spawn frame
(`GameEngineSubroutine = 8`), while the load frames are spent in tasks 0–3 of the previous
`OperMode_Task` ladder. They are therefore additive with `routeLowerBoundRamp84` and with
`endLevelBound` (`total_of_three_parts`, `hD : K + E + R = D`).

## 4. Axiom audit

| theorem | axioms |
|---|---|
| `loadHoldFrames_ge`, `loadHoldFrames_le`, `levelLoadFrames_le` | `[propext, Quot.sound]` |
| `levelLoadFrames_eq`, `loadFramesTotal_eq`, `loadFramesTotal_le_tas` | none |
| `total_of_three_parts` | `[propext, Quot.sound]` |
| `headline_with_loads`, `headline_with_loads_gap` | `[propext]` |

## 5. What is still hypothesis

* `hK` — that a run decomposes into the seven level entries, the 12 travel legs, the five 8-4
  sections, the four 8-4 pipe hand-offs and the five flagpoles, in this order. The rungs are
  conditional on it.
* The per-frame physics facts (`hadv`, `hstep`, `hcap`, …) of the travel legs — L5.
* The `Machine` bridge (abstract model vs cynes).

## 6. Next steps, ranked

Measured `ges 5` phases (`.cache/trace.csv`, `sftask` = `StarFlagTaskControl`), frames per phase:

| level | walk (0) | timer payout (2) | fireworks (3) | `DelayToAreaEnd` (4) | done (5) |
|---|---|---|---|---|---|
| 1-1 | 126 | 371 | 32 | 126 | 2 |
| 4-1 | 126 | 341 | 32 | 118 | 2 |
| 8-1 | 126 | 201 | 32 | 109 | 2 |
| 8-2 | 1 | 339 | 32 | 108 | 2 |
| 8-3 | 112 | 245 | 32 | 117 | 2 |

Phase 3 (flag raise / fireworks) is a constant **32** on all five flagpoles — a cheap candidate
rung (5 × 32 = 160) once the routine that lifts the `FlagpoleFlagObject` from `$91` to `$72` is
identified (notes/58 deferred it for exactly this reason). Phase 0 is the `AutoControlPlayer` walk
to the castle door (`PlayerEndLevel` `$b2ca` forces `#$01` = right, then waits for
`Player_CollisionBits` d0), a positional leg from the flagpole x to the castle door x; 8-2's
one-frame walk shows the door bit can already be set when `ges 5` starts (its castle sits next to
the flagpole), so that rung needs the per-level castle geometry.

1. **`Areachange` walk** — `PlayerEndLevel`'s tail (`ges 5`, castle walk) is still unbounded apart
   from `endLevelBound`; `AutoControlPlayer` moves the player at 1 px/frame for the walk to the
   castle door, and the `Areachange` trigger then starts the *next* load. The castle walk length
   per level is a positional tail (like the `DelayToAreaEnd`/`RaiseFlag` phases of notes/58).
2. **L5** — promote `hadv`/`hstep` to lemmas about `Step`: the largest remaining travel gap.
3. **Section-level `secSub` coverage** — `EightFour`'s section distances come from the section
   starts; a per-section argument would make the `hcover` facts ROM-level.
4. **`hK`** — route canonicity; the only hypothesis that can invalidate every number above.

## 7. Reproduction

```bash
source scripts/lean4-env.sh && lake build boundstool    # 53 jobs
./.lake/build/bin/boundstool load                       # 151 per load, 1057 total, 13322 / 4349
./.lake/build/bin/boundstool headline                   # 12265 / 1057 / 13322 / 4349
```
