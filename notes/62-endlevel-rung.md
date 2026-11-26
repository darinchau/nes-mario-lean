# 62 — Scoping rung A: the end-of-level sequence is a *timer refund*, not a constant

Worktree L7, follow-up to `notes/61`. Rung A of `notes/54-handoff.md` §L7 was estimated at
"+2,300..2,700 frames" from the 2,802 frames the TAS spends in `ges 4+5`. That estimate is wrong,
and the reason matters: the largest phase of the end-of-level sequence is the **game timer being
cashed in for points at exactly one unit per frame**, i.e. it is a refund of the time the player
saved, not a fixed cost. This note records the decode, the measured structure per flagpole, and
what can actually be claimed.

## Structure (`ges 4` = `FlagpoleSlide` `$b2a4`, `ges 5` = `PlayerEndLevel` `$b2ca`)

`PlayerEndLevel` runs `AutoControlPlayer` (hold right) every frame and gates progress on
`StarFlagTaskControl` (`$0746`), which is driven by the star-flag object (`RunStarFlagObj` `$d2d9`,
`JumpEngine` table at `$d2e8`):

| `StarFlagTaskControl` | routine | what it costs |
|---|---|---|
| 0 | `StarFlagExit` `$d311` | until the player lands on a floor tile (`Player_CollisionBits` d0, `ChkStop` `$b2e3`); walks to the castle |
| 1 | `GameTimerFireworks` `$d2f2` | 1 frame, then `StarFlagTaskControl := 2` |
| 2 | `AwardGameTimerPoints` `$d312` | **1 frame per remaining game-timer unit**; when the display hits `000`, `StarFlagTaskControl := 3` |
| 3 | `RaiseFlagSetoffFworks` `$d34e` | flag rises 1 px/frame until `Enemy_Y_Position < $72` |
| 4 | `DelayToAreaEnd` `$d3a2` | `EnemyIntervalTimer,x := #$06` then wait for it to expire **and** `EventMusicBuffer` empty: 6 interval ticks |
| 5 | — | `PlayerEndLevel` `$b2f6`: `inc LevelNumber`, `inc AreaNumber`, `LoadAreaPointer`, `ChgAreaMode` |

`AwardGameTimerPoints` is the important one: `lda FrameCounter / and #%00000100` gates only the tick
sound effect, the `DigitsMathRoutine` subtraction (`DigitModifier+5 := $ff`, offset `$23`) runs once
per frame. So the phase lasts `GameTimerDisplay + 1` frames, and the game timer in play mode ticks
once per 24 frames (`GameTimerCtrlTimer := #$18` at `$b786`). **Every frame saved during play comes
back as 1/24 of a frame at the flagpole.**

## Measured, all five flagpoles (row index = movie frame in `.cache/trace.csv`)

| flagpole | frames | `gt` at grab | task 0 | task 2 | task 3 | task 4 | task 5 | `itc` at task-4 start |
|---|---|---|---|---|---|---|---|---|
| 1-1 | 1287..1944 | 370 | 127 | 371 | 32 | 126 | 2 | 20 |
| 4-1 | 5423..6042 | 340 | 127 | 341 | 32 | 118 | 2 | 12 |
| 8-1 | 10343..10813 | 200 | 127 | 201 | 32 | 109 | 2 | 3 |
| 8-2 | 12474..12956 | 338 | 2 | 339 | 32 | 108 | 2 | 2 |
| 8-3 | 14488..15057 | 244 | 113 | 245 | 32 | 117 | 2 | 11 |

Every column checks out against the code:

* task 2 `= gt + 1` in all five (370/371, 340/341, 200/201, 338/339, 244/245). Sum 1,497 of the
  2,802 frames.
* task 3 `= 32 = $92 - $72` in all five: the flag's post-slide y is `$92`, it rises to `$71` at one
  pixel per frame.
* task 4 `= itc + 106` in all five (20+106, 12+106, 3+106, 2+106, 11+106): the first
  `EnemyIntervalTimer` decrement lands after `itc+1` frames, the next five every 21. So the phase is
  106..126 depending on the `IntervalTimerControl` phase — the same geometry as
  `Bounds/Timer.lean`'s `outPh`.
* task 5 is 1-2 frames: `cmp #$05 / bne ExitNA` fires on the frame the control reaches 5, and
  `ChgAreaMode` is called immediately.

## Two different kinds of rung

**A1 — constants (claimable now).** Per flagpole: task 4 `>= 106` (6 × 21 − 20 worst phase). That
is **530 over the run** (see Status below). Two neighbouring pieces are documented but *not*
claimed: task 3 (`>= 31`, ROM source of y0 = `$91` unidentified) and task 5, whose transition frame
is the `ChgAreaMode` frame that `Handoff.lean` already counts — counting it here would double count.
Task 0 is a positional walk (`AutoControlPlayer`, cap `$18`, from the pole x to the castle door x)
and belongs to the ramp legs, not here.

**A2 — the refund coupling (the big one, needs new machinery).** Let `L` be the level's time limit
(header `GameTimerSetting` 1/2/3 -> display starts `401`/`301`/`201`, `GameTimerData` `$912d` =
`[$20,$04,$03,$02]`, `$9178-$918e`) and `n` the frames spent in the level. Then

```
units used  <= ceil(n / 24)          (tick period 24, timer paused outside gameplay)
award frames = remaining units       (= display + 1)
total(level) = n + award + fixed  >=  L + (23/24) * n + fixed
```

Summed over the five flagpole levels with `n` lower-bounded by the travel rungs, this is worth
roughly `sum(L) - sum(n)/24 ~= 1800 - 490 = +1,310` frames. It changes the shape of the headline
theorem from a plain sum to `max` of two linear forms, and its proof obligations are:

1. tick period: at most one `GameTimerDisplay` decrement per 24 gameplay frames
   (`GameTimerCtrlTimer` `$b764-$b792`, compared only when `OperMode_Task = 3`);
2. award: `AwardGameTimerPoints` decrements exactly once per frame until `000` (so the phase is
   `display + 1`);
3. limit: `GameTimerSetting` per level from the header, display `X01`;
4. the route-level `max(travel, L + 23n/24)` algebra.

## Side finding: the TAS uses the flagpole glitch in 4 of 5 levels

`FlagpoleSlide` `$b2a4` starts with `lda Enemy_ID+5 / cmp #FlagpoleFlagObject / bne NoFPObj`, and
`NoFPObj` `$b2bf` is `inc GameEngineSubroutine` — if slot 5 does not hold the flag object, the slide
is skipped entirely and the player is in `PlayerEndLevel` on the very next frame. In the trace only
8-3 enters `ges 4` (61 frames, grab at y=17 down to y=139); 1-1, 4-1, 8-1 and 8-2 jump straight from
`ges 8` to `ges 5` (e.g. frame 1287: `ges 8` at x=86 -> `ges 5`, `Player_State = 3`, y=164). The
player is then left in the climbing state and `AutoControlPlayer` moves him right at 1 px/frame
(frames 1306..1336: x 89 -> 103) until he drops to the ground and walks at the `$18` cap.

Consequence for A1: the 127-frame task 0 of 1-1 is *not* a ROM constant — it is hang + climb + fall +
walk, level-specific, and its lower bound needs the climb-speed argument, not the flagpole ladder.

## Status (A1 shipped)

* A1 is `NesMario/Bounds/EndLevel.lean` (tool: `boundstool endlevel`):
  `flagTaskDelay_ge : arrival + 106 ≤ flagTaskDelayFrames phase arrival` (and `_le`, `≤ arrival + 126`),
  `endLevelBound = flagpoles * 106 = 530`, composed bound
  `routeBoundRamp84Proven + endLevelBound = 12265`, gap `5406`.
  Axioms: `flagTaskDelay_ge/_le` `[propext, Quot.sound]` (from `Bounds.Timer`), the composed
  theorems `[propext]` only.
* Still open in A: task 3 flag raise (32 = `$92 - $72` on all five flagpoles, but the ROM path that
  leaves the flag object at y = $91 is unidentified), the task 0 walk-to-castle positional bound,
  and A2's coupling (+~1,310, 4 lemmas listed above).

## Revised expectation for A

* A1: **+530 shipped** (106 × 5, `DelayToAreaEnd` only).
* A2: **+~1,310** but needs 4 new lemmas and a `max`-shaped route bound.
* The original "+2,300..2,700" is not reachable: 1,497 of the 2,802 frames are the timer refund,
  which is a function of how fast the level was completed, not an independent cost.

Order of attack: A1 (same pattern as B1, cheap), then A2 (biggest remaining single rung), then the
B2 level-load reload (138/level, `ScreenTimer` 126 + 12) which also overlaps task 0 here.

## ROM / RAM index for this note

`StarFlagTaskControl = $0746`, `GameTimerCtrlTimer = $0787`, `GameTimerDisplay = $07f8`,
`GameTimerSetting = $0715`, `LevelNumber = $075c`, `AreaNumber = $0760`, `HalfwayPage = $075b`,
`FetchNewGameTimerFlag = $0757`, `EventMusicBuffer = $fb`, `Player_State = $1d`,
`Player_CollisionBits = $0490`, `Enemy_ID+5 = $1b`, `Enemy_Y_Position,x` = `$cf,x`,
`EnemyIntervalTimer,x` = `$0796,x`, `Player_SprAttrib = $03c4`.
