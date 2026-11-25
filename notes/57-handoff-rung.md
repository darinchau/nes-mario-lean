# 57 — The area-reload rung (B1): pipe hand-offs are 170/174 frames, proven

Worktree L7. Rung **B** of `notes/54-handoff.md` §L7, first increment. Takes the 8-4 pipe hand-off
out of the "measured rungs" column: the headline bound no longer depends on frame counts read off
the TAS trace.

## Result

| quantity | before | after |
|---|---|---|
| `EightFour.HANDRUNG_PROVEN` | `[144,144,144,144]` (`ChangeAreaTimer` + rise only) | `[170,170,170,174]` |
| `routeBoundRamp84Proven` | 11627 | **11735** |
| `routeBoundRamp84` (measured rungs) | 11735 | 11735 |
| gap to the TAS (17671) | 6044 | **5936** |

`routeBoundRamp84Proven_eq_measured : routeBoundRamp84Proven = routeBoundRamp84` is now a theorem:
there is a single 11735, and it rests on ROM code only.

## What the 26 missing frames are

One hand-off, from `.cache/trace.csv` (row index = movie frame);
frames 15746..15916):

| frames | n | ROM phase |
|---|---|---|
| 15746..15793 | **48** | `VerticalPipeEntry` `$b1e5` -> `ChgAreaPipe` `$b20b`: `dec ChangeAreaTimer` 48 -> 1; x frozen at 20, y sinks 96 -> 144 (1 px/frame) |
| 15794 | **1** | timer hits 0 -> `ChgAreaMode` `$b213`: `inc DisableScreenFlag`, `OperMode_Task := 0`; `GameCoreRoutine` `$aeea` sees task < 3 and returns |
| 15795 | **1** | `OperMode_Task = 0` -> `InitializeArea` `$8fe4`: `InitializeMemory` clears `$0000-$074b` (so `GameEngineSubroutine := 0`, `ScreenRoutineTask := 0`), `ColumnSets := #$0b` `$902a`, `inc OperMode_Task` `$905d` |
| 15796..15817 | **22** | `OperMode_Task = 1` -> `ScreenRoutines` `$8567`: **10 one-frame subtasks + 12 `ColumnSets` frames** |
| 15818 | **1** | `OperMode_Task = 2` -> `SecondaryGameSetup` `$9071`, `inc OperMode_Task` `$90c8` |
| 15819 | **1** | `OperMode_Task = 3`, `GameEngineSubroutine = 0` -> `Entrance_GameTimerSetup` `$9131`: player -> x 56, y 240, `GameEngineSubroutine := 7` `$91b8` |
| 15820..15915 | **96** | `PlayerEntrance` -> `EntrMode2` `$b09b`: `MovePlayerYAxis` `$b200` with `A = $ff`, 1 px/frame, until `Player_Y_Position < $91` (240 -> 144) |
| 15916 | — | `PlayerCtrlRoutine` (`GameEngineSubroutine = 8`): control resumes |

`48 + 1 + 1 + 22 + 1 + 1 + 96 = 170`. The side-exit pipe (8-4.4 -> 8-4.5, frames 17414..17588) is
the same table with `ChangeAreaTimer = 52` (`AreaChangeTimerData` `$de03` = `$a0,$34`, indexed by
`ScreenLeft_PageLoc ≠ 0`): `52 + 26 + 96 = 174`. The 26-frame middle section is identical in both
cases (verified frame by frame in the trace).

## Why 22 and not 20 or 24

The `ScreenRoutines` ladder for a pipe entry is the `JumpEngine` table at `$856d` walked with the
tail of each subtask:

```
0 InitScreen -> 1 SetupIntermediate -> 2 WriteTopStatusLine -> 3 WriteBottomStatusLine
4 DisplayTimeUp -> 6      (NoTimeUp $86a2: `inc ScreenRoutineTask` then `jmp IncSubtask`)
6 DisplayIntermediate -> 8 (AltEntranceControl ≠ 0 -> NoInter $86e0: `lda #$08`)
8 AreaParserTaskControl   (`inc DisableScreenFlag`, `dec ColumnSets / bpl`)  = 12 frames
9 GetAreaPalette -> 10 GetBackgroundColor -> 11 GetAlternatePalette1 -> 12
12 DrawTitleScreen -> `inc OperMode_Task` (OperMode ≠ 0 -> `bne IncModeTask_B` $874e)
```

So 10 one-frame subtasks (all but the parser entry) + `ColumnSets` 11 -> `bpl` at 0 = 12 frames. The
`ColumnSets` count is not a guess: `InitializeArea` writes `#$0b` itself (`$902a`/`$902c`,
comment "12 column sets"), and `AreaParserTaskControl` `inc`s `DisableScreenFlag` once per parser
frame, which is exactly the 1..13 ramp visible in the trace (`dis` column, 15795..15817).

`NesMario/Bounds/Handoff.lean` encodes this as `nextSubtask` + `screenLadder = [0,1,2,3,4,6,8,9,10,
11,12]` + `IsLadder` (proved `true` by `decide`), so the ladder argument is machine-checked, not
just prose; `ColumnSets` is a parameter (`reloadFramesOf cols = 14 + cols`), so
`handoffFrames_ge : 11 ≤ cols -> 26 ≤ 1 + reloadFramesOf cols` re-instantiates against any
measured parser length.

## Scope: which hand-offs this covers

* Covered: every pipe entry whose `AltEntranceControl ≠ 0` — castle-area vertical pipes
  (`VerticalPipeEntry` sets y = 2 when `AreaType = 3`) and side-exit pipes (`SideExitPipeEntry`
  sets y = 2). That is all four 8-4 hand-offs and any warp-free castle pipe.
* **Not** covered: `AltEntranceControl = 0` (warp-zone pipes and the flagpole/level-load path).
  There `DisplayIntermediate` `$86b1` falls through to `PlayerInter`, which writes the "WORLD x-y"
  intermediate screen and calls `ResetScreenTimer` (`ScreenTimer` `$07a0`); the TAS then sits in
  `ScreenRoutineTask = 7` for 126 frames, i.e. the level-load reload is 138 = 12 + 126. That is
  the next increment (B2), and its 126 is a `ScreenTimer` countdown, not a structural ladder.

## Verification

```
lake build                                   # 59 jobs, ok
./.lake/build/bin/boundstool handoff         # ladder, rungs, 48+26+96 = 170 / 52+26+96 = 174
./.lake/build/bin/boundstool eightfour       # proven rungs == measured rungs, 11735
```

Axiom audit (`#print axioms` in `Handoff.lean`): `handoffFrames_eq` and `handoff_decomposition`
depend on **no** axioms; `handoffFrames_ge` only on `[propext, Quot.sound]`; `pipeHandoff_le_measured`
none. `EightFour.HANDRUNG_PROVEN_eq : HANDRUNG_PROVEN = HANDRUNG` and
`routeBoundRamp84Proven_eq_measured` are both `by decide`.

## Side findings (for later rungs)

1. **The 48 is also a displacement rung.** During `VerticalPipeEntry` the player sinks 1 px/frame
   (y 96 -> 144 across frames 15746..15793). So the 48 can be re-proved from
   `Player_Y_Position` displacement alone, in the same style as `ScreenLeft_PageLoc >= 21` — useful
   when the timer constants themselves have to be discharged against the machine model.
2. **No 21-frame quantization in the reload.** `IntervalTimerControl` (`itc`) keeps ticking through
   `OperMode_Task = 0..2` (the trace shows it running 0,20,19,... without a stall). The reload is
   frame-exact, so it is a *structural* rung and does not interact with `Bounds/Timer.lean`'s grid
   machinery.
3. **RAM addresses used here (disassembly `.eq` block, not the community map):**
   `ColumnSets = $071e`, `ScreenRoutineTask = $073c`, `AltEntranceControl = $0752`,
   `BackgroundColorCtrl = $0744`, `DisableScreenFlag = $0774`, `VRAM_Buffer_AddrCtrl = $0773`,
   `OperMode = $0770`, `OperMode_Task = $0772`, `ChangeAreaTimer = $06de`,
   `Sprite0HitDetectFlag = $0722`, `AreaParserTaskNum = $071f`, `ScreenTimer = $07a0`,
   `GameEngineSubroutine = $000e` (zero page). Earlier working notes had `$073d`/`$071a`/`$0744` for
   `ScreenRoutineTask`/`ColumnSets`/`AltEntranceControl`; those are wrong.

## Next

1. **B2** — the level-load reload rung for the other 10 area entries (`AltEntranceControl = 0`,
   `ScreenRoutineTask = 7`, 126 frames of `ScreenTimer`): worth ~+1.3K when summed over the 7 level
   loads, and it is the same `ScreenRoutines` ladder plus one timer countdown.
2. **A** — the end-of-level rung (`ges 4+5`, 2,802 frames of the TAS's 5,931 non-control frames):
   `StarFlagTaskControl` slide, two `#$0b` delay loops, `DelayToAreaEnd` (>= 126), the
   pole -> castle walk, `Areachange`. Biggest remaining rung.
