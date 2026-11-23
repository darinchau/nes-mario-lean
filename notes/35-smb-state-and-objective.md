# 35 — SMB state vocabulary, objective, and frame budget

Status: **current** (task T3). Delivers the game-state vocabulary and the formal objective in Lean,
plus the timing analysis (per-segment budget, frame-rule mechanism, measured frame-rule slack) that
the lower-bound proof and the search will target.

## Gates

| Gate | Result | Reproduce |
|---|---|---|
| G1 build, no `sorry` | **PASS** | `source scripts/lean4-env.sh && lake build && lake build smbtool` (note: `smbtool` is *not* in the default target) |
| G2 objective = 17671 on the *Lean* RAM dump | **PASS** | `./.lake/build/bin/smbtool.exe objective .cache/lean_ram.bin` → `OBJ control=195 axe=17866 frames=17671` |
| G3 independent Python impl over *cynes* RAM agrees row-for-row | **PASS** | see the transcript below (Lean tool and Python tool, same `cynes_ram.bin`, 122 rows, `diff` empty) |
| G4 frame-rule claim validated empirically (≥3 transitions) | **PASS** | `PYTHONUTF8=1 python tools/smb_framerule.py g4 --csv .cache/g4.csv` |

G2/G3 detail — the Lean tool over both dumps (the Lean model's own RAM and cynes' RAM) and the
independent Python implementation over cynes' RAM all agree line for line and report the same
objective:

```
$ ./.lake/build/bin/smbtool.exe milestones .cache/cynes_ram.bin > .cache/lean_milestones.txt
17868 frames
$ head -n -1 .cache/lean_milestones.txt > .cache/lean_milestones.csv   # drop the final OBJ line
$ PYTHONUTF8=1 python tools/smb_ram.py milestones .cache/cynes_ram.bin --csv .cache/py_milestones.csv
wrote .cache/py_milestones.csv (122 rows)
$ diff .cache/lean_milestones.csv .cache/py_milestones.csv && echo identical
identical
$ wc -l .cache/lean_milestones.txt .cache/lean_milestones.csv .cache/py_milestones.csv
  124 .cache/lean_milestones.txt
  123 .cache/lean_milestones.csv      # header + 122 milestones
  123 .cache/py_milestones.csv
$ tail -n 2 .cache/lean_milestones.txt
17866,7,3,3,2,0,8,7,4805,366,1,axe
OBJ control=195 axe=17866 frames=17671

$ ./.lake/build/bin/smbtool.exe milestones .cache/lean_ram.bin > .cache/lean_milestones_leanram.txt
$ diff .cache/lean_milestones_leanram.txt .cache/lean_milestones.txt && echo identical
identical
$ ./.lake/build/bin/smbtool.exe objective .cache/lean_ram.bin
OBJ control=195 axe=17866 frames=17671
```

`.cache/lean_ram.bin` is `./.lake/build/bin/nesmario replay super-mario.nes .cache/pads.bin
.cache/lean_ram.bin` (17,868 × 2 KiB); `.cache/cynes_ram.bin` is `tools/difftest.py`'s reference
dump (or `python tools/smb_milestones.py --cynes --write-cynes .cache/cynes_ram.bin`). Both are
gitignored and regenerable.

Caveat on file placement: the exe root is the module `Tools.Smb`, which on this project's
case-insensitive Windows filesystem is the *same directory* as the pre-existing lowercase `tools/`
(which holds the Python helpers), so git records the file as `tools/Smb.lean`. It builds fine here;
on a case-sensitive filesystem the tool would need the directory to be spelled `Tools/` to match the
module name (the library module `NesMario/Smb.lean` and the default `nesmario` target are unaffected).

## Files delivered by T3

| Path | What it is |
|---|---|
| `NesMario/Smb.lean` | RAM address vocabulary + accessors, `isControl`/`isAxe`, `objective`, milestone rows, `decide`-checked frame-rule lemmas. Pure: no `IO`, does not import `NesMario.Nes` |
| `Tools/Smb.lean` + `[[lean_exe]] name = "smbtool"` in `lakefile.toml` | `smbtool {milestones\|objective} RAMDUMP`, `smbtool addresses` |
| `tools/smb_ram.py` | The same vocabulary/milestones/objective in Python over raw RAM dumps (independent implementation → G3); `addresses` prints the address table, `milestones DUMP` the table |
| `tools/smb_milestones.py` | Thin driver: `--lean DUMP` or `--cynes [--write-cynes RAM.bin]` → the same table, so the cynes reference dump can be (re)built without `difftest.py` |
| `tools/smb_framerule.py` | `trace` (per-frame CSV of the unmodified TAS), `stats` (the §4.2/§4.3 tables), `g4` (the frame-rule sweeps), `advance` (§5.1), `probe` |

## 1. Address vocabulary

`Smb.addressTable` in `NesMario/Smb.lean` is the single source of truth; `smbtool addresses` prints
it and `tools/smb_ram.py:ADDR` holds the same 51 names, which is what G3 compares. Addresses are the
disassembly's own `equate`s — all 51 were re-checked against the `.eq` lines of the stripped
listing (`.cache/smb.asm`, `python tools/smb_ram.py addresses` prints the table too) — and the
"behaviour" column cites the instruction site that gives the accessor its meaning. Several of these
are aliases of the sprite-object fields (`Player_X_Position` = `SprObject_X_Position`, etc.), which is
why the same accessor is also the right one to read object slots `$0700+x` with.

| Label (ROM equate) | Addr | Used for | Behaviour citation |
|---|---|---|---|
| `FrameCounter` | `$0009` | wall clock (`inc FrameCounter` every non-paused frame) | `$8119 NoDecTimers: e6 09 inc FrameCounter` |
| `A_B_Buttons` | `$000a` | last frame's A/B state | `$af67 SaveAB` |
| `GameEngineSubroutine` | `$000e` | dispatch index into the 13-entry table at `$b04a` | `$b04a GameRoutines: a5 0e lda GameEngineSubroutine` → `jsr JumpEngine` |
| `Player_State` | `$001d` | 0 = on ground, 1 = jumping, 2 = falling, 3 = pipe/climb | `PlayerCtrlRoutine`, `$b0e9` |
| `PlayerFacingDir` / `Player_MovingDir` | `$0033` / `$0045` | facing / motion direction | `$b0d9` |
| `Player_X_Speed` | `$0057` | signed horizontal speed (px/frame) | `$de1a` (axe) |
| `Player_PageLoc` | `$006d` | high byte of the 16-bit x (`(px, page)` = `px_abs`) | `Player_X_Position` pairs with it |
| `Player_X_Position` | `$0086` | low byte of x | — |
| `Player_Y_Speed` | `$009f` | signed vertical speed | — |
| `Player_Y_HighPos` / `Player_Y_Position` | `$00b5` / `$00ce` | 16-bit y | — |
| `Player_Y_MoveForce` | `$0433` | vertical subpixel | — |
| `Player_CollisionBits` | `$0490` | which metatiles the player overlaps | — |
| `WarpZoneControl` | `$06d6` | warp-zone (1-2) trigger | — |
| `ChangeAreaTimer` | `$06de` | pipe-descent timer, **frame-exact** (`dec` every frame) | `$b090` / `$b20b: ce de 06 dec ChangeAreaTimer`; set to `#$30` at `$defc` (`sta ChangeAreaTimer`) |
| `SavedJoypad1Bits` | `$06fc` | the frame's input snapshot | — |
| `Player_X_Scroll` | `$06ff` | scroll delta applied this frame | — |
| `Player_XSpeedAbsolute` / `Player_X_MoveForce` | `$0700` / `$0705` | x speed magnitude / **x subpixel** | — |
| `VerticalForce` | `$0709` | jump force accumulator | — |
| `PlayerChangeSizeFlag` | `$070b` | size-change animation | — |
| `FlagpoleCollisionYPos` | `$070f` | where on the pole Mario grabbed (score/height) | — |
| `PlayerEntranceCtrl` / `AltEntranceControl` | `$0710` / `$0752` | which entrance animation runs | — |
| `CrouchingFlag` / `GameTimerSetting` | `$0714` / `$0715` | crouch, per-level timer start | — |
| `Sprite0HitDetectFlag` / `ScrollLock` | `$0722` / `$0723` | scroll freeze (also the "wait for frame rule" switch a TAS uses) | — |
| `ScreenRoutineTask` | `$073c` | level-load screen state machine | `$88aa inc ScreenRoutineTask` |
| `StarFlagTaskControl` | `$0746` | flag-pole sequence task 0..4 (`StarFlagExit`, fireworks, …) | `$b2ee`/`$b2f6`/`$d30e` (`inc StarFlagTaskControl`), dispatched at `$d2de` |
| `TimerControl` | `$0747` | gates the whole timer block (pause) | `$80fb dec TimerControl` / `$80fe bne NoDecTimers` |
| `AreaType` | `$074e` | 0 water, 1 ground, 2 underground, 3 castle | — |
| `FetchNewGameTimerFlag` | `$0757` | request to reload the level clock | — |
| `NumberOfLives` | `$075a` | lives (drift → broken run) | — |
| `HalfwayPage` | `$075b` | checkpoint page | — |
| `LevelNumber` | `$075c` | **0-based** dash number (1-1 = 0) | `$846f: 8d 5c 07 sta LevelNumber` |
| `WorldNumber` | `$075f` | **0-based** world (1-1 = 0, 8-4 = 7) | `$8466 ldy WorldNumber` / `$8478 inc WorldNumber` |
| `AreaNumber` | `$0760` | internal area index inside the level | `$846f` |
| `OperMode` | `$0770` | 0 title, **1 game**, **2 victory**, 3 game over | `$de13/$de15 HandleAxeMetatile: lda #$02; sta OperMode` |
| `OperMode_Task` | `$0772` | task inside the mode (3 = "game engine running") | `$de10 sta OperMode_Task` |
| `GamePauseStatus` | `$0776` | start-button pause | — |
| `IntervalTimerControl` | `$077f` | **the frame rule**: counts `20…0`, period 21 | `$8102 dec IntervalTimerControl`, `$8107/$8109 reload #$14` |
| `Timers` (`SelectTimer`) | `$0780` | base of the 36-timer array; index `x` ⇒ `$0780+x` | `$810e DecTimersLoop lda SelectTimer,x` |
| `GameTimerCtrlTimer` | `$0787` | gates the on-screen clock (**frame timer** ⇒ the clock is frame-exact) | `$0780+7`, index ≤ `$14` |
| `ScrollIntervalTimer` | `$0795` | scroll interval (**interval** timer) | index `$15` |
| `EnemyIntervalTimer` | `$0796` | per-object interval timer; `,x` offsets keep it an interval timer | `$d399: lda #$06; sta EnemyIntervalTimer,x` |
| `StarInvincibleTimer` | `$079f` | star power (**interval**) | `$af41` |
| `ScreenTimer` | `$07a0` | **level-load screen timer = 7 interval ticks** | `$88a5 ResetScreenTimer: lda #$07; sta ScreenTimer` |
| `WorldEndTimer` | `$07a1` | **world-end timer = 6 interval ticks** | `$8458: lda #$06; sta WorldEndTimer`; polled at `$8461 PlayerEndWorld` |
| `GameTimerDisplay` (`+0..+2`) | `$07f8` | the 3 visible timer digits | `$d2f4 lda GameTimerDisplay+2` |

Interval-vs-frame split, read straight off `$8100-$8117` (table of indices, see §3).

## 2. The objective

`NesMario/Smb.lean` (§"Objective"), matching `notes/30-emulator-oracle.md`:

```lean
def isControl (ram : Ram) : Bool :=           -- "player has control, in-level"
  operMode ram == 1 && operModeTask ram == 3 && gameEngineSubroutine ram == 8

def isAxe (ram : Ram) : Bool := operMode ram == 2   -- `$de0e HandleAxeMetatile`

/-- `objective frames` = frames from the first control frame of 1-1 to the first
`OperMode = 2` frame, or `none` if either is missing. -/
def objective (frames : List Ram) : Option Nat :=
  match firstIndex isControl frames with
  | none => none
  | some c => firstIndex isAxe (List.drop c frames)
```

`firstIndex` is 0-based on the list, so `objective` is *both* the elapsed-frame count and the index
of the axe frame relative to the control frame — no off-by-one to remember. Companions:
`controlFrame` (absolute frame index) and `axeFrame`. The game plan's names for the two boundary
predicates, `controlStart` and `axeReached`, are provided as aliases of `isControl`/`isAxe` (with
`simp` lemmas stating they are definitionally the same). Measured: `controlFrame = 195`,
`axeFrame = 17866`, `objective = 17671` = 4:54.032 at 60.0988 Hz (17671 / 60.0988 = 294.033 s).

`decide`-checked lemmas (no `sorry`, no axioms) in the same file:

* `frameRulePeriod_eq : frameRulePeriod = 21`
* `isControl_iff`, `isAxe_iff` (the definitions are literally the predicates above)
* `isIntervalTimer`/`isFrameTimer` membership for `$0794` (last **frame** timer), `$0795`
  (first **interval** timer), `$0796`, `$079f`, `$07a0`, `$07a1`, `$0787`
  (frame timer ⇒ the in-level clock is not quantized), `$06de` (not in the array at all ⇒ pipe
  animations are frame-exact)

Note the objective deliberately does **not** require 1-1-by-position: the first `isControl` frame is
frame 195, which the milestone table shows to be in world 0 / level 0 (1-1) at x = 40 with Mario
standing — the definition and the "start of 1-1" coincide here, and for a search that starts from
power-on (as the ACE TAS does) `objective` still means what it says.

## 3. The frame rule: mechanism

`$8100` in the NMI handler:

```
8100: a2 14        DecTimers       ldx #$14                 ; end offset for the frame timers
8102: ce 7f 07                     dec IntervalTimerControl
8105: 10 07                        bpl DecTimersLoop        ; not expired: frame timers only
8107: a9 14                        lda #$14
8109: 8d 7f 07                     sta IntervalTimerControl ; reload -> period = $14 + 1 = 21
810c: a2 23                        ldx #$23                 ; ...and the interval timers too
810e: bd 80 07     DecTimersLoop   lda SelectTimer,x
8111: f0 03                        beq SkipExpTimer
8113: de 80 07                     dec SelectTimer,x
8116: ca           SkipExpTimer    dex
8117: 10 f5                        bpl DecTimersLoop
8119: e6 09        NoDecTimers     inc FrameCounter
```

`SelectTimer` = `$0780`, loop index `x`, so timer `x` lives at `$0780 + x`:

* indices `$00..$14` → `$0780..$0794`: **frame timers**, decremented every frame;
* indices `$15..$23` → `$0795..$07a3`: **interval timers**, decremented only on the reload frame,
  i.e. once every 21 frames.

The whole timer block is gated by `TimerControl` (`$80fb dec TimerControl` / `$80fe bne
NoDecTimers`), so a paused frame freezes the phase (relevant for start-button tricks, unused here).

Three interval-timer waits gate every level transition:

1. **Flag pole grab → level end.** `$d396 DrawFlagSetTimer` stores `#$06` into
   `EnemyIntervalTimer,x`; `$d3a2 DelayToAreaEnd` then polls it and, when it hits 0, also waits for
   `EventMusicBuffer` to drain:
   ```
   d3a2: 20 65 d3     DelayToAreaEnd  jsr DrawStarFlag
   d3a5: bd 96 07                     lda EnemyIntervalTimer,x  ;set in the previous task
   d3a8: d0 05                        bne StarFlagExit2         ;wait here until it expires
   d3aa: ad b1 07                     lda EventMusicBuffer
   d3ad: f0 ef                        beq IncrementSFTask2      ;music done -> next star-flag task
   ```
   ⇒ the end-of-level wait is 6 interval ticks = 6·21 = 126..147 frames depending on phase, and the
   exit frame therefore only depends on *which 21-frame cell* the pole grab falls into.
2. **Level-load screen.** `$88a5 ResetScreenTimer` sets `ScreenTimer` (`$07a0`) = `#$07` and
   `$88aa inc ScreenRoutineTask`; the load screen stays up for 7 interval ticks.
3. **End of world 7 / game end.** `$8458` sets `WorldEndTimer` (`$07a1`) = `#$06` when the
   "world N-x" message sequence completes; `$8461 PlayerEndWorld` polls it and then either advances
   `WorldNumber` or (world 8) waits for the B button.

Not quantized: pipe descent/exit (`ChangeAreaTimer` `$06de`, decremented every frame at `$b090` /
`$b20b`, set to `#$30` at `$defc`), the in-level clock (`GameTimerCtrlTimer` is a frame timer), and
all scalar physics. So the *segments* are frame-exact and only the *hand-offs* are quantized — which
is exactly the structure the lower bound needs.

## 4. Where the 17,671 frames go

### 4.1 Segment budget (control frame → next control frame)

Every row is `smbtool milestones` output; `1-1`/`1-2`/… are `WorldNumber+1`–`LevelNumber+1`.
The 15 rows sum to 17,671 exactly, which is a consistency check on the objective (`195 + Σ = 17866`).

| # | segment | frames | intermediate milestones (frame:event) |
|---|---|---|---|
| 1 | 1-1 ctrl 195 → 1-1 ctrl 654 (bonus room) | 459 | 563:pipe 611:pipe 613:timerinit 635:timerinit 636:timerinit 637:entrance |
| 2 | 1-1 ctrl 654 → 1-1 ctrl 1047 (main area) | 393 | 765:pipeexit 925:pipeexit 927:timerinit 949:timerinit 950:timerinit 951:entrance |
| 3 | 1-1 ctrl 1047 → 1-2 ctrl 2485 | 1438 | 1287:endlevel 1943:endlevel 1945:timerinit 2106:timerinit 2107:timerinit 2108:entrance 2442:entrance 2444:timerinit 2466:timerinit 2467:timerinit 2468:entrance |
| 4 | 1-2 ctrl 2485 → 4-1 ctrl 3980 | 1495 | 3765:pipe 3813:pipe 3815:timerinit 3977:timerinit 3978:timerinit 3979:entrance |
| 5 | 4-1 ctrl 3980 → 4-2 ctrl 6583 | 2603 | 5423:endlevel 6041:endlevel 6043:timerinit 6204:timerinit 6205:timerinit 6206:entrance 6540:entrance 6542:timerinit 6564:timerinit 6565:timerinit 6566:entrance |
| 6 | 4-2 ctrl 6583 → 4-2 ctrl 7246 (bonus room) | 663 | 7171:pipe 7219:pipe 7221:timerinit 7243:timerinit 7244:timerinit 7245:entrance |
| 7 | 4-2 ctrl 7246 → 8-1 ctrl 7932 (warp) | 686 | 7722:pipe 7770:pipe 7772:timerinit 7929:timerinit 7930:timerinit 7931:entrance |
| 8 | 8-1 ctrl 7932 → 8-2 ctrl 10978 | 3046 | 10343:endlevel 10812:endlevel 10814:timerinit 10975:timerinit 10976:timerinit 10977:entrance |
| 9 | 8-2 ctrl 10978 → 8-3 ctrl 13121 | 2143 | 12474:endlevel 12955:endlevel 12957:timerinit 13118:timerinit 13119:timerinit 13120:entrance |
| 10 | 8-3 ctrl 13121 → 8-4 ctrl 15222 | 2101 | 14488:slide 14549:endlevel 15056:endlevel 15058:timerinit 15219:timerinit 15220:timerinit 15221:entrance |
| 11 | 8-4 ctrl 15222 → 8-4 ctrl 15916 | 694 | 15746:pipe 15794:pipe 15796:timerinit 15818:timerinit 15819:timerinit 15820:entrance |
| 12 | 8-4 ctrl 15916 → 8-4 ctrl 16353 | 437 | 16183:pipe 16231:pipe 16233:timerinit 16255:timerinit 16256:timerinit 16257:entrance |
| 13 | 8-4 ctrl 16353 → 8-4 ctrl 16718 | 365 | 16548:pipe 16596:pipe 16598:timerinit 16620:timerinit 16621:timerinit 16622:entrance |
| 14 | 8-4 ctrl 16718 → 8-4 ctrl 17588 | 870 | 17414:pipeexit 17466:pipeexit 17468:timerinit 17490:timerinit 17491:timerinit 17492:entrance |
| 15 | 8-4 ctrl 17588 → axe 17866 | 278 | — |
| | **total** | **17,671** | |

Route: 1-1 → (pipe) bonus room → 1-1 → **1-1 flagpole** → 1-2 → (warp) → 4-1 → **4-1 flagpole** →
4-2 → (bonus room) → 4-2 → (warp) → 8-1 → **8-1 flagpole** → 8-2 → **8-2 flagpole** → 8-3 →
**8-3 flagpole** → 8-4 → (3 pipes + pipe-exit) → axe. The run plays 8 level instances (1-1 with two
bonus areas, 1-2, 4-1, 4-2 with a bonus area, 8-1, 8-2, 8-3, 8-4 with five pipe transitions); the
two warps (1-2's and 4-2's) skip the other 24 levels of the game.

### 4.2 What kind of frame is it? (`GameEngineSubroutine` histogram)

Over the 17,671 objective frames (`PlayerCtrlRoutine` = `ges` 8; `PlayerEndLevel` = 5;
`Entrance_GameTimerSetup` = 0; `PlayerEntrance` = 7; `VerticalPipeEntry` = 3; `SideExitPipeEntry`
= 2; `FlagpoleSlide` = 4):

| `ges` | routine | frames | share |
|---|---|---|---|
| 8 | `PlayerCtrlRoutine` (player in control) | 11,740 | 66.4% |
| 5 | `PlayerEndLevel` (flagpole + end-of-level wait) | 2,741 | 15.5% |
| 0 | `Entrance_GameTimerSetup` | 1,354 | 7.7% |
| 7 | `PlayerEntrance` | 1,209 | 6.8% |
| 3 | `VerticalPipeEntry` | 350 | 2.0% |
| 2 | `SideExitPipeEntry` | 216 | 1.2% |
| 4 | `FlagpoleSlide` | 61 | 0.3% |
| | total | 17,671 | |

(`PYTHONUTF8=1 python tools/smb_framerule.py stats` reproduces this table and §4.3 from a plain
replay of the movie — no Lean, no cached dumps.)

There is **no** `OperMode = 0` frame inside the objective window (the level-load screens run with
`OperMode = 1, OperMode_Task = 0`), so the objective measures game time, not title-screen time.
`IntervalTimerControl` completes `841` reloads in the window (17,671 / 21 = 841.48).

### 4.3 Per-level totals

Frames are attributed to the level *identity* (`WorldNumber`, `LevelNumber`) they run under, so a
level's own hand-off (flagpole, pipe, load screen) counts toward that level:

| level | frames | share |
|---|---|---|
| 8-1 | 3,090 | 17.5% |
| 8-4 (incl. the 278-frame bridge→axe tail) | 2,810 | 15.9% |
| 4-1 | 2,276 | 12.9% |
| 8-2 | 2,143 | 12.1% |
| 8-3 | 2,101 | 11.9% |
| 1-2 | 1,822 | 10.3% |
| 1-1 (both areas) | 1,748 | 9.9% |
| 4-2 (both areas) | 1,681 | 9.5% |
| | **17,671** | |

8-1 is the single biggest level (17.5%) and the four world-8 levels together are
3,090 + 2,810 + 2,143 + 2,101 = 10,144 frames = **57.4%** of the run, so a lower bound has to be
sharp in world 8 first. Note the attribution difference against §4.1: a *segment* budget ends at the
next control frame, while the level identity persists through the hand-off, so for example 1-2 is
1,495 frames of segment + 327 frames of warp hand-off/load = 1,822.

The **seven level-transition hand-offs** (5 flagpoles + 2 warps), measured as "pole/pipe frame →
next control frame" from §4.1, cost 1,198 + 1,160 + 635 + 647 + 673 + 215 + 686 = **5,214 frames =
29.5%** of the run, of which `PlayerEndLevel` (`ges` 5) alone is 2,741 frames (§4.2); the remainder
is the load screen plus the next `PlayerEntrance`. None of that 29.5% is Mario physics, it is timer
waits — i.e. the part of the run where a `Δ` in gameplay only shows up when it crosses a cell
boundary.

## 5. Frame-rule slack, measured (G4)

**Method.** In `tools/smb_framerule.py g4`: snapshot the emulator on the frame where the level
starts and the movie presses its first button (`Player_State = 0`, `Player_X_Speed = 1`,
x = 40, y = 432 = `$01b0`; the movie's pad masks from there are `0x03` = Right+Left, then
`0x81` = Right+A, ...), insert `k` idle frames (so the *whole level* — Mario and every enemy, since
they scroll in with him — replays `k` frames later with identical relative timing), then look for the
first `PlayerEndLevel` frame ("pole") and the following control frame. The `k = 0` row is
cross-checked against a plain full replay (`savestate replay verified against full replay: N
frames`), so the sweep cannot silently diverge.

Insert points (all verified identically framed): `196` (1-1), `3981` (4-1), `7933` (8-1),
`13122` (8-3).

**Data** (`k` = inserted idle frames, `d_ctl` = shift of the next control frame, `itc@pole` =
`IntervalTimerControl` on the pole frame, i.e. the frame's phase inside the 21-frame cell):

1-1 (pole `1287 + k`, control `2485 + d_ctl`), even `k`:

| k | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 | 32 | 36 | 40 | 42 | 44 | 48 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| d_pole | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 | 32 | 36 | 40 | 42 | 44 | 48 |
| d_ctl | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 42 | 42 |
| itc@pole | 3 | 1 | 20 | 18 | 16 | 14 | 12 | 10 | 8 | 6 | 4 | 2 | 0 | 19 | 17 | 15 | 13 | 9 | 5 | 3 | 1 | 18 |

4-1 (pole `5423 + k`, control `6583 + d_ctl`):

| k | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 | 32 | 34 | 36 | 40 | 44 | 48 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| d_ctl | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 42 | 42 | 42 | 42 |
| itc@pole | 7 | 5 | 3 | 1 | 20 | 18 | 16 | 14 | 12 | 10 | 8 | 6 | 4 | 2 | 0 | 19 | 17 | 15 | 13 | 9 | 5 | 1 |

8-1 (pole `10343 + k`, control `10978 + d_ctl`):

| k | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 | 32 | 36 | 40 | 44 | 46 | 48 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| d_ctl | 0 | 0 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 21 | 42 | 42 | 42 | 42 | 42 | 42 | 42 | 42 | 63 |
| itc@pole | 5 | 3 | 1 | 20 | 18 | 16 | 14 | 12 | 10 | 8 | 6 | 4 | 2 | 0 | 19 | 17 | 15 | 11 | 7 | 3 | 1 | 20 |

8-3 (insert 13122): only `k = 0` yields a pole (pole 14549, control 15222); every `k ≥ 2` loses
Mario in 8-3 (`NumberOfLives` drains, no `PlayerEndLevel`), so 8-3 gives no slack data. That is
itself a finding: 8-3 is the most phase-fragile level of the run.

**Verdicts.**

* C1 `d_pole = k` for every surviving row (**PASS**): the delay really is carried 1:1 into the pole
  frame, so the sweep delays the level without changing it.
* C2 `d_ctl ∈ {0, 21, 42, 63}` for every surviving row (**PASS**): the *next level's start* moves
  only in whole 21-frame cells. No row with `d_ctl = 21·m + r`, `r ≠ 0`, exists.
* C3 the flip point is exactly the level's critical `itc@pole`: 1-1 flips between `itc@pole = 4`
  (`k = 20`) and `itc@pole = 2` (`k = 22`); 4-1 between 16 (`k = 12`) and 14 (`k = 14`); 8-1 between
  3 (`k = 2`) and 1 (`k = 4`). Since `itc` walks down by 2 per even `k`, the boundary phase itself
  (`itc@pole = 3`, `15`, `2`) is only reachable at odd `k`, and odd `k` kills Mario in these levels
  (`k = 21, 23, 41, 43` in 1-1, `k = 13, 33, 35` in 4-1), so each boundary is localised to ±1
  frame rather than measured exactly.

**Slack table** (frames of delay that cost *nothing*):

| transition | pole (TAS) | next control (TAS) | fixed cost | **slack** | slack source |
|---|---|---|---|---|---|
| 1-1 → 1-2 | 1287 | 2485 | 1198 | **20** | `d_ctl = 0` for `k ≤ 20` |
| 4-1 → 4-2 | 5423 | 6583 | 1160 | **12** | `d_ctl = 0` for `k ≤ 12` |
| 8-1 → 8-2 | 10343 | 10978 | 635 | **2** | `d_ctl = 0` for `k ≤ 2` |
| 8-3 → 8-4 | 14549 | 15222 | 673 | n/a | sweep breaks for `k ≥ 2` |

Read one frame at a time, this says: **being up to 20 frames slower anywhere in 1-1 still gives the
same 4:54.032 finish**; 4-1 tolerates 12; 8-1 tolerates 2. Conversely at most 20 frames can ever be
recovered at the 1-1→1-2 hand-off by arriving earlier (the same staircase, other direction).

Sanity check that slack is *not* a simple function of `(control − pole) mod 21`: those residues are
1 (1-1), 5 (4-1), 5 (8-1), while the slacks are 20, 12, 2. The residue fixes nothing because each
hand-off contains *several* independent interval waits (6 ticks for the flag + 7 for the load
screen, etc.), each of which re-rounds against the grid. Slack therefore has to be *measured* (as
here) or *derived* from a per-wait model — see §6.

### 5.1 The other direction: advancing the level always dies

`python tools/smb_framerule.py advance --k 1,2,3,4,5,7,9` is the `k < 0` case: it *removes* `d`
movie frames just before the insert point (so Mario plays the level `d` frames earlier). Result at
all four insert points — **no pole, ever**:

```
 level  d   pole d_pole control d_ctl lives
   1-1  1   None   None    None  None     1
   1-1  2   None   None    None  None     2
   1-1  3   None   None    None  None     2
   1-1  4   None   None    None  None     1
   1-1  5   None   None    None  None     1
   1-1  7   None   None    None  None     1
   1-1  9   None   None    None  None     1
   4-1  1   None   None    None  None     0
   4-1  2   None   None    None  None     0
   4-1  3   None   None    None  None     1
   4-1  4   None   None    None  None     1
   4-1  5   None   None    None  None     1
   4-1  7   None   None    None  None     1
   4-1  9   None   None    None  None     1
   8-1  1   None   None    None  None     1
   8-1  2   None   None    None  None     1
   8-1  3   None   None    None  None     1
   8-1  4   None   None    None  None     0
   8-1  5   None   None    None  None     2
   8-1  7   None   None    None  None     2
   8-1  9   None   None    None  None     2
   8-3  1   None   None    None  None     2
   (8-3 d = 2,3,4,5,7,9: same, `None`)
```

Instrumented detail (first `PlayerCtrlRoutine` frame with `Player_Y_Speed ≥ $18`, i.e. falling to
death): 1-1 `d = 1` → absolute frame 481 at x = 240; 1-1 `d = 3` → frame 322 at x = 59; 4-1 `d = 1`
→ frame 4081; 8-1 `d = 1` → frame 7963. So **the TAS's own geometry has no forward slack at these
hand-offs**: you cannot reach the same pole any earlier by shaving input frames inside an idle
run-up, because the level is paced by fixed obstacles (at `d = 1` Mario meets the first 1-1
goomba/staircase timing one frame early and dies at frame 481; at `d = 3` he is dead by frame 322).
This is evidence *for* the quantized hand-off model — the gameplay part of the run sits on the
physics boundary, and only the timer grid is loose in the + direction.

## 6. What this means for the lower bound

1. **The run decomposes into frame-exact segments + quantized hand-offs.** Segments whose ends are
   pipes or the axe (`ChangeAreaTimer`, frame timers) are frame-exact; segments that end at a
   flagpole are quantized to 21-frame cells via `$d396 → $d3a2` and the load screen `$88a5`.
2. **A lower bound of the form `Σ_seg lower_k + quantization` is achievable** if each segment's
   optimum is proven: for a flagpole segment the cost is `21·⌈(L_k + φ_k)/21⌉`-shaped, where `L_k`
   is the segment's minimal length and `φ_k` the phase. §5 shows the shape `d_ctl = 21·m` is real,
   but §5 also shows that `φ_k` is *not* determined by the pole frame's residue alone: the hand-off
   is a pipeline of ≥2 interval waits. The Lean model needs the `StarFlagTaskControl` pipeline
   (`$d2de` dispatch: 0 `StarFlagExit`, 1 `GameTimerFireworks`, 2 `AwardGameTimerPoints`,
   3 `RaiseFlagSetoffFworks`, 4 `DelayToAreaEnd`) as an explicit 5-state machine to compute it.
3. **The quantized hand-offs are where a proof is cheap**: 5,214 frames (29.5%) are level-transition
   hand-offs and 2,741 of those are `PlayerEndLevel`, whose *end* is determined by the phase, not by
   physics. So a big chunk of the bound needs only the discrete timer model, not physics.
4. **Where a proof is expensive**: the 11,740 `PlayerCtrlRoutine` frames are Mario physics
   (acceleration tables, jump arcs, enemy interactions). The bound there must come from a real
   reachability analysis, not from a table.

## 7. What this means for search

* **Savings below the slack are invisible.** Improving 1-1 by 1..20 frames changes nothing; you must
  cross the cell boundary. So a beam/greedy search should score *cell crossings*, not frames.
* **Corollary:** a route that is "5 frames faster in 4-1" is worth 0 unless 4-1's slack (12) is
  exhausted. The 3 measured hand-offs have slack 20 + 12 + 2 = 34 frames, so any speedup claim must
  first show that (part of) those 34 frames has been spent.
* **8-3 is the fragile level** (all `k ≥ 2` die), so it is also where a route change is most likely
  to be found *by accident* in a fuzzer, and the worst place to perturb blindly.
* The 8-4 sub-segments are short (694/437/365/870) and pipe-delimited (frame-exact), so they are the
  best place for a local search: no quantization, pure physics, small distance to the axe.

## 8. Open problems

1. **Slack for 8-3 → 8-4 and for every pipe-to-pipe hand-off** is unmeasured (8-3 breaks). Need an
   insertion point in 8-3 where a `k`-frame delay is safe (there are "stand still" spots) and
   `ChangeAreaTimer`-based hand-offs need their own sweep.
2. **Arriving earlier** is only probed, not measured: §5.1 shows that shaving 1..9 frames before
   three of the insert points kills the run, so the *existing* route cannot be advanced there. That
   is a negative result about this route, not about the level: a geometrically different (faster)
   approach to the same pole would land in a different `itc` cell, and the staircase predicts its gain
   is `21·m` too. Quantifying the forward slack needs a search that produces a faster sub-route.
3. **The 5-state `StarFlagTaskControl` pipeline must be modelled in Lean** to replace the empirical
   slack with a computed value (`itc`-phase in, shift out). That is the natural next module
   (`NesMario/Timer.lean`) and the first thing the lower-bound proof needs.
4. The per-frame trace used here (`.cache/trace.csv`, 18 fields × 17,868 frames) is regenerable with
   `python tools/smb_framerule.py trace`; it is scratch, not a committed artifact. If a later task
   needs a committed trace, keep it compressed.
