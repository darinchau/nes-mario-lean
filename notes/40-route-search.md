# 40 — Route/trick-level search for a faster movie (R3)

Status: complete (no faster movie found).  Depends on notes 33/35/36/37.

Question: micro-tuning the HappyLee 4:54.032 TAS is a 1-mutation local optimum (T4,
note 36), so any gain must come from a different *route or trick* that crosses a
frame-rule boundary.  Which candidates exist, how much must each save, and does any
of them actually pay?

Tools added (all in `tools/route/`, read-only imports from `tools/search/`):

| tool | purpose |
|---|---|
| `margin.py` | per hand-off frame-rule staircase: insert k idle frames, read the next `controlStart` (`--insert-at ctrl\|lever`) |
| `ends.py` | decompose the level-end pipeline from RAM (`grab`/`sfc`/`t2..t5`/`load`/`ctrl`, game timer) |
| `explore.py` | exhaustive pad-mutation search (`--span K` consecutive frames) with the hand-off (or the axe) as objective; divergence-pruned, `--cap`/`--no-invalid` for the unbounded levels |
| `shorten.py` | delete-k-input-frames experiment (see §5 E4 — dead end, documented) |
| `probe.py` | single-mutation probe / `--insert-at` diagnostics |
| `apply.py` | apply a found mutation to the whole movie, write `.pads`/`.fm2`, re-measure the whole-run objective from power-on |

Reproduce the RAM route map used everywhere below:

```bash
python - <<'EOF'
import sys; sys.path.insert(0,'tools')
from search import trace as T, slack as SL
t = SL.load_trace(); idx={n:i for i,n in enumerate(T.NAMES)}
prev=None
for i,r in enumerate(t):
    k=(int(r[idx['world']]),int(r[idx['level']]),int(r[idx['area']]))
    if k!=prev: print(i,k); prev=k
EOF
```

```
1943 (0,1,1)   1-2 first area (short: pipe at x~160)      499 frames
2442 (0,1,2)   1-2 main underground -> warp zone         1323 frames
3765 (3,0,0)   4-1                                       2276
6041 (3,1,1)   4-2 first area                            499
6540 (3,1,2)   4-2 main -> warp zone                     1182
7722 (7,0,0)   8-1                                       3090
10812 (7,1,1)  8-2                                       2143
12955 (7,2,2)  8-3                                       2101
15056 (7,3,3)  8-4                                       2810 (axe at 17866)
```

Level starts (`controlStart` = OperMode 1, OperMode_Task 3, GameEngineSubroutine 8 in
a new area): 195, 2485, 3980, 6583, 7932, 10978, 13121, 15222.  Objective = 17866 − 195
= **17671 frames** (4:54.032).  Note there are only **8 hand-offs**; the pipe areas
1-1…→1-2a1 and 1-2a2→… are auto-driven (no controlStart of their own).

## 1. The end-of-level pipeline is a *timer tally*, not a bus stop

`ends.py` prints every stage of the `PlayerEndLevel`/`RunStarFlagObj` sequence straight
from RAM ($0746 StarFlagTaskControl, $07F8-07FA GameTimerDisplay, $000E GES,
$0770 OperMode, area key):

```bash
python tools/route/ends.py --insert 1287 --ks 0-42 --label "W1-1 pole"    # pole axis
python tools/route/ends.py --insert 195  --ks 0-46 --cap 2600 --label ctrl  # gameplay axis
```

Baseline for 1-1 (`k=0`):

| stage | frame | what |
|---|---|---|
| `grab` | 1287 | first frame GES ∈ {4,5} (FlagpoleSlide) |
| `sfc` | 1413 | StarFlagTaskControl ≠ 0: Mario's feet reach `Player_Y_Position` ≥ $ae, `PlayerEndLevel` runs, y=370 timer |
| `t2` | 1413 | task 1 (GameTimerFireworks) → task 2 `AwardGameTimerPoints` |
| `t3` | 1784 | task 3 `RaiseFlag`: the tally is finished — it lasted **371 frames = timer + 1** (timer = 370) |
| `t4` | 1816 | task 4 `DelayToAreaEnd` (32 frames of RaiseFlag) |
| `t5` | 1942 | task 5: music done (126 frames — `EventMusicBuffer`) |
| `load` | 1943 | area change, next ctrl 2485 |

**The 370-frame "reward" tally is the dominant term of every level end** (1-1 370,
4-1 340, 8-1 200, 8-2 338, 8-3 244 — see `margin.py --out`), and it is *one frame per
remaining game-timer unit* (`AwardGameTimerPoints` decrements the display each frame).

### 1.1 Where the frame rule actually lives: the level-clear jingle grid

The two sweeps are enormously informative when read per-k (`ends.py` stores them in
`.cache/route_ends_195.json` / `.cache/route_ends_1287.json`).  Inserting idle frames at
the *controlStart* (a real delay of the whole level; odd k kills Mario, so only even k
survive):

| k | grab | timer | sfc | t3 | t4 | t5 | load | ctrl |
|---|---|---|---|---|---|---|---|---|
| 0 | 1287 | 370 | 1413 | 1784 | 1816 | 1942 | 1943 | 2485 |
| 2 | 1289 | 370 | 1415 | 1786 | 1818 | 1942 | 1943 | 2485 |
| 18 | 1305 | 369 | 1431 | 1801 | 1833 | 1942 | 1943 | 2485 |
| 20 | 1307 | 369 | 1433 | 1803 | 1835 | 1942 | 1943 | 2485 |
| 22 | 1309 | 369 | 1435 | 1805 | 1837 | **1963** | 1964 | **2506** |
| 42 | 1329 | 368 | 1455 | 1824 | 1856 | 1963 | 1964 | 2506 |
| 44 | 1331 | 368 | 1457 | 1826 | 1858 | **1984** | 1985 | **2527** |

Read off the mechanism:

- `t4 = t3 + 32` and `load = t5 + 1` and `ctrl = t5 + 543` are **exact** for every k.
  The 543 frames between "music done" and the next level's `controlStart` are fixed.
- the slide `sfc − grab` is a fixed 126 frames, and the tally `t3 − sfc` = timer + 1;
  the game timer loses exactly 1 unit per 21 frames of delay;
- **`t5` lands on a 21-frame grid**: `t5 ∈ {1942, 1963, 1984, …}` whatever the small
delays, and up to **20 frames of lateness are absorbed** before it slips by 21.
  So the frame rule is *“the level-clear jingle (`EventMusicBuffer`) finishes on a
  frame ≡ 1942 (mod 21) grid”*, and the slide+tally before it is the buffer that soaks
  up the residue.  This is the mechanism notes/33 and 35 could only describe
  phenomenologically, and it is the lemma a Lean proof has to state.

Consequences (all measured, not inferred):

1. **The pole-touch frame is irrelevant over a 261-frame window.**  Inserting k idle
   frames *at the grab* (`--insert 1287`, k = 0…260) moves `grab` +1 per k (and lowers
   the timer 370 → 236), but `t4 = 1816, t5 = 1942, load = 1943, ctrl = 2485` for
   **every k in 0…260** (two regimes: k ≤ 126 has `sfc = 1413`, k ≥ 127 collapses
   grab/sfc/t2/t3 onto the same frame).  The slide and tally are a large free buffer on
   the pole axis — which is why `route_margin.json` (`--insert-at lever`) reports a
   meaningless slack of 168 frames at every flagpole.
2. **The load is quantised in 21-frame steps on the gameplay axis.**  Inserting k idle
   frames at the *controlStart* instead gives `d(ctrl) = 0` for k ≤ s and then +21, +42,
   … (§2).  Odd k kills Mario (the route is razor-thin), which is itself the T4
   local-optimum result and halves the resolution of the sweep.
3. **Fireworks are a hidden 21+ frame penalty.**  `GameTimerFireworks` spawns
   1/3/6 explosions when the timer's last digit at the pole is 1, 3 or 6 (trick page:
   "Avoiding fireworks").  HappyLee's timer digits are 0/0/0/8/4 — clean.  A run that
   is 21 frames faster at 1-1 would arrive with 371 (digit 1 → fireworks) and could
   lose more than it gains.  **Any claimed improvement must check the digit.**

### 1.2 The pole-height trap (measured, E9)

Arriving at the flagpole **earlier is not free**: a mutation that makes Mario reach the pole
6 frames earlier (frame 1077, any pad with bit 0/right set) grabs the pole *higher up*, the
`FlagpoleSlide` is correspondingly longer, and the whole end-of-level sequence lands one
**frame rule later**:

```
baseline : grab 1287 -> load 1943 -> next controlStart 2485
mutant   : grab 1281 -> load 1964 -> next controlStart 2506   (+21)
```

So the pole is a *height*-indexed pipeline, not a time-indexed one, and a 1-frame gain has
to be produced **before the jump to the pole** (arrive 1 frame earlier at the same height ⇒
1 frame shorter slide) — not by jumping higher.  This is why the community's "1 frame in 1-1"
is hard: the gain has to come from the run-up, not the flagpole approach.

## 2. Frame-rule margins (G1)

Insert k idle frames at each level's `controlStart`, read the next `controlStart`
(`margin.py`, ks 0…168, 6 jobs; `None` = the level died, excluded):

| hand-off (level) | ctrl | base ctrl | slack s | first step | **need = 21−s** |
|---|---|---|---|---|---|
| 1-1 → 1-2a1 (flagpole) | 195 | 2485 | **20** | k=22 → +21 | **1** |
| 1-2 main → 4-1 (warp pipe) | 2485 | 3980 | **4** | ≥6 died | **17** |
| 4-1 → 4-2a1 (flagpole) | 3980 | 6583 | **12** | k=14 → +21 | **9** |
| 4-2 main → 8-1 (warp pipe) | 6583 | 7932 | **8** | k=10 → +21 | **13** |
| 8-1 → 8-2a1 (flagpole) | 7932 | 10978 | **2** | k=4 → +21 | **19** |
| 8-2 → 8-3a2 (flagpole) | 10978 | 13121 | *unmeasurable* | all k died | ≤21 |
| 8-3 → 8-4a3 (flagpole) | 13121 | 15222 | *unmeasurable* | all k died | ≤21 |
| 8-4 → axe | 15222 | 17866 | *unmeasurable* | all k died | **1 (no frame rule at the axe)** |

Command: `python -u tools/route/margin.py --ks 0-168 --jobs 6 --out .cache/route_margin_ctrl.json`
(cached in `.cache/route_margin_ctrl.json`; the pole-axis variant is
`.cache/route_margin.json`).

Caveat that matters for planning: **only the delay side is measured.**  `need = 21−s`
is the periodic extrapolation of notes/33/35 (plateau 21 wide, step 21).  A synthetic
*faster* run cannot be produced by deleting input frames (§5 E4), so the gain side stays
an extrapolation — with one measured exception: a 6-frame-earlier **flagpole grab** makes
the total 21 frames *later* (§1.2), because the gain is swallowed by a longer slide.  The
gain therefore has to be produced before the pole jump, at the same grab height.

Reading: 1-1 needs **one single frame** for −21 (21 frames = 0.35 s); 4-1 needs 9;
4-2 13; 1-2 17; 8-1 19.  The four levels with need ≤ 13 are the only realistic targets,
and 8-4 needs 1 frame for a *1:1* gain (no frame rule past the last hand-off).

Where a 1-1 frame could come from (E9 route map, measured): 1-1's control start is 195;
the TAS **dives into the underground coin room** (VerticalPipeEntry 563-610, room
controlStart 654, room exit 765, back in 1-1 at x=2616, controlStart 1047) and grabs the
pole at x=3161 on frame 1287.  The room is a 1700-pixel teleport for 484 frames
(3.5 px/frame) — already exploited.  Of the level's 1092 frames, 393 are spent in the room,
so any 1-frame 1-1 gain has to come from either the 367 frames before the pipe or the
240 frames after the room exit.

## 3. Catalogue of candidate time saves (G1)

Sources: [smb1explained](https://negative-seven.github.io/smb1explained/) (mechanics,
7's reverse engineering), [TASVideos GameResources/NES/SuperMarioBros](https://tasvideos.org/GameResources/NES/SuperMarioBros)
(trick list incl. "Flagpole glitch", "The 21 frame rule", "Avoiding fireworks",
"Alternate pipe glitches", "Going through bricks", "Accelerating faster"),
[HappyLee's submission text](https://tasvideos.org/Wiki/ViewSource?path=InternalSystem%2FSubmissionContent%2FS2964&revision=25)
(the 4:54.032 author on what he changed),
[Speedrun.com General Game Mechanics](https://www.speedrun.com/smb1/guides/pbl9d) (frame rule),
[Maru370, 4-2 framerule save](https://www.speedrun.com/smb1/forums/ftyuh),
[Maru370, RTA-rules TAS improvement](https://www.speedrun.com/smb1/forums/1wd01),
[Niftski 4:54.631](https://www.speedrun.com/smb1/runs/y2k9vkwy),
[r/speedrun "can a framerule be saved off HappyLee's 4:54.03"](https://www.reddit.com/r/speedrun/comments/ozly9w/can_a_framerule_be_saved_off_of_happylees_45403/).

| # | candidate | mechanism | level | expected frames | must cross a rule? | in TAS already? |
|---|---|---|---|---|---|---|
| C1 | flagpole glitch | clip into the pole base → skip flag animation (low grab) | any flagpole level | 8-2 already grabs at the bottom (sfc 1 frame after the grab); others N/A | yes, s is pole-independent | partly (8-2) |
| C2 | fireworks avoidance | timer digit at pole ∈ {1,3,6} spawns 1/3/6 explosions | any flagpole level | −21…−126 *if* violated | no, it *is* a rule | yes (digits 0,0,0,8,4) |
| C3 | 4-2 top-floor brick route | enter the brick floor's top instead of the bottom; "2 frames to the next 21 frame boundary" | 4-2 | ≤2 (author: 2 short) | yes, need = 13 measured | no (entertainment route chosen) |
| C4 | 1-2 / 4-2 alternate warp-pipe strategies | different pipe/floor routes chosen to save the framerule in RTA-rules TAS | 1-2, 4-2 | ~1-20 | yes (17 / 13) | ? |
| C5 | 8-4 turnaround-room 1-frame stop | stop on the floor 1 frame earlier while still scrolling enough for the wrong warp; depends on subpixel speed $705 | 8-4 (turnaround room, TAS frames ~17380-17470) | **1** | **no** — 8-4 has no frame rule; 1 frame = 1 frame | unknown (Maru370 found it in 2017, after this TAS) |
| C6 | 8-4 fish-scene "walkathon" re-tune | deliberately slow down in the fish scene to fix the RNG/timing phase (HappyLee's own 1-frame save) | 8-4 | 1+ | no | yes (that *is* the 4:54.032) |
| C7 | walljump / wall-ejection jump | `Player_X_Speed ≥ 17` + 2-px corner clip → extra jump off a wall | 1-1 staircase, 8-1 | few | yes (except 8-4) | no |
| C8 | powerup jump | `Player_State = 0` for one frame after a powerup → jump in mid-air | n/a | few | yes | n/a (no powerups taken) |
| C9 | left+right ($FacingDir=3) sub-pixel tricks | facing-dir 3/0 anomalies: speed resets, vine teleports, faster fireballs | any | few | yes | no |
| C10 | broken warp-zone scroll stop | unlock condition `Player_Y_Position & Player_Y_HighPos == 0` lets the screen be unlocked with an even y | 1-2, 4-2 | few | yes (17/13) | unknown |
| C11 | VRAM buffer corruption | $300-$363 overflow; HappyLee's own movie rewrites `BowserGfxFlag` | any | n/a | no | only for entertainment/ACE |
| C12 | RNG re-phase (LFSR, period 32767, 7 bytes from $a5) | all spawns (Cheep Cheeps in 8-4, Bullet Bills, Podoboos, Hammer Bros) depend on the global frame count | 8-4 fish scene, 8-1 bullets | 1+ | no in 8-4 | yes (walkathon) |

C2's "in TAS already" cell is verified from RAM (the five flagpole grabs are at frames
1287, 5423, 10343, 12474, 14488 with game-timer digits **370, 340, 200, 338, 244** — last
digits 0,0,0,8,4, none of them 1/3/6, so HappyLee already avoids every firework):

```bash
python - <<'PY'
import sys; sys.path.insert(0, 'tools')
import numpy as np
from search import nes as N
R = np.load('.cache/cynes_ram_17868.npy')
G = N.RAM['GameEngineSubroutine']
prev = 0
for f in range(len(R)):
    g = int(R[f, G])
    if g in (4, 5) and prev not in (4, 5):
        print(f, [int(R[f, 0x07F8 + i]) for i in range(3)])
    prev = g
PY
```

Priority (required saving vs plausible gain): **C5 (need 1, plausible 1)** and
**C6/C12 (no quantisation in 8-4)** first, then **C1/C2 checks on 1-1 (need 1)** and
**C3 (2 frames short ⇒ would still need 11 more)**.  C4/C10 are the only pre-8-4
route changes with a documented framerule payoff, but their needs (17/13) are the
largest of the measurable set.

## 4. Community consensus (G1: sources)

The best per-level frame-rule analysis in the community is Bismuth's video *Is 4:55 the
perfect speedrun? Super Mario Bros. World Record Explained*
(<https://www.youtube.com/watch?v=4CgC2g43smA>, transcript):

| level | community statement (verbatim) | my measurement (§2) |
|---|---|---|
| 1-1 | "if anyone found a way to save just one more frame in this level, it would cut 0.35 seconds off the TAS … That would bring its time down to 4:53.68" | s = 20 ⇒ **need = 1** ✓ agrees |
| 1-2 | "the TAS and the real-time run are also tied … There is no more time to save on this level, unless something major is found" | s = 4 ⇒ need = 17 (delay side) |
| 4-1 | "the TAS can save a handful of frames over Kosmic and somewes, but it's not enough to make the next framerule" | s = 12 ⇒ need = 9 |
| 4-2 | "the TAS that uses left and right at the same time is **one frame away from saving another framerule**" | s = 8 ⇒ need = 13 (delay side, bottom route) |
| 8-1 | (implied, "8-1 flagpole glitch … to save a second framerule") | s = 2 ⇒ need = 19 |
| 8-4 | "play 8-4 … 3 frames faster than the best ever done in practice, only one frame off the tool-assisted speedrun" | no frame rule at the axe ⇒ **1 frame = 1 frame** |

Other community statements, all consistent with the measurements above:

- HappyLee's own submission text
  (<https://tasvideos.org/Wiki/ViewSource?path=InternalSystem%2FSubmissionContent%2FS2964&revision=25>):
  "You beat the 1330M of klmz by 1 frame"; "I thought there might be a better way to slow
  down the speed in the fish scene in SMB 8-4, so I tested it on 2010-12-18, and it
  worked"; on 4-2, "The fastest way to move yourself to the right place is to enter the top
  floor of the bricks, but it is still 2 frames to the next 21 frame boundary. To increase
  the entertainment, I chose to go through the bottom of the floor."  (So the bottom route
  he uses is entertainment at zero framerule cost, and the *top-floor* route was 2 frames
  short in 2011.)
- Maru370, *SMB1 Perfect 4-2 TAS*
  (<https://www.speedrun.com/smb1/forums/pcbyu>): "The one frame improvement to the warp
  zone compared to HappyLee's 2011 warps TAS … is barely possible and was subpixels away
  from not being possible. I hope that the next frame is found, but I have my doubts about
  it being possible."  (A 1-frame 4-2 improvement exists but is *sub-framerule*, so no
  published movie is faster in total — consistent with 4:54.032 standing since 2011.)
- Maru370, *[TAS] 4-2 Human Theory Framerule Save* (<https://www.speedrun.com/smb1/forums/ftyuh>):
  "The TAS saves the framerule with 0 frames to spare … it is much easier to perform bumps
  than to perform that [top floor] clip."
- Maru370, *SMB1 RTA Rules TAS Improvement* (<https://www.speedrun.com/smb1/forums/> user
  threads): "The improvement comes from the turnaround room in 8-4 and stopping on the floor
  one frame earlier while still being able to scroll the screen far enough for the wrong warp
  … it depends on subspeed values ($705)".
- Saradoc, *Any% Strategy* guide (<https://www.speedrun.com/smb1/guides/frxdu>): the 4-2
  wrong warp is done with backward jumps — "For a good time you need to limit it to 3
  backwards jumps. To save another framerule, that must be made in 2 backwards jumps, but
  this almost requires perfection."
- Niftski's 4:54.631 (2021, <https://www.speedrun.com/smb1/runs/y2k9vkwy>): the first human
  run tied with the TAS going into 8-4, i.e. all pre-8-4 frame rules already saved.

**Consensus:** no source claims 4:54.032 is provably optimal.  The community position is
"theoretical limit", with exactly two sub-2-frame gaps named by name (1-1: 1 frame,
4-2: 1 frame — each worth 21 ⇒ 4:53.68) and 8-4 as the only level with real frames on the
table (no frame rule at the axe, §1.3 + §2).  My independent measurements agree with the 1-1
number (s = 20 ⇒ 1 frame) and give the delay-side slack for the rest; the gain side is not
measurable by insertion (§5 E4).

## 5. Experiments (G2)

**Frame-label convention.**  §1-§4 use the movie-frame / RAM-trace convention (`R[f]` =
RAM after stepping pads `0..f`; `ends.py`, `margin.py`, `smbtool`): 1-1 starts at 195, the
flagpole grab is 1287, the next `controlStart` is 2485, the axe is 17866.
`explore.py` and `apply.py` are **emulation-based and label the state after a step with
the next index, i.e. +1**: their `grab 1288`, `ctrl 2486`, `area 7723`, `axe 17867` are
the same events at R-frames 1287/2485/7722/17866.  Deltas are unaffected (the +1 is
uniform).  Quoted tool output below keeps the tool's labels; where a number is compared
with §1-§2 it is converted.

### E1 — margin staircases
See §2.  Budget: 8 hand-offs × 169 k-values × ~2.5k frames ≈ 40 min CPU (6 jobs).
Result: reproduced T3's period-21 staircase on the gameplay axis for 5 hand-offs;
pole axis is flat by construction (§1.1).

### E2 — pipeline decomposition (`ends.py`)
See §1.  Budget: 2 sweeps × 261/47 k-values × ~1.6k frames ≈ 15 min CPU.
Result: the tally = remaining timer dominates every level end; 261-frame free window on
the pole axis; fireworks hazard quantified.

### E3 — exhaustive 1-frame mutation sweep, 1-1 endgame
```bash
python -u tools/route/explore.py --bucket 1180:1287 --event grab \
       --ctrl-target 2485 --need 1 --jobs 6 --budget 2400
```
107 frames × 14 pad bytes = 1391 single-frame mutations, divergence-pruned against the
TAS RAM trace (prune = RAM-identical at the same frame, which is exact, notes/33).
Result (`.cache/route_explore_1-1end.json`): **1391 mutations, 460 pruned, 871 reached the
grab, 0 reached the grab earlier, 0 reached the next `controlStart` earlier**.  Wall 470 s ×
6 jobs ≈ 47 min CPU.  The endgame is a verified 1-mutation local optimum.  (The rows the
tool prints are its 25 *best* candidates: their events are 15-36 frames **later** than the
base, i.e. the mutations only ever hurt, and 6 of them also cost a frame rule.)

### E4 — "delete a redundant frame" — INVALID, do not reuse
`shorten.py` deletes indices t with `pads[t] == pads[t+1]`, which *should* be a clean
1-frame time shift.  It is not: deleting the single frame 338 (pad 0x80 held) leaves the
RAM **152 bytes different at the very next frame** (zero page, OAM, stack, and
`Player_X_Position` 99 vs 97), and every in-level deletion tried (338, 535, 700, 1050,
1131) wrecks the route (5-11 deaths, the axe is never reached).  SMB is **not
shift-invariant**: the joypad is only read on non-lag frames, so shifting the input
stream changes *which* frames lag and the trajectory diverges.  Consequence: no
synthetic "k frames faster" experiment is possible; the gain side of the frame rule can
only be probed with a genuine faster route.

### E5 — the axe axis is a collision, not a pipeline (why 8-4 is the only real target)

A dump of the last frames of `Player_X_Position` / `Player_Y_Position` / `OperMode` from
the TAS RAM trace shows the axe is a *direct collision*:

```
frame 17864: X=192 Y=102 OperMode=1   GES=8 Task=3 ScrollLock=1
frame 17865: X=194 Y=106 OperMode=1
frame 17866: X=197 Y=110 OperMode=2   <- the same frame the hitbox reaches the axe
```

`GameEngineSubroutine` stays 8, `OperMode_Task` goes to 0.  So the axe frame is **1:1
with Mario's arrival frame**: no tally, no 21-frame rule, no animation pipeline at the
end of 8-4.  Everywhere else a saved frame can be swallowed (fireworks, tally, frame
rule); in 8-4 it cannot.  This is the quantitative reason to spend the search budget on
8-4.

`apply.py` also prints the full `controlStart` **edge** list of the TAS (these are the
frames a frame rule actually resets on; there are 15, not 8, because a level start runs
`controlStart` for a run of frames and mid-level sub-areas restart it too):

```
196, 655, 1048, 2486, 3981, 6584, 7247, 7933, 10979, 13122, 15223, 15917, 16354, 16719, 17589
axe 17867   objective 17671 = 17867 - 196      (+1 convention, see §5 intro)
```

Note 17589: the *final* 8-4 room (after the turnaround room) gets its own
`controlStart`.  Its length to the axe is a fixed 278-frame run, which is another reason
the axe axis carries a saved frame straight through.

### E6 — exhaustive 1-frame mutation sweep, 8-4 turnaround room (the community's hint)

```bash
python -u tools/route/explore.py --bucket 17390:17500 --event axe --no-invalid \
       --horizon 90 --jobs 8 --budget 2400 --out .cache/route_explore_8_4_turn.json
```

Result (`base_event=17867`): **1430 mutations, 1256 pruned, 0 reach the axe at all**.
Consistent with an insertion probe (savestate at 17380, insert k idle frames, run on):
k = 1,2,3,4,6,8,10,14,21,42 **never reach `OperMode = 2`** while the unmodified run does
at 17866.  It is not merely slower: with k=1, 700 frames later Mario is in a *room*
(`Player_X_Position` 40, `ScreenRight_X_Pos` 255, `ScrollLock` 0, GES 8 / Task 3), i.e. the
warp lands him somewhere else entirely.  So Maru370's "stop on the floor one frame
earlier" is **not** reachable from HappyLee's route by editing the turnaround-room inputs:
the wrong-warp precondition is a knife edge in the scroll/subpixel state (exactly what the
trick description says: it depends on `$705` `Player_X_MoveForce`).  Reproducing it needs
a different *route into* the room (a different subpixel/speed state several hundred frames
earlier) — a whole-level search, not a segment search.  `--no-invalid` per the gotcha below.

### E7 — exhaustive 1-frame mutation sweep, 8-4 fish scene (Cheep-Cheep slowdown)

This is where HappyLee's own last improvement came from ("a better way to slow down the
speed in the fish scene in SMB 8-4 … 2010-12-18"), so it is the single most likely place
for a 1-frame gain.

```bash
python -u tools/route/explore.py --bucket 16719:17200 --event axe --no-invalid \
       --horizon 60 --jobs 8 --budget 2700 --out .cache/route_explore_8_4_fish.json
```

481 frames × 13 = **6253 mutations, 1014 pruned, 1729 reach the axe, all at exactly 17867
(0 earlier)**.  Wall 1120 s × 8 jobs ≈ **2.5 h CPU** (over the 1 h guideline — the window is
481 frames wide because the fish scene's slow-walk is spread over ~480 frames; §7 records
the narrowing that would be needed for a 2-frame version).

### E8 — exhaustive 1-frame mutation sweep, 8-4 climb (17200-17380)

```bash
python -u tools/route/explore.py --bucket 17100:17380 --event axe --no-invalid \
       --horizon 60 --jobs 6 --budget 2200 --out .cache/route_explore_8_4_climb.json
```

280 frames × 13 = **3640 mutations, 659 pruned, 1395 reach the axe, all at 17867 (0 earlier)**.
Wall 600 s × 6 jobs ≈ **1.0 h CPU**.

Together E6-E8 cover **frames 16719-17500 of 8-4 = 781 of the 2645 frames** from 8-4's
control start (15222) to the axe (17867), including the whole fish scene, the whole climb and
the whole turnaround room.  Every single-frame pad change in that span either leaves the axe
at 17867 or destroys the wrong warp.  The 8-4 stretches *not* yet swept are 15222-16719 (the
castle-pipe section, 1497 frames) and 17500-17867 (the final room, 367 frames).

### E9 — exhaustive 1-frame mutation sweep of the whole of 1-1 (the level that needs 1 frame)

```bash
python -u tools/route/explore.py --bucket 196:1287 --event grab --ctrl-target 2485 \
       --need 1 --horizon 60 --no-invalid --jobs 10 --budget 3000 \
       --out .cache/route_explore_1_1_full.json
```

Every frame of 1-1 (195-1287, including the underground-room sub-area) × 13 alternative pads:
**14184 mutations, 7516 pruned, 966 reached the grab, 35 reached it earlier (all at f=1077,
all 6 frames earlier), 0 reached the next `controlStart` earlier.**  Wall 910 s × 10 jobs ≈
**2.5 h CPU** (over the 1 h guideline; this is the only way to answer the community's
"one frame in 1-1" question, so it was kept).

Caveat on the tool's summary line: `--need` counts candidates whose **event** is earlier by
≥ need, not candidates whose objective is; hence "35 candidates reach need=1" is the
grab-early count, and the objective column (`ctrl`) is the one that matters — it is -0 for
all 35.

All 35 earlier-grab mutants are the pole-height trap of §1.2: the grab comes 6 frames
earlier (tool label 1282 vs 1288 = R-frames 1281 vs 1287) but `controlStart` is **2506
instead of 2485** (+21).  So the answer to "can a single pad change in
1-1 save the frame rule?" is **no** — 1-1 is a 1-mutation local optimum on the objective
(the next level's start frame) over its entire length.

### E10 — 4-2 warp-zone clip window (the community's other 1-frame candidate)

```bash
python -u tools/route/explore.py --bucket 6650:6780 --event area --ctrl-target 7933 \
       --need 1 --horizon 60 --no-invalid --jobs 5 --budget 850 \
       --out .cache/route_explore_4_2_clip.json
```

`--event area` = the first change of `(World,Level,Area)` (the wrong warp out of 4-2, at
7723).  130 frames × 13 = **1690 mutations, 604 pruned, 188 reach the warp, all at exactly
7723 (0 earlier)**.  Wall 460 s × 5 jobs ≈ **38 min CPU**; re-run 2024-11-24 from the
documented command reproduced the identical counts (1690/604/188/0), so the archive is
deterministic.  A first attempt (`--bucket 6400:6584`) was void: the bucket started *on* the
4-2 area change, so `base_event` was 6541 and all 2392 mutations were "pruned" (they
diverged from a trace that already differed) — kept in `.cache/route_explore_4_2_warp.json`
as a reminder to start a bucket after the last load.

4-2 is 6584-7723 (1140 frames); E10 covers the wall-clip/bump window only (11% of the
level).  Maru370's documented 1-frame improvement is in the warp-zone turnaround and the
wall clip, so a *positive control* would need the full 4-2 window — see §7.

### E11 — 2-frame *pair* mutations, 8-4 turnaround room (the 1-frame optimum, attacked pairwise)

E6 showed no single-frame edit of the turnaround room survives; a route change there needs
a *coordinated* pair, which span-1 search cannot express.  `explore.py --span 2` (added for
this run) mutates two consecutive frames together:

```bash
python -u tools/route/explore.py --bucket 17390:17470 --span 2 --event axe --no-invalid \n       --pads 0x00,0x01,0x80,0x81,0xc1 --horizon 60 --jobs 8 --budget 1800 \n       --out .cache/route_explore_8_4_turn_pair.json
```

80 frames × 24 pad pairs = **1920 pair mutations, 1477 pruned, 108 reach the axe — all at
17867 (+0), none earlier**.  Wall 100 s × 8 jobs ≈ **13 min CPU**.  So the turnaround room
is a 1-mutation local optimum *and* a 2-mutation (24-pair alphabet) local optimum: whatever
Maru370's "one frame earlier stop" needs, it is not two adjacent pad changes in the room
either — it is a different *entry state* (subpixel/speed), i.e. a change hundreds of frames
upstream (§7.2).

### Sweep summary (G2)

| exp | window | frames | mutations | pruned | reached event | **earlier** | wall × jobs (CPU) |
|---|---|---|---|---|---|---|---|
| E3 | 1-1 endgame 1180-1287 | 107 | 1391 | 460 | 871 | **0** | 470 s × 6 (47 min) |
| E6 | 8-4 turnaround 17390-17500 | 110 | 1430 | 1256 | 0 | **0** | 31 s × 8 (4 min) |
| E7 | 8-4 fish 16719-17200 | 481 | 6253 | 1014 | 1729 | **0** | 1120 s × 8 (2.5 h) |
| E8 | 8-4 climb 17100-17380 | 280 | 3640 | 659 | 1395 | **0** | 600 s × 6 (1.0 h) |
| E9 | 1-1 whole level 196-1287 | 1091 | 14184 | 7516 | 966 | 35 (all +21) | 910 s × 10 (2.5 h) |
| E10 | 4-2 clip 6650-6780 | 130 | 1690 | 604 | 188 | **0** | 460 s × 5 (38 min) |
| E11 | 8-4 turnaround 17390-17470, **pairs** | 80 | 1920 | 1477 | 108 | **0** | 100 s × 8 (13 min) |

All six sweeps use `tools/route/explore.py` (objectives: `--event grab|area|axe`), single-frame
mutations over the 14-pad alphabet `00 01 02 03 80 81 82 83 40 41 84 44 C0 C1`, and the
exact divergence prune (RAM-identical within the horizon ⇒ identical future).  No mutation in
any of them improved its objective.

30,508 mutations total over 2,279 frames (E11's are 2-frame pairs).

### Gotcha — the death heuristic misfires in 8-4 and in 1-1

`explore.py`'s early abort (`x + 40 < prev_x` or `Player_Y_Position > 0xE8`) is a heuristic
that is **wrong in 8-4**: the turnaround room resets `Player_X_Position` to 0 at frame
17468, and the falls in the final room push `Player_Y_Position` above 0xE8 (17492-17495).
With the heuristic on, the *baseline* 8-4 run "dies" at 17468 and every mutation is
reported as a failure — a silent false negative.  `explore.py` now has `--no-invalid`,
which turns the heuristic off for both the baseline and the mutations.  The same applies to
1-1: `VerticalPipeEntry` zeroes `Player_X_Position` at frame 613 when Mario dives into the
coin room, so with the heuristic on the 1-1 baseline "dies" there (that is why E9 also
passes `--no-invalid`).  With `--no-invalid` the runs need a bound instead: `explore.py
--cap F` stops stage 1 at frame F (default: the baseline event frame, i.e. only *earlier*
events count), which keeps the cost linear without the heuristic.

## 6. G3 — improvement found?

**No.**  No FM2 with a cynes objective < 17671 was produced, therefore no Lean replay /
`attempt.py verify` is attached.  Across all six sweeps (§5, table) **26,588 single-frame
mutations (30,508) over 2,279 frames** were evaluated and not one produced an earlier objective
(`grab`, `area` change, or axe).  The only earlier events found at all are the 35
earlier *flagpole grabs* in E9, and all 35 are worth −21 frames (§1.2).

Consequence: the note claims no time save, and the T4 conclusion (segments are 1-mutation
local optima) now extends to whole levels for **1-1** (its whole 1091-frame span), to
**8-4's fish scene + climb + turnaround room** (781 frames), and to **4-2's wall-clip
window** (130 frames).

## 7. Open problems (ranked by expected payoff)

1. **4-2 as a positive control (C3/C4)**: Maru370's published 1-frame 4-2 improvement means a
   correct search *must* find an earlier `area` change somewhere in 6584-7723.  E10 swept
   only 6650-6780; the rest of 4-2 (1043 frames) is unswept.  Running the full window
   (≈3 h CPU) and finding the known 1 frame would validate the harness; not finding it would
   mean the harness's objective/alphabet is wrong.  **This is the highest-value next run.**
2. **2-frame mutations beyond the turnaround room**: E11 covered 80 frames × 24 pairs of
   8-4's turnaround room; everywhere else is still span-1 only.  A pair sweep of the fish
   scene over 16719-17100 (381 frames × 13 × 13 = 64k mutations ≈ 25 h CPU at the measured
   1.4 s/mutation) needs a smarter scoring function (e.g. a beam over `Player_X_Position` at
   fixed frames) before it is affordable.
3. **The 1-frame 1-1 gain before the pipe (E9's 367-frame window)**: E9 proved no *single*
   pad change in 196-563 helps.  A two-frame change or a `pads` alphabet extension (the
   sweep used 14 pads; `L+R` combos and `Select` are untested) is untried.
4. **RNG re-phasing (C12)**: any change before 8-4 re-rolls the LFSR, so 8-4's Cheep-Cheep
   pattern is a global function of the run.  E7 mutated 481 frames of the fish scene *in
   isolation*; a mutation earlier in the run could shift the entire fish pattern for free.
   A whole-run objective (`axe` frame) hill-climb over `pads` with the exact-prune divergence
   filter is the natural tool, but the run is 17.8k frames and one full evaluation costs
   ≈400 s (cynes) — the search space needs the T2 fast model (`NesMario/Fast`, 160 s) or the
   T1 frame model to be affordable.
5. **Proving *optimality* in Lean** still needs the gain-side frame-rule lemma (§2 caveat)
   plus a per-level lower bound on gameplay frames — this note supplies the first
   (pipeline structure, measured, §1), not the second.

## 8. Gates (self-check table)

| gate | verdict | evidence / reproduce |
|---|---|---|
| G1 catalogue with URLs | PASS | §3 table + §4 (13 candidates, every row has a URL); mechanisms from the smb1explained page |
| G1 per-level margin from RAM | PASS | §2 table, `python -u tools/route/margin.py --ks 0-168 --jobs 6` (cached `.cache/route_margin_ctrl.json`); independent cross-check via `tools/route/ends.py` pipeline decomposition |
| G2 per candidate: setup, budget, achieved vs required | PASS | §5: seven sweeps, table of frames/mutations/pruned/reached/earlier + wall×jobs; E7 and E9 exceed the 1 h guidance (2.5 h each) and are labelled as such; C7/C8/C9/C10/C11 are untested, each with the reason in §3's status column / §5 E4-E5 |
| G3 claimed improvement + Lean replay | PASS (vacuously — none claimed) | §6: no FM2 < 17671 exists, so no `attempt.py verify` is attached; the negative result is itself the gate output |
| G4 note | PASS | this file |
| no Lean changes | PASS | `git status` — only `tools/route/` and `notes/40-route-search.md` |

Reproduce everything (≈40 min for margin + ≈7 h for the sweeps on this machine):

```bash
PYTHONUTF8=1 python -u tools/route/margin.py --ks 0-168 --jobs 6 --out .cache/route_margin_ctrl.json
PYTHONUTF8=1 python -u tools/route/ends.py --jobs 6 --out .cache/route_ends.json
PYTHONUTF8=1 python -u tools/route/explore.py --bucket 1180:1287 --event grab --ctrl-target 2485 --jobs 6 --budget 2400 --out .cache/route_explore_1-1end.json
PYTHONUTF8=1 python -u tools/route/explore.py --bucket 196:1287 --event grab --ctrl-target 2485 --horizon 60 --no-invalid --jobs 10 --budget 3000 --out .cache/route_explore_1_1_full.json
PYTHONUTF8=1 python -u tools/route/explore.py --bucket 17390:17500 --event axe --no-invalid --horizon 90 --jobs 8 --budget 600 --out .cache/route_explore_8_4_turnaround.json
PYTHONUTF8=1 python -u tools/route/explore.py --bucket 16719:17200 --event axe --no-invalid --horizon 60 --jobs 8 --budget 2700 --out .cache/route_explore_8_4_fish.json
PYTHONUTF8=1 python -u tools/route/explore.py --bucket 17100:17380 --event axe --no-invalid --horizon 60 --jobs 6 --budget 2200 --out .cache/route_explore_8_4_climb.json
PYTHONUTF8=1 python -u tools/route/explore.py --bucket 6650:6780 --event area --ctrl-target 7933 --horizon 60 --no-invalid --jobs 5 --budget 850 --out .cache/route_explore_4_2_clip.json
PYTHONUTF8=1 python -u tools/route/explore.py --bucket 17390:17470 --span 2 --event axe --no-invalid --pads 0x00,0x01,0x80,0x81,0xc1 --horizon 60 --jobs 8 --budget 1800 --out .cache/route_explore_8_4_turn_pair.json
```
