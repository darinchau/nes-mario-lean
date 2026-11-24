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
| `explore.py` | exhaustive 1-frame pad-mutation search with the hand-off (or the axe) as objective; divergence-pruned |
| `shorten.py` | delete-k-input-frames experiment (see §6.4 — this one is a dead end, documented) |
| `probe.py` | single-mutation probe / `--insert-at` diagnostics |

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
| `t3` | 1784 | task 3 `RaiseFlag`: the tally is finished — **it lasted exactly `timer` = 370 frames** |
| `t4` | 1816 | task 4 `DelayToAreaEnd` (32 frames of RaiseFlag) |
| `t5` | 1942 | task 5: music done (126 frames — `EventMusicBuffer`) |
| `load` | 1943 | area change, next ctrl 2485 |

**The 370-frame "reward" tally is the dominant term of every level end** (1-1 370,
4-1 340, 8-1 200, 8-2 338, 8-3 244 — see `margin.py --out`), and it is *one frame per
remaining game-timer unit*.

Consequences (all measured, not inferred):

1. **The pole-touch frame is irrelevant over a 261-frame window.**  Inserting k idle
   frames *at the grab* (`--insert 1287`, k = 0…260) moves the grab frame +1 per k but
   leaves `sfc` (1413 → for k ≤ 126) or the tally (which shrinks 1:1 once the timer is
   eaten) and *everything downstream* fixed: `t4 = 1816, t5 = 1942, load = 1943,
   ctrl = 2485` for **every** k in 0…260.  The slide and the tally therefore act as a
   large free buffer on the pole axis — this is why `route_margin.json`
   (`--insert-at lever`) reports a bogus slack of 168 frames at every flagpole.
2. **The load is quantised in 21-frame steps on the gameplay axis.**  Inserting k idle
   frames at the *controlStart* instead (a real delay of the whole level) gives
   `d(ctrl) = 0` for k ≤ s and then +21, +42, … (table in §2).  Odd k usually kills
   Mario (the route is razor), which is itself the T4 local-optimum result.
3. **Fireworks are a hidden 21+ frame penalty.**  `GameTimerFireworks` spawns
   1/3/6 explosions when the timer's last digit at the pole is 1, 3 or 6 (trick page:
   "Avoiding fireworks").  HappyLee's timer digits are 0/0/0/8/4 — clean.  A run that
   is 21 frames faster at 1-1 would arrive with 371 (digit 1 → fireworks) and could
   lose more than it gains.  **Any claimed improvement must check the digit.**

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
*faster* run cannot be produced by deleting input frames (§6.4), so the gain side stays
an extrapolation until someone has a genuine faster route.

Reading: 1-1 needs **one single frame** for −21 (21 frames = 0.35 s); 4-1 needs 9;
4-2 13; 1-2 17; 8-1 19.  The four levels with need ≤ 13 are the only realistic targets,
and 8-4 needs 1 frame for a *1:1* gain (no frame rule past the last hand-off).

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

Priority (required saving vs plausible gain): **C5 (need 1, plausible 1)** and
**C6/C12 (no quantisation in 8-4)** first, then **C1/C2 checks on 1-1 (need 1)** and
**C3 (2 frames short ⇒ would still need 11 more)**.  C4/C10 are the only pre-8-4
route changes with a documented framerule payoff, but their needs (17/13) are the
largest of the measurable set.

## 4. Community consensus

- HappyLee's own text: he improved klmz's 1330M by **1 frame** using the 8-4 fish-scene
  slowdown, and he reports 4-2's top-floor route as "still 2 frames to the next 21 frame
  boundary" — i.e. 4-2 is *known* to be 2 frames short, not 13.
- Maru370 (RTA-rules TAS, 2017): "The improvement comes from the turnaround room in 8-4
  and stopping on the floor one frame earlier … depends on sub-speed values ($705)".
  This is the strongest published hint that **8-4 still has ≥1 frame** in the class of
  routes that use the turnaround-room wrong warp (the 4:54.032 TAS does use that warp:
  `ScrollLock=1` at frames 17382-17462, `screen_right` enough for the wrong warp).
  His run is nonetheless 0.2 s slower overall because his *pre-8-4* levels are RTA-safe.
- Maru370's 4-2 framerule save: "the TAS saves the framerule with 0 frames to spare" —
  so 4-2 is at the boundary in that route family, consistent with my need = 13 there
  being reachable only by a *different* route.
- Niftski's 4:54.631 (2021): "FIRST RUN TO EVER BE TIED WITH THE TAS GOING INTO 8-4 …
  4-2 was the final framerule left to be saved" — the human world record now sits on the
  same frame rules as the TAS entering 8-4, i.e. **the community treats all pre-8-4
  frame rules as saved**, and the remaining difference is 8-4's frames.
- No source claims 4:54.032 is provably optimal; the only published improvement after
  2011 is Maru370's 1-frame 8-4 turnaround-room stop in the *RTA-rules* route, which
  has never (to my searches) been folded back into the any% TAS route.

## 5. Experiments (G2)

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
Result: see §5.1 below.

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

## 6. G3 — improvement found?

**No.**  No FM2 with a cynes objective < 17671 is claimed, therefore no Lean replay /
`attempt.py verify` is attached.  The sweep results are in §5.1; every mutation either
left the hand-off (or the axe) at the baseline frame or made the run fail.

## 7. Open problems (ranked by expected payoff)

1. **8-4 turnaround room (C5)**: the only place where 1 frame is worth 1 frame and the
   community says a frame is still there.  Search space: the frames where Mario stops on
   the floor before the wrong warp (TAS ~17400-17470) × sub-pixel `$705`
   (`Player_X_MoveForce`) states.  A 2-frame exhaustive sweep over that window is the
   obvious next step (1-frame sweep: see §5.1).
2. **RNG re-phasing (C12)**: any change before 8-4 re-rolls the LFSR, so 8-4's Cheep
   Cheeps are a global function of the run.  A beam search that scores "axe frame" over
   whole-run mutations (not segments) is the natural tool; expensive but the only way to
   exploit the RNG coupling.
3. **4-2 top floor (C3)**: needs 11 frames beyond the "2 frames short" route, or a
   different route; the scroll-stop bug (C10) could make the top floor reachable without
   the pipe.
4. **Fireworks constraint (C2)**: encode "timer digit ∉ {1,3,6}" as a hard constraint in
   any search, or 1-1's −21 becomes −0.
5. Proving *optimality* in Lean still needs the gain-side frame-rule lemma (§2 caveat)
   plus a per-level lower bound on gameplay frames — this note supplies the first
   (pipeline structure, measured), not the second.
