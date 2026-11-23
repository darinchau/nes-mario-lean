# 36 — Input-search harness (cynes inner loop, Lean as verifier)

Status: current. Companion to `notes/30-emulator-oracle.md` (objective definition) and
`notes/31-cynes-timing-semantics.md` (frame convention).

Code: `tools/search/` — pure python, no Lean changes (the Lean model is only used as an
end-to-end *verifier*, `nesmario replay`). Every command below is reproducible from the
repo root with `PYTHONUTF8=1`.

---

## 1. Harness API

| Module | Contents |
|---|---|
| `tools/search/nes.py` | `Emu` = thin cynes wrapper (`step(pad)`, `save()`, `load(st)`, `.nes` memory view), `RAM` = symbol→address dict (from `decompiled.html`), `ROOT/ROM/FM2` paths. `nes.save()` is a real copy (2 µs), so savestates are independent handles. |
| `tools/search/movie.py` | `parse_fm2(path)`, `tas_pads()`, `Movie.write(path)`, `write_pads(path, pads)` (1 byte/frame, bit0=R … bit7=A), FM2 header copied verbatim from the source movie. |
| `tools/search/harness.py` | `TasHarness`: `state_at(frame)` (cached savestate = "frame `frame` is next"), `position_at`, `snapshot()`, `eval_segment(start, pads, objective)`, `traj_segment(...)`. Objectives: `MaxPosAt`, `FirstXReach`, `FramesUntilOperMode2` (axe), `Ges3`. Constants `TAS_CONTROL_START=195`, `TAS_AXE_FRAME=17866`, `TAS_OBJECTIVE=17671`. |
| `tools/search/search.py` | Alphabets (`ALPHA_TINY/BASIC/FULL/TAS/DPAD_B/DIRS/HJKL`), `ram_key` (hash of the 2 KiB RAM slice), `beam(...)` (BFS/beam, RAM-deduped, optional `goal`), `hill_climb(...)` (`HCResult`). |
| `tools/search/slack.py` | Segment table + frame-rule staircase (`--stair`) and insertion probe (`--probe`), see §3. |
| `tools/search/trace.py` | Per-frame RAM trace → CSV (`--csv`), 32 columns, used for the segment/frame-rule analysis. |
| `tools/search/verify.py` | Gate G1 self-test (§4). |
| `tools/search/attempt.py` | `g2` / `hc <level>` / `verify <pads>` drivers; writes candidate FM2 + PADS and re-runs the *full* movie end-to-end. |
| `tools/search/alphabench.py` | Alphabet × depth study for the 1-1 start, `--goal` beam (§5). |
| `tools/search/gridhc.py` | Grid-aware hill climbing on the level-transition frame (§5d). |

Segment metric convention: a *position* is `Player_PageLoc*65536 + Player_X_Position*256 +
Player_X_MoveForce` (`pos`), i.e. absolute x in 1/256 px, page = 256-px screen index.
1-1 start = `pos` 10240 (page 0, x 40).

## 2. Throughput (this machine, single core, cynes)

| Operation | Cost |
|---|---|
| `Emu.step(pad)` (one frame) | **2.4 ms → 409 fps** |
| `save()` savestate (13,574 B) | 2 µs |
| `ram_key` hash of 2 KiB RAM | 1 µs |
| `beam()` incl. dedupe + prune | **611 fps** (256,941 frames / 421 s) |
| `hill_climb()` | 450–600 fps |
| Lean `nesmario replay` | 26 ms/frame (464 s for the whole TAS) → **~16× slower than cynes** |

Consequence: cynes is the only viable inner loop; ~420 frames/s means a 60-frame window ×
width 512 × 9 actions ≈ 7 min. Exhaustive BFS is hopeless past ~12 frames: with the
5-action alphabet `{0, R, R|B, R|A, R|A|B}` the measured number of distinct RAM states is
depth 7 → 1,313, 8 → 3,622, 9 → 9,549, 10 → 21,665, 11 → 48,372, i.e. ~4.5×/frame.

## 3. Frame rule (21-frame grid) and measured slack

**Mechanism** (from `decompiled.html`, see `notes/30`): the in-level timers and several
"wait for the next timer tick" loops key off `IntervalTimerControl` (`$077F`), which counts
down and reloads to `20` when it expires — a **21-frame grid**. `TimerControl` (`$0745`)
freezes the reload during pauses, so the grid is *not* a global period-21 clock; it has
phase jumps at level start/pause. Level transitions and the post-flagpole tally wait for
the next grid point, so **frames saved inside a level only reach the movie clock if they
cross a grid boundary**.

Empirical per-segment slack (`python -u tools/search/slack.py --stair`): insert `k` idle
frames at the segment's control start, then play the TAS inputs; `d(k)` = shift of the next
level-load frame, and `slack` = the largest `k` with `d(k) = 0` (`-` = no load within the
limit, i.e. the route broke).

| # | segment | ctrl | flag | load | slack | staircase d(k) for k=0..21 |
|---|---|---|---|---|---|---|
| 0 | W1-1 a0 → W1-2 a1 | 195 | 1287 | 1943 | **20** | even k: +0, odd k: `-` (no load: route destroyed) |
| 1 | W1-2 a1 → a2 | 1973 | – | 2442 | **21** | **all k: +0** (fully absorbed) |
| 2 | W1-2 a2 → W4-1 a0 | 2485 | – | 3765 | 0 | k=1: +1005, k=2: +2, odd k: +1005 (pipe missed) |
| 3 | W4-1 a0 → W4-2 a1 | 3980 | 5423 | 6041 | **12** | k≤13: +0, k=14: +21 |
| 4 | W4-2 a1 → a2 | 6071 | – | 6540 | **21** | **all k: +0** (fully absorbed) |
| 5 | W4-2 a2 → W8-1 a0 | 6583 | – | 7722 | 0 | odd k: +2063, even k: +k (warp timing) |
| 6 | W8-1 a0 → W8-2 a1 | 7932 | 10343 | 10812 | – | skipped (3,090-frame segment) |
| 7 | W8-2 a1 → W8-3 a2 | 10978 | 12474 | 12955 | 0 | k=1: +931 (route breaks) |
| 8 | W8-3 a2 → W8-4 a3 | 13121 | 14549 | 15056 | 0 | k=3..17: +1194…+1972 (route breaks) |
| 9 | W8-4 a3 → AXE | 15222 | – | 17866 | 0 | skipped (2,810 frames) |

Reading of the table:

* **Two 21-frame "free" windows exist**: 1-2 area 1 and 4-2 area 1 absorb *any* delay
  (0…21 frames) with **zero** cost to the movie clock — the area transition there waits on
  the interval timer, so any arrival inside the current 21-frame shelf lands on the same
  boundary. So a candidate that *loses* up to 21 frames inside 1-2a1 or 4-2a1 is free;
  conversely to **gain** a frame rule there one must be ≥21 frames faster *and* land on the
  right side of the boundary.
* Everywhere else (1-2a2, 4-2a2, 8-2a1, 8-3a2, 8-4) a 1-frame perturbation either changes
  nothing or destroys the route (`+931`…`+2063`): these segments are razor-thin, the TAS is
  riding the pipe/warp/jump windows.
* 1-1 (slack 20) and 4-1 (slack 12) are the two segments with a *partial* budget: the
  measured absorption means the arrival time at the flagpole is quantised, and the TAS sits
  mid-interval, not at the edge.

Flagpole → load gaps: 1-1 656 frames, 4-1 618, 8-1 469, 8-2 481, 8-3 507. The tail of each
level is a fixed-length tally animation, so the *only* way a faster route helps is by
crossing the grid point that starts it.

8-4 (insertion probe, `--probe 15222,17000,17500,17800 --ks 0,1,…21`, event=axe): any
`k ≥ 1` at `15222`, `17000`, `17500`, `17800` → **the axe is never reached at all** (no
`OperMode=2` within 6,000 frames). The last 2,810 frames are a single unbroken jump/scroll
chain; there is no slack and no local perturbation tolerance.

## 4. Gate G1 — PASS

`PYTHONUTF8=1 python tools/search/verify.py`

```
TAS frames: 17868
replay: control_start=195 axe=17866 objective=17671
G1a objective == 17671: PASS
G1b FM2 round trip (header True, pads True, frames 17868/17868): PASS
G1c RAM dump identical for 17868 frames (35736 KiB): PASS
G1d spliced(self) replay: control_start=195 axe=17866 RAM identical=True: PASS

G1: PASS
```

Splicing the TAS's own inputs back into the movie reproduces byte-identical per-frame RAM
(the 36,593,664-byte dump is compared frame by frame), and the rewritten FM2 keeps the
source header (`romFilename`, `rerecordCount`, `guid`, `port0/1`).

## 5. Gate G2 — the TAS is *locally* beatable, *globally* not (with these budgets)

**(a) exhaustive/beam vs the TAS on the 1-1 start**, `python tools/search/alphabench.py`:
the TAS uses these nine values during 1-1 (`00 01 02 03 04 41 80 81 83`) — note `03` =
`R|L`, the **crouch pivot** that rewrites `Player_X_Speed` and kills the walk's 0x18→0x0A
decay. (`search.py` now carries `ALPHA_TAS` = exactly that set, `ALPHA_HJKL` = a
pivot-friendly 10-set and `ALPHA_FULL` = 24 hand-picked combos; `ALPHA_ALL_64` = all 64
subsets of `{R,L,D,U,B,A}`. The numbers below were measured with the then-current
`ALPHA_FULL` = `{00,01,02,80,40,81,41,82,42,83}` (10 values, **no** `R|L`) — the search
finds its improvement without needing the pivot.)

Exhaustive BFS (10 values) from frame 195, `pos` at the end of the window (1/256 px):

| depth | TAS | search | Δ |
|---|---|---|---|
| 1 | 10240 | 10240 | 0 |
| 2 | 10288 | 10288 | 0 |
| 3 | 10336 | 10488 | **+152** |
| 4 | 10384 | 10488 | +104 |
| 5 | 10432 | 10488 | +56 |
| 6 | 10480 | 10488 | +8 |
| 7 | 10528 | 10488 | −40 |
| 8 | 10576 | 10488 | −88 |

So **G2 passes on a short segment**: for windows of 3–6 frames the search *finds inputs
that beat the TAS* (best +152/256 px ≈ 0.6 px at depth 3), and it is the TAS that catches
up by depth 7 as its speed build-up pays off. `beam` was cross-validated against brute
force at depths 5/6/7 (identical values 10488/10488/10660 for `{0,R,R|B}`).

**(b) 60-frame window [195,255)**, `python tools/search/attempt.py g2 --alpha tas --depth 60
--width 512` (421 s, 256,941 frames):

```
TAS segment score (max pos at end of frame 255): 37308
beam depth 60: best 29144   →  found score 29144  (TAS 37308)  delta -8164  (≈ −32 px)
G2 (found >= TAS): FAIL
```

The beam learns the `R|L` pivot (its sequence contains `03`, `43`, `83`) but loses 32 px:
max-`pos` at depth *d* rewards standing still and jumping early, so the width-512 frontier
keeps "high peak, low average speed" states and prunes the boring "hold R for 60 frames"
branch that the TAS rides. A goal-directed variant (`python tools/search/alphabench.py --goal`,
`goal = pos >= 37308`, widths 96/256/512) does no better: it exhausts depth 61 without ever
reaching the TAS position — best 21,996 / 27,900 / 29,656 for widths 96 / 256 / 512
(−60, −37, −30 px vs 37,308). Widening the beam helps monotonically but is still 30 px
short: **the beam's greedy ranking, not the width, is the binding constraint.** **Honest
conclusion: a greedy position objective over a 60-frame window does not beat a
speedrun-tuned segment; the useful signal is at much shorter horizons (a), where the local
optimum is real but tiny.**

**(c) hill climbing on whole segments** (`attempt.py hc`, single-frame mutations over the
window, objective = reach the TAS's end-of-window x as early as possible):

| segment | window | iters | result | end-to-end objective |
|---|---|---|---|---|
| 1-1 | [195,395) 200 fr | 1000 | 179 → **179** (0 improvements, 0 frames changed) | 17671 (unchanged) |
| 4-1 | [3980,4280) 300 fr | 800 | 269 → **269** (0 improvements) | 17671 (unchanged) |
| 8-4 end | [17667,17867) 200 fr | 1500 | axe 200 → **200** (no improvement) | 17671 (unchanged) |

i.e. **the TAS segment is a 1-mutation local optimum** for those objectives: every
single-frame edit of a tuned segment is rejected. That is a genuinely useful negative
result — it says the remaining time must come from *route* changes (which level/area you
enter, warp timing), not from micro-tuning frames.

**(d) grid-aware hill climbing on the two "free 21-frame" windows** (the only segments where
the staircase (§3) shows slack: 1-2 area 1 and 4-2 area 1).  Objective = **frames until
`(WorldNumber, LevelNumber, AreaNumber)` changes** — i.e. the exact quantity that decides
the movie clock, not a position proxy (`python tools/search/gridhc.py --iters 250`,
`NextAreaAt` objective, TAS alphabet, 520-frame windows):

| window | TAS | best found | frames changed |
|---|---|---|---|
| 1-2a1 [1973,2493) | 469 | **469** | 0 |
| 4-2a1 [6071,6591) | 469 | **469** | 0 |

Both are 1-mutation local optima even under the frame-rule-aware objective, and both cost
~3 min per 250 evaluations (130k frames). So the 21 frames of slack in each of these
windows are genuine *buffer*, not recoverable time: the TAS already sits at the boundary.

## 6. Gate G3 — verification protocol (works; no improvement found)

Protocol for any claimed improvement (`python tools/search/attempt.py verify <pads>`):

1. splice the candidate segment into the full 17,868-frame movie, write FM2 + PADS;
2. replay in cynes → `control_start`, `axe`, `objective`; **require < 17671**;
3. replay the same PADS in the Lean model (`nesmario replay ROM PADS OUT`) and diff the
   two 2 KiB-per-frame dumps byte for byte; require identical **and** the same `OperMode=2`
   frame.

Demonstrated on the 1-1 hill-climb candidate (`.cache/cand_1-1_200_pos_s1.fm2`):

```
cynes: control_start=195 axe=17866 objective=17671   beats TAS: False
RAM identical (cynes vs Lean, 17868 frames): True
```

**No full-game improvement was found.** Every candidate either timed out identically
(17671) or destroyed the route (axe never reached). Reported honestly: G3's *protocol*
passes (it proves the candidate replays in both engines), G3's *objective* (a movie with
objective < 17671) is **not** met.

## 7. What limits this round, and the next search round

Limits:

1. **Throughput**: 409 fps single core. A 21-frame frame-rule gain needs a search that can
   look ≥21 frames ahead *past* the current segment end (the grid is only observable
   through the next load frame), so per-segment goals are structurally blind.
2. **Objective design**: `pos`/first-x-reach is greedy and exploitable (standing still and
   jumping scores well in the short run); the only honest objective is the end-to-end
   `OperMode=2` frame, which costs 17k+ frames per evaluation (≈43 s in cynes, 464 s in Lean).
3. **Route fragility**: 5 of the 9 level transitions have zero tolerance, so a segment-local
   search cannot re-time them; the TAS's warp/pipe timings must be treated as *constraints*,
   not variables.

Next round (concrete):

* **Parallelise**: `multiprocessing` over cores with the RAM-hash dedupe shared through a
  dict; 8× gives ~3,300 fps and makes width-4,096 60-frame beam searches ~10 min.
* **Grid-aware objective**: score `(end-to-end load frame, then pos)` — i.e. always evaluate
  the *next level load*, not a fixed window, so `d(k)` is directly optimised.
* **Segment windows that are known to be free**: 1-2 area 1 and 4-2 area 1 absorb 21 frames
  each; search those with a 21-frame horizon to *gain* frames instead of losing them.
* **Targeted ACE / game-end path**: the `.bk2` ACE movie reaches arbitrary code execution;
  if a *frame rule* can be skipped by warping (route change) rather than by running faster,
  that is where the minutes are, not in the 0.6 px the local search finds.
* **Lean as the bound**: the Lean model is RAM-identical to cynes for the whole TAS, so a
  certified lower bound (symbolic/abstract interpretation of the 6502 over a level's
  transition structure) is the only way to *prove* 4:54.032 minimal; the cynes search above
  is the falsification side of the same argument.
