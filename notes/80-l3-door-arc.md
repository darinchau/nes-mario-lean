# 80 — L3, the 4-2 "door": can a different jump *arc* buy back the 55 wasted frames?

Status: **negative for the objective, positive for the metric.** `tools/route/arc42.py`, 12,915 runs over four
pad families: **0 commits** (the objective stays 7723, i.e. no arc reaches 8-1 earlier than the TAS), but the
door line `x ≥ 736, Y_Pos ≤ 127` *is* crossed 75 frames earlier by one family — and the tail then throws the
gain away. So the door's frames are reducible *by shape*, but not cashable without re-solving the tail from
6807 on a different route.

The risk stated up front (and confirmed): the 6900+ tail is position-sensitive. This note adds the reason —
a faster door crossing **puts Mario on a different route** (on top of the column, then the high corridor), and
that route dead-ends at `x ≈ 788`. The tail is the blocker, not the arc.

## 1. Method

`tools/route/arc42.py` replays the TAS from a savestate at frame 6740 (so every run is the real movie, not a
synthetic start), rewrites the pad on a window, and reads the emulator's RAM every frame. 24 workers,
~0.15 s/run/worker at the full 1103-frame horizon (cheap "to 6900" runs make the wide grids ~1.5 min).

| metric | definition | TAS |
|---|---|---|
| `commit` | first frame with `WorldNumber $075f == 7` (the 8-1 warp) | **7723** |
| `cross480` | first frame with `x ≥ 480` (the column face is at `x = 466.75`) | 6802 |
| `lane` | first frame with `x ≥ 480`, `Y_Pos ≤ 127`, `Y_HighPos < 2` | 6995 |
| `door` | first frame with `x ≥ 736`, `Y_Pos ≤ 127`, `Y_HighPos < 2` | 6995 |
| `cap512` | first frame with `x ≥ 512` and speed ≥ 40 | 6843 |
| `wedge` | count of frames with `455 ≤ x ≤ 500` and `|speed| ≤ 9` (the depenetration crawl) | 28 |
| `minYy` | least `Y_Pos` reached while `465 ≤ x ≤ 490` (clearance at the face) | 148 |
| `x@6900` | `x` at frame 6900 | 677.125 |
| `fault` | first frame with `GES ∈ {6,11}` or `OperMode ≠ 1` | — |

`--bench` reproduces the baseline exactly, so the state at 6740 is the real movie state.

## 2. The geometry the planner ran into (the actual finding)

Three routes exist at the face and they are **not vertically compatible**:

| location | `x` | free `Y_Pos` | what it is |
|---|---|---|---|
| approach corridor | ≲ 457 | 140 … 176 | the terrace floor is `Y = 176`; a **ceiling at `Y = 140`** caps the jump |
| the door lane | ≥ 480 | ≤ 127 | the thin lane the certified floor `NesMario/Bounds/Door.lean` is about |
| column top | ≥ 470 | 112 | a 64 px thick step; its surface is `Y = 112` (feet 128) |

Measured, family D (`A+RIGHT` in the air, `RIGHT+B` on the ground, so the run-up holds 40 px/frame):

* press at 6772 (`x = 437.75`): the rise **stalls at `Y = 140` for two frames and then falls** (6779 `Y 140`,
  6780 `Y 140`, then `vy = +1`). That is the corridor ceiling, not an apex: the same jump from the same speed
  reaches `Y = 93` when it starts one frame later.
* press at 6773 (`x = 440.25`): passes `Y = 140` at `x = 457.75` and keeps rising — so the **ceiling's right
  edge is `x ≈ 457`**, and the distance from there to the face is 10 px = **4 frames at 40 px/frame**, in which
  the arc can descend from 140 to 126 at 3–4 px/frame. It arrives at the face **one pixel too high**:

```
  6783  129   465.2500   40  129   -4  1      <- 0.5 px from the face, still 2 px above the lane edge
  6784  129   466.7500    0  126   -4  1      <- contact: vx crushed to 0 at Y = 126
  6785  129   466.7500    0  123   -3  1
  ...
  6797   65   471.0625   10   97   -1  1      <- depenetration *upwards*, 1 px/frame
  6807   65   480.2500   18  112    0  0      <- lands *on top of the column* (surface Y = 112)
```

So the in-lane shot exists but has **sub-pixel margin**: arriving one frame earlier is 3–4 px too high
(blocked by the ceiling three frames before that), and the contact resolution at `Y = 126` is *upward* — it
climbs the column instead of passing. The TAS instead contacts at `Y = 151`, three px into the solid part, and
is resolved *downward* onto the terrace: 28 wedge frames, then 40 frames of re-acceleration (`cap512` at 6843).
That is the 55 frames.

Consequence: **no arc in this window can be clean.** The minimum `wedge` over all 12,915 runs is 12, and every
run with `wedge` ≈ 12–13 is the *top* route (below), not a pass-through. A clean shot would need the lane to be
reachable before `x ≈ 457`, which the ceiling forbids. That is the planner's real result, and it explains why the
`Door.lean` 33-frame floor is not slack but a wall.

## 3. The grids searched

Families (all rewrite only frames 6740…6800+64, everything else is the TAS's own pad):

* **A** in place: `pad[t0 .. t0+hold] = $81`, `A` cleared for 64 frames after, rest untouched.
* **B** runway: `A` cleared on `[ta, t0-1]` (kills the TAS's own jump at 6771), then A.
* **C** runway with `B` held in the run-up *and* in the jump (`$c1`): a negative control — `B` in the air
  **truncates the arc** at `Y = 140`.
* **D** the fast arc: `B` in the run-up and recovery (`$41`), `A+RIGHT` (`$81`) in the air — the fastest arc
  the window can express.

| family | grid | runs | lane entries | best `cross480` | best `cap512` | best `x@6900` | commits |
|---|---|---|---|---|---|---|---|
| A, 2-param | t0 6740–6790 × hold 1–40 | 2040 | 0 | never crosses 480 | — | 474.38 | 0 |
| A, 3-param (+2nd jump) | hold1 {8,16,24} × off2 {24…40} × hold2 {4,8,16,24} | 3060 | 491 | 6822 (+20) | 6841 | 660.06 | 0 (all fault) |
| B, runway | ta {6771,6766,6760} × t0 6772–6800 × hold 1–40 | 3480 | 1758 | 6809 (+7) | 6841 | 661.44 | 0 (all fault 6891–6921) |
| C, `B` in the jump | ta {6755,6771} × t0 6765–6795 × hold 1–40 | 2480 | (see §4) | 6807 (+5) | 6841 | 661.12 | 0 (all fault) |
| **D, fast run-up** | ta 6755 × t0 6770–6792 × hold 1–40 | 920 | 501 | **6807 (+5)** | 6842 | 657.69 | **0** — all 501 fault at **6889** |
| D, slow run-up (`RIGHT`, 24 px/frame) | same | 920 | 151 | 6826 (+24) | 6844 | 658.50 | 0 (all fault 6901) |
| D, arc grouping | t0 6770–6790 × hold 4–40, horizon 6900 | 777 | 462 | — | — | — | 0 (all fault) |
| D + one post-window jump | t0 6773, hold 24, + `A` at 6851–6871 | 15 | 15 | 6807 | 6842 | **686.38** | 0, **9 alive** |

**Family A is structurally dead**: `A` held on the ground makes SMB's `X_Physics` cap the walk at 24 px/frame,
and because `A` stays held for 64 frames after the window the speed never recovers — the run stalls at
`x ≈ 466.9` and never crosses 480. That is why the 2-parameter grid has zero lane entries: the 22-frame window
cannot be reached by pressing A *earlier*, only by changing what the run-up is.

Best commit over all 12,915 runs: **7723** (the baseline). Nothing beat it; the top 501 lane entries all die at
the same frame on the same enemy.

## 4. Where the fast arc ends, and why that is the answer

The D-family best (`t0 = 6773, hold 24`, `lane = cross480 = 6807`) lands on the column top and runs the **high
corridor** at 40 px/frame, `Y = 76 … 112`. It dies at 6889 (`GES = 11`, `x ≈ 657`) — the TAS's tail pads are
tuned for the bottom route, so they walk it into an enemy 45 frames earlier than the TAS's own enemy at 6995.

One **post-window** jump fixes that (frames 6851–6871, hold 8/16/24 — all equivalent, the room is forgiving
there). The route then survives to the end of the emulated horizon:

```
  6886  129   651.3750   40   88   -5  1      <- 40 px/frame in the high corridor
  6918   65   731.3750   40  112    0  0      <- door line (x >= 736) at 6920, i.e. -75 frames vs 6995
  6942   65   787.8750    0  136    4  2      <- WALL: vx -> 0 at x = 787.9
  6954    0   790.6875    3  176    0  0      <- dropped back to the terrace, speed 0
  6970    0   791.0625    0  176    0  0      <- 3+ frames standing still
  7005    0   810.1875   12  159    4  1      <- 810.19 at 7005; the TAS is at 888.63
```

So a faster door crossing is achievable — `door` at **6920 vs 6995**, 75 frames earlier, with a 22-frame-wide
window of jumps that keep it alive — but the high corridor dead-ends at `x ≈ 788`, and the forced drop back to
the terrace puts the player at 790.7 at 6954 with **speed 0**, while the TAS passes 826 there at 40. From 6954
on the top route is behind, and the TAS's tail pads cannot recover it; `commit` is never reached.

### Divergence, measured directly

`--arcs` groups the 777-run grid by its *face footprint* (the recorded `(x, Y_Pos, speed, state)` rows over the
whole 455 → 489 px window) and compares the tails of runs that share one:

* 777 runs → **556 distinct face arcs**; 40 arcs were produced by more than one run; **37 of those 40 produce a
  different tail**.
* Worst case: **13 runs with an identical 40-row arc** (same `x`, same `Y_Pos`, same speed, same state on every
  recorded frame) give `cross480 ∈ {6831, 6840, 6841}`, `x@6900 ∈ [605.88, 635.62]` and `wedge ∈ [37, 49]` —
  **30 px of spread at 6900 from the same trajectory through the face**.

That is the asymmetry in one line: the door is a *shape* problem only up to the face; after the face the same
shape cashes out differently depending on the global frame it happened on. A 75-frame door gain is therefore
*necessary but not sufficient* — the tail has to be re-solved for it.

## 5. Verdict

**Can the door's 55 frames be reduced? Yes, by up to ~75 frames on the door metric (`6920` vs `6995`), and the
reduction does not reach the 7723 commit** — not with any arc in the window, and not with the TAS's own tail
appended. 0 of 12,915 runs commit; the best survives to the door line 75 frames early and is then 79 px and one
full acceleration behind by frame 7005, because the fast route is the *high corridor* and it dead-ends at
`x ≈ 788`.

Corollaries worth keeping:

1. The `Door.lean` 33-frame floor is realised by the TAS's downward resolution, and the only way past it is the
   column top (`Y = 112`), i.e. a different route, not a better arc. The "22-frame exploit window" exists in the
   geometry but its landing place is the column top, not the lane.
2. The lane at the face is reachable with **sub-pixel horizontal margin** (`Y = 126` at `x = 466.75`, contact
   forces `vx = 0`); the ceiling at `Y = 140` covering `x ≤ 457` is what removes the remaining margin. Minimum
   `wedge` over all runs is 12 — no clean pass exists in this window.
3. `B` held in the air truncates the arc (`Y = 140` stall) — a real trap for anyone else searching 4-2 arcs:
   the running jump must be released to `A+RIGHT` in the air, or the arc silently loses 45 px of height.

## 6. What would actually cash the door gain

Only a tail search, not an arc search: take `t0 = 6773, hold 24` plus the 6851–6871 jump, and re-solve frames
6870 → 7723 knowing the player is on the **high corridor** at 40 px/frame with a wall at `x ≈ 788` that has to be
met with a controlled drop (the TAS's own pads drop him at 6954 at speed 0; a drop 20 px earlier, at 40 px/frame,
lands on the terrace ~4 frames earlier and *with* speed). That is a 850-frame search with a new intermediate
event — "on the column top, `Y ≤ 127`" at 6807 — which is exactly the kind of re-anchoring the `resync42` sweep
(13,202 tail re-anchorings, 0 commits) could not produce, because it re-anchored *positions* while keeping the
TAS's bottom-route pads. The event to target is the drop off the high corridor at `x ∈ [700, 790]`.

## 7. Reproduce

```bash
python tools/route/arc42.py --bench                       # baseline: commit 7723, cross480 6802, wedge 28
python tools/route/arc42.py --family d --ta 6755 --t0 6770 6792 --hold 1 40 --top 5
python tools/route/arc42.py --family d --runpad 1 --ta 6755 --t0 6770 6792 --hold 1 40
python tools/route/arc42.py --arcs --ta 6755 --t0 6770 6790 --hold 4 40        # tail divergence
python tools/route/arc42.py --family d --ta 6755 --t0 6773 6773 --hold 1 1 --third \
       --hold1 24 --off2 89 94 99 104 109 --hold2 8 16 24                      # the survivable top route
python tools/route/arc42.py --trace 6773 24 --family d --ta 6755 --trace-second 109 24 --lo 6880 --hi 7005
python tools/route/arc42.py --trace 6772 24 --family d --ta 6755 --lo 6776 --hi 6805   # the ceiling at 140
```

`--trace` prints the same columns as `.cache/trace42_full.csv` (`frame, pad, x, vx, Y_Pos, vy, state, GES,
World`), so any run here can be diffed against the TAS trace directly.
