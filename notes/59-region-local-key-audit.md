# 59 — Key soundness is region-local: a full-run audit, and the `dir` key

Status: `keycheck --mode full` landed; `keep32` and `dir` pass movie-wide, `hist` is measured
unsound outside the final room. Companion to notes/57 (the `$074A` fix) and notes/58 (the `hist`
key and the 5-frame proof).

## 1. Why the old fuzz was not enough

`keycheck --mode fuzz` / `control` only ever sampled `$0700-$074A` in frames `A-32 .. A` — the
final room. That is the region where `bfs2` used the key, so it was the right *local* test: a key
only has to be sound where it is used. It says nothing about running the same key elsewhere, and
the plan for 6, 8, 12 frames moves the window backwards (`root = A - M`), out of that room.

So the question "can this be generalised?" splits in two:

1. *Is the key still sound when the window moves?* — a measurement, not a proof: sample the whole
   run, perturb exactly what the key drops, play forward, compare.
2. *Does the frontier still shrink?* — the BFS numbers.

`hist` was the test case: it was designed for the endgame and had no evidence anywhere else.

## 2. Tool

`tools/endgame/keycheck.py --mode full --lo L --hi H --k K --samples N --keys ...`

* Replays the movie once into a grid of checkpoints every 1000 frames (`.cache/endgame/keycheck/
  grid_1000.npz`), then materialises any sampled frame by replaying <= 1000 frames from its grid
  point. Verified against `common.window` on the overlapping frames: **0/33 RAM mismatches** over
  `17835..17867`, so the grid reproduces the movie state exactly.
* Writes the sampled states to one npz, workers load it into a plain dict (a savestate is 13 574
  bytes), so a 200-frame sample costs ~2.7 MB per worker and no pickle of states in the job list.
* `--keys` selects plans; `all` adds the per-byte attribution plans `drop_ab`, `drop_ud`,
  `drop_lr`, and the candidate `dir`. Each plan is *defined by* the offsets the production key
  masks (`PLANS` in `keycheck.py`), so the perturbation cannot drift from the key.

## 3. Results

`k=4`, window `[1000, 6000)` — the early game (1-1 / 1-2), 300 pairs per key:

| key | diverged | note |
|---|---|---|
| `legacy` | 40/300 | still very unsound, as expected |
| `keep32` | 0/300 | the notes/57 key is fine outside the endgame |
| `hist` | 6/300 | first at frame 1010 |
| `drop_ab` | 6/300 | same frames as `hist` |
| `drop_ud` | 0/300 | |
| `drop_lr` | 0/300 | |

`k=6`, window `[200, 17800)` — the whole run, 200 pairs:

| key | diverged | note |
|---|---|---|
| `keep32` | 0/200 | |
| `dir` | 0/200 | new candidate (below) |
| `hist` | 10/200 | first at frame 17545 — *not* only the early game |

Campaign totals for the two keys that matter (all `--mode full`, window `[200, 17800)`, distinct
seeds):

| key | k=4 | k=6 | k=8 | k=12 | total |
|---|---|---|---|---|---|
| `keep32` | 300 | 200 | 300 | 150 | **0 / 950** |
| `dir` | 300 | 200 | 300 | 150 | **0 / 950** |
| `hist` | 300 (+6 early) | 200 (+10) | — | 150 (+4) | 20 diverged |

Attribution is unambiguous: `$000A` (`A_B_Buttons`) is the live byte; `$000B`/`$000C` are dead
(`drop_ud`/`drop_lr` clean). `hist` fails exactly when `$000A` is perturbed.

`--mode frontier`, sampling the actual BFS level `bfs2/dir_v1/m5_d3.npz` (297/20 032 states,
`frame0 = 17862`, `k=12`): `dir`, `keep32`, `hist`, `hist_prev` all **0/300**; `legacy` 14/300.
The frontier is inside the final room, so the endgame-local `hist`/`hist_prev` are fine *there* —
the point of the mode is that a claim about a BFS level is tested on that level's states, not on
random movie states.

## 4. Mechanism: why `$000A` is live early and not at the end

Frame order: `ReadJoypads $8E5C` writes `$06FC/$06FD` and `$074A`; `PlayerCtrlRoutine $B101` then
does

```
b104: ad fc 06   SaveJoyp  lda SavedJoypad1Bits   ; maybe zeroed at $B101 by ChkYBounds
b107: 29 c0               and #%11000000
b109: 85 0a               sta A_B_Buttons         ; $000A
b10b: ...                 (same for $000C left/right, $000B up/down)
```

and at the end of `GameCoreRoutine`, `$AF61 jmp SaveAB`:

```
af67: a5 0a   SaveAB  lda A_B_Buttons
af69: 85 0d           sta PreviousA_B_Buttons   ; $000D
```

When `GameEngineSubroutine ($000E)` is one of the non-player-control routines (3/4/5/7/8: pipe,
death, end-of-level, area entrance, ...) `PlayerCtrlRoutine` is not called, so `$000A` is *stale* —
and `SaveAB` copies that stale byte into `$000D`, which the key **keeps**. The key therefore stops
being a congruence: two merged states stay merged in `$000A` but their `$000D` diverges.

Deterministic repro (`.cache/endgame/abrepro.py`, forcing `$000A = 0x00` vs `0xC0`):

```
frame 1010 pads [0, 92, 0, 0]  root: ges=07 ... 
   after 1..4 of 4 frames: 2 bytes differ  [('000A', 0, 192), ('000D', 0, 192)]
frame 3802 pads [0, 222, 2, 218]  root: ges=03 ...
   after 1..4 of 4 frames: 2 bytes differ  [('000A', 0, 192), ('000D', 0, 192)]
frame 2768 (ges=08) ...
   after 1..4 of 4 frames: 0 bytes differ
```

Only the two A/B copies differ; no gameplay byte changes. So the `hist` over-merge is *benign for
these horizons* but the key is still wrong: it merges states that its own state vector can tell
apart, which is the definition of an unsound dedupe for a BFS that keeps `$000D`.

The final room is special: over `17835..17867` every sampled root has `GameEngineSubroutine = 0`
(the player is walking to the axe), `PlayerCtrlRoutine` runs every frame, so `$000A-$000C` are
rewritten from the fresh pad before anything reads them. That is why the endgame fuzz passes 300/300
while the full-run fuzz fails — the property is **region-local**, and notes/58's `hist` numbers are
only valid there.

## 5. The `dir` key

`common.masked_key_dir` = `keep32` + drop `$000B/$000C` only. It keeps `$000A` and `$000D` (the
pair that can go stale together), drops the two directional copies that have no `Save*` propagator.

* Full-run fuzz: `0/200` at `k=6` over `[200, 17800)`, `0/300` at `k=4` over `[1000, 6000)`,
  `0/300` at `k=8` (seeds 11, 12), `0/150` at `k=12`; frontier fuzz `0/300` on `m5_d3` at `k=12`.
  Combined: **950 movie-wide pairs and 300 frontier pairs, 0 divergences, `k <= 12`**.
* It is the candidate that can be used *away* from the final room, which is what 6+ frames need.

Endgame frontier for `dir` vs `keep32`/`hist` (`bfs2 --m 4`, same window, base `A-4`):

| key | `|R_2|` | `|R_3|` | `|R_3|` / pad2 | log |
|---|---|---|---|---|
| `pad2` | 8 608 | 58 688 | 1.00 | `m4_pad2_exact.log` |
| `hist` | 5 280 | 20 032 | 0.34 | `m4_hist_clean.log` |
| `dir` | 5 280 | **20 032** | **0.34** | `m4_dir.log` |

So the movie-wide-sound key reaches *exactly* the same frontier as the endgame-only one — the
dedupe gain comes entirely from `$000B/$000C`, and keeping `$000A/$000D` costs nothing here. `dir`
therefore replaces `hist` everywhere: same speed, no region restriction. `bfs2 --m 4 --key dir`
PROVED in 799 s under a loaded machine (the terminal level ran at 1 800 exp/s against 10 300
idle, so the wall-clock is machine-bound, not key-bound).

## 6. What this means for 5, 6, 12 frames

### Measured ladder so far

| key | `M` | `|R_2|` | `|R_3|` | `|R_4|` | `|R_5|` | terminal | verdict |
|---|---|---|---|---|---|---|---|
| `pad2` | 5 | 8512 | 58 944 | 189 632 | — | 15.1 M | PROVED, 1740 s |
| `pad2` | 6 | 8416 | 59 840 | 189 184 | **503 680** | 48.4 M | **PROVED, 3148 s** |
| `dir` | 4 | 5280 | 20 032 | — | — | 1.35 M | PROVED, 799 s |
| `dir` | 5 | 4928 | 20 032 | **59 328** | — | 5.13 M | **PROVED, 2558 s** |
| `dir` | 6 | 4576 | 19 904 | 58 880 | **149 888** | 15.07 M | **PROVED, 3003 s** |
| `dir` | 7 | 4928 | 20 032 | 57 728 | 144 768 | 37.06 M | **PROVED, 5177 s** |

The `dir`/`pad2` frontier ratio is 0.34 at depth 3, 0.31 at depth 4 and **0.30 at depth 5**
(149 888 vs 503 680) and `|R_6|(dir) = 338 080` at `M=7`. The advantage grows with depth rather
than saturating, which is the whole argument for using it: the extra frames cost
`256·|R_{m-2}|`, and the coarser-but-sound key multiplies that term by ~0.30.

`dir` is now 3.5x cheaper in terminal level than `pad2` at the same horizon (`M=7`: 37.1 M vs
~129 M projected), while keeping the frontier 3.3x smaller.

### Projection

`cost(M) = 256·Σ_{d=0}^{M-2} |R_d|`, so each extra frame adds `256·|R_{m-2}|`. With the measured
ratios (`|R_4|(dir) = 0.31·|R_4|(pad2)`, `|R_3| ≈ 20 k`) and ~7.4 k expansions/s under load
(10.3 k idle):

| `M` | key | one more frame costs | wall clock | status |
|---|---|---|---|---|
| 5 | `dir` | — | 43 min | **PROVED** |
| 6 | `dir` | 15.1 M (terminal) + 6.4 M | 50 min | **PROVED** |
| 6 | `pad2` | 48.4 M (terminal) + 17.8 M | 53 min + 2 h lost parts | **PROVED** |
| 7 | `dir` | ~37 M (terminal) + 21.6 M | ~2.5 h | running (`m7_dir_night.log`) |
| 8 | `dir` | ~0.31·256·`|R_6|(pad2)` ~ 100 M | ~4-5 h | overnight, if 7 holds |
| 7 | `pad2` | 129 M (terminal) + 66 M | ~7.5 h | **running** (`m7_pad2_cert.log`) |

Every one of those numbers is a floor set by the emulator, not by the search: the BFS visits each
frontier state once per pad, so 10 k expansions/s is `24` cores × `~430` emulated frames/s/core.

### Techniques, in the order they paid off

1. **Validate the key in the region you search, with the plans that mirror it** (this note). A key
   that is sound at the endgame can be unsound 300 frames earlier (`hist`, frame 17545), and a key
   that is sound 13 000 frames earlier can still be unsound at the endgame (the pre-notes/57 mask).
   `keycheck` now does control, in-room fuzz, movie-wide fuzz and frontier fuzz in one tool.
2. **Prefer keys whose dropped bytes have no propagator.** `$06FC` is safe because `ReadJoypads`
   rewrites it before every reader *and* nothing copies it into a kept byte. `$000B/$000C` are safe
   for the same reason. `$000A` is not, because `SaveAB $AF67` copies it into the kept `$000D`.
3. **Certify with the assumption-free key, recon with the coarse one.** `pad2` results are
   certificates (`$074A` fix is the only non-trivial assumption, and it is a proven write-before-read
   relation); `dir` results are evidence-backed with 950 movie-wide pairs + 300 frontier pairs at
   `k ≤ 12`. If a 7-frame `dir` run finds a faster line, re-proving just that level with `pad2`
   costs 3x the compute of the level, not of the whole ladder.
4. **Predicate terminal level** (`bfs2` already): the last level tests `x24 >= A` per successor and
   never materialises a leaf set, which is what makes the terminal level affordable at all.
5. **Resumable per-level, parallel BFS** (`bfs2` already): levels are checkpointed as pad prefixes
   (20 032 × 3 bytes for `m5_d3`), so a run can stop and resume, and the terminal level is split
   into 5912 `.part` caches. A 24-core box is ~10 k expansions/s; that is the wall-clock knob that
   matters more than the key.
6. **Measured dead ends, so nobody repeats them**: pad alphabet has zero redundancy (`alphabet.py`:
   256/256 distinct successors, every bit matters, 8/8 frames); per-bit liveness of the pad echoes
   is fully exploited (only `$074A` bits 4-5 and `$000A/$000D` survive, all in `pad2`); GPU offload is
   not viable tonight — the state is 13 574 bytes and the search is 256-way branching with
   divergent control flow per lane, so a 5090 would be doing a Python-equivalent interpreter with
   random gathers; the honest speedup path is more cores or a lower-level emulator, not SIMD.
7. **Supervise long runs, and fingerprint caches by behaviour.** The first `pad2 --m 6` attempt died
   silently at 4450/5912 terminal parts (`Process SpawnPoolWorker-14:` and nothing else) after
   ~2 h; `sup.sh` now retries and resumes from the `.part` cache. Related trap: a *spec* hash of the
   key (offset lists) invalidated every cache when `dir` was added, so `key_fingerprint` hashes the
   key's outputs on the 33 window states instead — behaviour-compatible refactors keep their
   caches, real changes do not. Both `key.json` rewrites were gated on a fresh level-1
   recomputation matching the 256 cached prefixes byte-for-byte.
8. **`bfs2` keeps the frontier as pad prefixes, not states** (3 bytes/state at depth 3, 5 at depth 5),
   so levels are tiny on disk (20 032 × 3 B) and the trust boundary is the key: a level resumed from
   disk is only as sound as the mask that deduped it. That is why `key.json` sits next to the `.part`
   caches and why `keycheck --mode frontier` exists.

## 7. Night status (2026-11-25)

Both BFS campaigns were restarted once after a silent worker death (`Process SpawnPoolWorker-14:`,
nothing else in the log, at 4450/5912 terminal parts). `sup.sh` retries and resumes; the only real
cost was an hour, because a key-fingerprint change invalidated the `.part` tags (see §6.7). Results
after the restart:

| run | horizon | terminal | distinct | goal | wall | log |
|---|---|---|---|---|---|---|
| `dir` | 7 frames | 37 060 608 | 338 080 | 0 | 5 177 s | `m7_dir_night.log` |
| `dir` | 6 frames | 15 073 280 | 149 888 | 0 | 3 003 s | `m7_dir_night.log` |
| `pad2` | 6 frames | 48 431 104 | 503 680 | 0 | 3 148 s | `m6_pad2_night.log` |
| `pad2` | 7 frames | 129 M projected | — | — | ~7.5 h | `m7_pad2_cert.log` (running) |

The pad2 M=7 certificate was chained behind dir M=7 (`chain.sh`): it resumed M=2..M=6 from
checkpoints, so only the new levels cost anything. Estimated finish ~07:30 local.

Interpretation for "beyond 5 frames": the wall is no longer the key. `|R_d|` grows by ~2.3-3.0x per
frame (dir: 20 032 -> 59 328 -> 149 888 -> 338 080), so each extra frame costs roughly the sum of
all previous levels, which is ~2x the previous frame's cost. 8 frames is ~4-5 h with `dir`,
9 frames ~12-15 h, 10 frames ~2 days; a `pad2` certificate costs 2.5-3x that. A further refinement
that halves the frontier would buy about one extra frame; a sound *prune* would buy more than any
key, but notes/55 measured 96 pruning candidates at 0 goal hits, so the loose prune is not where the
next frame will come from.
