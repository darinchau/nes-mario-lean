# 58 — Key soundness is region-local: a full-run audit, and the `dir` key

Status: `keycheck --mode full` landed; `keep32` and `dir` pass movie-wide, `hist` is measured
unsound outside the final room. Companion to notes/56 (the `$074A` fix) and notes/57 (the `hist`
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
| `keep32` | 0/300 | the notes/56 key is fine outside the endgame |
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

Attribution is unambiguous: `$000A` (`A_B_Buttons`) is the live byte; `$000B`/`$000C` are dead
(`drop_ud`/`drop_lr` clean). `hist` fails exactly when `$000A` is perturbed.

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
while the full-run fuzz fails — the property is **region-local**, and notes/57's `hist` numbers are
only valid there.

## 5. The `dir` key

`common.masked_key_dir` = `keep32` + drop `$000B/$000C` only. It keeps `$000A` and `$000D` (the
pair that can go stale together), drops the two directional copies that have no `Save*` propagator.

* Full-run fuzz: `0/200` at `k=6` over `[200, 17800)`, `0/300` at `k=4` over `[1000, 6000)`.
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

1. **Validate the key in the region you search, with the plans that mirror it.** A key that is
   sound at the endgame can be unsound 300 frames earlier (`hist`, frame 17545), and a key that is
   sound 13 000 frames earlier can still be unsound at the endgame (the pre-notes/56 mask). The
   tool now does both in one command.
2. **Prefer keys whose dropped bytes have no propagator.** `$06FC` is safe because `ReadJoypads`
   rewrites it before every reader *and* nothing copies it into a kept byte; `$000B/$000C` are safe
   for the same reason; `$000A` is not, because `SaveAB` copies it into the kept `$000D`.
3. **The cost model is one frame = `256 * |R_{m-2}|`.** Keys only move that constant. The BFS
   frontier for 6 frames is ~15 M (depth 4) + 256·|R_4| (~48 M) at `pad2`, and `hist`/`dir` scale
   it by the same 0.34x they showed at depth 3 if the frontier ratio holds.
4. **Region-local keys are still worth having**: `hist` gives a 0.34x frontier in the last 32
   frames even though it cannot be used 300 frames earlier; use it as a *recon* key inside the
   room, and `pad2` as the certificate.
