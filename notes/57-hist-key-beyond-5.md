# 57 — A coarser key (`hist`) and the cost of the fifth frame

Status: `hist` key landed (EXPERIMENTAL, **endgame-local** — see the correction below and notes/58).
`pad2` re-proved M≤5 and `hist` M≤4 from clean output dirs; both frontier tables below are from
those clean runs.

> **Correction (notes/58).** The `hist` fuzz evidence below is all from the last 32 frames. Run
> movie-wide (`keycheck --mode full`), `hist` diverges in 10/200 pairs at k=6 (first at frame
> 17545) because engine subroutines 3/4/5/7/8 skip the `$B104` rewrite and `SaveAB $AF67` then copies
> the stale `$000A` into the kept `$000D`. Use `dir` (`keep32` + drop `$000B/$000C` only) outside the
> final room: it passes movie-wide at the same depth-2 frontier as `hist`.
Scope: `tools/endgame/{common,bfs2,keycheck,alphabet}.py`, extends `notes/56-sound-pad-echo-key.md`.

## TL;DR

* `notes/56` fixed the key by keeping `$074A & 0x30`. The same audit applies one byte down the
  RAM map: `$000A/$000B/$000C` (`A_B_Buttons`, `Up_Down_Buttons`, `Left_Right_Buttons`) are
  **rewritten from the fresh `$06FC` by `$B107-$B117` before anything reads them**, so their
  boundary values are as dead as `$06FC` itself. Zeroing them (`masked_key_hist`) shrinks the
  reachable sets by ~70 % at depth 3 and cuts the M=4 level work several-fold.
* `$000D/$000E/$000F` (`Previous*`) are *not* dead in the same way: they are written from the fresh
  pad at `SaveAB $AF69`, so after one frame they are a pure function of the pad we already mask —
  **but the copy that sits in the state on entry to the next frame is read by the jump/press logic
  before `SaveAB` overwrites it**. Dropping `$000D` too (`hist_prev`) diverges within 4 frames.
  The pair (`hist` passes, `hist_prev` fails) is a controlled experiment that confirms the
  read-before-write reading of the disassembly rather than assuming it.
* Evidence, `tools/endgame/keycheck.py --mode fuzz` (`merged` = pairs with identical key,
  `diverged` = those that then behave differently), 60 pairs per cell, `--seed 1`:

  | key | k=4 | k=6 | k=8 | k=12 |
  |---|---|---|---|---|
  | `legacy` (notes/47 mask, `$074A` zeroed) | 14 | 13 | 11 | 11 |
  | `keep32` (notes/56 fix) | 0 | 0 | 0 | 0 |
  | `hist` (`$000A-$000C` also dropped) | **0** | **0** | **0** | **0** |
  | `hist_prev` (`$000D` also dropped) | 3 | 0 | 1 | 2 |

  A wider run (`--k 8 --samples 160 --seed 2`) gives `hist` 0/160 and `hist_prev` 2/160. The
  negative control is therefore *low-rate*: a single `hist_prev` zero at one horizon (k=6) is noise,
  and the power of the test is the aggregate, i.e. `hist_prev` fires in 8 of 300 pairs across the
  five runs while `hist` fires in 0 of 300. Read `hist`'s zeros as "over-merge rate below ~1 % per
  pair at these horizons", not as a proof; the disassembly argument in §1 is the actual reason to
  believe it, and `pad2` is the certificate. `control` additionally asserts that each plan's byte
  set is exactly the mask the key applies, so key and test cannot drift apart.
* BFS frontier with the sound key vs `hist` (same window, same emulator):

  | depth `d` | `|R_d|` pad2 | `|R_d|` hist | ratio |
  |---|---|---|---|
  | 1 | 256 | 256 | 1.00 |
  | 2 | 8 608 | 5 280 | 0.61 |
  | 3 | 58 944 | 20 032 | 0.34 |

  Each `M` starts from `root = A - M` (`bfs2.run`), so the same `d` is a *different* level for a
  different `M`: at `d=2` the bases `A-4` and `A-5` give 8 608 and 8 512 for `pad2` (0.99×), which
  is real state difference, not nondeterminism. Compare `|R_d|` only at equal `M`.
* **The certificate at 5 frames** (`pad2`, clean dir, `.cache/endgame/logs/m5_pad2_verify.log`):
  `M=5 PROVED` in 1 740 s — depth 3 `2 179 072 → 58 944`, terminal `15 089 664 → 189 632 distinct`,
  `0 goal`, `x24max = 1 229 456`. So the last **5** frames of the TAS are optimal with no prune and
  no echo assumption. Frontier growth `|R_d|` = 256, 8 608, 58 944, 189 632 → ×33.6, ×6.85, ×3.22;
  at the measured 10.3 k exp/s that projects `cost(6) = 65.9 M ≈ 1.8 h` and `cost(7) ≈ 220 M ≈ 6 h`.
  `hist`'s 0.34× frontier is what moves those walls, with `pad2` re-run at the same `M` as the
  certificate.

  The ratio *shrinks with depth*, which is why this matters for 5+ frames: the frontier is mostly
  pairs of paths that differ only in the pad pressed on the last frame or two.
* **Measured dead end:** pad redundancy inside one level is zero. `tools/endgame/alphabet.py` runs
  all 256 pads for one frame from sampled states: all 256 successors are distinct at every sampled
  frame, and every pad bit changes the successor in 100 % of `(p, p^bit)` pairs. The 65 536 → 8 608
  collapse at depth 2 is *path convergence*, not "most pads do nothing". So alphabet quotienting
  (one representative per successor class) buys nothing here — do not spend time on it.

## 1. Why `$000A-$000C` are dead

`PlayerCtrlRoutine` (`$B0E6`) recomputes the three button-history bytes from the freshly read pad
every frame:

```
$B107  lda $06FC            ; SavedJoypad1Bits, written by ReadJoypads this same frame
$B109  and #%11000000       ; A|B
$B10B  sta $000A            ; A_B_Buttons
$B10D  lda $06FD ...        ; (player 2 path, $074B/$06FD pair)
$B112  sta $000D            ; PreviousA_B_Buttons
$B117  sta $0006            ; A_B_Buttons copy used by the jump table
```

Order inside `NMI ($8082-$8181)`: `ReadJoypads ($80E7)` → ... → `GameCoreRoutine ($AEEE)` →
`PlayerCtrlRoutine ($B0E6)` → `SaveAB ($AF69)` → next frame. `ReadJoypads` rewrites `$06FC/$06FD`
unconditionally (`$8E7B sta SavedJoypad1Bits,x`), so at the *start* of a frame the history bytes
hold the previous frame's pad; by the time the jump logic reads them they hold the current pad.
Whatever was in `$000A-$000C` when the frame started is overwritten before any read, and both BFS
halves are given the *same* pad, so those bytes cannot separate their futures.

`$000D`/`$000E`/`$000F` differ: they are the "previous" copy *at frame start*, and the press
detection (`A_B_Buttons & ~PreviousA_B_Buttons` style tests) reads them before `SaveAB` refreshes
them. Hence `hist` keeps them and `hist_prev` is unsound — confirmed by the fuzz, not just by
reading the listing.

## 2. Cost model, and what "5 frames" actually costs

`bfs2 --m M` explores `M-2` full levels plus a terminal level:

```
cost(M) = Σ_{d=0..M-2} 256·|R_d|        (R_0 = the boundary state)
Δcost(M→M+1) = 256·|R_{M-2}|            (the new depth-(M-1) level)
```

So one more frame costs one *level*, and a level costs `256·|R|`. With the sound key:

| M | dominant term | expansions | measured/predicted |
|---|---|---|---|
| 3 | 256·256 | 65 536 | 19 s |
| 4 | 256·8 608 | 2.2 M | 223 s |
| 5 | 256·58 944 | 15.1 M | ~28 min (running) |
| 6 | 256·\|R_4\| | ≈ 100 M (if ×2.5) | hours |

The growth factor of `|R_d|` is 33.6 (d=1→2) and 6.85 (d=2→3) and it is still falling; if it
settles near 2.5-3, each extra frame multiplies both the frontier and the runtime by that factor
*and* the level count grows linearly, so M=7 is where a single-level time crosses the 100 M
expansion mark (~3 h). `hist` divides every term by the ratio in §0's table (0.61, 0.34, …), which
is exactly the lever that moves the wall one or two frames to the right.

## 3. Levers, ranked by (measured gain) / (proof cost)

1. **Dead-write key coarsening** (this note). Gain: ×2.9 at the depth-3 level, more at depth 4+.
   Proof cost: one read/write audit per byte + the differential fuzz; still empirical, so certify
   with `pad2` and reconnoitre with `hist`.
2. **Predicate terminal level** (`notes/56` §5.5): the last level tests `x24 ≥ A` and stores nothing,
   so it never materialises the leaf set. Already implemented in `bfs2`.
3. **Parallelism**: `--jobs` is linear and already 20/24 cores. It buys time, not reach.
4. **Bit-level liveness for the remaining pad echo**: `$074A` bits 0-3, 6-7 are already dropped.
   Nothing left there; `$074B` is symmetric.
5. **Σframe projection key** (Lean model): coarsen the key by the *sum* over the window instead of
   the full state. Unproven for this ROM; would need the projection to be a congruence.
6. **Alphabet quotienting**: measured, no headroom (§0). Skip.

The realistic route past 5 frames is (1)+(3): keep `hist` for search, re-run the same `M` with
`pad2` for the certificate, and let the shrunk frontier pay for the next frame. Going past 7 wants a
different idea (goal-side reachability under invertible transitions, or a proof that the frontier
growth saturates because the final room's geometry bounds the distinct player states).

## 4. Reproduce

```bash
# key semantics, one byte at a time (control is deterministic, fuzz is seeded)
python tools/endgame/keycheck.py --mode control
python tools/endgame/keycheck.py --mode fuzz --k 6 --samples 80 --jobs 8

# frontier comparison
python tools/endgame/bfs2.py --m 4 --key pad2      # 244 s, |R_2|=8608, |R_3|=58688
python tools/endgame/bfs2.py --m 4 --key hist      #      |R_2|=5280, |R_3|=20032

# pad redundancy (negative result)
python tools/endgame/alphabet.py --samples 8 --jobs 8
```

## 5. Rules for resumed search

* **A checkpoint is a cache of a key, not just of an emulator.** `bfs2` writes `key.json` next to
  its levels (`{key, ver, fingerprint, A, window}`) and refuses to resume a directory whose
  fingerprint or version differs; the terminal `.part` tag carries `ver` + fingerprint too. Before
  this, `hist_v1`'s `m4_d2` had been written by a pre-fix `keep` definition and was silently
  resumed by the next run. The `hist` numbers in §0 are from clean dirs and reproduce
  (`|R_2| = 5 280` at both base `A-3` and `A-4`).
* **Compare `|R_d|` only at equal `M`.** `root = A - M` (`bfs2.run`), so the base frame moves with
  `M`: `pad2` gives 8 608 at base `A-4` and 8 512 at base `A-5`. That 1 % delta is state, not noise.
* A `PROVED` line means "no route to `$A` in `M` frames under the key" — for `pad2` that is a
  certificate, for `hist` it is a reconnaissance result until §6's last bullet is closed.

## 6. Pending

* `hist --m 5` for the wall-clock comparison at equal `jobs` (expect ~0.3× the 1 740 s `pad2`
  terminal), then `pad2 --m 6`: 65.9 M expansions, ~1.8 h, with the M=5 part caches already warm.
* `hist` needs either a proof that `$000A-$000C` are recomputed on every path that reads them, or a
  much wider fuzz (outside the final room, all animation states) before it can carry a PROVED label.
