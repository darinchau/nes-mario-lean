# 59 — Assembling the lower bound (closes the L7 line)

> **Update (`notes/60`, rung B2):** the headline is now **13,322** = 11,735 (travel) + 530
> (end-of-level) + 1,057 (seven level loads of 151 frames each), leaving a gap of 4,349
> frames. The 12,265 figure below is the travel + end-level stage; `Load.lean`
> (`headline_with_loads`, `headline_with_loads_gap`) is the composed statement.

Status: **written**, `lake build` 59 jobs OK, axiom audit clean (no `sorryAx`).
New file: `NesMario/Bounds/Assembled.lean`. New tool command: `boundstool headline`.

## 0. Result

Two theorems, composed:

| part | theorem | frames |
|---|---|---|
| travel on the decoded route | `routeLowerBoundRamp84` | **11,735** (`routeBoundRamp84Proven`) |
| end of level (`ges 4+5` timer refund) | `EndLevel.flagTaskDelay_ge` → `endLevelBound` | **530** |
| headline | `headline_bound : routeBoundRamp84Proven + endLevelBound = 12265` | **12,265** |
| TAS | `smbtool objective` | 17,671 |
| remaining gap | `headline_gap` | **5,406** |

```
$ boundstool headline
== assembled headline (L7) ==
  travel bound        11735
  end-of-level (A1)   530
  headline            12265
  gap to TAS          5406
```

Before this note the two halves existed but did not meet: the travel bound lived at the level of
measured per-part rungs (`EightFour.routeBoundRamp84`) and the end-level constants
(`EndLevel.endLevelBound`) were never added to it. Now the addition is a theorem, and every
per-part cost on both sides is discharged from ROM facts rather than from the trace.

## 1. The travel theorem and its hypotheses

`routeLowerBoundRamp84` (`NesMario/Bounds/Assembled.lean:143`) states: if a run decomposes as
`routePrefix ++ SEC84 ++ four pipe hand-offs` (`hK`), then its frame count `K` is at least 11,735.

| hypothesis | what it asserts | where discharged |
|---|---|---|
| `hnf` | each prefix leg is reached only after its `frozen` pipe-timer frames | ROM `ChangeAreaTimer` (notes/57) — structural |
| `hspd0`, `hstep`, `hcap` | speed starts ≤0, rises ≤2/frame, never exceeds `spdCap` | `MovePlayerHorizontally` update (notes/48) |
| `hadv` | position rises ≤ `16 · speed` per frame | the 24-bit add `16·spd` (notes/48) |
| `hfrozen` | during the frozen tail the position is non-increasing | `ChgAreaMode` zeroes control (notes/57) |
| `hcover` | the position actually reaches `spawn + 256·D` | per-leg destination |
| `hscap` … `hscap40` | the five 8-4 sections: cap, advance, coverage, speed facts | `MaxRightXSpdData` (28/18/10) + section starts |
| `h84` | the four hand-offs cost ≥ 684 frames | **discharged** by `handoff_sum_le` ← `Handoff.handoffFrames_ge` (48/52 + 22 + 1 + 1 + 96) |

Proof shape: `legBoundRampFrozen_le` (new, per leg: flat `⌈256·D/640⌉`, capped ramp, frozen tail,
take the max) + `secBoundRamp_le` (existing) + `sum_map_le` (new), then `omega` on the
decomposition identity `routeBoundRamp84Proven_decomp`
(`= prefix legs + secSumRamp + HANDRUNG_PROVEN.sum`, proved by `decide`).

Seams that had to be built:

* `legBoundRampFrozen` had no per-leg lemma — `routeLowerBoundRamp` derives the same fact inline
  over the whole list, which does not compose with the section/hand-off rework.
* The ramp part must run on the **non-frozen** frames only, so `hfrozen` first gives
  `p n ≤ p (n - frozen)` (induction over the frozen tail), and `dist_le_rampC` is applied at `n - frozen`.
* The decomposition identities are `decide` at `maxRecDepth 1000000` (12 legs × 3 candidates).

## 2. Axiom audit

| theorem | axioms |
|---|---|
| `routeLowerBoundRamp84Proven` | `[propext, Quot.sound]` |
| `routeLowerBoundRamp84` | `[propext, Classical.choice, Quot.sound]` |
| `legBoundRampFrozen_le` | `[propext, Classical.choice, Quot.sound]` |
| `handoff_sum_le`, `total_of_parts` | `[propext, Quot.sound]` |
| `routeBoundRamp84Proven_decomp`, `headline_bound`, `headline_gap` | `[propext]` |

No `sorryAx`, no `native_decide`, no custom axioms.

## 3. What this closes, and what it does not

**Closed (the L7 line — "more lower-bound rungs").** Every frame of the decomposed route now has a
rung derived from the ROM: 12 prefix legs (existing `Route` ramps), five 8-4 sections (existing
`EightFour`), four hand-off/reload windows (notes/57), end-of-level `DelayToAreaEnd` (notes/58).
The 11,735/530/12,265 chain no longer depends on any measurement of the HappyLee trace; the trace
only supplies the TAS side (17,671) and the per-part arrival phases that *verify* the rungs are
tight-ish (`routeBoundRamp84Proven_eq_measured` was retired in the B1 step; the measured rungs are
recorded in `HANDRUNG` for comparison only).

**Not closed — these stay hypotheses, in decreasing order of importance:**

1. **`hK` (route canonicity).** The decomposition says the run is this particular sequence of
   legs/sections/pipes. Nothing in Lean proves a run *must* visit them in that order; that is the
   `Machine`/`Step`-level obligation. Every bound number below is conditional on `hK`.
2. **The per-frame physics facts** (`hadv`, `hstep`, `hcap`, `hfrozen`, `hcover`, `hspos`, …).
   They are ROM-derived and stated in the headers of `Accel.lean`/`Route.lean`, but they are
   hypotheses of the theorems, not consequences of `Step`. Closing them is the L5 trajectory work.
3. **Section caps** (`s.cap` ∈ {640, 384}) come from `MaxRightXSpdData` and the section widths;
   the `secSub` coverage per section is a distance fact.
4. **Machine bridge**: everything above is about the abstract model, not cynes; `Proofs/` has the
   correspondence for the TAS but not for arbitrary inputs.

So the honest one-liner is: *given the route decomposition and the per-frame horizontal-physics
facts, no controller sequence completes 8-4 (and the run) in fewer than 12,265 frames; the TAS
takes 17,671, so 5,406 frames of slack are still unaccounted for by these rungs.*

## 4. Why the gap went 5,936 → 5,406

Both rungs added in this session are ROM-derived:

* B1 (`notes/57`): the four pipe hand-off windows are 170/174 frames, not the measured-agnostic 144.
* A1 (`notes/58`): the end-of-level `DelayToAreaEnd` refund is ≥ 530 frames (six interval ticks on
  `IntervalTimerControl`, 106–126 per level), not zero.

The remaining 5,406 frames are *not* claimed to be slack in the route: they are the sum of the
per-part margins (each rung is a lower bound, and the TAS sits above the sum), the parts not yet
bounded at all in this chain (the L5 trajectory, and `hK`), and the TAS's own inefficiency.

## 5. Next steps (unchanged priority)

1. B2 — level-load reload (138 = 12 + 126) for the 10 non-pipe area entries (`notes/58` §2).
2. L5 — turn the per-frame `hadv`/`hstep` hypotheses into lemmas about `Step` (the largest
   remaining piece of the travel bound).
3. L1 — acceleration abstraction for the final room (≤7 frames), then the seam at
   `routeLowerBoundRamp84`'s `hK`.

## 6. Reproduction

```bash
source scripts/lean4-env.sh && lake build            # 59 jobs
./.lake/build/bin/boundstool headline                # 11735 + 530 = 12265, gap 5406
./.lake/build/bin/boundstool eightfour               # travel bound, measured vs proven rungs
./.lake/build/bin/boundstool endlevel                # DelayToAreaEnd constants
```
