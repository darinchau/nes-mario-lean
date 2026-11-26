# 94 — All inputs on the ground/swim update; whole-frame coverage still open

**Target:** bound the movement of every controller sequence from the frame-16719 entry **through first room-4 pipe contact**. It is enough to rule out a successful contact on any prefix of length at most 695. A bound on *all future frames*, with no room or horizon restriction, is false: play the first 696 movie frames from that entry, then hold `0x41` (B+Right). At elapsed frame 898 the area is castle (`$074e = 3`) and `$57 = 25 > 24`. This is a controller-only emulator witness to the unscoped claim, **not** a faster water room.

## What Lean proves

`NesMario/Endgame/Room4WaterStep.lean` models one normal water movement update on five fields: speed pair `$57:$0705`, cached absolute speed `$0700`, facing `$33`, moving direction `$45`, and running flag `$0703`. The entry tuple is `(0,0,1,0,0)`. Its `Input` admits arbitrary eight-bit pad and collision bytes, ground or swim, L/R suppression, a post-move horizontal arrest, and an idle frame. This over-approximates the **choices within the transcribed routines**; it is not an over-approximation theorem about the whole processor.

- `prefix_bounds`: for every finite sequence of these choices from that tuple, the cap, gain and skid inequalities of note 93 hold, including 304 and 456 on the first two moves. The running flag remains zero, the cached magnitude is at most 24, and the signed speed byte stays within ±24. Crucially, the cached magnitude need not equal the current magnitude at integer speed zero: `$df6d` can clear just `$57` after `$b620` has set `$0700`.
- `bounds_of_paths`: for a full-state trace `m`, if the projection at entry agrees and each successive pair is related by `update`, then `FrameBounds m n`. The projection uses the actual RAM accessors; the conclusion uses the actual natural-number quantities of note 93, not wrapped 16-bit addition. This removes the numerical hypotheses, **not** the frame-simulation hypothesis.
- Trust: `bv_decide` checks bit-vector unsatisfiability certificates using Lean's native evaluator. In this toolchain `#print axioms NesMario.Room4WaterStep.bounds_of_paths` reports native certificate-evaluation axioms in addition to `propext`, `Classical.choice`, `Quot.sound`. No `sorry` or user-postulated machine lemma.

## What a proof of coverage still has to show

`NesMario.step` runs the processor to a video-frame boundary, not to the return of a movement routine. The arithmetic proof starts with normal water mode, ground/swim dispatch (`$b34e`), physics and facing updates (`$b51c..$b58b`, `$b58f..$b5cb`, `$b361` / `$b3aa`), friction (`$b5cc..$b623`), then direction update (`$b141..$b14a`) and optional integer-speed zeroing (`$b02c` / `$df6d`). It does not establish that dispatch and ordering, or preservation of the projected bytes by the rest of the frame. Injury/size changes, pause, collisions, and the contact frame cannot be excluded merely by asserting that the player is in water. For the intended theorem one needs to prove coverage on reachable prefixes through contact (or bound other reachable paths directly). Measurements cannot discharge the universal quantifier. The separate position ledger and live-cell obligations are unchanged.

## Reproduction

```
lake build NesMario.All
python tools/vram/room4_water_paths.py .cache/room4-paths.txt
lake env lean --run tools/vram/WaterPathGate.lean .cache/room4-paths.txt
```

The Python driver restores the exact movie state before each single-byte alternative at each of the first 30 movie prefixes; it also records all 696 unmodified movie transitions through the contact frame. The Lean gate accepts all 7,730 distinct observations among those 8,376 transitions using the **same `update`** as the theorem. It checks entire projected tuples, not only inequalities. Deduplication is only for repeated input/output observations, not for extending search from merged machine states. The driver also reproduces the post-exit witness above. This does not exhaust multi-frame controller branches.
