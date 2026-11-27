# Note 100 — A6a: the DP certificate, and the producer's provenance

Status: certificate machinery **formalized and green**; the DP itself still has to be instantiated.

## The producer of `maxDistY` is confirmed

`python tools/endgame/ramp_y.py` (y-aware DP, attested-only floors) prints

```
attested floor segments: 6
   x24  1062912 ..  1062928   y=144
   x24  1067520 ..  1067936   y=144
   x24  1075856 ..  1076496   y=176
   x24  1130256 ..  1130896   y=176
   x24  1152016 ..  1176976   y=128
   x24  1213456 ..  1214736   y=128
first cross (thresh 1228032): 276
final: 1230096   (TAS 1230096)
```

`1230096 - roomEntryX24 (1062912) = 167184 = maxDistY.getD 279 0`, and the DP's final position
equals the TAS's — so `maxDistY` *is* this DP's trajectory, to the subpixel.  Two things follow:

* the envelope in `Room279.lean` is not hand-tuned; it is a DP output whose trajectory the TAS
  attains, which is why there is no slack at `t = 278` (`166544`) and only 112 subpixels to the gate;
* its floor is the **6 attested segments**, not the 11 buffer segments of note 96 §6 — the two are
  the A4 reconciliation task, and `Reach_floor_mono` says what form that task has (the DP's floor
  must be contained in the room's).

Note the threshold subtlety in that output: `accel_abs.THRESH_X24 = 1228032 = roomEntryX24 +
165120`, i.e. `FinalRoom`'s `roomGap`, so its "276" answers a *different* question.  At the axe gap
of `166656` the same trajectory crosses at `t = 279` (`166544 < 166656 ≤ 167184`).

## What is now formalized (`Envelope.lean`, all green)

```
pads8                                   -- [00 01 02 03 40 41 42 43]: lr and B are the only horizontal inputs
stepPads f pads a                       -- pads.map (f a)
run_mem_reach                           -- any machine run is a DP run  (DP over-approximates)
dpCeil f pads init speed ceil           -- Bool: one row per frame
dpCeil_sound                            -- dpCeil = true ⟹ every state at frame k+1 has speed ≤ ceil k
hstep_of_dp                             -- dpCeil + x24 (f a p) = x24 a + speed (f a p) ⟹ hstep
```

`hstep_of_dp` composes with `hprof_of_step_le` and `finalRoom_frames_ge_279_of_step`, so the whole
chain is

```
native_decide (dpCeil machine pads8 entry speed velTab = true)
  → hstep_of_dp → hprof_of_step_le → finalRoom_frames_ge_279_of_step → 279 ≤ n
```

**The row is indexed at `k + 1`, not `k`.**  `MovePlayerHorizontally` adds the *updated* speed in
the same frame, so the advance of frame `k` is the speed at frame `k + 1`.  `dpCeil` therefore reads
`Reach … (k + 1)` against `ceil.getD k`, which is exactly the direction that keeps `velTab` aligned
with `maxDistY`'s differences.  This is the third place the off-by-one could have entered, and it is
now inside a checked lemma rather than in a script.

## What remains for A6a

1. Instantiate `f` with the machine: `HState` (via `Horizontal.stepRom`, which already returns the
   advance) crossed with `VState` (via `Vertical.stepAir` / `land` / `initJump`), plus the auxiliary
   registers the latches read (`xabs`, `rspeed`, `rtmr`, `lr`, `ab`, `collide`).
2. Feed `dpCeil` the floor as data and close it with `native_decide` (per the user's instruction).
3. Reconcile the DP's 6 attested segments with the 11 buffer segments of note 96 §6 — the direction
   is fixed by `Reach_floor_mono`.

The measured risk: 112 subpixels of slack over 279 frames, i.e. ~0.4 per frame.  A DP that is one
frame sloppy anywhere in `t = 21..33` fails the check rather than passing it silently — which is the
point of putting it behind `native_decide`.
