# L3 — 4-2, turning the budget into a proof: scope, existing model, and the crux

Follows `notes/55-l3-4-2-frame-budget.md` (measured budget + searches) and `notes/54-handoff.md`.
This note answers three questions raised while picking the proof target: **are 4-2's transitions
frame-rule bound**, **what does the existing Lean physics model already cover**, and **what must be
proved, in what order, for "no 4-2 route beats X frames"**. It also retracts the geometry in
`notes/55` §"Mechanics of the 58-frame stall" (§5 below explains why). Everything here is
reproducible from the committed tools.

## 1. Do 4-2's transitions quantize frames? **No.**

There are four hand-offs inside the segment (`617` forced frames in total): area-1 intro → underground
(side pipe), underground → warp room (vertical pipe at `x = 1328`), warp room → 8-1 (vertical pipe at
`x = 800`), and the two GES-0 area loads between them. All are counter-driven: `HandlePipeEntry`
(`$dee8`) sets `ChangeAreaTimer = $30` (48 frames, `$deff lda #$30 / sta ChangeAreaTimer`) and the load
tasks advance on a per-frame counter, with no reference to the 21-frame interval timer.

Measured (`python tools/route/shift42.py --mode delay --start 7173 --end 7176 --k 1 4 --top 40`):
insert `k` idle frames at movie frame `t` (so the exit-pipe press and everything after it is delayed by
`k`) and read the commit frame — the first frame on which `WorldNumber` (`$075f`) becomes 7:

| insert at `t` | k=1 | k=2 | k=3 | k=4 |
|---|---|---|---|---|
| 7173 | 7724 (+1) | 7725 (+2) | 7726 (+3) | 7727 (+4) |
| 7174 | 7725 (+2) | 7726 (+3) | 7727 (+4) | 7728 (+5) |
| 7175 | 7726 (+3) | 7727 (+4) | 7728 (+5) | 7729 (+6) |
| 7176 | 7727 (+4) | 7728 (+5) | 7729 (+6) | 7730 (+7) |

All 16 runs commit, and the law is exactly

```
commit(t, k) = 7723 + k + (t - 7173)
```

— linear in `k`, with no run landing on `7723 + 21m`. The `(t - 7173)` term is the position of a frame
inside the 48-frame pipe anim / 24-frame load where an idle frame costs one extra frame downstream.

**Consequence for the proof.** A `k`-frame gain inside 4-2 is a `k`-frame gain at the 8-1 warp pipe: the
segment is *transparent*, so the bound can be stated in level frames and compared directly with the
frame-rule margin (8 frames at the TAS, `need = 21 - s = 13`). The 21-frame grid bites only at a
*level-end hand-off*, which is separate machinery and is **already formalized**:
`NesMario/Bounds/Timer.lean` proves quantization (`fireAt_grid`, `out_period`, `wait_period`),
monotonicity (`out_mono`, `fireAt_mono`) and the minimum hand-off length (`min_handoff`, `wait_ge`).

**No vine on this route.** The GES (`GameEngineSubroutine`, `$000e`) values reached in movie frames
`6041..7723` are `0, 3, 5, 7, 8` only — `1` (`Vine_AutoClimb`) never occurs (phase table in
`recheck55.py`). 4-2's vine/beanstalk branch and the vine wrong-warp are therefore *out of scope of the
route*, not hazards inside it: they are an alternative route the bound does not cover, and must be
excluded by scope statement rather than by lemma.

## 2. What the existing Lean tree already gives us

Surveyed `L3/NesMario/Bounds/` (identical in `L1`/`L2`; `L2` rebased onto `5c292d2`):

| file | content | relevance to 4-2 |
|---|---|---|
| `Physics.lean` (438 l.) | `moveObjectHorizontally` as a pure function over `(s, page, x, mf)`; `advance_le` (≤ 640 subpx/frame when `s ≤ 40`), `retreat_le`; `rghtSpeed_bound`, `leftSpeed_bound`, `friction_keeps_abs_le_40`; the tables (`maxLeft 0xD8/0xE8/0xF0`, `maxRight 0x28/0x18/0x10`, `friction 0xE4/0x98/0xD0`) | **the physics condition we already have** — horizontal only |
| `Level.lean` (493 l., generated) | ROM chunks + `decode_area` + `Obj`/`Leg`; `routeBound = 11192`, `routeBoundFrozen = 11576`, `legT_le_tas`; 4-2 legs present as `Leg("4-2 intro room", 0x29, 0, 0, 4, 160)` and `Leg("4-2 underground", 0x41, 0, 0, 72, 1348)` | terrain decoder + the leg scaffolding to extend |
| `Route.lean` (137 l.) | `advance_telescope`, `frames_ge_of_advance` (`Σ advance ≤ 640n ⇒ n ≥ D/640`), `routeLowerBound` | the distance-only instrument; needs a terrain-aware replacement |
| `Timer.lean` (266 l.) | the 21-frame hand-off machine (`§1` above) | frame-rule half of the argument, done |

**What is missing for 4-2** (nothing in the tree models it):

1. **Vertical physics.** No jump arc: gravity, `Player_Y_Speed` from hold length, apex, `JumpSwimTimer`
   cut, ceiling kill. `grep -n "Y_Speed" NesMario/**/*.lean` finds nothing.
2. **Block collision.** No `ImpedePlayerMove`, no `SideCollisionTimer`, no depenetration push, no
   `BlockBufferCollision` row/column arithmetic. `grep -rn "Impede\|depenetr\|SideCollision" NesMario/`
   is empty — so "block clip" is **not** modelled at all today.
3. **Sprite platform carry / side collision** (`$dc11` `SideC` inside `PlatformSideCollisions`).
4. A **terrain-aware progress instrument**: the current one only knows distance.

## 3. What "prove no faster than X" has to look like for the underground

The leg is `6584..7171` (588 frames): `x = 40 → 1348`, cold start `v = 0`, floor at `y = 176`,
endpoint = entering the vertical pipe at `x = 1328` (left edge `1328`, mouth `1328..1358`).

Shape of the argument (`D` = distance the box must cover, 1288 px = 1348 − 40 − ~20 for the box):

* **(i) model consistency.** Two legs, both needed:
  1. *Executable*: differential testing of each extracted function against the emulator. The harness
     already does 1.2 ms/frame (31 s for 17 868 frames, `tools/search`, savestates 13 574 B), so a
     differential sweep over all `(s, mf)` pairs and all 256 pad bytes per frame is minutes, not days.
     This is what turns "extracted from the disassembly" into "matches the ROM on the whole reachable
     input space we can enumerate".
  2. *Lean*: per-function lemmas with ROM citations, in the style of `Physics.lean` / `notes/48`.
     `moveObjectHorizontally` (16·s subpx advance), `rghtSpeed_bound` (Δv ≤ 2, cap 40) are done; the
     additions are the vertical arc and the collision push.
* **(ii) no route beats X.** `Σ_{frames} advance ≤ 640·n` gives `n ≥ 525` — already true, already
  loose by 63. The tightening is where the work is, and it is a **case split at every obstruction**:

  ```
  for each obstruction O on the floor line:
      either  the box crosses O while entirely above O's top edge  (a jump; needs a vertical-arc
              lemma: "to be at Y_Pos ≤ h at x ∈ [x0,x1] you must leave the ground at x ≤ x0 - d")
      or      the box touches O's side  (then ImpedePlayerMove sets v := 0 and pushes +1 px;
              crossing the m-px face costs ≥ m frames at ≤ 1 px/frame)
  ```

  Both branches are *cheap for the frame budget* if the jump branch is available (air speed stays 40),
  and expensive if not. So the bound's tightness is decided by the **vertical arc**, not by the
  horizontal piece.

**The crux, stated exactly.** For 4-2 the TAS stalls 58 frames against a terrain band that starts at
`x = 480` (§5), and the whole 63-frame slack of the leg is that stall plus rounding. Whether those
frames are *forced* is the question "can the box be above the band when it crosses `x = 480`?" — a
finite question about the jump arc and the free rows `r04..r06` (`y 96..143`) above `x 480..767`.
It has since been answered empirically (`notes/57` §4): the window *is* crossable (`Y ∈ [92,135]` at
the crossing frame, 42 of 893 jump timings manage it) but **every crossing is ≥17 frames slower** than
the wall clip the TAS performs, because it lands on top of the band and must drop 64 px at `x = 767`.
So the jump branch is not available, the TAS is not ~45 frames slow on this leg, and the bound can be
tightened to 570; the lemma that would make it a proof still has to be written from
`NesMario/Bounds/Block.lean` plus the vertical arc.

## 4. Order of work (recommended)

1. **Vertical physics extraction + `advance`/arc lemmas** (new `NesMario/Bounds/Jump.lean`): the jump
   arc as a pure function, upper envelope `maxY(n, hold)`, ceiling kill. Needed by every case split.
2. **Collision extraction** (`NesMario/Bounds/Block.lean`): `BlockBufferCollision` coordinates,
   `PlayerBGCollision`'s head/side tests, `ImpedePlayerMove` (v := 0, `SideCollisionTimer := $10`,
   x += 1 with carry into `PageLoc`).
3. **Terrain from ROM**: two layers, both in `tools/route/rommap.py` — `decode_area` (objects: bricks,
   pipes, lifts) and `--terrain` (`TerrainControl`/`TerrainRenderBits`: the ground/ceiling template,
   see §5). The RAM buffers corroborate a cell but cannot explain it.
4. **Obstruction list + case split** per obstruction on the leg, then the composition, in the style of
   `Route.lean`'s `routeLowerBound` but per-obstruction.
5. Only then re-attack the *search* question (jump-over) with the arc model in hand — as a witness
   search, not a proof.

## 5. Correction (2nd): the obstruction *is* static terrain — rendered, not placed

> Supersedes the first correction in this section, which withdrew the geometry after finding no
> object at `x 480..511` and a sprite nearby. Evidence: `notes/57-obstruction.md`; every number below
> is asserted by `python tools/route/recheck57.py`.

* **The object decode was right.** Area `0x41` (`area_data_addr = 0xacd8`, `area_type = 2`, 79
  objects, enemy data at `0xa105`) has near the stall: `Hole_Empty` at `x = 288`; `ColumnOfBricks` at
  `x = 320` row 1; `RowOfBricks` at `x = 352` rows 7, 8, 9; `RowOfCoins` at `x = 432` row 10;
  `BrickWithItem` at `x = 448` row 7; `Row14_AlterAreaAttributes` at `x = 320` and `x = 464`. There is
  indeed no object at `x 480..511` and no object with `kind >= 0x10` anywhere in the underground.
  None of that is the obstruction, because the obstruction is not an object.
* **It is the terrain template.** `TerrainControl $0727` is `$0b` from `x = 464` to `x = 767`, set by
  the `Row14_AlterAreaAttributes` object at `x = 464` (`AlterAreaAttributes $96c5`: low nibble → TC,
  bits 4–5 → `BackgroundScenery`), effective one column after the object. `TerrainRenderBits[$0b] =
  $1f8f` fills buffer rows `{0,1,2,3,7,8,9,10,11,12}` with `TerrainMetatiles[area_type 2] = $52`
  (rows 11/12 are the `$54` ground override at `AreaParserCore`'s `EndUChk`). Hence a **rock band at
  `x 480..767`, rows `r07..r12` = `y 144..223`, walkable surface `y = 144`**, with free rows
  `r04..r06` = `y 96..143` above it and `TC = $02` (rows 0, 11, 12 only) after `x = 767`. The
  `y 96..143` window the first version of `notes/55` described is therefore **real** — withdrawing it
  was the error. `python tools/route/rommap.py --ptr 0x41 --terrain` prints the band from ROM alone.
* **The RAM buffer is not a prefetch window.** `RendBBuf $94d3` writes `MetatileBuffer $06a1` rows
  0..12 to `BlockBufferColumnPos` in the buffer `GetBlockBufferAddr` picks, and `BlockBufferCollision
  $e3f0` reads `buffer[page&1] + ((x+X_Adder)>>4) + ((y+Y_Adder)&$f0)-$20` — the same bytes, same
  arithmetic. At frame 6860 (`page = 2` → `$0500`) rows `r07..r10` are `$52` in all sixteen columns
  and the player *is* there at `v = 40`, but not because the buffer is wrong: the probe that could
  stop him (`sideC`, `x+13`) is skipped once his box already overlaps a solid column
  (`ImpedePlayerMove`'s anti-stuck branch clears the bit and returns), and the feet probe is
  short-circuited while `(y+$20) & $0f == 0`. So `6785` is a single real stop, `6786–6803` a
  `+1 px/frame` depenetration, and the remaining 287 px of band are a **wall clip** at `v = 40`
  (`CollisionBits = $fd` every frame 6806–6935, `$ff` from 6936 at `x = 767`).
* **The sprite is the reward, not the wall.** Slot 5, `Enemy_ID = 0x2e`, is the power-up released by
  bumping the `BrickWithItem` at `x = 448` row 7 on frames 6775–6777 (the buffer cell becomes `$c4`);
  it rises `x 448 → 463`, `y 133 → 129`, i.e. it stays 17+ px left of the face. And
  `PlatformCollisionFlag $03a2+s` is zero on every frame 6566–6932 (first non-zero after that:
  slot 3 = `$ff` at 6933, when the TAS rides a lift at `x ≈ 752`), so `SideC`'s `jsr ImpedePlayerMove`
  at `$dc11` is never reached in the stall.

Consequences. The 525-frame bound is unaffected (`ImpedePlayerMove` zeroes `X_Speed` and adds at most
1 px in that same frame, and a static band cannot carry the player, so `advance <= 640` still holds).
The "cost ≥ 45 frames ⇒ forced" tightening is back on the table with a ROM map behind it: the band
forces one stop plus a `+1 px/frame` depenetration, which gives **`>= 570` frames** for the
underground leg (18 frames of slack instead of 63; 52 on the controlled leg instead of 97). What is
*not* proved is that 570 is optimal — an input that re-derives the whole suffix is not excluded — and
the empirical answer to the jump-over branch is negative anyway (893 timings, all ≥17 frames slower at
`x >= 600`; `notes/57` §4).
