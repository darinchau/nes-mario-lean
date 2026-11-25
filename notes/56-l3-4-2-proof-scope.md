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

**The crux, stated exactly.** For 4-2 the TAS stalls 58 frames against an obstruction at `x ≈ 480`
(§5), and the whole 63-frame slack of the leg is that stall plus rounding. Whether those frames are
*forced* is exactly the question "can the box be above the obstruction when it crosses `x = 480`?" —
which is a finite question about the jump arc and the free cells above `x = 448..512`, and therefore
provable (or refutable, by exhibiting an input) with the vertical model alone. Until that lemma exists,
the bound cannot be tightened past 525, and — more importantly for the research goal — **if the jump
branch is available, the TAS is ~45 frames slow on this leg**, which is far more than the 13 needed and
would flip the sign of the whole 4-2 question.

## 4. Order of work (recommended)

1. **Vertical physics extraction + `advance`/arc lemmas** (new `NesMario/Bounds/Jump.lean`): the jump
   arc as a pure function, upper envelope `maxY(n, hold)`, ceiling kill. Needed by every case split.
2. **Collision extraction** (`NesMario/Bounds/Block.lean`): `BlockBufferCollision` coordinates,
   `PlayerBGCollision`'s head/side tests, `ImpedePlayerMove` (v := 0, `SideCollisionTimer := $10`,
   x += 1 with carry into `PageLoc`).
3. **Terrain from ROM, not RAM**: `decode_area` per page gives the solid cells for the area
   (`tools/route/rommap.py`), and that is the only legitimate premise (see §5).
4. **Obstruction list + case split** per obstruction on the leg, then the composition, in the style of
   `Route.lean`'s `routeLowerBound` but per-obstruction.
5. Only then re-attack the *search* question (jump-over) with the arc model in hand — as a witness
   search, not a proof.

## 5. Correction: the obstruction is a tile collision after all — but the *band* is the point

An earlier draft of this section said the stall's geometry was "not ROM-supported and withdrawn". **That draft was wrong**; `notes/57-obstruction.md` has the evidence. Three facts settle it:

* `PlatformCollisionFlag` (`$03a2..$03a7`) is **zero on every frame of 6740..6900**, so `MovePlayerHorizontally`
  never takes the platform branch; `ImpedePlayerMove $df4b` is reached from the **tile** path
  (`ProcLoopCommand $dd28` → `jmp $dd41`). The sprite `Enemy_ID = $2e` at `x = 448`, `y = 134` is present
  but is not what stops Mario.
* The block buffers **are** the collision data (`BlockBufferCollision` reads them). The real error was the
  page mapping: the parser renders a page ahead of the player, so buffer column `c` of page `p` is
  `x = 256p + 16c`. Reading it that way, the column at page 2 is `52 52 52 52 | 00 00 00 | 52 52 52 52 |
  54 54` down rows `r00..r12`, i.e. **solid `y 32..95`, empty `y 96..143`, solid `y 144..207`, floor
  `y 208..239`** — a brick pillar with a one-lane tunnel above it, 14+ tiles long.
* The strict stall is **15 frames (6786..6803)**, not 58; the rest of the slow section is the climb and the
  traverse of that tunnel.

What follows for the proof:

* The 525-frame bound is untouched (a tile `ImpedePlayerMove` frame advances `+1 px = 256 subpx ≤ 640`,
  and no sprite carry occurs because no platform collision is ever detected in the section).
* The obstruction is a **vertical entry condition**, not a horizontal wall: a trajectory must occupy
  `Y_Pos ∈ [96,143]` while crossing `x ∈ [512,735]`. Pricing it needs `clear_needs` from `notes/59`
  (jump envelope), which is exactly why the vertical model is on the critical path.
* The `tools/route/rommap.py` claim that the area-`0x41` stream has "nothing solid at `x 480..511`" is a
  **decoder bug**, not terrain evidence; the area-object decode must be redone with the correct
  column/page semantics before any "no solid object at x" statement is used.
