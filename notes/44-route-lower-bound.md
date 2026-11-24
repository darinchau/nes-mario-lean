# 44 — Route lower bound from ROM level data (task S2, rung 3+ of note 38 §4)

**Status: complete for the two composed bounds; one leg's trigger is a hypothesis (8-4 water).**
Supersedes the *distance* half of R1 (note 38): those distances came from the TAS's own RAM
trajectory, so they could not be stated without the TAS. Here every distance is decoded from the
ROM, so the bound is a statement about **any** input sequence that follows the route.

Files: `NesMario/Bounds/Level.lean` (ROM data + decoder + `decide`-checked tables, *generated* by
`tools/bounds_level_gen.py`), `NesMario/Bounds/Route.lean` (composition theorems, axiom audit),
`tools/bounds_level.py` (independent Python decoder + leg table + ROM re-check),
`tools/Bounds.lean` (`boundstool levelcanon`).

## 1. Statement

Let `p l k` be the 24-bit x position (`Player_PageLoc` `$006d` : `Player_X_Position` `$0086` :
`Player_X_MoveForce` `$0400`, i.e. `pos24`, unit = 1/256 pixel) at frame `k` of leg `l` of the
route, `n l` the number of frames of leg `l`, and `K` the total number of gameplay frames.

```
routeLowerBound
    (K : Nat) (n : Leg → Nat) (p : Leg → Nat → Nat)
    (hadv   : ∀ l ∈ route, ∀ k < n l, p l (k+1) ≤ p l k + 640)
    (hcover : ∀ l ∈ route, p l 0 + 256 * legD l ≤ p l (n l))
    (hK     : K = Σ_{l ∈ route} n l) :
    11192 ≤ K

routeLowerBoundFrozen
    (hf     : ∀ l ∈ route, l.frozen ≤ n l)
    (hadv   : ∀ l ∈ route, ∀ k < n l − l.frozen, p l (k+1) ≤ p l k + 640)
    (hfrozen: ∀ l ∈ route, ∀ k, n l − l.frozen ≤ k → k < n l → p l (k+1) ≤ p l k)
    (hcover : ∀ l ∈ route, p l 0 + 256 * legD l ≤ p l (n l))
    (hK     : K = Σ_{l ∈ route} n l) :
    11576 ≤ K
```

Supporting lemmas (all `NesMario.Bounds.*`, no `sorry`):

| Lemma | Statement |
|---|---|
| `advance_telescope` | `(∀ k < m, p (k+1) ≤ p k + 640) → p m ≤ p 0 + 640·m` |
| `frames_ge_of_advance` | `p 0 + D ≤ p n → (D+639)/640 ≤ n` |
| `frames_ge_of_advance_frozen` | same with the last `f` frames frozen: `(D+639)/640 + f ≤ n` |
| `sum_bound_gen` | `(∀ l ∈ ls, b l ≤ n l) → Σ_{ls} b l ≤ Σ_{ls} n l` |
| `legTable` (`Level.lean`) | `route.map (legS, legT, legD, legBound, legBoundFrozen)` = the 15 rows below |
| `routeBound_eq` / `routeBoundFrozen_eq` | `Σ legBound = 11192`, `Σ legBoundFrozen = 11576` |
| `trigTable` | each leg's trigger object decodes to `(kind, id, x)` — e.g. `(4,1,3168)` = `FlagpoleObject` at x=3168 |
| `pageTable` | the row-`$0e` `EnemyData` overrides give the spawn pages 0 / 10 / 16 |
| `worldAreaPointers` | `(world, area) → pointer` agrees with the ROM's `AreaAddrOffsets` |
| `legT_le_tas` | every trigger column ≤ the TAS's max x on that leg (sanity, gate G3) |

Axioms (`#print axioms`, printed by `lake build NesMario.Bounds.Route`):
`routeLowerBound` → `[propext, Quot.sound]`; `routeLowerBoundFrozen` →
`[propext, Classical.choice, Quot.sound]`; the `decide` tables → `[propext]`.
No `sorryAx`, no `Lean.ofReduceBool` (kernel `decide`, **not** `native_decide`).

## 2. The route and its ROM-derived distances

`S` = spawn column, `T` = the column at which the leg's exit trigger can fire; both absolute
(player x = page·256 + x). `T = objX − 16`: the trigger object's left column minus a full
player-box width, i.e. the *most permissive* x at which the trigger can possibly fire, so the
resulting distance is a lower bound for every run.

| # | leg (area data) | spawn `S` | trigger object | `objX` | `T` | dist | ⌈dist/2.5⌉ | TAS max x |
|---|---|---|---|---|---|---|---|---|
| 1 | 1-1 (1) `$a68e` | 40 (pg 0) | `VerticalPipe` (warp, +18) | 912 | 896 | 856 | 343 | 916 |
| 2 | 1-1 coin room `$ad79` | 24 (pg 0) | `ExitPipe` (+16) | 208 | 192 | 168 | 68 | 208 |
| 3 | 1-1 (2) `$a68e` | 2616 (pg 10) | `FlagpoleObject` (+96) | 3168 | 3152 | 536 | 215 | 3266 |
| 4 | 1-2 intro room `$a832` | 40 | `IntroPipe` (+4) | 160 | 144 | 104 | 42 | 160 |
| 5 | 1-2 underground `$ac35` | 40 | `VerticalPipe` (warp, +150) | 2848 | 2832 | 2792 | 1117 | 2944 |
| 6 | 4-1 `$a537` | 40 | `FlagpoleObject` (+78) | 3600 | 3584 | 3544 | 1418 | 3698 |
| 7 | 4-2 intro room `$a832` | 40 | `IntroPipe` (+4) | 160 | 144 | 104 | 42 | 160 |
| 8 | 4-2 underground `$acd8` | 40 | `VerticalPipe` (warp, +72) | 1344 | 1328 | 1288 | 516 | 1348 |
| 9 | warp zone room `$a9ce` | 24 | `VerticalPipe` (+40, rightmost) | 928 | 912 | 888 | 356 | 958 |
| 10 | 8-1 `$a9ff` | 40 | `FlagpoleObject` (+142) | 6016 | 6000 | 5960 | 2384 | 6115 |
| 11 | 8-2 `$ab05` | 40 | `FlagpoleObject` (+116) | 3456 | 3440 | 3400 | 1360 | 3449 |
| 12 | 8-3 `$a4ce` | 40 | `FlagpoleObject` (+98) | 3424 | 3408 | 3368 | 1348 | 3554 |
| 13 | 8-4 (1) `$a3fa` | 40 | `VerticalPipe` (+72) | 3392 | 3376 | 3336 | 1335 | 3457 |
| 14 | 8-4 water `$aec0` | 56 (pg 0) | *level end* = last page·256 | 1024 | 1024 | 968 | 388 | 1088 |
| 15 | 8-4 (2) `$a3fa` | 4152 (pg 16) | `AxeObj` (+106) | 4816 | 4800 | 648 | 260 | 4805 |
| | **total** | | | | | **27960 px** | **11192** | |

`+48` column in `tools/bounds_level.py legs`: adds `ChangeAreaTimer = $30` frames to the 8 legs
that end in a pipe → **11576**.

## 3. Where every number comes from (ROM citations)

**Area selection.** `$9cb4 WorldAddrOffsets` (8 bytes) + `$9cbc AreaAddrOffsets` (36 bytes) +
`$9d28 AreaDataHOffsets` / `$9d2c` / `$9d4e` (`GetAreaDataAddrs` `$9c22`, `FindAreaPointer`
`$9c13`, `GetAreaType` `$9c09`). `worldAreaPointers` proves `1-1=0x25, 1-2=0x29, 1-2u=0xc0,
4-1=0x22, 4-2=0x29, 4-2u=0x41, 8-1=0x30, 8-2=0x32, 8-3=0x21, 8-4=0x65` — and
`areaAddrTable` proves each resolves to the area data the TAS is actually in (the live
`AreaData` cursor `$e7/$e8` = base+2 after the first object; measured on all 17,868 frames).
The coin room (`$ad79`, ptr `$c2`) and the warp zone room (`$a9ce`, ptr `$2f`) are *not* in
`AreaAddrOffsets`; they are reached through `EnemyData` row-`$0e` overrides, see below.

**Object geometry.** `ProcessAreaData` `$9508` walks 2-byte objects: d7 of the second byte bumps
`AreaObjectPageLoc` once per object (`AreaObjectPageSel`), row `$0d` with d6 clear is a page
control, rows `$0c`/`$0f`/`$0d` index their own tables, else d6-d4 selects a large object and
d3 selects the "usage control" (warp) pipe. `GetAreaObjXPosition` `$9bcb` returns
`CurrentColumnPos · 16`, so `x = page·256 + col·16`. The **first two bytes of an area are a level
header** consumed by `GetAreaDataAddrs` before `ProcessAreaData` runs — decoding from the base
(as opposed to base+2) shifts 8-2 by one page, because 8-2's header second byte `$b1` has d7 set.
That bug was caught by comparing against the TAS flagpole grab (3443 = 3456 − 13).

**Spawn column.** `PlayerStarting_X_Pos` `$9116 = 28 18 38 28` indexed by `AltEntranceControl`
`$0752` → 40 (mode 0/3), 24 (mode 1, sideways pipe), 56 (mode 2, vertical pipe);
`startXTable` proves it. `InitializeArea` `$8fe4` clears RAM up to `$074b` (`InitializeMemory`),
so the player starts each area with `Player_X_Speed = 0`; `ScreenLeft_PageLoc = CurrentPageLoc =
EntrancePage` `$0751` when `AltEntranceControl ≠ 0`.

**Spawn *page*.** `ParseRow0e` `$c231`: a 3-byte `EnemyData` object with row `$0e` sets
`AreaPointer ← byte2` and `EntrancePage ← byte3 & $1f` if `(byte3 >> 5) == WorldNumber`. This is
the ROM's "multiple uses of the same area" mechanism, and it is exactly what makes the route's
two non-zero spawn pages ROM facts (`pageTable`):
1-1's override (world 0) = `($c2, page 0)` → coin room at page 0; the coin room's override
(world 0) = `($a5, page 10)` → back to 1-1 at page 10 (= the 2616 spawn of leg 3); the 8-4 water
section's override (world 7) = `($65, page 16)` → back to 8-4 at page 16 (= leg 15's 4152).
`HandlePipeEntry` `$dee8` (warp-zone pipes) zeroes `EntrancePage`/`AreaNumber`/`LevelNumber`/
`AltEntranceControl` `$df36`–`$df41`, which is why 4-1/8-1 start at page 0 / x = 40.

**Trigger columns.** Legs 3, 6, 10, 11, 12 use `FlagpoleObject` (row `$0d`, id 1): grabbing it
runs `HandleClimbing`, which needs the flagpole metatile in the block buffer under the player;
leg 15 uses `AxeObj` (id 2), and `HandleAxeMetatile` `$de0e` is what sets `OperMode = 2` = the
objective. Legs 1, 5, 8, 9, 13 use usage-control `VerticalPipe`s: `HandlePipeEntry` `$dee8`
requires `Down` + foot metatiles `$10`/`$11`, i.e. the player standing on the pipe's two top
tiles — so his box must overlap column `objX`. Legs 2, 4, 7 use `ExitPipe` / `IntroPipe`, entered
sideways by walking into them. The `−16` correction covers the box in all cases.

**Pipe timer.** `HandlePipeEntry` `$defa` writes `ChangeAreaTimer ($06de) = $30`, and
`$b090`/`$b20b` decrement it once per frame; the area changes only when it hits 0. During those
frames the player's x does not advance (the pipe animation moves him down), hence `hfrozen`.

## 4. Hypotheses: what is assumed, and why

| hypothesis | status |
|---|---|
| `hadv`: ≤ 640 subpixels of x-advance per frame | **proved elsewhere**: `advance_le` in `Physics.lean` (extracted `MovePlayerHorizontally` `$bf0f`–`$bf45` faithfully) under `\|Player_X_Speed\| ≤ 40`; `friction_keeps_abs_le_40` shows `ImposeFriction` keeps that invariant. The route theorem *assumes* `hadv` (it does not instantiate `advance_le` because the abstract `p` is not tied to RAM). |
| `hcover`: `p l 0 + 256·legD l ≤ p l (n l)` | **route + trigger assumption**: the leg starts at (or left of) the ROM spawn column `S`, and the leg can only end once the player's box has reached the trigger column `T`. The second half is the load-bearing biological assumption — it rules out wall-clips, out-of-bounds ejection, warp-zone/pipe tricks that skip the trigger, and ACE. It is *per leg* and each instance is justified by the routine named above. |
| `hK`: `K = Σ n l` | the legs partition the frames from the first control frame in 1-1 to the objective frame; no frame belongs to two legs. |
| `hfrozen` | ROM countdown of `ChangeAreaTimer` `$06de`; the player's x is constant while `GameEngineSubroutine = 3`. Only claimed for the 8 pipe legs (`frozen = 48`), not for flagpole/axe/level-end legs. |
| leg 14 (8-4 water) trigger | **the one soft spot.** `$aec0` has only 2 objects (`VerticalPipe` at 48, `ScrollLockObject` at 1248), so I use "the level's last page start" (1024) as the trigger — the water section's exit is off the right edge of its last page. Not verified to the same standard as the other 14. |
| leg 9 (warp room) = the *rightmost* pipe | the three pipes lead to different worlds via `WarpZoneNumbers ($87f2) = 04 03 02` + `WarpZoneControl`; taking the leftmost (784) instead would cost only 58 frames, so this is not load-bearing. |

## 5. Gap analysis

| quantity | frames |
|---|---|
| ROM-derived route lower bound (travel only) | **11192** |
| ROM-derived + pipe timers | **11576** |
| R1's TAS-travel bound (note 38) | 11456 |
| TAS (objective) | 17671 |

* The travel-only bound (11192) is *below* R1's 11456 — expected: R1 substituted the TAS's own
  `pos24` travel per level, which is larger than the ROM minimum because the TAS also moves left,
  jumps, and overshoots. 11192 is the honest input-independent number for rung 3.
* Adding the ROM's 48-frame area-change timer on the 8 pipe legs gives **11576 > 11456** ✓.
* Remaining gap to 17671 = **6095 frames**. Where it is: (a) *speed ramp* — every leg starts at
  `Player_X_Speed = 0` (`InitializeArea`), so the 640 subpixel/frame rate is only reached after
  ~60 frames (≈ 0.9 px/frame average over the first 60); a proven acceleration lemma would add
  roughly 35–40 frames per leg (~500 total); (b) *enemy and obstacle avoidance*, jumps/waits that
  the distance model does not see; (c) *frame-rule waits* at area hand-offs (note 38 §3 already
  models these, 21-frame `IntervalTimerControl` period); (d) the coin room's pipe-rise wait
  (~126 frames, ROM timer, not yet modeled).

## 6. Gates

| gate | result | command |
|---|---|---|
| G1 build, no sorry, axiom audit | PASS | `lake build` · `lake build boundstool` · `lake build NesMario.Bounds.Route` (prints the `#print axioms` block) |
| G2 Lean decoder == Python decoder | PASS — 128 area pointers, 592 objects, 15 legs, `BOUND 11192 11576` identical | `python tools/bounds_level.py canon-lean > .cache/a.txt`; `.lake/build/bin/boundstool levelcanon > .cache/b.txt`; `tr -d '\r' < .cache/a.txt \| diff - <(tr -d '\r' < .cache/b.txt)` |
| G2b embedded ROM bytes == ROM file | PASS — 1507 bytes, 0 mismatches | `python tools/bounds_level.py romcheck` |
| G3 derived `T` ≤ TAS observed travel, all 15 legs | PASS — `legT_le_tas` (`decide`) and the `ok` column | `python tools/bounds_level.py legs` |
| G4 composed bound + breakdown | PASS with caveat: 11192 (travel) / 11576 (+timers); 11192 < 11456 for the reason in §5 | `python tools/bounds_level.py legs`; `boundstool levelcanon \| tail -1` |
| G5 this note | PASS | — |

## 7. Next steps

1. **Acceleration lemma** (rung 4): prove `rghtSpeed`'s per-frame increment is bounded by
   `FrictionData`/`Accel` so that `p l k ≤ p l 0 + 16·Σ_{j<k} min(40, j·a)`; then
   `frames_ge_of_advance` becomes a quadratic. Biggest single win available (~+500 frames).
2. Instantiate `hadv` from `advance_le` by giving the abstract run a RAM witness (a `Frame.GameState`
   sequence + the ROM routine), closing the gap between the abstract theorem and the machine.
3. Model the coin-room pipe-rise wait and the flagpole climb as ROM timers (like
   `ChangeAreaTimer`) to add their frames.
4. Add `EnemyData`/`ProcessEnemyData` decoding so enemy-induced waits can be bounded too
   (the decoders are already half-written: `row0eOverrides` walks `EnemyData` correctly).
5. The 8-4 sub-area chain (water section, `$aec0`) deserves a proper decode: it is the only leg
   whose trigger is not an object metatile.
