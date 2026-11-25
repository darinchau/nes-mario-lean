# 55 — L3: 4-2 frame budget (level start → 8-1 warp pipe) and where a ≥13-frame gain could hide

Status: current. Branch `l3-42-frame-budget`, based on `5c292d2` (re-verified on that base after the
rebase; every number below is checked by `python tools/route/recheck55.py`, which replays the TAS and
prints PASS/FAIL per claim). Follows `notes/43`, `notes/44`, `notes/48`, `notes/54` (L3 lead).

## Question

The 4-2 segment reaches the 8-1 warp pipe 8 frames *before* a frame-rule boundary, so a 4-2 gain
of `s ≤ 8` frames cannot change the objective, and ≥ 13 frames would be needed to cash in a whole
frame-rule step (`need = 21 − s`). We therefore want a lower bound on

    F(4-2) = frames from the start of 4-2 (area 1 load) to the frame the warp out of the
             warp-room pipe is committed (WorldNumber ← 7),

so that `F(4-2) − LB > 13` would *prove* the forum claim (a whole frame-rule save from 4-2 alone)
impossible, regardless of frames.

## Measured budget (replay of `happylee_4m54_032_official.fm2` with cynes)

Movie frames, `WorldNumber/LevelNumber/AreaNumber` = 3/1 = world 4, level 2 (0-based). Objective
event: first frame with `WorldNumber ($075f) == 7` = **7723** (the pipe-entry frame itself; the
warp is committed by `HandlePipeEntry` while `GES ($000e) == 3`).

The span is split by (area key, `GES`) below; the boundaries are the frames where the RAM key or
`GES` changes. Total is exactly 1681 frames and the `GES 8` spans are exactly the controlled ones:

| # | Area / phase | Frames | n | `GES` | Control |
|---|---|---|---|---|---|
| 0 | 4-1 `PlayerEndLevel` tail | 6043 | 1 | 5 | forced |
| 1 | 4-2 area 1 load | 6044–6206 | 163 | 0 | forced |
| 2 | area 1 intro: `AutoControlPlayer` walks to the side pipe | 6207–6540 | 334 | 7 | forced |
| 3 | side-pipe exit (area key still area 1) | 6541–6542 | 2 | 7 | forced |
| 4 | area 2 (underground) load | 6543–6566 | 24 | 0 | forced |
| 5 | area 2 entrance | 6567–6583 | 17 | 7 | forced |
| 6 | **underground control** | 6584–7171 | **588** | 8 | searchable |
| 7 | vertical pipe entry (`ChangeAreaTimer = 48`) | 7172–7221 | 50 | 3 | forced |
| 8 | warp-room load | 7222–7245 | 24 | 0 | forced |
| 9 | warp-room entrance | 7246 | 1 | 7 | forced |
| 10 | **warp-room control** | 7247–7722 | **476** | 8 | searchable |
| 11 | pipe entry = objective | 7723 | 1 | 3 | — |

Total 1681 frames, of which 617 are ROM-forced (`GES` ≠ 8, including the commit frame, or
`OperMode` ≠ 1) and **1064 are player-controlled** (rows 6, 10). Only the 1064 need a search- or
physics-based argument. Note the underground leg is a pure `GES 8` span with no interruptions, so
the 588 is a clean count of frames where Mario's inputs are live. (Frame 6043 is the tail of 4-1's
end-level routine; if the segment is instead taken to start at 6044, the total is 1680 and the
bound argument is unchanged.)

## Distance/acceleration lower bound per controlled leg

Horizontal motion is `advance = 16·v` subpixels per frame, `v = X_Speed ($0057)` signed,
`|v| ≤ 40` (`MaxRightXSpd`; air cap 24 unless `|v| ≥ 25` on entry), and `accel_step`
(`notes/48`, proven in Lean) gives `v_{k+1} ≤ min(40, v_k + 2)` from a standstill. So over `n`
frames the largest reachable distance is `Σ 16·min(40, 2k)` subpixels = `640n − 6080`
(for `n ≥ 20`), i.e. `2.5·n − 23.75` px.

* **Underground** (phase 5): spawn `x = 40`, pipe mouth at `x = 1344` (object `off=72`,
  `VerticalPipe`, page 5 col 4), so `D_min = 1328 − 40 = 1288` px (Mario's 16-px box only has to
  overlap the 32-px mouth; the TAS stops at 1348). Bound:
  `n ≥ (1288·16 + 6080) / 640 = 41.7` → **≥ 525 frames**, TAS 588 → 63 frames of theoretical
  slack.
* **Warp room** (phase 10): the TAS path is `x 24 → 958.4 → 810.4`, i.e. 1080.5 px of travel
  (measured; the rightward excursion to the wall at `x ≈ 976` and back is *required by the TAS's own
  solution*; whether the pipe is reachable without it is an open search question, not a bound).
  Bound: `n ≥ (1080.5·256 + 6080)/640 = 441.9` → **≥ 442 frames**, before paying for the turn-around
  (the turn costs ≥ 20 frames by the same acceleration argument, since `x` must reverse); TAS 476.

A pure distance bound is therefore ~63 frames loose on the underground (588 − 525) and ~34 on the
warp room (476 − 442), plus the turn-around:
**it cannot certify a ≤13-frame optimality gap.** A tight bound has to show that specific frames
*cannot* run at `v = 40`, i.e. it needs the tile geometry per obstacle (see "Collision model"
below) plus a vertical-motion argument. That is the remaining work.

## Where the underground's slack actually sits (profile, `tools/route/profile42.py`)

456 of 588 frames run at the 40 cap. The 132 sub-cap frames form seven contiguous runs, and three of
them are trivial (`v = 39`, which costs 1/16 px per frame, i.e. half a pixel over the whole run):

| frames | n | x range | `v` | reading |
|---|---|---|---|---|
| 6584–6631 | 48 | 40 → 86 | 0…38 | cold-start ramp (20 frames is the physical minimum, so ~28 frames of it are real loss) |
| 6750–6757 | 8 | 383 → 400 | 39 | negligible (v = 39) |
| 6765–6769 | 5 | 420 → 429 | 38 | negligible (~3 px) |
| **6785–6842** | **58** | **468 → 532** | **0…39** | **the stall: `SideCollisionTimer = $10`, `Player_CollisionBits → $fe`** |
| 6983–6985 | 3 | 885 → 889 | 39 | negligible (v = 39) |
| 7127–7130 | 4 | 1244 → 1252 | 39 | negligible (v = 39) |
| 7166–7171 | 6 | 1342 → 1348 | 39 → 17 | pipe approach: decelerate onto the mouth and press DOWN |

So the slack is essentially the ramp (physical), the **58-frame stall at `x ≈ 468–532`**, and the 6
frames of pipe approach.

### What the stall actually is

> **Corrected in `notes/57-obstruction.md` — this entry replaces the two earlier readings.** The
> obstruction is the terrain *template*, not an object and not a sprite: `TerrainControl $0727 = $0b`
> for `x 464..767` (set by the `Row14_AlterAreaAttributes` object at `x = 464`) renders buffer rows
> `r00..r03` and `r07..r12` with `TerrainMetatiles[AreaType 2] = $52`, the ground rows `r11`/`r12`
> with `$54`, i.e. a **rock band at `x 480..767`, rows r07..r12 (`y 144..223`)**, free above it at
> rows `r04..r06` (`y 96..143`). The band is the *raised floor* of that stretch; a player on the lower
> ground at `y = 176` is geometrically inside it, and the only probe that stops forward motion is
> `sideC` (`x+13`), which is skipped once the box already overlaps a solid column (anti-stuck). So
> 6785 is a real stop, 6786–6803 a +1 px/frame depenetration, and the remaining 287 px of band are
> traversed at `v = 40` *through* the rock: a wall clip (`CollisionBits = $fd` on every frame
> 6806–6935, `$ff` from 6936 when `x = 767`). The RAM buffer **is** the collision grid (`RendBBuf
> $94d3` writes the very bytes `BlockBufferCollision $e3f0` reads); `decode_area` shows nothing there
> because the terrain template is not an object — `python tools/route/rommap.py --ptr 0x41 --terrain`
> now reproduces the band from ROM alone.

`ImpedePlayerMove $df4b` is the routine that runs on a *horizontal* solid collision. On the stall
frames the collision bookkeeping is unambiguous:

| frame | `x` | `CollisionBits` | `SideCollisionTimer` | `X_Speed` | pad |
|---|---|---|---|---|---|
| 6785 | 468.x | `$fd` (right) | `$10` | 40 → 0 | A+R |
| 6790 | 472.x | `$fd` | `$10` | 0, pushed +1 px/frame | none |
| 6796 | 474.x | `$fd` | `$10` | 0 | A+R hop |
| 6830 | 506.x | `$fd` | `$10` | 0 | B+R |
| 6843 | 539.x | `$ff` | 0 | 40 | — |

From 6785 to 6842 Mario is in the *blocked to the right* state: `X_Speed = 0` every frame and
`Player_X_Position += $01` every frame. He is not running, he is being pushed. `ImpedePlayerMove` is
reached from the **tile** path (`PlayerBGCollision` → `jmp ImpedePlayerMove` at `$dd41`, and via
`StopPlayerMove $ddff`), so the blocker is a solid tile at his right, not a sprite — the only sprite
in the area (slot 5, `Enemy_ID = $2e`, climbing at x = 448) has `PlatformCollisionFlag = 0`.

The band's extent, and the reason the player is not stopped while inside it, are pinned down in
`notes/57` §2–§3. The numbers that matter here: the rock face is `x = 480` (page-1 column 14; the
`x = 464` alter takes effect one column later), the band runs to `x = 767`, the free window above it
is `y 96..143`, and a crossing needs `Y_Position ∈ [92, 135]` at the frame `x+13` passes 480
(`sideC` tests `y+8`, the head probe `y+4`).

### The jump-over experiment, and its false positive

That window is what motivated a targeted search: `shift42.py --metric reach --reach 512 --reachY 127`
reported that a fresh A+RIGHT jump starting at frame 6706 put Mario at x ≥ 512 with `Y_Position ≤
127` on frame 6809, i.e. 25 frames earlier than the TAS. **That hit was an artifact** and the trap is
worth recording: `Y_HighPos $00b5` is the high byte of Mario's y, so a player falling out of the level
wraps `Y_Position` through 0–127 while `Y_HighPos` walks upward. Traced frame by frame, that mutation
has Mario falling down a shaft at x ≈ 310–420 and then parked at x ≈ 450 with `Player_State = 2`,
`X_Speed = 0` and y cycling 95 → 255 → 0 from frame 6826 on. **Any progress metric on this level needs
a liveness test that `Y_Position` wrapping cannot fake** — `Y_HighPos < 2` and `GES ∉ {6, 11}` —
which `shift42.py --metric arrive` now applies.

The jump-over question is now **answered, negatively**, by a clean sweep:
`tools/route/jump42.py --mode jump --start 6740 --end 6786 --k 6 24` = 893 fresh-jump mutations with
the objective "cross `x >= 480` with on-screen `Y <= 135`". 42 of them do cross inside the window —
the geometry does permit it — but **all 42 are slower**: the best (`jump @6767 k=24`) reaches `x >=
600` at f=6887 against the TAS's f=6870, because it lands on top of the band and then has to drop
64 px when the band ends at `x = 767`. Suppressing the 6793/6797 micro-jumps (`--mode nojump`, 38
runs) does not help either. The stall is therefore **forced on this route** and the ~45 frames are
not recoverable by jump timing (`notes/57` §4).

## Search results (this branch)

All runs evaluate the true objective (first frame with `WorldNumber == 7`, TAS = 7723) and replay
from per-frame savestates (bit-identical to power-on replay, `notes/30`).

| tool | neighbourhood | runs | committed | beat 7723 |
|---|---|---|---|---|
| `sweep42.py --start 7700 --end 7722` | single-frame pad changes, warp-room tail | 276 | 28 | **0** |
| `sweep42.py --start 7247 --end 7722` | single-frame pad changes, whole warp room | 5712 | 14 | **0** |
| `sweep42.py --start 6584 --end 7171` | single-frame pad changes, whole underground leg | 7056 | 12 | **0** |
| `shift42.py --mode delay` | insert 1–8 idle frames at any frame 6700–6790 | 728 | 0 | **0** |
| `shift42.py --mode adv` | delete 1–8 frames at any frame 6700–6790 | 728 | 4 (all = 7723) | **0** |
| `shift42.py --mode holdA` | extend an A press by 1–8 frames, 6700–6790 | 728 | 7 (no-ops) | **0** |
| `shift42.py --mode jump` | force a fresh A+RIGHT jump, start 6740–6795, hold 1–24 | 1344 | 1 | **0** |
| `shift42.py --mode nojump` | suppress a jump, start 6740–6795, 1–24 frames | 1344 | 2 | **0** |
| `shift42.py --mode jump --metric arrive` | as above, checked at frame 7171 with a liveness test | 1344 | 1268 alive | **0** |
| `resync42.py` | re-anchor the TAS tail at (F, s) onto a jump-over prefix | 13202 | 0 | **0** |
| `sweep42.py --start 6760 --end 6900 --pads 16` | single-frame pad changes, the stall window (re-run on the corrected model, `notes/57`) | 2256 | 4 | **0** |
| `shift42.py --mode jump --start 6740 --end 6790 --k 1 8` | fresh A+RIGHT jump, stall window (re-run) | 408 | 1 (no-op) | **0** |
| `shift42.py --mode nojump --start 6780 --end 6806 --k 1 4` | suppress 1–4 frames of an A press (re-run) | 108 | 4 (all `+0`) | **0** |
| `jump42.py --mode jump --start 6740 --end 6786 --k 6 24` | fresh jump, **leg-local** metric (`x >= 600`, on-screen y) | 893 | 42 cross `x >= 480` | **0** (best −17) |

### The arrival metric: nothing beats the TAS to the pipe area

`--metric arrive --at 7171` measures how far right Mario is on the TAS's own arrival frame, and
returns `None` if he is dead (`GES ∈ {6,11}`) or below the level (`Y_HighPos ≥ 2`). Baseline is
x = 1348.00 px, which reproduces the TAS exactly.

| probe set | alive at 7171 | best x at 7171 | vs TAS |
|---|---|---|---|
| jump, start 6740–6795, hold 1–24 | 1268 / 1344 | 1348.00 px (`@6740 k=1`, a no-op) | 0 |
| same set, everything that is not a no-op | | 948.88 px | −399 px |

So no jump timing in the stall window reaches the pipe as far along as the TAS does, and the variants
that change anything are hundreds of pixels *behind* by 7171. Read that carefully: it is a statement
about the fragility of the TAS's tail inputs (in the corridor after the stall a 20-px difference
cascades into mistimed jumps), **not** a proof that the stall is unavoidable — the honest summary is
that no member of this neighbourhood is both different and better, which is exactly what a strong
local optimum looks like.

**Methodological caveat — read this before quoting the table.** Every one of these runs keeps the
TAS input for all frames outside the mutated window. Those inputs are *position-sensitive*: a change
that moves Mario even a few pixels usually breaks a later jump and kills the run, which is why the
`jump`/`nojump` rows show almost no commits at all. So the table rules out "a local perturbation of
this trajectory is faster". It does **not** by itself rule out a genuinely different route through the
wall (the jump-over), because such a route needs the *whole* downstream input to be re-derived. That
last question is answered separately, on a leg-local metric that the commit frame cannot see: 893
fresh-jump timings, 42 clear the `y 96..143` window above the band, and **every one of them is ≥17
frames slower at `x >= 600`** (`tools/route/jump42.py`, `notes/57` §4) — so the jump-over branch is
closed, not merely untested. The one thing the `adv` row does establish: deleting up to 4 frames near
6702 still commits at 7723, so the pipe-approach press window is ≥4 frames wide and the leg is not
tight at the mouth.

## Do the transitions quantize? No

The 617 forced frames are four counter-driven hand-offs (`ChangeAreaTimer = $30` plus per-frame load
counters), none of which reads the 21-frame interval timer. Measured by inserting `k` idle frames at
movie frame `t` and reading the commit frame (`python tools/route/shift42.py --mode delay --start 7173
--end 7176 --k 1 4 --top 40`): `commit = 7723 + k + (t - 7173)` for all 16 runs — linear in `k`, never
on the `21m` grid. So a `k`-frame gain inside 4-2 is a `k`-frame gain at the 8-1 warp pipe, and the
bound may be stated in level frames. The 21-frame quantization lives only in level-end hand-offs and is
already formalized (`NesMario/Bounds/Timer.lean`). GES never takes the value `1` in `6043..7723`, so no
vine is on this route. Details: `notes/56-l3-4-2-proof-scope.md` §1.

## Warp room: the rightward excursion

`x` reaches **958** (frames 7587–7627 at `v = 40`), decelerates into the wall at `x ≈ 976` (level
object `ColumnOfSolidBlocks x = 992/1008 page 3` — absolute coordinates from the object stream, so
this one is solid evidence), then runs back left at `v = −40` to `x = 810` and presses DOWN on the
pipe at `x = 800` (object `off=40`, `VerticalPipe`, `b1 = $7a` ⇒ usage-control pipe). The room holds
four 2-tile-wide pipes on page 3 (`x 800/864/928/992`), tops at buffer rows 5–7, floor rows 8–9.

If the pipe at `x = 800` were reachable from the left or from directly above, ~90 frames would be
available; the TAS's shape suggests it is not (the ceiling over the pipe row forces the approach
from the right-hand ledge). This is the highest-value open question for the *positive* direction.

## Collision model — facts pinned down this session (needed for a tight bound)

From `.cache/smb.asm`:

* Block buffer layout: 13 rows × **16 columns**, row stride 16; `Block_Buffer_1 = $0500` (even
  pages) and `Block_Buffer_2 = $05d0` (odd pages — note: **`$05d0`, not `$0600`**; the offset is
  exactly 13·16 = $d0, which is what makes the layout self-consistent). `BlockBufferCollision
  $e3f0` computes the buffer address as `A = (page & 1)<<4 | (x + adder)>>4` and the row index as
  `((Y_Position + BlockBuffer_Y_Adder[y]) & $f0) − $20`, then reads `lda ($06),y`; so
  `cell(page, x, y) = buffer[(page & 1)][((y & $f0) − $20) + ((x & $f0) >> 4)]`.
* The buffer is *pre-filtered* by `BlockBuffLowBounds = $10,$51,$88,$c0` at `$9504`
  (`AreaParserCore`, `cmp` + `bcs`, else store 0): a metatile is kept iff
  `m ≥ bound[(m & $c0) >> 6]`.
* Solidity (head bump) is `CheckForSolidMTiles $df8f` with
  `SolidMTileUpperExt = $10,$61,$88,$c4`; the same `(m & $c0) >> 6` classing
  (`GetMTileAttrib $dfb0`). Combined with the render filter, a **nonzero buffer cell is solid
  except the coin metatiles `$c2/$c3`** (`CheckForCoinMTiles $dfa1`).
* Climbable: `ClimbMTileUpperExt = $24,$6d,$8a,$c6` (`CheckForClimbMTiles $df9a`).
* Player ground collision `$dcfe` (two foot probes), side collision via `ImpedePlayerMove`
  (sets `X_Speed = 0`, `SideCollisionTimer = $10`), landing snaps `Y_Position` to `(y & $f0)`.
* Both 4-2 areas are `AreaType 2` (underground); area 1 header `$38 $11`, underground `$48 $0f`,
  warp room `$10 $51`; the warp-room spawn is `alt = 1` ⇒ `page 1, x = 24`.

## Tooling added (this branch)

| Tool | What it does |
|---|---|
| `tools/route/trace42.py` | per-frame CSV of the 4-2 segment (x24/y24, speed, GES, pipe/warp bytes) + phase table |
| `tools/route/profile42.py` | windowed slack profile per phase: frames, Δx, mean/max `|v|`, sub-cap and stuck-frame counts |
| `tools/route/map42.py` | dumps object streams of the three 4-2 areas (`decode_area` from `tools/bounds_level.py`) and renders a coarse grid |
| `tools/trace/buf.py` | raw `Block_Buffer_1/2` + `MetatileBuffer` dump at a chosen frame |
| `tools/trace/geom.py` | renders the live 13×16 collision grid as `#` (solid) / `$` (coin) / `.` with the player box overlaid |
| `tools/route/sweep42.py` | exhaustive single-/k-frame input mutations in a window, evaluated on the **true objective** (`WorldNumber == 7`), parallel over savestates |
| `tools/route/shift42.py` | sequence-level probes on the TAS stream: `delay` / `adv` / `holdA` / `jump` / `nojump`, with three metrics (`commit`, `reach`, `arrive` + liveness) |
| `tools/route/resync42.py` | re-anchors the TAS tail at `(F, s)` onto a mutated prefix and measures the commit frame |
| `tools/route/obs42.py` | terrain template vs buffer grid, `TerrainControl` timeline, all six `PlatformCollisionFlag` slots, stall detector |
| `tools/route/jump42.py` | timed jump / no-jump sweeps with an on-screen-y crossing metric (liveness-safe) |
| `tools/route/recheck57.py` | asserts every claim of `notes/57` (ROM tables + emulator) |
| `tools/route/rommap.py --terrain` | prints the rendered terrain template per column from ROM |
| `tools/trace/grid42.py` | renders the live 13×16 collision grid (buffer chosen by page LSB) with the player box overlaid |
| `tools/trace/spr.py` | dumps the six sprite slots (`Enemy_ID`, state, position, speeds) around a frame |
| `tools/route/recheck55.py` | replays the TAS and prints PASS/FAIL for every claim in this note (frame budget, phase spans, both distance bounds, cap-frame count, sub-cap runs) |

## Verdict: what this does and does not establish

**Established.** (i) The 4-2 frame budget is 1681 frames, 617 of them ROM-driven; the controlled
1064 are 588 underground + 476 warp room, and only 58 of the 588 are the stall. (ii) A pure
distance/acceleration lower bound cannot reach the 13-frame scale: it gives 525 + 442 = 967 against
1064 controlled frames, so 97 frames are structure (the stall, the ramp, and forced vertical motion),
and the bound can only become sharp by encoding the terrain. (iii) **No input in 13 000+ structured
probes of the 4-2 segment produces an earlier commit than 7723** — single-frame mutations over the
whole underground leg and the whole warp room, frame insertions/deletions of length 1–8, jump
on/off timing sweeps over the stall window, and 13 202 tail re-anchorings. (iv) The warp room's
rightward excursion (958 → back to 810) is the single largest removable block on the leg, ~90 frames,
and it survives a 5712-run single-frame sweep.

**Established this session, with a caveat.** (a) The stall is *forced on this route*: the blocker is
the static terrain band `x 480..767` rows r07..r12 (`notes/57`), `PlatformCollisionFlag ≡ 0` over
6566–6932 excludes a sprite or platform carry, the `y 96..143` window above the band *is* crossable
but all 42 crossings of an 893-timing jump sweep are ≥17 frames slower at `x = 600`, and suppressing
the 6793/6797 micro-jumps is no better. The underground bound therefore tightens to **≥570 frames**
(`525 + 45`-frame stall floor) — 18 frames of slack, not 63 — and the controlled leg to 1012 frames,
52 of slack instead of 97.

**Still not established.** (b) No frame-accurate lower bound exists yet: a route that re-derives the
whole input after the crossing is not excluded, so the "13 frames needed" question remains
*unresolved in print* — what we have is a strong local-optimality result plus an honest accounting of
the structural frames (52 now, 97 before).

For the write-up the user wants (negative evidence: a whole-frame-rule save from 4-2 is not on the
table), the defensible claim is the empirical one — 13 000+ probes, no gain — plus the structural one:
the only block big enough to matter (the 58-frame stall, 45 frames of lost cap-speed travel) is also
the one that every local probe fails to touch, and the clearance above it (`y 96..143`) is crossable
in one jump but 17+ frames more expensive than the wall clip (893-run sweep, `tools/route/jump42.py`).

## Next steps

1. ~~The one real open question on this leg~~: **answered** in `notes/57` §4 — a jump can clear the
   window (`Y_Position ∈ [92,135]` at `x = 480`) but every one of 893 timings is ≥17 frames slower by
   `x = 600`, so the stall is forced. What remains is a planner that re-derives the whole suffix, not
   a jump timing.
2. If such a planner exists, run it on the underground leg (`6584–7171`) with objective = earliest frame
   at `x = 1328, y = 128` (pipe mouth), then convert to a commit frame end-to-end.
3. Tight bound: per-obstacle "cannot run at 40 here" lemmas from the collision model above, in the
   style of `notes/48`'s `accel_step`, composed as `LB = 617 forced + Σ obstacle-limited legs`. The
   band lemma is now available in the form the old note asked for — "crossing the solid band costs
   ≥ 45 frames at cap speed" — because the band exists in the ROM map (`rommap.py --terrain`) and the
   depenetration push (+1 px/frame, `notes/57` §3) bounds how fast a player can enter it.
4. Warp room: decide whether the pipe at `x = 800` is reachable without the rightward excursion.
