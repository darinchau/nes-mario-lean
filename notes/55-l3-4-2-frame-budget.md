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
frames of pipe approach. Inside the stall Mario is bumped (`x` advances +1.0 px/frame for six frames
at `v = 0`, i.e. he is being *carried*, not running), then lands, makes two short hops, cannot jump
at 6826–6842 (`pad = 65` with `Player_State` staying 0, so a ceiling or a sprite is in the way), and
only resumes at 6843. At 6785–6792 every block-buffer cell under Mario's box is free
(`tools/trace/geom.py`), so the tile map does not explain the stop; `ImpedePlayerMove` is reached from
`PlatformSideCollisions $dbf5` (sprite platforms) and from `StopPlayerMove $ddff`, so the blocker is a
**sprite platform/lift interaction**, not a wall. That is the one place a ≥13-frame gain could come
from on this leg, and single-frame mutations do not reach it.

## Warp room: the rightward excursion

`x` reaches **958** (frames 7587–7627 at `v = 40`), decelerates into the wall at `x ≈ 976`
(level object `ColumnOfSolidBlocks x = 992/1008 page 3`; buffer shows solid at page-3 cols 14–15),
then runs back left at `v = −40` to `x = 810` and presses DOWN on the pipe at `x = 800`
(object `off=40`, `VerticalPipe`, `b1 = $7a` ⇒ usage-control pipe). The room holds four 2-tile-wide
pipes on page 3 (`x 800/864/928/992`), tops at buffer rows 5–7, floor rows 8–9.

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
| `tools/route/recheck55.py` | replays the TAS and prints PASS/FAIL for every claim in this note (frame budget, phase spans, both distance bounds, cap-frame count, sub-cap runs) |

## Search result so far

* `sweep42.py --start 7700 --end 7722` (23 mutable frames × 12 pads = 276 mutations, each run to
  the commit with 60 frames of slack): **0 mutations beat frame 7723**; 28 still committed (all at
  ≥ 7723). Baseline from a savestate reproduces the commit exactly (7723), so the harness is sound.
* The full warp-room sweep (476 × 12 = 5712 runs) and the underground sweep were started and then
  stopped for the branch cut — they need a re-run on a machine where the pool does not contend
  (`mp.Pool` with 20–24 workers on this box).

## Next steps

1. Re-run the full sweeps (`7247–7722`, `6584–7171`) and a `--pair 2` pass over
   `7620–7722` and `6760–6830` (the two slack clusters).
2. Replace the ad-hoc sweep with a progress-beam on the underground wall window
   (`6740–6870`, objective: max `x` at window end) — a 26-frame stall is beyond single-frame
   mutation reach.
3. Tight bound: per-obstacle "cannot run at 40 here" lemmas from the collision model above, in the
   style of `notes/48`'s `accel_step`, then compose `LB = 617 forced + Σ obstacle-limited legs`
   and compare with 1064 controlled frames. Target: `F − LB ≤ 13` or an explicit witness.
4. Positive direction: decide whether the warp-room pipe at `x = 800` is reachable without the
   rightward excursion (ceiling over the pipe row).
