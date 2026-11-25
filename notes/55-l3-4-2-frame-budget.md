# 55 — L3: 4-2 frame budget (level start → 8-1 warp pipe) and where a ≥13-frame gain could hide

Status: current. Branch `l3-42-frame-budget` (based on `5c292d2`). Follows `notes/43`, `notes/44`,
`notes/48`, `notes/54` (L3 lead).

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

| # | Phase | Frames | n | Kind |
|---|---|---|---|---|
| 1 | 4-2 area 1 load (`GES 0`) | 6043–6206 | 164 | forced |
| 2 | area 1 intro: auto-walk → side pipe (`GES 7`) | 6207–6540 | 334 | forced (`AutoControlPlayer`) |
| 3 | area 2 (underground) load (`GES 0`) | 6541–6566 | 26 | forced |
| 4 | area 2 entrance (`GES 7`) | 6567–6583 | 17 | forced |
| 5 | **underground control** (`GES 8`) | 6584–7171 | **588** | searchable |
| 6 | vertical pipe entry (`GES 3`) | 7172–7221 | 50 | forced (`ChangeAreaTimer = 48`) |
| 7 | warp-room load (`GES 0`) | 7222–7245 | 24 | forced |
| 8 | `GES 7` warp-room entrance | 7246 | 1 | forced |
| 9 | **warp-room control** (`GES 8`) | 7247–7722 | **476** | searchable |
| 10 | pipe entry = objective | 7723 | 1 | — |

Total 1681 frames, of which 617 are ROM-forced and **1064 are player-controlled** (phases 5, 9).
Only the 1064 need a search- or physics-based argument.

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
* **Warp room** (phase 9): the TAS path is `x 24 → 958 → 810`, i.e. ≥ 1082 px of travel (the
  rightward excursion to the wall at `x ≈ 976` and back is *required by the TAS's own solution*;
  whether the pipe is reachable without it is an open search question, not a bound). Bound:
  `n ≥ (1082·16 + 6080)/640 = 36.6` → **≥ ~433 frames** plus turn-around; TAS 476.

A pure distance bound is therefore ~65 frames loose on the underground and ~40 on the warp room:
**it cannot certify a ≤13-frame optimality gap.** A tight bound has to show that specific frames
*cannot* run at `v = 40`, i.e. it needs the tile geometry per obstacle (see "Collision model"
below) plus a vertical-motion argument. That is the remaining work.

## Where the underground's slack actually sits (profile, `tools/route/profile42.py`)

456 of 588 frames run at the 40 cap. The sub-cap frames cluster in exactly three places:

1. **frames 6584–6624** — cold start: `v: 0→40` (acceleration ramp, unavoidable, already inside
   the distance bound).
2. **frames 6778–6804, `x ≈ 470–490`** — `v` collapses to `0…21` for ~26 frames with `y` at floor
   level: Mario runs into something and the side-collision path (`ImpedePlayerMove`, which zeroes
   `X_Speed`) stops him. This is the single largest loss (~20 frames of distance-equivalent).
3. **frames 7164–7171** — pipe approach: `v` drops `40 → 17` over the last ~6 frames to land on
   the mouth and press DOWN.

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
  pages), `Block_Buffer_2 = $0600` (odd pages) — selected by the page LSB in
  `BlockBufferCollision $e3f0`/`GetBlockBufferAddr $9be1`; row = `(Y_Position & $f0) − $20`.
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
