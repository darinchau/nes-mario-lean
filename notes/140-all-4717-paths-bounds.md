# Lower bounds across all 4,717 valid paths in `RouteGraph.routePaths`

## Summary

We decoded **all 34 area-data blobs** (`$9D2C`/`$9D4E`, 1,635 objects) and **all 34 enemy-data
streams** (`$9CE4`/`$9D06`, 1,088 bytes) directly from the full 32 KiB PRG image
`NesMario.smbPrg` (`NesMario/Rom.lean`), derived conservative ROM-based edge lower bounds
handling every `row-$0E` sub-area shortcut (coin rooms, water rooms, cloud bonus rooms) and
the water horizontal speed cap, and proved across **all 4,717 paths** in
`RouteGraph.routePaths` (and, via inductive DAG DP, across **all valid `routePath`s of any
length**):

- Minimum cost over all 4,717 paths: **`13,389`** (`referencePath` = `13,389`).
- Minimum cost over all 4,716 non-`referencePath` paths: **`13,389`** (all 16 `{1, 4, 8}`
  skeleton paths tie under `edgeCost`).
- Minimum cost over all **4,701 non-`{1, 4, 8}` paths** (warpless, every wrong warp to
  Worlds 2, 3, 5, 6, or 7, and every extra-level/pipe detour): **`18,714` > `17,671`**
  (**+1,043 frames** above HappyLee's 4:54.032 objective — **without** using the `GameTimer`
  A2 refund, `FlagpoleSlide`, or Task 3 flag raise!).
- The **exact** subset of `routePaths` with `pathCost p ≤ 17,671` is precisely the **16**
  `{1, 4, 8}` skeleton paths (`refSkeletonPaths`).

Files created:
- [AllAreaDecode.lean](file:///C:/Users/User/.gemini/antigravity-cli/worktrees/2c327d1f-429e-401a-b17a-0dc9aa652b50/swarm-all-paths-addfb996/NesMario/Bounds/AllAreaDecode.lean)
- [AllPaths.lean](file:///C:/Users/User/.gemini/antigravity-cli/worktrees/2c327d1f-429e-401a-b17a-0dc9aa652b50/swarm-all-paths-addfb996/NesMario/Bounds/AllPaths.lean)
- [all_paths_bounds.py](file:///C:/Users/User/.gemini/antigravity-cli/worktrees/2c327d1f-429e-401a-b17a-0dc9aa652b50/swarm-all-paths-addfb996/tools/route/all_paths_bounds.py)

No forbidden/shared files were modified (`NesMario.lean`, `NesMario/All.lean`,
`notes/README.md`, `RouteGraph.lean`, `Level.lean`, `RoutePathBounds.lean`, `Proofs/*`,
`Endgame/*` untouched).

---

## 1. Full 34-area & 34-enemy-stream ROM verification (`AllAreaDecode.lean`)

Every table and stream is read straight from `NesMario.smbPrg` via `prgByte?` / `prgByte`
(no hand-copied ROM bytes):

| Theorem | What it certifies |
|---|---|
| `prgTables_eq_level` | All 8 pointer tables (`$9CB4..$9D6F`), `PlayerStarting_X_Pos` (`$9116 = [40, 24, 56, 40]`), `WarpZoneNumbers` (`$87F2`), and `GameTimerData` (`$912D = [0x20, 0x04, 0x03, 0x02]`) match `Bounds.Level` and `RouteGraph`. |
| `prgAll34AreasTerminate_true` | All 34 area-data streams hit `$FD` within 200 object pairs (1,635 objects total). |
| `prgAll34EnemiesTerminate_true` | All 34 enemy-data streams hit `$FF` within 200 records (1,088 bytes total). |
| `prgDecodeArea_eq_level` | All 15 legs of `Bounds.route` decode identically from `smbPrg` and `Bounds.Level`. |
| `prgRow0e_eq_level` | All 4 enemy streams embedded in `Bounds.Level` (`$25, $C2, $41, $02`) match identically. |
| `prgEnemy_2f_eq_ff` | Missing 4-2 warp room fact: `prgEnemyAddr 0x2F = 0x9FFA`, `prgEnemyBytes 21 = [0xFF]`, `prgByte 0x9FFA = 0xFF`, `prgRow0eOverrides 0x2F = []`. |
| `vineBlockTable_eq_bddf` | `BlockCode` (`$BDC0`) entry `5` (`$BDCA`) is `$BDDF` (`VineBlock`), confirming `kind = 0, id = 5` is the vine brick in both ground (`$56`) and non-ground (`$5B`) levels. |
| `prgRouteEdges_eq_graph` | Across all 144 valid keys, scanning all 34 enemy streams produces the **exact same** edge lists as `RouteGraph.routeEdges` — closing the `notes/112` gap about the 30 un-embedded enemy streams. |
| `prgWarpKeys_exact` | Only `1-2` (`$C0`) and `4-2` (`$41`, override `$2F`) contain `ScrollLockObject_Warp`. |
| `coinRoomOrSelfOnly_true` | No 2-hop non-self sub-area chains exist outside `8-4`'s `$65`/`$E5` self-loop and shared coin room `$42`/`$C2`. |
| `flatMinRamp_eq_rampBoundC` | Pure kernel proof (no `native_decide`) that `rampBoundC 0 2 D = (256 * D + 6080 + 639) / 640` for all `D ≥ 27` (`rampDistC 0 2 n = 640 * n - 6080` for `n ≥ 20`). |

---

## 2. Conservative edge-cost model & HappyLee cross-check

For each valid `u = (world, level, area)` and outgoing edge `e = (v, kind)`:

- **Load (`entryLoadCost u`)**: `151` frames (`Load.levelLoadFrames`, `ScreenTimer = 7`) charged
  at `u`, except `0` on the four post-intro sub-levels `1-2/a2`, `2-2/a2`, `4-2/a2`, `7-2/a2`
  (`DisableIntermediate = 1` at `$B095`).
- **Travel (`travelCost ptr D`)**: `max (flatMin cap D) (flatMinRamp D)` with `cap = 384` for
  water areas (`areaType ptr = 0`, `X_Physics` `$B51C` → `MaxRightXSpdData[1] = $18`) and
  `cap = 640` otherwise.
- **Sub-area shortcuts (`subAreaMinCostWith`)**: takes `min` over direct travel and every
  `row-$0E` override matching `u.world` that returns to `ptr` mod `0x80` (matching halfway-flag
  bit 7 so `$42` and `$C2` match properly!). Coin/water rooms require `VerticalPipe` entry +
  `48 + 26 = 74` each way (omitting the 96-frame `EntrMode2` rise) + min `ExitPipe`/`WaterPipe`
  sub-area travel; cloud rooms (`$2B`, `$34`) use `VineBlock` (`id = 5`) entry + `26` reload each
  way + `0` sub-area travel. This catches all 5 real ROM shortcuts:
  - `1-1` (`$25 → $C2`): `814` (vs `1,255` direct)
  - `2-1` (`$28 → $2B`): `821` (vs `1,268` direct)
  - `3-1` (`$24 → $34`): `1,128` (vs `1,268` direct)
  - `5-2` (`$31 → $2B`): `1,039` (vs `1,268` direct)
  - `6-2` (`$23 → $C2`): `584` (vs `1,370` direct)
- **Exit timers**:
  - `flagpole`: `106` (`DelayToAreaEnd`, `$D399`, `#$06` interval ticks).
  - `world`: `106` (`WorldEndTimer`, `$8458`, `#$06` interval ticks).
  - `pipe`: `IntroPipe` / `WaterPipe` + `48 + 26 = 74`. For non-intro, non-water areas,
    `NextArea` (`$B315`) has only two callers in `decompiled.html`: flagpole (`$B2FD`) and
    `IntroEntr` (`$B098`), so `pipeStrict = true` charges their flagpole cost on hypothetical
    `RouteGraph` `.pipe` edges.
  - `warpLeft`/`warpMiddle`/`warpRight`: min over `wp ∈ prgWarpPointers u`, using warp pipes in
    `[warpX - 512, warpX)` just before `ScrollLockObject_Warp`, plus `48` (`ChangeAreaTimer`).
    For `4-2 → $2F`, min over base `VerticalPipe` (`1328`) and `VineBlock` (`1008`) + `26`
    reload + `$2F` warp pipe (`784 - 24 = 760`) + `48` = `785`.
- **World 8-4 terminal**: `finalCost84Proven = 151 + 2,076 = 2,227`
  (`EightFour.eightFourBoundRampProven`), with sensitivity `finalCost84Raw = 151 + 1,443 = 1,594`
  (raw axe + `$02` water shortcut, not assuming the 5-room chain).

Cross-check against `.cache/route/movie_graph.json` (`happylee_4m54_032_official.fm2`,
`edgeCost_reference_le_happylee` and `tools/route/all_paths_bounds.py`):

| Transition | `edgeCost` | HappyLee frames | Slack |
|---|---:|---:|---:|
| `1-1/a0 → 1-2/a1` (`flagpole`) | 1,071 | 1,943 | +872 |
| `1-2/a1 → 1-2/a2` (`pipe`) | 277 | 499 | +222 |
| `1-2/a2 → 4-1/a0` (`warp-L`) | 1,175 | 1,323 | +148 |
| `4-1/a0 → 4-2/a1` (`flagpole`) | 1,685 | 2,276 | +591 |
| `4-2/a1 → 4-2/a2` (`pipe`) | 277 | 499 | +222 |
| `4-2/a2 → 8-1/a0` (`warp-L`) | 785 | 1,182 | +397 |
| `8-1/a0 → 8-2/a1` (`flagpole`) | 2,651 | 3,090 | +439 |
| `8-2/a1 → 8-3/a2` (`flagpole`) | 1,627 | 2,143 | +516 |
| `8-3/a2 → 8-4/a3` (`flagpole`) | 1,614 | 2,101 | +487 |
| `8-4` final (`finalCost84Proven`) | 2,227 | 2,811 | +584 |
| **Total** | **13,389** | **17,867** | **+4,478** |

Every single edge bound is strictly below HappyLee's measured segment duration.

---

## 3. All-4,717-path elimination results

Verified identically by (a) direct single-pass enumeration over all 4,717 paths in `routePaths`
(`allPathsCensusCheck_true`), (b) pure inductive DAG DP over the 144-key DAG covering valid
paths of **any** length (`dpAll_le_pathCost`, `dpOther_le_pathCost`), and (c) independent Python
script `tools/route/all_paths_bounds.py` (**0 diffs**):

| World set visited | Paths | Min `pathCost` | Margin vs `17,671` |
|---|---:|---:|---:|
| `(1, 4, 8)` (reference skeleton) | 16 | **13,389** | −4,282 |
| `(1, 3, 4, 8)` (`1-2 → 3-1`) | 16 | **18,714** | **+1,043** |
| `(1, 4, 7, 8)` (`4-2 → 7-1`) | 80 | **18,794** | **+1,123** |
| `(1, 4, 6, 7, 8)` (`4-2 → 6-1`) | 80 | 23,530 | +5,859 |
| `(1, 2, 3, 4, 8)` (`1-2 → 2-1`) | 180 | 23,807 | +6,136 |
| `(1, 3, 4, 7, 8)` | 80 | 24,119 | +6,448 |
| `(1, 4, 5, 6, 7, 8)` (`4-2 → 5-1`) | 180 | 28,708 | +11,037 |
| `(1, 3, 4, 6, 7, 8)` | 80 | 28,855 | +11,184 |
| `(1, 2, 3, 4, 7, 8)` | 900 | 29,212 | +11,541 |
| `(1, 2, 3, 4, 6, 7, 8)` | 900 | 33,948 | +16,277 |
| `(1, 3, 4, 5, 6, 7, 8)` | 180 | 34,033 | +16,362 |
| `(1, 2, 3, 4, 5, 6, 7, 8)` (warpless) | 2,025 | 39,126 | +21,455 |

### Sensitivity checks (all proved in `AllPaths.lean` via `dpOther_le_pathCost`)

| Variant | `min_all` | `min_non_skeleton` | Margin vs `17,671` |
|---|---:|---:|---:|
| Primary (`edgeCost`, `finalCost84Proven = 2,227`) | 13,389 | **18,714** | **+1,043** |
| `raw84` (no `EightFour.lean` 5-room chain, `1,594`) | 12,756 | **18,081** | **+410** |
| `allBricks` (all `BrickWithItem` IDs `{4,5,6,8}` as vines) | 13,159 | **18,222** | **+551** |
| `no73Load` (`2-3` and `7-3` level loads dropped to `0`) | 13,389 | **18,643** | **+972** |
| `raw84 + allBricks` (Python check only) | 12,526 | 17,589 | −82 |
| `zeroPipe` (phantom `.pipe` edges cost `0`, Python check only) | 10,935 | 16,260 | −1,411 |

Pure travel + level load + `DelayToAreaEnd`/`WorldEndTimer`/`ChangeAreaTimer` **already**
eliminates all 4,701 non-`{1, 4, 8}` paths by +1,043 frames without needing the `GameTimer` A2
refund (which would add another ~1,500 frames to `{1, 4, 8}` and ~2,200+ to `{1, 4, 7, 8}`).

---

## 4. `RoutePathBounds.pathRouteCases_floor` bridge & remaining machine obligations

Two subtle findings surfaced while wiring `AllPaths.lean` to `RoutePathBounds.lean`:

1. **`Coverage.routeFloor` base case**: `NesMario/Bounds/Coverage.lean` defines
   `routeFloor [] = 0`, so `min c.bound (routeFloor []) = 0` for every nonempty case list.
   Accordingly, `allPaths_pathRouteCases_floor_bridge` invokes `pathRouteCases_floor` directly,
   while `allPaths_floor_ge_13389` / `nonSkeleton_floor_ge_18714` extract the actual uniform
   bounds (`13,389` and `18,714`) via `RoutePathBounds.pathRouteCases_coverage` +
   `Coverage.exists_case_bound` + `listMin_le_mem`.
2. **Two unreachable duplicate-destination keys**: `(0, 3, 2)` and `(3, 3, 2)` have duplicate
   destinations in `RouteGraph.routeEdges`, but neither is reachable from `⟨0, 0, 0⟩` because
   `level ≤ area` holds along every edge (`routeEdges_preserves_le`, `reachableDestsNodup_true`).
   This also yields an algebraic proof of `routePaths_nodup` without an O(n²) check.

To turn the combinatorial elimination `allPaths_elim_to_skeleton` into an unconditional
exact-NES theorem, two machine-level obligations remain (explicit hypotheses, never axioms):
1. `GraphTraceCoverage entry routePaths` (no-ACE / `RouteStep` closure + valid table indices).
2. `PerEdgeCostObligation entry` (each machine transition `u → v` consumes at least
   `minEdgeCostWith edgeCost u v` frames, including exclusion of phantom `.pipe` edges on
   non-intro/non-water levels, plus `finalCost84Proven ≤ fin` on World 8-4).
