# 144 — Exact 16-Path `{1, 4, 8}` Collapse, V2 Global Margin (`21,691`), and `RouteOnePlayer` Bridge

Status: **complete** (Wave 2, branch `wave2-all-paths`, base `521fd0d`).

Owned files created:
- [SkeletonPaths.lean](file:///C:/Users/User/.gemini/antigravity-cli/worktrees/2c327d1f-429e-401a-b17a-0dc9aa652b50/swarm-all-paths-addfb996/NesMario/Bounds/SkeletonPaths.lean) (namespace `NesMario.Bounds.SkeletonPaths`)
- [skeleton_paths_check.py](file:///C:/Users/User/.gemini/antigravity-cli/worktrees/2c327d1f-429e-401a-b17a-0dc9aa652b50/swarm-all-paths-addfb996/tools/route/skeleton_paths_check.py)
- [144-skeleton-16-paths-and-route-bridge.md](file:///C:/Users/User/.gemini/antigravity-cli/worktrees/2c327d1f-429e-401a-b17a-0dc9aa652b50/swarm-all-paths-addfb996/notes/144-skeleton-16-paths-and-route-bridge.md)

No shared or existing files were edited (`NesMario.lean`, `NesMario/All.lean`, `notes/README.md`,
`AllAreaDecode.lean`, `AllPaths.lean`, `RouteOnePlayer.lean`, and all `Endgame/*` untouched).

## Summary

Wave 1 (`notes/140`) proved that every one of the `4,701` non-`{1, 4, 8}` paths in
`RouteGraph.routePaths` costs at least `18,714 > 17,671` frames, leaving `16` `{1, 4, 8}` skeleton
paths. This module closes all four Wave 2 objectives:

1. **ROM-unreachability collapses 15 of the 16 skeleton paths** (`romLegal_skeleton_eq_reference`):
   only `referencePath` (`[5]`) survives; and across all `4,717` paths, **`4,697` are eliminated**,
   leaving exactly **`20` ROM-legal paths** (`romLegal_all_4717_count`), all `19` non-reference
   ones visiting worlds outside `{1, 4, 8}`.
2. **Upgraded V2 global margin (`edgeCostV2`)** combining `EndLevelCoupling` (Task 3 `+32` +
   A2 timer refund from each area's header byte 0), `FrameRuleRooms` exact `F - 7` flagpole trigger,
   and `Room84Early` Tier 1 (`2,622`) pushes **all `4,701` non-skeleton paths** (and all `19`
   non-reference ROM-legal paths) to **`≥ 21,691`** frames (**`+4,020` above `17,671`**,
   **`+1,691` above `20,000`**), with `referencePath = 15,619` (`16,183` replacing `4-2/a1 + 4-2/a2`
   with `Room42Main.world42_tier1_ge_1626`, zero double-counting).
3. **Sub-variants inside `{1, 4, 8}`**: prices `1-1` direct vs coin room (`1-1` direct costs
   `1,613` `vPot` / `1,751` with `T3 + T4`, exceeding HappyLee's actual coin-room leg `1,463` /
   `1,748` post-load even giving direct `0` frames for Task 0) and `4-2` pipe (`913`) vs vine
   (`785` raw + `notes/75` `AltEntranceControl = 2` penalty `≥ 291` → `1,076`, end-to-end `≥ 1,948`).
4. **Machine bridge to `RouteOnePlayer.onePlayer_last_segment_mem_routePaths`**: connects the
   1-player frame-route invariant directly to `AllPaths` and `SkeletonPaths`, yielding
   `compressKeys seg = referencePath` (and reset-free corollary
   `onePlayer_noReset_romLegal_eq_reference_v2`) under explicit hypotheses.

---

## 1. Exact ROM Dispatch Certification & 16-Path Collapse

### 1.1 ROM evidence (`romDispatchCert_true`, `entrCtrl_67_unique_29`)

Auditing `decompiled.html` and certifying the raw bytes straight from `NesMario.smbPrg`:

- **All writers to `WorldNumber` (`$075F`), `LevelNumber` (`$075C`), `AreaNumber` (`$0760`)**:
  `GoContinue` (`$830E`, reset), `PlayerEndWorld` (`$846F`, `.world`), `HandlePipeEntry` warp
  (`$DF26`, `.warp`), and `NextArea` (`$B315`, `inc AreaNumber`).
- **All callers of `NextArea` (`$B315`)** (only 3 sites in the entire ROM):
  - `$B305` (`bne NextArea`) and `$B310` (`bcc NextArea`): fallthrough from `$B2FD: inc LevelNumber`
    inside `PlayerEndLevel` (`GES = 5`, entered from `FlagpoleRoutine` `$B8A8`, entered from
    `HandleClimbing` `$DE73`) — increments both `LevelNumber` and `AreaNumber` (`.flagpole`).
  - `$B098` (`jmp NextArea`): `IntroEntr` inside `PlayerEntrance` (`$B078..$B09A`), gated on
    `PlayerEntranceCtrl ∈ {6, 7}` — increments `AreaNumber` only (`.pipe`).
- **`HalfwayPage` (`$904F..$9053`)**: overwrites `PlayerEntranceCtrl := 0x02` (`∉ {6, 7}`).
- **Exhaustive scan of all 34 area blobs & 34 enemy streams (`entrCtrl_67_unique_29`)**:
  - Only blob index `12` (`$A832`, pointer `0x29`, header `0x38`) has `(hdr0 / 8) % 8 ∈ {6, 7}`
    (`PlayerEntranceCtrl = 7`).
  - Across all 36 world-area slots, `0x29` occurs **only** at `(0,1), (1,1), (3,1), (6,1)`
    (`1-2`, `2-2`, `4-2`, `7-2` intro rooms).
  - Across all 34 enemy streams, **zero** `row-$0E` redirects target `ptr % 128 = 0x29`.
  - `$A832` (`38 11 0F 26 AD 40 3D C7 FD`) contains **zero** `FlagpoleObject`s (`kind = 4, id = 1`)
    and `prgRow0eOverrides 0x29 = []`.
- Note: `1-2` (`0xC0`), `2-2` (`0x01`), `4-2` (`0x41`), and `7-2` (`0x01`) all have a same-world
  `row-$0E` exit to `0x25` page 11 (which contains a `FlagpoleObject`), so `hasFlagpoleOrRow0e`
  keeps their `.flagpole` edges to `-3` legal.

### 1.2 All 16 `{1, 4, 8}` skeleton paths (`skeleton16Explicit`)

`refSkeletonPaths_eq_explicit` verifies exact equality with `AllPaths.refSkeletonPaths`
(`F` = `.flagpole`, `P` = `.pipe`):

| Idx | `(l1, l2, l4, l5)` | World 1 / World 4 transitions | ROM-legal? | Illegal edge(s) |
|---:|---|---|---|---|
| 0 | `(1, 2, 1, 2)` | `(0,0,0) F (0,1,1) F (0,2,2)`, `(3,0,0) F (3,1,1) F (3,2,2)` | No | `(0,1,1) F` (`0x29` no flagpole), `(3,1,1) F` (`0x29` no flagpole) |
| 1 | `(1, 2, 1, 1)` | `(0,0,0) F (0,1,1) F (0,2,2)`, `(3,0,0) F (3,1,1) P (3,1,2)` | No | `(0,1,1) F` |
| 2 | `(1, 2, 0, 1)` | `(0,0,0) F (0,1,1) F (0,2,2)`, `(3,0,0) P (3,0,1) F (3,1,2)` | No | `(0,1,1) F`, `(3,0,0) P` (`0x22` `entr=2`), `(3,0,1) F` (`0x29`) |
| 3 | `(1, 2, 0, 0)` | `(0,0,0) F (0,1,1) F (0,2,2)`, `(3,0,0) P (3,0,1) P (3,0,2)` | No | `(0,1,1) F`, `(3,0,0) P` |
| 4 | `(1, 1, 1, 2)` | `(0,0,0) F (0,1,1) P (0,1,2)`, `(3,0,0) F (3,1,1) F (3,2,2)` | No | `(3,1,1) F` |
| **5** | **`(1, 1, 1, 1)`** | **`(0,0,0) F (0,1,1) P (0,1,2)`, `(3,0,0) F (3,1,1) P (3,1,2)`** | **Yes (`referencePath`)** | **none** |
| 6 | `(1, 1, 0, 1)` | `(0,0,0) F (0,1,1) P (0,1,2)`, `(3,0,0) P (3,0,1) F (3,1,2)` | No | `(3,0,0) P`, `(3,0,1) F` |
| 7 | `(1, 1, 0, 0)` | `(0,0,0) F (0,1,1) P (0,1,2)`, `(3,0,0) P (3,0,1) P (3,0,2)` | No | `(3,0,0) P` |
| 8 | `(0, 1, 1, 2)` | `(0,0,0) P (0,0,1) F (0,1,2)`, `(3,0,0) F (3,1,1) F (3,2,2)` | No | `(0,0,0) P` (`0x25` `entr=2`), `(0,0,1) F` (`0x29`), `(3,1,1) F` |
| 9 | `(0, 1, 1, 1)` | `(0,0,0) P (0,0,1) F (0,1,2)`, `(3,0,0) F (3,1,1) P (3,1,2)` | No | `(0,0,0) P`, `(0,0,1) F` |
| 10 | `(0, 1, 0, 1)` | `(0,0,0) P (0,0,1) F (0,1,2)`, `(3,0,0) P (3,0,1) F (3,1,2)` | No | `(0,0,0) P`, `(0,0,1) F`, `(3,0,0) P`, `(3,0,1) F` |
| 11 | `(0, 1, 0, 0)` | `(0,0,0) P (0,0,1) F (0,1,2)`, `(3,0,0) P (3,0,1) P (3,0,2)` | No | `(0,0,0) P`, `(0,0,1) F`, `(3,0,0) P` |
| 12 | `(0, 0, 1, 2)` | `(0,0,0) P (0,0,1) P (0,0,2)`, `(3,0,0) F (3,1,1) F (3,2,2)` | No | `(0,0,0) P`, `(3,1,1) F` |
| 13 | `(0, 0, 1, 1)` | `(0,0,0) P (0,0,1) P (0,0,2)`, `(3,0,0) F (3,1,1) P (3,1,2)` | No | `(0,0,0) P` |
| 14 | `(0, 0, 0, 1)` | `(0,0,0) P (0,0,1) P (0,0,2)`, `(3,0,0) P (3,0,1) F (3,1,2)` | No | `(0,0,0) P`, `(3,0,0) P`, `(3,0,1) F` |
| 15 | `(0, 0, 0, 0)` | `(0,0,0) P (0,0,1) P (0,0,2)`, `(3,0,0) P (3,0,1) P (3,0,2)` | No | `(0,0,0) P`, `(3,0,0) P` |

All 16 paths share the tail `(3,*,2) warpLeft (7,0,0) F (7,1,1) F (7,2,2) F (7,3,3)`.

---

## 2. Upgraded V2 Edge-Cost Model & Global Margin (`21,691`)

`edgeCostV2` extends `AllAreaDecode.edgeCost` with:
- `EndLevelCoupling` Task 3 flag raise (`flagRaiseFrames starFlagInitY = 32` per flagpole),
- `EndLevelCoupling` A2 timer refund (`segRefundBound` direct, `segRefund3Bound` for `row-$0E`
  sub-area detours), driven by `prgTimerInit` read directly from each area's header byte 0 in
  `NesMario.smbPrg` (`timerInit_matches_endLevelCoupling`: `[401, 401, 301, 401, 301]`),
- `FrameRuleRooms` exact flagpole trigger (`F - 7`, i.e., `tx + 9`),
- `Room84Early.world84_tier1_ge_2622` (`finalCost84V2 = 151 + 2,622 = 2,773`).

Note on non-double-counting:
- `Room42Main.world42_tier1_ge_1626` (`1,626`) is **not** added on top of `4-2/a1` or `4-2/a2`;
  `ref_v2_with_room42_eq` *replaces* the disjoint pair `277 + 785 = 1,062` with `1,626` on the
  `4-2 → 8-1` reference route (`15,619 - 1,062 + 1,626 = 16,183`), and is omitted on `4-2 → 6-1/7-1`.
- For `fpR0e` flagpole exits (`1-2`, `2-2`, `4-2`, `7-2` exiting through `0x25` page 11), `edgeCostV2`
  conservatively leaves A2 and Task 3 off (`+0`), strictly under-bounding those edges.
- For `1-1`, `subAreaMinCostV2` uses `ret_spawn = 10 * 256 + 24 = 2,584` (more conservative than
  `FrameRuleRooms`'s `2,616`).

### 2.1 Reference path edge-by-edge vs HappyLee (`edgeCostV2_reference_le_happylee`)

| Transition | `edgeCost` (W1) | **`edgeCostV2` (W2)** | HappyLee (`movie_graph.json`) | W2 Slack |
|---|---:|---:|---:|---:|
| `1-1/a0 → 1-2/a1` (`flagpole`) | 1,071 | **1,479** | 1,943 | +464 |
| `1-2/a1 → 1-2/a2` (`pipe`) | 277 | **277** | 499 | +222 |
| `1-2/a2 → 4-1/a0` (`warpLeft`) | 1,175 | **1,175** | 1,323 | +148 |
| `4-1/a0 → 4-2/a1` (`flagpole`) | 1,685 | **2,062** | 2,276 | +214 |
| `4-2/a1 → 4-2/a2` (`pipe`) | 277 | **277** | 499 | +222 |
| `4-2/a2 → 8-1/a0` (`warpLeft`) | 785 | **785** | 1,182 | +397 |
| `8-1/a0 → 8-2/a1` (`flagpole`) | 2,651 | **2,889** | 3,090 | +201 |
| `8-2/a1 → 8-3/a2` (`flagpole`) | 1,627 | **2,007** | 2,143 | +136 |
| `8-3/a2 → 8-4/a3` (`flagpole`) | 1,614 | **1,895** | 2,101 | +206 |
| `8-4` final | 2,227 | **2,773** | 2,811 | +38 |
| **Total** | **13,389** | **15,619** | **17,867** | **+2,248** |
| **With `Room42Main` (`1,626` replacing `277 + 785`)** | — | **16,183** | **17,867** | **+1,684** |

### 2.2 Per-world-set minima across all 4,717 paths (`skeleton_paths_check.py`)

| World set visited | Paths | Min `pathCostV2` | Margin vs `17,671` |
|---|---:|---:|---:|
| `(1, 4, 8)` (skeleton; only 1 ROM-legal) | 16 | **15,619** | −2,052 |
| `(1, 4, 7, 8)` (`4-2 → 7-1`) | 80 | **21,691** | **+4,020** |
| `(1, 3, 4, 8)` (`1-2 → 3-1`) | 16 | 21,916 | +4,245 |
| `(1, 4, 6, 7, 8)` (`4-2 → 6-1`) | 80 | 27,526 | +9,855 |
| `(1, 2, 3, 4, 8)` (`1-2 → 2-1`) | 180 | 27,691 | +10,020 |
| `(1, 3, 4, 7, 8)` | 80 | 27,988 | +10,317 |
| `(1, 4, 5, 6, 7, 8)` (`4-2 → 5-1`) | 180 | 33,680 | +16,009 |
| `(1, 2, 3, 4, 7, 8)` | 900 | 33,763 | +16,092 |
| `(1, 3, 4, 6, 7, 8)` | 80 | 33,823 | +16,152 |
| `(1, 2, 3, 4, 6, 7, 8)` | 900 | 39,598 | +21,927 |
| `(1, 3, 4, 5, 6, 7, 8)` | 180 | 39,977 | +22,306 |
| `(1, 2, 3, 4, 5, 6, 7, 8)` (warpless) | 2,025 | 45,752 | +28,081 |

### 2.3 Sensitivity checks (all proved in Lean via `dpOther_le_pathCost`)

| Variant | `min_all` | `min_non_skeleton` | Margin vs `17,671` |
|---|---:|---:|---:|
| **Primary V2** (`A2 + Task3 + F-7 + R84=2622`) | 15,619 | **21,691** | **+4,020** |
| Conservative `R84` (`R5=276` → `2,619`) | 15,616 | **21,688** | **+4,017** |
| No `Room84Early` (`EightFour=2,076`) | 15,073 | **21,145** | **+3,474** |
| `raw84` (no 5-room chain, `1,594`) | 14,440 | **20,512** | **+2,841** |
| `allBricks {4,5,6,8}` as vines | 15,389 | **21,435** | **+3,764** |
| `zeroPipe` (phantom `.pipe` edges cost `0`) | 12,380 | **18,198** | **+527** |

Note that `zeroPipe` flips from `−1,411` (Wave 1) to **`+527`** (Wave 2): even without
charging phantom `.pipe` edges at all, every non-skeleton path exceeds `17,671`!

---

## 3. Sub-Variants Within `{1, 4, 8}` (`referencePath`)

### 3.1 World `1-1` (`$25`): direct vs coin room (`$C2`)

Confirmed in `cynes` (`f = 0..1949`): HappyLee gains control at `f = 195` (`om=1, tk=3, ges=8`)
and exits `1-1` to `0x29` at `f = 1943` (`1,748` post-load frames: `368` `1-1(1)` + `91` entry pipe
+ `111` coin room + `282` exit pipe/`EntrMode2` + `240` `1-1(2)` + `126` Task 0 + `371` Task 2 +
`32` Task 3 + `126` Task 4 + `1` Task 5; `1,463` excluding Tasks 0/3/4/5).

| Variant | Play | `play + (pipes) + A2` | `+ T3(32) + T4(106)` | `+ load(151)` |
|---|---:|---:|---:|---:|
| Direct `ramp` (`D = 3,121`) | 1,258 | 1,607 | 1,745 | 1,896 |
| Direct `vPot` (`dPot_11_direct_lt`) | 1,264 | **1,613** | **1,751** | 1,902 |
| Coin room V2 LB (`ret_spawn = 2,584`) | 670 + 148 | 1,190 | 1,328 | 1,479 |
| Coin room `FrameRuleRooms` `vPot` (`ret_spawn = 2,616`) | 675 + 148 | 1,196 | 1,334 | 1,485 |
| HappyLee coin room actual (`cynes`) | 719 + 373 | **1,463** | **1,748** (incl. T0/T5) | 1,899 (+44 boot = 1,943) |

`oneOne_direct_gt_coin_happylee` proves under `DryLegRun` + `gtRun` A2 + Task 3 + Task 4 that
skipping the `1-1` coin room takes **`≥ 1,751` post-load frames** (`> 1,748`), even giving direct
`0` frames for Task 0 `FlagpoleSlide` and `106` for Task 4 (and `1,613 > 1,463`, **`+150` frames**
on `play + pipes + A2`).

### 3.2 World `4-2` (`$41 → $2F`): pipe vs vine

Certified in `romDispatchCert_true` and `fourTwo_pipe_vine_costs_rom`:
- `4-2` pipe (`x = 1344`, trigger `1328`): `travelCost 0x41 1288 (525) + 26 + travelCost 0x2F 760 (314) + 48 = 913` (`Room42Main.world42_tier1_ge_1626 = 1,626` total).
- `4-2` vine (`$AD08 = [0x03, 0x85]`, `x = 1024`, trigger `1008`): raw base `397 + 26 + 314 + 48 = 785`.
- `fourTwo_vine_dominated` takes `notes/75-vine-scope.md`'s `AltEntranceControl = 2` warp-room
  penalty (`alt2Penalty ≥ 291`: `316`f measured vs pipe's `25`f; `e2eVineDelta ≥ 267`) as explicit
  hypotheses, giving `913 < 785 + 291 = 1,076` and `1,681 < 1,681 + 267 = 1,948`.
- Honest gap: `VineObjectHandler` / `VineEntr` growth-and-climb wait (`192 + ~100 + ~24 = 316`f)
  is ROM-read and `cynes`-measured (`notes/75`), not yet proved tick-by-tick in Lean.

---

## 4. Bridge to `RouteOnePlayer.onePlayer_last_segment_mem_routePaths`

`SkeletonPaths.lean` links `RouteOnePlayer.onePlayer_last_segment_mem_routePaths` directly to the
4,717-path elimination theorems:
- `smb_boot_routeKey_eq`: certifies `machineRouteKey smbBootState = ⟨0, 0, 0⟩`.
- `onePlayer_last_seg_mem_routePaths_from_boot`: specializes `start = ⟨0, 0, 0⟩` via explicit `hstart0`.
- `onePlayer_noReset_mem_routePaths`: discharges `hstart0` automatically when
  `noReset (machineKeyTrace smbBootState pads) = true`.
- `onePlayer_elim_v2_of_seg`: yields `15,619 ≤ pads.length`, `isRefSkeleton = false → 21,691 ≤ pads.length`,
  `pads.length ≤ 17,671 → compressKeys seg ∈ refSkeletonPaths`, and with `isRomLegalPath = true`,
  **`compressKeys seg = referencePath`**.
- `onePlayer_noReset_romLegal_eq_reference_v2` and `onePlayer_noReset_elim_v1_skeleton`: clean
  reset-free headline corollaries for V2 and Wave 1 V1.

Explicit remaining machine-level obligations (no hidden axioms):
1. Concrete 1P frame invariant (`Inv`, `hboot`, `hstep`, `h1p`, `hcase : OnePlayerFrameCase`).
2. `hstart0` (no post-world-0 continue/reset) or `noReset`.
3. `hcostV2` (per-edge V2 cost obligation including `EndLevelCoupling`, `F - 7`, `Room84Early`).
4. `isRomLegalPath` (connecting the ROM dispatch bytes in `romDispatchCert_true` to `cpuTick` steps).
5. Tick-level `VineEntr` proof for `4-2`'s `AltEntranceControl = 2` penalty (`notes/75`).

---

## 5. Verification

- `lake env lean NesMario/Bounds/SkeletonPaths.lean`: **exit 0** (`43s`), **0 errors, 0 warnings**,
  **0 `sorry`/`axiom`/`unsafe`/`sorryAx`** (`native_decide` restricted to ROM/finite-table certs).
- `$env:PYTHONUTF8="1"; python tools/route/skeleton_paths_check.py`: **exit 0** (`33s`),
  **`ALL CHECKS PASSED (0 diffs)`** (ROM dispatch bytes, `0x29` uniqueness, 15/16 skeleton collapse,
  20/4,717 ROM-legal count, HappyLee V2 edge check, 4,717-path vs DP match, all 5 sensitivities,
  `1-1` `cynes` trace, `4-2` pipe vs vine).
- `lake build NesMario.Bounds.SkeletonPaths`: **exit 0** (`Build completed successfully (161 jobs)`,
  `48s`), **0 errors, 0 warnings** in `SkeletonPaths.lean`, **0 `sorry`/`axiom`/`unsafe`/`sorryAx`**.
- `NesMario.All` + `NesMario.Bounds.SkeletonPaths` import/collision check (`lake env lean` on temp
  ASCII file, deleted after): **exit 0** (zero declaration name collisions).
