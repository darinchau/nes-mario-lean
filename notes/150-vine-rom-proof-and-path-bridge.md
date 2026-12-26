# 150 — ROM-Proved `4-2` Vine Penalty, V3 Global Margin (`21,712`), and Component-Level Path Bridge

Status: **complete** (Wave 3, branch `wave3-all-paths`, base `8e63196`).

Owned files created:
- [VineAndPathBridge.lean](file:///C:/Users/User/.gemini/antigravity-cli/worktrees/2c327d1f-429e-401a-b17a-0dc9aa652b50/swarm-all-paths-addfb996/NesMario/Bounds/VineAndPathBridge.lean) (namespace `NesMario.Bounds.VineAndPathBridge`)
- [vine_rom_check.py](file:///C:/Users/User/.gemini/antigravity-cli/worktrees/2c327d1f-429e-401a-b17a-0dc9aa652b50/swarm-all-paths-addfb996/tools/route/vine_rom_check.py)
- [150-vine-rom-proof-and-path-bridge.md](file:///C:/Users/User/.gemini/antigravity-cli/worktrees/2c327d1f-429e-401a-b17a-0dc9aa652b50/swarm-all-paths-addfb996/notes/150-vine-rom-proof-and-path-bridge.md)

No shared or existing files were edited (`NesMario.lean`, `NesMario/All.lean`, `notes/README.md`,
`SkeletonPaths.lean`, `AllPaths.lean`, `Room84EarlyCert.lean`, and all `Endgame/*` untouched).

---

## Summary

1. **Stripped the `notes/75` measurement hypothesis from `SkeletonPaths.fourTwo_vine_dominated`**:
   certified every byte of `VineEntr` (`$B09B..$B0E5`), `Vine_AutoClimb` (`$B1C7..$B1E4`),
   `ClimbingSub` (`$B3C7..$B425`), `Climb_Y_Data` (`$B44A..$B44F`), `VineHeightData` /
   `VineObjectHandler` (`$B949..$B969`), `WrCMTile` (`$B999..$B99F`),
   `PlayerStarting_X_Pos`/`Y_Pos` (`$9116..$9124`), and `SetStPos` vine spawn (`$9197..$91B0`)
   directly from `NesMario.smbPrg`, and proved `vineAlt2_ge_314`, `fourTwo_vine_dominated_rom`,
   and `fourTwo_vine_dominated_from_rom` for **all** initial `FrameCounter` and `Player_YMF_Dummy`
   values — even after crediting the vine's `51`-pixel `$2F` spawn head start (`x = 75` vs `24`).
2. **Upgraded the global 4,717-path margin using `Room84EarlyCert`** (`2,639` alg / `2,640`
   conservative / `2,643` cert): non-skeleton minimum rises from `21,691` to **`21,708`** (alg,
   `+4,037` vs `17,671`), **`21,709`** (conserv, `+4,038`), and **`21,712`** (cert, **`+4,041`**);
   `zeroPipe` rises to **`18,219`** (`+548`).
3. **Decomposed `PerEdgeCostObligation` into disjoint ROM-proved components** (`Load`,
   `EndLevel`, `EndLevelCoupling`, `Handoff`, `Room84EarlyCert`): proved `edgeCost_le_edgeCostV2`,
   `minEdgeCost_v1_le_v2`, `flagpole_edgeComponent_of_parts`, `pipe_intro_edgeComponent_of_parts`,
   `perEdgeCostObligation_v1_of_components`, and the end-to-end bridges
   `onePlayer_noReset_romLegal_eq_reference_v3_of_components` and
   `onePlayer_elim_v3_cert_of_components`.

---

## 1. ROM-Proved `4-2` Vine `AltEntranceControl = 2` Penalty

`vineRomCert_true` and `vineRomConstants_eq` certify directly from `NesMario.smbPrg`:
- `Vine_AutoClimb` (`$B1C7..$B1E4`) sets `JoypadOverride := $08` (UP) and `AltEntranceControl := $02`
  before jumping to `ChgAreaMode` (`$B213`).
- `SetStPos` (`$9116..$9124`, `$9197..$91B0`) places Mario at `x = 56 ($38)`, `y = 240 ($F0)`,
  `Player_State := 3`, and spawns the vine in enemy slot 5 via `Setup_Vine` (`$B91E`).
- `VineEntr` (`$B09B..$B0E5`) waits until `VineHeight = 96 ($60)`, forces UP until
  `Player_Y_Position < 153 ($99)`, then forces RIGHT until `Player_X_Position ≥ 72 ($48)`.

| Phase | ROM mechanism | Lean theorem | Bound (all `fc₀`, `dum₀`) | `cynes` (`f = 7264..7579`) |
|---|---|---|---:|---:|
| Growth (`0 → $60`) | `VineObjectHandler` `$B95B`: `FrameCounter` bit 1 | `vineGrow_ge_190` (`vineGrow_0_exact_192`) | **≥ 190** (`= 192` if `fc₀ % 4 = 0`) | **192** (`fc = 24..215`) |
| Forced climb (`240 → 152`) | `ClimbingSub` `$B3CF` + `$B44A`: `spd = -1`, `mf = $20` (`7/8 px/fr`) | `vineClimb_ge_100` (`vineClimb_0_exact_100`) | **≥ 100** (`= 100` at `dum₀ = 0`) | **100** (`y = 240 → 152`) |
| Slide delay (`x = 71 < 72`) | `ClimbingSub` `$B3F8`: `ClimbSlideTimer := $18 = 24`, `ClimbAdderLow[0] = $0E` | `vineAlt2_ge_314` | **24** | **24** (`cst = 24 → 1`, exit `x = 75`) |
| **Total `GES = 7` wait** | `VineEntr` | `vineAlt2_ge_314` | **≥ 314** | **316** (vs pipe `1` at `f = 7245`) |

Accounting for the pipe route's `1` `GES = 7` frame (`f = 7245`) gives **`≥ 313` extra `GES = 7`
frames** (`315` exact in `cynes`). Even after crediting the vine's `51`-pixel `$2F` spawn head start
(`x = 75` vs `x = 24`, saving `20` ramp frames: `fourTwoVineX75BaseCost = 765` vs `785`):

- `fourTwo_vine_dominated_rom`: `765 + 313 = 1,078 > 913 = fourTwoPipeBaseCost` (margin **`+165`**,
  net penalty **`293 ≥ 291`**).
- `fourTwo_vine_dominated_from_rom`: directly instantiates `SkeletonPaths.fourTwo_vine_dominated`
  with **zero** `notes/75` hypothesis.
- `vineTile_ge_62`: also proves the first `$26` tile (`WrCMTile` `$B999`: `VineHeight ≥ $20`)
  cannot appear for at least `62` frames (`64` at `fc₀ % 4 = 0`).

(Note: `fourTwo_vine_dominated_rom` takes the ROM-phase execution predicates
`96 ≤ vineIncCount fc₀ g` and `(climbUpRun dum₀ 240 c).2 < 153`, leaving only the `cpuTick`
refinement of `VineObjectHandler`/`VineEntr`/`ClimbingSub` to the model predicates; all timing
constants and `notes/75` empirical numbers are stripped.)

---

## 2. Upgraded V3 Global Margin (`Room84EarlyCert`)

| Model | `8-4` final (`+151`) | `referencePath` | With `Room42` (`1,626`) | Non-skeleton min (`4,701` paths) | Margin vs `17,671` |
|---|---:|---:|---:|---:|---:|
| Wave 1 (`AllPaths`) | 2,227 | 13,389 | — | 18,714 | +1,043 |
| Wave 2 (`SkeletonPaths`, `R84 = 2,622`) | 2,773 | 15,619 | 16,183 | 21,691 | +4,020 |
| **V3 alg** (`R84 = 2,639`) | 2,790 | 15,636 | 16,200 | **21,708** | **+4,037** |
| **V3 conserv** (`R5 = 276 → 2,640`) | 2,791 | 15,637 | 16,201 | **21,709** | **+4,038** |
| **V3 cert** (`R84 = 2,643`) | 2,794 | 15,640 | 16,204 | **21,712** | **+4,041** |
| V3 `zeroPipe` (`R84 = 2,643`) | 2,794 | — | — | **18,219** | **+548** |

Every reference edge stays strictly `≤` HappyLee's measured `movie_graph.json` deltas (`2,794 ≤ 2,811`
on World 8-4, `16,204 ≤ 17,867` total).

---

## 3. Component-Level Decomposition of `PerEdgeCostObligation`

- `edgeCost_le_edgeCostV2` & `minEdgeCost_v1_le_v2`: verifies across all 144 keys and all outgoing
  edges that Wave 1's `edgeCost` is pointwise `≤` Wave 2/3's `edgeCostV2`.
- `EdgeComponentBound`: factors each edge duration into `dLoad` (`0` on the four post-intro
  sub-levels, or `Load.levelLoadFramesExact ≥ 151`) and `dPlayExit`.
- `flagpole_edgeComponent_of_parts`: directly invokes `Load.levelLoadFrames_le`,
  `EndLevelCoupling.segRefund_of_gtRun`, `EndLevelCoupling.flagRaiseFrames_ge_32`, and
  `EndLevel.flagTaskDelay_ge` (zero hand-waved constants).
- `pipe_intro_edgeComponent_of_parts`: directly invokes `Load.levelLoadFrames_le` and
  `Handoff.handoffFrames_ge` (`48 + (1 + reloadFramesOf cols) ≥ 74`).
- `RunComponentObligationV3Cert`: composes `EdgeComponentBound` across all transitions with
  `Load.levelLoadFramesExact` + `Room84EarlyCert.world84_cert_full_ge_2643` + `HANDRUNG_PROVEN`.
- `perEdgeCostObligation_v1_of_components`: discharges Wave 1 `AllPaths.PerEdgeCostObligation`
  from `RunComponentObligationV3Cert`.
- `onePlayer_noReset_romLegal_eq_reference_v3_of_components` &
  `onePlayer_elim_v3_cert_of_components`: connect `RouteOnePlayer.onePlayer_last_segment_mem_routePaths`
  directly to `21,712` non-skeleton elimination and collapse to `referencePath`.

---

## 4. Verification

- `$env:PYTHONUTF8="1"; python tools/route/vine_rom_check.py`: **exit 0** (`43s`),
  **`ALL CHECKS PASSED (0 diffs)`** (all 8 vine ROM slices, growth/tip/climb models, `cynes`
  exact `316` `GES = 7` frames vs `1` pipe `GES = 7` frame exiting at `x = 75, y = 152, cst = 1 -> 0`,
  and V3 `21,708 / 21,709 / 21,712 / 18,219` DAG DP checks).
- `lake build NesMario.Bounds.VineAndPathBridge`: **exit 0** (`Build completed successfully (165 jobs)`,
  `21s`), **0 errors, 0 warnings** in `VineAndPathBridge.lean`, **0 `sorry`/`axiom`/`unsafe`/`admit`/`partial`/`sorryAx`**.
- `NesMario.All` + `NesMario.Bounds.VineAndPathBridge` import/collision check (`lake env lean` on
  temp ASCII file, deleted after): **exit 0** (zero declaration name collisions).
