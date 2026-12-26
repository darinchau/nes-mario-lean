# Note 151 — 21-Frame `IntervalTimerControl` Grid, `PauseRoutine`, Tightened `Task 0`, and `HeadlineV4` (`17,564 / 17,671`)

## Headline Result

Formalized the exact 21-frame `IntervalTimerControl` (`$077F`, `ITC`) phase-coupled quantization, `PauseRoutine` (`$8182..$81C5`) strict-slowness theorem, and tightened `Task 0` `AutoControlPlayer(A = #$01)` walk (`122/143 → 125/146`) in `NesMario/Bounds/FrameRuleGrid.lean`, then composed them with `Room84Soundness` (zero-Pareto unconditional 8-4 Rooms 1–3) and `FinalRoomCert` (`278` steps on `17588..17866`) in `NesMario/Bounds/HeadlineV4.lean` (zero `native_decide`).

- **4 of 8 worlds now snap to HappyLee's exact frame counts (0 slack!)**:
  - `4-1`: **`2,063 / 2,063`** (gap `0`, unlocked by `T0: 122 → 125` dropping gap `9 → 6 ≤ 8`)
  - `4-2`: **`1,889 / 1,889`** (gap `0`, even with `M6 + W468 = 1,719`, gap `10 ≤ 12` — **no `W6` needed!**)
  - `8-1`: **`3,046 / 3,046`** (gap `0`, gap `8 ≤ 17`)
  - `8-2`: **`2,143 / 2,143`** (gap `0`, gap `11 ≤ 18`)
- **World `1-1` jumps one full frame rule** (`1,687 → 1,708`, `+21`f, unlocked by `T0: 122 → 125`).
- **New `HeadlineV4` Ladder (`[195, 17866)` = `17,671` exact disjoint partition)**:
  - `headlineV4T1A`: **`17,501`** (gap `170`)
  - `headlineV4T1B`: **`17,543`** (gap `128`)
  - `headlineV4T2`: **`17,564`** (gap **`107`**, **`99.4%`** of HappyLee, **`+177`** over `HeadlineV3` `17,387`!)
  - `headlineV4T2PlainR3`: **`17,562`** (with plain R3 `191`)
  - `headline_v4_exact_17671`: parameterized **0-gap** theorem closing `17,671` from just 4 remaining bounds (`1-1: 42f`, `1-2: 42f`, `8-3: 21f`, `8-4.3: 2f`; `42 + 42 + 21 + 2 = 107`).

## Key `cynes` Findings & Discrepancies Logged

1. **Exact 1-frame `ITC` lag freeze at `OperMode_Task 0 → 1` (`InitializeArea` `$8FE4`)**:
   On all 8 loads (`1-1` boot `43→44`, `1-2` `1945→1946`, `4-1` `3815→3816`, `4-2` `6043→6044`, `8-1` `7772→7773`, `8-2` `10814→10815`, `8-3` `12957→12958`, `8-4` `15058→15059`), `FrameCounter` resets to `0` while `ITC` stays strictly unchanged across the transition (`6→6, 18→18, 19→19, 18→18, 14→14, 18→18, 18→18, 18→18`).
2. **Exact `ScreenTimer := 7` arming offset `sArm = 6`**:
   All 8 loads execute `ScreenRoutines` subtasks `0, 1, 2, 3, 4, 6` (`6` frames) before arming `ScreenTimer := 7` at `ITC = (c1 - 6) mod 21`, giving `T1 = 6 + cArm + 143` (`161` on all 5 flagpole loads, `149` on `1-1` boot `44→193`, `162` on `4-1` `3816→3978`, `157` on `8-1` `7773→7930`). Post-intro `$C0` (`f=2486`) and `$41` (`f=6584`) both enter `GES = 8` at `ITC = 4`. Note that `1-2` (`f=2110`) and `4-2` (`f=6208`) intro rooms stay at `GES = 7` (with `ITC = 1`), while the 6 non-intro worlds immediately enter `GES = 8` at `ITC = 1`.
3. **Exact `PauseRoutine` (`$8182..$81C5`, `#$2B = 43` at `$81AB`) behavior**:
   Live `cynes` testing from `f=500` proves pausing adds **45 frozen wall frames** (`k=0` press sets `GPT=43, GPS=0x81`; `k=1..43` counts `43→0`; `k=44` requires releasing Start so `$81BD` clears bit 7 `0x81→0x01`; `k=45` unpauses with `GPT=43, GPS=0x80` and `k=46..90` reproduces the exact unpaused trace `k=1..45` with **`0` frames of `ITC`-vs-gameplay shift**). Full pause+unpause+cooldown cycle is **`90` wall frames** (`45 + 45`). Both `45 > 20` and `90 > 20` strictly dominate any hypothetical `20`-frame phase shift.
   (Note: `PauseRoutine` spans `$8182..$81C5`; `$81C6` begins `SpriteShuffler`.)
4. **Exact `Task 0` `AutoControlPlayer(A = #$01)` acceleration (`122/143 → 125/146`)**:
   On `1-1` (`f=1336`) and `4-1` (`f=5472`), Mario drops in `st = 0, fac = 2, md = 2, rs = 40, rt = 0` (`vx = 0.000 → 0.208 → 1.160 [ProcSkid reset!] → 2.112 [rs := 0] → 3.008 ...`), taking `48 + 78 = 126` frames (`3161→3179→3266`, `3593→3611→3698`). On `8-1` (`f=10392`), `md = 1` gives `0.000 → 1.160 → 2.056 ...`, also `48 + 78 = 126` frames (`6009→6027→6115`, pushed back to `6114` at `f=10471`). `8-3` (`f=14575`) drops in `st = 2` (`86 + 87 = 173` frames, `3417→3435→3554`).
   Proving `runAutoRight_v24_le_exact` over all `12` initial triples `(fac ∈ {1,2}, md ∈ {0,1,2}, rs : Bool)` yields `velWalkExact = [0, 416, 624, 776, ...]` (+152 capped at `cap24`), raising `walk88: 74 → 77` (`T0: 122 → 125`, gap `1`) and `walk120: 95 → 98` (`T0: 143 → 146`).
5. **Exact `4-2` split (`forced42Frames = 617`)**:
   `6043→6207 = 164` (`4-2` load), `6207→6541 = 334` (intro `$29`), `6541→6584 = 43` (handoff+drop), `6584→7172 = 588` (Main `$41`), `7172→7247 = 75` (pipe+reload+`GES7`), `7247→7723 = 476` (Warp `$2F`), `7723→7772 = 49` (`f=7723` + 48f exit pipe). Note `164 + 334 + 43 + 75 + 1 = 617 = forced42Frames`, so subtracting the exact `164` load yields `453` non-load forced frames and `47` conservative pipe frames (`164 + 453 + 587 + 468 + 47 = 1719 ≤ 1729`, gap `10 ≤ 12`).
6. **Exact `8-4` partition (`15222→17866 = 2,644`)**:
   All four handoffs satisfy `reload + rise = 122` (`15795→15917`, `16232→16354`, `16597→16719`, `17467→17589`), summing `170+170+170+174 = 684`. Final room spans `17588 (GES=7) .. 17866 (op=1, before VictoryMode at 17867) = 278` steps, matching `FinalRoomCert.finalRoom_frames_ge_279_cert` (`279 ≤ n + 1`).

## Per-World Exact Partition (`[195, 17866)`)

| World | `f` range | TAS | Loads incl. | `SFT4`/freeze `ITC` | Slack | V4 T1A | V4 T1B | V4 T2 | Gap (T2) |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|
| **1-1** | `[195, 1945)` | 1,750 | none | `1817, ITC=20` | 0 | 1,708 | 1,708 | 1,708 | 42 |
| **1-2** | `[1945, 3980)` | 2,035 | `1-2 (164) + 4-1 (165)` | `3815, ITC=19` | 7 | 1,972 | 1,993 | 1,993 | 42 |
| **4-1** | `[3980, 6043)` | 2,063 | none | `5923, ITC=12` | 8 | **2,063** | **2,063** | **2,063** | **0** |
| **4-2** | `[6043, 7932)` | 1,889 | `4-2 (164) + 8-1 (160)` | `7772, ITC=14` | 12 | 1,847 | 1,868 | **1,889** | **0** |
| **8-1** | `[7932, 10978)` | 3,046 | `8-2 (164)` | `10703, ITC=3` | 17 | **3,046** | **3,046** | **3,046** | **0** |
| **8-2** | `[10978, 13121)` | 2,143 | `8-3 (164)` | `12847, ITC=2` | 18 | **2,143** | **2,143** | **2,143** | **0** |
| **8-3** | `[13121, 15222)` | 2,101 | `8-4 (164)` | `14939, ITC=11` | 9 | 2,080 | 2,080 | 2,080 | 21 |
| **8-4** | `[15222, 17866)` | 2,644 | none | axe | — | 2,642 | 2,642 | 2,642 | **2** |
| **TOTAL** | **`[195, 17866)`** | **17,671** | **7 loads (1,145)** | — | — | **17,501** | **17,543** | **17,564** | **107** |

## Assumption Ledger

- **H0 (`AllPaths`)**: `(1, 4, 8)` warp skeleton.
- **H1 (`EndLevelCoupling`, `RemainingRooms`, `FrameRuleRooms`, `Room42Warp`, `Room42Main`, `Room84Early` `R84_1..R84_5`, `Load`, `EndLevel`, `Handoff`)**: `R84_6` and all `Room84EarlyCert` `xZone`/`paretoSorted` bridge hypotheses are **completely stripped** by `Room84Soundness` + `FinalRoomCert`.
- **H2' (`Task0CastleWalk` + `FrameRuleGrid` `T0_1..T0_4`)**: Uses `t0_flagpole_ge_125`, `t0_83_flagpole_ge_146`, and `w82_play_t0_a2_ge_1825`.
- **FG1..FG4 (`FrameRuleGrid`)**: ROM-certified slices (`gridRomCert`), unpaused `ITC` continuity + `ot = 0 → 1` 1-frame lag freeze + `sArm = 6`, `st = 0` grounded drop on `y_grab ≥ 162`, and `cynes`-verified reference `ITC` phases.
- **H3 (`T1B/T2` only)**: `1-2 col 168` clip (`1,257`) and `4-2` low clip (`1,656`).
- **H4 (`T2` only)**: `4-2` `M6` (`main ≥ 587`); `W6` is no longer required for `4-2 = 1,889`.

## Verification

- `lake build NesMario.Bounds.FrameRuleGrid NesMario.Bounds.HeadlineV4`: exit `0` (93 jobs, 0 errors, 0 warnings in owned files).
- Collision check (`import NesMario.All`, `import NesMario.Bounds.FrameRuleGrid`, `import NesMario.Bounds.HeadlineV4`): exit `0`.
- Hygiene scan (`sorry` / `axiom ` / `unsafe ` / `admit` / `partial`): `0` hits; `0` `sorryAx` in `#print axioms` across both modules.
- `python tools/endgame/framerule_grid_check.py`: exit `0` (`0` diffs vs `super-mario.nes` and `cynes`).
