# 143 — Remaining HappyLee Rooms (`1-1`, `1-2`, `8-2`) and Unified Headline Ladder (`HeadlineV2`)

Status: **complete**. Delivers:

- [NesMario/Endgame/RemainingRooms.lean](../NesMario/Endgame/RemainingRooms.lean) — ROM-certified bounds for **World 8-2** (two-branch Bullet Bill glitch split), **World 1-2** (`$29` intro + handoff + `$C0` underground warp excursion + `col 168` clip), **World 1-1** (internal pipe handoffs + coin-room `air22` + coin-vs-direct comparison), and all five **flagpole castle walks (`T0`)**.
- [NesMario/Bounds/HeadlineV2.lean](../NesMario/Bounds/HeadlineV2.lean) — zero-double-counting unified headline theorem ladder composing `Load`, `EndLevel`, `Handoff`, `EndLevelCoupling`, `FrameRuleRooms`, `RemainingRooms`, `Room42Main`, `Room42Warp`, and `Room84Early` across the exact disjoint `17,671`-frame partition (`f = 195..17865`).
- [tools/endgame/remaining_rooms_check.py](../tools/endgame/remaining_rooms_check.py) — independent verification against `super-mario.nes` and `cynes` (`ALL CHECKS PASSED (0 diffs)`).

## 1. Headline Progression (`11,735 → 17,080 / 17,138 / 17,174`)

| Rung / Theorem | Bound | Gap vs `17,671` | Delta vs `15,054` | Extra Assumptions |
|---|---:|---:|---:|---|
| `EightFour.routeBoundRamp84Proven` | 11,735 | 5,936 | — | baseline |
| `+ EndLevel.endLevelBound` (Task 4) | 12,265 | 5,406 | — | `+530` |
| `+ Load.loadFramesTotal` (7 loads) | 13,322 | 4,349 | — | `+1,057` |
| `+ EndLevelCoupling.flagRaiseTotal` (Task 3) | 13,482 | 4,189 | — | `+160` |
| `+ EndLevelCoupling.a2GainF16` (A2 refund) | 14,988 | 2,683 | — | `+1,506` |
| `+ F - 7` flagpole trigger | 15,007 | 2,664 | — | `+19` |
| `FrameRuleRooms.headline_vpot_a2_task3` | 15,054 | 2,617 | 0 | `+47` (`vPot`) |
| **`HeadlineV2.headlineT1ABase`** | **16,674** | **997** | **+1,620** | `H0..H1` (no `T0`/clips/DP) |
| **`HeadlineV2.headline_tier1A_ge_17080`** | **17,080** | **591** | **+2,026** | `H0..H2` (`T0` + 8-2 2-branch) |
| **`HeadlineV2.headlineT1B`** | **17,138** | **533** | **+2,084** | `H0..H3` (`1-2` + `4-2` clips) |
| **`HeadlineV2.headline_tier2_ge_17174`** | **17,174** | **497** | **+2,120** | `H0..H4` (`4-2`/`8-4` Corridor DP) |

### Per-World Disjoint Partition (`f = 195..17865`, Zero Double-Counting)

| World | `f` range | TAS | T1A-base | Tier 1A | Tier 1B | Tier 2 | Gap (T1A / T2) |
|---|---|---:|---:|---:|---:|---:|---:|
| **1-1** | `195..1943` | 1,749 | 1,560 | 1,637 | 1,637 | 1,637 | 112 / 112 |
| **1-2** | `1944..3813` | 1,870 | 1,791 | 1,791 | 1,823 | 1,823 | 79 / 47 |
| **4-1** | `3814..6041` | 2,228 | 2,068 | 2,145 | 2,145 | 2,145 | 83 / 83 |
| **4-2** | `6042..7770` | 1,729 | 1,677 | 1,677 | 1,703 | 1,727 | 52 / 2 |
| **8-1** | `7771..10812` | 3,042 | 2,894 | 2,971 | 2,971 | 2,971 | 71 / 71 |
| **8-2** | `10813..12955` | 2,143 | 2,013 | 2,090 | 2,090 | 2,090 | 53 / 53 |
| **8-3** | `12956..15056` | 2,101 | 1,901 | 1,999 | 1,999 | 1,999 | 102 / 102 |
| **8-4** | `15057..17865` | 2,809 | 2,770 | 2,770 | 2,770 | 2,782 | 39 / 27 |
| **TOTAL** | **`195..17865`** | **17,671** | **16,674** | **17,080** | **17,138** | **17,174** | **591 / 497** |

Double-counting safeguards explicitly enforced in `HeadlineV2.lean`:
1. **4-2 load**: `Room42Main.forced42Frames = 617` already includes World 4-2's `163`-frame load (`f = 6043..6205`), so `HeadlineV2` adds `levelLoadFrames = 151` only for the **6** other loads (`1-2, 4-1, 8-1, 8-2, 8-3, 8-4`).
2. **4-2 → 8-1 pipe**: `forced42Frames = 617` already includes `f = 7723`, so only **`47`** (not `48`) remaining pipe frames are added (`f = 7724..7770`).
3. **8-4 Room 5**: `Room279` counts inclusive `f = 17588..17866 = 279`, whereas `f = 15057..17865` ends at `17865` (`17589..17865 = 277`); `HeadlineV2` therefore uses the conservative `R5 = 276` (`Room84Early.world84_tier1_r5_276_ge_2619 = 2,619`, Tier 2 `2,631`).

## 2. World 8-2 Two-Branch Bullet Bill Glitch Analysis (`$32`, `$AB05`)

HappyLee finishes 8-2 with a **1-frame Task 0** (`f = 12475..12476`, `stf = 0 → 2`, `Player_CollisionBits = 0xfe`) by bouncing off Bullet Bill `e0 = 0x33` at `(3426, 183)` so he contacts the flagpole base at `px = 3449, y = 165` moving upward.

- **ROM facts certified in `remainingRomCert`**:
  - Flagpole `x = 3456` (`F - 7 = 3449`), castle `x = 3520` (door `3554`, `D = 105 px`).
  - Rightmost cannons (`f8 11`, `fa 10`) sit at **`x = 3056`**.
  - `BulletBillXSpdData` (`$ba31`) = `[0x18, 0xe8]` (`+1.5 px/frame` rightward).
  - `BulletBillHandler` (`$ba45..$ba5b`) locks direction rightward iff `enemy_x < player_x` and kills any Bullet Bill spawned with `|enemy_x - player_x| < $28` (`40 px`).
- **Branch A (no Bullet Bill glitch)**: `play ≥ 1,380`, `A2` (`1,724`), `T0` walk `D = 105 px` at `cap $18 = 24` (`≥ 77`) → **`play + T0 ≥ 1,457`**, **`play + T0 + T2 ≥ 1,801`**.
- **Branch B (Bullet Bill glitch from cannon `x = 3056`)**: Mario must reach `px ≥ 3056 + 40 = 3096` (`D = 3056`, `vPot ≥ 1,238`; HappyLee fires at `f = 12224`, `px = 3101`) *plus* Bullet Bill travel `3056 → 3425` (`369 px` at `1.5 px/fr` = `246` frames; HappyLee hits `x = 3426` at `f = 12474`) → **`play ≥ 1,484`**, `T0 ≥ 1`, **`play + T0 ≥ 1,485`**, **`play + T0 + T2 ≥ 1,825`** (vs HappyLee `1,496 + 1 + 339 = 1,836`, gap **`11`**!).
- **Unified `min(Branch A, Branch B)`** (`w82_play_t0_ge_1457`, `w82_play_t0_a2_ge_1801`): **`play + T0 ≥ 1,457`**, **`play + T0 + T2 ≥ 1,801`**.

## 3. World 1-2 (`$29` Intro + `$C0` Underground + Warp Zone)

- **Intro room `$29` (`$A832`, identical to 4-2 intro)**: `PlayerEntrance` (`$b078`) walks `x = 40 → 160` (`D = 120 px`) at `MaxRightXSpdData[3] = $0c` (`12`) → `≥ 164` frames even at `adder = 456`, then `AreaChangeTimerData[0] = 160` frames → **`intro29Bound = 324`** (TAS exact `334`).
- **Intro → underground handoff**: `Handoff.handoffFrames` (`26`) + deterministic `PlayerEntrance` gravity drop `entrDropFrames` (`17`, `(32, 0, 0, 0) → (48, 104, 2, 88)` byte-exact on `1-1`, `1-2`, and `4-2`) = **`43`**.
- **Underground `$C0` (`$AC35`, TAS `1,280`, old `vPot 1,133`, gap `147`)**:
  - `WarpZoneNumbers` (`$87f2`) requires `WarpZoneControl = 4` (`scrL = 2816`) for World 4-1 (`f = 3720`, `wz = 4, scrL = 2816, px = 2944`), forcing **`px ≥ 2928`** before returning left to the `4-1` pipe (`cols 178..179`, `2852 ≤ px ≤ 2860`).
  - Entry freefall `(48, 104, 2, 88)` stays `y < 176` for `32` steps (`w12_spawn_fall_32`; `33` frames at `ysub = 0`, matching `cynes` `st = 2` for `34` frames).
  - Sound `vPotAir` envelope (`vel_le_vPotAir`, allowing `+456` on the exit step `k = airLen` so `phi` stays bounded even if `diff = true`).
  - **Tier 1A unconditional (`0` clip assumptions)**: `1,187 (braked outbound) + 38 (return) =` **`1,225`** (`+92` over `1,133`, gap `55`).
  - **Tier 1B (`col 168` clip path, `px = 2676 → 2691`, `pfs = 128 → px ≥ 2944`)**: `1,075 (pre) + 15 (clip) + 123 (braked post) + 44 (ret) =` **`1,257`** (`+124` over `1,133`, gap `23`).

## 4. World 1-1 (`$25` + `$C2` Coin Room vs Direct)

- **Exact internal pipe handoffs** (`373` vs old `96`, **`+277`**):
  - `1-1 (1) → $C2`: `48 + 26 + 17 = 91`.
  - `$C2 → 1-1 (2)`: **`160`** (`AreaChangeTimerData[0] = $a0`, since `ScreenLeft_PageLoc = 0` at `$dde4`, verified at `f = 766`) `+ 26 + 96 = 282`.
- **Coin room `$C2`**: freefall `(48, 104, 2, 88)` stays `y < 128` (`row 8` platform) for `22` steps (`w11_coin_fall_22`) → **`leg11_coin_ge_84`** (`+1` over `83`).
- **Coin-room total (`play + pipes + A2`)**: `segRefund3Bound 401 358 84 234 + 373 = 1,049 + 373 =` **`1,422`** (vs TAS `1,463`, gap `41`).
- **Direct 1-1 (no coin room)**: `D = (3168 - 7) - 40 = 3,121 px` → `leg11_direct_ge_1264` (`1,264` play frames), with A2 (`L = 401`) = **`1,613`** — **at least `150` frames (`> 7` frame rules) slower than HappyLee's `1,463`-frame coin-room route** (`w11_direct_slower_than_coin_tas`).
- **Frame-rule verdict**: `1-1 (2)` alone cannot save a rule (`6 < 21`, `FrameRuleRooms.w11_2_no_21frame_rule_save`), while the full `1-1` coin-room route still leaves `41` algebraic frames of headroom (so we do *not* claim full `1-1` frame-rule impossibility).

## 5. Flagpole Castle Walks (`T0`) & Cannon Audit

- `1-1, 4-1, 8-1, 8-2 (A)`: `D = (castle + 34) - (F - 7) = 105 px` at `cap $18 = 24, adder ≤ 456` → **`≥ 77`** frames (TAS `126` on `1-1, 4-1, 8-1`).
- `8-3`: `D = 3554 - 3417 = 137 px` → **`≥ 98`** frames (even ignoring the `61`-frame `FlagpoleSlide`, TAS `61 + 112 = 173`).
- Cannon audit (`remaining_rooms_check.py`): `1-1, 4-1, 8-1` have **0** cannons; `8-3` has 3 cannons `[288, 544, 1376]` with the rightmost `2,048 px` left of pole `3424` (a Bullet Bill at `1.5 px/fr` would take `> 1,365` frames of flight alone).

## 6. Assumption Ledger (`H0..H4`, `RR1..RR5`)

- **H0**: HappyLee `(1, 4, 8)` skeleton (`AllPaths` eliminates all `4,701` other paths `≥ 18,714 > 17,671`).
- **H1 (`RR1..RR3`)**: ROM bytes (`remainingRomCert`, `endLevelRomCert`), dry-land `X_Physics` + `Vertical.stepAir` + `MaxRightXSpdData` + `AreaChangeTimerData` + `1-2` `WarpZone` `scrL = 2816` (`px ≥ 2928`).
- **H2 (`RR4..RR5`, `17,080` only; not used by `16,674`)**: `T0` castle walks on `1-1/4-1/8-1/8-3` and Branch A/B on `8-2` (Branch B does not formally exclude a hypothetical non-cannon enemy bounce from `0x0e` at `x = 3248`).
- **H3 (`17,138` only)**: `1-2` `col 168` clip (`1,257`) and `4-2` low-clip 3-stage (`1,656`).
- **H4 (`17,174` only)**: `4-2` Corridor DP (`W6/M6`, `1,680`) and `8-4` `R84_6` DP (`2,631` at `R5 = 276`).

## 7. Verification Ledger

- `$env:PYTHONUTF8="1"; python tools/endgame/remaining_rooms_check.py`: **`ALL CHECKS PASSED (0 diffs)`** (ROM slices, cannon audit, arithmetic, 3/3 byte-exact `PlayerEntrance` drops, `1-1` coin `cat=160`, `1-2` `wz=(2816,1,4,2944)`, `8-2` BB `(0x33,3056,3101)` -> `3426`, `8/8` world spans summing to `17,671`).
- `lake build NesMario.Endgame.RemainingRooms NesMario.Bounds.HeadlineV2`: clean (zero `sorry`, zero errors; `#print axioms` recorded inside both modules).
- `lake env lean --stdin` collision check importing `NesMario.All`, `NesMario.Endgame.RemainingRooms`, and `NesMario.Bounds.HeadlineV2`: verified before handoff.
