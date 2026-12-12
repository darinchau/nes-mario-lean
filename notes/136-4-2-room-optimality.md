# 136 — World 4-2 Room Optimality: Underground Main Room & Warp Room

- **Status**: `current`
- **Modules**: [NesMario/Endgame/Room42Warp.lean](../NesMario/Endgame/Room42Warp.lean), [NesMario/Endgame/Room42Main.lean](../NesMario/Endgame/Room42Main.lean), [tools/endgame/room42_model.py](../tools/endgame/room42_model.py), [tools/endgame/room42_warp_dp.py](../tools/endgame/room42_warp_dp.py), [tools/endgame/room42_main_dp.py](../tools/endgame/room42_main_dp.py)
- **Wired into**: [NesMario/All.lean](../NesMario/All.lean)

---

## 1. Executive Summary & Progressive Lower-Bound Ladder

World 4-2 in HappyLee's 4:54.032 TAS (`happylee_4m54_032_official.fm2`) spans `1,681` total frames from the 4-1 endlevel tail (`6043`) through World 8-1 commit (`7723`):
- **`617` forced transition/autoscroll frames** (`recheck55.py`: area1 load `163` + area1 intro `334` + side-pipe exit `2` + area2 load `24` + area2 entrance `17` + vertical pipe `50` + warp load `24` + warp entrance `1` + tail/commit `2`)
- **`588` controlled frames** in **4-2 Main Underground Room** (`AreaPointer = $41`, `AreaData = $acd8`, `EnemyData = $a105`, movie `GES = 8` frames `6584..7171`)
- **`476` controlled frames** in **4-2 Warp Room** (`AreaPointer = $2f`, `AreaData = $a9ce`, `EnemyData = $9ffa = [0xFF]`, movie `GES = 8` frames `7247..7722`)

Applying the two-tier methodology from World 8-4 (`FinalRoom.lean` + `Room279.lean`, see [note 96](96-final-room-assumption-ledger.md) and [note 102](102-room4-optimality-ledger.md)) tightens the `note 81` 1D baseline (`1,584` = `617 + 525 + 442`) as follows:

| Rung / Theorem | Method / Assumption Tier | Main (`$41`) | Warp (`$2f`) | Total 4-2 (`+617`) | Gap vs HappyLee (`1,681`) |
|---|---|---:|---:|---:|---:|
| `notes/81` + `recheck55.py` | 1D cap `40`, adder `456` | `525` | `442` | `1,584` | `-97` |
| `world42_tier1_ge_1626` | **Tier 1** unconditional algebraic (`545 + 464`) | `545` | `464` | `1,626` | `-55` |
| `world42_tier1_drop_ge_1630` | **Tier 1** + 20f shaft air-drop cap `24` (`545 + 468`) | `545` | `468` | `1,630` | `-51` |
| `world42_lowClip_ge_1656` | **Tier 1** low-clip 3-stage (`571 + 468`) | `571` | `468` | `1,656` | `-25` |
| `world42_corridor_ge_1680` | **Tier 2** Corridor DP (`W1..W6`, `M1..M6`) | `587` | `476` | **`1,680`** | **`-1`** |
| **HappyLee 4:54.032 TAS** | Witnessed movie (`7723 - 6043 + 1`) | `588` | `476` | `1,681` | `0` |

Note that `1,680 > 1,669` (`world42_no_21frame_rule_save : 1669 < 1680 := by decide`): even matching the known Maru370 `587`-frame Main Room (`1`-frame save before World 4-2 end) under the Tier 2 corridor hypotheses `W1..W6` and `M1..M6` cannot reach the `21`-frame rule below `1,681 - 21 = 1,660` (nor even save `12` frames).

---

## 2. 4-2 Warp Room (`AreaPointer = $2f`, Movie `7247..7722` = `476` frames)

### Hypothesis
Reaching the right drop shaft past solid roof `r02` (`cols 48..59`, `$61`), falling from roof height (`y ≤ 39`) to pipe mouth `y = 128` at `cols 50..51` (`804 ≤ px ≤ 812`, `x24 ≤ 208127`), and obeying exact `X_Physics` (`$b51c`) / `ImposeFriction` (`$b5cc`) / `MoveObjectHorizontally` (`$bf0f`) / `Vertical.stepAir` (`$bf4d`/`$bfd7`) / `PlayerBGCollision` (`$dc64`) dynamics takes at least `464`–`468` frames algebraically and `476` frames on the corridor DP grid (matching HappyLee frame-for-frame).

### Method
1. **Emulator & Model Validation (`room42_model.py --check`)**: Verified the faithful `GES = 8` horizontal/vertical/tile transition model against `cynes` across all `476/476` HappyLee Warp Room frames (`world=7, ges=3`) and `1,200/1,200` randomized fuzz frames (`skipped=0, diffs=0`).
2. **Tier 1 Unconditional Bounds (`Room42Warp.lean`)**:
   - `warpPipe_x_window`, `warpPipe_x24_le`, `warpShaft_x_min`: pipe contact forces `804 ≤ px ≤ 812` (`px % 256 < 0x60` selects World 8) and `x24 ≤ 208127`; clearing `cols 48..59` roof requires `x24 ≥ 244992` (`px ≥ 957`, `col 60`).
   - `warpRoom_frames_ge_454` (`385 + 69`): two-phase excursion bound from entry `x24 = 6144` (`px = 24`) to `≥ 244992` and back to `≤ 208127` allowing arbitrary instantaneous wall velocity resets (`vx := 0`).
   - `warpRoom_frames_ge_464`: case split on whether back wall `col 62` (`x24 ≥ 250368`, `px ≥ 978`) is hit (`393 + 77 = 470`) or avoided (braking before peak `tm` to `v(tm + 1) ≤ 255` takes `≥ 395` plus return `≥ 69` = `464`).
   - `warpDrop_frames_ge_20` & `warpRoom_frames_ge_468_of_drop20`: iterating `Vertical.stepAir` across all jumped dry `FallMForceData` values `{0x60, 0x70, 0x90}` from `(y = 39, yhi = 1, spd = 4, mf = 0x7f, dum = 0xff)` needs `≥ 20` frames to drop to `y = 128`, locking the first `20` post-peak leftward frames to air cap `24` / adder `304`, where `wDropLeftDist 20 72 < warpShaftX24 - warpPipeX24Max` forces `n - tm ≥ 73` and hence `395 + 73 = 468 ≤ n`.
3. **Tier 2 Corridor Pareto DP (`room42_warp_dp.py --check`, `warpRoom_frames_ge_476`)**: Exhaustive pad-equivalence audit collapsed the `256`-byte controller space to `34` distinct ground/pipe pads and `8` air pads; chamber DP from `f = 7561` (`t = 315`, `px = 769.5625, y = 16, vx = 40`) yields minimum commit `dt = 161` (`total = 315 + 161 = 476`, matching HappyLee TAS).

### Observation
- `room42_warp_dp.py --check` (`7.64s`):
  - `Context pad equivalence verified (PADS_ALL=34 ground/pipe, PADS_AIR=8 air == 128 bytes)`
  - `Sound Warp Bounds: excursion=454, wall_hit=471, peak_no_wall=464, min_drop=21f, drop_cap24=471`
  - `Warp Corridor Pareto DP: Phase1 957 at t=392, Chamber from f=7561 (t=315) commit dt=161 -> total=476 (TAS=476)`
- Note the decoupled algebraic proof `warpRoom_frames_ge_468_of_drop20` proves `468 ≤ n` (because `dl(20, 72) = 36432 < 36865 ≤ dl(20, 73)`), whereas coupling `tm` with `v(tm)` without resetting to `0` at `957` in `room42_warp_dp.py` tightens that bound to `471`.

### Conclusion
Under ledger assumptions `W1..W5` alone, Warp Room takes `≥ 468` frames unconditionally (`454` without wall/drop coupling, `464` without vertical drop); under `W1..W6`, the Corridor DP proves `476` (`TAS = 476`, `0` frames of slack).

---

## 3. 4-2 Main Underground Room (`AreaPointer = $41`, Movie `6584..7171` = `588` frames)

### Hypothesis
Any valid 4-2 Main Room trajectory must clear `cols 84..85` (`1348 ≤ px ≤ 1356`) while keeping `final_scrL ≤ 1216` (`relX = px - scrL ≥ 132`) across the `48`-frame `VerticalPipeEntry` (`$b1ea`) scroll progression so `ScrollHandler` (`$af93`) does not load the `fe 42 68` wrong warp (`AreaPointer = $42, EntrancePage = 8` at page 5 col 15, `x = 1520`), forcing at least one `ImpedePlayerMove` (`vx := 0`) stall (`≥ 535`/`545` frames unconditionally; `≥ 571` for a 3-stage low `col 30` wall clip).

### Method & Observation
1. **ROM Streams & Wrong-Warp Gate (`Room42Main.lean`, `room42_main_dp.py --check`)**:
   - `enemy42_warp_ptr` & `enemy42_wrong_warp_ptr`: Lean `decide` checks on `Bounds.romBytes 0xA105 20` confirm bytes `2..4 = [0x1E, 0x2F, 0x60]` (Warp Room redirect `$2f`) and bytes `15..17 = [0xFE, 0x42, 0x68]` (wrong warp `$42`, `EntrancePage = 8`).
   - `wrongWarp_scroll_max` & `wrongWarp_relX_ge_132`: `48` frames of `VerticalPipeEntry` force `scrL + 255 + 48 < 1520` (`scrL ≤ 1216`) and `132 ≤ px - scrL`. Verified in `room42_main_dp.py --check` (`48-frame VerticalPipeEntry scroll gate verified (f=7171 -> 1216 OK; f=7170+Down -> >=1217 wrong warp)`) and directly in `cynes` (`pad7170=00 -> area=2f ent=0 scrL=0`; `pad7170=04 -> area=42 ent=8 scrL=2048`).
2. **Mandatory `ImpedePlayerMove` Invariant (`scrollHandler_impede_mandatory`, `one_impede_insufficient`)**:
   - Proved by induction on `$af93` `ScrollHandler` (`ScrollLock = 0`) that from `(px₀ = 40, scrL₀ = 0, pfs₀ = 40)`, while `sct = 0` and forward step `pxs ≤ 3`, the invariant `scrL ≤ px ∧ pfs = px - scrL ∧ pfs ≤ 114` holds forever. Hence reaching `132 ≤ px - scrL` forces at least one `ImpedePlayerMove` (`vx := 0, sct := 16`). Furthermore, a single `16`-frame `sct > 0` window gains at most `256 + wMaxDistR 16 = 4000 < 4608 = 18 * 256` subpixels (`one_impede_insufficient`).
3. **Unconditional Algebraic Bounds (`spawn_freefall_33`, `535`, `545`, `571`)**:
   - `spawn_freefall_33`: Iterating `Vertical.stepAir` from room entry `mainEntryVState` (`y = 48, yhi = 1, spd = 2, mf = 88, dum = 104, vfd = 0x28, state = 2`) keeps `y < 176` (`r11` floor) for `k ≤ 33`, bounding spawn frames `0..32` by cap `24` (`mCapFlight = 6399`), adder `304` (`mFricFlight`).
   - `mainRoom_frames_ge_535` (one mandatory `ImpedePlayerMove` reset with `+256` subpixel cushion): `535 ≤ n`.
   - `mainRoom_frames_ge_545` (adding end pipe braking `v(n) ≤ 255` so `p_x_scroll ≤ 0` during `VerticalPipeEntry`): `545 ≤ n`.
   - `mainRoom_lowClip_frames_ge_571`: 3-stage low `col 30` clip bound (`tEnter ≥ 192` + `10` clip frames across `468..478` + `369` braked sprint = `571 ≤ n`).
   - `mainRoom_frames_ge_587`: under `M6` (`f = 6802` clip exit `tClip ≥ 219` with `≥ 368` remaining frames), `587 ≤ n` (consistent with Maru370's `587` vs HappyLee's `588`).
4. **Negative Result — High-Tunnel Candidate Refuted in `cynes`**:
   - A synthetic high-tunnel state reaching `(px = 796.50, y = 87)` at `t = 353` had `relX = 116 < 132` (unable to clear `fe 42 68` without later stalls, dying by `t = 580`) and collided with live tunnel enemies in `cynes` at `(px = 661, y = 71)`.
5. **Emulator & Low-Clip Check (`room42_model.py`, `room42_main_dp.py`, `recheck55.py`)**:
   - `room42_model.py --check`: `Main Room TAS check: 588/588 frames exact (ges=3)`, `Fuzz Main: 1200/1200 clean (skipped=0, diffs=0)`.
   - `room42_main_dp.py --check` (`28.38s`): `Spawn freefall verified: main ground t=34 (col0 nonair max_x=15.19; max_x=61.0625, max_vx=20)`, `Sound Main Bounds: 1stall_nobrake=535, 1stall_brake=545, low_clip_3stage=571 (192+10+369), post_f6802=587 (219+368)`, `Low-clip 2D probe (t<=225): first_478_low=None, max_relX_low=0`.

---

## 4. Explicit Assumption Ledgers (`W1..W6` and `M1..M6`)

### 4-2 Warp Room (`W1..W6`, [Room42Warp.lean](../NesMario/Endgame/Room42Warp.lean))
| # | Assumption | Carried by / Proof Scope | Status |
|---|---|---|---|
| **W1** | PRG enemy list at `$9FFA` is `[0xFF]` (no enemies/lifts) and decoded `$a9ce` `13 × 64` grid (`col 4` pit, `cols 48..59 r02` roof `$61`, `cols 62..63` back wall) | Note: `Level.romBytes` in Lean only embeds `4-2 Main ($A105)` and `8-4`, so `$9FFA = [0xFF]` is recorded in `W1` rather than via `romBytes` `decide` | ROM-decoded + inspected |
| **W2** | Frame dynamics follow `X_Physics` (`$b51c`), `ImposeFriction` (`$b5cc`), `MoveObjectHorizontally` (`$bf0f`), `Vertical.stepAir` (`$bf4d`/`$bfd7`), `PlayerBGCollision` (`$dc64`) | Cross-checked `476/476` TAS + `1200/1200` `cynes` fuzz (`room42_model.py --check`); `Vertical.stepAir` machine-checked in `warpDrop_frames_ge_20` | Model fidelity (`Fuzz: 0 diffs`) |
| **W3** | Clearing `0xC2`/`0xC3` coin tiles does not yield faster horizontal/vertical transit | Coin hitbox interactions omitted in static grid | Standard gameplay invariant |
| **W4** | Entry state at `frame 7246` RAM (`x24 = 6144`, `vx = 0`, `y = 176`, `state = 0`) | Matches movie transition from vertical pipe (`frame 7246`) | Measured RAM |
| **W5** | World 8-1 commit (`WorldNumber = 7`) requires pipe mouth `804 ≤ px ≤ 812`, `y = 128`, `vy ≥ 0`, `Down` (`warpPipe_x_window`, `warpPipe_x24_le`) | Geometry + pipe check proved in Lean from `xA` foot offsets | Proved in Lean |
| **W6** | **Tier 2 only (`warpRoom_frames_ge_476`)**: every chamber run entering `x ≥ 768` (`col 48`) satisfies `tCross ≥ 315` and `room42_warp_dp.py` Pareto minimum `dt ≥ 161` | Tier 1 bounds (`454`, `464`, `468`) do **not** assume `W6` | Verified in Python DP (`7.64s`, `34` ground / `8` air pads) |

### 4-2 Main Underground Room (`M1..M6`, [Room42Main.lean](../NesMario/Endgame/Room42Main.lean))
| # | Assumption | Carried by / Proof Scope | Status |
|---|---|---|---|
| **M1** | Area `$41` enemy stream at `$A105` and decoded `13 × 96` metatile table | `enemy42_warp_ptr` (`[0x1E, 0x2F, 0x60]`) and `enemy42_wrong_warp_ptr` (`[0xFE, 0x42, 0x68]`) proved from `romBytes 0xA105 20` by `decide` | ROM-checked in Lean |
| **M2** | Frame updates obey `room42_model.py` (`GES = 8`), `Vertical.stepAir` (`spawn_freefall_33`), and `$af93` `ScrollHandler` (`scrollHandler_impede_mandatory`) | Cross-checked `588/588` TAS + `1200/1200` `cynes` fuzz (`room42_model.py --check`) | Model fidelity (`Fuzz: 0 diffs`) |
| **M3** | `LargeLiftDown` (`$27` at `x = 940`) writes zero `Platform_X_Scroll` (does not accelerate Mario horizontally) | No horizontal speed assist from lifts/enemies | ROM/emulator observed |
| **M4** | Room starts at `frame 6583` RAM (`x24 = 10240`, `px = 40`, `y = 48`, `scrL = 0`, `state = 2`, `vfd = 0x28`, `mf = 88`, `dum = 104`) | Spawn freefall proved `k ≤ 33` in `spawn_freefall_33` | Measured RAM + Lean `decide` |
| **M5** | Valid exit pipe entry (`cols 84..85`, avoiding `$A105` `fe 42 68` at `x = 1520`) requires `1348 ≤ px ≤ 1356` and `final_scrL ≤ 1216` (`132 ≤ relX`) | Proved in `mainPipe_x_window`, `wrongWarp_scroll_max`, `wrongWarp_relX_ge_132`; confirmed in `cynes` & `room42_main_dp.py` | Proved in Lean + `cynes` |
| **M6** | **Tier 2 only (`mainRoom_frames_ge_587`)**: any run clearing the `col 30` low wall clip satisfies `tClip ≥ 219` with `≥ 368` remaining braked frames (`219 + 368 = 587`) | Tier 1 bounds (`535`, `545`, `571`) do **not** assume `M6` | Verified at `f = 6802` + `room42_main_dp.py` |

---

## 5. Verification Ledger & Reproduction

### Python Checks (Re-run & Verified `exit = 0`)
- `$env:PYTHONUTF8="1"; python tools/endgame/room42_model.py --check`:
  `Warp Room TAS check: 476/476 frames exact (world=7, ges=3)`, `Main Room TAS check: 588/588 frames exact (ges=3)`, `Fuzz Warp: 1200/1200 clean (skipped=0, diffs=0)`, `Fuzz Main: 1200/1200 clean (skipped=0, diffs=0)`.
- `$env:PYTHONUTF8="1"; python tools/endgame/room42_warp_dp.py --check`:
  `Context pad equivalence verified (PADS_ALL=34 ground/pipe, PADS_AIR=8 air == 128 bytes)`, `Sound Warp Bounds: excursion=454, wall_hit=471, peak_no_wall=464, min_drop=21f, drop_cap24=471`, `Warp Corridor Pareto DP: Phase1 957 at t=392, Chamber from f=7561 (t=315) commit dt=161 -> total=476 (TAS=476) in 7.64s`.
- `$env:PYTHONUTF8="1"; python tools/endgame/room42_main_dp.py --check`:
  `48-frame VerticalPipeEntry scroll gate verified (f=7171 -> 1216 OK; f=7170+Down -> >=1217 wrong warp)`, `Spawn freefall verified: main ground t=34 (col0 nonair max_x=15.19; max_x=61.0625, max_vx=20)`, `Sound Main Bounds: 1stall_nobrake=535, 1stall_brake=545, low_clip_3stage=571 (192+10+369), post_f6802=587 (219+368)`, `Low-clip 2D probe (t<=225): first_478_low=None, max_relX_low=0 in 28.38s`.
- `$env:PYTHONUTF8="1"; python tools/route/recheck55.py`:
  `ALL CLAIMS OK` (`total_frames 1681`, `commit_frame 7723`, `forced_frames 617`, `controlled_frames 1064`, `underground 525`, `warp 442`).

### Lean Theorems & Axioms
- **`NesMario.Endgame.Room42Warp`**: Built cleanly with zero `sorryAx` (`warpPipe_x_window`, `warpRoom_frames_ge_454`, `warpRoom_frames_ge_464`, `warpDrop_frames_ge_20`, `warpRoom_frames_ge_468_of_drop20`, `warpRoom_frames_ge_476` all rely only on `[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`).
- **`NesMario.Endgame.Room42Main`**: `lake build NesMario.Endgame.Room42Warp NesMario.Endgame.Room42Main` exited `0` (`Build completed successfully (21 jobs)`, `Room42Main` compiled in `5.7s`, zero errors/warnings). `#print axioms` across all 12 audited theorems uses zero `sorry` / `sorryAx`:
  - `enemy42_warp_ptr`, `enemy42_wrong_warp_ptr`: no axioms
  - `spawn_freefall_33`: `[propext]`
  - `mainRoom_frames_ge_535`, `mainRoom_lowClip_frames_ge_571`, `mainRoom_frames_ge_587`, `world42_tier1_ge_1626`, `world42_tier1_drop_ge_1630`, `world42_lowClip_ge_1656`, `world42_corridor_ge_1680`: `[propext, Quot.sound]`
  - `scrollHandler_impede_mandatory`, `mainRoom_frames_ge_545`: `[propext, Classical.choice, Quot.sound]`
- **Full `lake build`**: Exited `0` (`Build completed successfully (393 jobs)`, including `NesMario.All`, `tools.AllGate`, `allgate:exe`).
