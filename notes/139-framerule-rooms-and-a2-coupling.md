# 139 — Frame-Rule Room Bounds, Rung A2 Timer-Refund Coupling, and Task 3 Flag Raise

Status: **complete**. Delivers:

- `NesMario/Endgame/EndLevelCoupling.lean` — ROM-certified Task 3 flag raise (`+160`), Rung A2
  end-level timer-refund coupling (`+1,506`), and exact `F - 7` flagpole-trigger upgrade (`+19`),
  lifting the composed route bound from **`13,322` → `14,988` → `15,007`** (gap `4,349` → `2,664`).
- `NesMario/Endgame/FrameRuleRooms.lean` — exact `F - 7` flagpole trigger lemma, 2-state
  `X_Physics` cold-start potential bound (`vPot` / `dPot`), room-level **frame-rule impossibility
  theorems** for **World 8-1**, **World 8-3** (exact play optimality, gap `0`), **World 4-1**, and
  **World 1-1 (2)**, plus tightened bounds for `1-1 (1)`, `1-1 coin`, `1-2 ug`, and `8-2`, lifting
  the composed bound to **`15,054`** (gap **`2,617`**, **`+1,732`** over `13,322`).
- `tools/endgame/framerule_rooms_check.py` — independent verification against `super-mario.nes`,
  exact 2-state `X_Physics` DP, and `cynes` replay of the HappyLee 4:54.032 TAS (`0 diffs`).

## 1. Resolving Task 3 (`RaiseFlagSetoffFworks` `$d34e`) — `+160` Frames

`notes/62-endlevel-rung.md` left Task 3 unclaimed because the ROM initialization of the flag's Y
coordinate was unidentified (note 62 listed `$91`). The object is **`StarFlagObject` (`$31`)**,
*not* `FlagpoleFlagObject` (`$30`), and it is initialized by `CastleObj`:

```
9860: a9 90   lda #$90
9862: 95 cf   sta Enemy_Y_Position,x   ; initial Y = $90 (144)
9864: a9 31   lda #StarFlagObject      ; $31
9866: 95 16   sta Enemy_ID,x
```

`RaiseFlagSetoffFworks` (`$d34e`) tests `cmp #$72; bcc SetoffF; dec Enemy_Y_Position,x`. Thus:
- `31` frames decrement `$90 -> $71`,
- frame `32` sees `$71 < $72`, enters `SetoffF -> DrawFlagSetTimer`, arms `EnemyIntervalTimer,x := #$06`,
  and increments `StarFlagTaskControl` (`3 -> 4`).

Total: **`32` frames per flagpole × 5 = `+160` frames** (`flagRaiseFrames_init`, `flagRaiseIter_31`,
`flagRaiseIter_32`, `flagRaiseTotal_eq`). Disjoint from `ges 8`, Task 2, Task 4 (`EndLevel.lean`),
pipes, and level loads (`Load.lean`). Measured in `cynes` on 5/5 flagpoles: `0x90 -> 0x71`, exact
duration `32` frames.

(Correction to `notes/62` §"flagpole glitch": `Enemy_ID+5` *is* `0x30` on all 5 flagpoles. In 1-1,
4-1, 8-1, and 8-2, Mario grabs at `y = 164` or `165 ≥ $a2` (`162`), so `FlagpoleRoutine` (`$b873:
cmp #$a2; bcs GiveFPScr`) transitions `ges 4 -> 5` on the very same frame as the grab.)

## 2. Rung A2 (`AwardGameTimerPoints` `$d312` + `RunGameTimer` `$b764-$b792`) — `+1,506` Frames

All ROM bytes certified directly against `NesMario.smbPrg` (`endLevelRomCert`):
- `GameTimerData` (`$912d`) = `[0x20, 0x04, 0x03, 0x02]`; flagpole header bytes (`$A68E=0x50`,
  `$A537=0x52`, `$A9FF=0x92`, `$AB05=0x50`, `$A4CE=0x90`) yield `GameTimerSetting = [1, 1, 2, 1, 2]`
  and starting displays **`[401, 401, 301, 401, 301]`** (sum `1,805`).
- `ResGTCtrl` (`$b786`) reloads `GameTimerCtrlTimer` (`$0787`) with `#$18` (`24` frames), gated by
  `OperMode ≠ 0 ∧ ges ≥ 8 ∧ ges ≠ 11 ∧ Player_Y_HighPos < 2` (`$b756`, `$b760`).
- `gtRun_inv` proves the sharp invariant across any mix of active and `yhi ≥ 2` paused frames:
  `24 * (disp₀ - disp) + gtRem gtc₀ ≤ n + gtRem gtc`, yielding `ticks ≤ (n + 23) / 24`.
- `AwardGameTimerPoints` (`$d312`) decrements the display by `1` per frame until `000`, then advances
  on the next frame: `awardFrames disp = disp + 1`.
- Exact integer coupling (`segment_refund_exact`, `segRefundBound_le`):
  `24 * (n + award) ≥ 24 * L + 23 * n + 1`, hence `L + 1 + (23 * n) / 24 ≤ n + award` (monotone in `n`).
- **World 1-1 multi-segment soundness**: `GameTimerCtrlTimer` is a frame timer (`$0787`), so it
  drains to `0` during 1-1's two internal pipe transitions (`1-1 (1) -> coin room -> 1-1 (2)`).
  We soundly use `segRefund3Bound L n₁ n₂ n₃ = L + 1 + (n₁ - ⌈n₁/24⌉) + (n₂ - ⌈n₂/24⌉) + (n₃ - ⌈n₃/24⌉)`,
  avoiding the off-by-1 error of a single `⌈(n₁+n₂+n₃)/24⌉`. Verified exact on `cynes` (ticks
  `16 + 5 + 10 = 31`, `gt: 400 -> 385 -> 380 -> 370`, `gtc` remainder exact on all 8 segments).

Note: `notes/62` estimated `+~1,310` for A2 because it subtracted `11,735 / 24 ≈ 490` across all
levels instead of only the five flagpole levels' play time (`7,202 / 24 ≈ 300`). Exact verified A2
gain is **`+1,506`** on both `F - 16` (`14,988`) and `F - 7` (`15,007`, `+19` travel).

## 3. Exact Flagpole Trigger (`F - 7`) and `vPot` Cold-Start Potential

1. **Exact flagpole trigger pixel (`F - 7` vs `Bounds/Level.lean`'s `F - 16`)**:
   `HandleClimbing` (`$de2e`) checks `6 ≤ $04 < 10`, where `$04 = (px + adder) % 16`. Since
   `max(BlockBuffer_X_Adder $e3b0) = 0x0D = 13`, triggering a flagpole at column `F` (`F % 16 = 0`)
   forces **`px ≥ F - 7`** (`flagpole_trigger_x_ge`, `+9` px = `+3..+4` frames per flagpole).
   Every single HappyLee flagpole grab occurs at **exact pixel `F - 7`**:
   `1-1: 3161`, `4-1: 3593`, `8-1: 6009`, `8-2: 3449`, `8-3: 3417`.

2. **Two-state `X_Physics` cold-start potential (`vPot`, `dPot`)**:
   Auditing `NesMario.Endgame.latchRom` + `adder` (`X_Physics` `$b51c`) and every writer of
   `PlayerFacingDir` (`$33`) in `decompiled.html`, the sole dry-land writer outside entrance/climbing
   is `OnGroundStateSub` (`$b361`), which sets `facing := lr` *after* `X_Physics` when `state = 0`
   and `lr ≠ 0`. While `v < 25 * 256` (`xabs < 0x19`) and `rspeed = 0` (`RunningSpeed` turns nonzero
   only at `xabs ≥ 0x1c`), sustaining `+456` is impossible:
   - `diff = (facing ≠ md) = true`: either `chkRFast` (`+304`, cap `24`) or grounded `lr = md`
     (`+456`, cap `40`, setting `diff := false`).
   - `diff = false`: either `lr ∈ {0, md}` (`+228`, keeping `diff = false`) or `lr ≠ md` (`+152`).
   Hence `Φ(v, diff) = v + (if diff then 152 else 0)` rises by `≤ 304`/frame until the first
   crossing `v ≥ 25 * 256`, then `v` rises by `≤ 456`/frame up to `40.255` (`vel_le_vPot`).
   This 1-D algebraic bound matches the full 2-state `X_Physics` DP to **0 frames on 8/8 legs**
   (`framerule_rooms_check.py`), with `vPot 21 = 6536`, `vPot 30 = 10495`, `dPot 30 = 9296`.

## 4. Per-Room Bounds and Frame-Rule Impossibility Theorems

| leg | `S -> T` (`D` px) | old `rampC` (`F-16`) | `F-7` `rampC` | **`vPot` bound** | TAS play | gap | slack (`notes/35`) | need to save rule | Lean theorem / verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **8-3** | 40 → 3417 (3377) | 1357 | 1361 | **1367** | 1367 | **0** | n/a (fragile) | ≥1 (play) | `w83_play_exact_optimal`: **EXACT OPTIMAL** |
| **8-1** | 40 → 6009 (5969) | 2394 | 2398 | **2404** | 2411 | **7** | 2 | ≥19 | `w81_no_21frame_rule_save`: **NO 21f save** |
| **4-1** | 40 → 3593 (3553) | 1428 | 1431 | **1437** | 1443 | **6** | 12 | ≥9 | `w41_no_21frame_rule_save`: **NO 21f save** |
| **1-1 (2)** | 2616 → 3161 (545) | 224 | 228 | **234** | 240 | **6** | 20 | ≥1 (21 total) | `w11_2_no_21frame_rule_save`: **NO 21f save** |
| **1-1 (1)** | 40 → 896 (856) | 352 | 352 | **358** | 368 | 10 | — | — | `leg11_1_ge_358` (`+6`) |
| **1-1 coin** | 24 → 192 (168) | 77 | 77 | **83** | 111 | 28 | — | — | `leg11_coin_ge_83` (`+6`) |
| **1-2 ug** | 40 → 2832 (2792) | 1127 | 1127 | **1133** | 1280 | 147 | — | — | `leg12_ug_ge_1133` (`+6`) |
| **8-2** | 40 → 3449 (3409) | 1370 | 1374 | **1380** | 1496 | 116 | 0 (all `k≥2` die) | — | `leg82_ge_1380` (bullet-bill wait) |

Notes on **8-3** post-grab & **8-2**:
- **8-3**: HappyLee jumps off the `y = 48` platform at `f=14440`, wraps over the top of the screen
  (`yhi=0, y=254 -> 221 -> 253 -> yhi=1, y=1..17`), and grabs the top of the flagpole at `f=14489`
  (`x=3417, y=17, ges 8 -> 4`), spending `61`f in `FlagpoleSlide` (`ey5 = 48 -> 170` triggers
  `GiveFPScr` at `y = 139`) + `112`f in Task 0 = `173`f (`t4 = 14939`, `itc = 11`, load `15059`).
  Dropping early (`drop=14441` → `y=160` gives `end=15080`, `+21` frame rule; `drop=14442` → `y=154`
  gives `t2=14669`, `7`f slower than `14662`). A `y = 162..164` flagpole-glitch grab at `f = 14489`
  was *not* hit by `drop=14425..14442` and is not formally ruled out by a 2D ending proof — only
  the play phase `1367` (gap `0`) is certified.
- **8-2**: The `116`-frame gap stems from the deliberate bullet-bill-glitch setup wait at
  `x = 3264..3270` (`f = 12288..12314+`, `e0 = 0x33`), which yields a `1`-frame Task 0 (`12475 ->
  12476`). Frame-rule delay sweep at `f = 10979` breaks for every even `k ≥ 2` (`pole = None`).

## 5. Headline Bound Progression

| milestone | bound | gap to 17,671 | delta |
|---|---:|---:|---:|
| `Load.headline_with_loads` | 13,322 | 4,349 | — |
| `+ Task 3` flag raise (`5 × 32`) | 13,482 | 4,189 | `+160` |
| `+ Rung A2` timer refund (`F - 16`) | 14,988 | 2,683 | `+1,506` |
| `+ Exact F - 7` flagpole trigger | 15,007 | 2,664 | `+19` |
| `+ vPot` cold-start (`1-1, 1-2, 4-1, 8-1, 8-2, 8-3`) | **15,054** | **2,617** | `+47` |

Composition (`headline_vpot_a2_task3`):
`4,539 (non-flagpole + 1-2 ug) + 8,768 (1-1:1048 + 4-1:1779 + 8-1:2605 + 8-2:1724 + 8-3:1612) + 530 (Task 4) + 1,057 (loads) + 160 (Task 3) = 15,054`.

## 6. Verification & Axiom Audit

- `lake build NesMario.Endgame.EndLevelCoupling NesMario.Endgame.FrameRuleRooms`: **0 errors, 0 `sorry`**.
- `EndLevelCoupling.lean`: ROM-byte certificate `endLevelRomCert` uses `native_decide` on
  `NesMario.smbPrg`; all arithmetic, Task 3, and `gtRun` theorems use only standard Lean axioms
  (`[propext, Quot.sound]` or `[propext, Classical.choice, Quot.sound]`).
- `FrameRuleRooms.lean`: **zero `native_decide`**, zero `sorry`; all theorems use only
  `[propext, Quot.sound]` or `[propext, Classical.choice, Quot.sound]`.
- `$env:PYTHONUTF8="1"; python tools/endgame/framerule_rooms_check.py`: **ALL CHECKS PASSED (0 diffs)**
  (ROM bytes + headers, 8/8 `vPot == 2-state DP`, 8/8 dry-land segments entry state + pointwise
  `x ≤ x0 + dPot(k)` + exact tick count + exact `gtc` remainder, 5/5 flagpoles `F - 7` + `T2=gt+1` +
  `T3=32 (0x90->0x71)` + `T4=itc+106`).

## 7. Assumption Ledger (`FR1..FR4`)

- **FR1 (ROM data)**: Area streams, flagpole X positions (`Bounds.trigTable`), `HandleClimbing`,
  `BlockBuffer_X_Adder`, `GameTimerData`, `ResGTCtrl`, `AwardGameTimerPoints`, `CastleObj` flag init,
  `RaiseFlagSetoffFworks`, and area header `GameTimerSetting` bytes.
- **FR2 (Subroutine step fidelity)**: Horizontal/facing steps match `X_Physics` (`$b51c`) +
  `ImposeFriction` (`$b5cc`) + `OnGroundStateSub` (`$b361`) + `MoveObjectHorizontally` (`$bf0f`);
  timer steps match `DecTimers` + `RunGameTimer` (`$b74f-$b792`) + `AwardGameTimerPoints` (`$d312`).
- **FR3 (Entry state)**: Each dry-land leg enters at `(spd=0, mf=0, facing=1, md=0, rspeed=0)`
  (verified 8/8 in `cynes`).
- **FR4 (Measured slack — impossibility corollaries only)**: `8-1` slack `2` and `4-1` slack `12`
  from `notes/35`. (All room bounds and `15,054` do *not* use `FR4`.)
