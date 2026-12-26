# 154 — Reset/Death Loop-Erasure, 2P (`$077A`) Elimination, and Flagship `17,671` Optimality Assembly

## Files Added (4 owned files, zero edits to existing modules)
- `NesMario/Bounds/ResetAndTwoPlayerElim.lean`
- `NesMario/Bounds/Optimal17671.lean`
- `tools/route/optimal_17671_check.py`
- `notes/154-reset-2p-and-17671-optimality.md`

---

## Key Audit Findings

1. **`HalfwayPageNybbles` is at `$91BD..$91CC` (NOT `$AF28`).**
   - `PRG[$91BD..$91CC] = [56, 40, 65, 70, 66, 40, 66, 40, 66, 40, 66, 60, 65, 70, 00, 00]`.
   - `PRG[$AF28..$AF37] = [BE, 20, 96, BB, ...]` (code bytes, not the table; certified by `halfwayPageNybbles_rom_cert`).
   - Decoded 8×4 table (`halfwayPageOf_table`):
     - W1: `[5, 6, 4, 0]`, W2: `[6, 5, 7, 0]`, W3: `[6, 6, 4, 0]`, W4: `[6, 6, 4, 0]`,
     - W5: `[6, 6, 4, 0]`, W6: `[6, 6, 6, 0]`, W7: `[6, 5, 7, 0]`, **W8: `[0, 0, 0, 0]`**.
   - Every World 8 level (`8-1..8-4`) and every `-4` castle always respawns at page `0`.
   - `PlayerLoseLife` (`$91CD..$9217`) writes none of `$075F`, `$075C`, or `$0760` (`playerLoseLife_no_routeKey_writer`), and sets `$075B` only to `halfwayPageOf w l ≤ ScreenLeft_PageLoc` (`halfwayRespawnPage_le_screen`).

2. **`RouteSegment.isReset` flags warps as resets (`noReset referencePath = false`).**
   - `(0, 1, 2) → (3, 0, 0)` and `(3, 1, 2) → (7, 0, 0)` both satisfy `RouteSegment.isReset = true` (`warp_vs_trueReset_contrast`).
   - Defined `isTrueReset a b := isReset a b && !isForwardStep a b` and `splitTrueResets`.
   - Verified `noTrueReset referencePath = true` (`referencePath_noTrueReset`) and proved `interWorld_step_lands_at_zero_zero`.
   - Proved active-prefix loop-erasure (`eraseTrueResetWalk_mem_routePaths`), matching SMB's `ContinueWorld` (`$07FD`) semantics (sole writer `$9254` in `RunGameOver`, `GoContinue` `$830E` solely called from `$82A6`/`$82E3`). Eliminates both `hnoReset` and `hstart0` in `onePlayer_elim_v3_no_hstart0`.

3. **`Coverage.routeFloor` bug flagged (left untouched outside owned scope).**
   - In `NesMario/Bounds/Coverage.lean:43-46`, `routeFloor [] = 0` and `routeFloor (c :: cs) = min c.bound (routeFloor cs)`, which forces `routeFloor cases = 0` for every list (`min x 0 = 0`).
   - Recommended follow-up (for the owner of `Coverage.lean`): match singleton `[c] => c.bound` (or add `routeFloorNonempty`).
   - In `Optimal17671.lean`, we left `Coverage.lean` untouched, defined `routeFloorNonempty`, and wired directly to `Coverage.exists_case_bound` via `axeEndOptimal_of_nonemptyCoverage` and `objective_lower_of_nonemptyCoverage`.

---

## Full 32 KiB PRG Writer Scan (`super-mario.nes` & `native_decide`)

| RAM Address | Symbol | Absolute/Indexed Writers | Notes |
|---|---|---|---|
| `$077A` | `NumberOfPlayers` | `[$8293]` (`STA`) | Title screen `SelectBLogic` only; reverse-CFG unreachable from `$AEDC`/`$838B`/`$9218` |
| `$0753` | `CurrentPlayer` | `[$9292]` (`STA`) | Inside `TransposePlayers` (`$9282`) only; `JSR $9282` callers = `[$9212, $924C]` |
| `$075B` | `HalfwayPage` | `[$914A, $920F, $B321]` | Never exceeds `ScreenLeft_PageLoc`; cleared on `Entrance_GameTimerSetup` & `NextArea` |
| `$075C` | `LevelNumber` | `[$8472, $B2FD, $DF3E]` | None in `PlayerLoseLife` (`$91CD..$9217`) |
| `$075F` | `WorldNumber` | `[$830E, $8478, $DF26]` | None in `PlayerLoseLife` |
| `$0760` | `AreaNumber` | `[$8316, $846F, $B315, $DF3B]` | None in `PlayerLoseLife` |
| `$07FC` | `WorldSelectEnableFlag` | `[$8493]` (`STA`) | `VictoryMode` only; `0` at boot |
| `$07FD` | `ContinueWorld` | `[$9254]` (`STA`) | `RunGameOver` only; `0` at boot |

All 5 reads of `$077A` are `[$828E, $8330, $8815, $885F, $9283]` (title toggle, mushroom icon, Time Up/Game Over text, player-name text, and `TransposePlayers`).

---

## Live `cynes` Verification (`tools/route/optimal_17671_check.py`, exit `0`)

- Boot state: `$077A = 0, $0753 = 0, $07FC = 0, $07FD = 0, (w, l, a) = (0, 0, 0)`.
- 1P baseline (`replay.boot()` + `happylee_4m54_032_official.fm2`): `start_press = 41, ctrl = 195, axe = 17866, objective = 17671`.
- Death & `HalfwayPage` respawn checks (10 checkpoints across `1-1`, `1-1` coin room, `1-2`, `1-2` warp area, `4-1`, `4-2` warp room, `8-1`, `8-2`, `8-3`, `8-4`):
  - `1-1` coin room (`f=654`): `362f` → `(0,0,0) scr=0 hw_load=0`
  - `1-1` post-coin (`f=1047, scr=10`): `369f` → `(0,0,0) scr=5 hw_load=5`
  - `1-2` main post-hw (`f=3159, scr=6`): `380f` → `(0,1,2) scr=6 hw_load=6`
  - `1-2` warp area (`f=3569, scr=10`): `369f` → `(0,1,2) scr=6 hw_load=6`
  - `4-1` post-hw (`f=5000, scr=9`): `367f` → `(3,0,0) scr=6 hw_load=6`
  - `4-2` warp room (`f=7401, scr=1`): `400f` → `(3,1,2) scr=0 hw_load=0`
  - `8-1` late (`f=9500, scr=14`): `386f` → `(7,0,0) scr=0 hw_load=0`
  - `8-2` late (`f=12000, scr=9`): `365f` → `(7,1,1) scr=0 hw_load=0`
  - `8-3` late (`f=14000, scr=8`): `361f` → `(7,2,2) scr=0 hw_load=0`
  - `8-4` late (`f=17588, scr=16`): `369f` → `(7,3,3) scr=0 hw_load=0`
  - **Minimum death-to-control penalty: `361` frames (`≥ 151` `levelLoadFrames`)**. Zero shortcuts found.
  - Note: HappyLee enters `4-2`'s warp pipe before `scr = 6` in `4-2` main, so the `4-2` test captured the warp room (`$2F`, `hw_load = 0`, `400f`).
- 2-Player mode (`Select` at `f=37`, `Start` at `f=41`, `$077A = 1`):
  - P1 alive: `ctrl = 195, axe = 17866, objective = 17671` (identical to 1P).
  - P1 death in `1-1` → P2: `dt = 358f`, `$0753 = 1`, `(0, 0, 0) scr = 0, px = 0:40`.
  - P1 death in `1-2` post-halfway → P2: `dt = 380f`, `(0, 0, 0) scr = 0, hw = 0`.
  - **0 2P shortcuts found.**

---

## Remaining Assumptions Ledger (`Optimal17671.lean`)

### `NonAceRunAssumptions`
1. `traceHalts`: every finishing run satisfies `Stage2.TraceHaltsReady pads smbBootState`.
2. `globalResiduals`: `GlobalNoAceBridge.GlobalResidual` holds on every pre-boundary CPU tick (`globalSafeInv_boot` is unconditional).
3. `Inv, invBoot, invStep, invOnePlayer, invFrameCase`: 1-player `OnePlayerFrameCase` invariant feeding `RouteOnePlayer`.
4. `activeResets`: `GoContinue` true resets satisfy `ActiveResetsRevisit [] (machineKeyTrace smbBootState pads)` (backed by `prg_route_halfway_writers_cert`).
5. `romLegal`: every loop-erased path satisfies `isRomLegalPath (compressKeys out) = true`.
6. `erasedComponents`: every loop-erased path satisfies `RunComponentObligationV3Cert (compressKeys out) pads.length` (also subsumes the within-area `HalfwayPage` death non-shortcut bound).
7. `finishRouteKey`: `isAxeEnd ram = true` implies `ramRouteKey ram = ⟨7, 3, 3⟩`.

### `NonAceObjAssumptions M` (adds `Smb.objective` & 2P mode)
- `runAssumptions : NonAceRunAssumptions`.
- `objToAxeEnd`: `machineObjective = some d` reaches `isAxeEnd` at `c + d` with `c ≤ 4,041` (`195` on HappyLee; `21,712 - 4,041 = 17,671`).
- `refObjBound1P`: 1P `referencePath` lower bound `M` (plugged in as `HeadlineExact17671.lean` in Wave 2).
- `numPlayersLe1`, `currentPlayerLe1`: `$077A ≤ 1` and `$0753 ≤ 1` (backed by `prg_twoPlayer_full_scan_cert` + `boot_077a_and_0753_zero`).
- `twoPlayerElim : TwoPlayerElimAssumptions M` (P1-alive bisimulation on non-gameplay text/palette reads + P1-death swap to P2 at `(0, 0, 0)` with `≥ 151f` penalty).

### `HeadlineV3SoundDecomp` (`nonAce_axeEndOptimal_17387`)
- Wires `HeadlineV3.headline_v3_tier2_ge_17387` (`17,387`, gap `284`, `98.4%`) directly to unconditional `Room84Soundness.room1_sound_ge_524`, `room2_sound_ge_267`, and `room3_sound_ge_193_climb` (completely avoiding `Room84EarlyCert`'s `xZone`/`paretoSorted` bridge theorems).

---

## Verification Gates
- `lake build NesMario.Bounds.ResetAndTwoPlayerElim NesMario.Bounds.Optimal17671`: **exit `0`** (225 jobs, 0 errors, 0 warnings in both new files).
- Hygiene scan (non-comment code): **0** `sorry` / `admit` / `axiom` / `unsafe` / `partial`; **0** `native_decide` in `Optimal17671.lean`; **0** `sorryAx` across all `#print axioms` outputs (only standard `[propext, Classical.choice, Quot.sound]` + `native_decide` certificates from ROM/DP tables).
- Collision check (`import NesMario.All`, `import NesMario.Bounds.ResetAndTwoPlayerElim`, `import NesMario.Bounds.Optimal17671`, UTF-8 no BOM): **exit `0`**.
- `python tools/route/optimal_17671_check.py`: **exit `0`**.
