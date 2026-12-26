# 157 — World 4-2 Exact Warp Wrapper and Main Room (`M6`) Closure

This note documents Campaign 2 Wave 2 assignment `#100` (`warp42-bridge`, base `main` at `79ab8bb`). Three new files were added with zero modifications to existing files, `NesMario.lean`, `NesMario/All.lean`, `notes/README.md`, or `scratch/`:

- **`NesMario/Endgame/Room42ExactCert.lean`** (`2,751` lines, `23/23` checked theorems clean, `0` `sorryAx` / `ofReduceBool` / `trustCompiler`)
- **`tools/endgame/room42_exact_check.py`** (`409` lines, `exit 0`, `0` diffs against `super-mario.nes`, `happylee_4m54_032_official.fm2`, and live `cynes`)
- **`notes/157-room42-wrapper-and-m6-closure.md`** (this note)

---

## 1. Warp Room Exact `stepWarp` Wrapper (All `256` Controller Bytes)

While wrapping `Room42Bridge.maxXFrom32_base` into public end-to-end `stepWarp` theorems over all `256` controller bytes (`ALL-456`), three soundness refinements were found and fixed in `backStep` / `backIter` / `maxXExact` / `minRetExact`:

1. **`clamp24` (`f = 7632 → 7633`, `t = 387`)**: HappyLee presses `0x03` (`L+R`), clamping grounded `vx = 40.112 → 24.064` in a single frame. `backStep` handles this when `allowClamp24 = true` and `v'/256 = 24`.
2. **`skid10`**: Grounded `xabs < 0x0B` skid-reset can yield `v' ≤ 456` (not only `v' = 0`), so `backStep` allows `newHi = max newHi0 (10 * 256 + 255)` whenever `allowSkid10 = true` and `lo ≤ 456`.
3. **`k * 456` fix**: `Room42Bridge.maxXFrom32_base` used `(k - 1) * 456` instead of `k * 456` on `k ≥ 1`; `backIter` uses `k * 456`.
4. **`minRetExact` ground `clamp24 + skid10` & `hvl_ge_m24`**: On post-drop frames `j1 > drop`, `minRetExact` includes ground `clamp24` (`24*256 ≤ vl → min vn (24*256)`) and `skid10` (`vl ≤ 10*256+255 → min vn (-456)`). On drop frames `j < drop`, `hvl_ge_m24` (`-24*256 ≤ vl j`) holds throughout.

### Exact `ALL-456` Bounds (`+1` Sharpness Verified by `room42_exact_check.py`)

| Theorem | Regime | Lower Bound | `+1` Failure Witness (`room42_exact_check.py`) |
|---|---|---|---|
| `warpRoom_frames_ge_468_cert` (`warp_exact_drop22_ge_468`) | Unconditional `clamp24 + skid10`, `drop ≥ 22` | **`468 ≤ n`** | `fail@469:(396, 0, 72)` |
| `warpRoom_frames_ge_469_cert` (`warp_exact_drop24_ge_469`) | Unconditional `clamp24 + skid10`, `drop ≥ 24` | **`469 ≤ n`** | `fail@470:(396, 0, 73)` |
| `warpRoom_frames_ge_472_air_cert` (`warp_exact_air_drop22_ge_472`) | Airborne `t = 32..tC`, `drop ≥ 22` | **`472 ≤ n`** | `fail@473:(394, 15, 78)` |
| `warpRoom_frames_ge_473_air24_cert` (`warp_exact_air_drop24_ge_473`) | Airborne `t = 32..tC`, `drop ≥ 24` | **`473 ≤ n`** | `fail@474:(394, 15, 79)` |
| `warpRoom_frames_ge_473_from7561_air_cert` (`warp_exact_from7561_air_drop24_ge_473`) | Airborne from `f = 7561` (`t = 315..tC`), `drop ≥ 24` | **`473 ≤ n`** | `fail@474:(397, 9, 76)` |

---

## 2. Main Room (`M6`) Exact `$B51C..$B5C2` 3-Facing Branch-and-Bound

`Room42ExactCert.lean` models real `$B51C..$B5C2` horizontal physics with **exact signed** velocity `v = s8 vx * 256 + xmf` in `[-40*256 .. 40*256+255]` and exact `(v, fac, md, rp, rt)` keys (deduplicated strictly on equal keys by `max x`, pruned by `m3Tail24Arr` = `runMonoRSimple` over `ALL-456`):

- **Friction table (`$B447`)**: `fric = [228, 152, 208]` (`zi = 0 → 228`, `zi = 1 → 152`, `zi = 2 → 208`).
- **Crouch/mask flag (`p7`)**: `p7 = (p &&& 0x7F ≠ 0)` triggers on `Down = 0x04` (even with `lr = 0, hasB = false`), matching live `cynes` (`0` diffs on synthetic crouch skid-reset).
- **`0x04` `SideCheck` ejection**: Disclosed live `cynes` test at `f = 6803` ejects `+1 px/f` (`sct = 15 → 16, vx = 0, md = 3`), strictly slower to `px = 768` (`358..372` vs HappyLee `353`).
- **`col 30` BFS & unbraked HappyLee**: From `t = 200`, earliest `col 30` exit (`x ≥ 480, y = 176`) is `t = 218` (`480.375, sct = 16, scrL = 357`). HappyLee unbraked (`0x41` after `t = 360`) hits the wrong warp at `scrL = 1217`, `t = 585`.
- **`Std.HashMap Nat Nat` DP (`m3EmptyHM` + `m3InitAll256HM`)**: Replacing `List.mergeSort` with `Std.HashMap.emptyWithCapacity (Nat.min 85000 (m.size * 4 + 64))` + `m.getD k 0 < x` verified all `256` `v0 ∈ 0..255` × `fac ∈ 1..3` × `md ∈ 0..3` × `rp ∈ {false, true}` × `rt ∈ 0..10` (`67,584` seeds) inside `lake build` (`2m49s` total for all `10/10` `native_decide` certificates).
- **Proof catches fixed in Lean**:
  - `stepWarp_le_monoRSimple_step`: when `(stepWarp s p).vx = 0`, `xmf` can be nonzero; closed via `v0ROf (stepWarp s p) ≤ 255 ≤ 456 ≤ Nat.min wVMaxR (v0ROf s + 456)`.
  - `hge_sub456_of_noSkid`: for `24 < s8 vx1t.1` holding Left, `25.00 - 456 = 23.56` lands in `Or.inl` (`signedV s - 456 ≤ v'`), not `24*256 ≤ v'`.
  - `hx640`: `stepWarp_m3Succs_sound` requires `640 ≤ s.x24` because `((s.x24 : Int) + 16 * sp2t.1).toNat` clamps at `0`.

### Exact Main Room Certificates (`ALL 256` Bytes)

| Theorem | Initial Set | `airMinX` | Empties At | Lower Bound |
|---|---|---|---|---|
| `mPostGnd3_122879_empty_364` | `x0 = 122879`, all `v0 ∈ 0..255`, all `fac/md/rp/rt` | `557 * 256` | step `28` (Python peak `80,054`, `tot_vis = 861,244`) | **`365 ≤ n - tExit`** |
| `mPostGnd3_123232_empty_364` | `x0 = 123232`, all `v0 ∈ 0..255`, all `fac/md/rp/rt` | `557 * 256` | step `35` (Python peak `80,054`, `tot_vis = 1,110,749`) | **`365 ≤ n - tExit`** (`219 + 365 = 584`) |
| `mPostUnion3_122879_empty_359` | `x0 = 122879`, all `v0 ∈ 0..255`, all `fac/md/rp/rt` | `0` | step `18` (Python peak `67,584`, `tot_vis = 175,076`) | **`360 ≤ n - tExit`** |
| `mPostUnion3_123232_empty_358` | `x0 = 123232`, all `v0 ∈ 0..255`, all `fac/md/rp/rt` | `0` | step `16` (Python peak `67,584`, `tot_vis = 71,724`) | **`359 ≤ n - tExit`** |
| `mPostUnion3_col72_78_empty` | `col 72`: `1140*256`, `col 78`: `1236*256`, `v0 = 0`, all `fac/md/rp/rt` | `0` | steps `4` / `5` (`L = 49` / `L = 56`) | **`50 ≤ dt1`, `57 ≤ dt2`** (`467 + 1 + 50 + 1 + 57 = 576 ≤ n`) |

### World `4-2` `1,889`-Frame Composition

`world42_exact_1889_cert` and `world42_exact_1889_table` prove:
- `617 + 584 + 468 = 1669` (`drop ≥ 22`, unconditional `clamp24 + skid10`)
- `617 + 583 + 469 = 1669` (`drop ≥ 24`, unconditional `clamp24 + skid10`)
- `617 + 579 + 473 = 1669` (airborne `drop ≥ 24`)

All three meet the `1,889`-frame rule (`forced42Frames = 617`).

---

## 3. Verification Gates & Verbatim `#print axioms`

- `lake build NesMario.Endgame.Room42ExactCert`: **exit `0`** (`57` jobs, `2m49s`).
- Hygiene scan (`sorry`/`admit`/`unsafe`/`partial`/`^\s*axiom\s+`): **`0` hits**.
- `$env:PYTHONUTF8="1"; python tools/endgame/room42_exact_check.py`: **exit `0`** (`51s`, `0` diffs):
  - `[WARP] OK: f=7632->7633 pad=0x03 clamp24 (40.112->24.064); HL t=32..396 <= maxXExact; clamp+skid d=22=468 (fail@469:(396, 0, 72)); clamp+skid d=24=469 (fail@470:(396, 0, 73)); air d=22=472 (fail@473:(394, 15, 78)); air d=24=473 (fail@474:(394, 15, 79)); f7561 air d=24=473 (fail@474:(397, 9, 76))`
  - `[MAIN] OK: m3 369/369 exact (0 diffs f=6802..7171); crouch 0x04 p7=true skid-reset OK; col31 bonk f=6827 (y=171, sct=16, vx=0); HL unbraked ww_t=585 scrL=1217; col30 BFS first_exit=t218 (480.375); BnB: gnd 122879 L=364@28, gnd 123232 L=364@35, uni 122879 L=359@18, uni 123232 L=358@16, c72 L=49@3, c78 L=56@4`
  - `[COMP] OK: 617+584+468 = 617+583+469 = 617+579+473 = 1669 (4-2 = 1,889f)`
- UTF-8 no-BOM collision check (`NesMario.All` + `Room42Bridge` + `Room42MainCert` + `Room42ExactCert`): **exit `0`**.

### Verbatim `#print axioms` (`23/23` clean, `0` `sorryAx`/`ofReduceBool`/`trustCompiler`)

- `warp_exact_drop22_ge_468`: `[propext, Quot.sound, warp_exact_drop22_ge_468._native.native_decide.ax_1_1]`
- `warp_exact_drop24_ge_469`: `[propext, Quot.sound, warp_exact_drop24_ge_469._native.native_decide.ax_1_1]`
- `warp_exact_air_drop22_ge_472`: `[propext, Quot.sound, warp_exact_air_drop22_ge_472._native.native_decide.ax_1_1]`
- `warp_exact_air_drop24_ge_473`: `[propext, Quot.sound, warp_exact_air_drop24_ge_473._native.native_decide.ax_1_1]`
- `warp_exact_from7561_air_drop24_ge_473`: `[propext, Quot.sound, warp_exact_from7561_air_drop24_ge_473._native.native_decide.ax_1_1]`
- `stepWarp_vel_pos_bounds`: `[propext, Classical.choice, Quot.sound]`
- `warpRoom_frames_ge_468_cert`: `[propext, Classical.choice, Quot.sound, soundXFrontier_empty_at_32._native.native_decide.ax_1_1, warp_exact_drop22_ge_468._native.native_decide.ax_1_1]`
- `warpRoom_frames_ge_469_cert`: `[propext, Classical.choice, Quot.sound, soundXFrontier_empty_at_32._native.native_decide.ax_1_1, warp_exact_drop24_ge_469._native.native_decide.ax_1_1]`
- `warpRoom_frames_ge_472_air_cert`: `[propext, Classical.choice, Quot.sound, soundXFrontier_empty_at_32._native.native_decide.ax_1_1, warp_exact_air_drop22_ge_472._native.native_decide.ax_1_1]`
- `warpRoom_frames_ge_473_air24_cert`: `[propext, Classical.choice, Quot.sound, soundXFrontier_empty_at_32._native.native_decide.ax_1_1, warp_exact_air_drop24_ge_473._native.native_decide.ax_1_1]`
- `warpRoom_frames_ge_473_from7561_air_cert`: `[propext, Classical.choice, Quot.sound, warp_exact_from7561_air_drop24_ge_473._native.native_decide.ax_1_1]`
- `mPostGnd3_122879_empty_364`: `[propext, Classical.choice, Quot.sound, mPostGnd3_122879_empty_364._native.native_decide.ax_1_1]`
- `mPostGnd3_123232_empty_364`: `[propext, Classical.choice, Quot.sound, mPostGnd3_123232_empty_364._native.native_decide.ax_1_1]`
- `mPostUnion3_122879_empty_359`: `[propext, Classical.choice, Quot.sound, mPostUnion3_122879_empty_359._native.native_decide.ax_1_1]`
- `mPostUnion3_123232_empty_358`: `[propext, Classical.choice, Quot.sound, mPostUnion3_123232_empty_358._native.native_decide.ax_1_1]`
- `mPostUnion3_col72_78_empty`: `[propext, Quot.sound, mPostUnion3_col72_78_empty._native.native_decide.ax_1_1]`
- `stepWarp_m3Succs_sound`: `[propext, Classical.choice, Quot.sound]`
- `m3EmptyFrom_sound`: `[propext, Classical.choice, Quot.sound]`
- `m3EmptyHM_sound`: `[propext, Classical.choice, Quot.sound]`
- `m3InitAll256HM_keys_lt`: `[propext, Classical.choice, Quot.sound]`
- `m3InitAll256HM_has`: `[propext, Classical.choice, Quot.sound]`
- `world42_exact_1889_cert`: `[propext, Quot.sound]`
- `world42_exact_1889_table`: `[propext, Classical.choice, Quot.sound]`

---

## 4. Wave 1 Verifier (`#91`) Follow-Up & Honest Residual Scope

- **Wave 1 `#91` notes** (existing Wave 1 files untouched per Wave 2 rules):
  - `Room42Bridge.lean:1608` doc comment says `peak = 468` vs `676` in `notes/153`.
  - Wave 1 `air304` theorems require explicit `addDrop ≤ 304`; `ALL-456` remains the unconditional regime.
- **Residual hypotheses / scope not yet discharged inside Lean**:
  - **Warp Room (`F_warp`, `cols 48..63`)**: `warpRoom_frames_ge_*_cert` take explicit trajectory hypotheses `hvC_pos`, `hnoCol`, `hcross`, `hdropAir`, `hgoal`, `hn120`, and `hairPre` (airborne variants) plus `hx315`/`hv315` (from `f = 7561` variant).
  - **Main Room (`M6`)**: `stepWarp_m3Succs_sound` / `m3EmptyFrom_sound` / `m3EmptyHM_sound` take explicit `hcol`, `warpNoSideHit`, `hx640`, `hp`, `hair`, and `hsteps`. Not yet formalized in Lean: `col 30` earliest exit `tExit ≥ 218` (verified in `room42_exact_check.py` via BFS), `0x04` `SideCheck` `+1 px/f` ejection at `f = 6803` (verified in `cynes`), and `col 22 / 72 / 78 / 80` climb timing lemmas linking `mPostUnion3_col72_78_empty` (`467 + 1 + 50 + 1 + 57 = 576`) to `n ≥ 583`.
