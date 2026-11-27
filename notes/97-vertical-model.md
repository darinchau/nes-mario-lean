# 97 — A3 closed: `NesMario/Endgame/Vertical.lean` is the ROM now

Status: current. Supersedes the stub tables described in note 96 §9 item 1.

## What the stub was

`NesMario/Endgame/Vertical.lean` (before this commit) was not a transcription of anything:

| stub | ROM (`decompiled.html`) |
|---|---|
| `jumpForce = [4,4,4,4]` | `JumpMForceData $b424 = 20 20 1e 28 28 0d 04` |
| `jumpSpeed = [0xD8,0xE0,0xE8,0xF0]` | that is `MaxLeftXSpdData`; `PlayerYSpdData $b432 = fc fc fc fb fb fe ff` |
| `fallForce = [0,0,0,0]` | `FallMForceData $b42b = 70 70 60 90 90 0a 09` |
| `fallSpeed = [2,4,6,8]` | `InitMForceData $b439 = 00 00 00 00 00 80 00` |
| `landRule` = "solid ∧ vy ≥ 0 ∧ nybble < 5" | the nybble rule is right, but the test is on the first **non-empty foot metatile** after a climb test, an axe test and a hidden-coin test, and the *state default* (`0 → 2` when nothing is under the feet) is what makes the floor load-bearing every frame |

Nothing in the tree referenced the stub's names, so the replacement is silent for the rest of the
build (`Room279.lean` imports the module but only in prose).

## What is in the module now

* **Tables pinned to ROM bytes** by `decide` theorems: `jumpMForce_rom`, `fallMForce_rom`,
  `playerYSpd_rom`, `initMForce_rom`, `climbUpper_rom`, `xAdder_rom`, `yAdder_rom`. A typo now
  fails the build instead of drifting.
* **`jumpIndex`** (`$b4bb`): one increment per threshold passed, `9 / 16 / 25 / 28` on
  `Player_XSpeedAbsolute`, so the index is `0..4` (`jumpIndex_le_four`), `5` in water, `6` in a
  whirlpool.
* **`initJump`** = `InitJS $b4a0`: `dummy := 0`, `mf := InitMForceData[k]`, `orig := y`,
  `diff := 1`, `state := 1`, `force := JumpMForceData[k]`, `forceDown := FallMForceData[k]`,
  `spd := PlayerYSpdData[k]`. `initJump_spd` pins the starting speed to `[-4,-1]`.
* **`forceOf`** = `FallingSub $b36d` + `JumpSwimSub $b376`: `state 2` always takes
  `VerticalForceDown`; a rising jump keeps the impulse only while A is held on two consecutive
  frames or while `((orig - y) % 256) < diff` -- the ROM's `sbc`/`cmp`/`bcc` is 8-bit, so the
  wrap is part of the model, not an artefact. `forceOf_fall` is the usable corollary.
* **`imposeGravity`** = `$bfd7` with the player's `$02 = 4`, in the ROM's *order*: dummy absorbs
  `mf` and its carry feeds the position; the high byte takes that carry **plus `$07`** (the 6502
  borrow when the speed is negative); then the force is added to the fraction and *its* carry to
  the speed; then the clamp (`speed ≥ 4 ∧ mf ≥ $80 → speed = 4, mf = 0`).
  `imposeGravity_pos` is the closed form: the 16-bit position advances by
  `speed + carry(dummy + mf)` exactly.
* **`stepAir`** = one airborne frame = force rule then mover.
* **Foot probes**: `footCells` returns `(x+3, y+$20)` and `(x+$0c, y+$20)`; `footAdder_rom` proves
  the ROM's adder tables give those two adders for the small, swimming and big/crouching bases
  alike (so the whole size/swim/crouch dispatch drops out of the foot check), and the buffer
  index is `col = (x + adder) & $0f`, `row = ((y + $20) & $f0) - $20`, matching note 96 §4.
* **`landTest`** = `DoFootCheck $dcf6` in order: first non-empty of (left, right); climbable ->
  `climb`; rising -> `skip`; `$c5` -> `axe`; `$5f`/`$60` -> `invisible`; `y &&& $0f < 5` ->
  `land`; else `impede`.
* **`land`** = `LandPlyr $dd44` (snap `y &&& $f0`, clear speed and fraction, `state := 0`);
  `land_snap` and `land_state` are the usable facts.
* **`bgDefault`** = `PlayerBGCollision`'s default `0 -> 2`, with `bgDefault_ground`.

## Evidence

`tools/endgame/xcheck_vertical.py` (new), the same two-layer trick as the horizontal map:

1. **python ↔ Lean.** Walks the module's own `moverDomain` (13 500 states: `y ∈ 0..4` x
   `yhi ∈ {96,128,144,176,240}` x `spd ∈ {-4..-1, 0..4}` x `mf ∈ {0,64,128,192,240,255}` x
   `dum ∈ {0,128}` x `force ∈ {$1e,$20,$28,$70,$90}`) through `vertical.vstep` with the same
   checksum: **13 500 states, checksum 1103196537 on both sides.**
2. **ROM ↔ model.** Patches a savestate of a real falling frame (17613, `Player_State = 2`,
   `y = 130`) and sweeps `y ∈ {80,96,112,128,144,160}` x `spd ∈ {-5..4}` x `mf` x `dum`, stepping
   one frame with no buttons: **720/720 patched states exact** on `(y, yhi, speed, mf, dummy)`.
   The whole frame pipeline runs (`PlayerBGCollision`, `FallingSub`, `MovePlayerVertically`), so
   this validates the arithmetic *and* the force rule and the state default on the ROM.

## Two facts that changed the picture

* **The vertical speed range is `[-5, 5]`, not `[-4, 4]`.** `PlayerYSpdData` gives `$fb = -5` for
  `jumpIndex` 3/4, and the clamp is conditional on `mf ≥ $80`, so the speed can also step *up* to
  `5` for a frame (`vstep(144, 1, 4, 255, 0, 0x28) = (148, 1, 5, 39, 255)`). Any statement of the
  form "at most 4 px per frame" is false; the honest bound is `|dy| ≤ 5`, which the closure
  (`notes/scratch/vclose.py`) confirms: advance in `[-5,5]`.
* **The force rule is a sequence, not a choice.** `$b37a-$b380` needs A held on two consecutive
  frames, and the `DiffToHaltJump` fallback (`$b382`) can only fire at the jump origin while still
  rising, so on land the impulse runs for a prefix and then the falling force for ever. Modelling
  the force as "one of the two, freely" over-approximates the arc (advance `≤ 7` instead of `5`).
* **The DP's vertical model is a simplification.** `floor_lab.dp` applies one frame of the jump
  impulse and then `V.FALL_FORCE[k]` for every airborne frame (no hold-A impulse rule), and zeroes
  the vertical speed on ground frames. That is why note 96's §4 DP trails a phantom surface
  instead of modelling the arc. It is not fatal for the 279 bound (the bound only needs an
  over-approximation of `y`), but it is a *different* function from the ROM's and must be replaced
  by `Vertical.forceOf` + `Vertical.stepAir` when `hprof` gets stated.

## Lean-side status

`lake build NesMario.Endgame.Room279 NesMario.Endgame.Vertical` is green (40 s cold). What the
module does **not** yet have, and what `hprof` will want next:

1. a **reachable closure** over `(k, spd, mf, dum)` that bounds the mover independently of the
   terrain (python closure: 1145 states, speeds `-5..5`, `max |dy| = 5`; add the Lean twin and
   `decide` the bounds);
2. the **frame-level transition** `stepRom` (default, vertical step, land, snap) packaged with its
   invariant, i.e. the vertical half of the `Room279` envelope.

## Reproduce

```bash
source scripts/lean4-env.sh && lake build NesMario.Endgame.Vertical   # 40 s cold
python tools/endgame/xcheck_vertical.py                               # both layers PASS
```
