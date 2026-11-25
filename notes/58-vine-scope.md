# 58 — 4-2, claim B: the vine-present variant

**Status:** current. Claim A (vine absent) verified end-to-end; claim B (vine present) is
**dominated**: the only vine brick in the 4-2 streams buys its transition no earlier than
TAS frame 7289 against the TAS's 7222, i.e. **≥ +67 frames**, and `LB(vine) = 1663 > 1584`.

Scope: W4-2 leg = movie frames `6043..7723` (1681 frames, note 55). Branch `l3-42-vine`,
base `6a9ea0d`. Everything below is ROM- or emulator-derived; the "not proved" list is §8.

---

## 0. Short answer

1. **There is exactly one vine brick in 4-2** — in the underground area (`ptr 0x41`, base
   `0xacd8`), page 4, column 0, row 3, i.e. `x = 1024`, `y = 80..95`, raw record `03 85`
   (1-byte small object, index 5 = "brick, vine"). Areas `0x29` (side-pipe room), `0x2c`,
   `0x61`, `0x22` and the warp area `0x2f` contain none. So B is **not vacuous** — the user's
   suspicion ("redundant vine, entertaining but slower") is the right shape, only stronger.
2. **`GES 1` (`Vine_AutoClimb`) is reachable and measurable**: the climb is `7/8 px/frame` up,
   `511/256 px/frame` down, and the vine grows `1 px / 2 frames`.
3. **The vine→warp transition is gated on `VineHeight == $60`** (`VineEntr`, `$b0ac`). Since the
   vine grows upward at 2 frames/px, that is **192 frames of growth** before the transition may
   fire — 4× slower than the climb itself. A clean single vine (`VineFlagOffset = 1`) caps at
   `$30` and therefore **never** fires the transition; the observed poke run confirms the player
   is parked with no control.
4. **Cost:** `bump → AreaPointer change` is `1 + 192 + 58 = 251` frames (growth-gated climb +
   the ROM's 58-frame `ChgAreaMode` hand-off). The TAS's pipe does the same hand-off in
   `7038 → 7222 = 184`. Any vine-present route is therefore ≥ +67 frames slower at the level's
   only vine, so **claim B cannot improve the bound** (§6).

---

## 1. Claim A: the 4-2 TAS never climbs a vine

Fresh replay of `happylee_4m54_032_official.fm2` (cynes, `tools/replay.py` boot), frames
`6043..7723`, `GES` = `$000E` after each step:

```
GES histogram: {0: 211, 3: 51, 5: 1, 7: 354, 8: 1064}   n = 1681
```

No frame has `GES 1`, so `Vine_AutoClimb` never runs and no climb is on the route. This matches
note 55's phase table (211 = loads 163+24+24; 51 = pipe entry 50 + commit frame; 1 = the 4-1
`PlayerEndLevel` tail; 354 = intros/entrances; 1064 = 588 underground + 476 warp room).

`VineHeight ($0399)` is nonzero on 99 legacy frames (6190, 6550…, 7229–7244) — that is **not** a
climb: `ChkOverR` (`.cache/smb.asm:2668` = `$9197`, called from `PlayerEntrance`) calls `Setup_Vine`
whenever an area entry has `JoypadOverride != 0`, so the intro/demo walks plant phantom vines in
areas that have no vine brick. `GES` stays `7/8` throughout, so these are cosmetic. The 4-2 bump
below is the only *real* vine in the leg.

## 2. Vine objects in the W4-2 streams (raw ROM bytes)

Decoded with `tools/bounds_level.py:decode_area` (= `ProcessAreaData $c144` semantics:
`kind = b0 >> 5`, `idx = b0 & $1f`, `x = (page & $10) << 4 + (col << 4)`, `row` for kinds 4/5/6).
`python tools/route/vine42.py --world 3`:

| slot | ptr | base | type | objects | vine brick |
|---|---|---|---|---|---|
| 0 | `0x22` | `0xa537` | 1 | 40 | – |
| 1 | `0x29` | `0xa832` | 1 | 3 | – (IntroPipe `x=160`, CastleObject, ScrollLock) |
| 2 | `0x41` | `0xacd8` | 2 | 79 | **`off=48  raw=03 85` → page 4, col 0, row 3, `x=1024`** |
| 3 | `0x2c` | `0xa88f` | 1 | 50 | – |
| 4 | `0x61` | `0xa210` | 3 | 62 | – |

* The record is a 1-byte small object (`b0 = $03` → kind 0, index 5). Index 5 in
  `BrickQBlockMetatiles` (`.cache/smb.asm:6746-6750`, second set, `AreaType != 1`) is `$5B`, so
  the block renders as `$5B` and `BlockCode` dispatches it to `VineBlock` (`$bddf`).
* `x = 1024`, `y = $20 + 16·3 = 80..95` (row `r` ↔ `y = 32 + 16·r`; verified against the RAM
  block buffer at frame 7038: `B1[3][0] = $5B`, and the hidden-coin `$5F` objects of rows 5/6/7
  at `x = 1024/1040/1056`).
* Surroundings: `RowOfBricks` at `(1040,48)`, question blocks at `(1008,96)`, `(1040,96)`,
  `(1056,112)`, a `row 0e` `AlterAreaAttributes` at `x=1056` (which is what moves `AreaPointer`
  to `$2f` at frame 6731), the vertical warp pipe `(1344,128)` and the exit pipe `(2992,240)`.
* Destination: nothing needs to be stored in the vine. `Vine_AutoClimb` → `SetEntr` keeps the
  current `AreaPointer`, which the level's own `row 0e` record has already set to `$2f`
  (the warp zone).
* The same stream `0xacd8` is reachable as `ptr 0x1a` (type 0) and `ptr 0x37` (type 1) in other
  worlds — this is the "vine at the end of the level" other ports use. **For 4-2 it is slot 0x41.**
* Global scan of every pointer that can appear in `AreaAddrOffsets` (`--all`): 6 areas carry a
  vine brick, 5 of them reachable (`0x23`, `0x24`, `0x28`, `0x31`, `0x41`). `0x41` is 4-2's.

## 3. `GES 1`: entry, rates, exit (citations)

| fact | address | source |
|---|---|---|
| climbable metatile is `$26` | `$de7a` `VineCollision` | `.cache/smb.asm:11274` `cmp #$26` |
| `$26` + `Player_Y_Position < $20` → `GES := 1` | `$de88` | `VineCollision` (`:11281`) |
| entry also zeroes `X_Speed`/`X_MoveForce`, snaps x to the vine column, `Player_State := 3` | `$de7a`–`$de8e` | `PutPlayerOnVine` (`:11274-11290`) |
| `GES 1`: `Y_HighPos == 0 && Y < $E4` → `AltEntranceControl := 2`, `ChgAreaMode`; else `JoypadOverride := $08`, `Player_State := 3` | `$b1c7` `Vine_AutoClimb` | `.cache/smb.asm:5147` |
| `VineEntr` requires `VineHeight == $60` exactly, else re-enter `Entrance_2` each frame | `$b0ac` | `.cache/smb.asm:5009` |
| up: `Y_Speed = $FF`, `Y_MForce = $20` ⇒ `-1 + 32/256 = -7/8 px/frame` | `$b450` `ProcClimb`, tables `$b44a`/`$b44d` | `.cache/smb.asm:5484-5500` |
| down: `+1 + 255/256 = +511/256 px/frame` | same | same |
| integration `pos += speed + mforce` (carry into the position byte) | `$b3cf` `ClimbingSub` | `.cache/smb.asm:5422` |
| growth: `+1 px` when `FrameCounter` bit 1 is set ⇒ `1 px / 2 frames`; cap `VineHeightData[VineFlagOffset] = $30 / $60` | `$b94b` `VineObjectHandler`, `$b949` | `.cache/smb.asm:6130-6165` |
| `$26` is written into the block buffer only once `VineHeight >= $20` (32 px) | `$b999` `WrCMTile` | `.cache/smb.asm:6168` |
| slide while climbing: `±4 / ±14 px` every `ClimbSlideTimer = 24` frames, never leaves the 16-px column | `$b3c7` `ClimbAdderLow` | `.cache/smb.asm:5419-5421` |

**Measured** (emulator, this branch):

* climb: `y 47 → 0` in 54 frames, then wrap and `227` at frame 7127 — 77 px in 88 frames =
  `0.875 px/frame` exactly;
* growth after the TAS bump: `VineHeight 1 → 26` over frames `7041..7090` = **2 frames/px**;
* `$26` cells: only above the brick, one cell wide (`x 1024..1039`); the brick itself stays `$5B`
  (the vine path in `VineBlock` never writes a used-block).

So "x is frozen" is right up to `±14 px / 24 frames` slide, and the climb is pure vertical time.

## 4. Cost model

```
grow(h)        = 2·h                         -- VineObjectHandler: 1 px per 2 frames
climb_up(dy)   = ceil(8·dy / 7)              -- ClimbingSub + ProcClimb (7/8 px/frame)
climb_down(dy) = ceil(256·dy / 511)          -- $FF/$20 on the way down
transition     = 58                          -- GES 1 -> AreaPointer change (measured 7127 -> 7185)

vine_cost(dy)  = 1 + max(grow($60), grow($20) + climb_up(dy)) + transition
               = 1 + max(192, 64 + ceil(8·dy/7)) + 58        -- (= 251 for dy = 77)
```

The `grow($60)` term dominates: `VineEntr` forbids the transition below `VineHeight = 96`, and
growth is 4× slower than the climb, so the player is **pinned at the vine's tip** — faster
climbing buys nothing. `dy = 77` is the 4-2 geometry: the vine starts at `y = 80`, the climb
starts at `y = $30` (standing on the bumped brick), and `Vine_AutoClimb` fires at head
`y = $E3 = 227` (i.e. `-29`), so `48 + 29 = 77` px.

`python tools/route/vine42.py --warp`:
```
vine warp: bump 1 + grow(gate $60) 192 / climb path 151 (76 px) + transition 58 = 251 frames
TAS pipe: bump 7038 -> control in $2f at 7222 = 184 frames; delta = +67
```
(`climb_dy` prints 76 because the clamp is `y <= $E3`, i.e. 48..227 = 179 screen px = 76 px of
true travel above the brick; the 77th pixel is the wrap.)

## 5. The 4-2 instance, with the emulator check

* The TAS **does** bump this brick, at frame **7038** (`Setup_Vine`: slot 5 at page 4, x 0,
  y 80). It is incidental — the jump at `x = 1024` clears the gap and the player never touches
  the vine. Since the TAS reaches `x = 1024` at 7036, **7038 is the earliest possible bump** on
  any route that is not faster than the TAS's run.
* Poke test (RAM forced to `GES 1`, `Player_State 3`, `y = $30`, x in the vine cell at frame
  7040; movie pads afterwards): climb at exactly `-0.875 px/frame`, `Vine_AutoClimb` at 7127,
  `AreaPointer` change to `$2f` at **7185** (`= 7040 + 88 + 58 − 1`), and then the player is
  **parked**: `GES 7`, `AltEntranceControl 2`, `x = 56`, `y = 240`, no control for the rest of
  the run, because at 7185 `VineHeight` was 16→48, never `$60`. With `VineFlagOffset = 1` the cap
  is `$30`, so `$60` is unreachable: **a clean single vine soft-locks in the warp area.**
* In the movie the bump sees `VineFlagOffset = 2` (`ChkOverR` had already incremented it at the
  area load), so the height lookup reads `VineHeightData+2` = the next ROM byte (`$AD`, the
  `lda`-opcode at `$b94b`) — a 173-px cap by accident. That path *can* reach 96, but only after
  192 frames of growth, and the height at the trigger is then whatever the cap schedule says, not
  `$60` — i.e. the gate is a coincidence window, not a design guarantee.
* Budget accounting (`LB` in the sense of note 55):

```
LB(vine) = (617 - 50)          forced frames, minus the pipe entry the vine replaces
         + 403                 run LB, x 40 -> 1024 (984 px: (984*256+6080)/640 = 402.9)
         + 251                 vine: bump + growth-gated climb + transition
         + 442                 warp-room travel LB (note 55)
         = 1663  >  1584 = 617 + 525 + 442 = LB(no vine)
```

## 6. Verdict on claim B

* **Not vacuous.** 4-2 has a vine brick, `GES 1` is reachable, and the destination is the warp
  zone (via the level's own `row 0e` pointer), so B is a genuine alternative route.
* **Dominated, in both currencies:**
  * at the only bump, `251` vs the pipe's `184` → **≥ +67 frames**;
  * as a leg bound, `1663 > 1584` — using a vine *weakens* the bound, so the separation into
    A/B is safe: the theorem keeps the tight no-vine number.
* **Fragile as well:** the `VineHeight == $60` gate makes the transition a coincidence window;
  the clean-state case freezes (observed), and the accidental `VineFlagOffset = 2` case depends
  on `ChkOverR` phantom vines from the area load, which a different route need not reproduce.

## 7. Two-claim structure for the final theorem

```
A  (GES != 1 on 6043..7723):          leg >= 1584   (note 55, being tightened)
B  (GES 1 occurs, i.e. a vine climb): leg >= 1663   (this note, §5)
=>   4-2 leg >= min(1584, 1663) = 1584, and the TAS's 1681 is 97 frames above it.
```

Read as: `LB_42 = min(LB_A, LB_B)`, with `LB_B` proved *not* to dominate, so adding "vines are
allowed" to the model cannot weaken the bound. Claim A is the one that carries the theorem; B is
a discharged case.

## 8. What I did **not** prove

1. **No legitimate vine route was synthesized.** The climb measurements come from a RAM poke at
   frame 7040 (`GES`, `Player_State`, `y` forced), not from controller inputs. The branch sweep
   (`--sweep 7020:7040`, 21 branch frames × 44 jump programs) does bump the brick — **82
   programs** grow the vine past `$20` and leave 1–2 `$26` cells — but **none reaches `GES 1`**:
   the player never lands on the vine, because the brick's top (`y = 48`) is 13 px above the
   TAS's own apex (`y = 77`) and the fall back through the cell does not stick. So "a vine climb
   is possible in 4-2" rests on the ROM geometry plus the poke, not on an end-to-end movie.
2. **The positive side of the gate was not demonstrated.** I did not show a run that arrives with
   `VineHeight == $60` and regains control in `$2f`; only the negative case (parked) was
   observed. The claim "B is feasible but +67" is therefore conditional: if the gate can never be
   satisfied in 4-2, B is *impossible* and the verdict is even stronger, not weaker.
3. **+67 is a bound on the vine leg only.** It does not tighten 1584: note 55's slack (~63 frames
   underground, ~34 warp room) is untouched, and the 403 run LB assumes the bump can be hit at
   the distance-LB pace, which the TAS does not achieve (452 frames for the same distance).
4. **Solidity of the vine brick to a falling player** is unresolved: a poke to `y = $30` stands
   on it indefinitely, but the TAS's bump-and-fall at 7038..7090 returns to the floor (the
   `$26`/`$5B` write order during growth was not instrumented). Irrelevant to the bound, relevant
   to any future attempt to build the vine route.
5. **The `VineFlagOffset` semantics past 2** (`VineHeightData` overrun) are read off the ROM, not
   tested; only the `VFO = 1` and `VFO = 2` cases were exercised.

## 9. Reproduce

```bash
python tools/route/vine42.py --world 3            # the W4 area table + the one vine brick
python tools/route/vine42.py --all                # every reachable pointer with a vine brick
python tools/route/vine42.py --warp               # 251 vs 184, delta +67
python tools/route/vine42.py --cost 96            # climb_cost(96) = 110; growth 64/96/192
python tools/route/vine42.py --search 7036        # jump timings from before the bump: no hit
python tools/route/vine42.py --sweep 7020:7040    # 82 programs bump, 0 reach GES 1 (~10 min)
```

Replay used for the measurements: `tools/replay.py` boot + `tools/fm2.py` pads (31 s per
1681-frame pass). `GES`/`VineHeight`/`AreaPointer` addresses as in §3.
