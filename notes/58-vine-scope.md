# 58 — 4-2 vine scope (claim B of the 4-2 lower bound)

Claim A = "no vine climb is used in the leg" (`GES ≠ 1`); claim B = "a vine climb is allowed".
This note answers claim B from the ROM data plus emulator measurement (cynes).

**Verdict: 4-2 *does* contain a vine (`x = 1024`, page 4 col 0 row 3, raw `03 85` at ROM `0xad08`),
so claim B is not vacuous by data. It is nevertheless *dominated* with a wide margin: the only exit a
vine climb can produce enters the warp room with `AltEntranceControl = 2`, and that entrance carries a
mandatory **316-frame** penalty (192 frames waiting for the new room's vine to grow to `$60`, then
~100 frames of forced climbing and ~24 frames of walking before control returns). The TAS's pipe
route pays 25 frames for the same room. A vine route would have to reach the area load **291 frames
earlier** than the pipe does (frame 6881 instead of 7172) to break even, and `GES 1` cannot even
happen before ~7100 (the `$26` tile only exists 64 frames after the bump).**

Tool: `tools/route/vine42.py` — every number below is reproducible with it (§7).

---

## 1. Raw ROM data: the vine exists

World-4's slice of `AreaAddrOffsets` is `AreaAddrOffsets[WorldAddrOffsets[3] …] = [0x22, 0x29, 0x41,
0x2c, 0x61]` (`WorldAddrOffsets $9cb4`, `AreaAddrOffsets $9cbc`, `FindAreaPointer` `.cache/smb.asm:7415`).

| slot | ptr | `area_data_addr` | `AreaType` | header | objects | what it is |
|---|---|---|---|---|---|---|
| A=1 | `0x29` | `0xa832` | 1 (ground) | `38 11` | 4 | 4-2 start room (x 0..160) |
| A=2 | `0x41` | `0xacd8` | 2 (underground) | `48 0f` | 79 | the underground leg (x 0..3808) |
| — | `0x2f` | `0xa9ce` | 1 (ground) | `10 51` | — | warp room (pipe *and* vine destination) |
| — | `0x45` | `0xa28f` | 2 (underground) | `9b 07` | — | brief's "area 3" (not on the TAS route) |

For orientation: `0x22` = 4-1, `0x2c` = 4-3, `0x61` = 4-4 (`AreaType 3` castle).

### 1.1 The one vine record

Area objects are 2-byte records (`ProcessAreaData $9508`, `DecodeAreaData $9595`,
`GetAreaDataAddrs $9c22`): `b0 = col<<4 | row`, `b1 & 0x70` = object class (`GetLrgObjAttrib`),
`b1 & 0x0f` = small-object id, `b1` d7 = page increment. `y = 16*row + 32`
(`GetAreaObjYPosition`, `.cache/smb.asm:3993`).

```
stream 0xacd8 + 48 bytes = ROM 0xad08
0xacd8: 48 0f 0e 01 5e 02 bc 01 fc 01 2c 82 41 52 4e 04
0xace8: 67 25 68 24 69 24 ba 42 8d 22 a5 25 b6 26 c7 22
...
0xad08: 03 85        <- col 0, row 3, id 5, page-increment
0xad0a: 05 02 13 21 16 02 27 02 2e 02 88 72 c7 20 ...
```

`03 85` = page 4, col 0, **row 3**, small-object id **5** → world x = **1024**, y = 16·3 + 32 = **80**.

`BrickWithItem` (`$9b19`, inside `DecodeAreaData`) adds `$05` for `AreaType ≠ 1`, so in the
underground tile set id 5 = metatile **`$5b`** = the vine block (`BrickQBlockMetatiles`;
`BlockCode $bdbd` → index 5 = `VineBlock $bddf`).

Runtime confirmation, independent of the decoder: bumping the brick runs `Setup_Vine`
(`$b91e`, `.cache/smb.asm:6107`), which copies the block into enemy slot 5 —
`VineObj_Page = 4`, `VineObj_X = 0` (→ x = 1024) — and the block buffer `$06d0` (page B1) cell
row 3 col 0 changes `$5b → $c4` (bumped vine brick) while `$26` tiles appear above it in rows 2, 1, 0.

### 1.2 There is no other vine in 4-2

`vine42.py --all` scans every pointer reachable from `AreaAddrOffsets`. Exactly five distinct area
streams contain a vine brick (seven pointer values, some aliasing one stream); one of them is 4-2's:

| pointer | area | x | row | raw |
|---|---|---|---|---|
| `0x28` | 2-? | 1328 | 3 | — |
| `0x24` | 3-? | 2096 | 3 | — |
| **`0x41`** | **4-2 underground** | **1024** | **3** | **`03 85`** |
| `0x31` | 5-? | 1360 | 3 | `53 05` |
| `0x23` | 6-? | 1296 | 3 | `13 05` |

4-2's start room (`0x29`), its warp room (`0x2f`) and its enemy streams contain **no** vine.
The `$2f` bytes in the world-4 enemy streams are not `VineObject` enemies — they are the payload of
row-`$0e` records (`ParseRow0e $c231`: 3-byte `world, ptr, page` redirects), e.g. `1e 2f 60`.
So the only vine source in 4-2 is the bumped `$5b` block at x = 1024.

## 2. Vine mechanics (ROM)

Cited lines are `.cache/smb.asm`; addresses are CPU addresses.

**Growth.** `Setup_Vine $b91e` (6107) stores the block page/x/y into enemy slot 5, `inc`s
`VineFlagOffset`, and `VineObjectHandler` (6132) decrements the vine `y` / increments `VineHeight`
**on 2 of every 4 frames** (`lda FrameCounter; lsr; lsr; bcc`) → **0.5 px/frame**, against
`VineHeightData = $30,$60` (6130). `WrCMTile $b999` (6168) writes metatile **`$26`** at the growing
tip, but only once `VineHeight ≥ $20` **and** the target cell is empty.

**Climbing.** `PlayerPhysicsSub $b450` → `ProcClimb $b465` (5495) with
`Climb_Y_SpeedData = 00 ff 01` (5478), `Climb_Y_MForceData = 00 20 ff` (5480):
no input → 0; UP → speed `$ff`, force `$20`; DOWN → speed `$01`, force `$ff`.
`ClimbingSub $b3cf` (5422) adds the dummy without carry propagation, so

| direction | rate |
|---|---|
| up | **224/256 px/frame = 7 px per 8 frames (0.875)** |
| down | **257/256 px/frame** |

Horizontal speed is zero while climbing; `ClimbSlideTimer` (`$0789`) allows a 16-bit nudge of
`ClimbAdderLow = 0e 04 fc f2` (5419) every 24 frames, i.e. **|Δx| ≤ 14 px per 24 frames**.

**Entry.** `HandleClimbing $de2e` (11234) → `VineCollision $de7a` (11274): side contact →
`PutPlayerOnVine $de88` (11281) (`Player_State := 3`, `Player_X_Speed := 0`); support contact on `$26`
with `Player_Y_Position < $20` → **`GES := 1`**.

**Exit — `Vine_AutoClimb $b1c7` (5147):**

```
b1c7  lda Player_Y_HighPos
b1c9  bne AutoClimb        ; HighPos != 0 -> keep climbing, JoypadOverride := UP
b1cb  lda Player_Y_Position
b1cd  cmp #$e4
b1cf  bcc SetEntr          ; HighPos == 0 and y < $e4 -> exit
b1dd  SetEntr: lda #$02
b1df           sta AltEntranceControl
b1e2           jmp ChgAreaMode
```

Two consequences a naive "climb to the tip of the vine" model gets wrong: the exit needs
`Player_Y_HighPos = 0`, i.e. Mario must climb **off the top of the screen**, and then `y < $e4`
(227) — 29 px above the screen top; and from `GES 1` on the climb is input-independent
(`JoypadOverride`).

**Destination — this is the crux.** `SetEntr` does *not* call `LoadAreaPointer`: `ChgAreaMode $b213`
→ `InitializeArea $8fe4` loads the **stale `AreaPointer $0750`** (`0x2f`, the warp room) with
`EntrancePage $0751`, because `AltEntranceControl ≠ 0`. So the vine and the vertical pipe reach the
**same room**; they differ only in `AltEntranceControl` (2 vs 1) — and that difference is what
`PlayerEntrance` switches on, `.cache/smb.asm:4977`:

```
b069: PlayerEntrance  lda AltEntranceControl
b06c:                 cmp #$02
b06e:                 beq EntrMode2          ; <-- alt 2: "enter from pipe or with vine"
...
b09b: EntrMode2       lda JoypadOverride     ; set by Vine_AutoClimb's AutoClimb path
b09e:                 bne VineEntr
b0a0:                 lda #$ff
b0a2:                 jsr MovePlayerYAxis    ; normal alt-2 entry: slide up 1 px
b0a5:                 lda Player_Y_Position
b0a7:                 cmp #$91
b0a9:                 bcc PlayerRdy
b0ab:                 rts

b0ac: VineEntr        lda VineHeight
b0af:                 cmp #$60               ; <-- the gate: the NEW room's vine must be $60
b0b1:                 bne ExitEntr           ;     otherwise return and re-enter next frame
b0b3:                 lda Player_Y_Position
b0b5:                 cmp #$99               ; y >= $99: state := 3 (climb) and force UP
...
b0bd:                 lda #$03
b0bf:                 sta Player_State
b0c2:                 lda #$08               ; force UP via AutoControlPlayer
b0ca:                 jsr AutoControlPlayer
b0cd:                 lda Player_X_Position
b0cf:                 cmp #$48               ; until x >= $48 ...
b0d1:                 bcc ExitEntr
b0d3: PlayerRdy       lda #$08               ; GES := 8, facing := 1, alt := 0,
b0d5:                 sta GameEngineSubroutine    DisableCollisionDet := 0, JoypadOverride := 0
```

So an alt-2 (vine) entrance into 4-2's warp room requires **`VineHeight = $60` in that room**, which
is itself a vine that must *grow there*: 96 px at 0.5 px/frame = **192 frames**, during which
`VineEntr` returns every frame and Mario stands still at y = 240. Then he is force-climbed
(0.875 px/frame) from y = 240 to y < 153 (~100 frames), and walks right to x ≥ 72 (~24 frames)
before `PlayerRdy` returns control. Measured end to end: **316 frames** (§3.3).

### 2.1 Cost model

```
climb_up(dy)   = ceil(dy * 256 / 224)      # 0.875 px/frame
climb_down(dy) = ceil(dy * 256 / 257)
grow(h)        = 2 * h                     # 0.5 px/frame
vine_exit_cost = grow(32) + climb_up(y_entry + 29) + 24 (area load) + 316 (alt-2 warp entry)
```

From the highest `$26` cell that the vine can ever provide (buffer row 2) the exit needs roughly
`grow(32) = 64` frames of growth plus a ~70-frame climb, plus the load and the 316-frame alt-2
entry. Calibration: the measured run entered `GES 1` at `y = 31` and reached `SetEntr` 69 frames
later (7168 → 7237), i.e. `climb_up(31 + 29 = 60) = 69` — the formula matches the emulator.

## 3. Measurement (cynes)

### 3.1 The brick is bumpable; the TAS's own arc misses it

Branching at frame 7023 (TAS grounded, x24 = 984, y = 133), `RIGHT|A` with A-hold ≥ 10 bumps the
brick: earliest **frame 7037** (`VineHeight 1`) with A-hold 12–14. The TAS's own arc (A-hold ≤ 8)
passes at y = 77–78 — 14 px above the brick — and does not bump it.
Growth is 2 frames/px: `VineHeight` 32 at ~7099, and the `$26` tiles are in the buffer at rows 2/1/0
by ~7100/7180 (bumping `VineHeight` to 96 takes until ~7229).

### 3.2 A natural grab does not exist

The measured facts, without assuming a tile coordinate convention:

* from the room floor (y = 176) the highest the player's `y` reaches in the vine column is **77**,
  for every A-hold from 10 to 32 (64 timings, two branch points);
* the only frames in which the player is in the column at that height are 7037–7039 — the same
  frames in which the head-hit test bumps the brick, i.e. he is at the *brick's* buffer row 3;
* the `$26` cell one row above it (row 2) does not exist until ~7100 (`VineHeight ≥ 32`, 64 frames
  after the bump), by which time the TAS is ~60 px past the column;
* 640 pad programs from the TAS's own states (`--vinerun`, `--reach`, `--jumpenv`) produced **0
  contacts with a `$26` cell** and never a `Player_State = 3` or `GES 1`.

From the pipes (y = 120/128, x ≥ 1152) the apex is high enough, but the column is 112 px away —
more than 45 frames at the 2.5 px/frame cap, while the high-`y` window lasts ~10 frames.

### 3.3 The vine exit, measured (synthetic `GES 1` entry — an upper bound on how good a vine can be)

Poking Mario onto the vine tip (x24 = 1032, y = 32, `Player_State = 3`) and pressing UP:

| frame | event |
|---|---|
| 7168 | `GES 1` fires at y = 31; climb begins, `JoypadOverride = UP`, input-independent |
| 7203 | y = 0 |
| 7205 | y = 255, `Player_Y_HighPos = 0` (above the screen) |
| 7237 | y = 227 → `SetEntr`: `AltEntranceControl := 2` |
| 7240–7263 | `GES 0` — area load (24 frames) |
| 7264 | warp room, `alt = 2`: **x = 56, y = 240, `Player_State = 3`** |
| 7264–7455 | **no motion at all** (192 frames): `VineEntr` returns each frame — the room's own vine is growing from 0 to `$60` |
| 7456–7528 | forced climb, y 240 → 176 |
| 7528–7580 | y 176 → 152 (below `$99`), then walk right |
| 7580 | `GES 8`, `alt = 0`, `PlayerFacingDir = 1` — **control returns, 316 frames after the entry** |

The TAS's pipe route reaches the same room at 7222 with `alt = 1` and has control at **7247**
(25 frames). Same room, same `AreaPointer 0x2f`, 291 extra frames.

A second run that also poked `VineHeight := $60` at the load was **identical** (entry 7337, control
7653): the 192-frame wait is *re-growth in the new room*, not the state carried over.

## 4. Verdict on claim B

**Dominated, by ~267–291 frames, on three independent counts.**

1. **Structure (decisive, input-independent).** The vine exit necessarily sets
   `AltEntranceControl = 2`, and an alt-2 entry into `0x2f` costs 316 frames (192 growth + ~100 forced
   climb + ~24 walk) before control, against 25 for the pipe (`alt = 1`). To break even the vine would
   have to reach the area load **291 frames earlier** than the pipe's 7172 — i.e. by frame **6881**.
2. **Data.** `GES 1` cannot happen before the `$26` tile exists: the tile needs `VineHeight ≥ 32`,
   i.e. 64 frames of growth after a bump, and the bump itself needs a jump with A-hold ≥ 10 that the
   TAS's arc misses by 14 px. Earliest realistic `GES 1` ≈ 7100–7160, exit ≈ 7200–7240, load ≈
   7224–7264 — already at or after the pipe's load.
3. **Reachability.** No natural grab was found in 640 pad programs, so even the 474-frame
   bump→control path has no known construction; the measured 7168 `GES 1` is a poke, i.e. an
   optimistic lower bound on the vine's cost.

The vine is the "entertaining but slower" case the user suspected, and then some: it is not slower
by climbing, it is slower by a mandatory 192-frame wait in the destination room.

## 5. What is *not* proved

* No Lean lemma about `Vine_AutoClimb`, `PlayerEntrance`/`VineEntr` or `Player_State` persistence.
  §3 is cynes measurement, not proof; §2 is a code reading.
* The 316-frame alt-2 entrance was measured twice (with and without a `VineHeight` poke). It is an
  upper bound on how *fast* the entrance can be, so it is the right direction for a lower bound, but
  it is a measurement, not a derivation; `VineEntr`'s exact per-frame behaviour during the growth
  wait (192 frames = 96 px at 0.5 px/frame, exhaustive over `VineObjectHandler` logic) is
  consistent with the code but not proven frame-by-frame.
* The floor-jump reach test (highest `y` in the column = 77 vs the brick row's head-hit) is empirical
  over A-hold 10..32 at two branch points, not exhaustive over all jump timings. This does not affect
  the verdict (§4.1/§4.2 do not depend on reachability).
* No claim about the other four vine bricks (2-?, 3-?, 5-?, 6-?); out of scope.
* The `AreaPointer 0x2f` destination argument is a code reading of `InitializeArea` plus the measured
  `AP = 0x2f` at both the pipe load (7172) and the vine load (7240) — the two room loads are the same
  stream (`0xa9ce`), but I did not diff their block buffers frame by frame.

## 6. Two-claim structure for the final 4-2 theorem

Let `frames` be the underground leg (area-2 load at frame 6543 to the pipe commit) and
`LB_A = 1584` (current travel bound; TAS 1681).

```
theorem four_two_frames : frames >= LB_A  ∨  frames >= LB_A + 267
```

* **Claim A (`GES ≠ 1`).** Satisfied by the TAS itself: over movie frames 6043..7723 `GES` only takes
  0, 3, 5, 7, 8 (`.cache/trace42.csv`, `GES` column). The leg's travel bound applies unchanged; this
  is the branch the final theorem uses for the actual run.
* **Claim B (`GES = 1` occurs).** Then the run goes `SetEntr` → `ChgAreaMode` with
  `AltEntranceControl = 2` → the warp room, and pays the alt-2 entry: ≥ 192 frames of growth wait +
  ≥ 100 frames of forced climb + walk before `PlayerRdy`. The measured run (bump 7037, `GES 1` poked at
  7168) reached control at 7580 = 543 frames after the bump, against the pipe's 184 frames from
  x = 1024 to control at 7247; a real grab can only be later, so `frames ≥ 1681 + 267`.

The disjunction is exhaustive over the only vine source in the level (§1.2), and the margin (267)
is far larger than the ±20 frames of timing uncertainty in the measurements, so the leg's bound
survives the vine without a search.

## 7. Reproduction

```
python tools/route/vine42.py --all                    # world windows, the only 5 vine bricks
python tools/route/vine42.py --ptr 0x41 --dump        # 4-2 underground objects (vine at off 48)
python tools/route/vine42.py --cost 61 --entry-row 3  # climb/growth cost model

# bump the brick (A-hold 12), watch growth and the $26 tiles
python tools/route/vine42.py --search 7023 --script "81:14,01:30,0:60" --dump-buffer 7100

# the vine exit and the 316-frame alt-2 warp-room entry
python tools/route/vine42.py --search 7023 --script "81:14,01:30,0:100,08:130" \
    --poke-at 7140 --poke-ram "0x6d=4,0x86=8,0xce=32,0x1d=3,0xe=8" \
    --resume 7247 --resume-horizon 400
```

Key RAM: `GES $000e`, `Player_State $001d`, `Player_PageLoc $006d`, `Player_X_Position $0086`,
`Player_Y_Position $00ce`, `Player_Y_HighPos $00b5`, `AreaPointer $0750`, `EntrancePage $0751`,
`AltEntranceControl $0752`, `VineFlagOffset $0398`, `VineHeight $0399`, `VineObj_Page $0073`,
`VineObj_X $008c`, `ChangeAreaTimer $06de`. Block buffer: `BlockBufferAddr $9bdd = $0500/$06d0`,
cell = `base + row*16 + col`.
