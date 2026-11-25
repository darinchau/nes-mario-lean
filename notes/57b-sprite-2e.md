# 57b — 4-2 underground: the sprite at the 58-frame stall is a **power-up** (`Enemy_ID = $2e`), not a platform

Worker #2 brief: `.cache/pix/02-sprite2e.md`. Branch `pi-web-agent-l3-sprite2e`, base `6a9ea0d`.
Tool added: `tools/trace/sprite_trace.py` (per-frame dump of all six sprite slots + the enemy-stream
parser state). Data: `.cache/sprites41.csv` (frames 6600–7140, regenerable in ~31 s); the stall window
itself is checked in as `notes/data/sprite42_6740_6920.csv` (full table) and
`notes/data/sprite42_6740_6920.md` (readable table, frames 6740–6920).

## 0. Answer in one line

`Enemy_ID $2e` is **`PowerUpObject`** (the mushroom/flower/star that pops out of a bumped block). It is a
*pickup*, not a solid body: it cannot block, push or carry Mario, and it cannot be the stall's cause — it
sits **stationary at world x = 448** (page 1, x `$C0`) for the whole stall while Mario is at x = 468…481,
i.e. **4–33 px in front of it and vertically clear of it** (the two boxes do overlap on the spawn frame
6779–6782, but `Enemy_State < 6` there skips the collision code entirely). Deleting it from 6779 on
changes Mario's x by **0.0000 px** over 6770–6900. Area 0x41's stream *does* contain lift-class objects
(7 of them, IDs `$26`×2 and `$27`×5, world x 928–2480), but none is within 300 px of the stall, and
`PlatformCollisionFlag $03a2` is `$00` on every frame of 6740–6920.

## 1. What is loaded in the window

| RAM | value | meaning |
|---|---|---|
| `EnemyData $e9/$ea` | `$a105` | `E_UndergroundArea2` (`EnemyDataAddrLow[0x1d]=$05`, `High[0x1d]=$a1`) |
| `AreaType $074e` | 2 | underground |
| `AreaPointer $0750` | `$2f` | pipe-entry pointer (the level's own table entry is `0x41`, `World4Areas .bulk $22,$29,$41,$2c,$61`) |
| `WorldNumber $075f` / `AreaNumber $0760` | 3 / 2 | world 4, level 2 |
| `PrimaryHardMode $076a`, `SecondaryHardMode $06cc` | 0, 0 | — |

So the stream bytes to decode are `0xa105…`, and the stream stays `$a105` for the whole window (the
`Row14_AlterAreaAttributes` objects at offsets `0x0f` and `0x2a` set `AreaPointer` to `$42` and `$25`
*for the next pipe entry*; they do not reload anything by themselves).

## 2. Raw ROM bytes (dumped from `super-mario.nes`, iNES header 16 bytes)

```
a100  25 0b 27 b4 ff 0f 02 1e 2f 60 e0 3a a5 a7 db 80 3b 82 8b 02 fe 42 68 70 bb
a119  25 a7 2c 27 b2 26 b9 26 9b 80 a8 82 b5 27 bc 27 b0 bb 3b 82 87 34 ee 25 6b
a132  ff
```

`0xa105…0xa132` = 46 bytes = the complete enemy stream for 4-2's underground; `0xa133` starts
`E_UndergroundArea3` (`1e a5 0a 2e 28 27 2e 33 c7 0f 03 1e 40 07 …`), which is **not** parsed in this
window. Raw hex as a flat list, for grep-ability:

```
0f 02 1e 2f 60 e0 3a a5 a7 db 80 3b 82 8b 02 fe 42 68 70 bb 25 a7 2c 27 b2 26 b9 26 9b 80
a8 82 b5 27 bc 27 b0 bb 3b 82 87 34 ee 25 6b ff
```

## 3. The decoder, read from the ROM (`ProcessEnemyData $c144`)

The parser is not "triplets of (Y, ID, X)" as the folklore has it. Per `ProcessEnemyData`/`Inc2B`:

* `byte0 = (EnemyData)[EnemyDataOffset]`. `$ff` = end of stream → `CheckFrenzyBuffer`.
* `byte0 & $0f == $0e` (**row $0e**) = *area-pointer object*, **3 bytes**: `byte1 → AreaPointer`,
  `byte2 & $1f → EntrancePage`, and it is only applied when `byte2 >> 5 == WorldNumber`. Advance **+3**
  (`Inc3B` at `$c25b`).
* `byte0 & $0f == $0f` and `EnemyObjectPageSel == 0` = *page control*, **3 bytes**: `EnemyObjectPageLoc :=
  byte1 & $3f`; nothing else in the byte is used. (Two `inc EnemyDataOffset` at `$c19f/$c1a2` plus one
  more on re-entry into `ProcLoopCommand`; measured, see §4.) The page-control path then does
  `inc EnemyObjectPageSel` at `$c1a5`, so **at most one page control is processed per stream** and every
  later `$?f` byte is an ordinary object — this is why `2f 60` (ofs 3 below) is *not* a second page
  control but a hard-mode-only object.
* `byte1` bit 7 set and `EnemyObjectPageSel == 0` → `EnemyObjectPageSel := 1`, `EnemyObjectPageLoc++`
  (`$c17b-$c186`; only reachable in a stream that has not seen a page control yet). It runs *before*
  the boundary test, so a pending object increments the page once even if it does not spawn yet.
* Slot guard `$c156`: if the target slot is the last one (`x = 5`), only an object whose
  `byte1 & $3f == $2e` is accepted; anything else `rts`es **without advancing** (`$c15a-$c163`) — "this
  part is quite possibly residual code, but it has the effect of keeping enemies out of the sixth slot".
  This is why slot 5 is reserved for `PowerUpObject`/`VineObject`.
* `Enemy_PageLoc := page`, `Enemy_X_Position := byte0 & $f0`, `Enemy_Y_HighPos := 1`,
  `Enemy_Y_Position := (byte0 & $0f) << 4`; reject (no advance) if `(page,x)` is beyond
  `ScreenRight_X_Pos + $30`.
* `byte1 & $40` = "secondary hard mode only": with `SecondaryHardMode == 0` the object is **skipped**
  (advance +2).
* `byte1 & $3f` in `$37…$3e` → **group enemy** (`HandleGroupEnemies`, `$c71b`): `t = ID-$37`;
  `t < 4` ⇒ Goomba (→ BuzzyBeetle if `PrimaryHardMode`), else Green Koopa; `y = $70` if `t & 2` else
  `$b0`; count `= 2 + (t & 1)`; all placed at `ScreenRight_X_Pos` and `+$18` steps, *not* at `byte0`'s x.
* otherwise `Enemy_ID := byte1 & $3f`, `Enemy_Flag := 1`, `InitEnemyObject` → `CheckpointEnemyID`
  (IDs `< $15` get `Enemy_Y_Position += 8`).
* advance **+2** for normal objects (`Inc2B` at `$c25e` is the *first* of the two `inc`s at
  `$c25e`/`$c261` — the label really means "increment by 2"), **+3** for row `$0e`.

## 4. Hand decode of `0xa105` (verified against the emulator, 4/4 spawns)

`page` starts at 0; `sel` = `EnemyObjectPageSel`. Byte offsets are from `0xa105`.

| ofs | bytes | x | row | y | ID (masked) | name (init routine) | page | effect |
|---|---|---|---|---|---|---|---|---|
| 0 | `0f 02 1e` | – | f | – | – | page control | **2** | sets page 2; `1e` unused |
| 3 | `2f 60` | `$20` | f | `$f0` | `$20` | – | 2 | **skipped**: `byte1 & $40` = hard-mode-only |
| 5 | `e0 3a` | group | 0 | – | `$3a` | Goomba group (`t=3`) | 2 | **spawned frame 6856** |
| 7 | `a5 a7` | `$a0` | a | `$a0` | `$27` | **LargeLiftDown** (platform) | 3 | **spawned frame 6932** (slot 3) |
| 9 | `db 80` | `$d0` | b | `$b0` | `$00` | GreenKoopa | 4 | **spawned frame 7054** (slot 4) |
| 11 | `3b 82` | `$30` | b | `$b0` | `$02` | BuzzyBeetle | 5 | **spawned frame 7094** (slot 1) |
| 13 | `8b 02` | `$80` | b | `$b0` | `$02` | BuzzyBeetle | 5 | pending (Mario leaves) |
| 15 | `fe 42 68` | – | e | – | – | area-pointer object | 5 | `AreaPointer := $42`, `EntrancePage := 8` |
| 18 | `70 bb` | group | 7 | – | `$3b` | Green Koopa group (`t=4`, 2×) | 6 | beyond reach |
| 20 | `25 a7` | `$20` | 5 | `$50` | `$27` | **LargeLiftDown** | 7 | beyond reach |
| 22 | `2c 27` | `$20` | c | `$c0` | `$27` | **LargeLiftDown** | 7 | beyond reach |
| 24 | `b2 26` | `$b0` | 2 | `$20` | `$26` | **LargeLiftUp** | 7 | beyond reach |
| 26 | `b9 26` | `$b0` | 9 | `$90` | `$26` | **LargeLiftUp** | 7 | beyond reach |
| 28 | `9b 80` | `$90` | b | `$b0` | `$00` | GreenKoopa | 8 | beyond reach |
| 30 | `a8 82` | `$a0` | 8 | `$80` | `$02` | BuzzyBeetle | 9 | beyond reach |
| 32 | `b5 27` | `$b0` | 5 | `$50` | `$27` | **LargeLiftDown** | 9 | beyond reach |
| 34 | `bc 27` | `$b0` | c | `$c0` | `$27` | **LargeLiftDown** | 9 | beyond reach |
| 36 | `b0 bb` | group | b | – | `$3b` | Green Koopa group (2×) | 10 | beyond reach |
| 38 | `3b 82` | `$30` | b | `$b0` | `$02` | BuzzyBeetle | 11 | beyond reach |
| 40 | `87 34` | `$80` | 7 | `$70` | `$34` | `NoInitCode` (inert) | 11 | beyond reach |
| 42 | `ee 25 6b` | – | e | – | – | area-pointer object | 11 | `AreaPointer := $25`, `EntrancePage := 11` |
| 45 | `ff` | | | | | end of data | | 46 bytes total ✓ |

ID → name mapping comes from the equates and the init jump table (`CheckpointEnemyID $c26c` →
`InitEnemyRoutines $c282`, one `.dd2` per ID, `$24…$2c` = the platform/lift family):

```
$00 GreenKoopa      $02 BuzzyBeetle   $05 HammerBro      $06 Goomba        $07 Bloober
$0a GreyCheepCheep  $0b RedCheepCheep $0c Podoboo        $0d PiranhaPlant  $0e GreenParatroopaJump
$11 Lakitu $12 Spiny $14 FlyingCheepCheep $16 Fireworks $17 BBill/CCheep frenzy $18 Stop_Frenzy
$24 InitBalPlatform  $25 InitVertPlatform  $26 LargeLiftUp  $27 LargeLiftDown  $28 InitHoriPlatform
$29 InitDropPlatform $2a InitHoriPlatform  $2b PlatLiftUp   $2c PlatLiftDown
$2d Bowser  $2e PowerUpObject  $2f VineObject  $30 FlagpoleFlagObject  $31 StarFlagObject
$32 JumpspringObject  $33 BulletBill_CannonVar  (also: GreenKoopa $00, RedKoopa $03, TallEnemy $09)
```

### Verification of the decode (this is what makes it “confirmed”, not “hand-waved”)

The emulator's own parser state matches the table byte for byte. Resting values of
`EnemyDataOffset`/`EnemyObjectPageLoc`/`EnemyObjectPageSel` (`.cache/sprites41.csv`):

| frames | `EnemyDataOffset` | reported here | spawn in that frame |
|---|---|---|---|
| 6600–6855 | 5 | ofs 5 = `e0 3a` (group) | – (beyond the right boundary) |
| 6856–6931 | 5 → 7 | ofs 5 group **spawns**, page 2 → 3 | 3 Goombas in slots **0,1,2**, page 2, x 178/201/225, y 120 |
| 6932–7053 | 7 → 9 | ofs 7 `a5 a7` → page 3 | `$27` slot 3, page 3, x 172, y 80 |
| 7054–7093 | 9 → 11 | ofs 9 `db 80` → page 4 | `$00` slot 4, page 4, x 208 = `$d0`, y 184 = `$b0+8` ✔ |
| 7094–7140 | 11 → 13 | ofs 11 `3b 82` → page 5 | `$02` slot 1, page 5, x 48 = `$30`, y 184 ✔ |

Four independent spawns match `x = byte0 & $f0`, `y = (byte0&$0f)<<4 (+8)`, `ID = byte1 & $3f` and the
page bookkeeping exactly; the predicted **non**-spawn of the hard-mode object at ofs 3 is also observed
(its ID `$20` never appears in any slot), and the first *stream* spawn in the window is the ofs-5 group
at 6856 — the object that shows up at 6779 is the block-bump power-up, which is not in the stream at all
(§5). Two details are worth keeping for anyone re-deriving this:
`Inc2B` = **+2** bytes per object, and the page control consumes **3** bytes (`ofs 0 → 3`), which is what
makes every object land on an odd offset.

## 5. `Enemy_ID = $2e` — identity, behaviour, verdict

**Identity.** `PowerUpObject .eq $2e {const}` (`.cache/smb.asm:107`); the init table entry
`$2e → PwrUpJmp` (`$c2de, .dd2 $bc60`), and the object is *created* by `SetupPowerUp` (`$bc49:
a9 2e lda #PowerUpObject`) which always writes **slot 5** (`Enemy_ID+5 $001b`, page `Enemy_PageLoc+5
$0073`, x `Enemy_X_Position+5 $008c`, `sta Enemy_SprAttrib+5 ;set background priority bit` at `$bc7d`).
Note it is **not** in the decoded stream at all (§4) — it is a block-bump product, and the `$2e` guard in
`ProcessEnemyData` (§3) is exactly the rule that keeps slot 5 free for it.

**Per-frame trace, frames 6740–6920** (`tools/trace/sprite_trace.py`; slots **0–4 are empty for the whole
table** — slot 0 is *not* the player, it is an ordinary empty enemy slot and only receives a Goomba at
6856; the player object is index 0 of the `SprObject` arrays and is printed separately):

```
frame  player                slot 5 (Enemy_*+5)
       world x   y   X-speed  id    page.x   y    state  attrib
6778     451   148     40     –      –       –     –      –
6779     454   140     40   0x2e  p1.192   135    2    0x20   <- spawn, block-bump power-up
6785     468   151     40   0x2e  p1.192   134    3    0x20   <- X-speed 40 -> 0, SideCollisionTimer := $10
6786     469   155      0   0x2e  p1.192   134    3    0x20
6803     481   176      0   0x2e  p1.192   129    8    0x20   <- stationary at x=192 (!)
6842     532   176     39   0x2e  p1.192   120   17    0x20   <- emergence nearly done (y has fallen 16 px so far)
6843     534   176     40   0x2e  p1.192   119  128    0x00   <- attrib cleared, starts to walk
6856     567   176     40   0x2e  p1.205   122  192    0x00   <- 1 px/frame right
6878     ...   ...    ...   0x2e  p1.195   184  128    0x00   <- running left, x 196/195/195 between 460-464
6888     ...   ...    ...     –      –       –     –      –     <- despawn (fell offscreen)
```

*Rise* = `PowerUpObjHandler` state 2…`$11`, `+1` every 4 frames, `y -= 1` on each state tick (measured
y **135 → 119 = 16 px** between 6779 and 6843). *Walk* = state `$C0`/`$80`, exactly 1 px/frame
(`x 192 → 205` over 13 frames), then reversed and dropped (over 6860–6878 the speed sign flips as it
bounces in the 2-px gap between two solid tiles: x 463/464 right, 460/459 left); erased at frame 6888.
**Closest overlap with Mario is the spawn frame itself:** Mario's left edge is 454.4 on 6779 and the
sprite box is 448…464, so the boxes overlap on 6779–6782 only — and on exactly those frames
`Enemy_State` is 2…3, where `PowerUpObjHandler` skips the whole collision/draw tail (`$bcd2 cmp #$06 /
bcc ExitPUp`, §5). From 6795 on Mario is ≥ 10 px clear of the sprite box.

**The stall, measured in the same trace.** Mario's `X_Speed $0057` is 40 until 6784, is **0 from 6785 to
6803** while his world x creeps 468 → 481 (≈+0.7 px/frame), then re-accelerates 1, 3, 4, 5, … 40 by
6843. `SideCollisionTimer $0785` is **`$10` at 6785** exactly (then the normal every-other-frame decay
`$10 $10 $0f $10 $10 $0d … $00` at 6820 — so it was set once, at 6785). `Player_CollisionBits $0490` is
`$ff` → `$fe` (6785) → `$fd` (6786 on). Nothing else occupies a sprite slot (slot 0 only receives
Goombas at 6856, outside the stall).

**Verdict.**

* (a) *Static obstacle* — **no.** `$2e` is a pickup: the only handler that looks at it is
  `ChkForPUpCollision → HandlePowerUpCollision`, which awards the item and has no push/pushback.
* (b) *Moving obstacle that carries Mario* — **no.** During the whole stall the object is **stationary**
  at page 1 x `$C0` = world **448**, i.e. its box (448…464) is **4–33 px behind** Mario's left edge
  (468.4 on 6785, 481.4 on 6803) and **never vertically overlapping** him: both `Y_Position` values are
  box *bottoms*, so the sprite box is `y-16…y` = 119…135 and Mario's is 135.8…151.8 on 6785 (gap ≈ 1 px)
  growing to 160…176 by 6803 as he falls and the sprite rises (gap ≈ 40 px). It is only at Mario's own x
  on the spawn frame (6779: Mario 454, sprite 448 — which is the block he hit). `PlatformCollisionFlag
  $03a2` is `$00` on every frame 6740–6920, and the sprite never appears in `Player_PlatformCollision`.
* (c) *Something he passes through* — **yes, and the only interaction is a pickup.** The single ROM path
  that reacts to this ID is `PlayerEnemyCollision` (`$d853`) →
  `ChkForPUpCollision $d881: b4 16 ldy Enemy_ID,x / c0 2e cpy #PowerUpObject / d0 03 bne EColl /
  4c 00 d8 jmp HandlePowerUpCollision`. (That routine is also gated on `FrameCounter`'s low bit, on
  `EnemyOffscrBitsMasked == 0`, and on `Enemy_State & $20 == 0`.) It was never collected here:
  `PowerUpType $39` stays 0 and the object survived to fall offscreen on its own.

**Intervention check (decisive).** `tools/trace/stall_counterfactual.py` replays the movie twice — once
as-is, and once with the slot-5 object **deleted every frame** from 6779 on (`Enemy_Flag+5 $0014 := 0`) —
and diffs the player state frame by frame. Over 6770–6900 (231 frames) the **largest player-x deviation
is 0.0000 px (0 subpixels)**: the `X_Speed` 40→0 at 6785, the `SideCollisionTimer` value, the collision
bits and the x creep are bit-identical with the sprite removed. The stall therefore provably does not
depend on this sprite at all (it is not merely "unlikely to be related"). The same run prints the
`Block_Buffer_1 $0500` grid at frame 6785 with the ROM's own solidity test (`CheckForSolidMTiles $df8f`,
`SolidMTileUpperExt $df8b`); that grid was checked too: at 6785 (`ScreenLeft_X_Pos` 357, player x 469)
the floor cells are `$54` in rows 11–12 (y 176…207 — exactly where Mario's feet come to rest at 6803,
y=176) and `$52` (class 1, i.e. **not** solid) in every other cell of the live columns, with a single
prefetched solid `$23` at buffer-2 row 7 col 28. So the RAM block snapshot does not contain a solid tile
at Mario's right edge on 6785 either — a second confirmation of note 56's retraction: the buffer is a
prefetch window, not the authority on what the player is touching. The authority is the ROM stream decode
(§4/§6), which is why §5 can only *exclude* the sprite, not *name* the blocker.

**Consequence for the 4-2 timing question.** The stall cannot be *caused* by, or *ride on*, this sprite.
Whatever drives the 19-frame `X_Speed = 0` window at 6785–6803 (with the x creep and the
`SideCollisionTimer` set at 6785) is a player-side mechanism — the candidates are the block-bump
reaction, the screen-boundary clamp (`$b01a/$b021` write `Player_X_Position`/`Player_PageLoc`) or a
wall push-back (`$b833`) — not a sprite. That is worker #1/#3 territory; this note only removes the
sprite from the suspect list and gives the exact frames and values to test.

## 6. Platform / lift verdict for area 0x41 — rommap.py is **refuted** (and its check is vacuous)

**The stream contains 7 lift-class objects** (IDs in the `$24…$2c` platform family):

| ofs | bytes | ID | name | page | world x | reachable in the TAS window? |
|---|---|---|---|---|---|---|
| 7 | `a5 a7` | `$27` | LargeLiftDown | 3 | `$3a0` = 928 | **yes — spawns at frame 6932** (slot 3, x 172, y 80 → 96 by 7043) |
| 20 | `25 a7` | `$27` | LargeLiftDown | 7 | 1824 | no |
| 22 | `2c 27` | `$27` | LargeLiftDown | 7 | 1824 | no |
| 24 | `b2 26` | `$26` | LargeLiftUp | 7 | 1968 | no |
| 26 | `b9 26` | `$26` | LargeLiftUp | 7 | 1968 | no |
| 32 | `b5 27` | `$27` | LargeLiftDown | 9 | 2480 | no |
| 34 | `bc 27` | `$27` | LargeLiftDown | 9 | 2480 | no |

So the claim "area 0x41 has zero `kind >= 0x10` objects" is **true but vacuous** — the check cannot return
anything else — and as evidence for "this area has no platforms/lifts" it is **wrong**:

* `tools/route/rommap.py` decodes the **area/terrain** stream (`AreaData = 0xacd8` via
  `bounds_level.decode_area`), never the **enemy/sprite** stream — lifts in SMB are sprites, so a
  terrain-only scan cannot see them.
* Its `kind` values come from `tools/bounds_level.py:143 kind_id()`, which returns only `0…6`
  (`0`=small object, `1`=large object/pipe, `2`=row-12 object, `3`=row-15 object, `4`=row-13 object,
  `5`=page control, `6`=row-14 area attributes). `kind >= 0x10` is **unsatisfiable**, so
  `python tools/route/rommap.py --ptr 0x41` printing
  `special objects (kind >= 0x10, i.e. anything that is not plain terrain): 0` is vacuous — it is not
  evidence of anything. Re-run: `ptr=0x41 area_data_addr=0xacd8 area_type=2 objects=79
  enemy_data=0xa105`.

**But** none of the 7 lifts is anywhere near the stall: within frames 6740–6920 the only lift-class
sprite present is the ofs-7 `$27`, which spawns at frame 6932 at world x ≈ 940 — **~180 px ahead** of
Mario (757 at that frame) and 147 frames *after* the stall begins (129 after it ends). For the stall
itself the sprite slot table is: slots **0–4 empty** (slot 0 gets a Goomba at 6856, one after the last
frame of the stall), slot 5 = the power-up. The player object is index 0 of the `SprObject` arrays, i.e.
one byte *below* `Enemy_*`, not a sprite slot.

## 7. Reproduce

```bash
# spawn/despawn log for the whole 4-2 underground (pure RAM reads, cynes)
PYTHONUTF8=1 python tools/trace/sprite_trace.py --f0 6600 --f1 7150 --spawns
# per-frame slot table + player, CSV
PYTHONUTF8=1 python tools/trace/sprite_trace.py --f0 6600 --f1 7140 --csv .cache/sprites41.csv
# byte-exact decode of the enemy stream that §4 is transcribed from (hex + one row per object)
PYTHONUTF8=1 python tools/trace/enemydata.py --addr 0xa105 --world 3
# does the stall depend on the sprite? (replays twice, deletes the slot-5 object from 6779 on)
PYTHONUTF8=1 python tools/trace/stall_counterfactual.py
```

The CSV in `notes/data/` was produced by
`python tools/trace/sprite_trace.py --f0 6740 --f1 6920 --csv notes/data/sprite42_6740_6920.csv`;
`sprite42_6740_6920.md` beside it is the same 181 frames rendered as a markdown table (the CSV has every
column, the `.md` a readable subset).

Column notes for `tools/trace/sprite_trace.py`: positions are `page<<16 | x<<8 | subpixel` decimals, so
`114688` = page 1, x `$C0`, subpixel 0 = world 448.000; speeds are signed 16ths of a pixel/frame
(`40` = 2.5 px/frame). Enemy slot `s` reads `Enemy_* + s` for every byte-per-slot array (that is the
`SprObject_* + 1 + s` aliasing in `smb.asm`) and `SprObject_*MoveForce + s` for the two accumulators
(`Enemy_X_MoveForce $0401+s`, `Enemy_Y_MoveForce $0434+s` — stride **1**, the aliases are also one below
the `SprObject` ones). The player row uses the `SprObject` bases themselves (`Player_X_Position $86`,
`Player_PageLoc $6d`, `Player_Y_Position $ce`, `Player_Y_Speed $9f`, `Player_X_MoveForce $0400`); its
`y` column excludes `Player_Y_HighPos $b5` (12-bit coordinate). The six `Enemy_*` bases form the
`ProcELoop $af03` slot range `x = 0…5`, so `Enemy_* + 0` is a real, initially empty slot.

## 8. Open / not done

* Why the stall happens (`X_Speed = 0` at 6785, `$0785 := $10`, x creep of +0.7 px/frame) — sprite
  ruled out, player-side mechanism not identified. Candidates listed in §5.
* The `Row14` area-pointer objects (`$42`, `$25`) are applied but never exercised in this window; the
  `$2f` objects (`VineObject`) that spawn at 7039 are block-bump products like the power-up, not stream
  objects.
* `E_UndergroundArea3` (`0xa133…`) is never parsed in this window; if the TAS's pipe at ~7171 goes
  there, it needs its own decode.
