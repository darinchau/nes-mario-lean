# 73 — 4-2 obstruction: what is actually at the 58-frame slow section

Status: **evidence-backed**; the "forced or avoidable" verdict is still open and is the vertical-model
question (`notes/76`, worker `l3-jump`). Tools: `tools/route/obs42.py`, `tools/trace/bufwatch.py`,
`tools/trace/stall42.py` (all replay the TAS movie and dump the RAM/ROM state around the section).

## 1. It is a tile collision, not a sprite

`PlatformCollisionFlag` (the per-slot flag at `$03a2..$03a7` that `MovePlayerHorizontally $bf0f` tests before
calling `PlatformCollision`) is **zero for every frame in 6740..6900**. `ImpedePlayerMove $df4b` — the
routine that zeroes `X_Speed`, reloads `SideCollisionTimer $0785 := $10` and adds `$01` to
`Player_X_Position $0086` — therefore runs from its **tile** entry point, `ProcLoopCommand $dd28` →
`jmp $dd41` (which also sets `Player_MovingDir $0045 := 0`). A sprite does exist nearby
(`Enemy_ID = $2e`, absolute `x = 448`, `y = 134`, ID decoded in `notes/74-sprite-2e.md`) but it is not what
stops Mario.

The strict stall (all three symptoms at once: `$0785 = $10`, `X_Speed = 0`, `x` creeping `+1 px/frame`) is
**15 frames, 6786..6803**, not 58. The remaining frames of the 58-frame slow section are the climb and the
traverse that follow it.

## 2. The terrain: a brick pillar with a 3-tile band above it

The block buffers *are* the collision data (`Block_Buffer_1 $0500` even pages, `Block_Buffer_2 $05d0` odd
pages, 13 rows × 16 columns, `GetBlockBufferAddr $9be1`, table `$9bdd = [00,d0,05]`). Reading them together
with the renderer state (`AreaParserTaskNum $071f`, `CurrentPageLoc $0725`, `CurrentColumnPos $0726`,
`TerrainControl $0727`, `BackgroundScenery $0742`) gives, for the column at page 2 / col 14 (frame 6835,
player `x = 520`):

```
row  r00 r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12
kind 52  52  52  52  00  00  00  52  52  52  52  54  54
absY 32  48  64  80  96  112 128 144 160 176 192 208 224   (absY = 32 + 16*row)
```

So the column is solid at `y 32..95` (`$52` = brick family) and `y 144..207`, **empty at `y 96..143`**
(three tiles), with floor tiles `$54` at `y 208..239`. `r00` is the ceiling row. The same pattern holds for
each of cols 0..13 of that page, i.e. a **brick pillar whose top is `y = 144`, with a one-lane tunnel
(`y 96..143`) above it**, running for at least 14 tiles in x. Page 3 (frame 6862, col 2) is open except two
isolated `$c0` cells at `r03`/`r07`.

Consequences to carry into the proof:

* Mario running on the floor (`y_pos = 192`, feet 208) meets the pillar's left **face** at `x = 512`
  (page 2 col 0) and cannot pass at floor height; he must be inside `y 96..143` while crossing
  `x 512..735`.
* That is a *vertical* condition, so the cost of this obstruction is decided by the jump model, not by the
  horizontal cap. That is precisely the lemma `notes/76` must supply (`clear_needs`: to occupy
  `Y_Pos ∈ [96,143]` across `x ∈ [512,735]`, a trajectory must leave the ground with enough speed and at a
  small enough x).

## 3. `TerrainControl` changes mid-section, and it is cosmetic

`TerrainControl $0727` goes `0b → 02` at frame 6839 (`x = 524`). `TerrainControl` selects the tile
*renderer* row (`BackgroundScenery`-style), not the object kind, so collision (`BlockBufferCollision`,
which reads the buffer bytes above) is unaffected. Do not treat it as a geometry change.

## 4. Correction to `notes/71`: the buffer was right, the page mapping was wrong

`notes/71` now carries a banner saying the buffer reading was a "prefetch artifact" and that the ROM stream
shows nothing at `x 480..511`. That banner is **wrong on both counts** and is superseded by this note:

* The block buffer is not a prefetch window — it is the buffer `BlockBufferCollision` reads. What varies is
  *which page* the parser is writing: at frames 6785..6839 `CurrentPageLoc = 2` while the player is still at
  `x = 468..524` (page 1). Buffer column `c` of page `p` is absolute `x = 256*p + 16*c`.
* `tools/route/rommap.py` finding "no solid object at `x 480..511`" is therefore a **decoder** problem, not
  terrain evidence. The ROM object stream for area `0x41` has not been decoded correctly yet (open item;
  `notes/74-sprite-2e.md` shows the same decoder family producing checkpoint records and lift IDs for the
  enemy stream, so the area-object decoder deserves the same suspicion).

## 5. What is still open

1. **Forced or avoidable.** The tile data says "enter the tunnel at `y 96..143`", not "spend 58 frames".
   Whether the TAS's climb is optimal needs (a) the jump envelope (`notes/76`) and (b) a search that does
   not inherit the TAS tail (the earlier probes, `notes/71` §search, all inherited it).
2. **ROM object decode of area `0x41`** must be redone with the correct column/page semantics
   (`CurrentColumnPos` increments per object, `TerrainControl` selects a renderer, `$0e`/`$0f` rows are
   control records) before any "no solid object at x" claim is usable.
3. The 45-frame estimate for "removing the stall" (`notes/71`) is an *upper* bound on the recoverable time:
   the minimum cost of crossing this obstruction is at least the time to get into the band plus the traverse,
   and the traverse alone is `14 tiles / 40 px-per-frame ≈ 5.6 frames` of pure run at cap speed.
