# 57 — The 4-2 obstruction: a real terrain band, a wall clip, and why the 58-frame stall is forced

Supersedes the *terrain* section of `notes/55-l3-4-2-frame-budget.md` ("What the stall actually is")
and §5 of `notes/56-l3-4-2-proof-scope.md`. Those two ran the same evidence to opposite conclusions:
`notes/55` read a solid column out of the RAM block buffer and `notes/56` (§5) then declared the
buffer unusable and blamed a sprite. Both are wrong about the terrain, and `notes/56` §5 also
withdrew a **correct** fact (the free window above the blocker). The measurement below replaces both.

Reproduce with `python tools/route/recheck57.py` (asserts every number in this note) and
`python tools/route/obs42.py --lo 6560 --hi 6960 --grid 6790,6804,6860,6955`.

## 1. Answer in one paragraph

The obstruction is a **tile**: the block-buffer metatile `$52` (`TerrainMetatiles` index 2, area
type 2 = underground) written into rows `r07..r12` of the buffers for the columns `x 480..767`. It is
not a sprite (`PlatformCollisionFlag` `$03a2+s` is zero on every frame 6566–6932; the only nearby
sprite is the power-up emitted by the bumped brick, 17+ px away) and not a platform carry (same
evidence, plus zero objects with `kind >= 0x10` reachable there). The band is not in the area's
*object* stream at all — it is the **terrain template** `TerrainRenderBits[TerrainControl]`
(`TerrainControl $0727 = $0b` for `x 464..767`), which is why `decode_area` reports nothing at
`x 480..511` and why the "0 objects with `kind >= 0x10`" line in `notes/55`/`notes/56` never
explained it. The RAM buffer *is* the collision grid (the ROM's own `BlockBufferCollision` indexes
exactly the bytes the area parser writes), so the buffer reading was right and the *interpretation*
of it was wrong: with `Y_Position = 176` the feet probe is short-circuited (`$04 == 0`) and the only
probe that could stop the player (`sideC`, `X_Adder $0d` = `x+13`) is reachable only while his box
does **not** yet overlap a solid column. The TAS is therefore stopped once at the face (frame 6785),
pushed 1 px/frame until his box is 2 px inside the rock (6786–6803), and then **runs 287 px through
solid terrain at `v = 40`** (6785 → 6935, `x 468 → 764`) because SMB1's side probes have an
anti-stuck branch. The stall is a *wall clip*, and every attempt to jump over the band instead is
slower (893-run sweep, best case 17 frames behind at `x >= 600`), so the ~45 frames of lost
cap-speed travel are not recoverable on this leg.

## 2. What is where: the band, measured (ROM arithmetic + emulator)

`BlockBufferCollision` (`$e3f0`) cell for a probe, with `x = Player_X_Position $0086`,
`pg = Player_PageLoc $006d`, `y = Player_Y_Position $00ce` and per-probe adders
(`BlockBufferAdderData $e3f1` → index `eb`): `col = ((x + X_Adder[eb+k]) & $ff) >> 4`,
`buffer = $0500 if ((pg + carry) & 1) == 0 else $05d0`, `row = ((y + Y_Adder[eb+k]) & $f0) - $20`,
cell `= buffer + row + col`. `RendBBuf $94d3` writes `MetatileBuffer $06a1, x` to that same address
for `x = 0..12` (row 0 first, stride `$10`), so **buffer row `r` ⇔ absolute screen `y = 32 + 16·r`**
and the buffer is the grid the player is tested against.

Buffer contents at frame 6860 (`Player_PageLoc = 2`, `$0500`, `TerrainControl = $02`, but the page-2
columns were rendered while `TerrainControl` was still `$0b`):

```
r00..r03  $52 $52 $52 $52 $52 $52 $52 $52 $52 $52 $52 $52 $52 $52 $52 $52    y  32.. 95
r04..r06  $00 ...                                                             y  96..143
r07..r10  $52 $52 $52 $52 $52 $52 $52 $52 $52 $52 $52 $52 $52 $52 $52 $52    y 144..207
r11..r12  $54 ...                                                             y 208..239
```

* Rows `r07..r10` are the **rock over the raised floor**; rows `r11..r12` are the normal ground
  (`$54`, the `AreaType = 2` override at `$9464`), so the walkable surface of the band is `y = 144`
  and the player at `y = 176` is *inside* it.
* The band covers `x 480..767`: page-1 columns 14,15 (`480..511`) and all of page 2 (`512..767`).
  Page-1 column 13 (`464..479`) is empty at rows 7..10, which is why the stop happens at
  `x = 468` and not earlier. Right edge check: `Player_CollisionBits` is `$fd` on every frame
  6786–6935 and returns to `$ff` at `x = 767` — exactly when the `sideA` probe (`x+2`) crosses into
  page 3 column 0, whose rows 7..10 are empty. The old note's "column pair at `x 480..511`" was the
  buffer's *page-local* column pair, not the band's extent; `notes/56` §5's "withdrawn" verdict was
  therefore right about the width and wrong about everything else.
* Free window above: rows `r04..r06` = `y 96..143` (**this part of `notes/55` was correct and
  `notes/56` §5 wrongly retracted it**). A crossing needs `sideC`'s cell `y+8` inside rows 4..6 and
  the head probe's `y+4` likewise, i.e. `Y_Position ∈ [92, 135]` at the frame `x+13` crosses 480.
* Why `row-14` alters matter: `Row14_AlterAreaAttributes` (`$96c5`) sets
  `TerrainControl $0727 := b1 & $0f` (when `b1 & $40 == 0`), and `TerrainRenderBits[$0727]`
  (`$93dc`, 16 entries, `value = byte0 + 256·byte1`, row `r` filled iff bit `r` set) is
  `$0b → 0x1f8f` = rows `{0,1,2,3} ∪ {7,8,9,10,11,12}` and `$02 → 0x1801` = rows `{0,11,12}`.
  Measured transitions (renderer position when it happened, `tools/route/obs42.py`):
  `$0f→$01` f=6550, `$01→$02` f=6552, `$02→$04` f=6560, **`$04→$0b` f=6684 (renderer page 1 col 13,
  x 464 — the alter object at `x = 464`)**, **`$0b→$02` f=6839 (renderer page 2 col 15 → next column
  is page 3 col 0 = x 768)**, `$02→$00` f=6900, `$00→$01` f=6938, `$01→$02` f=6964.
  The alter at `x = 464` therefore takes effect from column `480`, one column after its own address.

## 3. Why the player runs through it (the anti-stuck rule), frame by frame

`PlayerCtrlRoutine` calls `PlayerBGCollision $dc64` once per frame (`$b15a`; note that
`MovePlayerHorizontally $bf09` itself only adds `X_Speed` to the position — it does no collision, so
the "horizontal move routine does the tile then the platform check" premise in the brief does not
match this disassembly). `PlayerBGCollision` runs head → feet (`feetL`/`feetR`) → the three side
probes (`sideA`/`sideB` at `x+2`, `sideC` at `x+13`), and each path ends in `ImpedePlayerMove $df4b`:

| `$00` | probe that set it | `X_Speed` | what `ImpedePlayerMove` does |
|---|---|---|---|
| 1 | `sideC` (`x+13`) | `< 0` | clear bit 0 only (`CollisionBits → $fe`) |
| 1 | `sideC` (`x+13`) | `>= 0` | `X_Position -= 1`, `X_Speed := 0`, `SideCollisionTimer := $10`, `→ $fe` |
| 2 | `sideA`/`sideB` (`x+2`) | `>= 1` | clear bit 1 only (`→ $fd`) |
| 2 | `sideA`/`sideB` (`x+2`) | `< 1` | `X_Position += 1`, `X_Speed := 0`, `SideCollisionTimer := $10`, `→ $fd` |

(`$00 = 2` is also used by the *feet* path when it decides "inside a tile": `ChkFootMTile $dd2b`
returns at once if the probe offset `$04 = (y+$20) & $0f` is 0, else for any non-zero, non-climbable,
non-invisible metatile with `$04 >= 5` it does `lda Player_MovingDir; sta $00; jmp ImpedePlayerMove`
— i.e. it depenetrates in the direction the player faces.)

Traced (`obs42.py`, `tools/trace/bufwatch.py`):

| frame | x | screen y | v | `CollisionBits` | `SideCollisionTimer` | what |
|---|---|---|---|---|---|---|
| 6779 | 454 | 140 | 40 | `$ff` | 0 | apex of the jump that started at 6771 |
| 6785 | 468 | 151 | 40 → 0 | `$fe` | `$10` | `feetL/R` hit `$52` at rows 9/10 with `$04 >= 5`, `MovingDir = 1` ⇒ push **−1** |
| 6786–6803 | 469 → 481 | 172…176 | 0 | `$fd` (flips `$fe` on the frames facing right) | `$10` reloaded | pad LEFT ⇒ `MovingDir = 2` ⇒ push **+1**/frame; the two `A`-only micro-jumps at 6793/6797 keep him airborne so the feet path keeps firing |
| 6792 | 472 | 176 | 0 | `$fe` | `$10` | first landing |
| 6804 | 481 | 176 | 1 | `$fd` | 15 | pad `$03` (LEFT+RIGHT) ⇒ `MovingDir = 1`; feet probe now `$04 = 0` ⇒ inert, `sideA` takes over with `X_Speed >= 1` ⇒ **no impediment** |
| 6820 → 6843 | 491 → 534 | 176 | 17 → 40 | `$fd` | 0 | free acceleration |
| 6870 | 602 | 176 | 40 | `$fd` | 0 | still inside the band, `v` at cap |
| 6935 → 6936 | 764 → 767 | 176 | 40 | `$fd` → `$ff` | 0 | box leaves the band |

So: the *stop* is `sideC`/`feet`, the *creep* is the feet-path depenetration (+1 px/frame, only while
airborne with `$04 >= 5`), and the *escape* is `sideA`'s anti-stuck branch (`X_Speed >= 1` ⇒ clear a
bit and carry on), which is what lets him traverse the remaining 287 px of rock unobstructed. Pressing
LEFT during the creep is what makes the depenetration push him *forward*; it is the right input.

## 4. Is the stall forced? Yes, on this route — and the alternatives are measured

Two ways past the face: clip through it (what the TAS does) or cross the `y 96..143` window above it.

* **(A) the TAS's clip**: 58 frames from 6785 (`x 468.4`) to 6843 (`x 532.1`, `v = 39→40`), carrying
  him 63.7 px. Cap-speed travel over the same 58 frames would be 362.5 px, so the stall costs
  `(362.5 − 63.7) / 6.25 ≈ 48` frames of cap-speed travel (the note's "45" is the conservative
  figure and stays).
* **(B) jump over**: `python tools/route/jump42.py --mode jump --start 6740 --end 6786 --k 6 24`
  = **893 fresh-jump mutations** (A held for `k` frames from frame `t`), objective "cross `x >= 480`
  with on-screen `y <= 135`". 42 runs achieve the crossing (so the window is genuinely crossable),
  but **all of them are slower on the leg**: the best, `jump @6767 k=24`, reaches `x >= 600` at
  **f=6887** against the TAS's **f=6870**, and the rest are later. Route (B) additionally ends up
  running on top of the band (`y = 112`) until the band ends at `x = 767`, where it must drop 64 px
  (≈15 frames) that route (A) does not pay.
* **(C) suppress the micro-jumps**: `--mode nojump --start 6786 --end 6804 --k 1 2` = 38 runs;
  none reaches `x >= 600` earlier than the TAS (the best is the no-op), and clearing `A` on
  6793/6797 breaks the run outright in most cases.
* **(D) commit-metric re-runs with the corrected model** (the searches the brief asked for):
  `sweep42.py --start 6760 --end 6900 --pads 16` = **2256** single-frame mutations on the true
  objective (first frame with `WorldNumber == 7`): 4 committed, **0 beat 7723**. And
  `shift42.py --mode jump --start 6740 --end 6790 --k 1 8` = 408 runs, 1 committed (the no-op),
  **0 beat the TAS**; `shift42.py --mode nojump --start 6780 --end 6806 --k 1 4` = 108 runs, 4
  committed, all at `+0`. The commit frame is dominated by the later pipe entry, so these cannot
  *detect* a 17-frame gain in the middle of the leg — they are reported because they were run on the
  corrected model, not because they decide the question. (B)/(C) decide it, on a leg-local metric.
* Earlier search families on this window (`notes/55`): `shift42 --mode holdA` over 6770–6774 (25
  runs, 1 committed = the no-op) and the reach-metric sweep (false positive from `Y_HighPos`
  wrapping). None of them can re-time the position-sensitive suffix, which is why they are
  *uninformative*, not *supportive* — but (B) and (C) are now measured, not merely untried.

**Verdict: the 58-frame stall is forced on this route.** The obstruction is static terrain, so no
carry/sprite can move the player while `|v| = 40` (the `advance <= 640` per-frame cap used by the
Lean bound survives unchanged), and the only structural alternative is 17+ frames worse at `x = 600`
before paying an extra 64-px drop. Consequence for the bound: the pure distance bound for the
underground is `≥ 525` frames; adding the 45-frame stall floor (frames that cannot run at cap speed
because the face must be crossed) gives **`≥ 570` frames** against the TAS's 588, i.e. 18 frames of
remaining slack instead of 63, and 52 frames on the whole controlled leg (570 + 442 = 1012 vs 1064)
instead of 97. `notes/55`'s "63 loose" and "97 structural" numbers are superseded by those two.

Caveat, stated plainly: this is 931 structured probes and a direct ROM reading, not a proof. A route
that re-derives the *whole* suffix could in principle beat both (A) and (B); what is now excluded is
the specific hope that a better jump timing alone recovers the 45 frames.

## 5. Incidental facts worth keeping

* The brick at `x = 448` row 7 is bumped at frames 6775–6777 (head probe) and the buffer cell becomes
  `$c4` (bumped/used metatile); the object that pops out is sprite slot 5, `Enemy_ID = $2e`
  (= power-up family), rising `x 448 → 463`, `y 133 → 129`. It is a *reward*, not an obstacle — it is
  what `notes/56` §5 mistook for the blocker.
* A second `PlatformCollisionFlag` episode exists later on the leg: slot 3 `= $ff` from frame 6933
  (`x >= 752`) onwards — the TAS is riding a lift through the tail of the underground. It is outside
  the stall window (6566–6932 has PCF ≡ 0) and does not affect the stall analysis, but it *is* the
  only platform interaction on this leg, and it explains the `$5b/$5d/$5f` cells that appear in the
  buffer for page 4.
* `rommap.py`'s docstring claim that "geometry used as a proof premise must come from the decoded
  object stream" is too strong: the object stream cannot see the terrain template. `decode_area`
  is correct but incomplete — it needs the `TerrainControl`/`TerrainRenderBits` layer to describe
  terrain (see `--terrain`).
