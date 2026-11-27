# Note 103 — A4: the terrain read is validated; the buffer is not a floor oracle

Status: two scripts landed (`notes/scratch/buffer_scan.py`, `notes/scratch/world_floor.py`).
One positive result, one negative result, and the parser port is back on the critical path.

## Positive: the foot probe addressing is right (53/53)

`buffer_scan.py` replays the TAS over the axe room and evaluates the probe exactly as
`BlockBufferCollision` (`$e3f0`) does — col byte `((x+adder)>>4) + 16*((page+carry)&1)`, buffer
`$0500`/`$05d0` by bit 4 of the col byte, row byte `((y+$20)&$f0)-$20`, adders `$03`/`$0c` and
`$20`/`$20`:

```
grounded frames 53: solid 53, axe 0, empty 0
```

Every grounded frame of the run stands on a non-empty metatile. Previous rounds reported 50/53
(fitted adder `$0f`/`$24`) and 1/53 uncovered (attested floor table); with the live buffer the read
is exact. This is the `hcheck` pattern applied to terrain, and it fixes `Dp.footOf`'s row/col
derivation as the ROM's, not an approximation.

Side correction: `x24` is **1/256 px**, so the axe room is `1230096 - 1062912 = 167184` subpixels
≈ **653 px ≈ 40 world columns ≈ 2.5 screens** (pages 16-18). Note 102's "11k px" was a units slip;
40 columns is why a floor table is a small object.

## Negative: the buffer cannot be stitched into a world floor by page parity

`world_floor.py` tried the obvious mapping — buffer 1 (`$0500`) = the even page's 16 columns,
buffer 2 (`$05d0`) = the odd page's — and stitched across the run. It yields **1958 conflicts**,
the first at frame 17693:

```
((256, 11), 98, 0, 17693)     # world cell (256,11) was $62, then reads 0
```

The buffer is *cleared and rewritten* as the screen scrolls, so a cell's world column is not a
function of (buffer, col, page) — the same address means different world columns at different
frames. The naive stitch also reports the topmost non-empty row as row 0, which is the same
symptom.

Consequences:

1. **F cannot be harvested from buffer dumps alone** without a scroll-aware mapping
   (`ScreenRight_X_Pos` / `ScreenLeft_X_Pos`, which cycle 255 → 53 → 178 → 72 → 222 → 235 in the
   dumps, i.e. they are page-relative screen edges, not world coordinates).
2. Fitting such a mapping from the TAS is the same circularity as the attested floor — the mapping
   would be chosen to make the TAS's standable cells line up. So the floor has to come from the
   room data.
3. Therefore **A4 = the parser port** after all, as note 102 said. The buffer dumps remain useful
   as the *validation oracle* for the parser: cell for cell, at frames where the mapping is known
   from `AreaParser`'s own bookkeeping.

## Room geometry seen in the dumps (for the parser's test cases)

From the frame dumps at 17595-17860, the axe room's tiles are:

| row | content |
|---|---|
| 8 | `$89` over long stretches, `$62` in two bands of 3, `0` in a 10-wide gap |
| 9 | `$12`/`$13` (pipe top halves) at cols 3/4 and 10/11 of each screen, else `0` or `$62` |
| 10 | `$14`/`$15` (pipe body) at the same columns, else `0` or `$62` |
| 11-12 | `$62` (terrain) except under the pipes, where `$14`/`$15` |

So the room is a repeating pipe pattern with terrain at rows 11-12 and a row-8 surface in places —
i.e. multiple walking levels, which is why the TAS is grounded on 53 of 279 frames and airborne on
the rest. The parser port has to reproduce exactly this table.
