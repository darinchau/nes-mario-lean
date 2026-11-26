# 88 — From the room-start page to a scrolling block-buffer column

**Question.** Can we predict both where the parser will write and what it draws, without reading the answer from an end-of-frame terrain dump?

**Cursor.** `NesMario/Bounds/Column.lean` models the three bytes `(CurrentPageLoc, CurrentColumnPos, BlockBufferColumnPos)`. At `$8ff3..$9021`, the room loader chooses `HalfwayPage` or `EntrancePage` according to `AltEntranceControl`. The drawing buffer bank is selected by the **right-edge** page returned by `GetScreenPosition`, not simply the starting page: adding 255 to a nonzero left X carries into the page. The starting column itself is not written by this slice. At `$92db..$92f6`, advancing from column 15 wraps to column 0 of the next page, while the buffer column wraps independently at 32. The model retains byte overflow, including page 255 → 0.

`ColumnCursor.load_aligned` proves that for left X and starting column both zero, the buffer column is `(16 * page + col) % 32` and `col < 16`. `advance_aligned` proves that relation is preserved by every modeled increment. These are theorems about the transcription, not an assumption that every possible machine state starts aligned.

**Contents.** `NesMario/Bounds/Scenery.lean` evaluates background, foreground and terrain writes in order from eight header/state bytes and embedded cartridge tables. For the stated header domain, `render_isSome` proves the combined pass is defined. Background writes fall below the block-buffer storage threshold; terrain writes pass it. *Stored* is not synonymous with *obstructs Mario*: collision still depends on the probe and metatile classification in `NesMario/Bounds/Blocks.lean`.

**Replay test.** Compare the predicted cursor across routine entry/exit, scenery against `$06a1..$06ad` immediately **before** `ProcessAreaData` at `$94d3`, and the block-buffer column at `$9503` against `mergeValue` of the **post-object** metatile buffer. The two content checks deliberately use different inputs.

```
python tools/blocks_gate.py romcheck
lake build
lake exe scenerygate super-mario.nes .cache/pads.bin
```

HappyLee movie, 17,868 frames: 18 room-start cursor checks, 2,044 increment checks, 2,044 scenery comparisons, 2,044 merge comparisons. Zero mismatches or out-of-domain headers. Ten cartridge table checks passed, including the 262-byte scenery array and eight bitmasks parsed directly from the Lean source.

**Still open.** The work closes the scenery, cursor, and final merge slices, **not** the whole column producer. `Bounds/Parser.lean` takes the result of `ProcessAreaData` as input; the object routines that overwrite rows between the two check sites have not been modeled end to end. A useful next comparison is predicted vs actual *post-object* `$06a1..$06ad` at `$94d6`, starting with one ordinary object type. There is no change here to the speedrun time or its lower bound.
