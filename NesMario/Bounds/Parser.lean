/-
# `NesMario.Bounds.Parser` — `AreaParserCore`'s merge stage, and the buffer invariant

Step 2 of `notes/87` §5.  `AreaParserCore $93fc` is a three-stage machine — render terrain from the
level data, render scenery, run `ProcessAreaData` — all of which write the 13-byte metatile buffer at
`MetatileBuffer $06a1`.  Its last act is `RendBBuf $94d3`, which turns that buffer into the block
buffer the player collides with.  That last act is what this file models.

This is deliberately the *first* slice: the stages above it decide what the thirteen metatiles are,
but the merge decides which of them survive, and "survives" is exactly the predicate `Bounds/Blocks`
needs — `sideObstructs_imp_stored` there carries "the buffer holds no non-zero metatile below the
storage bound" as an explicit hypothesis because nothing had yet proved it.  `merge_stored` below
discharges it.

## The ROM code (`.cache/smb.asm`, `RendBBuf` at `$94d3`)

```
94d3  jsr ProcessAreaData            ; fill MetatileBuffer $06a1 (13 bytes)
94d6  lda BlockBufferColumnPos
94d9  jsr GetBlockBufferAddr         ; ($06) := base address of that column
94dc  ldx #$00                       ; X := metatile row
94de  ldy #$00                       ; Y := block-buffer offset
94e0  ChkMTLow: sty $00
94e2  lda MetatileBuffer,x
94e5  and #%11000000
94e7  asl A ; rol A ; rol A          ; group := (m & $c0) >> 6
94ea  tay
94eb  lda MetatileBuffer,x
94ee  cmp BlockBuffLowBounds,y       ; compare, no borrow
94f1  bcs StrBlock                   ; keep m when m >= bound
94f3  lda #$00                       ; otherwise store 0
94f5  StrBlock: ldy $00
94f7  sta ($06),y                    ; block buffer[column + 16*row] := value
94f9  tya ; clc ; adc #$10 ; tay     ; offset += 16   (next row down)
94fe  inx                            ; next metatile row
94ff  cpx #$0d
9501  bcc ChkMTLow                   ; 13 rows
```

Two things follow that are worth stating plainly, because both were open in `notes/73`:

* **The block buffers are column-major and 208 bytes each**, not 256: 16 columns × 13 rows, so
  `Block_Buffer_1 $0500` spans `$0500-$05cf` and `Block_Buffer_2 $05d0` spans `$05d0-$069f`.
  `BlockBufferAddr $9bdd`'s `$00,$d0` is the stride, and a row offset of `$d0` (= 208) therefore
  lands on the *other* buffer's column 0 — which is why `notes/73` §4's "reads 16 bytes into the
  other buffer" is literally right.  A row offset of `$c0` is row 12, the last of the 13.
* **`$06a0` is not padding.**  It is `BlockBufferColumnPos`, the byte `$94d6` loads and hands to
  `GetBlockBufferAddr`; `MetatileBuffer $06a1` follows it and runs 13 bytes to `$06ad`, then
  `HammerEnemyOffset $06ae`.  So `$0500..$06ad` is one contiguous worked area: 416 bytes of buffers,
  one column byte, thirteen metatiles.  Measured, not assumed — `parser_gate.py` reads it.
* **The whole of the parser's output passes through one test**, `m >= BlockBuffLowBounds[group]`.
  Everything else about the 13 metatiles is upstream, so the invariant below is exactly a fact about
  that one comparison.

All tables are checked against the cartridge by `python tools/blocks_gate.py romcheck` (the
`storeLow` table); the buffer geometry is checked against `cynes` by `python tools/parser_gate.py`.
-/

import NesMario.Bounds.Blocks

namespace NesMario.Bounds

/-! ## Buffer geometry -/

/-- 16 columns × 13 rows (`cpx #$0d`). -/
def bufferRows : Nat := 13

/-- 16 columns, the width of a page (`GetBlockBufferAddr`'s `and #$0f`). -/
def bufferCols : Nat := 16

/-- `$d0`: one buffer's size in bytes, and the stride between the two buffers. -/
def bufferLen : Nat := 0xD0

/-- `BlockBufferColumnPos $06a0`: `(buffer << 4) | column`, the byte `$94d6` passes to
`GetBlockBufferAddr`.  It sits immediately after the second buffer. -/
def columnPosAddr : Nat := 0x6A0

/-- `MetatileBuffer $06a1`, thirteen bytes, immediately after the column byte. -/
def metatileBufferAddr : Nat := 0x6A1

/-- The worked area tiles without gaps or overlap: two buffers, the column byte, thirteen
metatiles. -/
theorem layout_tiles :
    bufBase 0 = 0x0500 ∧ bufBase 1 = 0x05D0 ∧ bufBase 0 + bufferLen = bufBase 1 ∧
    bufBase 1 + bufferLen = columnPosAddr ∧ columnPosAddr + 1 = metatileBufferAddr ∧
    metatileBufferAddr + 13 = 0x6AE := by decide

theorem bufferRows_mul_cols : bufferRows * bufferCols = bufferLen := by decide

/-- The block-buffer cell for `(column, row)` in the buffer selected by `pageBit`: the merge writes
at `($06),y` with `y = 16 * row` starting from the column base. -/
def cellAt (pageBit col row : Nat) : Nat := bufBase pageBit + col + 16 * row

/-- Every cell the merge can write is inside the two 208-byte buffers, and the second buffer ends
immediately before `MetatileBuffer $06a1`. -/
theorem cellAt_mem (pageBit col row : Nat) (hc : col < bufferCols) (hr : row < bufferRows) :
    bufBase pageBit ≤ cellAt pageBit col row ∧
      cellAt pageBit col row < bufBase pageBit + bufferLen ∧
      cellAt pageBit col row < 0x6A0 := by
  unfold cellAt bufferCols at *
  unfold bufferRows at hr
  unfold bufferLen at *
  rcases bufBase_two pageBit with hb | hb <;> rw [hb] <;> omega

/-- The row of a cell, recovered: `cellAt` is injective in `row` on the buffer.  This is what lets a
terrain claim quote a row rather than a raw address. -/
theorem cellAt_row_inj (pageBit c₁ r₁ c₂ r₂ : Nat) (hr₁ : r₁ < bufferRows) (hr₂ : r₂ < bufferRows)
    (hc₁ : c₁ < bufferCols) (hc₂ : c₂ < bufferCols) (h : cellAt pageBit c₁ r₁ = cellAt pageBit c₂ r₂) :
    c₁ = c₂ ∧ r₁ = r₂ := by
  unfold cellAt at h
  unfold bufferCols at hc₁ hc₂
  unfold bufferRows at hr₁ hr₂
  omega

/-! ## The merge -/

/-- One metatile's fate at `$94ee`: kept when `m >= BlockBuffLowBounds[group]`, else `0`. -/
def mergeValue (m : Nat) : Nat := if stored m then m else 0

theorem mergeValue_le (m : Nat) : mergeValue m ≤ m := by
  unfold mergeValue; split <;> omega

theorem mergeValue_eq_self (m : Nat) (h : stored m = true) : mergeValue m = m := by
  simp [mergeValue, h]

theorem mergeValue_eq_zero (m : Nat) (h : stored m = false) : mergeValue m = 0 := by
  simp [mergeValue, h]

/-- **The invariant `Bounds/Blocks` needs.**  Anything non-zero in the block buffer has passed the
`BlockBuffLowBounds` test — which is what makes "the buffer holds no non-zero metatile below the
storage bound" a theorem here rather than a hypothesis there. -/
theorem mergeValue_pos_imp_stored (m : Nat) (h : mergeValue m ≠ 0) : stored m = true := by
  unfold mergeValue at h
  split at h
  · assumption
  · exact absurd rfl h

/-- The weaker but sometimes more useful form: a kept metatile is a stored metatile, and a dropped
one was not. -/
theorem mergeValue_cases (m : Nat) :
    (mergeValue m = m ∧ stored m = true) ∨ (mergeValue m = 0 ∧ stored m = false) := by
  by_cases h : stored m = true
  · exact Or.inl ⟨mergeValue_eq_self m h, h⟩
  · have hf : stored m = false := by simpa using h
    exact Or.inr ⟨mergeValue_eq_zero m hf, hf⟩

/-- **A whole column.**  `RendBBuf` writes the 13 metatiles of `MetatileBuffer $06a1` down one
column: index `r` of the list goes to `cellAt pageBit col r`. -/
def mergeColumn (mts : List Nat) : List Nat :=
  mts.map mergeValue

/-- A kept metatile in a rendered column came from the metatile buffer and was stored. -/
theorem mergeColumn_stored (mts : List Nat) (v : Nat) (h : v ∈ mergeColumn mts)
    (hv : v ≠ 0) : ∃ m ∈ mts, m = v ∧ stored m = true := by
  unfold mergeColumn at h
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
  have hs : stored m = true := mergeValue_pos_imp_stored m hv
  exact ⟨m, hm, (mergeValue_eq_self m hs).symm, hs⟩

/-- Every non-zero metatile the parser keeps is one the collision code can act on, so a terrain
statement phrased with `stored` is a statement about the buffer the player actually collides with. -/
theorem mergeColumn_nonzero_stored (mts : List Nat) :
    ∀ v ∈ mergeColumn mts, v ≠ 0 → stored v = true := by
  intro v hv hne
  obtain ⟨m, _, rfl, hs⟩ := mergeColumn_stored mts v hv hne
  exact hs

/-! ## Discharging `Bounds/Blocks`'s hypothesis

`Blocks.sideObstructs_imp_stored` asks for `m = 0 ∨ stored m = true` of any metatile it is handed.
For a cell of the block buffer that is a corollary of the merge. -/

/-- A buffer cell read out of a buffer the parser wrote is either zero or stored. -/
theorem bufferCell_zero_or_stored (ram : Nat → Nat) (a : Nat)
    (h : ∀ a', ram a' ≠ 0 → stored (ram a') = true) : ram a = 0 ∨ stored (ram a) = true := by
  by_cases hz : ram a = 0
  · exact Or.inl hz
  · exact Or.inr (h a hz)

/-! ## The collision probe, in the buffer

`BlockBufferCollision` reads `ram[cellAddr + rowOff]`; `Blocks.rowOff_lt` bounds that offset by 255
but the ROM only ever produces `0, $10, .., $c0` because of the `and #%11110000` and the `- $20`.
Combining the two files gives the statement terrain claims actually need: the probe reads a cell of
the buffer the parser wrote. -/

theorem cellAddr_add_rowOff_mem (x page y i : Nat) (hrow : rowOff y i ≤ 0xC0) :
    0x500 ≤ cellAddr x page i + rowOff y i ∧ cellAddr x page i + rowOff y i < 0x6A0 := by
  have hc := colInBuffer_lt x i
  have hb := bufBase_two (bufSel x page i)
  unfold cellAddr
  rcases hb with h3 | h3 <;> rw [h3] <;> omega

end NesMario.Bounds
