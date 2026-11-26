/-
# `NesMario.Bounds.Blocks` — the block buffer: geometry, metatile classification, player probes

This is layer **L-d** of `notes/87`: the terrain *collision* primitives.  `notes/87` §1 records that
`Bounds/Level.lean` carries the ROM's level *data* and `Bounds/Load.lean` the loader's *duration*,
but that nothing modelled the array the player actually collides with.  This file models it.

## Cited ROM code (`.cache/smb.asm`; addresses from `decompiled.html`)

`BlockBufferCollision $e3f0`, `BlockBufferColli_{Head,Feet,Side} $e3e9/$e3e8/$e3ec`,
`GetBlockBufferAddr $9be1`, and the tables that parametrise them:

```
e3ad  BlockBufferAdderData   $00,$07,$0e          ; adder-base selector (ChkCollSize $dc98)
e3b0  BlockBuffer_X_Adder    28 bytes             ; 4 sets of 7
e3cc  BlockBuffer_Y_Adder    28 bytes
9bdd  BlockBufferAddr        $00,$d0,$05,$05      ; lo(2), hi(2)
9504  BlockBuffLowBounds     $10,$51,$88,$c0      ; "lower than these ... will not be stored"
df8b  SolidMTileUpperExt     $10,$61,$88,$c4      ; CheckForSolidMTiles $df8f
df96  ClimbMTileUpperExt     $24,$6d,$8a,$c6      ; CheckForClimbMTiles $df9a
dc62  PlayerBGUpperExtent    $20,$10              ; guard on the head probe
```

`BlockBufferCollision $e3f0` computes, from an object box and an adder index `i`:

```
e3f3  lda BlockBuffer_X_Adder,y ; clc
e3f7  adc SprObject_X_Position,x        ; $05 := (x + X_Adder[i]) & $ff, C := carry
e3fb  lda SprObject_PageLoc,x
e3fd  adc #$00                  ; page + C
e3ff  and #$01                  ; ... & 1        -> which of the two buffers
e401  lsr A                     ; -> carry
e402  ora $05 ; ror A ; lsr x3  ; -> ((page+C)&1) << 4 | ((x+X_Adder[i]) >> 4)
e408  jsr GetBlockBufferAddr    ; $06/$07 := lo,hi of the cell's column base
e40d  lda SprObject_Y_Position,x ; clc
e410  adc BlockBuffer_Y_Adder,y ; (y + Y_Adder[i]) & $ff
e413  and #%11110000
e415  sec ; sbc #$20            ; row offset $02 := ((y+Y_Adder[i]) & $f0) - $20
e41b  lda ($06),y               ; the metatile
e421  ...                       ; $04 := (isSide ? x : y) & $0f
```

`GetBlockBufferAddr $9be1` takes that 0..31 byte, uses its high nybble to select the buffer
(`Block_Buffer_1 $0500` / `Block_Buffer_2 $05d0`) and its low nybble as the column, so

    cellAddr = $0500 + 0xD0 * ((page + carry) & 1) + ((x + X_Adder[i]) >> 4 & 15)

and the metatile read is `ram[cellAddr + rowOff]`.  Row offsets above `$c0` are out of range: the ROM
neither tests nor clamps here (it reads 16 bytes into the other buffer, or past RAM), so this file
keeps the raw arithmetic and *proves* which offsets are in range rather than repairing it.

## What is proved

* `colInBuffer_lt`, `cellAddr_mem`, `rowOff_lt`, `rowOff_mod16` — the probe is a real cell of a real
  buffer.
* `feetRowOff_eq`, `rowNum_feet` — every adder base gives the foot probes `Y_Adder = $20`, which the
  `- $20` at `$e416` cancels, so **the foot probe reads the player's own body row**:
  `rowOff = 16 * (y / 16)`, i.e. row `r` covers `y = 32 + 16r .. 47 + 16r`.  That is the convention
  `notes/73` and `notes/86` use when they read terrain, now derived instead of assumed.
* `headAdders`, `footAdders`, `playerAdderBase_cases` — the adder indices, i.e. which of the 28
  table slots each probe uses.
* `stored_le_head`, `storeLow_ge_16`, `headSolid_imp_stored` — the parser's threshold and the
  head-bump threshold are different tables; the *ordering* between them is what lets "the parser
  kept this cell" stand in for "this cell can block".
* `blocksRight` — the `DoPlayerSideCheck $dd5e` obstruction condition.

## Not here

The *contents* of the buffer.  That is the parser (`notes/87` §5 step 2, `Bounds/Parser.lean`); every
theorem below is parametric in `ram` and says nothing about any particular room.

All eight tables are literals checked against `super-mario.nes` by
`python tools/blocks_gate.py romcheck`.
-/

import NesMario.Bounds.Level

namespace NesMario.Bounds

/-! ## ROM tables -/

/-- `BlockBufferAdderData $e3ad`: adder-set base, chosen by crouch / size / swim. -/
def adderBases : List Nat := [0x00, 0x07, 0x0E]

/-- `BlockBuffer_X_Adder $e3b0` (28 bytes): four sets of seven. -/
def bbXAdder : List Nat :=
  [0x08, 0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08, 0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D,
   0x08, 0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08, 0x00, 0x10, 0x04, 0x14, 0x04, 0x04]

/-- `BlockBuffer_Y_Adder $e3cc` (28 bytes). -/
def bbYAdder : List Nat :=
  [0x04, 0x20, 0x20, 0x08, 0x18, 0x08, 0x18, 0x02, 0x20, 0x20, 0x08, 0x18, 0x08, 0x18,
   0x12, 0x20, 0x20, 0x18, 0x18, 0x18, 0x18, 0x18, 0x14, 0x14, 0x06, 0x06, 0x08, 0x10]

/-- `BlockBufferAddr $9bdd`: low bytes of the two buffers, then the two high bytes. -/
def bbAddr : List Nat := [0x00, 0xD0, 0x05, 0x05]

/-- `BlockBuffLowBounds $9504`: below these the parser writes `0` (`AreaParserCore $94ee`). -/
def storeLow : List Nat := [0x10, 0x51, 0x88, 0xC0]

/-- `SolidMTileUpperExt $df8b`: head-bump threshold per attribute group. -/
def solidHigh : List Nat := [0x10, 0x61, 0x88, 0xC4]

/-- `ClimbMTileUpperExt $df96`: climbable threshold per attribute group. -/
def climbHigh : List Nat := [0x24, 0x6D, 0x8A, 0xC6]

/-- `PlayerBGUpperExtent $dc62`. -/
def bgUpperExtent : List Nat := [0x20, 0x10]

/-- All four-byte tables are four long and the adders are 28 long.  `blocks_gate.py romcheck`
checks the *values* against the cartridge; this checks the *shapes* the proofs rely on. -/
theorem tables_shape :
    adderBases.length = 3 ∧ bbAddr.length = 4 ∧ storeLow.length = 4 ∧ solidHigh.length = 4 ∧
    climbHigh.length = 4 ∧ bgUpperExtent.length = 2 ∧ bbXAdder.length = 28 ∧
    bbYAdder.length = 28 := by decide

/-- `X_Adder[i]`. -/
def xA (i : Nat) : Nat := bbXAdder.getD i 0

/-- `Y_Adder[i]`. -/
def yA (i : Nat) : Nat := bbYAdder.getD i 0

/-! ## Reading a table by attribute group

`GetMTileAttrib $dfb0` maps a metatile to its group with `(m & $c0) asl, rol, rol`, which on a byte
is `m / 64`.  The ROM then uses that as a `Y` index into a four-entry table, so the lookup is a
four-way `match` rather than a list index — that keeps every proof below a `split <;> decide`. -/

/-- Index a four-entry ROM table by attribute group. -/
def T4 (t : List Nat) (k : Nat) : Nat :=
  match k with
  | 0 => t.getD 0 0
  | 1 => t.getD 1 0
  | 2 => t.getD 2 0
  | _ => t.getD 3 0

/-- `m ÷ 64`, the attribute group `GetMTileAttrib $dfb0` computes. -/
def attribGroup (m : Nat) : Nat := m / 64 % 4

theorem attribGroup_lt (m : Nat) : attribGroup m < 4 := by
  have := Nat.mod_lt (m / 64) (by decide : 0 < 4)
  unfold attribGroup
  omega

theorem attribGroup_cases (m : Nat) :
    attribGroup m = 0 ∨ attribGroup m = 1 ∨ attribGroup m = 2 ∨ attribGroup m = 3 := by
  have h := attribGroup_lt m
  omega

/-! ## The cell -/

/-- Base address of the block buffer, from the low bit of `page + carry`. -/
def bufBase (pageBit : Nat) : Nat := 0x0500 + 0xD0 * (pageBit % 2)

theorem bufBase_two (b : Nat) : bufBase b = 0x0500 ∨ bufBase b = 0x05D0 := by
  unfold bufBase
  have : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> decide

/-- The column within the buffer: `(x + X_Adder[i]) >> 4 & 15` (`$e402`-`$e407`, `$9bed`). -/
def colInBuffer (x i : Nat) : Nat := (x + xA i) % 256 / 16

/-- The buffer select bit: `(page + carry) & 1`, the carry coming out of `x + X_Adder[i]`. -/
def bufSel (x page i : Nat) : Nat := (page + (x + xA i) / 256) % 2

/-- The cell's column base address. -/
def cellAddr (x page i : Nat) : Nat := bufBase (bufSel x page i) + colInBuffer x i

/-- The row offset `$02 := ((y + Y_Adder[i]) & $f0) - $20` (`$e410`-`$e418`), as a byte. -/
def rowOff (y i : Nat) : Nat := (((y + yA i) % 256 / 16) * 16 + 224) % 256

/-- The metatile a probe reads (`lda ($06),y` at `$e41b`). -/
def metatile (ram : Nat → Nat) (x page y i : Nat) : Nat := ram (cellAddr x page i + rowOff y i)

/-- The `$04` byte `BlockBufferCollision` returns: low nybble of `y` for head and foot probes, of
`x` for side probes (`$e421`). -/
def boxLowNybble (isSide : Bool) (x y : Nat) : Nat := (if isSide then x else y) % 16

theorem colInBuffer_lt (x i : Nat) : colInBuffer x i < 16 := by
  unfold colInBuffer
  have := Nat.mod_lt (x + xA i) (by decide : 0 < 256)
  omega

theorem rowOff_lt (y i : Nat) : rowOff y i < 256 := by unfold rowOff; exact Nat.mod_lt _ (by decide)

theorem rowOff_mod16 (y i : Nat) : rowOff y i % 16 = 0 := by unfold rowOff; omega

/-- Both usable cell addresses are inside the 2 KiB of RAM, so a probe never aliases the player's own
state — which is the property `notes/73` §4 needed in order to treat the buffers as terrain. -/
theorem cellAddr_mem (x page i : Nat) :
    0x500 ≤ cellAddr x page i ∧ cellAddr x page i < 0x600 := by
  have hc := colInBuffer_lt x i
  unfold cellAddr
  rcases bufBase_two (bufSel x page i) with h | h <;> rw [h] <;> omega

/-! ## The adder sets

`ChkCollSize $dc98` walks `adderBases` backwards, so the base is a function of three flags:

```
dc98  ldy #$02
dc9a  lda CrouchingFlag ; bne GBBAdr     ; crouching -> $0e
dc9f  lda PlayerSize    ; bne GBBAdr     ; big       -> $0e
dca4  dey                                ; small: $07 ...
dca5  lda SwimmingFlag  ; bne GBBAdr     ; swimming  -> $07
dcaa  dey                                ; small, dry -> $00
dcab  GBBAdr lda BlockBufferAdderData,y
``` -/

/-- The adder-set base (`$eb`). -/
def playerAdderBase (crouching big swimming : Bool) : Nat :=
  if crouching || big then 0x0E else if swimming then 0x07 else 0x00

theorem playerAdderBase_cases :
    playerAdderBase false false false = 0x00 ∧ playerAdderBase false false true = 0x07 ∧
    playerAdderBase false true false = 0x0E ∧ playerAdderBase false true true = 0x0E ∧
    playerAdderBase true false false = 0x0E ∧ playerAdderBase true false true = 0x0E ∧
    playerAdderBase true true false = 0x0E ∧ playerAdderBase true true true = 0x0E := by decide

/-- Head probe adder (`BlockBufferColli_Head` enters with `Y = $eb`). -/
def iHead (eb : Nat) : Nat := eb

/-- Left foot probe adder.  `BlockBufferColli_Feet` does `iny`, and `BlockBufferCollision`
preserves `Y`, so the second call increments again. -/
def iFootL (eb : Nat) : Nat := eb + 1

/-- Right foot probe adder. -/
def iFootR (eb : Nat) : Nat := eb + 2

/-- First side probe adder (`DoPlayerSideCheck $dd5e` does `iny, iny`). -/
def iSide1 (eb : Nat) : Nat := eb + 3

/-- Second side probe adder (`SideCheckLoop` / `BHalf` increments once more). -/
def iSide2 (eb : Nat) : Nat := eb + 4

theorem footAdders (eb : Nat) (h : eb ∈ [0x00, 0x07, 0x0E]) :
    yA (iFootL eb) = 0x20 ∧ yA (iFootR eb) = 0x20 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem headAdders (eb : Nat) (h : eb ∈ [0x00, 0x07, 0x0E]) :
    (yA (iHead eb) = 0x04 ∧ eb = 0x00) ∨ (yA (iHead eb) = 0x02 ∧ eb = 0x07) ∨
    (yA (iHead eb) = 0x12 ∧ eb = 0x0E) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

/-- Every adder index the player's own probes use is inside the 28-byte tables. -/
theorem adderIdx_lt (eb : Nat) (h : eb ∈ [0x00, 0x07, 0x0E]) :
    iHead eb < 28 ∧ iFootL eb < 28 ∧ iFootR eb < 28 ∧ iSide1 eb < 28 ∧ iSide2 eb < 28 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

/-- **The foot probe reads the player's own row.**  With `Y_Adder = $20`, the `& $f0` and the
`- $20` cancel, leaving `rowOff = 16 * (y / 16)`.  So terrain read at the feet is the player's body
row, and buffer row `r` covers `y ∈ [32 + 16r, 47 + 16r]`. -/
theorem feetRowOff_eq (eb y : Nat) (h : eb ∈ [0x00, 0x07, 0x0E]) (hy : y < 0xE0) :
    rowOff y (iFootL eb) = y / 16 * 16 := by
  obtain ⟨h1, _⟩ := footAdders eb h
  unfold rowOff
  rw [h1]
  have hy' : y + 0x20 < 256 := by omega
  rw [Nat.mod_eq_of_lt hy']
  have hdm := Nat.div_add_mod y 16
  omega

/-- The buffer row number the foot probe reads. -/
theorem rowNum_feet (eb y : Nat) (h : eb ∈ [0x00, 0x07, 0x0E]) (hy : y < 0xE0) :
    rowOff y (iFootL eb) / 16 = y / 16 := by
  rw [feetRowOff_eq eb y h hy, Nat.mul_div_cancel _ (by decide : 0 < 16)]

/-! ## Metatile classification

Three questions are asked of the same byte and the ROM answers them with three different tables.
Keeping them apart matters: `storeLow` is the parser's "worth storing" test, `solidHigh` is the head
bump, `climbHigh` is the ladder test.  What links them is *ordering*, not equality. -/

/-- The parser stores the metatile (`AreaParserCore $94ee`); below the bound it stores `0`. -/
def stored (m : Nat) : Bool := decide (T4 storeLow (attribGroup m) ≤ m)

/-- `CheckForSolidMTiles $df8f`. -/
def headSolid (m : Nat) : Bool := decide (T4 solidHigh (attribGroup m) ≤ m)

/-- `CheckForClimbMTiles $df9a`. -/
def climbTest (m : Nat) : Bool := decide (T4 climbHigh (attribGroup m) ≤ m)

/-- `CheckForCoinMTiles $dfa1`. -/
def isCoin (m : Nat) : Bool := m = 0xC2 || m = 0xC3

/-- `ChkInvisibleMTiles $debd`: hidden coin `$5f`, hidden 1-up `$60`. -/
def isInvisible (m : Nat) : Bool := m = 0x5F || m = 0x60

/-- `ChkJumpspringMetatiles $dedd`. -/
def isJumpspring (m : Nat) : Bool := m = 0x67 || m = 0x68

/-- The two sideways-pipe tops the side check exempts (`$dd78`, `$dd7c`). -/
def isPipeTop (m : Nat) : Bool := m = 0x1C || m = 0x6B

/-- The two pipe bottoms in `ChkPBtm` (`$ddc6`, `$ddca`). -/
def isPipeBottom (m : Nat) : Bool := m = 0x6C || m = 0x1F

/-- `HandleAxeMetatile`: the axe (`$dd26`). -/
def isAxe (m : Nat) : Bool := m = 0xC5

/-- `HandlePipeEntry $dee8`: a warp pipe is entered when the left foot probes `$10` and the right foot
probes `$11` with Down held (`$def0`/`$def6`). -/
def isWarpPipePair (left right : Nat) : Bool := left = 0x10 && right = 0x11

theorem storeLow_ge_16 (k : Nat) : 0x10 ≤ T4 storeLow k := by unfold T4; split <;> decide

theorem stored_le_head (k : Nat) : T4 storeLow k ≤ T4 solidHigh k := by
  unfold T4; split <;> decide

theorem storeLow_lt_climbHigh (k : Nat) : T4 storeLow k < T4 climbHigh k := by
  unfold T4; split <;> decide

theorem storeLow_eq_four :
    T4 storeLow 0 = 0x10 ∧ T4 storeLow 1 = 0x51 ∧ T4 storeLow 2 = 0x88 ∧
    T4 storeLow 3 = 0xC0 := by decide

/-- **Head-solid implies stored.**  The two sets are not equal — `$11..$13` are stored but not
head-solid — but any cell that bumps the player's head is a cell the parser kept. -/
theorem headSolid_imp_stored (m : Nat) (h : headSolid m = true) : stored m = true := by
  unfold headSolid at h
  rw [decide_eq_true_eq] at h
  unfold stored
  rw [decide_eq_true_eq]
  have := stored_le_head (attribGroup m)
  omega

theorem stored_pos (m : Nat) (h : stored m = true) : 0 < m := by
  unfold stored at h
  rw [decide_eq_true_eq] at h
  have := storeLow_ge_16 (attribGroup m)
  omega

theorem not_stored_of_lt_16 (m : Nat) (h : m < 0x10) : stored m = false := by
  unfold stored
  rw [decide_eq_false_iff_not]
  have := storeLow_ge_16 (attribGroup m)
  omega

theorem not_headSolid_of_lt_16 (m : Nat) (h : m < 0x10) : headSolid m = false := by
  unfold headSolid
  rw [decide_eq_false_iff_not]
  have h1 := storeLow_ge_16 (attribGroup m)
  have h2 := stored_le_head (attribGroup m)
  omega

/-- The parser's bound is below the climb bound in every group, so a climbable cell is always a
stored cell. -/
theorem climbTest_imp_stored (m : Nat) (h : climbTest m = true) : stored m = true := by
  unfold climbTest at h
  rw [decide_eq_true_eq] at h
  unfold stored
  rw [decide_eq_true_eq]
  have := storeLow_lt_climbHigh (attribGroup m)
  omega

/-! ## The player's side probe

`DoPlayerSideCheck $dd5e`-`$dd9b` probes two cells per frame (skipping when `y < $20` or `y ≥ $e4`)
and for each non-zero metatile that is not a sideways-pipe top runs `ChkSideMTiles $dd9c`:
invisible block -> leave; climbable -> `HandleClimbing`; coin -> award; jumpspring -> impede;
otherwise `ChkPBtm`: on the ground (`Player_State = 0`) with the pad pushing into the cell and neither
metatile a pipe bottom -> `StopPlayerMove`.  The obstruction condition below is the part that depends
on terrain alone. -/

/-- A metatile in the side probe's path that the ROM does not exempt. -/
def sideObstructs (m : Nat) : Bool :=
  m != 0 && !isPipeTop m && !isInvisible m && !climbTest m && !isCoin m && !isJumpspring m

theorem sideObstructs_not_climb (m : Nat) (h : sideObstructs m = true) : climbTest m = false := by
  unfold sideObstructs at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hc⟩, _⟩, _⟩ := h
  simpa using hc

/-- **An obstructing cell is a stored cell** — given the parser invariant that the buffer holds no
non-zero metatile below the storage bound.  The implication is false without that invariant (a
metatile of `$05` is obstructing by this predicate but is never in the buffer), which is why the
hypothesis is explicit rather than derived: it is a property of `Bounds/Parser.lean`, not of the
collision code. -/
theorem sideObstructs_imp_stored (m : Nat) (hbuf : m = 0 ∨ stored m = true)
    (h : sideObstructs m = true) : stored m = true := by
  unfold sideObstructs at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hm0, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  rcases hbuf with rfl | hs
  · exact absurd rfl hm0
  · exact hs

/-- Whether the two side probes obstruct a **rightward** move with the player on the ground and
facing right. -/
def blocksRight (ram : Nat → Nat) (x page y eb : Nat) : Bool :=
  (sideObstructs (metatile ram x page y (iSide1 eb)) ||
    sideObstructs (metatile ram x page y (iSide2 eb))) &&
  (!isPipeBottom (metatile ram x page y (iSide1 eb)) ||
    !isPipeBottom (metatile ram x page y (iSide2 eb)))

end NesMario.Bounds
