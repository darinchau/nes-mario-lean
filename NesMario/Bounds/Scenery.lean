/-
# `NesMario.Bounds.Scenery` — `RenderSceneryTerrain`: the column before the level objects

Second slice of `notes/87` §5 step 2 (the parser).  `AreaParserCore $93fc` builds one 13-row column
of metatiles in `MetatileBuffer $06a1` in three passes, then `RendBBuf $94d3` runs
`ProcessAreaData` (the level objects) over it and merges it into the block buffer
(`Bounds/Parser.lean`).  This file transcribes the first pass, `RenderSceneryTerrain $9404..$94d1`,
which is a pure function of eight RAM bytes:

| RAM | name | role |
|---|---|---|
| `$0742` | `BackgroundScenery` | 0 none, 1..3 clouds / mountains / trees (`$940e`) |
| `$0741` | `ForegroundScenery` | 0 none, 1..3 water / wall / over-water (`$9455`) |
| `$0725` | `CurrentPageLoc`    | the background pattern repeats every 3 pages (`ThirdP $9416`) |
| `$0726` | `CurrentColumnPos`  | column within the page, `0..15` (`IncrementColumnPos $92db`) |
| `$074e` | `AreaType`          | water 0 / ground 1 / underground 2 / castle 3 |
| `$075f` | `WorldNumber`       | water areas of world 8 use the castle wall `$62` (`$9472`) |
| `$0743` | `CloudTypeOverride` | terrain `$88`, floor byte masked to `d3` (`$9499`) |
| `$0727` | `TerrainControl`    | which of 16 `TerrainRenderBits` pairs (`$948c`) |

## Shape of the model

Each pass is a function from the header to `Option (List (row × metatile))`: the writes it performs,
in order, or `none` when it would read ROM outside the 262 bytes embedded below.  `render` applies
the three write lists to a cleared buffer and fails on a row index `≥ 13` (which in the ROM would
clobber `HammerEnemyOffset $06ae` and beyond).  Keeping the passes as independent write lists is
what lets each be checked by kernel `decide` over its own small domain instead of over the 49,152-way
product.

The byte arithmetic follows the ROM, carries included (`ThirdP`'s signed loop, the `asl`-chain carry
into `adc BSceneDataOffsets-1,y`, the `sec; sbc #1; asl; adc $00` multiply-by-three).

## What is proved (all kernel `decide`, no `native_decide`)

* `thirdP_eq` — `ThirdP` is `page % 3` for every page below `$80`.
* `back_ok` — the background pass never faults, never writes outside rows `0..12`, and **every
  metatile it writes is below the storage bound**: background scenery never reaches the block buffer.
* `fore_ok`, `terr_ok` — the same shape for the other two passes; every terrain metatile is
  `stored`, so whatever `TerrainControl` draws is solid in the block buffer unless a level object
  overwrites it.
* `render_isSome` — the composed pass never faults on the header domain.

## Gate

`lake exe scenerygate super-mario.nes .cache/pads.bin` runs the exact CPU model over the TAS, and
at every `RendBBuf $94d3` entry compares `render` of the eight RAM bytes with `$06a1..$06ad`; at
every merge `rts $9503` it compares the block-buffer column at `BlockBufferColumnPos $06a0` with
`mergeValue` of the metatile buffer (the `Bounds/Parser.lean` model).  It also reports any header
byte outside the theorem's domain.
-/

import NesMario.Bounds.Parser

namespace NesMario.Bounds

/-! ## ROM bytes `$92f6..$93fb`

`BSceneDataOffsets-1 $92f6` (the preceding `rts` byte is the `-1`), `BackSceneryData $92fa`,
`BackSceneryMetatiles $938a`, `FSceneDataOffsets $93ae`, `ForeSceneryData $93b1`,
`TerrainMetatiles $93d8`, `TerrainRenderBits $93dc`.  262 bytes, checked against the cartridge by
`python tools/blocks_gate.py romcheck`. -/

def sceneryBase : Nat := 0x92F6

def sceneryRom : List Nat := [
  0x60, 0x00, 0x30, 0x60, 0x93, 0x00, 0x00, 0x11, 0x12, 0x12, 0x13, 0x00, 0x00, 0x51, 0x52, 0x53,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x02, 0x02, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x91, 0x92, 0x93, 0x00, 0x00, 0x00, 0x00, 0x51, 0x52, 0x53, 0x41, 0x42, 0x43, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x91, 0x92, 0x97, 0x87, 0x88, 0x89, 0x99, 0x00, 0x00, 0x00, 0x11, 0x12, 0x13, 0xA4,
  0xA5, 0xA5, 0xA5, 0xA6, 0x97, 0x98, 0x99, 0x01, 0x02, 0x03, 0x00, 0xA4, 0xA5, 0xA6, 0x00, 0x11,
  0x12, 0x12, 0x12, 0x13, 0x00, 0x00, 0x00, 0x00, 0x01, 0x02, 0x02, 0x03, 0x00, 0xA4, 0xA5, 0xA5,
  0xA6, 0x00, 0x00, 0x00, 0x11, 0x12, 0x12, 0x13, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x9C,
  0x00, 0x8B, 0xAA, 0xAA, 0xAA, 0xAA, 0x11, 0x12, 0x13, 0x8B, 0x00, 0x9C, 0x9C, 0x00, 0x00, 0x01,
  0x02, 0x03, 0x11, 0x12, 0x12, 0x13, 0x00, 0x00, 0x00, 0x00, 0xAA, 0xAA, 0x9C, 0xAA, 0x00, 0x8B,
  0x00, 0x01, 0x02, 0x03, 0x80, 0x83, 0x00, 0x81, 0x84, 0x00, 0x82, 0x85, 0x00, 0x02, 0x00, 0x00,
  0x03, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x05, 0x06, 0x07, 0x06, 0x0A, 0x00, 0x08, 0x09, 0x4D,
  0x00, 0x00, 0x0D, 0x0F, 0x4E, 0x0E, 0x4E, 0x4E, 0x00, 0x0D, 0x1A, 0x86, 0x87, 0x87, 0x87, 0x87,
  0x87, 0x87, 0x87, 0x87, 0x87, 0x87, 0x69, 0x69, 0x00, 0x00, 0x00, 0x00, 0x00, 0x45, 0x47, 0x47,
  0x47, 0x47, 0x47, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x86, 0x87, 0x69, 0x54, 0x52, 0x62, 0x00, 0x00, 0x00, 0x18, 0x01, 0x18, 0x07, 0x18, 0x0F, 0x18,
  0xFF, 0x18, 0x01, 0x1F, 0x07, 0x1F, 0x0F, 0x1F, 0x81, 0x1F, 0x01, 0x00, 0x8F, 0x1F, 0xF1, 0x1F,
  0xF9, 0x18, 0xF1, 0x18, 0xFF, 0x1F]

set_option maxRecDepth 4000 in
theorem sceneryRom_length : sceneryRom.length = 262 := by decide

/-- `Bitmasks $c68a`. -/
def bitmasks : List Nat := [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80]

/-- A ROM read by absolute address, inside the embedded range or `none`. -/
def rd (a : Nat) : Option Nat :=
  if sceneryBase ≤ a ∧ a < sceneryBase + 262 then some (sceneryRom.getD (a - sceneryBase) 0)
  else none

/-- The eight header bytes the pass reads. -/
structure Hdr where
  bg : Nat
  fg : Nat
  page : Nat
  col : Nat
  area : Nat
  world : Nat
  cloud : Nat
  terr : Nat
  deriving Repr, DecidableEq

/-! ## `ThirdP $9416` -/

/-- `cmp #3; bmi RendBack; sec; sbc #3; bpl ThirdP`.  `bmi` tests bit 7 of `A - 3`, so this is a
signed loop on a byte, not `% 3`; `thirdP_eq` says they agree below `$80`. -/
def thirdP : Nat → Nat → Nat
  | 0, a => a
  | fuel + 1, a =>
    let d := (a + 256 - 3) % 256
    if d / 128 = 1 then a else thirdP fuel d

theorem thirdP_eq : ∀ p : Fin 128, thirdP 86 p.val = p.val % 3 := by decide

/-! ## Background: `RendBack $941f..$9453` -/

/-- The background pass, given `A` after `ThirdP` (`a`), the scenery type `bg` and the column. -/
def backWritesA (bg a col : Nat) : Option (List (Nat × Nat)) := do
  if bg = 0 then return []
  -- asl x4: carry out of the fourth shift is bit 4 of `a`
  let c0 := (a / 16) % 2
  let off ← rd (0x92F6 + bg)                                -- BSceneDataOffsets-1,y
  let s1 := (a * 16) % 256 + off + c0
  let x := ((s1 % 256) + col + s1 / 256) % 256              -- adc CurrentColumnPos
  let d ← rd (0x92FA + x)                                   -- BackSceneryData,x
  if d = 0 then return []
  let lo := (d % 16 + 255) % 256                            -- and #$0f; sec; sbc #1
  let x := ((lo * 2) % 256 + lo + lo / 128) % 256           -- asl; adc $00
  let y := d / 16                                           -- lsr x4
  let m0 ← rd (0x938A + x)
  if y + 1 = 0x0B then return [(y, m0)]
  let m1 ← rd (0x938A + (x + 1) % 256)
  if y + 2 = 0x0B then return [(y, m0), (y + 1, m1)]
  let m2 ← rd (0x938A + (x + 2) % 256)
  return [(y, m0), (y + 1, m1), (y + 2, m2)]

def backWrites (h : Hdr) : Option (List (Nat × Nat)) :=
  backWritesA h.bg (thirdP 86 (h.page % 256)) h.col

/-! ## Foreground: `RendFore $9455..$946b` -/

def foreWritesF (fg : Nat) : Option (List (Nat × Nat)) := do
  if fg = 0 then return []
  let y ← rd (0x93AD + fg)                                  -- FSceneDataOffsets-1,x
  let ds ← (List.range 13).mapM fun i => rd (0x93B1 + (y + i) % 256)
  return ((List.range 13).zip ds).filter (fun p => p.2 ≠ 0)

def foreWrites (h : Hdr) : Option (List (Nat × Nat)) := foreWritesF h.fg

/-! ## Terrain: `RendTerr $946d..$94d1` -/

/-- The terrain metatile `$07`: `$62` in world-8 water areas (`jmp StoreMT` skips the cloud test),
otherwise `TerrainMetatiles[AreaType]`, overridden by `$88` under `CloudTypeOverride`. -/
def terrainMT (area : Nat) (w8 cloud : Bool) : Option Nat :=
  if area = 0 ∧ w8 then some 0x62
  else do
    let t ← rd (0x93D8 + area)
    return if cloud then 0x88 else t

/-- `TerrLoop`/`TerrBChk`: row `x` reads bit `x` of the ceiling byte for `x < 8`, bit `x - 8` of the
floor byte otherwise; the floor byte is masked to `d3` under a cloud override (`$949e`: only when
`X ≠ 0`, i.e. on the second byte).  After row 10 of an underground area the metatile becomes `$54`
(`$94bb..$94c8`). -/
def terrWritesF (area : Nat) (w8 cloud : Bool) (terr : Nat) : Option (List (Nat × Nat)) := do
  let t0 ← terrainMT area w8 cloud
  let b0 ← rd (0x93DC + (terr * 2) % 256)
  let b1 ← rd (0x93DC + (terr * 2 + 1) % 256)
  let b1 := if cloud then b1 &&& 0x08 else b1
  let step := fun (st : List (Nat × Nat) × Nat) (x : Nat) =>
    let (ws, t) := st
    let byte := if x < 8 then b0 else b1
    let ws := if byte &&& bitmasks.getD (x % 8) 0 ≠ 0 then ws ++ [(x, t)] else ws
    let t := if area = 2 ∧ x + 1 = 11 then 0x54 else t
    (ws, t)
  return ((List.range 13).foldl step ([], t0)).1

def terrWrites (h : Hdr) : Option (List (Nat × Nat)) :=
  terrWritesF h.area (h.world = 7) (h.cloud ≠ 0) h.terr

/-! ## The composed pass -/

/-- `sta MetatileBuffer,x` for each write; a row `≥ 13` is a fault. -/
def applyW (mt : List Nat) (ws : List (Nat × Nat)) : Option (List Nat) :=
  ws.foldlM (fun mt (p : Nat × Nat) => if p.1 < 13 then some (mt.set p.1 p.2) else none) mt

/-- **`RenderSceneryTerrain $9404..$94d1`**: clear, background, foreground, terrain. -/
def render (h : Hdr) : Option (List Nat) := do
  let wb ← backWrites h
  let wf ← foreWrites h
  let wt ← terrWrites h
  applyW (List.replicate 13 0) (wb ++ wf ++ wt)

/-! ## Theorems -/

/-- A write list is well-formed: every row in range, every value satisfying `p`. -/
def wsOk (p : Nat → Bool) : Option (List (Nat × Nat)) → Bool
  | none => false
  | some ws => ws.all fun w => decide (w.1 < 13) && p w.2

/-- **Background scenery never reaches the block buffer**: for every scenery type, every
`page % 3` and every column, the pass reads only embedded ROM, writes only rows `0..12`, and every
metatile it writes is below `BlockBuffLowBounds`. -/
theorem back_ok :
    ∀ bg : Fin 4, ∀ a : Fin 3, ∀ col : Fin 16,
      wsOk (fun m => !stored m) (backWritesA bg.val a.val col.val) = true := by decide

/-- The same for every page below `$80`, via `thirdP_eq`. -/
theorem backWrites_ok (h : Hdr) (hbg : h.bg < 4) (hp : h.page < 128) (hc : h.col < 16) :
    wsOk (fun m => !stored m) (backWrites h) = true := by
  unfold backWrites
  have hp' : h.page % 256 = h.page := Nat.mod_eq_of_lt (by omega)
  rw [hp', thirdP_eq ⟨h.page, hp⟩]
  exact back_ok ⟨h.bg, hbg⟩ ⟨h.page % 3, Nat.mod_lt _ (by decide)⟩ ⟨h.col, hc⟩

/-- The foreground pass is fault-free and in range.  Its values are mixed — the water metatiles
`$86/$87` and the wall `$45/$47` are *not* stored, `$69` is — so there is no uniform solidity claim. -/
theorem fore_ok : ∀ fg : Fin 4, wsOk (fun _ => true) (foreWritesF fg.val) = true := by decide

theorem foreWrites_ok (h : Hdr) (hf : h.fg < 4) : wsOk (fun _ => true) (foreWrites h) = true :=
  fore_ok ⟨h.fg, hf⟩

/-- **Every terrain metatile is solid in the block buffer.**  Over all four area types, world 8 or
not, cloud override or not, and all sixteen `TerrainControl` patterns. -/
theorem terr_ok :
    ∀ area : Fin 4, ∀ w8 cloud : Bool, ∀ terr : Fin 16,
      wsOk stored (terrWritesF area.val w8 cloud terr.val) = true := by decide

theorem terrWrites_ok (h : Hdr) (ha : h.area < 4) (ht : h.terr < 16) :
    wsOk stored (terrWrites h) = true :=
  terr_ok ⟨h.area, ha⟩ _ _ ⟨h.terr, ht⟩

theorem wsOk_all {p : Nat → Bool} {o : Option (List (Nat × Nat))} (h : wsOk p o = true) :
    ∃ ws, o = some ws ∧ ws.all (fun w => decide (w.1 < 13)) = true := by
  cases o with
  | none => simp [wsOk] at h
  | some ws =>
    refine ⟨ws, rfl, ?_⟩
    simp only [wsOk, List.all_eq_true, Bool.and_eq_true] at h
    simp only [List.all_eq_true]
    exact fun w hw => (h w hw).1

theorem applyW_isSome (mt : List Nat) (ws : List (Nat × Nat))
    (h : ws.all (fun w => decide (w.1 < 13)) = true) : (applyW mt ws).isSome = true := by
  induction ws generalizing mt with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold applyW at ih ⊢
    simp only [List.foldlM_cons, h.1, ite_true]
    exact ih _ h.2

/-- **The composed pass never faults** on the header domain: no ROM read outside the embedded
bytes, no write outside `MetatileBuffer`. -/
theorem render_isSome (h : Hdr) (hbg : h.bg < 4) (hfg : h.fg < 4) (hp : h.page < 128)
    (hc : h.col < 16) (ha : h.area < 4) (ht : h.terr < 16) : (render h).isSome = true := by
  obtain ⟨wb, hb, hb'⟩ := wsOk_all (backWrites_ok h hbg hp hc)
  obtain ⟨wf, hf, hf'⟩ := wsOk_all (foreWrites_ok h hfg)
  obtain ⟨wt, ht', ht''⟩ := wsOk_all (terrWrites_ok h ha ht)
  unfold render
  rw [hb, hf, ht']
  apply applyW_isSome
  simp only [List.all_append, hb', hf', ht'', Bool.and_self]

end NesMario.Bounds
