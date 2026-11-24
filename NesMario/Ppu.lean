import NesMario.Machine
/-!
# PPU (dot-exact port of cynes `ppu.cpp`, CPU-observable behaviour only)

Pixels are not produced: `blend` only computes the sprite-0-hit side effect. Everything that
can influence CPU-visible state (vblank/NMI timing, sprite-0 hit, sprite overflow, `v`/`t`,
OAM pointer, read buffer, open-bus decay) follows cynes line by line.
-/
namespace NesMario
namespace Ppu

@[inline] def palIdx (a : UInt16) : Nat :=
  let i := a &&& 0x1F
  (if i &&& 0x13 == 0x10 then i &&& 0x0F else i).toNat

/-- `NES::read_ppu` (NROM, CHR-ROM, vertical mirroring). -/
@[inline] def vread (n : Nes) (a : UInt16) : UInt8 :=
  let a := a &&& 0x3FFF
  if a < 0x2000 then n.chr.get! a.toNat
  else if a < 0x3F00 then n.vram.get! (a &&& 0x7FF).toNat
  else n.pal.get! (palIdx a)

/-- `NES::write_ppu`. CHR-ROM writes are ignored. -/
@[inline] def vwrite (n : Nes) (a : UInt16) (val : UInt8) : Nes :=
  let a := a &&& 0x3FFF
  if a < 0x2000 then n
  else if a < 0x3F00 then { n with vram := n.vram.set! (a &&& 0x7FF).toNat val }
  else { n with pal := n.pal.set! (palIdx a) (val &&& 0x3F) }

@[inline] def maskOn (n : Nes) : Bool := n.bgOn || n.fgOn
/-- "Not currently rendering": vblank lines or rendering disabled. -/
@[inline] def idle (n : Nes) : Bool := (n.dy >= 240 && n.dy != 261) || !n.rend
@[inline] def inc (n : Nes) : UInt16 := if n.incMode then 32 else 1

def incX (n : Nes) : Nes :=
  if !maskOn n then n
  else if n.v &&& 0x1F == 0x1F then { n with v := (n.v &&& 0xFFE0) ^^^ 0x0400 }
  else { n with v := n.v + 1 }

def incY (n : Nes) : Nes :=
  if !maskOn n then n
  else if n.v &&& 0x7000 != 0x7000 then { n with v := n.v + 0x1000 }
  else
    let v := n.v &&& 0x8FFF
    let cy := (v &&& 0x03E0) >>> 5
    let (cy, v) := if cy == 0x1D then ((0 : UInt16), v ^^^ 0x0800)
                   else if cy == 0x1F then (0, v) else (cy + 1, v)
    { n with v := (v &&& (0xFC1F : UInt16)) ||| (cy <<< 5) }

@[inline] def resetX (n : Nes) : Nes :=
  if maskOn n then { n with v := (n.v &&& 0xFBE0) ||| (n.t &&& 0x041F) } else n

@[inline] def resetY (n : Nes) : Nes :=
  if maskOn n then { n with v := (n.v &&& 0x841F) ||| (n.t &&& 0x7BE0) } else n

/-- `load_background_shifters` (including `update_background_shifters`).

Restructured for provability only: the dot-phase match is on the *incoming* `n.dx` (the shift does
not change `dx`), and the branches extend the shifted state `s`, which agrees with `n` on every field
they read.  Identical semantics (pinned by `lake build` + `tools/difftest.py`). -/
def loadBg (n : Nes) : Nes :=
  let s := if maskOn n then
      { n with bs0 := n.bs0 <<< 1, bs1 := n.bs1 <<< 1, bs2 := n.bs2 <<< 1, bs3 := n.bs3 <<< 1 }
    else n
  let k := n.dx &&& 7
  if !n.rend then s
  else if k == 1 then
    { s with
      bs0 := (s.bs0 &&& 0xFF00) ||| s.bd2.toUInt16
      bs1 := (s.bs1 &&& 0xFF00) ||| s.bd3.toUInt16
      bs2 := (s.bs2 &&& 0xFF00) ||| (if s.bd1 &&& 1 != 0 then 0xFF else 0)
      bs3 := (s.bs3 &&& 0xFF00) ||| (if s.bd1 &&& 2 != 0 then 0xFF else 0)
      bd0 := vread s (0x2000 ||| (s.v &&& 0x0FFF)) }
  else if k == 3 then
    let a : UInt16 := (0x23C0 : UInt16) ||| (s.v &&& (0x0C00 : UInt16)) ||| ((s.v >>> 4) &&& (0x38 : UInt16)) ||| ((s.v >>> 2) &&& (0x07 : UInt16))
    let b := vread s a
    let b := if s.v &&& 0x0040 != 0 then b >>> 4 else b
    let b := if s.v &&& 0x0002 != 0 then b >>> 2 else b
    { s with bd1 := b &&& 3 }
  else if k == 5 then
    let a := (if s.bgTable then (0x1000 : UInt16) else 0) ||| (s.bd0.toUInt16 <<< 4) ||| (s.v >>> 12)
    { s with bd2 := vread s a }
  else if k == 7 then
    let a := (if s.bgTable then (0x1000 : UInt16) else 0) ||| (s.bd0.toUInt16 <<< 4) ||| (s.v >>> 12)
    { s with bd3 := vread s (a + 8) }
  else if k == 0 then incX s
  else s

/-- `reset_foreground_data` (start of every line). -/
@[inline] def resetFg (n : Nes) : Nes :=
  { n with fgCountNext := n.fgCount, fgDp := 0, fgCount := 0, evalStep := 0,
           zeroLine := n.zeroShould, zeroShould := false }

@[inline] def clearFg (n : Nes) : Nes :=
  if n.dx &&& 1 != 0 then
    { n with fgData := n.fgData.set! n.fgDp.toNat 0xFF, fgDp := (n.fgDp + 1) &&& 0x1F }
  else n

@[inline] def inRange (n : Nes) (sy : UInt8) : Bool :=
  let size : UInt16 := if n.fgLarge then 16 else 8
  n.dy >= sy.toUInt16 && n.dy - sy.toUInt16 < size

/-- `fetch_foreground_data` (secondary-OAM sprite evaluation, dots 65..256). -/
def evalFg (n : Nes) : Nes :=
  if n.dx % 2 != 0 || !n.rend then n
  else if n.evalStep == 0 then
    let p := n.oamPtr
    let sd := n.oam.get! p.toNat
    let n := { n with fgData := n.fgData.set! (n.fgCount.toNat * 4 + (p &&& 3).toNat) sd }
    let after (n : Nes) : Nes :=
      if n.oamPtr == 0 then { n with evalStep := 2 }
      else if n.fgCount == 8 then { n with evalStep := 1 } else n
    if p &&& 3 == 0 then
      if inRange n sd then
        { n with oamPtr := p + 1, zeroShould := n.zeroShould || p == 0 }
      else after { n with oamPtr := p + 4 }
    else
      let p' := p + 1
      if p' &&& 3 == 0 then after { n with oamPtr := p', fgCount := n.fgCount + 1 }
      else { n with oamPtr := p' }
  else if n.evalStep == 1 then
    if n.fgRdDelay != 0 then { n with fgRdDelay := n.fgRdDelay - 1 } else
    if inRange n (n.oam.get! n.oamPtr.toNat) then
      { n with overflow := true, oamPtr := n.oamPtr + 1, fgRdDelay := 3 }
    else
      let low := (n.oamPtr + 1) &&& 3
      let p := (n.oamPtr + 4) &&& 0xFC
      { n with oamPtr := p ||| low, evalStep := if p == 0 then 2 else n.evalStep }
  else { n with oamPtr := 0 }

@[inline] def flip (b : UInt8) : UInt8 :=
  let b := ((b &&& 0xF0) >>> 4) ||| ((b &&& 0x0F) <<< 4)
  let b := ((b &&& 0xCC) >>> 2) ||| ((b &&& 0x33) <<< 2)
  ((b &&& 0xAA) >>> 1) ||| ((b &&& 0x55) <<< 1)

/-- `load_foreground_shifter` (sprite pattern fetches, dots 257..320). -/
def loadFg (n : Nes) : Nes :=
  if !n.rend then n else
  let n := { n with oamPtr := 0, fgDp := if n.dx == 257 then 0 else n.fgDp }
  let dp := n.fgDp.toNat
  if n.dx &&& 7 == 5 then
    let idx := n.fgData.get! (dp * 4 + 1)
    let attr := n.fgData.get! (dp * 4 + 2)
    let off : UInt8 := if n.fgDp < n.fgCount then n.dy.toUInt8 - n.fgData.get! (dp * 4) else 0
    let base : UInt16 :=
      if n.fgLarge then
        let hi := ((idx &&& 1).toUInt16) <<< 12
        let tile := (idx &&& 0xFE).toUInt16
        let tile := if (attr &&& 0x80 != 0) == (off < 8) then tile + 1 else tile
        hi ||| (tile <<< 4)
      else (if n.fgTable then (0x1000 : UInt16) else 0) ||| (idx.toUInt16 <<< 4)
    let addr := base ||| (if attr &&& 0x80 != 0 then ((7 - off) &&& 7) else (off &&& 7)).toUInt16
    let lsb := vread n addr
    let lsb := if attr &&& 0x40 != 0 then flip lsb else lsb
    { n with fgAddr := addr, fgSh := n.fgSh.set! (dp * 2) lsb }
  else if n.dx &&& 7 == 7 then
    let msb := vread n (n.fgAddr + 8)
    let attr := n.fgData.get! (dp * 4 + 2)
    let msb := if attr &&& 0x40 != 0 then flip msb else msb
    { n with fgSh := n.fgSh.set! (dp * 2 + 1) msb,
             fgPos := n.fgPos.set! dp (n.fgData.get! (dp * 4 + 3)),
             fgAttr := n.fgAttr.set! dp attr,
             fgDp := n.fgDp + 1 }
  else n

/-- One iteration of `update_foreground_shifter`, for shifter window `i`. -/
@[inline] def updFgOne (n : Nes) (i : Nat) : Nes :=
  if n.fgPos.get! i > 0 then { n with fgPos := n.fgPos.set! i (n.fgPos.get! i - 1) }
  else
    let b0 := n.fgSh.get! (2 * i) <<< 1
    let b1 := n.fgSh.get! (2 * i + 1) <<< 1
    { n with fgSh := (n.fgSh.set! (2 * i) b0).set! (2 * i + 1) b1 }

/-- `update_foreground_shifter` (dots 2..256). -/
def updFg (n : Nes) : Nes :=
  if !n.fgOn then n else (List.range n.fgCountNext.toNat).foldl updFgOne n

/-- The sprite search of `blend_colors`: the first in-range sprite window with an opaque pixel. -/
def blendGo (n : Nes) : Nat → Nat → Option Nat
  | _, 0 => none
  | i, fuel + 1 =>
    if i >= n.fgCountNext.toNat then none
    else if n.fgPos.get! i == 0 &&
        ((n.fgSh.get! (2 * i) &&& 0x80) != 0 || (n.fgSh.get! (2 * i + 1) &&& 0x80) != 0) then some i
    else blendGo n (i + 1) fuel

/-- Side effect of `blend_colors` on `_status_sprite_zero_hit` (dots 1..256, visible lines). -/
def blend (n : Nes) : Nes :=
  if n.zeroHit || !n.zeroLine || !n.bgOn || !n.fgOn then n else
  if !n.rend && (n.v &&& 0x3FFF) >= 0x3F00 then n else
  let x := n.dx
  if !(x > 8 || n.bgLeft) || !(x > 8 || n.fgLeft) then n else
  let m : UInt16 := 0x8000 >>> n.fineX.toUInt16
  let bgOpaque := (n.bs0 &&& m) != 0 || (n.bs1 &&& m) != 0
  if !bgOpaque then n else
  if blendGo n 0 8 == some 0 then (if x != 256 then { n with zeroHit := true } else n) else n

def decayStep (n : Nes) : Nes :=
  let n := if n.dc0 > 0 then
      let d := n.dc0 - 1; { n with dc0 := d, decay := if d == 0 then n.decay &&& 0x3F else n.decay } else n
  let n := if n.dc1 > 0 then
      let d := n.dc1 - 1; { n with dc1 := d, decay := if d == 0 then n.decay &&& 0xDF else n.decay } else n
  if n.dc2 > 0 then
    let d := n.dc2 - 1; { n with dc2 := d, decay := if d == 0 then n.decay &&& 0xE0 else n.decay } else n

/-- The dot body of a visible line (`dy < 240`), in the order cynes applies it.  `x` is the dot
number after the increment, i.e. `1 .. 256`. -/
def dotVisible (n : Nes) : Nes :=
  let x := n.dx
  let n := if x < 257 || (x >= 321 && x < 337) then loadBg n else n
  let n := if x == 256 then incY n else if x == 257 then resetX n else n
  let n := if x >= 2 && x < 257 then updFg n else n
  let n := if x < 65 then clearFg n else if x < 257 then evalFg n else if x < 321 then loadFg n else n
  if x > 0 && x < 257 then blend n else n

/-- The dot body of the pre-render line (`dy = 261`). -/
def dotPrerender (n : Nes) : Nes :=
  let x := n.dx
  let n := if x == 1 then { n with vblank := false, nmiLine := false } else n
  let n := if x < 257 || (x >= 321 && x < 337) then loadBg n else n
  let n := if x == 256 then incY n
           else if x == 257 then resetX n
           else if x >= 280 && x < 305 then resetY n else n
  let n := if x > 1 then (if x < 257 then updFg n else if x < 321 then loadFg n else n) else n
  if n.rend && x == 339 && n.oddLatch then { n with dx := 340 } else n

/-- The PPU tail that runs on every dot: the `rendDelayed`/`rend` edge logic (with its OAM-address
increment side effect), the write delay (`t`→`v` copy) and the read delay countdown. -/
def tickCommon (n0 : Nes) : Nes :=
  let n := if n0.rendDelayed != n0.rend then
      (let m := { n0 with rendDelayed := n0.rend }
       if (m.dy < 240 || m.dy == 261) && !m.rendDelayed && m.dx >= 65 && m.dx <= 256 then
         { m with oamPtr := m.oamPtr + 1 }
       else m)
    else n0
  let n := if n.rend != (maskOn n) then { n with rend := maskOn n } else n
  let n := if n.wrDelay > 0 then
      (let m := { n with wrDelay := n.wrDelay - 1 }
       if m.wrDelay == 0 then { m with v := m.dv, t := m.dv } else m)
    else n
  if n.rdDelay > 0 then { n with rdDelay := n.rdDelay - 1 } else n

/-- The line-wrap dot (`dx > 339`): advance the line, run the frame counter / line-start resets. -/
def tickWrap (n : Nes) : Nes :=
  let n := { n with dx := 0, dy := n.dy + 1 }
  let n := if n.dy > 261 then decayStep { n with dy := 0, fgCount := 0, oddLatch := !n.oddLatch } else n
  let n := resetFg n
  let n := if n.dy == 261 then { n with overflow := false, zeroHit := false, fgSh := zeros 0x10 } else n
  tickCommon n

/-- The non-wrap dot: advance `dx`, then dispatch on the line.  The `(241, 1)` branch is the only
place the frame latch `frameReady` is ever set. -/
def tickNoWrap (n0 : Nes) : Nes :=
  let n := { n0 with dx := n0.dx + 1 }
  let n :=
    if n.dy < 240 then dotVisible n
    else if n.dy == 240 && n0.dx == 0 then n
    else if n.dy == 261 then dotPrerender n
    else if n0.dx == 0 && n.dy == 241 then
      (let m := if !n.preventVbl then { n with vblank := true, nmiLine := n.nmiLine || n.nmiEnable } else n
       { m with preventVbl := false, frameReady := true })
    else n
  tickCommon n

/-- `PPU::tick`: advance one dot.

Split into named sub-functions (`tickWrap`/`tickNoWrap`, `dotVisible`/`dotPrerender`,
`tickCommon`) purely for provability: the `Id.run do`/`let mut` form of the original has no
equation lemmas, so nothing can be proved about it.  The step order is cynes' — see the comments on
the sub-functions — and `lake build` + `python tools/difftest.py` pin the behaviour. -/
def tick (n : Nes) : Nes :=
  if n.dx > 339 then tickWrap n else tickNoWrap n

/-- CPU read of PPU register `r` (0..7). -/
def regRead (n : Nes) (r : UInt16) : Nes × UInt8 :=
  match r with
  | 2 =>
    let d := (n.decay &&& 0x1F) ||| (if n.overflow then 0x20 else 0) |||
             (if n.zeroHit then 0x40 else 0) ||| (if n.vblank then 0x80 else 0)
    ({ n with dc0 := 30, dc1 := 30, w := false, decay := d, vblank := false, nmiLine := false,
              preventVbl := n.preventVbl || (n.dy == 241 && n.dx == 0) }, d)
  | 4 =>
    let d := n.oam.get! n.oamPtr.toNat
    ({ n with dc0 := 30, dc1 := 30, dc2 := 30, decay := d }, d)
  | 7 =>
    if n.rdDelay != 0 then (n, n.decay) else
    let value := vread n n.v
    let n := if (n.v &&& 0x3FFF) >= 0x3F00 then
        { n with decay := (n.decay &&& 0xC0) ||| (value &&& 0x3F), dc0 := 30, dc2 := 30,
                 buf := vread n (n.v - 0x1000) }
      else { n with decay := n.buf, buf := value, dc0 := 30, dc1 := 30, dc2 := 30 }
    let n := if idle n then { n with v := (n.v + inc n) &&& 0x7FFF } else incY (incX n)
    ({ n with rdDelay := 6 }, n.decay)
  | _ => (n, n.decay)

/-- CPU write of PPU register `r` (0..7). -/
def regWrite (n : Nes) (r : UInt16) (val : UInt8) : Nes :=
  let n := { n with dc0 := 30, dc1 := 30, dc2 := 30, decay := val }
  match r with
  | 0 =>
    let nmiE := val &&& 0x80 != 0
    { n with t := (n.t &&& (0xF3FF : UInt16)) ||| ((val &&& 3).toUInt16 <<< 10),
             incMode := val &&& 0x04 != 0, fgTable := val &&& 0x08 != 0,
             bgTable := val &&& 0x10 != 0, fgLarge := val &&& 0x20 != 0, nmiEnable := nmiE,
             nmiLine := if !nmiE then false else if n.vblank then true else n.nmiLine }
  | 1 =>
    { n with gray := val &&& 1 != 0, bgLeft := val &&& 2 != 0, fgLeft := val &&& 4 != 0,
             bgOn := val &&& 8 != 0, fgOn := val &&& 0x10 != 0, emph := val >>> 5 }
  | 3 => { n with oamPtr := val }
  | 4 =>
    if idle n then
      let val := if n.oamPtr &&& 3 == 2 then val &&& 0xE3 else val
      { n with oam := n.oam.set! n.oamPtr.toNat val, oamPtr := n.oamPtr + 1 }
    else { n with oamPtr := n.oamPtr + 4 }
  | 5 =>
    if !n.w then
      { n with fineX := val &&& 7, t := (n.t &&& (0xFFE0 : UInt16)) ||| (val >>> 3).toUInt16, w := true }
    else
      { n with t := (n.t &&& (0x8C1F : UInt16)) ||| ((val &&& 0xF8).toUInt16 <<< 2) |||
                    ((val &&& 7).toUInt16 <<< 12), w := false }
  | 6 =>
    if !n.w then
      { n with t := (n.t &&& (0x00FF : UInt16)) ||| (val.toUInt16 <<< 8), w := true }
    else
      let t := (n.t &&& 0xFF00) ||| val.toUInt16
      { n with t, wrDelay := 3, dv := t, w := false }
  | 7 =>
    let n := if (n.v &&& 0x3FFF) >= 0x3F00 || idle n then vwrite n n.v val
             else vwrite n n.v (n.v &&& 0xFF).toUInt8
    if idle n then { n with v := (n.v + inc n) &&& 0x7FFF } else incY (incX n)
  | _ => n

end Ppu
end NesMario
