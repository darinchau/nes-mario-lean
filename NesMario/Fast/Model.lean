import NesMario.Machine

/-!
# Fast Lean model of the NES (T2) -- snapshot copy of `NesMario/{Machine,Ppu,Cpu,Nes}.lean`

This file starts as a mechanical copy of the cycle-exact model (see `tools/fast_gen.py`, which
regenerates it from the originals); the optimizations applied on top are documented in
`notes/34-fast-model.md`. The cycle-exact model remains the specification.
-/
/-! ## from NesMario/Machine.lean -/
/-!
# NES machine state (cycle-exact port of the cynes emulator, NROM only)

The whole machine is one flat structure so that Lean's reset/reuse turns every
`{ n with .. }` into an in-place update. Field names follow cynes (`src/{cpu,ppu,apu,nes}.cpp`);
see notes/31-cynes-timing-semantics.md. Not modelled (asserted unused by SMB, raise `fault`):
IRQs/APU frame counter (SMB never clears I), DMC (`$4015` bit 4), unofficial opcodes,
PRG-RAM reads, `$4015` reads. Rendering is reduced to what is observable by the CPU:
background/sprite pipelines exist only to decide sprite-0 hit and sprite overflow.
-/
namespace NesMario.Fast

namespace Flag
def C : UInt8 := 0x01
def Z : UInt8 := 0x02
def I : UInt8 := 0x04
def D : UInt8 := 0x08
def B : UInt8 := 0x10
def U : UInt8 := 0x20
def V : UInt8 := 0x40
def N : UInt8 := 0x80
end Flag

def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

/-- cynes `PALETTE_RAM_BOOT_VALUES`. -/
def palBoot : ByteArray := ByteArray.mk #[
  0x09, 0x01, 0x00, 0x01, 0x00, 0x02, 0x02, 0x0D, 0x08, 0x10, 0x08, 0x24, 0x00, 0x00, 0x04, 0x2C,
  0x09, 0x01, 0x34, 0x03, 0x00, 0x04, 0x00, 0x14, 0x08, 0x3A, 0x00, 0x02, 0x00, 0x20, 0x2C, 0x08]

structure Nes where
  -- CPU (`p` is cynes `_status`: B and U are never stored)
  a : UInt8 := 0
  x : UInt8 := 0
  y : UInt8 := 0
  s : UInt8 := 0
  p : UInt8 := 0
  pc : UInt16 := 0
  ta : UInt16 := 0
  rm : UInt8 := 0
  frozen : Bool := false
  nmiLine : Bool := false
  nmiEdge : Bool := false
  nmiDelay : Bool := false
  nmiShould : Bool := false
  /-- CPU cycles (bus accesses) since power-on. -/
  cyc : Nat := 0
  -- memories / bus
  ram : ByteArray := zeros 0x800
  oam : ByteArray := zeros 0x100
  vram : ByteArray := ntBoot
  /-- `$6000-$7FFF` PRG RAM (8 KiB), starting from the wheel's power-on fill. -/
  prgRam : ByteArray := prgRamBoot
  pal : ByteArray := palBoot
  prg : ByteArray
  chr : ByteArray
  openBus : UInt8 := 0
  pad1 : UInt8 := 0
  pad2 : UInt8 := 0
  sh1 : UInt8 := 0
  sh2 : UInt8 := 0
  -- APU (only the cycle-parity latch and OAM DMA)
  apuLatch : Bool := false
  dmaPending : Bool := false
  dmaPage : UInt8 := 0
  -- PPU
  dx : UInt16 := 0
  dy : UInt16 := 0
  frameReady : Bool := false
  rend : Bool := false
  rendDelayed : Bool := false
  preventVbl : Bool := false
  incMode : Bool := false
  fgTable : Bool := false
  bgTable : Bool := false
  fgLarge : Bool := false
  nmiEnable : Bool := false
  gray : Bool := false
  bgLeft : Bool := false
  fgLeft : Bool := false
  bgOn : Bool := false
  fgOn : Bool := false
  emph : UInt8 := 0
  overflow : Bool := false
  zeroHit : Bool := false
  vblank : Bool := false
  decay : UInt8 := 0
  dc0 : UInt8 := 0
  dc1 : UInt8 := 0
  dc2 : UInt8 := 0
  /-- cynes `PPU::_latch_cycle`: odd-frame toggle. -/
  oddLatch : Bool := false
  w : Bool := false
  t : UInt16 := 0
  v : UInt16 := 0
  dv : UInt16 := 0
  fineX : UInt8 := 0
  rdDelay : UInt8 := 0
  wrDelay : UInt8 := 0
  buf : UInt8 := 0
  bd0 : UInt8 := 0
  bd1 : UInt8 := 0
  bd2 : UInt8 := 0
  bd3 : UInt8 := 0
  bs0 : UInt16 := 0
  bs1 : UInt16 := 0
  bs2 : UInt16 := 0
  bs3 : UInt16 := 0
  fgData : ByteArray := zeros 0x20
  fgSh : ByteArray := zeros 0x10
  fgAttr : ByteArray := zeros 8
  fgPos : ByteArray := zeros 8
  fgDp : UInt8 := 0
  fgCount : UInt8 := 0
  fgCountNext : UInt8 := 0
  oamPtr : UInt8 := 0
  fgRdDelay : UInt8 := 0
  fgAddr : UInt16 := 0
  zeroLine : Bool := false
  zeroShould : Bool := false
  /-- Fast model: analytic visible-line skip enabled (see `Ppu.lineSetup`). -/
  fastOK : Bool := true
  /-- Fast model: current visible line is skipped (its exact dots are pure bookkeeping). -/
  fastLine : Bool := false
  /-- Fast model: sprite 0 was in range on the previous line => keep this line exact. -/
  prevZero : Bool := false
  /-- Fast model: `v` at the start of the current skipped line. -/
  fastV : UInt16 := 0
  /-- Diagnostics: number of visible lines skipped (fast) resp. simulated exactly. -/
  nFastLine : Nat := 0
  nSlowLine : Nat := 0
  /-- 0 = LOAD_SECONDARY_OAM, 1 = INCREMENT_POINTER, 2 = IDLE. -/
  evalStep : UInt8 := 0
  fault : Option String := none
  deriving Inhabited

def Nes.setFault (n : Nes) (msg : String) : Nes :=
  { n with fault := n.fault <|> some msg, frozen := true }

/-- Parse an iNES image (mapper 0, 32 KiB PRG, 8 KiB CHR-ROM, vertical mirroring). -/
def Nes.ofINes (rom : ByteArray) : Except String Nes := do
  if rom.size < 16 then throw "iNES: too short"
  unless rom.get! 0 == 0x4E && rom.get! 1 == 0x45 && rom.get! 2 == 0x53 && rom.get! 3 == 0x1A do
    throw "iNES: bad magic"
  let nPrg := (rom.get! 4).toNat
  let nChr := (rom.get! 5).toNat
  let mapper := ((rom.get! 6) >>> 4) ||| ((rom.get! 7) &&& 0xF0)
  unless mapper == 0 && nPrg == 2 && nChr == 1 && (rom.get! 6) &&& 0x0F == 1 do
    throw s!"iNES: only NROM-256 / vertical mirroring supported"
  let prg := rom.extract 16 (16 + 0x8000)
  let chr := rom.extract (16 + 0x8000) (16 + 0xA000)
  return { prg, chr }

end NesMario.Fast


/-! ## from NesMario/Ppu.lean -/
/-!
# PPU (dot-exact port of cynes `ppu.cpp`, CPU-observable behaviour only)

Pixels are not produced: `blend` only computes the sprite-0-hit side effect. Everything that
can influence CPU-visible state (vblank/NMI timing, sprite-0 hit, sprite overflow, `v`/`t`,
OAM pointer, read buffer, open-bus decay) follows cynes line by line.
-/
namespace NesMario.Fast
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

/-- `load_background_shifters` (including `update_background_shifters`). -/
def loadBg (n : Nes) : Nes :=
  let n := if maskOn n then
      { n with bs0 := n.bs0 <<< 1, bs1 := n.bs1 <<< 1, bs2 := n.bs2 <<< 1, bs3 := n.bs3 <<< 1 }
    else n
  if !n.rend then n else
  match n.dx &&& 7 with
  | 1 =>
    { n with
      bs0 := (n.bs0 &&& 0xFF00) ||| n.bd2.toUInt16
      bs1 := (n.bs1 &&& 0xFF00) ||| n.bd3.toUInt16
      bs2 := (n.bs2 &&& 0xFF00) ||| (if n.bd1 &&& 1 != 0 then 0xFF else 0)
      bs3 := (n.bs3 &&& 0xFF00) ||| (if n.bd1 &&& 2 != 0 then 0xFF else 0)
      bd0 := vread n (0x2000 ||| (n.v &&& 0x0FFF)) }
  | 3 =>
    let a : UInt16 := (0x23C0 : UInt16) ||| (n.v &&& (0x0C00 : UInt16)) ||| ((n.v >>> 4) &&& (0x38 : UInt16)) ||| ((n.v >>> 2) &&& (0x07 : UInt16))
    let b := vread n a
    let b := if n.v &&& 0x0040 != 0 then b >>> 4 else b
    let b := if n.v &&& 0x0002 != 0 then b >>> 2 else b
    { n with bd1 := b &&& 3 }
  | 5 =>
    let a := (if n.bgTable then (0x1000 : UInt16) else 0) ||| (n.bd0.toUInt16 <<< 4) ||| (n.v >>> 12)
    { n with bd2 := vread n a }
  | 7 =>
    let a := (if n.bgTable then (0x1000 : UInt16) else 0) ||| (n.bd0.toUInt16 <<< 4) ||| (n.v >>> 12)
    { n with bd3 := vread n (a + 8) }
  | 0 => incX n
  | _ => n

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

/-- Number of sprites `evalFg` would find in range for the current line (0..16). -/
def spritesInRange (n : Nes) : Nat := Id.run do
  let size : UInt16 := if n.fgLarge then 16 else 8
  let dy := n.dy
  let mut c := 0
  for g in [0:16] do
    let sy := (n.oam.get! (4 * g)).toUInt16
    if dy >= sy && dy - sy < size then c := c + 1
  return c

/-- Fast model: line-start decision + analytic scroll advance.

Called at the first dot of every line (the `dx > 339` wrap). A line is *skipped* ("fast") when

* `fastOK` (global switch), `dy < 240`, rendering is on, and
* at most 8 sprites are in range for this line (`spritesInRange < 9`), so the secondary-OAM
  scan cannot raise `overflow` ($2002 bit 5), and
* sprite 0 is in range neither for this line nor for the previous one (so this line's
  `zeroLine` is `false`), and `fgRdDelay = 0` (no overflow scan in flight from earlier lines).

Under those preconditions nothing the CPU can observe changes during dots 1..340 of the line:

* `evalFg` may advance `oamPtr`/`fgCount`/`fgData`, but `resetFg` re-zeroes all three at the
  next line start (and `lineSetup` re-zeroes `oamPtr`), `zeroShould` stays `false` either way
  (sprite 0 not in range), and `overflow` is unreachable with at most 8 sprites in range.
* `blend` cannot set `zeroHit` (`zeroLine = zeroShould(prev line) = false`).
* `loadBg`/`loadFg`/`updFg`/`clearFg` only write the shifter/palette-latch/`fgData` scratch
  state (`bs*`, `bd*`, `fgSh`, `fgPos`, `fgAttr`, `fgData`), which is read *only* by `blend` and
  `loadBg` itself — and `blend` on the next line requires `zeroLine`, i.e. sprite 0 in range on
  this line (excluded). `bd1` crossing into the next line only feeds `bs2`/`bs3` (palette), so
  it is harmless for the same reason.
* the only other per-dot effect is the horizontal/vertical scroll advance, which touches `v`
  only (`incX` at the phase-0 dots 8,16,...,256,328, `incY` at dot 256, `resetX` at dot 257).
  So `v` is *not* advanced while the line is skipped: `v` keeps the line-start value in `fastV`
  and any CPU access that can observe it (`$2006`/`$2007`/`$2005`, not `$2002`) first replays
  the line's scroll arithmetic up to the current dot (`materialize`), after which the line
  continues on the exact path. -/
def lineSetup (n : Nes) : Nes := Id.run do
  let zero := inRange n (n.oam.get! 0)
  let prev := n.prevZero
  let mut n := { n with prevZero := zero }
  if n.fastOK && n.dy < 240 && n.rend && !prev && !zero && n.fgRdDelay == 0 &&
      spritesInRange n < 9 then
    n := { n with fastLine := true, oamPtr := 0, fastV := n.v, nFastLine := n.nFastLine + 1 }
  else if n.dy < 240 then
    n := { n with fastLine := false, nSlowLine := n.nSlowLine + 1 }
  else
    n := { n with fastLine := false }
  return n

/-- Fast model: replay the skipped line's scroll arithmetic from `fastV` through dot `upto`.

The exact model advances `v` via `loadBg` at every dot with `x % 8 == 0` where `loadBg` is
called (`x < 257` or `321 <= x < 337`), i.e. dots 8,16,...,256 and 328, plus `incY` at dot 256
and `resetX` at dot 257 (in that order within the dot). -/
def lineV (n : Nes) (upto : UInt16) : Nes := Id.run do
  let mut n := { n with v := n.fastV }
  for i in [1:33] do
    if upto >= (8 * i).toUInt16 then n := incX n
  if upto >= 256 then n := incY n
  if upto >= 257 then n := resetX n
  if upto >= 328 then n := incX n
  return n

/-- Fast model: bring a skipped line back to the exact path at the current dot. -/
def materialize (n : Nes) : Nes :=
  if !n.fastLine then n else { lineV n n.dx with fastLine := false }

/-- One `evalFg` invocation, without the dot/rendering guard (used by `evalLine`). -/
def evalOnce (n : Nes) : Nes :=
  match n.evalStep with
  | 0 =>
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
  | 1 =>
    if n.fgRdDelay != 0 then { n with fgRdDelay := n.fgRdDelay - 1 } else
    if inRange n (n.oam.get! n.oamPtr.toNat) then
      { n with overflow := true, oamPtr := n.oamPtr + 1, fgRdDelay := 3 }
    else
      let low := (n.oamPtr + 1) &&& 3
      let p := (n.oamPtr + 4) &&& 0xFC
      { n with oamPtr := p ||| low, evalStep := if p == 0 then 2 else n.evalStep }
  | _ => { n with oamPtr := 0 }

/-- `fetch_foreground_data` (secondary-OAM sprite evaluation, dots 65..256). -/
def evalFg (n : Nes) : Nes :=
  if n.dx % 2 != 0 || !n.rend then n else evalOnce n

@[inline] def flip (b : UInt8) : UInt8 :=
  let b := ((b &&& 0xF0) >>> 4) ||| ((b &&& 0x0F) <<< 4)
  let b := ((b &&& 0xCC) >>> 2) ||| ((b &&& 0x33) <<< 2)
  ((b &&& 0xAA) >>> 1) ||| ((b &&& 0x55) <<< 1)

/-- `load_foreground_shifter` (sprite pattern fetches, dots 257..320). -/
def loadFg (n : Nes) : Nes :=
  if !n.rend then n else
  let n := { n with oamPtr := 0, fgDp := if n.dx == 257 then 0 else n.fgDp }
  let dp := n.fgDp.toNat
  match (n.dx &&& 7 : UInt16) with
  | 5 =>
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
  | 7 =>
    let msb := vread n (n.fgAddr + 8)
    let attr := n.fgData.get! (dp * 4 + 2)
    let msb := if attr &&& 0x40 != 0 then flip msb else msb
    { n with fgSh := n.fgSh.set! (dp * 2 + 1) msb,
             fgPos := n.fgPos.set! dp (n.fgData.get! (dp * 4 + 3)),
             fgAttr := n.fgAttr.set! dp attr,
             fgDp := n.fgDp + 1 }
  | _ => n

/-- `update_foreground_shifter` (dots 2..256). -/
def updFg (n : Nes) : Nes := Id.run do
  if !n.fgOn then return n
  let mut n := n
  for i in [0:n.fgCountNext.toNat] do
    let pos := n.fgPos.get! i
    if pos > 0 then
      n := { n with fgPos := n.fgPos.set! i (pos - 1) }
    else
      n := { n with fgSh := (n.fgSh.set! (2 * i) (n.fgSh.get! (2 * i) <<< 1)).set! (2 * i + 1)
                                (n.fgSh.get! (2 * i + 1) <<< 1) }
  return n

/-- Side effect of `blend_colors` on `_status_sprite_zero_hit` (dots 1..256, visible lines). -/
def blend (n : Nes) : Nes :=
  if n.zeroHit || !n.zeroLine || !n.bgOn || !n.fgOn then n else
  if !n.rend && (n.v &&& 0x3FFF) >= 0x3F00 then n else
  let x := n.dx
  if !(x > 8 || n.bgLeft) || !(x > 8 || n.fgLeft) then n else
  let m : UInt16 := 0x8000 >>> n.fineX.toUInt16
  let bgOpaque := (n.bs0 &&& m) != 0 || (n.bs1 &&& m) != 0
  if !bgOpaque then n else
  -- first sprite with position 0 and an opaque pixel
  let rec go (i : Nat) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if i >= n.fgCountNext.toNat then none
      else if n.fgPos.get! i == 0 &&
          ((n.fgSh.get! (2 * i) &&& 0x80) != 0 || (n.fgSh.get! (2 * i + 1) &&& 0x80) != 0) then some i
      else go (i + 1) fuel
  match go 0 8 with
  | some 0 => if x != 256 then { n with zeroHit := true } else n
  | _ => n

def decayStep (n : Nes) : Nes :=
  let n := if n.dc0 > 0 then
      let d := n.dc0 - 1; { n with dc0 := d, decay := if d == 0 then n.decay &&& 0x3F else n.decay } else n
  let n := if n.dc1 > 0 then
      let d := n.dc1 - 1; { n with dc1 := d, decay := if d == 0 then n.decay &&& 0xDF else n.decay } else n
  if n.dc2 > 0 then
    let d := n.dc2 - 1; { n with dc2 := d, decay := if d == 0 then n.decay &&& 0xE0 else n.decay } else n

/-- `PPU::tick`: advance one dot. -/
def tick (n : Nes) : Nes := Id.run do
  let mut n := n
  if n.dx > 339 then
    if n.fastLine then n := lineV n 340
    n := { n with dx := 0, dy := n.dy + 1 }
    if n.dy > 261 then
      n := decayStep { n with dy := 0, fgCount := 0, oddLatch := !n.oddLatch }
    n := resetFg n
    n := lineSetup n
    if n.dy == 261 then
      n := { n with overflow := false, zeroHit := false, fgSh := zeros 0x10 }
  else
    n := { n with dx := n.dx + 1 }
    let x := n.dx
    let y := n.dy
    if y < 240 then
      if !n.fastLine then
        if x < 257 || (x >= 321 && x < 337) then n := loadBg n
        if x == 256 then n := incY n
        else if x == 257 then n := resetX n
        if x >= 2 && x < 257 then n := updFg n
        if x < 65 then n := clearFg n
        else if x < 257 then n := evalFg n
        else if x < 321 then n := loadFg n
        if x > 0 && x < 257 then n := blend n
    else if y == 240 && x == 1 then
      pure ()
    else if y == 261 then
      if x == 1 then n := { n with vblank := false, nmiLine := false }
      if x < 257 || (x >= 321 && x < 337) then n := loadBg n
      if x == 256 then n := incY n
      else if x == 257 then n := resetX n
      else if x >= 280 && x < 305 then n := resetY n
      if x > 1 then
        if x < 257 then n := updFg n
        else if x < 321 then n := loadFg n
      if n.rend && x == 339 && n.oddLatch then n := { n with dx := 340 }
    else if x == 1 && y == 241 then
      if !n.preventVbl then
        n := { n with vblank := true, nmiLine := n.nmiLine || n.nmiEnable }
      n := { n with preventVbl := false, frameReady := true }
  if n.rendDelayed != n.rend then
    n := { n with rendDelayed := n.rend }
    if (n.dy < 240 || n.dy == 261) && !n.rendDelayed && n.dx >= 65 && n.dx <= 256 then
      n := { n with oamPtr := n.oamPtr + 1 }
  let r := maskOn n
  if n.rend != r then n := { n with rend := r }
  if n.wrDelay > 0 then
    n := { n with wrDelay := n.wrDelay - 1 }
    if n.wrDelay == 0 then n := { n with v := n.dv, t := n.dv }
  if n.rdDelay > 0 then n := { n with rdDelay := n.rdDelay - 1 }
  return n

/-- CPU read of PPU register `r` (0..7). -/
def regRead (n : Nes) (r : UInt16) : Nes × UInt8 :=
  -- `$2004` exposes `oamPtr`, whose exact value depends on the skipped per-dot work.
  if n.fastLine && r == 4 then
    (n.setFault s!"$2004 read during a fast line (line {n.dy}, dot {n.dx})", n.decay)
  else
  -- everything else is exact: `$2002` does not read `v`; `$2007` does, so materialize first.
  let n := if r == 4 then n else materialize n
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
  if n.fastLine && (r == 3 || r == 4) then
    n.setFault s!"$${2000 + r} write during a fast line (line {n.dy}, dot {n.dx})"
  else
  let n := materialize n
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
end NesMario.Fast


/-! ## from NesMario/Cpu.lean -/
/-!
# Bus + 6502 core (bus-access-exact port of cynes `nes.cpp` / `cpu.cpp` / `apu.cpp` DMA)

Every CPU bus access is one CPU cycle: APU latch toggle (+ pending OAM DMA before reads),
two PPU dots, the access, one PPU dot, NMI poll. Addressing modes and instructions perform
exactly the dummy reads/writes cynes performs, so register side effects (`$2002`, `$2007`,
`$4016`) and NMI timing match.
-/
namespace NesMario.Fast
open Flag

@[inline] def setFlag (p f : UInt8) (b : Bool) : UInt8 := if b then p ||| f else p &&& ~~~f
@[inline] def setNZ (p v : UInt8) : UInt8 :=
  setFlag (setFlag p Z (v == 0)) N (v &&& 0x80 != 0)

/-- `CPU::poll` (IRQ lines are never asserted with I set; not modelled). -/
@[inline] def poll (n : Nes) : Nes :=
  let sh := n.nmiShould || (!n.nmiEdge && n.nmiLine)
  { n with nmiDelay := n.nmiShould, nmiShould := sh, nmiEdge := n.nmiLine }

@[inline] def apuTick (n : Nes) : Nes := { n with apuLatch := !n.apuLatch, cyc := n.cyc + 1 }

/-- `NES::read_cpu` (no timing). -/
def readCpu (n : Nes) (a : UInt16) : Nes × UInt8 :=
  if a < 0x2000 then (n, n.ram.get! (a &&& 0x7FF).toNat)
  else if a < 0x4000 then Ppu.regRead n (a &&& 7)
  else if a == 0x4016 then ({ n with sh1 := n.sh1 <<< 1 }, ((n.openBus &&& (0xE0 : UInt8)) ||| (n.sh1 >>> 7) : UInt8))
  else if a == 0x4017 then ({ n with sh2 := n.sh2 <<< 1 }, ((n.openBus &&& (0xE0 : UInt8)) ||| (n.sh2 >>> 7) : UInt8))
  else if a == 0x4015 then (n.setFault "read $4015 (APU status not modelled)", n.openBus)
  else if a >= 0x8000 then (n, n.prg.get! (a - 0x8000).toNat)
  else if a >= 0x6000 then (n, n.prgRam.get! (a - 0x6000).toNat)
  else (n, n.openBus)

/-- `NES::write_cpu` (no timing). -/
def writeCpu (n : Nes) (a : UInt16) (v : UInt8) : Nes :=
  let n := { n with openBus := v }
  if a < 0x2000 then { n with ram := n.ram.set! (a &&& 0x7FF).toNat v }
  else if a < 0x4000 then Ppu.regWrite n (a &&& 7) v
  else if a == 0x4016 then (if v &&& 1 == 0 then { n with sh1 := n.pad1, sh2 := n.pad2 } else n)
  else if a == 0x4014 then { n with dmaPending := true, dmaPage := v }
  else if a == 0x4015 then (if v &&& 0x10 != 0 then n.setFault "DMC enabled (not modelled)" else n)
  else if a >= 0x6000 && a < 0x8000 then { n with prgRam := n.prgRam.set! (a - 0x6000).toNat v }
  else n

/-- Fast model: can dots be collapsed? On a skipped (`fastLine`) line, while no write/read delay
is pending and the render flags are already settled, the only per-dot effect in `Ppu.tick` is
`dx := dx + 1`: the visible-line pipeline is guarded by `!fastLine`, the `dx > 339` wrap needs
`dx >= 340`, and the `rendDelayed`/`maskOn`/`wrDelay`/`rdDelay` updates are all no-ops under the
guard. So `advanceK` == `K` exact ticks inside the guard, and falls back to the exact dots. -/
@[inline] def canSkipDots (n : Nes) (k : UInt16) : Bool :=
  n.fastLine && n.dx + k <= 339 && n.rendDelayed == n.rend && n.wrDelay == 0 && n.rdDelay == 0 &&
    Ppu.maskOn n == n.rend

@[inline] def advance1 (n : Nes) : Nes :=
  if canSkipDots n 1 then { n with dx := n.dx + 1 } else Ppu.tick n

@[inline] def advance2 (n : Nes) : Nes :=
  if canSkipDots n 2 then { n with dx := n.dx + 2 } else Ppu.tick (Ppu.tick n)

@[inline] def advance3 (n : Nes) : Nes :=
  if canSkipDots n 3 then { n with dx := n.dx + 3 } else Ppu.tick (Ppu.tick (Ppu.tick n))

@[inline] def ppu3pre (n : Nes) : Nes := advance2 n

@[inline] def rawRead (n : Nes) (a : UInt16) : Nes × UInt8 :=
  let (n, v) := readCpu (ppu3pre (apuTick n)) a
  (poll (advance1 { n with openBus := v }), v)

@[inline] def rawWrite (n : Nes) (a : UInt16) (v : UInt8) : Nes :=
  poll (advance1 (writeCpu (ppu3pre (apuTick n)) a v))

@[inline] def rawDummy (n : Nes) : Nes := poll (advance3 (apuTick n))

/-- `APU::perform_pending_dma`: 1-2 alignment cycles + 256 read/write pairs. -/
def dma (n : Nes) : Nes := Id.run do
  let mut n := { n with dmaPending := false }
  if !n.apuLatch then n := rawDummy n
  n := rawDummy n
  let base := n.dmaPage.toUInt16 <<< 8
  for i in [0:256] do
    let (n', v) := rawRead n (base + i.toUInt16)
    n := rawWrite n' 0x2004 v
  return n

/-- `NES::read`. -/
@[inline] def busRead (n : Nes) (a : UInt16) : Nes × UInt8 :=
  rawRead (if n.dmaPending then dma n else n) a

/-- `NES::dummy_read`. -/
@[inline] def dummyRead (n : Nes) : Nes := rawDummy (if n.dmaPending then dma n else n)

abbrev M := StateM Nes

@[inline] def rd (a : UInt16) : M UInt8 := modifyGet fun n => let (n, v) := busRead n a; (v, n)
@[inline] def wr (a : UInt16) (v : UInt8) : M Unit := modify fun n => rawWrite n a v
@[inline] def fault (msg : String) : M Unit := modify fun n => n.setFault msg

@[inline] def fetch : M UInt8 := do
  let pc ← modifyGet fun n => (n.pc, { n with pc := n.pc + 1 })
  rd pc
@[inline] def setTa (a : UInt16) : M Unit := modify fun n => { n with ta := a }
@[inline] def setRm (v : UInt8) : M Unit := modify fun n => { n with rm := v }
@[inline] def rdM (a : UInt16) : M Unit := do setRm (← rd a)
@[inline] def getTa : M UInt16 := return (← get).ta

-- Addressing modes (cynes `addr_*`).
inductive Mode
  | abr | abw | acc | axm | axr | axw | aym | ayr | ayw | imm | imp | ind | ixr | ixw | iym | iyr
  | iyw | rel | zpr | zpw | zxr | zxw | zyr | zyw
  deriving Repr, BEq, Inhabited

def mAbw : M Unit := do
  let lo ← fetch; let hi ← fetch
  setTa (lo.toUInt16 ||| (hi.toUInt16 <<< 8))

/-- `addr_axr`/`addr_axw` (and Y variants): `fix` = perform the second read when crossing. -/
def mAbsIdx (i : UInt8) (fix : Bool) : M Unit := do
  let lo ← fetch
  let tr : UInt16 := lo.toUInt16 + i.toUInt16
  let hi ← fetch
  let ta : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
  rdM ta
  if tr &&& 0xFF00 != 0 then
    setTa (ta + 0x100)
    if fix then rdM (ta + 0x100)
  else setTa ta

def mIxw : M Unit := do
  let p ← fetch
  rdM p.toUInt16
  let p := p + (← get).x
  let lo ← rd p.toUInt16
  let hi ← rd (p + 1).toUInt16
  setTa (lo.toUInt16 ||| (hi.toUInt16 <<< 8))

def mIy (fix : Bool) : M Unit := do
  let p ← fetch
  let lo ← rd p.toUInt16
  let tr : UInt16 := lo.toUInt16 + (← get).y.toUInt16
  let hi ← rd (p + 1).toUInt16
  let ta : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
  rdM ta
  if tr &&& 0xFF00 != 0 then
    setTa (ta + 0x100)
    if fix then rdM (ta + 0x100)
  else setTa ta

def mZi (i : UInt8) : M Unit := do
  let z ← fetch
  rdM z.toUInt16
  setTa (z + i).toUInt16

def addr (m : Mode) : M Unit := do
  match m with
  | .imp | .acc => rdM (← get).pc
  | .imm => setRm (← fetch)
  | .abw => mAbw
  | .abr => mAbw; rdM (← getTa)
  | .axr => mAbsIdx (← get).x true
  | .axw => mAbsIdx (← get).x false
  | .axm => mAbsIdx (← get).x false; rdM (← getTa)
  | .ayr => mAbsIdx (← get).y true
  | .ayw => mAbsIdx (← get).y false
  | .aym => mAbsIdx (← get).y false; rdM (← getTa)
  | .ixw => mIxw
  | .ixr => mIxw; rdM (← getTa)
  | .iyr => mIy true
  | .iyw => mIy false
  | .iym => mIy false; rdM (← getTa)
  | .zpw => setTa (← fetch).toUInt16
  | .zpr => setTa (← fetch).toUInt16; rdM (← getTa)
  | .zxw => mZi (← get).x
  | .zxr => mZi (← get).x; rdM (← getTa)
  | .zyw => mZi (← get).y
  | .zyr => mZi (← get).y; rdM (← getTa)
  | .rel =>
    let o ← fetch
    setTa (if o &&& 0x80 != 0 then o.toUInt16 ||| 0xFF00 else o.toUInt16)
  | .ind =>
    let lo ← fetch; let hi ← fetch
    let ptr := lo.toUInt16 ||| (hi.toUInt16 <<< 8)
    let l ← rd ptr
    let h ← rd (if ptr &&& 0xFF == 0xFF then ptr &&& 0xFF00 else ptr + 1)
    setTa (l.toUInt16 ||| (h.toUInt16 <<< 8))

/-- Official mnemonics; `AAL/LAR/RAL/RAR` are the accumulator forms of ASL/LSR/ROL/ROR. -/
inductive Mn
  | AAL | ADC | AND | ASL | BCC | BCS | BEQ | BIT | BMI | BNE | BPL | BRK | BVC | BVS | CLC | CLD
  | CLI | CLV | CMP | CPX | CPY | DEC | DEX | DEY | EOR | ILL | INC | INX | INY | JMP | JSR | LAR
  | LDA | LDX | LDY | LSR | NOP | ORA | PHA | PHP | PLA | PLP | RAL | RAR | ROL | ROR | RTI | RTS
  | SBC | SEC | SED | SEI | STA | STX | STY | TAX | TAY | TSX | TXA | TXS | TYA
  deriving Repr, BEq, Inhabited

/-- Decode table generated from cynes `ADDRESSING_MODES`/`INSTRUCTIONS` (official opcodes only;
the addressing mode of unofficial entries is kept for reference). -/
def opTable : Array (Mn × Mode) := #[
    (.BRK, .imp), (.ORA, .ixr), (.ILL, .acc), (.ILL, .ixr), (.ILL, .zpr), (.ORA, .zpr), (.ASL, .zpr), (.ILL, .zpr),
    (.PHP, .imp), (.ORA, .imm), (.AAL, .acc), (.ILL, .imm), (.ILL, .abr), (.ORA, .abr), (.ASL, .abr), (.ILL, .abr),
    (.BPL, .rel), (.ORA, .iyr), (.ILL, .acc), (.ILL, .iym), (.ILL, .zxr), (.ORA, .zxr), (.ASL, .zxr), (.ILL, .zxr),
    (.CLC, .imp), (.ORA, .ayr), (.ILL, .imp), (.ILL, .aym), (.ILL, .axr), (.ORA, .axr), (.ASL, .axm), (.ILL, .axm),
    (.JSR, .abw), (.AND, .ixr), (.ILL, .acc), (.ILL, .ixr), (.BIT, .zpr), (.AND, .zpr), (.ROL, .zpr), (.ILL, .zpr),
    (.PLP, .imp), (.AND, .imm), (.RAL, .acc), (.ILL, .imm), (.BIT, .abr), (.AND, .abr), (.ROL, .abr), (.ILL, .abr),
    (.BMI, .rel), (.AND, .iyr), (.ILL, .acc), (.ILL, .iym), (.ILL, .zxr), (.AND, .zxr), (.ROL, .zxr), (.ILL, .zxr),
    (.SEC, .imp), (.AND, .ayr), (.ILL, .imp), (.ILL, .aym), (.ILL, .axr), (.AND, .axr), (.ROL, .axm), (.ILL, .axm),
    (.RTI, .imp), (.EOR, .ixr), (.ILL, .acc), (.ILL, .ixr), (.ILL, .zpr), (.EOR, .zpr), (.LSR, .zpr), (.ILL, .zpr),
    (.PHA, .imp), (.EOR, .imm), (.LAR, .acc), (.ILL, .imm), (.JMP, .abw), (.EOR, .abr), (.LSR, .abr), (.ILL, .abr),
    (.BVC, .rel), (.EOR, .iyr), (.ILL, .acc), (.ILL, .iym), (.ILL, .zxr), (.EOR, .zxr), (.LSR, .zxr), (.ILL, .zxr),
    (.CLI, .imp), (.EOR, .ayr), (.ILL, .imp), (.ILL, .aym), (.ILL, .axr), (.EOR, .axr), (.LSR, .axm), (.ILL, .axm),
    (.RTS, .imp), (.ADC, .ixr), (.ILL, .acc), (.ILL, .ixr), (.ILL, .zpr), (.ADC, .zpr), (.ROR, .zpr), (.ILL, .zpr),
    (.PLA, .imp), (.ADC, .imm), (.RAR, .acc), (.ILL, .imm), (.JMP, .ind), (.ADC, .abr), (.ROR, .abr), (.ILL, .abr),
    (.BVS, .rel), (.ADC, .iyr), (.ILL, .acc), (.ILL, .iym), (.ILL, .zxr), (.ADC, .zxr), (.ROR, .zxr), (.ILL, .zxr),
    (.SEI, .imp), (.ADC, .ayr), (.ILL, .imp), (.ILL, .aym), (.ILL, .axr), (.ADC, .axr), (.ROR, .axm), (.ILL, .axm),
    (.ILL, .imm), (.STA, .ixw), (.ILL, .imm), (.ILL, .ixw), (.STY, .zpw), (.STA, .zpw), (.STX, .zpw), (.ILL, .zpw),
    (.DEY, .imp), (.ILL, .imm), (.TXA, .imp), (.ILL, .imm), (.STY, .abw), (.STA, .abw), (.STX, .abw), (.ILL, .abw),
    (.BCC, .rel), (.STA, .iyw), (.ILL, .acc), (.ILL, .iyw), (.STY, .zxw), (.STA, .zxw), (.STX, .zyw), (.ILL, .zyw),
    (.TYA, .imp), (.STA, .ayw), (.TXS, .imp), (.ILL, .ayw), (.ILL, .axw), (.STA, .axw), (.ILL, .ayw), (.ILL, .ayw),
    (.LDY, .imm), (.LDA, .ixr), (.LDX, .imm), (.ILL, .ixr), (.LDY, .zpr), (.LDA, .zpr), (.LDX, .zpr), (.ILL, .zpr),
    (.TAY, .imp), (.LDA, .imm), (.TAX, .imp), (.ILL, .imm), (.LDY, .abr), (.LDA, .abr), (.LDX, .abr), (.ILL, .abr),
    (.BCS, .rel), (.LDA, .iyr), (.ILL, .acc), (.ILL, .iyr), (.LDY, .zxr), (.LDA, .zxr), (.LDX, .zyr), (.ILL, .zyr),
    (.CLV, .imp), (.LDA, .ayr), (.TSX, .imp), (.ILL, .ayr), (.LDY, .axr), (.LDA, .axr), (.LDX, .ayr), (.ILL, .ayr),
    (.CPY, .imm), (.CMP, .ixr), (.ILL, .imm), (.ILL, .ixr), (.CPY, .zpr), (.CMP, .zpr), (.DEC, .zpr), (.ILL, .zpr),
    (.INY, .imp), (.CMP, .imm), (.DEX, .imp), (.ILL, .imm), (.CPY, .abr), (.CMP, .abr), (.DEC, .abr), (.ILL, .abr),
    (.BNE, .rel), (.CMP, .iyr), (.ILL, .acc), (.ILL, .iym), (.ILL, .zxr), (.CMP, .zxr), (.DEC, .zxr), (.ILL, .zxr),
    (.CLD, .imp), (.CMP, .ayr), (.ILL, .imp), (.ILL, .aym), (.ILL, .axr), (.CMP, .axr), (.DEC, .axm), (.ILL, .axm),
    (.CPX, .imm), (.SBC, .ixr), (.ILL, .imm), (.ILL, .ixr), (.CPX, .zpr), (.SBC, .zpr), (.INC, .zpr), (.ILL, .zpr),
    (.INX, .imp), (.SBC, .imm), (.NOP, .imp), (.ILL, .imm), (.CPX, .abr), (.SBC, .abr), (.INC, .abr), (.ILL, .abr),
    (.BEQ, .rel), (.SBC, .iyr), (.ILL, .acc), (.ILL, .iym), (.ILL, .zxr), (.SBC, .zxr), (.INC, .zxr), (.ILL, .zxr),
    (.SED, .imp), (.SBC, .ayr), (.ILL, .imp), (.ILL, .aym), (.ILL, .axr), (.SBC, .axr), (.INC, .axm), (.ILL, .axm)
]

@[inline] def push (v : UInt8) : M Unit := do
  let s ← modifyGet fun n => (n.s, { n with s := n.s - 1 })
  wr (0x100 ||| s.toUInt16) v

@[inline] def modP (f : UInt8 → UInt8) : M Unit := modify fun n => { n with p := f n.p }
@[inline] def flag (f : UInt8) : M Bool := return (← get).p &&& f != 0
@[inline] def setA (v : UInt8) : M Unit := modify fun n => { n with a := v, p := setNZ n.p v }
@[inline] def setX (v : UInt8) : M Unit := modify fun n => { n with x := v, p := setNZ n.p v }
@[inline] def setY (v : UInt8) : M Unit := modify fun n => { n with y := v, p := setNZ n.p v }

def adc (m : UInt8) : M Unit := modify fun n =>
  let r : UInt16 := n.a.toUInt16 + m.toUInt16 + (if n.p &&& C != 0 then 1 else 0)
  let ov := (~~~(n.a ^^^ m) &&& (n.a ^^^ r.toUInt8) &&& 0x80) != 0
  { n with a := r.toUInt8, p := setNZ (setFlag (setFlag n.p C (r &&& 0xFF00 != 0)) V ov) r.toUInt8 }

def cmp (r m : UInt8) : M Unit := modP fun p => setNZ (setFlag p C (r >= m)) (r - m)

/-- Memory read-modify-write: dummy write of the old value, then the new value. -/
def rmw (f : UInt8 → Bool → UInt8 × Option Bool) : M Unit := do
  let ta ← getTa
  let m := (← get).rm
  wr ta m
  let (r, c) := f m (← flag C)
  modP fun p => setNZ (match c with | some c => setFlag p C c | none => p) r
  setRm r
  wr ta r

def accOp (f : UInt8 → Bool → UInt8 × Bool) : M Unit := do
  let (r, c) := f (← get).a (← flag C)
  modify fun n => { n with a := r, p := setNZ (setFlag n.p C c) r }

def aslF (m : UInt8) (_ : Bool) : UInt8 × Bool := (m <<< 1, m &&& 0x80 != 0)
def lsrF (m : UInt8) (_ : Bool) : UInt8 × Bool := (m >>> 1, m &&& 1 != 0)
def rolF (m : UInt8) (c : Bool) : UInt8 × Bool := ((m <<< 1) ||| (if c then 1 else 0), m &&& 0x80 != 0)
def rorF (m : UInt8) (c : Bool) : UInt8 × Bool := ((m >>> 1) ||| (if c then 0x80 else 0), m &&& 1 != 0)

def branch (cond : Bool) : M Unit := do
  if cond then
    let pc := (← get).pc
    let _ ← rd pc
    let tr := (← getTa) + pc
    if tr &&& 0xFF00 != pc &&& 0xFF00 then let _ ← rd pc
    modify fun n => { n with pc := tr }

def pullS : M UInt16 := modifyGet fun n => let s := n.s + 1; ((0x100 : UInt16) ||| s.toUInt16, { n with s })

def exec (mn : Mn) : M Unit := do
  let rm := (← get).rm
  match mn with
  | .LDA => setA rm
  | .LDX => setX rm
  | .LDY => setY rm
  | .STA => wr (← getTa) (← get).a
  | .STX => wr (← getTa) (← get).x
  | .STY => wr (← getTa) (← get).y
  | .ADC => adc rm
  | .SBC => adc (rm ^^^ 0xFF)
  | .AND => setA ((← get).a &&& rm)
  | .ORA => setA ((← get).a ||| rm)
  | .EOR => setA ((← get).a ^^^ rm)
  | .CMP => cmp (← get).a rm
  | .CPX => cmp (← get).x rm
  | .CPY => cmp (← get).y rm
  | .BIT => modify fun n =>
      { n with p := setFlag (setFlag (setFlag n.p Z (n.a &&& rm == 0)) V (rm &&& 0x40 != 0)) N (rm &&& 0x80 != 0) }
  | .ASL => rmw fun m c => let (r, c) := aslF m c; (r, some c)
  | .LSR => rmw fun m c => let (r, c) := lsrF m c; (r, some c)
  | .ROL => rmw fun m c => let (r, c) := rolF m c; (r, some c)
  | .ROR => rmw fun m c => let (r, c) := rorF m c; (r, some c)
  | .INC => rmw fun m _ => (m + 1, none)
  | .DEC => rmw fun m _ => (m - 1, none)
  | .AAL => accOp aslF
  | .LAR => accOp lsrF
  | .RAL => accOp rolF
  | .RAR => accOp rorF
  | .INX => setX ((← get).x + 1)
  | .INY => setY ((← get).y + 1)
  | .DEX => setX ((← get).x - 1)
  | .DEY => setY ((← get).y - 1)
  | .TAX => setX (← get).a
  | .TAY => setY (← get).a
  | .TXA => setA (← get).x
  | .TYA => setA (← get).y
  | .TSX => setX (← get).s
  | .TXS => modify fun n => { n with s := n.x }
  | .CLC => modP (setFlag · C false)
  | .SEC => modP (setFlag · C true)
  | .CLI => modP (setFlag · I false); fault "CLI (IRQs not modelled)"
  | .SEI => modP (setFlag · I true)
  | .CLD => modP (setFlag · D false)
  | .SED => modP (setFlag · D true)
  | .CLV => modP (setFlag · V false)
  | .NOP => pure ()
  | .BCC => branch !(← flag C)
  | .BCS => branch (← flag C)
  | .BNE => branch !(← flag Z)
  | .BEQ => branch (← flag Z)
  | .BPL => branch !(← flag N)
  | .BMI => branch (← flag N)
  | .BVC => branch !(← flag V)
  | .BVS => branch (← flag V)
  | .JMP => modify fun n => { n with pc := n.ta }
  | .JSR =>
    let _ ← rd (← get).pc
    let pc := (← get).pc - 1
    push (pc >>> 8).toUInt8; push pc.toUInt8
    modify fun n => { n with pc := n.ta }
  | .RTS =>
    let s ← pullS
    let _ ← rd (← get).pc; let _ ← rd (← get).pc
    let lo ← rd s
    let s ← pullS
    let hi ← rd s
    modify fun n => { n with pc := (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + 1 }
  | .RTI =>
    let s ← pullS
    let _ ← rd (← get).pc
    let p ← rd s
    modP fun _ => p &&& 0xCF
    let lo ← rd (← pullS); let hi ← rd (← pullS)
    modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) }
    if p &&& I == 0 then fault "RTI cleared I (IRQs not modelled)"
  | .PHA => push (← get).a
  | .PHP => push ((← get).p ||| B ||| U)
  | .PLA =>
    let s ← pullS
    let _ ← rd (← get).pc
    setA (← rd s)
  | .PLP =>
    let s ← pullS
    let _ ← rd (← get).pc
    let p ← rd s
    modP fun _ => p &&& 0xCF
    if p &&& I == 0 then fault "PLP cleared I (IRQs not modelled)"
  | .BRK =>
    modify fun n => { n with pc := n.pc + 1 }
    let pc := (← get).pc
    push (pc >>> 8).toUInt8; push pc.toUInt8
    let vec : UInt16 := if (← get).nmiShould then 0xFFFA else 0xFFFE
    modify fun n => { n with nmiShould := false }
    push ((← get).p ||| B ||| U)
    modP (· ||| I)
    let lo ← rd vec; let hi ← rd (vec + 1)
    modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8), nmiDelay := false }
  | .ILL => pure ()

/-- Interrupt sequence at the end of `CPU::tick`. -/
def interrupt : M Unit := do
  let _ ← rd (← get).pc; let _ ← rd (← get).pc
  let pc := (← get).pc
  push (pc >>> 8).toUInt8; push pc.toUInt8
  let nmi := (← get).nmiShould
  unless nmi do fault "IRQ sequence (not modelled)"
  let vec : UInt16 := if nmi then 0xFFFA else 0xFFFE
  modify fun n => { n with nmiShould := false }
  push ((← get).p ||| U)
  modP (· ||| I)
  let lo ← rd vec; let hi ← rd (vec + 1)
  modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) }

/-- `CPU::tick`: one instruction (+ interrupt sequence). -/
def cpuTick : M Unit := do
  if (← get).frozen then return
  let pc0 := (← get).pc
  let opc ← fetch
  let (mn, md) := opTable[opc.toNat]!
  if mn == .ILL then
    fault s!"unofficial opcode ${opc} at ${pc0}"
    return
  addr md
  exec mn
  if (← get).nmiDelay then interrupt

end NesMario.Fast


/-! ## from NesMario/Nes.lean -/
/-!
# Power-on, reset and frame stepping (cynes `NES::NES`, `NES::reset`, `NES::step`)

Our reference boot recipe (tools/replay.py): power on (with cynes' uninitialised
`PPU::_frame_ready` forced to `false`), `step` once with no input, `reset`, then FM2 frame `i`
is `step i`.
-/
namespace NesMario.Fast
open Flag

def vecAt (n : Nes) (a : UInt16) : UInt16 :=
  (n.prg.get! (a - 0x8000).toNat).toUInt16 ||| ((n.prg.get! (a + 1 - 0x8000).toNat).toUInt16 <<< 8)

def dummies (n : Nes) (k : Nat) : Nes := (List.range k).foldl (fun n _ => dummyRead n) n

def power (rom : ByteArray) : Except String Nes := do
  let n ← Nes.ofINes rom
  let n := { n with s := 0xFD, p := I, pc := vecAt n 0xFFFC,
                    dx := 0xFF00, dy := 0xFF00, vblank := true, overflow := true }
  return dummies n 8

/-- `NES::reset` (`src/nes.cpp:46-54`). `PPU::reset` (`src/ppu.cpp:202-244`) also clears the
frame latch that decides whether the pre-render line drops dot 339 (`_latch_cycle = false`); see
`NesMario/Nes.lean` — the odd-frame dot skip is otherwise one frame out of phase forever. -/
def reset (n : Nes) : Nes :=
  let n := { n with frozen := false, nmiLine := false, s := n.s - 3, p := n.p ||| I,
                    pc := vecAt n 0xFFFC,
                    dx := 0xFF00, dy := 0xFF00, rend := false, rendDelayed := false,
                    preventVbl := false, incMode := false, fgTable := false, bgTable := false,
                    fgLarge := false, nmiEnable := false, gray := false, bgLeft := false,
                    fgLeft := false, bgOn := false, fgOn := false, emph := 0, w := false,
                    t := 0, v := 0, fineX := 0, wrDelay := 0, rdDelay := 0, buf := 0,
                    oddLatch := false, apuLatch := false }
  let n := rawWrite n 0x4015 0
  let n := rawWrite n 0x4017 0
  dummies n 8

/-- `NES::step` for one frame: run instructions until the PPU reaches dot (241,1). -/
def step (pad : UInt8) (n : Nes) (fuel : Nat := 200000) : Nes := Id.run do
  let mut n := { n with pad1 := pad }
  for _ in [0:fuel] do
    if n.frameReady then return { n with frameReady := false }
    n := (cpuTick.run n).2
    if n.frozen then return n
  return n.setFault "step: out of fuel"

def boot (rom : ByteArray) : Except String Nes := do
  let n ← power rom
  return reset (step 0 n)

end NesMario.Fast

