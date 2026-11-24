import NesMario.Machine

/-!
# Generated straight-line model (R2): shared base

This file is the **hand-written** half of the code-generated model described in
`notes/39-codegen-model.md`. The per-opcode straight-line code lives in `NesMario/Gen/Ops.lean`,
which is emitted by `tools/gen_ops.py` from the decode table in `NesMario/Cpu.lean`.

Design (see the note for the measurements that motivated each choice):

* **Small hot state.** `St` is ~130 bytes (10 `ByteArray` pointers + scalars) instead of the
  100-field cycle-exact `Nes`, all CPU/PPU scalars in one structure so Lean's reset/reuse keeps a
  single object alive for the whole run (no boxing, no allocation in the hot loop).
* **Fused bus cycles.** A CPU bus access is one `UInt64` cycle bump + one PPU advance + one
  memory access; the three PPU dots are collapsed into a single `dx += 3` when the PPU is inside
  an analytically-inert region.
* **Analytic PPU.** Only *observable* PPU state is tracked per dot. On a visible line with no
  sprite in range, no sprite-0-hit possibility and no cross-line carry state, the entire per-dot
  pipeline (background shifters, sprite fetching, `blend`) cannot be observed, so the line is
  skipped: dots cost `dx += k`, and `v` is replayed analytically (`vAt`/`vEnd`) at the line end or
  when a `$2005`/`$2006`/`$2007`/`$2004`/`$2003` access materialises the line. Every shortcut is
  guarded by a precondition computed at the line start; whenever a precondition fails the model
  runs the exact per-dot code (`dotFull`, a faithful port of `NesMario/Ppu.lean`'s `tick`), so the
  fast path is always a *replacement* for work that cannot be observed, never an approximation.
* **`fault` instead of guessing.** Where a shortcut would hide state that the CPU could observe
  (`oamPtr` after a materialised skip line, IRQ/DMC/`$4015`), the model sets `fault` and freezes,
  exactly like the cycle-exact model.

The cycle-exact model (`NesMario/{Machine,Ppu,Cpu,Nes}.lean`) is the specification; this model is
verified against it (RAM + cycle count per frame) and against cynes in `tools/gen_gate.py`.
-/
namespace NesMario.Gen

open NesMario.Flag

structure St where
  -- memories (ByteArray = pointer; mutated in place, see `notes/39`)
  ram : ByteArray := NesMario.zeros 0x800
  oam : ByteArray := NesMario.zeros 0x100
  /-- PPU name-table VRAM (2 KiB, vertical mirroring); cynes fills it with random bits. -/
  vram : ByteArray := NesMario.ntBoot
  /-- `$6000-$7FFF` PRG RAM (8 KiB); cynes fills it with random bits. -/
  prgRam : ByteArray := NesMario.prgRamBoot
  pal : ByteArray := NesMario.palBoot
  chr : ByteArray
  prg : ByteArray
  fgData : ByteArray := NesMario.zeros 0x20
  fgSh : ByteArray := NesMario.zeros 0x10
  fgAttr : ByteArray := NesMario.zeros 8
  fgPos : ByteArray := NesMario.zeros 8
  -- CPU registers
  a : UInt8 := 0
  x : UInt8 := 0
  y : UInt8 := 0
  s : UInt8 := 0
  p : UInt8 := 0
  pc : UInt16 := 0
  /-- addressing-mode target address -/
  ta : UInt16 := 0
  /-- last byte read from the bus -/
  rm : UInt8 := 0
  -- cycle accounting
  cyc : UInt64 := 0
  apuLatch : Bool := false
  -- bus
  openBus : UInt8 := 0
  pad1 : UInt8 := 0
  pad2 : UInt8 := 0
  sh1 : UInt8 := 0
  sh2 : UInt8 := 0
  dmaPending : Bool := false
  dmaPage : UInt8 := 0
  -- CPU control
  frozen : Bool := false
  fault : Option String := none
  -- NMI latches (`CPU::_nmi_*`)
  nmiLine : Bool := false
  nmiEdge : Bool := false
  nmiDelay : Bool := false
  nmiShould : Bool := false
  -- PPU: beam position
  dx : UInt16 := 0
  dy : UInt16 := 0
  -- PPU: registers / scroll
  v : UInt16 := 0
  t : UInt16 := 0
  dv : UInt16 := 0
  fineX : UInt8 := 0
  w : Bool := false
  rdDelay : UInt8 := 0
  wrDelay : UInt8 := 0
  buf : UInt8 := 0
  decay : UInt8 := 0
  dc0 : UInt8 := 0
  dc1 : UInt8 := 0
  dc2 : UInt8 := 0
  -- PPU: status
  vblank : Bool := false
  zeroHit : Bool := false
  overflow : Bool := false
  frameReady : Bool := false
  preventVbl : Bool := false
  -- PPU: mask/control
  rend : Bool := false
  rendDelayed : Bool := false
  bgOn : Bool := false
  fgOn : Bool := false
  bgLeft : Bool := false
  fgLeft : Bool := false
  gray : Bool := false
  emph : UInt8 := 0
  incMode : Bool := false
  fgTable : Bool := false
  bgTable : Bool := false
  fgLarge : Bool := false
  nmiEnable : Bool := false
  oddLatch : Bool := false
  -- PPU: pipelines (only meaningful while the line is simulated exactly)
  oamPtr : UInt8 := 0
  fgDp : UInt8 := 0
  fgCount : UInt8 := 0
  fgCountNext : UInt8 := 0
  fgRdDelay : UInt8 := 0
  fgAddr : UInt16 := 0
  bd0 : UInt8 := 0
  bd1 : UInt8 := 0
  bd2 : UInt8 := 0
  bd3 : UInt8 := 0
  bs0 : UInt16 := 0
  bs1 : UInt16 := 0
  bs2 : UInt16 := 0
  bs3 : UInt16 := 0
  evalStep : UInt8 := 0
  zeroLine : Bool := false
  zeroShould : Bool := false
  -- fast-model bookkeeping
  /-- the current line/dot region is analytically inert: dots are `dx += 1` -/
  skip : Bool := false
  /-- while `skip`: `v` must be replayed from the line start (`vAt`) -/
  vRep : Bool := false
  /-- `oamPtr` is not tracked (a skip line was materialised mid-line) -/
  oamStale : Bool := false
  /-- sprite 0 was in range on the previous line (`zeroShould` of that line, conservatively) -/
  pz : Bool := false
  /-- diagnostics: lines skipped / lines run exactly / skipped-line materialisations -/
  nSkipLine : UInt64 := 0
  nExactLine : UInt64 := 0
  nMat : UInt64 := 0
  /-- OAM changed since the sprite horizon was computed -/
  oamDirty : Bool := true
  /-- first line ≥ now at which some sprite is in range (or 240) -/
  hznNext : UInt16 := 0
  /-- `fgLarge` at horizon computation time -/
  hznLarge : Bool := false
  deriving Inhabited

def St.setFault (s : St) (msg : String) : St :=
  { s with fault := s.fault <|> some msg, frozen := true }

@[inline] def setFlag (p f : UInt8) (b : Bool) : UInt8 := if b then p ||| f else p &&& ~~~f
@[inline] def setNZ (p v : UInt8) : UInt8 := setFlag (setFlag p Z (v == 0)) N (v &&& 0x80 != 0)

-- ---------------------------------------------------------------- analytic scroll replay

@[inline] def vIncX (v : UInt16) (k : UInt16) : UInt16 :=
  if k == 0 then v
  else
    let cx := v &&& (0x1F : UInt16)
    let tot := cx + k
    let nt : UInt16 := ((v >>> 10) &&& (1 : UInt16)) ^^^ ((tot >>> 5) &&& (1 : UInt16))
    (v &&& (0xFBE0 : UInt16)) ||| (tot &&& (0x1F : UInt16)) ||| (nt <<< 10)

@[inline] def vIncY (v : UInt16) : UInt16 :=
  if v &&& 0x7000 != 0x7000 then v + 0x1000
  else
    let v := v &&& (0x8FFF : UInt16)
    let cy := (v &&& (0x03E0 : UInt16)) >>> 5
    let (cy, v) := if cy == (0x1D : UInt16) then ((0 : UInt16), v ^^^ (0x0800 : UInt16))
                   else if cy == (0x1F : UInt16) then (0, v) else (cy + 1, v)
    (v &&& (0xFC1F : UInt16)) ||| (cy <<< 5)

@[inline] def vResetX (v t : UInt16) : UInt16 := (v &&& 0xFBE0) ||| (t &&& 0x041F)
@[inline] def vResetY (v t : UInt16) : UInt16 := (v &&& 0x841F) ||| (t &&& 0x7BE0)

/-- `v` after dot `d` of a rendered visible line, given the line-start `v` and `t`. Mirrors the
`loadBg`/`incY`/`resetX` order inside `tick`: `incX` at dots 8,16,…,256 (`loadBg`'s `dx &&& 7 == 0`
branch; `x` starts at 1), then `incY` at 256, then `resetX` at 257 (which overwrites coarse X from `t`, so those
last increments must be applied *before* it), then `incX` again at 328 and 336. -/
@[inline] def vAt (s : St) (d : UInt16) : UInt16 :=
  let k1 : UInt16 := if d >= 256 then 32 else d / 8
  let k2 : UInt16 := if d >= 336 then 2 else if d >= 328 then 1 else 0
  let v := vIncX s.v k1
  let v := if d >= 256 then vIncY v else v
  let v := if d >= 257 then vResetX v s.t else v
  vIncX v k2

-- ---------------------------------------------------------------- PPU helpers (ported from Ppu.lean)

@[inline] def palIdx (a : UInt16) : Nat :=
  let i := a &&& 0x1F
  (if i &&& 0x13 == 0x10 then i &&& 0x0F else i).toNat

@[inline] def vread (s : St) (a : UInt16) : UInt8 :=
  let a := a &&& 0x3FFF
  if a < 0x2000 then s.chr.get! a.toNat
  else if a < 0x3F00 then s.vram.get! (a &&& 0x7FF).toNat
  else s.pal.get! (palIdx a)

@[inline] def vwrite (s : St) (a : UInt16) (val : UInt8) : St :=
  let a := a &&& 0x3FFF
  if a < 0x2000 then s
  else if a < 0x3F00 then { s with vram := s.vram.set! (a &&& 0x7FF).toNat val }
  else { s with pal := s.pal.set! (palIdx a) (val &&& 0x3F) }

@[inline] def maskOn (s : St) : Bool := s.bgOn || s.fgOn
@[inline] def idleP (s : St) : Bool := (s.dy >= 240 && s.dy != 261) || !s.rend
@[inline] def incStep (s : St) : UInt16 := if s.incMode then 32 else 1

@[inline] def incX (s : St) : St := if !maskOn s then s else { s with v := vIncX s.v 1 }
@[inline] def incY (s : St) : St := if !maskOn s then s else { s with v := vIncY s.v }
@[inline] def resetX (s : St) : St := if maskOn s then { s with v := vResetX s.v s.t } else s
@[inline] def resetY (s : St) : St := if maskOn s then { s with v := vResetY s.v s.t } else s

@[inline] def loadBg (s0 : St) : St :=
  let s := if maskOn s0 then
      { s0 with bs0 := s0.bs0 <<< 1, bs1 := s0.bs1 <<< 1, bs2 := s0.bs2 <<< 1, bs3 := s0.bs3 <<< 1 }
    else s0
  if !s.rend then s else
  match s.dx &&& 7 with
  | 1 =>
    { s with
      bs0 := (s.bs0 &&& 0xFF00) ||| s.bd2.toUInt16
      bs1 := (s.bs1 &&& 0xFF00) ||| s.bd3.toUInt16
      bs2 := (s.bs2 &&& 0xFF00) ||| (if s.bd1 &&& 1 != 0 then 0xFF else 0)
      bs3 := (s.bs3 &&& 0xFF00) ||| (if s.bd1 &&& 2 != 0 then 0xFF else 0)
      bd0 := vread s (0x2000 ||| (s.v &&& 0x0FFF)) }
  | 3 =>
    let a : UInt16 := (0x23C0 : UInt16) ||| (s.v &&& (0x0C00 : UInt16)) ||| ((s.v >>> 4) &&& (0x38 : UInt16)) ||| ((s.v >>> 2) &&& (0x07 : UInt16))
    let b := vread s a
    let b := if s.v &&& 0x0040 != 0 then b >>> 4 else b
    let b := if s.v &&& 0x0002 != 0 then b >>> 2 else b
    { s with bd1 := b &&& 3 }
  | 5 =>
    let a := (if s.bgTable then (0x1000 : UInt16) else 0) ||| (s.bd0.toUInt16 <<< 4) ||| (s.v >>> 12)
    { s with bd2 := vread s a }
  | 7 =>
    let a := (if s.bgTable then (0x1000 : UInt16) else 0) ||| (s.bd0.toUInt16 <<< 4) ||| (s.v >>> 12)
    { s with bd3 := vread s (a + 8) }
  | 0 => incX s
  | _ => s

@[inline] def resetFg (s : St) : St :=
  { s with fgCountNext := s.fgCount, fgDp := 0, fgCount := 0, evalStep := 0,
           zeroLine := s.zeroShould, zeroShould := false }

@[inline] def clearFg (s : St) : St :=
  if s.dx &&& 1 != 0 then
    { s with fgData := s.fgData.set! s.fgDp.toNat 0xFF, fgDp := (s.fgDp + 1) &&& 0x1F }
  else s

@[inline] def inRange (s : St) (sy : UInt8) : Bool :=
  let size : UInt16 := if s.fgLarge then 16 else 8
  s.dy >= sy.toUInt16 && s.dy - sy.toUInt16 < size

def evalFg (s : St) : St :=
  if s.dx % 2 != 0 || !s.rend then s else
  match s.evalStep with
  | 0 =>
    let p := s.oamPtr
    let sd := s.oam.get! p.toNat
    let s := { s with fgData := s.fgData.set! (s.fgCount.toNat * 4 + (p &&& 3).toNat) sd }
    let after (s : St) : St :=
      if s.oamPtr == 0 then { s with evalStep := 2 }
      else if s.fgCount == 8 then { s with evalStep := 1 } else s
    if p &&& 3 == 0 then
      if inRange s sd then
        { s with oamPtr := p + 1, zeroShould := s.zeroShould || p == 0 }
      else after { s with oamPtr := p + 4 }
    else
      let p' := p + 1
      if p' &&& 3 == 0 then after { s with oamPtr := p', fgCount := s.fgCount + 1 }
      else { s with oamPtr := p' }
  | 1 =>
    if s.fgRdDelay != 0 then { s with fgRdDelay := s.fgRdDelay - 1 } else
    if inRange s (s.oam.get! s.oamPtr.toNat) then
      { s with overflow := true, oamPtr := s.oamPtr + 1, fgRdDelay := 3 }
    else
      let low := (s.oamPtr + 1) &&& 3
      let p := (s.oamPtr + 4) &&& 0xFC
      { s with oamPtr := p ||| low, evalStep := if p == 0 then 2 else s.evalStep }
  | _ => { s with oamPtr := 0 }

@[inline] def flip (b : UInt8) : UInt8 :=
  let b := ((b &&& 0xF0) >>> 4) ||| ((b &&& 0x0F) <<< 4)
  let b := ((b &&& 0xCC) >>> 2) ||| ((b &&& 0x33) <<< 2)
  ((b &&& 0xAA) >>> 1) ||| ((b &&& 0x55) <<< 1)

def loadFg (s0 : St) : St :=
  if !s0.rend then s0 else
  let s := { s0 with oamPtr := 0, fgDp := if s0.dx == 257 then 0 else s0.fgDp }
  let dp := s.fgDp.toNat
  match (s.dx &&& 7 : UInt16) with
  | 5 =>
    let idx := s.fgData.get! (dp * 4 + 1)
    let attr := s.fgData.get! (dp * 4 + 2)
    let off : UInt8 := if s.fgDp < s.fgCount then s.dy.toUInt8 - s.fgData.get! (dp * 4) else 0
    let base : UInt16 :=
      if s.fgLarge then
        let hi := ((idx &&& 1).toUInt16) <<< 12
        let tile := (idx &&& 0xFE).toUInt16
        let tile := if (attr &&& 0x80 != 0) == (off < 8) then tile + 1 else tile
        hi ||| (tile <<< 4)
      else (if s.fgTable then (0x1000 : UInt16) else 0) ||| (idx.toUInt16 <<< 4)
    let addr := base ||| (if attr &&& 0x80 != 0 then ((7 - off) &&& 7) else (off &&& 7)).toUInt16
    let lsb := vread s addr
    let lsb := if attr &&& 0x40 != 0 then flip lsb else lsb
    { s with fgAddr := addr, fgSh := s.fgSh.set! (dp * 2) lsb }
  | 7 =>
    let msb := vread s (s.fgAddr + 8)
    let attr := s.fgData.get! (dp * 4 + 2)
    let msb := if attr &&& 0x40 != 0 then flip msb else msb
    { s with fgSh := s.fgSh.set! (dp * 2 + 1) msb,
             fgPos := s.fgPos.set! dp (s.fgData.get! (dp * 4 + 3)),
             fgAttr := s.fgAttr.set! dp attr,
             fgDp := s.fgDp + 1 }
  | _ => s

def updFg (s0 : St) : St := Id.run do
  if !s0.fgOn then return s0
  let mut s := s0
  for i in [0:s.fgCountNext.toNat] do
    let pos := s.fgPos.get! i
    if pos > 0 then
      s := { s with fgPos := s.fgPos.set! i (pos - 1) }
    else
      s := { s with fgSh := (s.fgSh.set! (2 * i) (s.fgSh.get! (2 * i) <<< 1)).set! (2 * i + 1)
                                (s.fgSh.get! (2 * i + 1) <<< 1) }
  return s

def blend (s : St) : St :=
  if s.zeroHit || !s.zeroLine || !s.bgOn || !s.fgOn then s else
  if !s.rend && (s.v &&& 0x3FFF) >= 0x3F00 then s else
  let x := s.dx
  if !(x > 8 || s.bgLeft) || !(x > 8 || s.fgLeft) then s else
  let m : UInt16 := 0x8000 >>> s.fineX.toUInt16
  let bgOpaque := (s.bs0 &&& m) != 0 || (s.bs1 &&& m) != 0
  if !bgOpaque then s else
  let rec go (i : Nat) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if i >= s.fgCountNext.toNat then none
      else if s.fgPos.get! i == 0 &&
          ((s.fgSh.get! (2 * i) &&& 0x80) != 0 || (s.fgSh.get! (2 * i + 1) &&& 0x80) != 0) then some i
      else go (i + 1) fuel
  match go 0 8 with
  | some 0 => if x != 256 then { s with zeroHit := true } else s
  | _ => s

@[inline] def decayStep (s0 : St) : St :=
  let s := if s0.dc0 > 0 then
      let d := s0.dc0 - 1; { s0 with dc0 := d, decay := if d == 0 then s0.decay &&& 0x3F else s0.decay } else s0
  let s := if s.dc1 > 0 then
      let d := s.dc1 - 1; { s with dc1 := d, decay := if d == 0 then s.decay &&& 0xDF else s.decay } else s
  if s.dc2 > 0 then
    let d := s.dc2 - 1; { s with dc2 := d, decay := if d == 0 then s.decay &&& 0xE0 else s.decay } else s

/-- Sprite horizon: first line ≥ `dy` at which some sprite is in range (capped at 240), and
whether some sprite was in range on line `dy-1` (which would make line `dy` unsafe to skip,
because `zeroLine` would be true and `blend` would read the previous line's shifters). -/
def computeHzn (s : St) (dy : UInt16) : UInt16 := Id.run do
  let size : UInt16 := if s.fgLarge then 16 else 8
  let mut nxt : UInt16 := 240
  let mut prev := false
  for i in [0:64] do
    let y := (s.oam.get! (4 * i)).toUInt16
    let e := y + size
    if y >= dy then
      if y < nxt then nxt := y
    else if e > dy then
      if e < nxt then nxt := e
    else if e >= dy then
      prev := true
  if prev && dy < nxt then nxt := dy
  return nxt

/-- Vblank / post-frame lines (`240`, `242 … 260`) are inert except for the write/read delays,
which are decremented by the dot sequence; a line with a pending delay must run its dots. -/
@[inline] def idleOK (s : St) : Bool := s.wrDelay == 0 && s.rdDelay == 0

/-- At least 8 sprites are in range on line `dy`. A skipped line must have at most 7: with 8 the
secondary-OAM scan (`evalStep 1`) starts, which changes `fgRdDelay` and can raise `overflow`. -/
def spr8 (s : St) : Bool := Id.run do
  let size : UInt16 := if s.fgLarge then 16 else 8
  let mut c : Nat := 0
  for i in [0:64] do
    let y := (s.oam.get! (4 * i)).toUInt16
    if s.dy >= y && s.dy - y < size then
      c := c + 1
      if c >= 8 then return true
  return false

-- ---------------------------------------------------------------- the exact dot

/-- One PPU dot, exactly as `NesMario.Ppu.tick` (see notes/31). -/
def dotFull (s0 : St) : St := Id.run do
  let mut s := s0
  if s.dx > 339 then
    s := { s with dx := 0, dy := s.dy + 1 }
    if s.dy > 261 then
      s := decayStep { s with dy := 0, fgCount := 0, oddLatch := !s.oddLatch, oamDirty := true }
    s := resetFg s
    if s.dy == 261 then
      s := { s with overflow := false, zeroHit := false, fgSh := NesMario.zeros 0x10 }
    -- close the line that just ended, then pick the mode for the new line
    if s.skip && s.vRep then
      s := { s with v := vAt s 340, oamPtr := 0, oamStale := false }
    /- Any other line end with an untracked `oamPtr` (a visible line that was materialised
    mid-line, see `mat`): the exact model's eval walk has completed by then, so `oamPtr = 0`. -/
    if s.oamStale then s := { s with oamPtr := 0, oamStale := false }
    if s.dy < 240 then
      if s.rend && maskOn s then
        if s.oamDirty || s.hznLarge != s.fgLarge || s.dy >= s.hznNext then
          s := { s with hznNext := computeHzn s s.dy, hznLarge := s.fgLarge, oamDirty := false }
        /- Preconditions for skipping a rendered line (see notes/39): no sprite *starts* on this
        line (`hznNext > dy`), sprite 0 is in range neither on this line nor on the previous one
        (so this line's `zeroShould` stays `false` and `zeroLine` is `false`, hence `blend`
        cannot set `zeroHit`), at most 7 sprites are in range (the overflow scan cannot start),
        and no `$2004`/`$2007` access is in flight. -/
        let zero := inRange s (s.oam.get! 0)
        let ok : Bool := s.hznNext > s.dy && !s.pz && !zero && !(spr8 s) && s.fgRdDelay == 0 &&
          s.rdDelay == 0 && s.wrDelay == 0 && s.rendDelayed == s.rend
        s := { s with skip := ok, vRep := true, pz := zero }
      else
        s := { s with skip := maskOn s == s.rend && s.rendDelayed == s.rend && s.rdDelay == 0 &&
                              s.wrDelay == 0, vRep := false, pz := false }
    else if s.dy == 241 || s.dy == 261 then
      s := { s with skip := false, vRep := false, pz := false }
    else
      s := { s with skip := idleOK s, vRep := false, pz := false }
    if s.skip && s.dx == 0 then s := { s with nSkipLine := s.nSkipLine + 1 }
    else if s.dx == 0 then s := { s with nExactLine := s.nExactLine + 1 }
  else
    s := { s with dx := s.dx + 1 }
    let x := s.dx
    let y := s.dy
    if y < 240 then
      if x < 257 || (x >= 321 && x < 337) then s := loadBg s
      if x == 256 then s := incY s
      else if x == 257 then s := resetX s
      if x >= 2 && x < 257 then s := updFg s
      if x < 65 then s := clearFg s
      else if x < 257 then s := evalFg s
      else if x < 321 then s := loadFg s
      if x > 0 && x < 257 then s := blend s
    else if y == 240 && x == 1 then
      pure ()
    else if y == 261 then
      if x == 1 then s := { s with vblank := false, nmiLine := false }
      if x < 257 || (x >= 321 && x < 337) then s := loadBg s
      if x == 256 then s := incY s
      else if x == 257 then s := resetX s
      else if x >= 280 && x < 305 then s := resetY s
      if x > 1 then
        if x < 257 then s := updFg s
        else if x < 321 then s := loadFg s
      if s.rend && x == 339 && s.oddLatch then s := { s with dx := 340 }
    else if x == 1 && y == 241 then
      if !s.preventVbl then
        s := { s with vblank := true, nmiLine := s.nmiLine || s.nmiEnable }
      s := { s with preventVbl := false, frameReady := true, skip := true }
  if s.rendDelayed != s.rend then
    s := { s with rendDelayed := s.rend }
    if (s.dy < 240 || s.dy == 261) && !s.rendDelayed && s.dx >= 65 && s.dx <= 256 then
      s := { s with oamPtr := s.oamPtr + 1 }
  let r := maskOn s
  if s.rend != r then s := { s with rend := r }
  if s.wrDelay > 0 then
    s := { s with wrDelay := s.wrDelay - 1 }
    if s.wrDelay == 0 then s := { s with v := s.dv, t := s.dv }
  if s.rdDelay > 0 then s := { s with rdDelay := s.rdDelay - 1 }
  return s

@[inline] def dot2 (s : St) : St := dotFull (dotFull s)
@[inline] def dot3 (s : St) : St := dotFull (dot2 s)

/-- Advance one dot: inert when the current region is analysable, exact otherwise. -/
@[inline] def adv1 (s : St) : St :=
  if s.skip && s.dx < 339 then { s with dx := s.dx + 1 } else dotFull s
@[inline] def adv2 (s : St) : St :=
  if s.skip && s.dx + 2 <= 339 then { s with dx := s.dx + 2 } else adv1 (adv1 s)
@[inline] def adv3 (s : St) : St :=
  if s.skip && s.dx + 3 <= 339 then { s with dx := s.dx + 3 } else adv1 (adv2 s)

-- ---------------------------------------------------------------- PPU registers

/-- Materialise a skipped line before a register access that can observe `v`.

A skipped span is inert except for `v` (replayed analytically) and the **sprite-eval walk**, which
also advances `oamPtr` even when no sprite is in range. The walk only does anything on a visible
line with rendering enabled and `dx > 65`, and it can be observed through `$2004` only; when such
a materialisation happens the model marks `oamStale` and any `$2004` access then `fault`s instead
of guessing. Everywhere else (`dy ≥ 240`, rendering off, `dx ≤ 65`) `oamPtr` is tracked exactly. -/
@[inline] def mat (s : St) : St :=
  if s.skip then
    { s with v := (if s.vRep then vAt s s.dx else s.v), skip := false, nMat := s.nMat + 1,
             oamStale := s.oamStale || (s.rend && s.dy < 240 && s.dx > 65) }
  else s
def regRead (s : St) (r : UInt16) : St × UInt8 :=
  match r with
  | 2 =>
    let d := (s.decay &&& 0x1F) ||| (if s.overflow then 0x20 else 0) |||
             (if s.zeroHit then 0x40 else 0) ||| (if s.vblank then 0x80 else 0)
    ({ s with dc0 := 30, dc1 := 30, w := false, decay := d, vblank := false, nmiLine := false,
              preventVbl := s.preventVbl || (s.dy == 241 && s.dx == 0) }, d)
  | 4 =>
    if s.oamStale then (s.setFault "gen: $2004 read with untracked oamPtr", 0)
    else
      let d := s.oam.get! s.oamPtr.toNat
      ({ s with dc0 := 30, dc1 := 30, dc2 := 30, decay := d }, d)
  | 7 =>
    if s.rdDelay != 0 then (s, s.decay) else
    let value := vread s s.v
    let s := if (s.v &&& 0x3FFF) >= 0x3F00 then
        { s with decay := (s.decay &&& 0xC0) ||| (value &&& 0x3F), dc0 := 30, dc2 := 30,
                 buf := vread s (s.v - 0x1000) }
      else { s with decay := s.buf, buf := value, dc0 := 30, dc1 := 30, dc2 := 30 }
    let s := if idleP s then { s with v := (s.v + incStep s) &&& 0x7FFF }
             else incY (incX s)
    ({ s with rdDelay := 6 }, s.decay)
  | _ => (s, s.decay)

def regWrite (s0 : St) (r : UInt16) (val : UInt8) : St :=
  let s0 : St := { s0 with dc0 := 30, dc1 := 30, dc2 := 30, decay := val }
  match r with
  | 0 =>
    let nmiE := val &&& 0x80 != 0
    { s0 with t := (s0.t &&& (0xF3FF : UInt16)) ||| ((val &&& 3).toUInt16 <<< 10),
              incMode := val &&& 0x04 != 0, fgTable := val &&& 0x08 != 0,
              bgTable := val &&& 0x10 != 0, fgLarge := val &&& 0x20 != 0, nmiEnable := nmiE,
              nmiLine := if !nmiE then false else if s0.vblank then true else s0.nmiLine }
  | 1 =>
    { s0 with gray := val &&& 1 != 0, bgLeft := val &&& 2 != 0, fgLeft := val &&& 4 != 0,
               bgOn := val &&& 8 != 0, fgOn := val &&& 0x10 != 0, emph := val >>> 5 }
  | 3 => { s0 with oamPtr := val, oamStale := false }
  | 4 =>
    if s0.oamStale then s0.setFault "gen: $2004 write with untracked oamPtr"
    else if idleP s0 then
      let val := if s0.oamPtr &&& 3 == 2 then val &&& 0xE3 else val
      { s0 with oam := s0.oam.set! s0.oamPtr.toNat val, oamPtr := s0.oamPtr + 1, oamDirty := true }
    else { s0 with oamPtr := s0.oamPtr + 4 }
  | 5 =>
    if !s0.w then
      { s0 with fineX := val &&& 7, t := (s0.t &&& (0xFFE0 : UInt16)) ||| (val >>> 3).toUInt16, w := true }
    else
      { s0 with t := (s0.t &&& (0x8C1F : UInt16)) ||| ((val &&& 0xF8).toUInt16 <<< 2) |||
                     ((val &&& 7).toUInt16 <<< 12), w := false }
  | 6 =>
    if !s0.w then
      { s0 with t := (s0.t &&& (0x00FF : UInt16)) ||| (val.toUInt16 <<< 8), w := true }
    else
      let t := (s0.t &&& 0xFF00) ||| val.toUInt16
      { s0 with t, wrDelay := 3, dv := t, w := false }
  | 7 =>
    let s := if (s0.v &&& 0x3FFF) >= 0x3F00 || idleP s0 then vwrite s0 s0.v val
             else vwrite s0 s0.v (s0.v &&& 0xFF).toUInt8
    if idleP s then { s with v := (s.v + incStep s) &&& 0x7FFF } else incY (incX s)
  | _ => s0

-- ---------------------------------------------------------------- bus

/-- `poll` is the identity, and `adv3` is just `dx + 3`, when: the line is analysable
(`skip`, not near the line end) and all three NMI latches are clear. Under these conditions a
bus access is a single fused state update; everything else falls back to the exact path. -/
/- `poll` is the identity under these conditions: `nmiShould` is clear (so `nmiDelay` stays
clear) and `nmiLine == nmiEdge` (so no edge can be detected and `nmiEdge` does not change). Note
that this deliberately covers `nmiLine = true`: during vblank the line is high and stable, and
the only transitions are the non-skipped dots at (241,1) and (261,1). -/
@[inline] def quiet (s : St) : Bool :=
  s.skip && s.dx + 3 <= 339 && !s.nmiShould

@[inline] def poll (s : St) : St :=
  { s with nmiDelay := s.nmiShould,
           nmiShould := s.nmiShould || (!s.nmiEdge && s.nmiLine),
           nmiEdge := s.nmiLine }

/-- One complete bus cycle with no PPU register involvement: APU latch, cycle count, three PPU
dots, NMI poll. Fused because a non-PPU access has no effect on the PPU (and vice versa). -/
@[noinline] def cyc3Slow (s : St) : St :=
  poll (adv3 { s with apuLatch := !s.apuLatch, cyc := s.cyc + 1 })

@[inline] def cyc3 (s : St) : St :=
  if quiet s then
    { s with apuLatch := !s.apuLatch, cyc := s.cyc + 1, dx := s.dx + 3,
             nmiEdge := s.nmiLine, nmiDelay := false, nmiShould := !s.nmiEdge && s.nmiLine }
  else cyc3Slow s

@[inline] def dummyRead (s : St) : St :=
  let s := { s with apuLatch := !s.apuLatch, cyc := s.cyc + 1 }
  poll (adv3 s)

def rdSlow (s : St) (a : UInt16) : St :=
  let s := poll (adv1 (adv1 { s with apuLatch := !s.apuLatch, cyc := s.cyc + 1 }))
  let (s, v) :=
    if a < 0x4000 then regRead (mat s) (a &&& 7)
    else if a == 0x4016 then
      ({ s with sh1 := s.sh1 <<< 1 }, ((s.openBus &&& (0xE0 : UInt8)) ||| (s.sh1 >>> 7) : UInt8))
    else if a == 0x4017 then
      ({ s with sh2 := s.sh2 <<< 1 }, ((s.openBus &&& (0xE0 : UInt8)) ||| (s.sh2 >>> 7) : UInt8))
    else if a == 0x4015 then (s.setFault "read $4015 (APU status not modelled)", s.openBus)
    /- `rdSlow` is only entered with `0x2000 ≤ a < 0x8000`, so this is exactly cynes' `a >= 0x6000`
    (`Mapper::read_cpu`). -/
    else if a >= 0x6000 then (s, s.prgRam.get! (a - 0x6000).toNat)
    else (s, s.openBus)
  poll (adv1 { s with openBus := v, rm := v })

def wrSlow (s : St) (a : UInt16) (v : UInt8) : St :=
  let s := poll (adv1 (adv1 { s with apuLatch := !s.apuLatch, cyc := s.cyc + 1 }))
  let s :=
    if a < 0x4000 then regWrite (mat s) (a &&& 7) v
    else if a == 0x4016 then (if v &&& 1 == 0 then { s with sh1 := s.pad1, sh2 := s.pad2 } else s)
    else if a == 0x4014 then { s with dmaPending := true, dmaPage := v }
    else if a == 0x4015 then (if v &&& 0x10 != 0 then s.setFault "DMC enabled (not modelled)" else s)
    else if a >= 0x6000 && a < 0x8000 then { s with prgRam := s.prgRam.set! (a - 0x6000).toNat v }
    else s
  poll (adv1 { s with openBus := v })

/-- A CPU bus read without the pending-DMA check (`NES::rawRead`). -/
def rdNoDma (s0 : St) (a : UInt16) : St :=
  if a < 0x2000 then
    let s := cyc3 s0
    let v := s.ram.get! (a &&& 0x7FF).toNat
    { s with rm := v, openBus := v }
  else if a >= 0x8000 then
    let s := cyc3 s0
    let v := s.prg.get! (a - 0x8000).toNat
    { s with rm := v, openBus := v }
  else if a >= 0x6000 then
    let s := cyc3 s0
    let v := s.prgRam.get! (a - 0x6000).toNat
    { s with rm := v, openBus := v }
  else rdSlow s0 a

/-- A CPU bus write without the pending-DMA check (`NES::rawWrite`). -/
def wrNoDma (s0 : St) (a : UInt16) (v : UInt8) : St :=
  if a < 0x2000 then
    let s := cyc3 s0
    { s with openBus := v, ram := s.ram.set! (a &&& 0x7FF).toNat v }
  else if a >= 0x8000 then
    let s := cyc3 s0
    { s with openBus := v }
  else if a >= 0x6000 then
    let s := cyc3 s0
    { s with openBus := v, prgRam := s.prgRam.set! (a - 0x6000).toNat v }
  else wrSlow s0 a v

/-- `APU::perform_pending_dma`: 1-2 alignment cycles + 256 read/write pairs. -/
def dmaRun (s0 : St) : St := Id.run do
  let mut s := { s0 with dmaPending := false }
  if !s.apuLatch then s := dummyRead s
  s := dummyRead s
  let base := s.dmaPage.toUInt16 <<< 8
  for i in [0:256] do
    s := rdNoDma s (base + i.toUInt16)
    let v := s.rm
    s := wrNoDma s 0x2004 v
  return s

/-- A CPU bus read (`NES::read`): pending OAM DMA first. The common case (plain RAM/PRG read on a
quiet line) is a single fused update; everything else goes through `rdASlow`. -/
@[noinline] def rdASlow (s : St) (a : UInt16) : St :=
  if s.dmaPending then rdNoDma (dmaRun s) a else rdNoDma s a

@[inline] def rdA (s : St) (a : UInt16) : St :=
  if quiet s && !s.dmaPending then
    if a < 0x2000 then
      let v := s.ram.get! (a &&& 0x7FF).toNat
      { s with apuLatch := !s.apuLatch, cyc := s.cyc + 1, dx := s.dx + 3, rm := v, openBus := v,
               nmiEdge := s.nmiLine, nmiDelay := false, nmiShould := !s.nmiEdge && s.nmiLine }
    else if a >= 0x8000 then
      let v := s.prg.get! (a - 0x8000).toNat
      { s with apuLatch := !s.apuLatch, cyc := s.cyc + 1, dx := s.dx + 3, rm := v, openBus := v,
               nmiEdge := s.nmiLine, nmiDelay := false, nmiShould := !s.nmiEdge && s.nmiLine }
    else if a >= 0x6000 then
      let v := s.prgRam.get! (a - 0x6000).toNat
      { s with apuLatch := !s.apuLatch, cyc := s.cyc + 1, dx := s.dx + 3, rm := v, openBus := v,
               nmiEdge := s.nmiLine, nmiDelay := false, nmiShould := !s.nmiEdge && s.nmiLine }
    else rdASlow s a
  else rdASlow s a

/-- A CPU bus write (`NES::write`): pending OAM DMA first. -/
@[noinline] def wrASlow (s : St) (a : UInt16) (v : UInt8) : St :=
  if s.dmaPending then wrNoDma (dmaRun s) a v else wrNoDma s a v

@[inline] def wrA (s : St) (a : UInt16) (v : UInt8) : St :=
  if quiet s && !s.dmaPending && a < 0x2000 then
    { s with apuLatch := !s.apuLatch, cyc := s.cyc + 1, dx := s.dx + 3, openBus := v,
             ram := s.ram.set! (a &&& 0x7FF).toNat v, nmiEdge := s.nmiLine, nmiDelay := false, nmiShould := !s.nmiEdge && s.nmiLine }
  else wrASlow s a v

/-- Fetch: read the byte at `pc` and advance `pc` (one bus cycle). -/
@[noinline] def fchSlow (s : St) : St := rdA { s with pc := s.pc + 1 } s.pc

@[inline] def fch (s : St) : St :=
  let a := s.pc
  if quiet s && !s.dmaPending then
    if a < 0x2000 then
      let v := s.ram.get! (a &&& 0x7FF).toNat
      { s with apuLatch := !s.apuLatch, cyc := s.cyc + 1, dx := s.dx + 3, pc := a + 1, rm := v,
               openBus := v, nmiEdge := s.nmiLine, nmiDelay := false, nmiShould := !s.nmiEdge && s.nmiLine }
    else if a >= 0x8000 then
      let v := s.prg.get! (a - 0x8000).toNat
      { s with apuLatch := !s.apuLatch, cyc := s.cyc + 1, dx := s.dx + 3, pc := a + 1, rm := v,
               openBus := v, nmiEdge := s.nmiLine, nmiDelay := false, nmiShould := !s.nmiEdge && s.nmiLine }
    else fchSlow s
  else fchSlow s

end NesMario.Gen
