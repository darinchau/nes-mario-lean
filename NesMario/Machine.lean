/-!
# NES machine state and bus (frame-level abstraction for SMB, NROM-256)

Design (see notes/40-lean-model.md):
* CPU-visible state that persists across frames is **only the 2 KiB RAM** (SMB's NMI handler
  re-establishes every PPU register it relies on, never reads VRAM except CHR-ROM title data,
  and never saves A/X/Y). Registers/PPU latches are still modelled so the code runs exactly.
* PPU *timing* is abstracted: `$2002` reads return a toggling oracle (`0xC0`, `0x00`, ...),
  which makes every busy-wait loop (`VBlank1/2`, `Sprite0Clr`, `Sprite0Hit`) terminate in at
  most two iterations. The loop bodies only test bits of A and immediately overwrite it, so
  RAM effects are independent of iteration count. Lag-frame timing is a separate concern.
* APU, OAM and nametable VRAM are write-only from the game's point of view: writes are dropped.
-/
namespace NesMario

-- 6502 status flag bits.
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

structure Cpu where
  a : UInt8 := 0
  x : UInt8 := 0
  y : UInt8 := 0
  s : UInt8 := 0xFD
  /-- NV-BDIZC; bit 5 kept set, bit 4 (B) kept clear internally. -/
  p : UInt8 := 0x24
  pc : UInt16 := 0
  /-- CPU cycles executed (approximate: base + page-cross + branch penalties + OAM DMA). -/
  cyc : Nat := 0
  deriving Repr, BEq, Inhabited

structure Ppu where
  ctrl : UInt8 := 0
  /-- VRAM address `v` and temporary `t` (only the address-latch behaviour is modelled). -/
  v : UInt16 := 0
  t : UInt16 := 0
  w : Bool := false
  /-- PPUDATA read buffer. -/
  buf : UInt8 := 0
  /-- Toggling oracle for `$2002` bits 6/7 (see module doc). -/
  stat : Bool := true
  deriving Repr, BEq, Inhabited

structure Machine where
  cpu : Cpu := {}
  ram : ByteArray := ByteArray.mk (Array.replicate 0x800 0)
  ppu : Ppu := {}
  /-- 32 KiB PRG-ROM mapped at `$8000`. -/
  prg : ByteArray
  /-- 8 KiB CHR-ROM. -/
  chr : ByteArray
  pad1 : UInt8 := 0
  pad2 : UInt8 := 0
  sh1 : UInt8 := 0
  sh2 : UInt8 := 0
  /-- Set when the CPU hits something outside the model (illegal opcode, VRAM read, ...). -/
  fault : Option String := none
  deriving Inhabited

abbrev M := StateM Machine

/-- Parse an iNES image (mapper 0 only). -/
def Machine.ofINes (rom : ByteArray) : Except String Machine := do
  if rom.size < 16 then throw "iNES: too short"
  unless rom.get! 0 == 0x4E && rom.get! 1 == 0x45 && rom.get! 2 == 0x53 && rom.get! 3 == 0x1A do
    throw "iNES: bad magic"
  let nPrg := (rom.get! 4).toNat
  let nChr := (rom.get! 5).toNat
  let mapper := ((rom.get! 6) >>> 4) ||| ((rom.get! 7) &&& 0xF0)
  unless mapper == 0 do throw s!"iNES: mapper {mapper} unsupported"
  let prg := rom.extract 16 (16 + nPrg * 0x4000)
  let chr := rom.extract (16 + nPrg * 0x4000) (16 + nPrg * 0x4000 + nChr * 0x2000)
  return { prg, chr }

@[inline] def fault (msg : String) : M Unit :=
  modify fun m => if m.fault.isNone then { m with fault := some msg } else m

@[inline] def ramRead (a : UInt16) : M UInt8 :=
  return (← get).ram.get! (a &&& 0x7FF).toNat

@[inline] def ramWrite (a : UInt16) (v : UInt8) : M Unit :=
  modify fun m => { m with ram := m.ram.set! (a &&& 0x7FF).toNat v }

def ppuRead (r : UInt16) : M UInt8 := do
  let m ← get
  match r with
  | 2 =>
    let s := m.ppu.stat
    set { m with ppu := { m.ppu with stat := !s, w := false } }
    return if s then 0xC0 else 0x00
  | 7 =>
    let p := m.ppu
    let old := p.buf
    let a := p.v &&& 0x3FFF
    let nb ← if a < 0x2000 then pure (m.chr.get! a.toNat)
             else do fault s!"PPUDATA read from VRAM ${a}"; pure 0
    let inc : UInt16 := if p.ctrl &&& 0x04 != 0 then 32 else 1
    modify fun m => { m with ppu := { m.ppu with buf := nb, v := (p.v + inc) &&& 0x7FFF } }
    return old
  | _ => return 0

def ppuWrite (r : UInt16) (v : UInt8) : M Unit :=
  modify fun m =>
    let p := m.ppu
    let p' := match r with
      | 0 => { p with ctrl := v, t := (p.t &&& (0xF3FF : UInt16)) ||| ((v.toUInt16 &&& 3) <<< 10) }
      | 5 => { p with w := !p.w }
      | 6 => if !p.w then { p with t := (p.t &&& (0x00FF : UInt16)) ||| ((v.toUInt16 &&& 0x3F) <<< 8), w := true }
             else let t := (p.t &&& (0xFF00 : UInt16)) ||| v.toUInt16; { p with t, v := t, w := false }
      | 7 => { p with v := (p.v + (if p.ctrl &&& 0x04 != 0 then 32 else 1)) &&& 0x7FFF }
      | _ => p
    { m with ppu := p' }

/-- Controller port read (cynes semantics: MSB-first shift, open-bus `$40` in high bits). -/
def joyRead (port : Nat) : M UInt8 := do
  let m ← get
  if port == 0 then
    set { m with sh1 := m.sh1 <<< 1 }; return (0x40 : UInt8) ||| (m.sh1 >>> 7)
  else
    set { m with sh2 := m.sh2 <<< 1 }; return (0x40 : UInt8) ||| (m.sh2 >>> 7)

def read (a : UInt16) : M UInt8 := do
  if a < 0x2000 then ramRead a
  else if a < 0x4000 then ppuRead (a &&& 7)
  else if a == 0x4016 then joyRead 0
  else if a == 0x4017 then joyRead 1
  else if a >= 0x8000 then
    let m ← get; return m.prg.get! ((a - 0x8000).toNat % m.prg.size)
  else return (a >>> 8).toUInt8

def write (a : UInt16) (v : UInt8) : M Unit := do
  if a < 0x2000 then ramWrite a v
  else if a < 0x4000 then ppuWrite (a &&& 7) v
  else if a == 0x4014 then
    -- OAM DMA: OAM is never read back by SMB; only account for the CPU stall.
    modify fun m => { m with cpu := { m.cpu with cyc := m.cpu.cyc + 513 } }
  else if a == 0x4016 then
    if v &&& 1 == 0 then modify fun m => { m with sh1 := m.pad1, sh2 := m.pad2 }
  else pure ()

end NesMario
