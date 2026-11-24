import NesMario.MapperFill

/-!
# NES machine state (cycle-exact port of the cynes emulator, NROM only)

The whole machine is one flat structure so that Lean's reset/reuse turns every
`{ n with .. }` into an in-place update. Field names follow cynes (`src/{cpu,ppu,apu,nes}.cpp`);
see notes/31-cynes-timing-semantics.md. Not modelled (asserted unused by SMB, raise `fault`):
IRQs/APU frame counter (SMB never clears I), DMC (`$4015` bit 4), `$4015` reads. Unofficial
opcodes and JAM are modelled exactly as cynes implements them (notes/37-ace-groundwork.md), and
`$6000-$7FFF` is the 8 KiB of PRG RAM that cynes' NROM maps read/write there (`NROM::NROM`'s
`map_bank_cpu_ram(0x18, 8, 0x0, false)`), starting from the wheel's random power-on fill
(`NesMario/MapperFill.lean`). Rendering is reduced to
what is observable by the CPU:
background/sprite pipelines exist only to decide sprite-0 hit and sprite overflow.
-/
namespace NesMario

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
  /-- PPU name-table VRAM (2 KiB, vertical mirroring), starting from the wheel's power-on fill. -/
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

end NesMario
