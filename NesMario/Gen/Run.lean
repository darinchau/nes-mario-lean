import NesMario.Gen.Ops
import NesMario.Frame

/-!
# Generated straight-line model (R2): power / reset / frame stepping

Boot recipe copied from `NesMario/Nes.lean` (`power`, `reset`, `step`) so that frame `i` of an FM2
is `step pad_i` applied `i+1` times to `boot rom`, exactly as `nesmario replay` does.

The dummy reads (`Nes.dummies`, cynes' `NES::NES`/`NES::reset` pipeline warm-up) do **not** touch
the open bus, hence `dummyRead` rather than `rdA`.
-/
namespace NesMario.Gen

open NesMario.Flag

def vecAt (s : St) (a : UInt16) : UInt16 :=
  (s.prg.get! (a - 0x8000).toNat).toUInt16 |||
    ((s.prg.get! (a + 1 - 0x8000).toNat).toUInt16 <<< 8)

def dummies (s : St) (k : Nat) : St := (List.range k).foldl (fun s _ => dummyRead s) s

/-- Bus write that bypasses OAM DMA (`Nes.rawWrite`), used by `reset`. -/
def wrRaw (s : St) (a : UInt16) (v : UInt8) : St :=
  if a < 0x2000 then
    let s := { s with apuLatch := !s.apuLatch, cyc := s.cyc + 1 }
    let s := poll (adv3 s)
    { s with openBus := v, ram := s.ram.set! (a &&& 0x7FF).toNat v }
  else if a >= 0x8000 then
    let s := { s with apuLatch := !s.apuLatch, cyc := s.cyc + 1 }
    let s := poll (adv3 s)
    { s with openBus := v }
  else wrSlow s a v

def power (rom : ByteArray) : Except String St := do
  if rom.size < 16 then throw "iNES: too short"
  unless rom.get! 0 == 0x4E && rom.get! 1 == 0x45 && rom.get! 2 == 0x53 && rom.get! 3 == 0x1A do
    throw "iNES: bad magic"
  let nPrg := (rom.get! 4).toNat
  let nChr := (rom.get! 5).toNat
  let mapper := ((rom.get! 6) >>> 4) ||| ((rom.get! 7) &&& 0xF0)
  unless mapper == 0 && nPrg == 2 && nChr == 1 && (rom.get! 6) &&& 0x0F == 1 do
    throw "iNES: only NROM-256 / vertical mirroring supported"
  let prg := rom.extract 16 (16 + 0x8000)
  let chr := rom.extract (16 + 0x8000) (16 + 0xA000)
  let s : St := { prg := prg, chr := chr }
  let s := { s with s := 0xFD, p := I, pc := vecAt s 0xFFFC,
                    dx := 0xFF00, dy := 0xFF00, vblank := true, overflow := true }
  return dummies s 8

def reset (s : St) : St :=
  let s := { s with frozen := false, nmiLine := false, s := s.s - 3, p := s.p ||| I,
                    pc := vecAt s 0xFFFC,
                    dx := 0xFF00, dy := 0xFF00, rend := false, rendDelayed := false,
                    preventVbl := false, incMode := false, fgTable := false, bgTable := false,
                    fgLarge := false, nmiEnable := false, gray := false, bgLeft := false,
                    fgLeft := false, bgOn := false, fgOn := false, emph := 0, w := false,
                    t := 0, v := 0, fineX := 0, wrDelay := 0, rdDelay := 0, buf := 0,
                    oddLatch := false, apuLatch := false }
  let s := wrRaw s 0x4015 0
  let s := wrRaw s 0x4017 0
  dummies s 8

/-- One frame: run instructions until the PPU reaches dot (241,1) (`NES::step`). -/
def step (pad : UInt8) (s0 : St) (fuel : Nat := 200000) : St := Id.run do
  let mut s := { s0 with pad1 := pad }
  for _ in [0:fuel] do
    if s.frameReady then return { s with frameReady := false }
    s := cpuTick s
    if s.frozen then return s
  return s.setFault "step: out of fuel"

def boot (rom : ByteArray) : Except String St := do
  let s ← power rom
  return reset (step 0 s)

/-- The byte `pc` would fetch, without any timing side effect (`CPU::read_cpu`). Only used for
opcode-coverage counting in `gentool cover` (`tools/ace_fuzz.py --model gen`). -/
def peek (s : St) (a : UInt16) : UInt8 :=
  if a < 0x2000 then s.ram.get! (a &&& 0x7FF).toNat
  else if a >= 0x8000 then s.prg.get! (a - 0x8000).toNat
  else if a >= 0x6000 then s.prgRam.get! (a - 0x6000).toNat
  else 0

/-- `NesMario.stepTrace`'s counterpart: one frame plus per-opcode-byte execution counts. -/
def stepTrace (pad : UInt8) (s0 : St) (hits : Array Nat) : St × Array Nat := Id.run do
  let mut s := { s0 with pad1 := pad }
  let mut hits := hits
  for _ in [0:200000] do
    if s.frameReady then return ({ s with frameReady := false }, hits)
    if s.frozen then return (s, hits)
    let opc := peek s s.pc
    hits := hits.set! opc.toNat (hits[opc.toNat]! + 1)
    s := cpuTick s
  return (s.setFault "stepTrace: out of fuel", hits)


/-! ## Frame-boundary snapshots (for the fuzz harness)

`GameState` (T1, `NesMario/Frame.lean`) is the frame-boundary state: at dot (241,1)-exit it
determines the machine completely. These two functions move the generated model in and out of
that representation so that `gentool fuzz` can start both models from the same mid-TAS state.
The memories are **copied** (`dup`) because the model mutates `ByteArray`s in place: sharing one
buffer between the two models would alias their RAM.
-/
def dup (b : ByteArray) : ByteArray := ByteArray.mk (b.data.map id)

def absG (s : St) : NesMario.GameState := {
  ram := s.ram, oam := s.oam, vram := s.vram, prgRam := s.prgRam, pal := s.pal
  a := s.a, x := s.x, y := s.y, s := s.s, p := s.p, pc := s.pc
  nmiLine := s.nmiLine, nmiEdge := s.nmiEdge, nmiDelay := s.nmiDelay, nmiShould := s.nmiShould
  openBus := s.openBus, sh1 := s.sh1, sh2 := s.sh2, apuLatch := s.apuLatch
  dmaPending := s.dmaPending, dmaPage := s.dmaPage,
  dx := s.dx, dy := s.dy, vblank := s.vblank, zeroHit := s.zeroHit, overflow := s.overflow
  preventVbl := s.preventVbl, nmiEnable := s.nmiEnable, rend := s.rend,
  rendDelayed := s.rendDelayed, oddLatch := s.oddLatch, incMode := s.incMode,
  fgTable := s.fgTable, bgTable := s.bgTable, fgLarge := s.fgLarge, gray := s.gray,
  bgLeft := s.bgLeft, fgLeft := s.fgLeft, bgOn := s.bgOn, fgOn := s.fgOn, emph := s.emph,
  w := s.w, t := s.t, v := s.v, dv := s.dv, fineX := s.fineX, wrDelay := s.wrDelay,
  rdDelay := s.rdDelay, buf := s.buf, decay := s.decay, dc0 := s.dc0, dc1 := s.dc1,
  dc2 := s.dc2, oamPtr := s.oamPtr }

def concretizeG (rom : ByteArray) (g : NesMario.GameState) : Except String St := do
  let s ← power rom
  return {
    s with
    ram := dup g.ram, oam := dup g.oam, vram := dup g.vram, prgRam := dup g.prgRam, pal := dup g.pal
    a := g.a, x := g.x, y := g.y, s := g.s, p := g.p, pc := g.pc
    nmiLine := g.nmiLine, nmiEdge := g.nmiEdge, nmiDelay := g.nmiDelay
    nmiShould := g.nmiShould, openBus := g.openBus, sh1 := g.sh1, sh2 := g.sh2
    apuLatch := g.apuLatch, dmaPending := g.dmaPending, dmaPage := g.dmaPage
    dx := g.dx, dy := g.dy, vblank := g.vblank, zeroHit := g.zeroHit, overflow := g.overflow
    preventVbl := g.preventVbl, nmiEnable := g.nmiEnable, rend := g.rend,
    rendDelayed := g.rendDelayed, oddLatch := g.oddLatch, incMode := g.incMode,
    fgTable := g.fgTable, bgTable := g.bgTable, fgLarge := g.fgLarge, gray := g.gray,
    bgLeft := g.bgLeft, fgLeft := g.fgLeft, bgOn := g.bgOn, fgOn := g.fgOn, emph := g.emph
    w := g.w, t := g.t, v := g.v, dv := g.dv, fineX := g.fineX, wrDelay := g.wrDelay
    rdDelay := g.rdDelay, buf := g.buf, decay := g.decay, dc0 := g.dc0, dc1 := g.dc1
    dc2 := g.dc2, oamPtr := g.oamPtr
    /- derived skip-machinery fields: invalidate so the next line start recomputes them -/
    skip := false, vRep := false, pz := false, oamStale := false, oamDirty := true,
    frameReady := false, frozen := false, fault := none }

end NesMario.Gen
