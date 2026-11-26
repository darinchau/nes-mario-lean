import NesMario.Nes
/-!
# Frame-level state abstraction (`abs` / `concretize`) and the lag-frame predicate

`Nes.step` stops at the moment the PPU sets `frameReady`, i.e. at dot (241,1) — the first dot of
vblank — and it stops at an *instruction* boundary (the loop tests `frameReady` at the top).  The
state at such a boundary is therefore "CPU is between two instructions", which is what makes a
small abstraction possible: the addressing temporaries `ta`/`rm` and the PPU's pixel pipeline are
dead there (see `notes/33-frame-abstraction.md` for the argument and the experiments).

`GameState` is the frame-boundary state; `abs` projects, `concretize` rebuilds a full `Nes` from a
`GameState` + the ROM.  `abs`/`concretize` are *field-identical* on the fields in `GameState`
(proved as `abs_concretize` below), so the only claim left is `GameState`-sufficiency, which is
diff-tested by `frametool abscheck` (`tools/frame_abscheck.py`).

## Lag frames

A lag frame is a frame in which the NMI handler at `$8082` is never entered, so the game logic
(`OperModeExecutionTree`, reached from the handler at `$8175`) does not run.  Because the handler
increments `FrameCounter` (`$09`) unconditionally at `$8119` — before the sprite-0 wait — a lag
frame is equivalently a frame in which `$09` did not change.  `isLag` is that RAM-level predicate
(`isLagStep`/`isLagNmi` also expose the direct "NMI was taken" definition for cross-checking).
-/
namespace NesMario

/-- The state of the machine at a frame boundary (PPU dot (241,1), between two instructions).

Every field that `step` can read is here, including the 20 PPU pixel-pipeline fields (they decide
sprite-0 hit and sprite overflow, both of which survive the boundary).  What is deliberately absent
is only:

* `prg`/`chr` — the ROM, a parameter of every run (`step_respects_abs` takes their equality as a
  hypothesis);
* `cyc` and `fault` — written but never read (`Nes.clean`, `NesMario/Proofs/StepCong.lean`);
* `pad1` — overwritten by `step` before any read;
* `frameReady` — the one-shot latch `step` consumes, false at every frame boundary (stage 2);
* `frozen` — the fault latch, false whenever `fault = none`.

So `concretize rom (abs n) = .ok n` holds for a reachable `n` exactly when those five residual
fields are at their defaults, which is the sharp form of stage 1 (`concretize_abs_eq_iff` in
`NesMario/Proofs/Stage1.lean`).  See the note for the ablation evidence for every field. -/
structure GameState where
  /-- `$0000-$07FF` work + stack + OAM page RAM. -/
  ram : ByteArray := zeros 0x800
  /-- PPU sprite memory (256 B); only reachable by the CPU through `$2003`/`$2004`/OAM-DMA. -/
  oam : ByteArray := zeros 0x100
  /-- PPU name-table VRAM (2 KiB, vertical mirroring). -/
  vram : ByteArray := ntBoot
  /-- `$6000-$7FFF` PRG RAM (8 KiB); cynes fills it with random bits at power-on. -/
  prgRam : ByteArray := prgRamBoot
  /-- PPU palette RAM (32 B). -/
  pal : ByteArray := palBoot
  -- CPU register file (an inter-instruction boundary carries exactly these)
  a : UInt8 := 0
  x : UInt8 := 0
  y : UInt8 := 0
  s : UInt8 := 0
  p : UInt8 := 0
  pc : UInt16 := 0
  -- Addressing temporaries.  Dead in fact (`addr` writes `ta`/`rm` before every instruction body reads
  -- them, so they are overwritten at every instruction), but the data-flow proof over all 256
  -- opcodes is not done yet, so they are carried in the abstraction to keep `next_correct`
  -- hypothesis-free: see `notes/45-abs-commutation-proof.md`.
  ta : UInt16 := 0
  rm : UInt8 := 0
  -- NMI latch chain (`CPU::poll`: `nmiLine` = PPU `nmi_line`, `nmiEdge` = last polled level,
  -- `nmiShould` = pending NMI, `nmiDelay` = pending NMI to be serviced at the next instruction)
  nmiLine : Bool := false
  nmiEdge : Bool := false
  nmiDelay : Bool := false
  nmiShould : Bool := false
  -- bus latches
  /-- Last value on the data bus (open-bus reads of `$4016`/`$2002`/`$2004`/`$2007`). -/
  openBus : UInt8 := 0
  /-- Controller 1/2 shift registers latched by a write to `$4016`. -/
  sh1 : UInt8 := 0
  sh2 : UInt8 := 0
  /-- Controller 2 input (`$4016` bit 0 latches it into `sh2`; the ROM cannot write it). -/
  pad2 : UInt8 := 0
  /-- APU cycle-parity latch (aligns the OAM-DMA start cycle). -/
  apuLatch : Bool := false
  /-- A write to `$4014` whose 513-cycle DMA has not run yet. -/
  dmaPending : Bool := false
  dmaPage : UInt8 := 0
  -- PPU timing / register state
  dx : UInt16 := 0
  dy : UInt16 := 0
  vblank : Bool := false
  zeroHit : Bool := false
  overflow : Bool := false
  preventVbl : Bool := false
  nmiEnable : Bool := false
  rend : Bool := false
  rendDelayed : Bool := false
  oddLatch : Bool := false
  incMode : Bool := false
  fgTable : Bool := false
  bgTable : Bool := false
  fgLarge : Bool := false
  gray : Bool := false
  bgLeft : Bool := false
  fgLeft : Bool := false
  bgOn : Bool := false
  fgOn : Bool := false
  emph : UInt8 := 0
  w : Bool := false
  t : UInt16 := 0
  v : UInt16 := 0
  dv : UInt16 := 0
  fineX : UInt8 := 0
  wrDelay : UInt8 := 0
  rdDelay : UInt8 := 0
  buf : UInt8 := 0
  /-- PPU open-bus decay latch and its three countdowns (`$2002`/`$2004`/`$2007` reads). -/
  decay : UInt8 := 0
  dc0 : UInt8 := 0
  dc1 : UInt8 := 0
  dc2 : UInt8 := 0
  -- PPU pixel pipeline.  Nothing here is architectural, but all of it is read by `Ppu.tick` and
  -- two of its latches (`zeroHit`, `overflow`) are architectural, so the pipeline cannot be
  -- dropped from the frame-boundary state (`notes/45` §8.5, `notes/33` ablations).
  /-- Background pattern latches (dots 1/3/5/7) and shifters. -/
  bd0 : UInt8 := 0
  bd1 : UInt8 := 0
  bd2 : UInt8 := 0
  bd3 : UInt8 := 0
  bs0 : UInt16 := 0
  bs1 : UInt16 := 0
  bs2 : UInt16 := 0
  bs3 : UInt16 := 0
  /-- Foreground (sprite) scan buffers. -/
  fgData : ByteArray := zeros 0x20
  fgSh : ByteArray := zeros 0x10
  fgAttr : ByteArray := zeros 8
  fgPos : ByteArray := zeros 8
  fgDp : UInt8 := 0
  fgCount : UInt8 := 0
  fgCountNext : UInt8 := 0
  /-- OAM address pointer (`$2003`). -/
  oamPtr : UInt8 := 0
  fgRdDelay : UInt8 := 0
  fgAddr : UInt16 := 0
  zeroLine : Bool := false
  zeroShould : Bool := false
  /-- `0` = LOAD_SECONDARY_OAM, `1` = INCREMENT_POINTER, `2` = IDLE. -/
  evalStep : UInt8 := 0
  deriving BEq, Inhabited

/-- Projection of the machine onto the frame-boundary state. -/
def abs (n : Nes) : GameState where
  ram := n.ram
  oam := n.oam
  vram := n.vram
  prgRam := n.prgRam
  pal := n.pal
  a := n.a
  x := n.x
  y := n.y
  s := n.s
  p := n.p
  pc := n.pc
  ta := n.ta
  rm := n.rm
  nmiLine := n.nmiLine
  nmiEdge := n.nmiEdge
  nmiDelay := n.nmiDelay
  nmiShould := n.nmiShould
  openBus := n.openBus
  sh1 := n.sh1
  sh2 := n.sh2
  pad2 := n.pad2
  apuLatch := n.apuLatch
  dmaPending := n.dmaPending
  dmaPage := n.dmaPage
  dx := n.dx
  dy := n.dy
  vblank := n.vblank
  zeroHit := n.zeroHit
  overflow := n.overflow
  preventVbl := n.preventVbl
  nmiEnable := n.nmiEnable
  rend := n.rend
  rendDelayed := n.rendDelayed
  oddLatch := n.oddLatch
  incMode := n.incMode
  fgTable := n.fgTable
  bgTable := n.bgTable
  fgLarge := n.fgLarge
  gray := n.gray
  bgLeft := n.bgLeft
  fgLeft := n.fgLeft
  bgOn := n.bgOn
  fgOn := n.fgOn
  emph := n.emph
  w := n.w
  t := n.t
  v := n.v
  dv := n.dv
  fineX := n.fineX
  wrDelay := n.wrDelay
  rdDelay := n.rdDelay
  buf := n.buf
  decay := n.decay
  dc0 := n.dc0
  dc1 := n.dc1
  dc2 := n.dc2
  bd0 := n.bd0
  bd1 := n.bd1
  bd2 := n.bd2
  bd3 := n.bd3
  bs0 := n.bs0
  bs1 := n.bs1
  bs2 := n.bs2
  bs3 := n.bs3
  fgData := n.fgData
  fgSh := n.fgSh
  fgAttr := n.fgAttr
  fgPos := n.fgPos
  fgDp := n.fgDp
  fgCount := n.fgCount
  fgCountNext := n.fgCountNext
  oamPtr := n.oamPtr
  fgRdDelay := n.fgRdDelay
  fgAddr := n.fgAddr
  zeroLine := n.zeroLine
  zeroShould := n.zeroShould
  evalStep := n.evalStep

/-- Rebuild a full machine from a frame-boundary state plus the ROM image. -/
def concretize (rom : ByteArray) (g : GameState) : Except String Nes :=
  match Nes.ofINes rom with
  | .error e => .error e
  | .ok n => .ok {
    n with
    ram := g.ram, oam := g.oam, vram := g.vram, prgRam := g.prgRam, pal := g.pal
    a := g.a, x := g.x, y := g.y, s := g.s, p := g.p, pc := g.pc
    ta := g.ta, rm := g.rm
    nmiLine := g.nmiLine, nmiEdge := g.nmiEdge, nmiDelay := g.nmiDelay,
    nmiShould := g.nmiShould
    openBus := g.openBus, sh1 := g.sh1, sh2 := g.sh2, pad2 := g.pad2
    apuLatch := g.apuLatch, dmaPending := g.dmaPending, dmaPage := g.dmaPage
    dx := g.dx, dy := g.dy, vblank := g.vblank, zeroHit := g.zeroHit,
    overflow := g.overflow, preventVbl := g.preventVbl, nmiEnable := g.nmiEnable,
    rend := g.rend, rendDelayed := g.rendDelayed, oddLatch := g.oddLatch,
    incMode := g.incMode, fgTable := g.fgTable, bgTable := g.bgTable,
    fgLarge := g.fgLarge, gray := g.gray, bgLeft := g.bgLeft, fgLeft := g.fgLeft,
    bgOn := g.bgOn, fgOn := g.fgOn, emph := g.emph, w := g.w, t := g.t, v := g.v,
    dv := g.dv, fineX := g.fineX, wrDelay := g.wrDelay, rdDelay := g.rdDelay,
    buf := g.buf, decay := g.decay, dc0 := g.dc0, dc1 := g.dc1, dc2 := g.dc2,
    bd0 := g.bd0, bd1 := g.bd1, bd2 := g.bd2, bd3 := g.bd3
    bs0 := g.bs0, bs1 := g.bs1, bs2 := g.bs2, bs3 := g.bs3
    fgData := g.fgData, fgSh := g.fgSh, fgAttr := g.fgAttr, fgPos := g.fgPos
    fgDp := g.fgDp, fgCount := g.fgCount, fgCountNext := g.fgCountNext
    oamPtr := g.oamPtr, fgRdDelay := g.fgRdDelay, fgAddr := g.fgAddr
    zeroLine := g.zeroLine, zeroShould := g.zeroShould, evalStep := g.evalStep }

/-- `abs` is a section of `concretize`: reconstruction then projection is the identity. -/
theorem abs_concretize (rom : ByteArray) (g : GameState) :
    ∀ n, concretize rom g = .ok n → abs n = g := by
  intro n h
  unfold concretize at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    subst h
    simp only [abs]

/-- The abstract one-frame transition (`step` lifted to `GameState`). -/
def GameState.next (rom : ByteArray) (pad : UInt8) (g : GameState) : Except String GameState := do
  return abs (step pad (← concretize rom g))

/-- One game-logic frame: the NMI handler at `$8082` was entered, so `FrameCounter` `$09` advanced. -/
def isLagStep (before after : Nes) : Bool := after.ram.get! 9 == before.ram.get! 9

/-- The same predicate on the abstract state. -/
def isLag (g g' : GameState) : Bool := g'.ram.get! 9 == g.ram.get! 9

/-- Instrumented copy of `Nes.step` that also reports whether the NMI handler was entered and how
much of the frame was spent in the handler (`$8082-$8181`) resp. spinning in `EndlessLoop`. -/
structure StepTrace where
  /-- Number of instructions executed in this frame. -/
  nInsn : Nat := 0
  /-- Instructions whose opcode was fetched inside the NMI handler `$8082-$8181`. -/
  nInNmi : Nat := 0
  /-- Instructions whose opcode was fetched at `EndlessLoop` (`$8057`). -/
  nEndless : Nat := 0
  /-- The NMI vector was taken during this frame (PC jumped to `$8082`). -/
  nmiTaken : Bool := false
  /-- Number of times the NMI vector was taken during this frame (2 = "late NMI"). -/
  nEntry : Nat := 0
  deriving Inhabited

/-- The byte just after `EndlessLoop`'s `jmp $8057` is `$805A`; the NMI vector target is `$8082`.
Nothing in the ROM jumps to `$8082` (checked with `grep -n 8082 .cache/smb.asm`: the only other
reference is the vector table), so `pc = $8082` just after an instruction means "NMI dispatched".
Note the dispatch happens *inside* `CPU::tick` (`poll` sets `nmiDelay`, and `if nmiDelay then
interrupt` runs at the end of the same tick), so the flag has to be read *after* the tick. -/
def isNmiEntry (pcBefore pcAfter : UInt16) : Bool := pcAfter == 0x8082 && pcBefore != 0x8082

/-- `Nes.step` with bookkeeping.  Byte-identical semantics to `step`, only counting. -/
def stepFrameTrace (pad : UInt8) (n : Nes) (fuel : Nat := 200000) : Nes × StepTrace := Id.run do
  let mut n := { n with pad1 := pad }
  let mut nm : Nat := 0
  let mut nn : Nat := 0
  let mut ne : Nat := 0
  let mut taken := false
  let mut nent : Nat := 0
  for _ in [0:fuel] do
    if n.frameReady then
      return ({ n with frameReady := false },
              { nInsn := nm, nInNmi := nn, nEndless := ne, nmiTaken := taken, nEntry := nent })
    let pc := n.pc
    n := (cpuTick.run n).2
    if n.frozen then
      return (n, { nInsn := nm, nInNmi := nn, nEndless := ne, nmiTaken := taken, nEntry := nent })
    nm := nm + 1
    if pc >= 0x8082 && pc < 0x8182 then nn := nn + 1
    if pc == 0x8057 then ne := ne + 1
    if isNmiEntry pc n.pc then
      taken := true
      nent := nent + 1
  return (n.setFault "stepFrameTrace: out of fuel",
          { nInsn := nm, nInNmi := nn, nEndless := ne, nmiTaken := taken, nEntry := nent })

/-- Lag from the traced step: the NMI handler was not entered, so `$09` did not advance. -/
def isLagNmi (t : StepTrace) : Bool := !t.nmiTaken

end NesMario
