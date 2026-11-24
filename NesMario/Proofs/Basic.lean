import NesMario.Frame

/-!
# Stage 0: `GameState.next` factors through `abs` (definitional)

`GameState.next rom pad g` is *defined* as `abs (step pad (← concretize rom g))`, so "the abstract
one-frame map is the abstraction of the concrete one-frame map" needs no modelling hypothesis at
all: any failure of the frame abstraction is a failure of `abs`-sufficiency (the concrete step
reading a field that `abs` forgets), which is stage 1 in `notes/45-abs-commutation-proof.md`.

This file collects the structural facts the later stages use:
`abs_eq_iff` (the exact field list of `abs`), `withPipe`/`abs_withPipe` (the 21 PPU pipeline fields
that `abs` forgets), and `concretize_fields`.
-/
namespace NesMario

/-! ## The field list of `abs` -/

/-- `abs` identifies exactly the machines that agree on its 57 fields. -/
theorem abs_eq_iff (n n' : Nes) :
    abs n = abs n' ↔
    n.ram = n'.ram
    ∧ n.oam = n'.oam
    ∧ n.vram = n'.vram
    ∧ n.prgRam = n'.prgRam
    ∧ n.pal = n'.pal
    ∧ n.a = n'.a
    ∧ n.x = n'.x
    ∧ n.y = n'.y
    ∧ n.s = n'.s
    ∧ n.p = n'.p
    ∧ n.pc = n'.pc
    ∧ n.ta = n'.ta
    ∧ n.rm = n'.rm
    ∧ n.nmiLine = n'.nmiLine
    ∧ n.nmiEdge = n'.nmiEdge
    ∧ n.nmiDelay = n'.nmiDelay
    ∧ n.nmiShould = n'.nmiShould
    ∧ n.openBus = n'.openBus
    ∧ n.sh1 = n'.sh1
    ∧ n.sh2 = n'.sh2
    ∧ n.pad2 = n'.pad2
    ∧ n.apuLatch = n'.apuLatch
    ∧ n.dmaPending = n'.dmaPending
    ∧ n.dmaPage = n'.dmaPage
    ∧ n.dx = n'.dx
    ∧ n.dy = n'.dy
    ∧ n.vblank = n'.vblank
    ∧ n.zeroHit = n'.zeroHit
    ∧ n.overflow = n'.overflow
    ∧ n.preventVbl = n'.preventVbl
    ∧ n.nmiEnable = n'.nmiEnable
    ∧ n.rend = n'.rend
    ∧ n.rendDelayed = n'.rendDelayed
    ∧ n.oddLatch = n'.oddLatch
    ∧ n.incMode = n'.incMode
    ∧ n.fgTable = n'.fgTable
    ∧ n.bgTable = n'.bgTable
    ∧ n.fgLarge = n'.fgLarge
    ∧ n.gray = n'.gray
    ∧ n.bgLeft = n'.bgLeft
    ∧ n.fgLeft = n'.fgLeft
    ∧ n.bgOn = n'.bgOn
    ∧ n.fgOn = n'.fgOn
    ∧ n.emph = n'.emph
    ∧ n.w = n'.w
    ∧ n.t = n'.t
    ∧ n.v = n'.v
    ∧ n.dv = n'.dv
    ∧ n.fineX = n'.fineX
    ∧ n.wrDelay = n'.wrDelay
    ∧ n.rdDelay = n'.rdDelay
    ∧ n.buf = n'.buf
    ∧ n.decay = n'.decay
    ∧ n.dc0 = n'.dc0
    ∧ n.dc1 = n'.dc1
    ∧ n.dc2 = n'.dc2
    ∧ n.oamPtr = n'.oamPtr := by
  simp only [abs, GameState.mk.injEq]

/-! ## The fields `abs` forgets -/

/-- The 21 PPU pixel-pipeline fields that `abs` forgets: the background shifters and latches, the
foreground scan buffers and the sprite-evaluation state machine.  `withPipe n p` overwrites them
all with the values taken from `p`. -/
def withPipe (n p : Nes) : Nes :=
  { n with bd0 := p.bd0, bd1 := p.bd1, bd2 := p.bd2, bd3 := p.bd3, bs0 := p.bs0, bs1 := p.bs1, bs2 := p.bs2, bs3 := p.bs3, fgData := p.fgData, fgSh := p.fgSh, fgAttr := p.fgAttr, fgPos := p.fgPos, fgDp := p.fgDp, fgCount := p.fgCount, fgCountNext := p.fgCountNext, fgRdDelay := p.fgRdDelay, fgAddr := p.fgAddr, zeroLine := p.zeroLine, zeroShould := p.zeroShould, evalStep := p.evalStep }

/-- Overwriting the pipeline fields does not change the abstract state. -/
theorem abs_withPipe (n p : Nes) : abs (withPipe n p) = abs n := by
  simp only [withPipe, abs]

theorem withPipe_self (n : Nes) : withPipe n n = n := by
  simp [withPipe]

/-- Reading a pipeline field back after `withPipe`. -/
theorem withPipe_bd0 (n p : Nes) : (withPipe n p).bd0 = p.bd0 := by simp [withPipe]
theorem withPipe_bs0 (n p : Nes) : (withPipe n p).bs0 = p.bs0 := by simp [withPipe]
theorem withPipe_fgSh (n p : Nes) : (withPipe n p).fgSh = p.fgSh := by simp [withPipe]

/-! ## Stage 0: the abstract step is the abstraction of the concrete step -/

/-- **Stage 0 (unconditional).**  If the abstract state `g` is realised by the concrete machine
state `n`, then one abstract step *is* the abstraction of one concrete step. -/
theorem step_factors_abs (rom : ByteArray) (pad : UInt8) (g : GameState) (n : Nes)
    (h : concretize rom g = .ok n) :
    GameState.next rom pad g = .ok (abs (step pad n)) := by
  unfold GameState.next
  rw [h]
  rfl

/-! ## What `concretize` reconstructs -/

/-- `concretize` reproduces the abstract state exactly, and takes `prg`/`chr` from the ROM image
(they are the only fields the pipeline overwrite leaves at their `ofINes` values). -/
theorem concretize_fields (rom : ByteArray) (g : GameState) (base n : Nes)
    (h : Nes.ofINes rom = .ok base) (hn : concretize rom g = .ok n) :
    abs n = g ∧ n.prg = base.prg ∧ n.chr = base.chr := by
  have h1 := abs_concretize rom g n hn
  refine ⟨h1, ?_, ?_⟩ <;>
    · unfold concretize at hn
      rw [h] at hn
      simp only [Except.ok.injEq] at hn
      subst hn
      rfl

end NesMario
