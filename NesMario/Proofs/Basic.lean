import NesMario.Frame

/-!
# Stage 0: `GameState.next` factors through `abs` (definitional)

`GameState.next rom pad g` is *defined* as `abs (step pad (← concretize rom g))`, so "the abstract
one-frame map is the abstraction of the concrete one-frame map" needs no modelling hypothesis at
all: any failure of the frame abstraction is a failure of `abs`-sufficiency (the concrete step
reading a field that `abs` forgets), which is stage 1 in `notes/45-abs-commutation-proof.md`.

This file collects the structural facts the later stages use:
`abs_eq_iff` (the exact 77-field list of `abs`), the seven fields it forgets, and
`concretize_fields`.
-/
namespace NesMario

/-! ## The field list of `abs` -/

/-- `abs` identifies exactly the machines that agree on its 77 fields. -/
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
    ∧ n.bd0 = n'.bd0
    ∧ n.bd1 = n'.bd1
    ∧ n.bd2 = n'.bd2
    ∧ n.bd3 = n'.bd3
    ∧ n.bs0 = n'.bs0
    ∧ n.bs1 = n'.bs1
    ∧ n.bs2 = n'.bs2
    ∧ n.bs3 = n'.bs3
    ∧ n.fgData = n'.fgData
    ∧ n.fgSh = n'.fgSh
    ∧ n.fgAttr = n'.fgAttr
    ∧ n.fgPos = n'.fgPos
    ∧ n.fgDp = n'.fgDp
    ∧ n.fgCount = n'.fgCount
    ∧ n.fgCountNext = n'.fgCountNext
    ∧ n.oamPtr = n'.oamPtr
    ∧ n.fgRdDelay = n'.fgRdDelay
    ∧ n.fgAddr = n'.fgAddr
    ∧ n.zeroLine = n'.zeroLine
    ∧ n.zeroShould = n'.zeroShould
    ∧ n.evalStep = n'.evalStep := by
  simp only [abs, GameState.mk.injEq]

/-! ## The fields `abs` forgets

`abs` forgets exactly seven fields, and only these:

* `prg`/`chr` — the ROM; equality is a hypothesis of `step_respects_abs`;
* `cyc`/`fault` — written but never read (`Nes.clean`/`Junky`, `NesMario/Proofs/StepCong.lean`);
* `pad1` — overwritten by `step` before any read;
* `frameReady`/`frozen` — frame-boundary invariants (false in every reachable state, stage 2).

The 20 PPU pixel-pipeline fields used to be forgotten here; they are now carried by `GameState`
(they are read by `Ppu.tick`, and `zeroHit`/`overflow` are architectural), so the `withPipe`
lemmas of the S8 branch are superseded: the sharp stage-1 statement is `step_clean_abs` /
`next_eq_abs_step` in `NesMario/Proofs/Stage1.lean`.  Its former `CongF (step pad)` hypothesis is
now discharged by `NesMario/Proofs/StepCongCpuTick.lean`; `pad1` is irrelevant because `step`
overwrites it. See `notes/109-stage1-congruence-closed.md`. -/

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
