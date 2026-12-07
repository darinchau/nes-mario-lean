import NesMario.Proofs.CpuRegs
import NesMario.Bounds.RouteBlock
import NesMario.Static.StackShape
import NesMario.Static.RouteStoreCensus
import NesMario.Static.CfgStep

/-!
# PPU / CPU Non-Nesting NMI Discipline

Formalizes from `NesMario/Ppu.lean` and `NesMario/Cpu.lean` that Super Mario Bros.'
NMI handler (`$8082..$8181`) cannot be re-entered while active:

- **Part A (`PpuNmiInv`, `NmiDelayInv`, `poll_nmiEdge`)**:
  Across every PPU/bus operation, `nmiLine = true → nmiEnable = true ∧ vblank = true`,
  `nmiDelay = true → nmiShould = true`, and every `poll` synchronizes `nmiEdge = nmiLine`.
  Both `PpuNmiInv` and `NmiDelayInv` are preserved unconditionally by every `cpuTick`
  and hold at `smbBootState`.
- **Part B (`NmiQuiet`)**:
  Once `nmiEnable = false ∧ nmiLine = false ∧ nmiShould = false ∧ nmiDelay = false`,
  `Ppu.tick`, `poll`, all reads/DMA, and any instruction performing no PPUCTRL (`$2000`
  mirror) write with bit 7 set preserve `NmiQuiet` and cannot enter `interrupt`.
- **Part C (`cpuTick_817e_no_interrupt`)**:
  At `$817E: sta $2000` in the epilogue, even though bit 7 re-enables NMIs, `poll` sets
  `nmiDelay := old nmiShould = false`, so no `interrupt` runs on `$817E`; control always
  reaches `$8181: rti` cleanly, popping the handler stack frame before any NMI can fire.
- **Part D (`PpuCoordsOk`, `tickN_nmi_prologue_quiet`)**:
  Starting at `$8082` cleanly (`nmiShould = false`, `nmiDelay = false`, `nmiEdge = nmiLine`,
  `dmaPending = false`, `frozen = false`, `PpuCoordsOk`, `dotDistToVbl ≥ 100`), the
  5-instruction prologue (`$8082..$808C`) cannot trigger VBlank NMI rise, runs without
  `interrupt`, clears bit 7 of `Mirror_PPU_CTRL_REG1` (`$0778`), leaves `$808C: sta $2000`
  at `$808F`, and establishes `NmiQuiet`.
- **Part E (ROM certificates)**:
  Over all non-IRQ nodes of `shapeTable`, the only direct PPUCTRL writes are
  `[$8004, $808C, $816C, $817E, $8EED]` (plus 0 indexed and 9 indirect `(zp),y` writes),
  the only direct `Mirror_PPU_CTRL_REG1` (`$0778`) writes are
  `[$8087, $8EF0, $908E, $9094, $AFED]` (plus 39 indexed and 9 indirect `(zp),y` writes),
  `WritePPUReg1` (`$8EED`) is called only at `$8054`, `$8E23`, and `$8EA9`, and the
  ROM vector and prologue/epilogue/mask bytes match the expected opcodes and masks.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace NesMario

open NesMario.Static

/-! ## Part A: Scalar PPU projections & `NmiCore` for CPU combinators -/

syntax "mk_ppu_pure_pres " ident : command
macro_rules
  | `(mk_ppu_pure_pres $proj:ident) => do
    let s := match proj.getId with
      | Lean.Name.str _ fld => fld
      | n => toString n
    let mk := fun (p : String) => Lean.mkIdent (Lean.Name.mkSimple (p ++ "_" ++ s))
    let hIte : Lean.Term := mk "ite"
    let hVwr : Lean.Term := mk "vwrite"
    let hIncX : Lean.Term := mk "incX"
    let hIncY : Lean.Term := mk "incY"
    let hRstX : Lean.Term := mk "resetX"
    let hLoadBg : Lean.Term := mk "loadBg"
    let hClrFg : Lean.Term := mk "clearFg"
    let hEvalFg : Lean.Term := mk "evalFg"
    let hUpdFg1 : Lean.Term := mk "updFgOne"
    let hUpdFg : Lean.Term := mk "updFg"
    let hLoadFg : Lean.Term := mk "loadFg"
    let hBlend : Lean.Term := mk "blend"
    `(section
      private theorem $(mk "ite") {p : Prop} [Decidable p] (a b : Nes) :
          $proj (if p then a else b) = (if p then $proj a else $proj b) := by split <;> rfl
      private theorem $(mk "vwrite") (n : Nes) (a : UInt16) (v : UInt8) :
          $proj (Ppu.vwrite n a v) = $proj n := by simp [Ppu.vwrite, $hIte:term]
      private theorem $(mk "incX") (n : Nes) :
          $proj (Ppu.incX n) = $proj n := by simp [Ppu.incX, $hIte:term]
      private theorem $(mk "incY") (n : Nes) :
          $proj (Ppu.incY n) = $proj n := by simp [Ppu.incY, $hIte:term]
      private theorem $(mk "resetX") (n : Nes) :
          $proj (Ppu.resetX n) = $proj n := by simp [Ppu.resetX, $hIte:term]
      private theorem $(mk "resetY") (n : Nes) :
          $proj (Ppu.resetY n) = $proj n := by simp [Ppu.resetY, $hIte:term]
      private theorem $(mk "loadBg") (n : Nes) :
          $proj (Ppu.loadBg n) = $proj n := by
        simp [Ppu.loadBg, $hIncX:term, $hVwr:term, $hIte:term]
      private theorem $(mk "resetFg") (n : Nes) :
          $proj (Ppu.resetFg n) = $proj n := rfl
      private theorem $(mk "clearFg") (n : Nes) :
          $proj (Ppu.clearFg n) = $proj n := by simp [Ppu.clearFg, $hIte:term]
      private theorem $(mk "evalFg") (n : Nes) :
          $proj (Ppu.evalFg n) = $proj n := by simp [Ppu.evalFg, $hIte:term]
      private theorem $(mk "updFgOne") (n : Nes) (i : Nat) :
          $proj (Ppu.updFgOne n i) = $proj n := by simp [Ppu.updFgOne, $hIte:term]
      private theorem $(mk "updFg") (n : Nes) : $proj (Ppu.updFg n) = $proj n := by
        have fold (l : List Nat) (s : Nes) : $proj (l.foldl Ppu.updFgOne s) = $proj s := by
          induction l generalizing s with
          | nil => rfl
          | cons i l ih => rw [List.foldl_cons, ih, $hUpdFg1:term]
        simp [Ppu.updFg, fold, $hIte:term]
      private theorem $(mk "loadFg") (n : Nes) :
          $proj (Ppu.loadFg n) = $proj n := by simp [Ppu.loadFg, $hIte:term]
      private theorem $(mk "blend") (n : Nes) :
          $proj (Ppu.blend n) = $proj n := by simp [Ppu.blend, $hIte:term]
      private theorem $(mk "decayStep") (n : Nes) :
          $proj (Ppu.decayStep n) = $proj n := by simp [Ppu.decayStep, $hIte:term]
      private theorem $(mk "tickCommon") (n : Nes) :
          $proj (Ppu.tickCommon n) = $proj n := by simp [Ppu.tickCommon, $hIte:term]
      private theorem $(mk "dotVisible") (n : Nes) :
          $proj (Ppu.dotVisible n) = $proj n := by
        simp [Ppu.dotVisible, $hIte:term, $hLoadBg:term, $hIncY:term, $hRstX:term,
          $hUpdFg:term, $hClrFg:term, $hEvalFg:term, $hLoadFg:term, $hBlend:term]
    end)

mk_ppu_pure_pres Nes.nmiEnable
mk_ppu_pure_pres Nes.nmiLine
mk_ppu_pure_pres Nes.nmiEdge
mk_ppu_pure_pres Nes.nmiShould
mk_ppu_pure_pres Nes.nmiDelay
mk_ppu_pure_pres Nes.vblank
mk_ppu_pure_pres Nes.dx
mk_ppu_pure_pres Nes.dy
mk_ppu_pure_pres Nes.dmaPending
mk_ppu_pure_pres Nes.frozen

/-- Bundled projection of the 9 core PPU/NMI fields for CPU combinators.
    Excludes `frozen` so `Nes.setFault` trivially preserves `nmiCore`. -/
structure NmiCore where
  nmiEnable : Bool
  nmiLine : Bool
  nmiEdge : Bool
  nmiShould : Bool
  nmiDelay : Bool
  vblank : Bool
  dx : UInt16
  dy : UInt16
  dmaPending : Bool
  deriving DecidableEq

/-- Project the 9 core PPU/NMI fields from a `Nes` state. -/
def Nes.nmiCore (n : Nes) : NmiCore :=
  { nmiEnable := n.nmiEnable, nmiLine := n.nmiLine, nmiEdge := n.nmiEdge
    nmiShould := n.nmiShould, nmiDelay := n.nmiDelay, vblank := n.vblank
    dx := n.dx, dy := n.dy, dmaPending := n.dmaPending }

section FieldEqualities

private theorem setFault_nmiEnable (n : Nes) (m : String) : (n.setFault m).nmiEnable = n.nmiEnable := rfl
private theorem setFault_nmiLine (n : Nes) (m : String) : (n.setFault m).nmiLine = n.nmiLine := rfl
private theorem setFault_nmiEdge (n : Nes) (m : String) : (n.setFault m).nmiEdge = n.nmiEdge := rfl
private theorem setFault_nmiShould (n : Nes) (m : String) : (n.setFault m).nmiShould = n.nmiShould := rfl
private theorem setFault_nmiDelay (n : Nes) (m : String) : (n.setFault m).nmiDelay = n.nmiDelay := rfl
private theorem setFault_vblank (n : Nes) (m : String) : (n.setFault m).vblank = n.vblank := rfl
private theorem setFault_dx (n : Nes) (m : String) : (n.setFault m).dx = n.dx := rfl
private theorem setFault_dy (n : Nes) (m : String) : (n.setFault m).dy = n.dy := rfl
private theorem setFault_dmaPending (n : Nes) (m : String) : (n.setFault m).dmaPending = n.dmaPending := rfl

private theorem Ppu_tickWrap_vblank (n : Nes) : (Ppu.tickWrap n).vblank = n.vblank := by
  simp [Ppu.tickWrap, tickCommon_vblank, resetFg_vblank, decayStep_vblank, ite_vblank]

private theorem Ppu_tickWrap_nmiLine (n : Nes) : (Ppu.tickWrap n).nmiLine = n.nmiLine := by
  simp [Ppu.tickWrap, tickCommon_nmiLine, resetFg_nmiLine, decayStep_nmiLine, ite_nmiLine]

private theorem Ppu_tickWrap_nmiEnable (n : Nes) : (Ppu.tickWrap n).nmiEnable = n.nmiEnable := by
  simp [Ppu.tickWrap, tickCommon_nmiEnable, resetFg_nmiEnable, decayStep_nmiEnable, ite_nmiEnable]

private theorem Ppu_dotPrerender_nmiEnable (n : Nes) : (Ppu.dotPrerender n).nmiEnable = n.nmiEnable := by
  unfold Ppu.dotPrerender; extract_lets x n1 n2 n3 n4
  have h1 : n1.nmiEnable = n.nmiEnable := by dsimp [n1]; split <;> rfl
  have h2 : n2.nmiEnable = n1.nmiEnable := by dsimp [n2]; split <;> simp [loadBg_nmiEnable]
  have h3 : n3.nmiEnable = n2.nmiEnable := by dsimp [n3]; repeat' (first | simp [incY_nmiEnable, resetX_nmiEnable, resetY_nmiEnable] | split)
  have h4 : n4.nmiEnable = n3.nmiEnable := by dsimp [n4]; repeat' (first | simp [updFg_nmiEnable, loadFg_nmiEnable] | split)
  rw [← h1, ← h2, ← h3, ← h4]; split <;> rfl

private theorem Ppu_dotPrerender_nmiShould (n : Nes) : (Ppu.dotPrerender n).nmiShould = n.nmiShould := by
  unfold Ppu.dotPrerender; extract_lets x n1 n2 n3 n4
  have h1 : n1.nmiShould = n.nmiShould := by dsimp [n1]; split <;> rfl
  have h2 : n2.nmiShould = n1.nmiShould := by dsimp [n2]; split <;> simp [loadBg_nmiShould]
  have h3 : n3.nmiShould = n2.nmiShould := by dsimp [n3]; repeat' (first | simp [incY_nmiShould, resetX_nmiShould, resetY_nmiShould] | split)
  have h4 : n4.nmiShould = n3.nmiShould := by dsimp [n4]; repeat' (first | simp [updFg_nmiShould, loadFg_nmiShould] | split)
  rw [← h1, ← h2, ← h3, ← h4]; split <;> rfl

private theorem Ppu_dotPrerender_nmiDelay (n : Nes) : (Ppu.dotPrerender n).nmiDelay = n.nmiDelay := by
  unfold Ppu.dotPrerender; extract_lets x n1 n2 n3 n4
  have h1 : n1.nmiDelay = n.nmiDelay := by dsimp [n1]; split <;> rfl
  have h2 : n2.nmiDelay = n1.nmiDelay := by dsimp [n2]; split <;> simp [loadBg_nmiDelay]
  have h3 : n3.nmiDelay = n2.nmiDelay := by dsimp [n3]; repeat' (first | simp [incY_nmiDelay, resetX_nmiDelay, resetY_nmiDelay] | split)
  have h4 : n4.nmiDelay = n3.nmiDelay := by dsimp [n4]; repeat' (first | simp [updFg_nmiDelay, loadFg_nmiDelay] | split)
  rw [← h1, ← h2, ← h3, ← h4]; split <;> rfl

private theorem Ppu_dotPrerender_dy (n : Nes) : (Ppu.dotPrerender n).dy = n.dy := by
  unfold Ppu.dotPrerender; extract_lets x n1 n2 n3 n4
  have h1 : n1.dy = n.dy := by dsimp [n1]; split <;> rfl
  have h2 : n2.dy = n1.dy := by dsimp [n2]; split <;> simp [loadBg_dy]
  have h3 : n3.dy = n2.dy := by dsimp [n3]; repeat' (first | simp [incY_dy, resetX_dy, resetY_dy] | split)
  have h4 : n4.dy = n3.dy := by dsimp [n4]; repeat' (first | simp [updFg_dy, loadFg_dy] | split)
  rw [← h1, ← h2, ← h3, ← h4]; split <;> rfl

private theorem Ppu_dotPrerender_vblank (n : Nes) :
    (Ppu.dotPrerender n).vblank = if (n.dx == 1) = true then false else n.vblank := by
  unfold Ppu.dotPrerender; extract_lets x n1 n2 n3 n4
  have h1 : n1.vblank = if (n.dx == 1) = true then false else n.vblank := by dsimp [n1]; split <;> simp [*]
  have h2 : n2.vblank = n1.vblank := by dsimp [n2]; split <;> simp [loadBg_vblank]
  have h3 : n3.vblank = n2.vblank := by dsimp [n3]; repeat' (first | simp [incY_vblank, resetX_vblank, resetY_vblank] | split)
  have h4 : n4.vblank = n3.vblank := by dsimp [n4]; repeat' (first | simp [updFg_vblank, loadFg_vblank] | split)
  have h5 : (if (n4.rend && x == 339 && n4.oddLatch) = true then { n4 with dx := 340 } else n4).vblank = n4.vblank := by split <;> rfl
  exact h5.trans (h4.trans (h3.trans (h2.trans h1)))

private theorem Ppu_dotPrerender_nmiLine (n : Nes) :
    (Ppu.dotPrerender n).nmiLine = if (n.dx == 1) = true then false else n.nmiLine := by
  unfold Ppu.dotPrerender; extract_lets x n1 n2 n3 n4
  have h1 : n1.nmiLine = if (n.dx == 1) = true then false else n.nmiLine := by dsimp [n1]; split <;> simp [*]
  have h2 : n2.nmiLine = n1.nmiLine := by dsimp [n2]; split <;> simp [loadBg_nmiLine]
  have h3 : n3.nmiLine = n2.nmiLine := by dsimp [n3]; repeat' (first | simp [incY_nmiLine, resetX_nmiLine, resetY_nmiLine] | split)
  have h4 : n4.nmiLine = n3.nmiLine := by dsimp [n4]; repeat' (first | simp [updFg_nmiLine, loadFg_nmiLine] | split)
  have h5 : (if (n4.rend && x == 339 && n4.oddLatch) = true then { n4 with dx := 340 } else n4).nmiLine = n4.nmiLine := by split <;> rfl
  exact h5.trans (h4.trans (h3.trans (h2.trans h1)))

theorem Ppu_tick_nmiEnable (n : Nes) : (Ppu.tick n).nmiEnable = n.nmiEnable := by
  simp [Ppu.tick, Ppu.tickWrap, Ppu.tickNoWrap, Ppu.dotPrerender,
    tickCommon_nmiEnable, resetFg_nmiEnable, decayStep_nmiEnable, dotVisible_nmiEnable,
    loadBg_nmiEnable, incY_nmiEnable, resetX_nmiEnable, resetY_nmiEnable,
    updFg_nmiEnable, loadFg_nmiEnable, ite_nmiEnable]

theorem Ppu_tick_nmiEdge (n : Nes) : (Ppu.tick n).nmiEdge = n.nmiEdge := by
  simp [Ppu.tick, Ppu.tickWrap, Ppu.tickNoWrap, Ppu.dotPrerender,
    tickCommon_nmiEdge, resetFg_nmiEdge, decayStep_nmiEdge, dotVisible_nmiEdge,
    loadBg_nmiEdge, incY_nmiEdge, resetX_nmiEdge, resetY_nmiEdge,
    updFg_nmiEdge, loadFg_nmiEdge, ite_nmiEdge]

theorem Ppu_tick_nmiShould (n : Nes) : (Ppu.tick n).nmiShould = n.nmiShould := by
  simp [Ppu.tick, Ppu.tickWrap, Ppu.tickNoWrap, Ppu.dotPrerender,
    tickCommon_nmiShould, resetFg_nmiShould, decayStep_nmiShould, dotVisible_nmiShould,
    loadBg_nmiShould, incY_nmiShould, resetX_nmiShould, resetY_nmiShould,
    updFg_nmiShould, loadFg_nmiShould, ite_nmiShould]

theorem Ppu_tick_nmiDelay (n : Nes) : (Ppu.tick n).nmiDelay = n.nmiDelay := by
  simp [Ppu.tick, Ppu.tickWrap, Ppu.tickNoWrap, Ppu.dotPrerender,
    tickCommon_nmiDelay, resetFg_nmiDelay, decayStep_nmiDelay, dotVisible_nmiDelay,
    loadBg_nmiDelay, incY_nmiDelay, resetX_nmiDelay, resetY_nmiDelay,
    updFg_nmiDelay, loadFg_nmiDelay, ite_nmiDelay]

theorem Ppu_tick_dmaPending (n : Nes) : (Ppu.tick n).dmaPending = n.dmaPending := by
  simp [Ppu.tick, Ppu.tickWrap, Ppu.tickNoWrap, Ppu.dotPrerender,
    tickCommon_dmaPending, resetFg_dmaPending, decayStep_dmaPending, dotVisible_dmaPending,
    loadBg_dmaPending, incY_dmaPending, resetX_dmaPending, resetY_dmaPending,
    updFg_dmaPending, loadFg_dmaPending, ite_dmaPending]

theorem Ppu_tick_frozen (n : Nes) : (Ppu.tick n).frozen = n.frozen := by
  simp [Ppu.tick, Ppu.tickWrap, Ppu.tickNoWrap, Ppu.dotPrerender,
    tickCommon_frozen, resetFg_frozen, decayStep_frozen, dotVisible_frozen,
    loadBg_frozen, incY_frozen, resetX_frozen, resetY_frozen,
    updFg_frozen, loadFg_frozen, ite_frozen]

theorem Ppu_regRead_nmiEnable (n : Nes) (r : UInt16) : (Ppu.regRead n r).1.nmiEnable = n.nmiEnable := by
  unfold Ppu.regRead; repeat' split <;> simp [ite_nmiEnable, incX_nmiEnable, incY_nmiEnable]

theorem Ppu_regRead_nmiEdge (n : Nes) (r : UInt16) : (Ppu.regRead n r).1.nmiEdge = n.nmiEdge := by
  unfold Ppu.regRead; repeat' split <;> simp [ite_nmiEdge, incX_nmiEdge, incY_nmiEdge]

theorem Ppu_regRead_nmiShould (n : Nes) (r : UInt16) : (Ppu.regRead n r).1.nmiShould = n.nmiShould := by
  unfold Ppu.regRead; repeat' split <;> simp [ite_nmiShould, incX_nmiShould, incY_nmiShould]

theorem Ppu_regRead_nmiDelay (n : Nes) (r : UInt16) : (Ppu.regRead n r).1.nmiDelay = n.nmiDelay := by
  unfold Ppu.regRead; repeat' split <;> simp [ite_nmiDelay, incX_nmiDelay, incY_nmiDelay]

theorem Ppu_regRead_dx (n : Nes) (r : UInt16) : (Ppu.regRead n r).1.dx = n.dx := by
  unfold Ppu.regRead; repeat' split <;> simp [ite_dx, incX_dx, incY_dx]

theorem Ppu_regRead_dy (n : Nes) (r : UInt16) : (Ppu.regRead n r).1.dy = n.dy := by
  unfold Ppu.regRead; repeat' split <;> simp [ite_dy, incX_dy, incY_dy]

theorem Ppu_regRead_dmaPending (n : Nes) (r : UInt16) : (Ppu.regRead n r).1.dmaPending = n.dmaPending := by
  unfold Ppu.regRead; repeat' split <;> simp [ite_dmaPending, incX_dmaPending, incY_dmaPending]

theorem Ppu_regRead_frozen (n : Nes) (r : UInt16) : (Ppu.regRead n r).1.frozen = n.frozen := by
  unfold Ppu.regRead; repeat' split <;> simp [ite_frozen, incX_frozen, incY_frozen]

theorem Ppu_regWrite_nmiEdge (n : Nes) (r : UInt16) (v : UInt8) : (Ppu.regWrite n r v).nmiEdge = n.nmiEdge := by
  unfold Ppu.regWrite; split <;> simp [ite_nmiEdge, vwrite_nmiEdge, incX_nmiEdge, incY_nmiEdge]

theorem Ppu_regWrite_nmiShould (n : Nes) (r : UInt16) (v : UInt8) : (Ppu.regWrite n r v).nmiShould = n.nmiShould := by
  unfold Ppu.regWrite; split <;> simp [ite_nmiShould, vwrite_nmiShould, incX_nmiShould, incY_nmiShould]

theorem Ppu_regWrite_nmiDelay (n : Nes) (r : UInt16) (v : UInt8) : (Ppu.regWrite n r v).nmiDelay = n.nmiDelay := by
  unfold Ppu.regWrite; split <;> simp [ite_nmiDelay, vwrite_nmiDelay, incX_nmiDelay, incY_nmiDelay]

theorem Ppu_regWrite_dx (n : Nes) (r : UInt16) (v : UInt8) : (Ppu.regWrite n r v).dx = n.dx := by
  unfold Ppu.regWrite; split <;> simp [ite_dx, vwrite_dx, incX_dx, incY_dx]

theorem Ppu_regWrite_dy (n : Nes) (r : UInt16) (v : UInt8) : (Ppu.regWrite n r v).dy = n.dy := by
  unfold Ppu.regWrite; split <;> simp [ite_dy, vwrite_dy, incX_dy, incY_dy]

theorem Ppu_regWrite_dmaPending (n : Nes) (r : UInt16) (v : UInt8) : (Ppu.regWrite n r v).dmaPending = n.dmaPending := by
  unfold Ppu.regWrite; split <;> simp [ite_dmaPending, vwrite_dmaPending, incX_dmaPending, incY_dmaPending]

theorem Ppu_regWrite_frozen (n : Nes) (r : UInt16) (v : UInt8) : (Ppu.regWrite n r v).frozen = n.frozen := by
  unfold Ppu.regWrite; split <;> simp [ite_frozen, vwrite_frozen, incX_frozen, incY_frozen]

theorem Ppu_regWrite_vblank (n : Nes) (r : UInt16) (v : UInt8) : (Ppu.regWrite n r v).vblank = n.vblank := by
  unfold Ppu.regWrite; split <;> simp [ite_vblank, vwrite_vblank, incX_vblank, incY_vblank]

private theorem Ppu_regRead_ne2_nmiLine (n : Nes) (r : UInt16) (hr : r ≠ 2) :
    (Ppu.regRead n r).1.nmiLine = n.nmiLine := by
  unfold Ppu.regRead; split
  · contradiction
  · rfl
  · split
    · rfl
    · extract_lets val n1 n2
      have h1 : n1.nmiLine = n.nmiLine := by dsimp [n1]; split <;> rfl
      have h2 : n2.nmiLine = n1.nmiLine := by dsimp [n2]; split <;> simp [incY_nmiLine, incX_nmiLine]
      exact h2.trans h1
  · rfl

private theorem Ppu_regRead_ne2_vblank (n : Nes) (r : UInt16) (hr : r ≠ 2) :
    (Ppu.regRead n r).1.vblank = n.vblank := by
  unfold Ppu.regRead; split
  · contradiction
  · rfl
  · split
    · rfl
    · extract_lets val n1 n2
      have h1 : n1.vblank = n.vblank := by dsimp [n1]; split <;> rfl
      have h2 : n2.vblank = n1.vblank := by dsimp [n2]; split <;> simp [incY_vblank, incX_vblank]
      exact h2.trans h1
  · rfl

private theorem Ppu_regWrite_0_off (n : Nes) (v : UInt8) (hv : (v &&& 0x80 != 0) = false) :
    (Ppu.regWrite n 0 v).nmiEnable = false ∧ (Ppu.regWrite n 0 v).nmiLine = false := by
  unfold Ppu.regWrite
  change (v &&& 0x80 != 0) = false ∧ (if !(v &&& 0x80 != 0) then false else _) = false
  have hnot : (!(v &&& 0x80 != 0)) = true := by rw [hv]; rfl
  simp [hv]

theorem Ppu_regWrite_ne_nmiEnable (n : Nes) (r : UInt16) (v : UInt8) (hr : r ≠ 0) :
    (Ppu.regWrite n r v).nmiEnable = n.nmiEnable := by
  unfold Ppu.regWrite
  split
  · contradiction
  · rfl
  · rfl
  · dsimp only; split <;> rfl
  · dsimp only; split <;> rfl
  · dsimp only; split <;> rfl
  · simp [ite_nmiEnable, vwrite_nmiEnable, incX_nmiEnable, incY_nmiEnable]
  · rfl

theorem Ppu_regWrite_ne_nmiLine (n : Nes) (r : UInt16) (v : UInt8) (hr : r ≠ 0) :
    (Ppu.regWrite n r v).nmiLine = n.nmiLine := by
  unfold Ppu.regWrite
  split
  · contradiction
  · rfl
  · rfl
  · dsimp only; split <;> rfl
  · dsimp only; split <;> rfl
  · dsimp only; split <;> rfl
  · simp [ite_nmiLine, vwrite_nmiLine, incX_nmiLine, incY_nmiLine]
  · rfl

theorem readCpu_nmiEnable (n : Nes) (a : UInt16) : (readCpu n a).1.nmiEnable = n.nmiEnable := by
  unfold readCpu; repeat' (first | rfl | exact Ppu_regRead_nmiEnable .. | split)
theorem readCpu_nmiEdge (n : Nes) (a : UInt16) : (readCpu n a).1.nmiEdge = n.nmiEdge := by
  unfold readCpu; repeat' (first | rfl | exact Ppu_regRead_nmiEdge .. | split)
theorem readCpu_nmiShould (n : Nes) (a : UInt16) : (readCpu n a).1.nmiShould = n.nmiShould := by
  unfold readCpu; repeat' (first | rfl | exact Ppu_regRead_nmiShould .. | split)
theorem readCpu_nmiDelay (n : Nes) (a : UInt16) : (readCpu n a).1.nmiDelay = n.nmiDelay := by
  unfold readCpu; repeat' (first | rfl | exact Ppu_regRead_nmiDelay .. | split)
theorem readCpu_dx (n : Nes) (a : UInt16) : (readCpu n a).1.dx = n.dx := by
  unfold readCpu; repeat' (first | rfl | exact Ppu_regRead_dx .. | split)
theorem readCpu_dy (n : Nes) (a : UInt16) : (readCpu n a).1.dy = n.dy := by
  unfold readCpu; repeat' (first | rfl | exact Ppu_regRead_dy .. | split)
theorem readCpu_dmaPending (n : Nes) (a : UInt16) : (readCpu n a).1.dmaPending = n.dmaPending := by
  unfold readCpu; repeat' (first | rfl | exact Ppu_regRead_dmaPending .. | split)

theorem readCpu_frozen_ne (n : Nes) (a : UInt16) (hne : a ≠ 0x4015) : (readCpu n a).1.frozen = n.frozen := by
  unfold readCpu
  split; · rfl
  · split; · exact Ppu_regRead_frozen ..
    · split; · rfl
      · split; · rfl
        · split; · exact False.elim (hne (beq_iff_eq.mp ‹_›))
          · split; · rfl
            · split <;> rfl

private theorem Ppu_regRead_nmiLine_imp (n : Nes) (r : UInt16) :
    (Ppu.regRead n r).1.nmiLine = true → n.nmiLine = true := by
  by_cases h2 : r = 2
  · subst h2; unfold Ppu.regRead; intro h; simp at h
  · rw [Ppu_regRead_ne2_nmiLine n r h2]; exact id

theorem readCpu_nmiLine_imp (n : Nes) (a : UInt16) : (readCpu n a).1.nmiLine = true → n.nmiLine = true := by
  unfold readCpu
  repeat' (first | exact fun h => h | exact Ppu_regRead_nmiLine_imp _ _ | split)

theorem writeCpu_nmiEdge (n : Nes) (a : UInt16) (v : UInt8) : (writeCpu n a v).nmiEdge = n.nmiEdge := by
  unfold writeCpu; split <;> simp_all [Ppu_regWrite_nmiEdge, ite_nmiEdge, setFault_nmiEdge]
theorem writeCpu_nmiShould (n : Nes) (a : UInt16) (v : UInt8) : (writeCpu n a v).nmiShould = n.nmiShould := by
  unfold writeCpu; split <;> simp_all [Ppu_regWrite_nmiShould, ite_nmiShould, setFault_nmiShould]
theorem writeCpu_nmiDelay (n : Nes) (a : UInt16) (v : UInt8) : (writeCpu n a v).nmiDelay = n.nmiDelay := by
  unfold writeCpu; split <;> simp_all [Ppu_regWrite_nmiDelay, ite_nmiDelay, setFault_nmiDelay]
theorem writeCpu_dx (n : Nes) (a : UInt16) (v : UInt8) : (writeCpu n a v).dx = n.dx := by
  unfold writeCpu; split <;> simp_all [Ppu_regWrite_dx, ite_dx, setFault_dx]
theorem writeCpu_dy (n : Nes) (a : UInt16) (v : UInt8) : (writeCpu n a v).dy = n.dy := by
  unfold writeCpu; split <;> simp_all [Ppu_regWrite_dy, ite_dy, setFault_dy]

theorem writeCpu_dmaPending_ne (n : Nes) (a : UInt16) (v : UInt8) (hne : a ≠ 0x4014) :
    (writeCpu n a v).dmaPending = n.dmaPending := by
  unfold writeCpu
  split; · rfl
  · split; · exact Ppu_regWrite_dmaPending ..
    · split; · split <;> rfl
      · split; · exact False.elim (hne (beq_iff_eq.mp ‹_›))
        · split; · split <;> rfl
          · split <;> rfl

theorem writeCpu_frozen_ne (n : Nes) (a : UInt16) (v : UInt8) (hne : a ≠ 0x4015) :
    (writeCpu n a v).frozen = n.frozen := by
  unfold writeCpu
  split; · rfl
  · split; · exact Ppu_regWrite_frozen ..
    · split; · split <;> rfl
      · split; · rfl
        · split; · exact False.elim (hne (beq_iff_eq.mp ‹_›))
          · split <;> rfl

theorem rawRead_nmiDelay (n : Nes) (a : UInt16) : (rawRead n a).1.nmiDelay = n.nmiShould := by
  unfold rawRead
  rcases hrc : readCpu (ppu3pre (apuTick n)) a with ⟨m, v⟩
  change (Ppu.tick { m with openBus := v }).nmiShould = n.nmiShould
  rw [Ppu_tick_nmiShould]
  change m.nmiShould = n.nmiShould
  have hm : m = (readCpu (ppu3pre (apuTick n)) a).1 := by rw [hrc]
  rw [hm, readCpu_nmiShould, ppu3pre, Ppu_tick_nmiShould, Ppu_tick_nmiShould]
  rfl

theorem rawWrite_nmiDelay_of_nmiShould_false (n : Nes) (a : UInt16) (v : UInt8)
    (hs : n.nmiShould = false) : (rawWrite n a v).nmiDelay = false := by
  dsimp [rawWrite]
  change (Ppu.tick (writeCpu (ppu3pre (apuTick n)) a v)).nmiShould = false
  rw [Ppu_tick_nmiShould, writeCpu_nmiShould, ppu3pre, Ppu_tick_nmiShould, Ppu_tick_nmiShould]
  exact hs

end FieldEqualities

/-! ## Generic Monadic Combinators -/

/-- Generic monadic preservation combinator. -/
def InvM (P : Nes → Prop) {α : Type} (f : M α) : Prop :=
  ∀ n : Nes, P n → P (f.run n).2

theorem InvM.pure (P : Nes → Prop) {α : Type} (a : α) : InvM P (Pure.pure a : M α) :=
  fun _ h => h

theorem InvM.get (P : Nes → Prop) : InvM P (MonadState.get : M Nes) := fun _ h => h

theorem InvM.modify (P : Nes → Prop) {f : Nes → Nes} (hf : ∀ n, P n → P (f n)) :
    InvM P (modify f) := hf

theorem InvM.modifyGet (P : Nes → Prop) {α : Type} {f : Nes → α × Nes}
    (hf : ∀ n, P n → P (f n).2) : InvM P (modifyGet f) := hf

theorem InvM.bind {P : Nes → Prop} {α β : Type} {f : M α} {g : α → M β}
    (hf : InvM P f) (hg : ∀ a, InvM P (g a)) : InvM P (f >>= g) := by
  intro n hn
  change P ((g (f.run n).1).run (f.run n).2).2
  exact hg _ _ (hf n hn)

theorem InvM.ite {P : Nes → Prop} {α : Type} {c : Prop} [Decidable c] {f g : M α}
    (hf : InvM P f) (hg : InvM P g) : InvM P (if c then f else g) := by
  split
  · exact hf
  · exact hg

section BusInvMLift
variable {P : Nes → Prop}

theorem invM_dmaLoop_of (hrr : ∀ n a, P n → P (rawRead n a).1)
    (hrw4 : ∀ n v, P n → P (rawWrite n 0x2004 v)) :
    ∀ (base : UInt16) (i fuel : Nat) (n : Nes), P n → P (dmaLoop base i fuel n)
  | _, _, 0, _, hn => hn
  | base, i, fuel + 1, n, hn =>
    invM_dmaLoop_of hrr hrw4 base (i + 1) fuel _ (hrw4 _ _ (hrr n _ hn))

theorem invM_dma_of (hclr : ∀ n, P n → P { n with dmaPending := false })
    (hdum : ∀ n, P n → P (rawDummy n))
    (hrr : ∀ n a, P n → P (rawRead n a).1)
    (hrw4 : ∀ n v, P n → P (rawWrite n 0x2004 v)) :
    ∀ n, P n → P (dma n) := by
  intro n hn
  apply invM_dmaLoop_of hrr hrw4
  apply hdum
  split
  · exact hdum _ (hclr n hn)
  · exact hclr n hn

theorem invM_busRead_of (hdma : ∀ n, P n → P (dma n))
    (hrr : ∀ n a, P n → P (rawRead n a).1) :
    ∀ n a, P n → P (busRead n a).1 := by
  intro n a hn
  unfold busRead
  split
  · exact hrr _ a (hdma n hn)
  · exact hrr n a hn

theorem invM_addr_of (hpc : ∀ n, P n → P { n with pc := n.pc + 1 })
    (hta : ∀ n a, P n → P { n with ta := a })
    (hrm : ∀ n v, P n → P { n with rm := v })
    (hbr : ∀ n a, P n → P (busRead n a).1) :
    ∀ md : Mode, InvM P (addr md) := by
  have hfetch : InvM P fetch :=
    InvM.bind (InvM.modifyGet P fun n hn => hpc n hn)
      (fun _ => InvM.modifyGet P fun n hn => hbr n _ hn)
  have hrd : ∀ a, InvM P (rd a) := fun a => InvM.modifyGet P fun n hn => hbr n a hn
  have hrdM : ∀ a, InvM P (rdM a) := fun a =>
    InvM.bind (hrd a) (fun v => InvM.modify P fun n hn => hrm n v hn)
  have hgetTa : InvM P getTa := InvM.bind (InvM.get P) fun _ => InvM.pure P _
  have hsetTa : ∀ a, InvM P (setTa a) := fun a => InvM.modify P fun n hn => hta n a hn
  have hsetRm : ∀ v, InvM P (setRm v) := fun v => InvM.modify P fun n hn => hrm n v hn
  have hmAbw : InvM P mAbw :=
    InvM.bind hfetch (fun _ => InvM.bind hfetch (fun _ => hsetTa _))
  have hmAbsIdx : ∀ i fix, InvM P (mAbsIdx i fix) := fun _ _ =>
    InvM.bind hfetch (fun _ => InvM.bind hfetch (fun _ => InvM.bind (hrdM _) (fun _ =>
      InvM.ite (InvM.bind (hsetTa _) (fun _ =>
        InvM.ite (hrdM _) (InvM.pure P ()))) (hsetTa _))))
  have hmIxw : InvM P mIxw :=
    InvM.bind hfetch (fun _ => InvM.bind (hrdM _) (fun _ => InvM.bind (InvM.get P) (fun _ =>
      InvM.bind (hrd _) (fun _ => InvM.bind (hrd _) (fun _ => hsetTa _)))))
  have hmIy : ∀ fix, InvM P (mIy fix) := fun _ =>
    InvM.bind hfetch (fun _ => InvM.bind (hrd _) (fun _ => InvM.bind (InvM.get P) (fun _ =>
      InvM.bind (hrd _) (fun _ => InvM.bind (hrdM _) (fun _ =>
        InvM.ite (InvM.bind (hsetTa _) (fun _ => InvM.ite (hrdM _) (InvM.pure P ()))) (hsetTa _))))))
  have hmZi : ∀ i, InvM P (mZi i) := fun _ =>
    InvM.bind hfetch (fun _ => InvM.bind (hrdM _) (fun _ => hsetTa _))
  intro md
  cases md with
  | imp => exact InvM.bind (InvM.get P) (fun _ => hrdM _)
  | acc => exact InvM.bind (InvM.get P) (fun _ => hrdM _)
  | imm => exact InvM.bind hfetch hsetRm
  | abw => exact hmAbw
  | abr => exact InvM.bind hmAbw (fun _ => InvM.bind hgetTa (fun _ => hrdM _))
  | axr => exact InvM.bind (InvM.get P) (fun _ => hmAbsIdx _ true)
  | axw => exact InvM.bind (InvM.get P) (fun _ => hmAbsIdx _ false)
  | axm => exact InvM.bind (InvM.get P) (fun _ => InvM.bind (hmAbsIdx _ false) (fun _ =>
      InvM.bind hgetTa (fun _ => hrdM _)))
  | ayr => exact InvM.bind (InvM.get P) (fun _ => hmAbsIdx _ true)
  | ayw => exact InvM.bind (InvM.get P) (fun _ => hmAbsIdx _ false)
  | aym => exact InvM.bind (InvM.get P) (fun _ => InvM.bind (hmAbsIdx _ false) (fun _ =>
      InvM.bind hgetTa (fun _ => hrdM _)))
  | ixw => exact hmIxw
  | ixr => exact InvM.bind hmIxw (fun _ => InvM.bind hgetTa (fun _ => hrdM _))
  | iyr => exact hmIy true
  | iyw => exact hmIy false
  | iym => exact InvM.bind (hmIy false) (fun _ => InvM.bind hgetTa (fun _ => hrdM _))
  | zpw => exact InvM.bind hfetch (fun v => hsetTa v.toUInt16)
  | zpr => exact InvM.bind hfetch (fun v => InvM.bind (hsetTa v.toUInt16) (fun _ =>
      InvM.bind hgetTa (fun _ => hrdM _)))
  | zxw => exact InvM.bind (InvM.get P) (fun _ => hmZi _)
  | zxr => exact InvM.bind (InvM.get P) (fun _ => InvM.bind (hmZi _) (fun _ =>
      InvM.bind hgetTa (fun _ => hrdM _)))
  | zyw => exact InvM.bind (InvM.get P) (fun _ => hmZi _)
  | zyr => exact InvM.bind (InvM.get P) (fun _ => InvM.bind (hmZi _) (fun _ =>
      InvM.bind hgetTa (fun _ => hrdM _)))
  | rel => exact InvM.bind hfetch (fun _ => hsetTa _)
  | ind => exact InvM.bind hfetch (fun _ => InvM.bind hfetch (fun _ =>
      InvM.bind (hrd _) (fun _ => InvM.bind (hrd _) (fun _ => hsetTa _))))

/-- Non-memory-writing `exec` invariant: requires no `wr` hypothesis (only `push`). -/
theorem invM_exec_nonwrite (P : Nes → Prop)
    (hcore : ∀ n m : Nes, m.nmiCore = n.nmiCore → P n → P m)
    (hrd : ∀ a, InvM P (rd a))
    (hpush : ∀ v, InvM P (push v))
    (hbrk : InvM P (exec Mn.BRK))
    (mn : Mn) (hnw : writesMemMn mn = false) : InvM P (exec mn) := by
  have hm : ∀ (g : Nes → Nes), (∀ n, (g n).nmiCore = n.nmiCore) → InvM P (modify g) :=
    fun g hg => InvM.modify P (fun n hn => hcore n (g n) (hg n) hn)
  have hmg : ∀ {α} (g : Nes → α × Nes), (∀ n, (g n).2.nmiCore = n.nmiCore) → InvM P (modifyGet g) :=
    fun g hg => InvM.modifyGet P (fun n hn => hcore n (g n).2 (hg n) hn)
  have hpullS : InvM P pullS := hmg _ fun _ => rfl
  have hgetTa : InvM P getTa := InvM.bind (InvM.get P) fun _ => InvM.pure P _
  have hbr : ∀ c : Bool, InvM P (branch c) := fun c => by
    unfold branch
    exact InvM.ite
      (InvM.bind (InvM.get P) fun _ => InvM.bind (hrd _) fun _ =>
        InvM.bind hgetTa fun _ => InvM.ite (InvM.bind (hrd _) fun _ => hm _ fun _ => rfl) (hm _ fun _ => rfl))
      (InvM.pure P ())
  have hsetA : ∀ v, InvM P (setA v) := fun _ => hm _ fun _ => rfl
  have hsetX : ∀ v, InvM P (setX v) := fun _ => hm _ fun _ => rfl
  have hflag : ∀ f, InvM P (flag f) := fun _ => InvM.bind (InvM.get P) fun _ => InvM.pure P _
  have hmodP : ∀ g, InvM P (modP g) := fun _ => hm _ fun _ => rfl
  have haccOp : ∀ f, InvM P (accOp f) := fun _ =>
    InvM.bind (InvM.get P) fun _ => InvM.bind (hflag _) fun _ => hm _ fun _ => rfl
  cases mn <;> simp only [writesMemMn] at hnw
  case STA | STX | STY | SAX | SHA | SHX | SHY | TAS | ASL | LSR | ROL | ROR | INC | DEC |
      SLO | RLA | SRE | RRA | DCP | ISC => cases hnw
  case BRK => exact hbrk
  case LDA | LDX | LDY | ADC | SBC | USB | BIT | LAS | ANE | JAM | TXS | JMP |
      CLC | SEC | CLI | SEI | CLD | SED | CLV =>
    exact InvM.bind (InvM.get P) fun _ => hm _ fun _ => rfl
  case AND | ORA | EOR | CMP | CPX | CPY | INX | INY | DEX | DEY | TAX | TAY | TXA | TYA | TSX =>
    exact InvM.bind (InvM.get P) fun _ => InvM.bind (InvM.get P) fun _ => hm _ fun _ => rfl
  case NOP => exact InvM.bind (InvM.get P) fun _ => InvM.pure P ()
  case LAX | LXA => exact InvM.bind (InvM.get P) fun _ => InvM.bind (hsetA _) fun _ => hsetX _
  case ANC => exact InvM.bind (InvM.get P) fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hsetA _) fun _ => hmodP _
  case ALR => exact InvM.bind (InvM.get P) fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hmodP _) fun _ => hsetA _
  case ARR => exact InvM.bind (InvM.get P) fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hflag _) fun _ => InvM.bind (InvM.get P) fun _ => hm _ fun _ => rfl
  case SBX => exact InvM.bind (InvM.get P) fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (InvM.get P) fun _ => hm _ fun _ => rfl
  case AAL | LAR | RAL | RAR => exact InvM.bind (InvM.get P) fun _ => haccOp _
  case BCC | BCS | BNE | BEQ | BPL | BMI | BVC | BVS => exact InvM.bind (InvM.get P) fun _ => InvM.bind (hflag _) fun _ => hbr _
  case PHA | PHP => exact InvM.bind (InvM.get P) fun _ => InvM.bind (InvM.get P) fun _ => hpush _
  case PLA | PLP => exact InvM.bind (InvM.get P) fun _ => InvM.bind hpullS fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hrd _) fun _ => InvM.bind (hrd _) fun _ => hm _ fun _ => rfl
  case JSR => exact InvM.bind (InvM.get P) fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hrd _) fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hpush _) fun _ => InvM.bind (hpush _) fun _ => hm _ fun _ => rfl
  case RTS => exact InvM.bind (InvM.get P) fun _ => InvM.bind hpullS fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hrd _) fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hrd _) fun _ => InvM.bind (hrd _) fun _ => InvM.bind hpullS fun _ => InvM.bind (hrd _) fun _ => hm _ fun _ => rfl
  case RTI => exact InvM.bind (InvM.get P) fun _ => InvM.bind hpullS fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hrd _) fun _ => InvM.bind (hrd _) fun _ => InvM.bind (hmodP _) fun _ => InvM.bind hpullS fun _ => InvM.bind (hrd _) fun _ => InvM.bind hpullS fun _ => InvM.bind (hrd _) fun _ => hm _ fun _ => rfl

/-- General `exec` invariant theorem covering both non-writing and writing opcodes. -/
theorem invM_exec_general (P : Nes → Prop)
    (hcore : ∀ n m : Nes, m.nmiCore = n.nmiCore → P n → P m)
    (hrd : ∀ a, InvM P (rd a))
    (hwr : ∀ a v, InvM P (wr a v))
    (hbrk : InvM P (exec Mn.BRK))
    (mn : Mn) : InvM P (exec mn) := by
  have hm : ∀ (g : Nes → Nes), (∀ n, (g n).nmiCore = n.nmiCore) → InvM P (modify g) :=
    fun g hg => InvM.modify P (fun n hn => hcore n (g n) (hg n) hn)
  have hmg : ∀ {α} (g : Nes → α × Nes), (∀ n, (g n).2.nmiCore = n.nmiCore) → InvM P (modifyGet g) :=
    fun g hg => InvM.modifyGet P (fun n hn => hcore n (g n).2 (hg n) hn)
  have hpush : ∀ v : UInt8, InvM P (push v) := fun v =>
    InvM.bind (hmg _ fun _ => rfl) (fun s => hwr (0x100 ||| s.toUInt16) v)
  by_cases hnw : writesMemMn mn = false
  · exact invM_exec_nonwrite P hcore hrd hpush hbrk mn hnw
  · have hmodP : ∀ g, InvM P (modP g) := fun _ => hm _ fun _ => rfl
    have hsetA : ∀ v, InvM P (setA v) := fun _ => hm _ fun _ => rfl
    have hsetRm : ∀ v, InvM P (setRm v) := fun _ => hm _ fun _ => rfl
    have hadc : ∀ v, InvM P (adc v) := fun _ => hm _ fun _ => rfl
    have hcmp : ∀ a b, InvM P (cmp a b) := fun _ _ => hm _ fun _ => rfl
    have hgetTa : InvM P getTa := InvM.bind (InvM.get P) fun _ => InvM.pure P _
    have hflag : ∀ f, InvM P (flag f) := fun _ => InvM.bind (InvM.get P) fun _ => InvM.pure P _
    have hrmw : ∀ f : UInt8 → Bool → UInt8 × Option Bool, InvM P (rmw f) := fun f => by
      unfold rmw
      refine InvM.bind hgetTa fun _ => InvM.bind (InvM.get P) fun _ =>
        InvM.bind (hwr _ _) fun _ => InvM.bind (hflag _) fun _ => ?_
      split
      exact InvM.bind (hmodP _) fun _ => InvM.bind (hsetRm _) fun _ => hwr _ _
    cases mn <;> simp only [writesMemMn] at hnw
    case STA | STX | STY | SHX | SHY =>
      exact InvM.bind (InvM.get P) fun _ => InvM.bind hgetTa fun _ => InvM.bind (InvM.get P) fun _ => hwr _ _
    case SAX | SHA =>
      exact InvM.bind (InvM.get P) fun _ => InvM.bind hgetTa fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (InvM.get P) fun _ => hwr _ _
    case TAS =>
      exact InvM.bind (InvM.get P) fun _ => InvM.bind hgetTa fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hm _ fun _ => rfl) fun _ => hwr _ _
    case ASL | LSR | ROL | ROR | INC | DEC =>
      exact InvM.bind (InvM.get P) fun _ => hrmw _
    case SLO | SRE =>
      exact InvM.bind (InvM.get P) fun _ => InvM.bind hgetTa fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hwr _ _) fun _ => InvM.bind (hmodP _) fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hsetA _) fun _ => InvM.bind (hwr _ _) fun _ => hsetRm _
    case RLA =>
      exact InvM.bind (InvM.get P) fun _ => InvM.bind hgetTa fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hwr _ _) fun _ => InvM.bind (hflag _) fun _ => InvM.bind (hmodP _) fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hsetA _) fun _ => InvM.bind (hwr _ _) fun _ => hsetRm _
    case RRA =>
      exact InvM.bind (InvM.get P) fun _ => InvM.bind hgetTa fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hwr _ _) fun _ => InvM.bind (hflag _) fun _ => InvM.bind (hmodP _) fun _ => InvM.bind (hadc _) fun _ => InvM.bind (hwr _ _) fun _ => hsetRm _
    case DCP =>
      exact InvM.bind (InvM.get P) fun _ => InvM.bind hgetTa fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hwr _ _) fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hcmp _ _) fun _ => InvM.bind (hwr _ _) fun _ => hsetRm _
    case ISC =>
      exact InvM.bind (InvM.get P) fun _ => InvM.bind hgetTa fun _ => InvM.bind (InvM.get P) fun _ => InvM.bind (hwr _ _) fun _ => InvM.bind (hadc _) fun _ => InvM.bind (hwr _ _) fun _ => hsetRm _
    all_goals exact False.elim (hnw trivial)

end BusInvMLift

/-! ## Part A Theorems: `PpuNmiInv`, `NmiDelayInv`, `poll_nmiEdge` -/

/-- PPU NMI line is asserted only when NMI is enabled and VBlank is active. -/
def PpuNmiInv (n : Nes) : Prop :=
  n.nmiLine = true → n.nmiEnable = true ∧ n.vblank = true

/-- Every `poll` synchronizes `nmiEdge = nmiLine`. -/
theorem poll_nmiEdge (n : Nes) : (poll n).nmiEdge = (poll n).nmiLine := rfl

private theorem Ppu_dotPrerender_ppuNmiInv (n : Nes) (h : PpuNmiInv n) :
    PpuNmiInv (Ppu.dotPrerender n) := by
  intro hl
  rw [Ppu_dotPrerender_nmiLine] at hl
  rw [Ppu_dotPrerender_nmiEnable, Ppu_dotPrerender_vblank]
  by_cases hx1 : (n.dx == 1) = true
  · simp only [hx1, ↓reduceIte] at hl; cases hl
  · simp only [hx1, Bool.false_eq_true, ↓reduceIte] at hl ⊢; exact h hl

theorem Ppu_tick_ppuNmiInv (n : Nes) (h : PpuNmiInv n) : PpuNmiInv (Ppu.tick n) := by
  unfold Ppu.tick
  split
  · intro hl; rw [Ppu_tickWrap_nmiLine] at hl; rw [Ppu_tickWrap_nmiEnable, Ppu_tickWrap_vblank]; exact h hl
  · unfold Ppu.tickNoWrap; dsimp only
    intro hl
    rw [tickCommon_nmiLine] at hl; rw [tickCommon_nmiEnable, tickCommon_vblank]
    by_cases hy0 : n.dy < 240
    · simp only [hy0, ↓reduceIte] at hl ⊢
      rw [dotVisible_nmiLine] at hl; rw [dotVisible_nmiEnable, dotVisible_vblank]; exact h hl
    · simp only [hy0, ↓reduceIte] at hl ⊢
      by_cases hy240 : (n.dy == 240 && n.dx == 0) = true
      · simp only [hy240] at hl ⊢; exact h hl
      · simp only [hy240, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        by_cases hy261 : (n.dy == 261) = true
        · simp only [hy261] at hl ⊢
          exact Ppu_dotPrerender_ppuNmiInv { n with dx := n.dx + 1 } h hl
        · simp only [hy261, Bool.false_eq_true, ↓reduceIte] at hl ⊢
          by_cases hvbl : (n.dx == 0 && n.dy == 241) = true
          · simp only [hvbl, ↓reduceIte] at hl ⊢
            by_cases hpv : (!n.preventVbl) = true
            · simp only [hpv, ↓reduceIte] at hl ⊢
              cases hlL : n.nmiLine <;> cases hlE : n.nmiEnable
              · simp [hlL, hlE] at hl
              · simp
              · exact (h hlL).elim (fun he _ => by rw [hlE] at he; cases he)
              · simp
            · simp only [hpv] at hl ⊢; exact h hl
          · simp only [hvbl] at hl ⊢; exact h hl

theorem Ppu_regRead_ppuNmiInv (n : Nes) (r : UInt16) (h : PpuNmiInv n) :
    PpuNmiInv (Ppu.regRead n r).1 := by
  by_cases h2 : r = 2
  · subst h2; unfold Ppu.regRead; intro hl; simp at hl
  · intro hl
    rw [Ppu_regRead_ne2_nmiLine n r h2] at hl
    rw [Ppu_regRead_nmiEnable, Ppu_regRead_ne2_vblank n r h2]
    exact h hl

theorem Ppu_regWrite_ppuNmiInv (n : Nes) (r : UInt16) (v : UInt8) (h : PpuNmiInv n) :
    PpuNmiInv (Ppu.regWrite n r v) := by
  by_cases hr0 : r = 0
  · subst hr0; intro hl
    unfold Ppu.regWrite at hl ⊢
    change (if !(v &&& 0x80 != 0) then false else if n.vblank then true else n.nmiLine) = true at hl
    change (v &&& 0x80 != 0) = true ∧ n.vblank = true
    by_cases hne : (v &&& 0x80 != 0) = true
    · have hnot : (!(v &&& 0x80 != 0)) = false := by rw [hne]; rfl
      simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hl
      by_cases hvb : n.vblank = true
      · exact ⟨hne, hvb⟩
      · simp only [hvb] at hl
        exact ⟨hne, (h hl).2⟩
    · have hf : (v &&& 0x80 != 0) = false := Bool.eq_false_iff.mpr hne
      have hnot : (!(v &&& 0x80 != 0)) = true := by rw [hf]; rfl
      simp only [hnot, ↓reduceIte] at hl
      cases hl
  · intro hl
    rw [Ppu_regWrite_ne_nmiLine n r v hr0] at hl
    rw [Ppu_regWrite_ne_nmiEnable n r v hr0, Ppu_regWrite_vblank]
    exact h hl

theorem rawRead_ppuNmiInv (n : Nes) (a : UInt16) (h : PpuNmiInv n) :
    PpuNmiInv (rawRead n a).1 := by
  have hpre : PpuNmiInv (ppu3pre (apuTick n)) := Ppu_tick_ppuNmiInv _ (Ppu_tick_ppuNmiInv _ h)
  have h1 : PpuNmiInv (readCpu (ppu3pre (apuTick n)) a).1 := by
    unfold readCpu; repeat' (first | exact hpre | exact Ppu_regRead_ppuNmiInv _ _ hpre | split)
  exact Ppu_tick_ppuNmiInv _ h1

theorem rawWrite_ppuNmiInv (n : Nes) (a : UInt16) (v : UInt8) (h : PpuNmiInv n) :
    PpuNmiInv (rawWrite n a v) := by
  have hpre : PpuNmiInv (ppu3pre (apuTick n)) := Ppu_tick_ppuNmiInv _ (Ppu_tick_ppuNmiInv _ h)
  have h1 : PpuNmiInv (writeCpu (ppu3pre (apuTick n)) a v) := by
    unfold writeCpu; repeat' (first | exact hpre | exact Ppu_regWrite_ppuNmiInv _ _ _ hpre | split)
  exact Ppu_tick_ppuNmiInv _ h1

theorem rawDummy_ppuNmiInv (n : Nes) (h : PpuNmiInv n) : PpuNmiInv (rawDummy n) :=
  Ppu_tick_ppuNmiInv _ (Ppu_tick_ppuNmiInv _ (Ppu_tick_ppuNmiInv _ h))

theorem dma_ppuNmiInv (n : Nes) (h : PpuNmiInv n) : PpuNmiInv (dma n) :=
  invM_dma_of (fun _ h => h) rawDummy_ppuNmiInv rawRead_ppuNmiInv
    (fun m v hm => rawWrite_ppuNmiInv m 0x2004 v hm) n h

theorem busRead_ppuNmiInv (n : Nes) (a : UInt16) (h : PpuNmiInv n) : PpuNmiInv (busRead n a).1 :=
  invM_busRead_of dma_ppuNmiInv rawRead_ppuNmiInv n a h

theorem addr_ppuNmiInv (md : Mode) : InvM PpuNmiInv (addr md) :=
  invM_addr_of (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h) busRead_ppuNmiInv md

private theorem ppuNmiInv_brk : InvM PpuNmiInv (exec Mn.BRK) := by
  have hrd : ∀ a, InvM PpuNmiInv (rd a) := fun a => InvM.modifyGet PpuNmiInv (fun n hn => busRead_ppuNmiInv n a hn)
  have hwr : ∀ a v, InvM PpuNmiInv (wr a v) := fun a v => InvM.modify PpuNmiInv (fun n hn => rawWrite_ppuNmiInv n a v hn)
  have hpush : ∀ v, InvM PpuNmiInv (push v) := fun v => InvM.bind (InvM.modifyGet PpuNmiInv fun _ h => h) (fun s => hwr _ v)
  dsimp only [exec]
  exact InvM.bind (InvM.get PpuNmiInv) fun _ => InvM.bind (InvM.modify PpuNmiInv fun _ h => h) fun _ =>
    InvM.bind (InvM.get PpuNmiInv) fun _ => InvM.bind (hpush _) fun _ => InvM.bind (hpush _) fun _ =>
    InvM.bind (InvM.get PpuNmiInv) fun _ => InvM.bind (InvM.modify PpuNmiInv fun _ h => h) fun _ =>
    InvM.bind (InvM.get PpuNmiInv) fun _ => InvM.bind (hpush _) fun _ =>
    InvM.bind (InvM.modify PpuNmiInv fun _ h => h) fun _ =>
    InvM.bind (hrd _) fun _ => InvM.bind (hrd _) fun _ => InvM.modify PpuNmiInv fun _ h => h

theorem exec_ppuNmiInv (mn : Mn) : InvM PpuNmiInv (exec mn) :=
  invM_exec_general PpuNmiInv
    (fun n m hc h => by
      intro hl
      have hL : m.nmiLine = n.nmiLine := congrArg NmiCore.nmiLine hc
      have hE : m.nmiEnable = n.nmiEnable := congrArg NmiCore.nmiEnable hc
      have hV : m.vblank = n.vblank := congrArg NmiCore.vblank hc
      rw [hL] at hl; rw [hE, hV]; exact h hl)
    (fun a => InvM.modifyGet PpuNmiInv (fun n hn => busRead_ppuNmiInv n a hn))
    (fun a v => InvM.modify PpuNmiInv (fun n hn => rawWrite_ppuNmiInv n a v hn))
    ppuNmiInv_brk mn

theorem interrupt_ppuNmiInv : InvM PpuNmiInv interrupt := by
  have hrd : ∀ a, InvM PpuNmiInv (rd a) := fun a => InvM.modifyGet PpuNmiInv (fun n hn => busRead_ppuNmiInv n a hn)
  have hwr : ∀ a v, InvM PpuNmiInv (wr a v) := fun a v => InvM.modify PpuNmiInv (fun n hn => rawWrite_ppuNmiInv n a v hn)
  have hpush : ∀ v, InvM PpuNmiInv (push v) := fun v => InvM.bind (InvM.modifyGet PpuNmiInv fun _ h => h) (fun s => hwr _ v)
  unfold interrupt
  exact InvM.bind (InvM.get PpuNmiInv) fun _ => InvM.bind (hrd _) fun _ =>
    InvM.bind (InvM.get PpuNmiInv) fun _ => InvM.bind (hrd _) fun _ =>
    InvM.bind (InvM.get PpuNmiInv) fun _ => InvM.bind (hpush _) fun _ =>
    InvM.bind (hpush _) fun _ => InvM.bind (InvM.get PpuNmiInv) fun _ =>
    InvM.ite (InvM.bind (InvM.modify PpuNmiInv fun _ h => h) fun _ =>
      InvM.bind (InvM.get PpuNmiInv) fun _ => InvM.bind (hpush _) fun _ =>
      InvM.bind (InvM.modify PpuNmiInv fun _ h => h) fun _ => InvM.bind (hrd _) fun _ =>
      InvM.bind (hrd _) fun _ => InvM.modify PpuNmiInv fun _ h => h)
      (InvM.bind (InvM.modify PpuNmiInv fun _ h => h) fun _ =>
        InvM.bind (InvM.modify PpuNmiInv fun _ h => h) fun _ =>
        InvM.bind (InvM.get PpuNmiInv) fun _ => InvM.bind (hpush _) fun _ =>
        InvM.bind (InvM.modify PpuNmiInv fun _ h => h) fun _ => InvM.bind (hrd _) fun _ =>
        InvM.bind (hrd _) fun _ => InvM.modify PpuNmiInv fun _ h => h)

theorem cpuTick_ppuNmiInv : InvM PpuNmiInv cpuTick := by
  unfold cpuTick
  exact InvM.bind (InvM.get PpuNmiInv) fun _ =>
    InvM.ite (InvM.pure PpuNmiInv ())
      (InvM.bind (InvM.modifyGet PpuNmiInv fun n hn => busRead_ppuNmiInv { n with pc := n.pc + 1 } _ hn) fun opc =>
        InvM.bind (addr_ppuNmiInv opTable[opc.toNat]!.2) fun _ =>
          InvM.bind (exec_ppuNmiInv opTable[opc.toNat]!.1) fun _ =>
            InvM.bind (InvM.get PpuNmiInv) fun _ =>
              InvM.ite interrupt_ppuNmiInv (InvM.pure PpuNmiInv ()))

theorem smbBootState_nmi_fields :
    smbBootState.nmiEnable = false ∧ smbBootState.nmiLine = false ∧
    smbBootState.nmiEdge = false ∧ smbBootState.nmiShould = false ∧
    smbBootState.nmiDelay = false ∧ smbBootState.vblank = false ∧
    smbBootState.dx = 29 ∧ smbBootState.dy = 0 ∧ smbBootState.dmaPending = false := by
  native_decide

theorem ppuNmiInv_boot : PpuNmiInv smbBootState := by
  intro hl; rw [smbBootState_nmi_fields.2.1] at hl; cases hl

/-- `nmiDelay` is latched strictly from prior `nmiShould`, so whenever `nmiDelay = true`,
    `nmiShould = true` also holds (never fires IRQ instead of NMI!). -/
def NmiDelayInv (n : Nes) : Prop :=
  n.nmiDelay = true → n.nmiShould = true

theorem poll_nmiDelayInv (n : Nes) (_h : NmiDelayInv n) : NmiDelayInv (poll n) := by
  intro hd
  change n.nmiShould = true at hd
  change (n.nmiShould || !n.nmiEdge && n.nmiLine) = true
  rw [hd]; rfl

theorem rawRead_nmiDelayInv (n : Nes) (a : UInt16) (h : NmiDelayInv n) : NmiDelayInv (rawRead n a).1 := by
  dsimp [rawRead]
  apply poll_nmiDelayInv
  intro hd
  rw [Ppu_tick_nmiDelay, readCpu_nmiDelay, ppu3pre, Ppu_tick_nmiDelay, Ppu_tick_nmiDelay] at hd
  rw [Ppu_tick_nmiShould, readCpu_nmiShould, ppu3pre, Ppu_tick_nmiShould, Ppu_tick_nmiShould]
  exact h hd

theorem rawWrite_nmiDelayInv (n : Nes) (a : UInt16) (v : UInt8) (h : NmiDelayInv n) :
    NmiDelayInv (rawWrite n a v) := by
  dsimp [rawWrite]
  apply poll_nmiDelayInv
  intro hd
  rw [Ppu_tick_nmiDelay, writeCpu_nmiDelay, ppu3pre, Ppu_tick_nmiDelay, Ppu_tick_nmiDelay] at hd
  rw [Ppu_tick_nmiShould, writeCpu_nmiShould, ppu3pre, Ppu_tick_nmiShould, Ppu_tick_nmiShould]
  exact h hd

theorem rawDummy_nmiDelayInv (n : Nes) (h : NmiDelayInv n) : NmiDelayInv (rawDummy n) := by
  dsimp [rawDummy]
  apply poll_nmiDelayInv
  intro hd
  rw [Ppu_tick_nmiDelay, ppu3pre, Ppu_tick_nmiDelay, Ppu_tick_nmiDelay] at hd
  rw [Ppu_tick_nmiShould, ppu3pre, Ppu_tick_nmiShould, Ppu_tick_nmiShould]
  exact h hd

theorem dma_nmiDelayInv (n : Nes) (h : NmiDelayInv n) : NmiDelayInv (dma n) :=
  invM_dma_of (fun _ h => h) rawDummy_nmiDelayInv rawRead_nmiDelayInv
    (fun m v hm => rawWrite_nmiDelayInv m 0x2004 v hm) n h

theorem busRead_nmiDelayInv (n : Nes) (a : UInt16) (h : NmiDelayInv n) : NmiDelayInv (busRead n a).1 :=
  invM_busRead_of dma_nmiDelayInv rawRead_nmiDelayInv n a h

theorem addr_nmiDelayInv (md : Mode) : InvM NmiDelayInv (addr md) :=
  invM_addr_of (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h) busRead_nmiDelayInv md

private theorem exec_brk_nmiDelay (n : Nes) : ((exec Mn.BRK).run n).2.nmiDelay = false := by
  dsimp only [exec, bind, StateT.bind, get, MonadState.get, modify, MonadStateOf.modifyGet,
    modP, push, wr, rd, pure, Pure.pure]
  rfl

private theorem nmiDelayInv_brk : InvM NmiDelayInv (exec Mn.BRK) := fun n _ hd => by
  rw [exec_brk_nmiDelay n] at hd; cases hd

theorem exec_nmiDelayInv (mn : Mn) : InvM NmiDelayInv (exec mn) :=
  invM_exec_general NmiDelayInv
    (fun n m hc h => by
      intro hl
      have hD : m.nmiDelay = n.nmiDelay := congrArg NmiCore.nmiDelay hc
      have hS : m.nmiShould = n.nmiShould := congrArg NmiCore.nmiShould hc
      rw [hD] at hl; rw [hS]; exact h hl)
    (fun a => InvM.modifyGet NmiDelayInv (fun n hn => busRead_nmiDelayInv n a hn))
    (fun a v => InvM.modify NmiDelayInv (fun n hn => rawWrite_nmiDelayInv n a v hn))
    nmiDelayInv_brk mn

private def InvMR (P Q : Nes → Prop) {α : Type} (f : M α) : Prop :=
  ∀ n : Nes, P n → Q (f.run n).2

private theorem InvMR.bind {P Q R : Nes → Prop} {α β : Type} {f : M α} {g : α → M β}
    (hf : InvMR P Q f) (hg : ∀ a, InvMR Q R (g a)) : InvMR P R (f >>= g) := fun n hn =>
  hg _ _ (hf n hn)

private theorem InvMR.ite {P Q : Nes → Prop} {α : Type} {c : Prop} [Decidable c] {f g : M α}
    (hf : InvMR P Q f) (hg : InvMR P Q g) : InvMR P Q (if c then f else g) := by
  split <;> assumption

theorem interrupt_nmiDelayInv : InvM NmiDelayInv interrupt := by
  let T : Nes → Prop := fun _ => True
  let S0 : Nes → Prop := fun n => n.nmiShould = false
  have hgetT : InvMR T T (MonadState.get : M Nes) := fun _ _ => trivial
  have hgetS0 : InvMR S0 S0 (MonadState.get : M Nes) := fun _ h => h
  have hrdT : ∀ a, InvMR T T (rd a) := fun _ _ _ => trivial
  have hpushT : ∀ v, InvMR T T (push v) := fun _ _ _ => trivial
  have hclr : InvMR T S0 (modify fun n : Nes => { n with nmiShould := false }) := fun _ _ => rfl
  have hfltT : ∀ msg, InvMR T T (fault msg) := fun _ _ _ => trivial
  have hpush_nd : ∀ v, InvMR S0 NmiDelayInv (push v) := fun v =>
    InvMR.bind (show InvMR S0 S0 (modifyGet fun n : Nes => (n.s, { n with s := n.s - 1 })) from fun _ h => h)
      (fun sp => show InvMR S0 NmiDelayInv (wr (0x100 ||| sp.toUInt16) v) from
        fun m hm hd => Bool.noConfusion ((rawWrite_nmiDelay_of_nmiShould_false m (0x100 ||| sp.toUInt16) v hm).symm.trans hd))
  have hmodP : ∀ g, InvMR NmiDelayInv NmiDelayInv (modP g) := fun _ _ h => h
  have hrdND : ∀ a, InvMR NmiDelayInv NmiDelayInv (rd a) := fun a =>
    fun n hn => busRead_nmiDelayInv n a hn
  have hpcND : ∀ lo hi : UInt8, InvMR NmiDelayInv NmiDelayInv
      (modify fun n : Nes => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) }) :=
    fun _ _ _ h => h
  have hmr : InvMR T NmiDelayInv interrupt := by
    unfold interrupt
    exact InvMR.bind hgetT fun _ => InvMR.bind (hrdT _) fun _ =>
      InvMR.bind hgetT fun _ => InvMR.bind (hrdT _) fun _ =>
      InvMR.bind hgetT fun _ => InvMR.bind (hpushT _) fun _ =>
      InvMR.bind (hpushT _) fun _ => InvMR.bind hgetT fun _ =>
      InvMR.ite (InvMR.bind hclr fun _ => InvMR.bind hgetS0 fun _ =>
        InvMR.bind (hpush_nd _) fun _ => InvMR.bind (hmodP _) fun _ =>
        InvMR.bind (hrdND _) fun _ => InvMR.bind (hrdND _) fun _ => hpcND _ _)
        (InvMR.bind (hfltT _) fun _ => InvMR.bind hclr fun _ => InvMR.bind hgetS0 fun _ =>
          InvMR.bind (hpush_nd _) fun _ => InvMR.bind (hmodP _) fun _ =>
          InvMR.bind (hrdND _) fun _ => InvMR.bind (hrdND _) fun _ => hpcND _ _)
  intro n _
  exact hmr n trivial

theorem cpuTick_nmiDelayInv : InvM NmiDelayInv cpuTick := by
  unfold cpuTick
  exact InvM.bind (InvM.get NmiDelayInv) fun _ =>
    InvM.ite (InvM.pure NmiDelayInv ())
      (InvM.bind (InvM.modifyGet NmiDelayInv fun n hn => busRead_nmiDelayInv { n with pc := n.pc + 1 } _ hn) fun opc =>
        InvM.bind (addr_nmiDelayInv opTable[opc.toNat]!.2) fun _ =>
          InvM.bind (exec_nmiDelayInv opTable[opc.toNat]!.1) fun _ =>
            InvM.bind (InvM.get NmiDelayInv) fun _ =>
              InvM.ite interrupt_nmiDelayInv (InvM.pure NmiDelayInv ()))

theorem nmiDelayInv_boot : NmiDelayInv smbBootState := by
  intro hd; rw [smbBootState_nmi_fields.2.2.2.2.1] at hd; cases hd

theorem nmiDelayInv_tickN_from : ∀ (k : Nat) (n : Nes), NmiDelayInv n →
    NmiDelayInv (NesMario.Bounds.tickN k n)
  | 0, _, h => h
  | k + 1, n, h => nmiDelayInv_tickN_from k (cpuTick.run n).2 (cpuTick_nmiDelayInv n h)

theorem nmiDelayInv_tickN (k : Nat) : NmiDelayInv (NesMario.Bounds.tickN k smbBootState) :=
  nmiDelayInv_tickN_from k smbBootState nmiDelayInv_boot

/-! ## Part B: `NmiQuiet` inside the NMI handler -/

/-- The PPUCTRL NMI-enable latch and all three NMI pipeline latches are quiet (false). -/
def NmiQuiet (n : Nes) : Prop :=
  n.nmiEnable = false ∧ n.nmiLine = false ∧ n.nmiShould = false ∧ n.nmiDelay = false

/-- CPU address writes PPUCTRL (`$2000` mirrored every 8 bytes up to `$3FFF`). -/
def isPpuCtrl (a : UInt16) : Bool :=
  decide (0x2000 ≤ a ∧ a < 0x4000) && (a &&& 7 == 0)

theorem nmiQuiet_boot : NmiQuiet smbBootState :=
  ⟨smbBootState_nmi_fields.1, smbBootState_nmi_fields.2.1,
   smbBootState_nmi_fields.2.2.2.1, smbBootState_nmi_fields.2.2.2.2.1⟩

private theorem Ppu_dotPrerender_nmiQuiet (n : Nes) (h : NmiQuiet n) :
    NmiQuiet (Ppu.dotPrerender n) := by
  refine ⟨(Ppu_dotPrerender_nmiEnable n).trans h.1, ?_,
    (Ppu_dotPrerender_nmiShould n).trans h.2.2.1, (Ppu_dotPrerender_nmiDelay n).trans h.2.2.2⟩
  rw [Ppu_dotPrerender_nmiLine]
  split
  · rfl
  · exact h.2.1

theorem Ppu_tick_nmiQuiet (n : Nes) (h : NmiQuiet n) : NmiQuiet (Ppu.tick n) := by
  unfold Ppu.tick
  split
  · exact ⟨(Ppu_tickWrap_nmiEnable n).trans h.1, (Ppu_tickWrap_nmiLine n).trans h.2.1,
      by simp [Ppu.tickWrap, tickCommon_nmiShould, resetFg_nmiShould, decayStep_nmiShould, ite_nmiShould, h.2.2.1],
      by simp [Ppu.tickWrap, tickCommon_nmiDelay, resetFg_nmiDelay, decayStep_nmiDelay, ite_nmiDelay, h.2.2.2]⟩
  · unfold Ppu.tickNoWrap; dsimp only
    by_cases hy0 : n.dy < 240
    · simp only [hy0, ↓reduceIte]
      exact ⟨by simp [tickCommon_nmiEnable, dotVisible_nmiEnable, h.1],
        by simp [tickCommon_nmiLine, dotVisible_nmiLine, h.2.1],
        by simp [tickCommon_nmiShould, dotVisible_nmiShould, h.2.2.1],
        by simp [tickCommon_nmiDelay, dotVisible_nmiDelay, h.2.2.2]⟩
    · simp only [hy0, ↓reduceIte]
      by_cases hy240 : (n.dy == 240 && n.dx == 0) = true
      · simp only [hy240, ↓reduceIte]
        exact ⟨(tickCommon_nmiEnable _).trans h.1, (tickCommon_nmiLine _).trans h.2.1,
          (tickCommon_nmiShould _).trans h.2.2.1, (tickCommon_nmiDelay _).trans h.2.2.2⟩
      · simp only [hy240]
        by_cases hy261 : (n.dy == 261) = true
        · simp only [hy261, ↓reduceIte]
          have hp := Ppu_dotPrerender_nmiQuiet { n with dx := n.dx + 1 } h
          exact ⟨(tickCommon_nmiEnable _).trans hp.1, (tickCommon_nmiLine _).trans hp.2.1,
            (tickCommon_nmiShould _).trans hp.2.2.1, (tickCommon_nmiDelay _).trans hp.2.2.2⟩
        · simp only [hy261]
          by_cases hvbl : (n.dx == 0 && n.dy == 241) = true
          · simp only [hvbl, ↓reduceIte]
            by_cases hpv : (!n.preventVbl) = true
            · simp only [hpv, ↓reduceIte]
              refine ⟨(tickCommon_nmiEnable _).trans h.1, ?_, (tickCommon_nmiShould _).trans h.2.2.1,
                (tickCommon_nmiDelay _).trans h.2.2.2⟩
              rw [tickCommon_nmiLine]; rw [h.2.1, h.1]; rfl
            · simp only [hpv]
              exact ⟨(tickCommon_nmiEnable _).trans h.1, (tickCommon_nmiLine _).trans h.2.1,
                (tickCommon_nmiShould _).trans h.2.2.1, (tickCommon_nmiDelay _).trans h.2.2.2⟩
          · simp only [hvbl]
            exact ⟨(tickCommon_nmiEnable _).trans h.1, (tickCommon_nmiLine _).trans h.2.1,
              (tickCommon_nmiShould _).trans h.2.2.1, (tickCommon_nmiDelay _).trans h.2.2.2⟩

theorem poll_nmiQuiet (n : Nes) (h : NmiQuiet n) : NmiQuiet (poll n) := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.1⟩
  change (n.nmiShould || !n.nmiEdge && n.nmiLine) = false
  rw [h.2.2.1, h.2.1]
  simp [Bool.and_false]

theorem rawRead_nmiQuiet (n : Nes) (a : UInt16) (h : NmiQuiet n) : NmiQuiet (rawRead n a).1 := by
  dsimp [rawRead, ppu3pre]
  apply poll_nmiQuiet
  apply Ppu_tick_nmiQuiet
  have hpre : NmiQuiet (Ppu.tick (Ppu.tick (apuTick n))) := Ppu_tick_nmiQuiet _ (Ppu_tick_nmiQuiet _ h)
  exact ⟨(readCpu_nmiEnable _ a).trans hpre.1,
    by cases hl : (readCpu (Ppu.tick (Ppu.tick (apuTick n))) a).1.nmiLine
       · rfl
       · exact absurd (readCpu_nmiLine_imp _ a hl) (by rw [hpre.2.1]; decide),
    (readCpu_nmiShould _ a).trans hpre.2.2.1, (readCpu_nmiDelay _ a).trans hpre.2.2.2⟩

theorem rawDummy_nmiQuiet (n : Nes) (h : NmiQuiet n) : NmiQuiet (rawDummy n) := by
  unfold rawDummy ppu3pre
  exact poll_nmiQuiet _ (Ppu_tick_nmiQuiet _ (Ppu_tick_nmiQuiet _ (Ppu_tick_nmiQuiet _ h)))

theorem rawWrite_nmiQuiet (n : Nes) (a : UInt16) (v : UInt8) (h : NmiQuiet n)
    (hsafe : isPpuCtrl a = false ∨ (v &&& 0x80 != 0) = false) : NmiQuiet (rawWrite n a v) := by
  dsimp [rawWrite, ppu3pre]
  apply poll_nmiQuiet
  apply Ppu_tick_nmiQuiet
  have hpre : NmiQuiet (Ppu.tick (Ppu.tick (apuTick n))) := Ppu_tick_nmiQuiet _ (Ppu_tick_nmiQuiet _ h)
  have hwc : (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v).nmiEnable = false ∧
      (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v).nmiLine = false := by
    unfold writeCpu
    split
    · exact ⟨hpre.1, hpre.2.1⟩
    · rename_i hge
      split
      · rename_i hlt2
        have ha2 : decide (0x2000 ≤ a ∧ a < 0x4000) = true := decide_eq_true
          ⟨Nat.not_lt.mp (by change ¬ a.toNat < 0x2000 at hge; exact hge), hlt2⟩
        by_cases hr0 : a &&& 7 = 0
        · have hctrl : isPpuCtrl a = true := by simp [isPpuCtrl, ha2, hr0]
          rcases hsafe with hf | hv
          · rw [hctrl] at hf; cases hf
          · rw [hr0]; exact Ppu_regWrite_0_off _ v hv
        · exact ⟨(Ppu_regWrite_ne_nmiEnable _ (a &&& 7) v hr0).trans hpre.1,
                 (Ppu_regWrite_ne_nmiLine _ (a &&& 7) v hr0).trans hpre.2.1⟩
      · split; · split <;> exact ⟨hpre.1, hpre.2.1⟩
        · split; · exact ⟨hpre.1, hpre.2.1⟩
          · split; · split <;> exact ⟨hpre.1, hpre.2.1⟩
            · split <;> exact ⟨hpre.1, hpre.2.1⟩
  exact ⟨hwc.1, hwc.2, (writeCpu_nmiShould _ a v).trans hpre.2.2.1, (writeCpu_nmiDelay _ a v).trans hpre.2.2.2⟩

theorem dma_nmiQuiet (n : Nes) (h : NmiQuiet n) : NmiQuiet (dma n) :=
  invM_dma_of (fun _ h => h) rawDummy_nmiQuiet rawRead_nmiQuiet
    (fun m v hm => rawWrite_nmiQuiet m 0x2004 v hm (Or.inl rfl)) n h

theorem busRead_nmiQuiet (n : Nes) (a : UInt16) (h : NmiQuiet n) : NmiQuiet (busRead n a).1 :=
  invM_busRead_of dma_nmiQuiet rawRead_nmiQuiet n a h

theorem addr_nmiQuiet (md : Mode) : InvM NmiQuiet (addr md) :=
  invM_addr_of (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h) busRead_nmiQuiet md

/-- Write-safety side condition for `cpuTick_nmiQuiet`: covers all non-writing opcodes
    and all official store/RMW opcodes (writing off `$2000` mirrors, or storing bit 7 = 0). -/
def NmiWriteSafe (postAddr : Nes) (mn : Mn) : Prop :=
  writesMemMn mn = true →
    (mn = .STA ∧ (isPpuCtrl postAddr.ta = false ∨ (postAddr.a &&& 0x80 != 0) = false)) ∨
    (mn = .STX ∧ (isPpuCtrl postAddr.ta = false ∨ (postAddr.x &&& 0x80 != 0) = false)) ∨
    (mn = .STY ∧ (isPpuCtrl postAddr.ta = false ∨ (postAddr.y &&& 0x80 != 0) = false)) ∨
    ((mn = .ASL ∨ mn = .LSR ∨ mn = .ROL ∨ mn = .ROR ∨ mn = .INC ∨ mn = .DEC) ∧
      isPpuCtrl postAddr.ta = false)

theorem exec_nmiQuiet (s : Nes) (mn : Mn) (hq : NmiQuiet s) (hsafe : NmiWriteSafe s mn) :
    NmiQuiet ((exec mn).run s).2 := by
  have hpush_safe : ∀ v : UInt8, InvM NmiQuiet (push v) := fun v =>
    InvM.bind (InvM.modifyGet NmiQuiet fun _ h => h) fun sp =>
      InvM.modify NmiQuiet fun m hm =>
        rawWrite_nmiQuiet m (0x100 ||| sp.toUInt16) v hm
          (Or.inl ((by decide : ∀ x : UInt8, isPpuCtrl (0x100 ||| x.toUInt16) = false) sp))
  have hrd : ∀ a, InvM NmiQuiet (rd a) := fun a n hn => busRead_nmiQuiet n a hn
  have hbrk : InvM NmiQuiet (exec Mn.BRK) := by
    dsimp only [exec]
    exact InvM.bind (InvM.get NmiQuiet) fun _ => InvM.bind (InvM.modify NmiQuiet fun _ h => h) fun _ =>
      InvM.bind (InvM.get NmiQuiet) fun _ => InvM.bind (hpush_safe _) fun _ => InvM.bind (hpush_safe _) fun _ =>
      InvM.bind (InvM.get NmiQuiet) fun _ => InvM.bind (InvM.modify NmiQuiet fun _ h => ⟨h.1, h.2.1, rfl, h.2.2.2⟩) fun _ =>
      InvM.bind (InvM.get NmiQuiet) fun _ => InvM.bind (hpush_safe _) fun _ =>
      InvM.bind (InvM.modify NmiQuiet fun _ h => h) fun _ =>
      InvM.bind (hrd _) fun _ => InvM.bind (hrd _) fun _ =>
      InvM.modify NmiQuiet fun _ h => ⟨h.1, h.2.1, h.2.2.1, rfl⟩
  by_cases hwm : writesMemMn mn = true
  · rcases hsafe hwm with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨hm, hnp⟩
    · exact rawWrite_nmiQuiet s s.ta s.a hq hc
    · exact rawWrite_nmiQuiet s s.ta s.x hq hc
    · exact rawWrite_nmiQuiet s s.ta s.y hq hc
    · have hflag : ∀ fl, InvM NmiQuiet (flag fl) := fun _ => InvM.bind (InvM.get NmiQuiet) fun _ => InvM.pure NmiQuiet _
      have hmodP : ∀ g, InvM NmiQuiet (modP g) := fun _ _ h => h
      have hsetRm : ∀ v, InvM NmiQuiet (setRm v) := fun _ _ h => h
      have hrmw : ∀ f : UInt8 → Bool → UInt8 × Option Bool,
          NmiQuiet ((rmw f).run s).2 := fun f => by
        have htail : InvM NmiQuiet (do
            let m := (← get).rm; wr s.ta m
            let (r, c) := f m (← flag Flag.C)
            modP fun p => setNZ (match c with | some c => setFlag p Flag.C c | none => p) r
            setRm r; wr s.ta r) := by
          refine InvM.bind (InvM.get NmiQuiet) fun _ =>
            InvM.bind (fun m hm => rawWrite_nmiQuiet m s.ta _ hm (Or.inl hnp)) fun _ =>
            InvM.bind (hflag _) fun _ => ?_
          split
          exact InvM.bind (hmodP _) fun _ => InvM.bind (hsetRm _) fun _ =>
            fun m hm => rawWrite_nmiQuiet m s.ta _ hm (Or.inl hnp)
        exact htail s hq
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hrmw (fun m c => match aslF m c with | (r, c) => (r, some c))
      · exact hrmw (fun m c => match lsrF m c with | (r, c) => (r, some c))
      · exact hrmw (fun m c => match rolF m c with | (r, c) => (r, some c))
      · exact hrmw (fun m c => match rorF m c with | (r, c) => (r, some c))
      · exact hrmw (fun m _ => (m + 1, none))
      · exact hrmw (fun m _ => (m - 1, none))
  · have hnw : writesMemMn mn = false := Bool.eq_false_iff.mpr hwm
    exact invM_exec_nonwrite NmiQuiet
      (fun n m hc h =>
        ⟨(congrArg NmiCore.nmiEnable hc).trans h.1,
         (congrArg NmiCore.nmiLine hc).trans h.2.1,
         (congrArg NmiCore.nmiShould hc).trans h.2.2.1,
         (congrArg NmiCore.nmiDelay hc).trans h.2.2.2⟩)
      hrd hpush_safe hbrk mn hnw s hq

theorem cpuTick_nmiQuiet (n : Nes) (hq : NmiQuiet n)
    (hsafe : let (opc, s1) := fetch.run n
             let (mn, md) := opTable[opc.toNat]!
             let s2 := ((addr md).run s1).2
             NmiWriteSafe s2 mn) :
    NmiQuiet (cpuTick.run n).2 ∧
      (n.frozen = false →
        (cpuTick.run n).2 =
          let (opc, s1) := fetch.run n
          let (mn, md) := opTable[opc.toNat]!
          ((exec mn).run ((addr md).run s1).2).2) := by
  by_cases hfz : n.frozen = true
  · refine ⟨by unfold cpuTick; simp [hfz, hq], fun hf => by rw [hf] at hfz; cases hfz⟩
  · have hfn : n.frozen = false := Bool.eq_false_iff.mpr hfz
    rcases hfeq : fetch.run n with ⟨opc, s1⟩
    rw [hfeq] at hsafe
    dsimp only at hsafe ⊢
    rcases hopeq : opTable[opc.toNat]! with ⟨mn, md⟩
    rw [hopeq] at hsafe
    dsimp only at hsafe ⊢
    have hs1 : s1 = (fetch.run n).2 := by rw [hfeq]
    have hq1 : NmiQuiet s1 := by rw [hs1]; exact busRead_nmiQuiet { n with pc := n.pc + 1 } _ hq
    have hq2 : NmiQuiet ((addr md).run s1).2 := addr_nmiQuiet md s1 hq1
    have hq3 : NmiQuiet ((exec mn).run ((addr md).run s1).2).2 := exec_nmiQuiet _ mn hq2 hsafe
    have hnd : ((exec mn).run ((addr md).run s1).2).2.nmiDelay = false := hq3.2.2.2
    have hrun := cpuTick_run_core n mn md hfn (by rw [hfeq, hopeq]) (by rw [hfeq, hopeq])
      (by simpa [StateT.run_bind, ← hs1] using hnd)
    have h2 : (cpuTick.run n).2 = ((exec mn).run ((addr md).run s1).2).2 := by
      have h' := congrArg Prod.snd hrun
      simpa [StateT.run_bind, ← hs1] using h'
    exact ⟨h2 ▸ hq3, fun _ => h2⟩

/-! ## Part C: `$817E: sta $2000` epilogue runs without firing `interrupt` -/

private theorem epilogue_bytes :
    romByteAt 0x817E = 0x8D ∧ romByteAt 0x817F = 0x00 ∧ romByteAt 0x8180 = 0x20 := by
  native_decide

private def withTa (s : Nes) (a : UInt16) : Nes := { s with ta := a }
private def withRm (s : Nes) (v : UInt8) : Nes := { s with rm := v }
private def withLda (s : Nes) (v : UInt8) : Nes := { s with a := v, p := setNZ s.p v }

private theorem addr_imm_run (s : Nes) : ((addr Mode.imm).run s).2 = { (fetch.run s).2 with rm := (fetch.run s).1 } := rfl

private theorem mAbw_run (s s2 s3 : Nes) (lo hi : UInt8) (a : UInt16)
    (h1 : (fetch.run s).1 = lo) (hs2 : (fetch.run s).2 = s2)
    (h2 : (fetch.run s2).1 = hi) (hs3 : (fetch.run s2).2 = s3)
    (ha : lo.toUInt16 ||| (hi.toUInt16 <<< 8) = a) :
    (mAbw.run s).2 = withTa s3 a := by
  have h : (mAbw.run s).2 =
      withTa (fetch.run (fetch.run s).2).2
        ((fetch.run s).1.toUInt16 ||| ((fetch.run (fetch.run s).2).1.toUInt16 <<< 8)) := rfl
  rw [h, h1, hs2, h2, hs3, ha]

private theorem rdM_run (s : Nes) (a : UInt16) :
    ((rdM a).run s).2 = withRm (busRead s a).1 (busRead s a).2 := rfl

private theorem addr_abr_step (s : Nes) :
    ((addr Mode.abr).run s).2 = ((rdM (mAbw.run s).2.ta).run (mAbw.run s).2).2 := by
  simp only [addr, StateT.run_bind, getTa, StateT.run_get]; rfl

private theorem addr_abr_run_eq (s s2 s3 : Nes) (lo hi : UInt8) (a : UInt16)
    (h1 : (fetch.run s).1 = lo) (hs2 : (fetch.run s).2 = s2)
    (h2 : (fetch.run s2).1 = hi) (hs3 : (fetch.run s2).2 = s3)
    (ha : lo.toUInt16 ||| (hi.toUInt16 <<< 8) = a) :
    ((addr Mode.abr).run s).2 =
      withRm (busRead (withTa s3 a) a).1 (busRead (withTa s3 a) a).2 := by
  rw [addr_abr_step, mAbw_run s s2 s3 lo hi a h1 hs2 h2 hs3 ha]
  have hta : (withTa s3 a).ta = a := rfl
  rw [hta, rdM_run]

private theorem cpuTick_run_core_snd (n : Nes) (mn : Mn) (md : Mode) (hf : n.frozen = false)
    (hmn : (opTable[(fetch.run n).1.toNat]!).1 = mn)
    (hmd : (opTable[(fetch.run n).1.toNat]!).2 = md)
    (hnmi : (((exec mn).run ((addr md).run (fetch.run n).2).2).2).nmiDelay = false) :
    (cpuTick.run n).2 = ((exec mn).run ((addr md).run (fetch.run n).2).2).2 := by
  have h := congrArg Prod.snd (cpuTick_run_core n mn md hf hmn hmd (by simpa [StateT.run_bind] using hnmi))
  simpa [StateT.run_bind] using h

private theorem exec_and_run (s : Nes) : ((exec Mn.AND).run s).2 = { s with a := s.a &&& s.rm, p := setNZ s.p (s.a &&& s.rm) } := rfl
private theorem exec_sta_withTa (s : Nes) (a : UInt16) :
    ((exec Mn.STA).run (withTa s a)).2 = rawWrite (withTa s a) a s.a := rfl
private theorem exec_lda_withRm (s : Nes) (v : UInt8) :
    ((exec Mn.LDA).run (withRm s v)).2 = withLda (withRm s v) v := rfl

private theorem cpuTick_sta_abw (n s1 s2 s3 : Nes) (lo hi : UInt8) (a : UInt16)
    (hfz : n.frozen = false)
    (hf1 : (fetch.run n).1 = 0x8D) (hs1 : (fetch.run n).2 = s1)
    (hf2 : (fetch.run s1).1 = lo) (hs2 : (fetch.run s1).2 = s2)
    (hf3 : (fetch.run s2).1 = hi) (hs3 : (fetch.run s2).2 = s3)
    (ha : lo.toUInt16 ||| (hi.toUInt16 <<< 8) = a)
    (hnd : (rawWrite (withTa s3 a) a s3.a).nmiDelay = false) :
    (cpuTick.run n).2 = rawWrite (withTa s3 a) a s3.a := by
  have hop : opTable[(fetch.run n).1.toNat]! = (Mn.STA, Mode.abw) := by rw [hf1]; rfl
  have haddr : ((addr Mode.abw).run s1).2 = withTa s3 a :=
    mAbw_run s1 s2 s3 lo hi a hf2 hs2 hf3 hs3 ha
  have hexec : ((exec Mn.STA).run ((addr Mode.abw).run (fetch.run n).2).2).2 =
      rawWrite (withTa s3 a) a s3.a := by
    rw [hs1, haddr, exec_sta_withTa]
  have hcore := cpuTick_run_core_snd n Mn.STA Mode.abw hfz
    (congrArg Prod.fst hop) (congrArg Prod.snd hop) (by rw [hexec]; exact hnd)
  exact hcore.trans hexec

private theorem cpuTick_lda_abr (n s1 s2 s3 : Nes) (lo hi : UInt8) (a : UInt16)
    (hfz : n.frozen = false)
    (hf1 : (fetch.run n).1 = 0xAD) (hs1 : (fetch.run n).2 = s1)
    (hf2 : (fetch.run s1).1 = lo) (hs2 : (fetch.run s1).2 = s2)
    (hf3 : (fetch.run s2).1 = hi) (hs3 : (fetch.run s2).2 = s3)
    (ha : lo.toUInt16 ||| (hi.toUInt16 <<< 8) = a)
    (hnd : (busRead (withTa s3 a) a).1.nmiDelay = false) :
    (cpuTick.run n).2 = withLda (withRm (busRead (withTa s3 a) a).1 (busRead (withTa s3 a) a).2)
      (busRead (withTa s3 a) a).2 := by
  have hop : opTable[(fetch.run n).1.toNat]! = (Mn.LDA, Mode.abr) := by rw [hf1]; rfl
  have haddr := addr_abr_run_eq s1 s2 s3 lo hi a hf2 hs2 hf3 hs3 ha
  have hexec : ((exec Mn.LDA).run ((addr Mode.abr).run (fetch.run n).2).2).2 =
      withLda (withRm (busRead (withTa s3 a) a).1 (busRead (withTa s3 a) a).2)
        (busRead (withTa s3 a) a).2 := by
    rw [hs1, haddr, exec_lda_withRm]
  have hcore := cpuTick_run_core_snd n Mn.LDA Mode.abr hfz
    (congrArg Prod.fst hop) (congrArg Prod.snd hop) (by rw [hexec]; exact hnd)
  exact hcore.trans hexec

/-- At `$817E: sta $2000`, `NmiQuiet` guarantees `nmiDelay = false` even after `$2000`
    re-enables NMI, so `cpuTick` reaches `$8181: rti` without entering `interrupt`. -/
theorem cpuTick_817e_no_interrupt (n : Nes)
    (hprg : n.prg = smbPrg) (hpc : n.pc = 0x817E) (hfz : n.frozen = false) (hq : NmiQuiet n) :
    (cpuTick.run n).2.pc = 0x8181 := by
  obtain ⟨s1, hs1⟩ : ∃ s1, (fetch.run n).2 = s1 := ⟨_, rfl⟩
  have hf1 : (fetch.run n).1 = 0x8D := by
    rw [fetch_eq_romByteAt n (by rw [hpc]; decide) hprg, hpc]
    exact epilogue_bytes.1
  have h1pc : s1.pc = 0x817F := by
    rw [← hs1, fetch_run_pc, hpc]; rfl
  have h1prg : s1.prg = smbPrg := by
    rw [← hs1]; change (busRead { n with pc := n.pc + 1 } n.pc).1.prg = smbPrg
    rw [busRead_prg]; exact hprg
  have h1q : NmiQuiet s1 := by rw [← hs1]; exact busRead_nmiQuiet _ _ hq
  obtain ⟨s2, hs2⟩ : ∃ s2, (fetch.run s1).2 = s2 := ⟨_, rfl⟩
  have hf2 : (fetch.run s1).1 = 0x00 := by
    rw [fetch_eq_romByteAt s1 (by rw [h1pc]; decide) h1prg, h1pc]
    exact epilogue_bytes.2.1
  have h2pc : s2.pc = 0x8180 := by
    rw [← hs2, fetch_run_pc, h1pc]; rfl
  have h2prg : s2.prg = smbPrg := by
    rw [← hs2]; change (busRead { s1 with pc := s1.pc + 1 } s1.pc).1.prg = smbPrg
    rw [busRead_prg]; exact h1prg
  have h2q : NmiQuiet s2 := by rw [← hs2]; exact busRead_nmiQuiet _ _ h1q
  obtain ⟨s3, hs3⟩ : ∃ s3, (fetch.run s2).2 = s3 := ⟨_, rfl⟩
  have hf3 : (fetch.run s2).1 = 0x20 := by
    rw [fetch_eq_romByteAt s2 (by rw [h2pc]; decide) h2prg, h2pc]
    exact epilogue_bytes.2.2
  have h3pc : s3.pc = 0x8181 := by
    rw [← hs3, fetch_run_pc, h2pc]; rfl
  have h3q : NmiQuiet s3 := by rw [← hs3]; exact busRead_nmiQuiet _ _ h2q
  have hnd : (rawWrite (withTa s3 0x2000) 0x2000 s3.a).nmiDelay = false :=
    rawWrite_nmiDelay_of_nmiShould_false (withTa s3 0x2000) 0x2000 s3.a h3q.2.2.1
  have htick := cpuTick_sta_abw n s1 s2 s3 0x00 0x20 0x2000 hfz
    hf1 hs1 hf2 hs2 hf3 hs3 (by decide) hnd
  rw [htick, rawWrite_pc]
  exact h3pc

/-! ## Part D: NMI prologue (`$8082..$808C`) timing & coordinate discipline -/

/-- Valid NES scanline `(dy ≤ 261)` and dot `(dx ≤ 340)` PPU coordinates. -/
def PpuCoordsOk (n : Nes) : Prop :=
  n.dx.toNat ≤ 340 ∧ n.dy.toNat ≤ 261

/-- Linear dot index within the 262 × 341 PPU frame (`0 .. 89341`). -/
def dotIndex (n : Nes) : Nat :=
  n.dy.toNat * 341 + n.dx.toNat

/-- Dot index at scanline 241 dot 0 (`(241, 0)`), just before `(241, 1)` sets VBlank/NMI. -/
def vblDot : Nat := 241 * 341

/-- PPU dots remaining until `(241, 0)` (where the next `Ppu.tick` asserts `(241, 1)` VBlank). -/
def dotDistToVbl (n : Nes) : Nat :=
  if dotIndex n ≤ vblDot then vblDot - dotIndex n else 89342 - dotIndex n + vblDot

theorem ppuCoordsOk_boot : PpuCoordsOk smbBootState := by
  unfold PpuCoordsOk
  rw [smbBootState_nmi_fields.2.2.2.2.2.2.1, smbBootState_nmi_fields.2.2.2.2.2.2.2.1]
  decide

private theorem Ppu_tickWrap_coords (n : Nes) (hc : PpuCoordsOk n) :
    (Ppu.tickWrap n).dx.toNat = 0 ∧
    (Ppu.tickWrap n).dy.toNat = if n.dy.toNat = 261 then 0 else n.dy.toNat + 1 := by
  have hdy : n.dy.toNat ≤ 261 := hc.2
  have hdy1 : (n.dy + 1).toNat = n.dy.toNat + 1 := by
    have : n.dy.toNat + 1 < 65536 := by omega
    simpa [UInt16.toNat_add] using (Nat.mod_eq_of_lt this)
  unfold Ppu.tickWrap; dsimp only
  rw [tickCommon_dx, tickCommon_dy]
  by_cases hgt : n.dy + 1 > 261
  · have heq : n.dy.toNat = 261 := by
      have : (n.dy + 1).toNat > 261 := hgt
      omega
    simp only [hgt, ↓reduceIte, heq]
    have hdx_r : ∀ a, (Ppu.resetFg a).dx = a.dx := fun _ => rfl
    have hdy_r : ∀ a, (Ppu.resetFg a).dy = a.dy := fun _ => rfl
    split <;> simp [hdx_r, hdy_r, decayStep_dx, decayStep_dy]
  · have hne : n.dy.toNat ≠ 261 := by
      intro h; apply hgt
      change (n.dy + 1).toNat > 261; omega
    simp only [hgt, ↓reduceIte, hne]
    split <;> simp [resetFg_dx, resetFg_dy, hdy1]

private theorem Ppu_dotPrerender_coords (n : Nes) :
    ((Ppu.dotPrerender n).dx = n.dx ∨ (Ppu.dotPrerender n).dx = 340 ∧ n.dx = 339) ∧
    (Ppu.dotPrerender n).dy = n.dy := by
  constructor
  · unfold Ppu.dotPrerender
    extract_lets x n1 n2 n3 n4
    have h1 : n1.dx = n.dx := by dsimp [n1]; split <;> rfl
    have h2 : n2.dx = n1.dx := by dsimp [n2]; split <;> simp [loadBg_dx]
    have h3 : n3.dx = n2.dx := by dsimp [n3]; repeat' (first | simp [incY_dx, resetX_dx, resetY_dx] | split)
    have h4 : n4.dx = n3.dx := by dsimp [n4]; repeat' (first | simp [updFg_dx, loadFg_dx] | split)
    split
    · rename_i hskip
      have hb : (n.dx == 339) = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hskip).1).2
      exact Or.inr ⟨rfl, beq_iff_eq.mp hb⟩
    · exact Or.inl (h4.trans (h3.trans (h2.trans h1)))
  · exact Ppu_dotPrerender_dy n

private theorem dotDistToVbl_step_one {n m : Nes} (hn : PpuCoordsOk n) (hm : PpuCoordsOk m)
    (hpos : 1 ≤ dotDistToVbl n) (hidx : dotIndex m = (dotIndex n + 1) % 89342) :
    dotDistToVbl n ≤ dotDistToVbl m + 1 := by
  have hlt1 : dotIndex n < 89342 := by unfold dotIndex; have := hn.1; have := hn.2; omega
  have hlt2 : dotIndex m < 89342 := by unfold dotIndex; have := hm.1; have := hm.2; omega
  unfold dotDistToVbl vblDot at hpos ⊢
  by_cases hwrap : dotIndex n + 1 = 89342
  · have hm0 : dotIndex m = 0 := by rw [hidx, hwrap]
    have hgt : ¬ (dotIndex n ≤ 241 * 341) := by omega
    simp only [hgt, ↓reduceIte, hm0, show (0 : Nat) ≤ 241 * 341 by decide] at hpos ⊢
    omega
  · have hm1 : dotIndex m = dotIndex n + 1 := by
      rw [hidx, Nat.mod_eq_of_lt (by omega)]
    by_cases hle : dotIndex n ≤ 241 * 341
    · have hne : dotIndex n ≠ 241 * 341 := by
        intro heq; simp only [heq, Nat.sub_self] at hpos; cases hpos
      have hle2 : dotIndex m ≤ 241 * 341 := by omega
      simp only [hle, hle2, ↓reduceIte] at hpos ⊢; rw [hm1]; omega
    · have hgt2 : ¬ (dotIndex m ≤ 241 * 341) := by omega
      simp only [hle, hgt2, ↓reduceIte] at hpos ⊢; rw [hm1]; omega

theorem Ppu_tick_coordsOk (n : Nes) (h : PpuCoordsOk n) : PpuCoordsOk (Ppu.tick n) := by
  unfold Ppu.tick
  split
  · have hw := Ppu_tickWrap_coords n h
    have := h.2
    refine ⟨by omega, ?_⟩
    rw [hw.2]; split <;> omega
  · rename_i hle
    have hdxle : n.dx.toNat ≤ 339 := Nat.not_lt.mp hle
    have hdx1 : (n.dx + 1).toNat = n.dx.toNat + 1 := by
      have : n.dx.toNat + 1 < 65536 := by omega
      simpa [UInt16.toNat_add] using Nat.mod_eq_of_lt this
    unfold Ppu.tickNoWrap PpuCoordsOk; dsimp only
    rw [tickCommon_dx, tickCommon_dy]
    split
    · rw [dotVisible_dx, dotVisible_dy]; exact ⟨by simp [hdx1]; omega, h.2⟩
    · split
      · exact ⟨by simp [hdx1]; omega, h.2⟩
      · split
        · have hp := Ppu_dotPrerender_coords { n with dx := n.dx + 1 }
          refine ⟨?_, ?_⟩
          · rcases hp.1 with h1 | ⟨h1, _⟩
            · rw [h1]; change (n.dx + 1).toNat ≤ 340; rw [hdx1]; omega
            · rw [h1]; decide
          · rw [hp.2]; exact h.2
        · split
          · split <;> exact ⟨by simp [hdx1]; omega, h.2⟩
          · exact ⟨by simp [hdx1]; omega, h.2⟩

private theorem Ppu_tickNoWrap_coords_ne261 (n : Nes) (hy261 : ¬ ((n.dy == 261) = true)) :
    (Ppu.tickNoWrap n).dx = n.dx + 1 ∧ (Ppu.tickNoWrap n).dy = n.dy := by
  unfold Ppu.tickNoWrap; dsimp only
  rw [tickCommon_dx, tickCommon_dy]
  by_cases h1 : n.dy < 240
  · constructor <;> simp only [h1, ↓reduceIte, dotVisible_dx, dotVisible_dy]
  · by_cases h2 : (n.dy == 240 && n.dx == 0) = true
    · constructor <;> simp only [h1, h2, ↓reduceIte]
    · by_cases h4 : (n.dx == 0 && n.dy == 241) = true
      · by_cases h5 : (!n.preventVbl) = true <;>
          (constructor <;> simp only [h1, h2, hy261, h4, h5, Bool.false_eq_true, ↓reduceIte])
      · constructor <;> simp only [h1, h2, hy261, h4, Bool.false_eq_true, ↓reduceIte]

theorem Ppu_tick_no_vbl_rise (n : Nes) (hc : PpuCoordsOk n) (hd : 1 ≤ dotDistToVbl n) :
    ((Ppu.tick n).nmiLine = true → n.nmiLine = true) ∧
    dotDistToVbl n ≤ dotDistToVbl (Ppu.tick n) + 2 := by
  have hco : PpuCoordsOk (Ppu.tick n) := Ppu_tick_coordsOk n hc
  unfold Ppu.tick
  split
  · rename_i hgt
    have hdx : n.dx.toNat = 340 := by have := hc.1; have : 339 < n.dx.toNat := hgt; omega
    have hw := Ppu_tickWrap_coords n hc
    have hcoW : PpuCoordsOk (Ppu.tickWrap n) := by unfold Ppu.tick at hco; simpa [hgt] using hco
    have hstep := dotDistToVbl_step_one hc hcoW hd (by
      unfold dotIndex; rw [hw.1, hw.2, hdx]
      by_cases hy : n.dy.toNat = 261
      · simp [hy]
      · simp [hy]; have := hc.2; omega)
    exact ⟨fun hl => by rw [Ppu_tickWrap_nmiLine] at hl; exact hl, by omega⟩
  · rename_i hle
    have hdxle : n.dx.toNat ≤ 339 := Nat.not_lt.mp hle
    have hdx1 : (n.dx + 1).toNat = n.dx.toNat + 1 := by
      have : n.dx.toNat + 1 < 65536 := by omega
      simpa [UInt16.toNat_add] using Nat.mod_eq_of_lt this
    have hnml : (Ppu.tickNoWrap n).nmiLine = true → n.nmiLine = true := by
      intro hl
      unfold Ppu.tickNoWrap at hl; dsimp only at hl
      rw [tickCommon_nmiLine] at hl
      split at hl
      · rw [dotVisible_nmiLine] at hl; exact hl
      · split at hl
        · exact hl
        · split at hl
          · rw [Ppu_dotPrerender_nmiLine] at hl
            split at hl
            · cases hl
            · exact hl
          · split at hl
            · rename_i hvbl
              exfalso
              have h0 : n.dx.toNat = 0 ∧ n.dy.toNat = 241 := by
                have hb := Bool.and_eq_true_iff.mp hvbl
                exact ⟨congrArg UInt16.toNat (beq_iff_eq.mp hb.1),
                       congrArg UInt16.toNat (beq_iff_eq.mp hb.2)⟩
              unfold dotDistToVbl dotIndex vblDot at hd
              rw [h0.1, h0.2] at hd; simp at hd
            · exact hl
    refine ⟨hnml, ?_⟩
    by_cases hy261 : (n.dy == 261) = true
    · have hy261' : n.dy.toNat = 261 := congrArg UInt16.toNat (beq_iff_eq.mp hy261)
      have hp := Ppu_dotPrerender_coords { n with dx := n.dx + 1 }
      have hy0' : ¬ (n.dy < 240) := by intro hlt; change n.dy.toNat < 240 at hlt; omega
      have hy240' : ¬ ((n.dy == 240 && n.dx == 0) = true) := by
        intro h
        have h240 : n.dy.toNat = 240 := congrArg UInt16.toNat (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1)
        omega
      have hcoord : (Ppu.tickNoWrap n).dx = (Ppu.dotPrerender { n with dx := n.dx + 1 }).dx ∧
          (Ppu.tickNoWrap n).dy = (Ppu.dotPrerender { n with dx := n.dx + 1 }).dy := by
        unfold Ppu.tickNoWrap; dsimp only
        simp only [hy0', ↓reduceIte, hy240', hy261, tickCommon_dx, tickCommon_dy]
        exact ⟨rfl, rfl⟩
      unfold dotDistToVbl dotIndex vblDot at hd ⊢
      rcases hp.1 with hdx' | ⟨hdx', h339⟩
      · rw [hcoord.1, hcoord.2, hp.2, hdx']
        dsimp only at *; rw [hy261'] at hd ⊢; rw [hdx1]
        have hnot1 : ¬ (261 * 341 + n.dx.toNat ≤ 241 * 341) := by omega
        have hnot2 : ¬ (261 * 341 + (n.dx.toNat + 1) ≤ 241 * 341) := by omega
        simp only [hnot1, hnot2, ↓reduceIte]; omega
      · rw [hcoord.1, hcoord.2, hp.2, hdx']
        dsimp only at *; rw [hy261'] at hd ⊢
        have hn338 : n.dx.toNat = 338 := by
          have : (n.dx + 1).toNat = 339 := by rw [h339]; decide
          omega
        have h340 : (340 : UInt16).toNat = 340 := rfl
        rw [hn338, h340]
        have hnot1 : ¬ (261 * 341 + 338 ≤ 241 * 341) := by omega
        have hnot2 : ¬ (261 * 341 + 340 ≤ 241 * 341) := by omega
        simp only [hnot1, hnot2, ↓reduceIte]; omega
    · have hcoN : PpuCoordsOk (Ppu.tickNoWrap n) := by unfold Ppu.tick at hco; simpa [hle] using hco
      have hidx1 : dotIndex (Ppu.tickNoWrap n) = (dotIndex n + 1) % 89342 := by
        have hne261 : n.dy.toNat ≠ 261 := fun h => by
          have : n.dy = 261 := UInt16.toNat.inj (by simpa using h)
          rw [this] at hy261; exact hy261 rfl
        have hlt : n.dy.toNat * 341 + n.dx.toNat + 1 < 89342 := by have := hc.2; omega
        have hcd := Ppu_tickNoWrap_coords_ne261 n hy261
        unfold dotIndex
        rw [hcd.1, hcd.2, hdx1, Nat.mod_eq_of_lt hlt]
        omega
      have hstep := dotDistToVbl_step_one hc hcoN hd hidx1
      omega

/-- Clean entry state for the NMI prologue `$8082..$808C`, holding at distance `≥ k` dots
    before scanline 241 dot 0 (`(241, 0)`). -/
def PrologueSafe (k : Nat) (n : Nes) : Prop :=
  PpuCoordsOk n ∧ k ≤ dotDistToVbl n ∧
  n.nmiShould = false ∧ n.nmiDelay = false ∧ n.nmiEdge = n.nmiLine ∧
  n.dmaPending = false ∧ n.frozen = false

theorem rawRead_prologueSafe (n : Nes) (a : UInt16) (k : Nat)
    (hne : a ≠ 0x4015) (h : PrologueSafe (k + 6) n) :
    PrologueSafe k (rawRead n a).1 := by
  rcases h with ⟨hc, hd, hsh, _, heq, hdma, hfz⟩
  have hd_apu : k + 6 ≤ dotDistToVbl (apuTick n) := hd
  have h1 := Ppu_tick_no_vbl_rise (apuTick n) hc (by omega)
  have hc1 := Ppu_tick_coordsOk (apuTick n) hc
  have h2 := Ppu_tick_no_vbl_rise (Ppu.tick (apuTick n)) hc1 (by have := h1.2; omega)
  have hc2 := Ppu_tick_coordsOk _ hc1
  dsimp [rawRead, ppu3pre]
  rcases hrc : readCpu (Ppu.tick (Ppu.tick (apuTick n))) a with ⟨mr, vr⟩
  have hmr_eq : mr = (readCpu (Ppu.tick (Ppu.tick (apuTick n))) a).1 := by rw [hrc]
  have hmr_dx : mr.dx = (Ppu.tick (Ppu.tick (apuTick n))).dx := by rw [hmr_eq, readCpu_dx]
  have hmr_dy : mr.dy = (Ppu.tick (Ppu.tick (apuTick n))).dy := by rw [hmr_eq, readCpu_dy]
  let mr' : Nes := { mr with openBus := vr }
  have hc_r : PpuCoordsOk mr' :=
    ⟨by change mr.dx.toNat ≤ 340; rw [hmr_dx]; exact hc2.1,
     by change mr.dy.toNat ≤ 261; rw [hmr_dy]; exact hc2.2⟩
  have hd_eq : dotDistToVbl mr' = dotDistToVbl (Ppu.tick (Ppu.tick (apuTick n))) := by
    change (if mr.dy.toNat * 341 + mr.dx.toNat ≤ vblDot then
        vblDot - (mr.dy.toNat * 341 + mr.dx.toNat)
      else 89342 - (mr.dy.toNat * 341 + mr.dx.toNat) + vblDot) = _
    rw [hmr_dx, hmr_dy]; rfl
  have hd_r : 1 ≤ dotDistToVbl mr' := by rw [hd_eq]; have := h1.2; have := h2.2; omega
  have h3 := Ppu_tick_no_vbl_rise mr' hc_r hd_r
  have hc3 := Ppu_tick_coordsOk mr' hc_r
  have hno_rise : (Ppu.tick mr').nmiLine = true → n.nmiLine = true := fun hl => by
    apply h1.1; apply h2.1
    exact readCpu_nmiLine_imp _ a (hmr_eq ▸ h3.1 hl)
  have hsh_r : (Ppu.tick mr').nmiShould = false := by
    rw [Ppu_tick_nmiShould]; change mr.nmiShould = false
    rw [hmr_eq, readCpu_nmiShould, Ppu_tick_nmiShould, Ppu_tick_nmiShould]; exact hsh
  have heq_r : (Ppu.tick mr').nmiEdge = n.nmiEdge := by
    rw [Ppu_tick_nmiEdge]; change mr.nmiEdge = n.nmiEdge
    rw [hmr_eq, readCpu_nmiEdge, Ppu_tick_nmiEdge, Ppu_tick_nmiEdge]; rfl
  have hpoll : (poll (Ppu.tick mr')).nmiShould = false ∧ (poll (Ppu.tick mr')).nmiDelay = false := by
    refine ⟨?_, hsh_r⟩
    change ( _ || !_ && _) = false
    rw [hsh_r, heq_r, heq]
    cases hnl : (Ppu.tick mr').nmiLine
    · simp
    · rw [hno_rise hnl]; simp
  refine ⟨hc3, ?_, hpoll.1, hpoll.2, rfl, ?_, ?_⟩
  · change k ≤ dotDistToVbl (Ppu.tick mr')
    have := h1.2; have := h2.2; have := h3.2; rw [hd_eq] at *; omega
  · change (Ppu.tick mr').dmaPending = false
    rw [Ppu_tick_dmaPending]; change mr.dmaPending = false
    rw [hmr_eq, readCpu_dmaPending, Ppu_tick_dmaPending, Ppu_tick_dmaPending]; exact hdma
  · change (Ppu.tick mr').frozen = false
    rw [Ppu_tick_frozen]; change mr.frozen = false
    rw [hmr_eq, readCpu_frozen_ne _ a hne, Ppu_tick_frozen, Ppu_tick_frozen]; exact hfz

theorem busRead_prologueSafe (n : Nes) (a : UInt16) (k : Nat)
    (hne : a ≠ 0x4015) (h : PrologueSafe (k + 6) n) :
    PrologueSafe k (busRead n a).1 := by
  have hdma : n.dmaPending = false := h.2.2.2.2.2.1
  unfold busRead
  simp only [hdma, Bool.false_eq_true, ↓reduceIte]
  exact rawRead_prologueSafe n a k hne h

theorem rawWrite_prologueSafe_nonCtrl (n : Nes) (a : UInt16) (v : UInt8) (k : Nat)
    (h : PrologueSafe (k + 6) n) (h4014 : a ≠ 0x4014) (h4015 : a ≠ 0x4015)
    (hnp : isPpuCtrl a = false) : PrologueSafe k (rawWrite n a v) := by
  rcases h with ⟨hc, hd, hsh, _, heq, hdma, hfz⟩
  have hd_apu : k + 6 ≤ dotDistToVbl (apuTick n) := hd
  have h1 := Ppu_tick_no_vbl_rise (apuTick n) hc (by omega)
  have hc1 := Ppu_tick_coordsOk (apuTick n) hc
  have h2 := Ppu_tick_no_vbl_rise (Ppu.tick (apuTick n)) hc1 (by have := h1.2; omega)
  have hc2 := Ppu_tick_coordsOk _ hc1
  dsimp [rawWrite, ppu3pre]
  have hw_dx : (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v).dx =
      (Ppu.tick (Ppu.tick (apuTick n))).dx := writeCpu_dx _ a v
  have hw_dy : (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v).dy =
      (Ppu.tick (Ppu.tick (apuTick n))).dy := writeCpu_dy _ a v
  have hc_w : PpuCoordsOk (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v) :=
    ⟨by rw [hw_dx]; exact hc2.1, by rw [hw_dy]; exact hc2.2⟩
  have hd_eq : dotDistToVbl (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v) =
      dotDistToVbl (Ppu.tick (Ppu.tick (apuTick n))) := by
    change (if (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v).dy.toNat * 341 +
        (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v).dx.toNat ≤ vblDot then
        vblDot - ((writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v).dy.toNat * 341 +
        (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v).dx.toNat)
      else 89342 - ((writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v).dy.toNat * 341 +
        (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v).dx.toNat) + vblDot) = _
    rw [hw_dx, hw_dy]; rfl
  have hd_w : 1 ≤ dotDistToVbl (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v) := by
    rw [hd_eq]; have := h1.2; have := h2.2; omega
  have h3 := Ppu_tick_no_vbl_rise (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v) hc_w hd_w
  have hc3 := Ppu_tick_coordsOk _ hc_w
  have hno_rise : (Ppu.tick (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v)).nmiLine = true →
      n.nmiLine = true := fun hl => by
    have hl2 := h3.1 hl
    have hw_line : (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v).nmiLine =
        (Ppu.tick (Ppu.tick (apuTick n))).nmiLine := by
      unfold writeCpu
      split
      · rfl
      · rename_i hge
        split
        · rename_i hlt2
          have ha2 : decide (0x2000 ≤ a ∧ a < 0x4000) = true := decide_eq_true
            ⟨Nat.not_lt.mp (by change ¬ a.toNat < 0x2000 at hge; exact hge), hlt2⟩
          have hr0 : a &&& 7 ≠ 0 := by
            intro hz; unfold isPpuCtrl at hnp; simp [ha2, hz] at hnp
          exact Ppu_regWrite_ne_nmiLine _ (a &&& 7) v hr0
        · split; · split <;> rfl
          · split; · rfl
            · split; · split <;> rfl
              · split <;> rfl
    rw [hw_line] at hl2
    exact h1.1 (h2.1 hl2)
  have hsh_w : (Ppu.tick (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v)).nmiShould = false := by
    rw [Ppu_tick_nmiShould, writeCpu_nmiShould, Ppu_tick_nmiShould, Ppu_tick_nmiShould]; exact hsh
  have heq_w : (Ppu.tick (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v)).nmiEdge = n.nmiEdge := by
    rw [Ppu_tick_nmiEdge, writeCpu_nmiEdge, Ppu_tick_nmiEdge, Ppu_tick_nmiEdge]; rfl
  refine ⟨hc3, ?_, ?_, hsh_w, rfl, ?_, ?_⟩
  · change k ≤ dotDistToVbl (Ppu.tick (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v))
    have := h1.2; have := h2.2; have := h3.2; rw [hd_eq] at *; omega
  · change ( _ || !_ && _) = false
    rw [hsh_w, heq_w, heq]
    cases hnl : (Ppu.tick (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v)).nmiLine
    · simp
    · rw [hno_rise hnl]; simp
  · change (Ppu.tick (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v)).dmaPending = false
    rw [Ppu_tick_dmaPending, writeCpu_dmaPending_ne _ a v h4014, Ppu_tick_dmaPending, Ppu_tick_dmaPending]; exact hdma
  · change (Ppu.tick (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) a v)).frozen = false
    rw [Ppu_tick_frozen, writeCpu_frozen_ne _ a v h4015, Ppu_tick_frozen, Ppu_tick_frozen]; exact hfz

theorem rawWrite_prologueSafe_2000_off (n : Nes) (v : UInt8) (hv : (v &&& 0x80 != 0) = false)
    (hsh : n.nmiShould = false) : NmiQuiet (rawWrite n 0x2000 v) := by
  dsimp [rawWrite, ppu3pre]
  have hw0 : ∀ s : Nes, writeCpu s 0x2000 v = Ppu.regWrite { s with openBus := v } 0 v := fun _ => rfl
  let m := Ppu.tick (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) 0x2000 v)
  have hmE : m.nmiEnable = false := by
    dsimp [m]; rw [Ppu_tick_nmiEnable, hw0]; exact (Ppu_regWrite_0_off _ v hv).1
  have hmL : m.nmiLine = false := by
    dsimp [m]
    have hwL : (writeCpu (Ppu.tick (Ppu.tick (apuTick n))) 0x2000 v).nmiLine = false := by
      rw [hw0]; exact (Ppu_regWrite_0_off _ v hv).2
    have this : PpuNmiInv m := Ppu_tick_ppuNmiInv _ (fun h => by rw [hwL] at h; cases h)
    cases hml : m.nmiLine
    · rfl
    · exact absurd (this hml).1 (by rw [hmE]; decide)
  have hmS : m.nmiShould = false := by
    dsimp [m]; rw [Ppu_tick_nmiShould, writeCpu_nmiShould, Ppu_tick_nmiShould, Ppu_tick_nmiShould]; exact hsh
  refine ⟨hmE, hmL, ?_, hmS⟩
  change (m.nmiShould || !m.nmiEdge && m.nmiLine) = false
  rw [hmS, hmL]; simp [Bool.and_false]

private theorem prologue_rom_bytes :
    romByteAt 0x8082 = 0xAD ∧ romByteAt 0x8083 = 0x78 ∧ romByteAt 0x8084 = 0x07 ∧
    romByteAt 0x8085 = 0x29 ∧ romByteAt 0x8086 = 0x7F ∧
    romByteAt 0x8087 = 0x8D ∧ romByteAt 0x8088 = 0x78 ∧ romByteAt 0x8089 = 0x07 ∧
    romByteAt 0x808A = 0x29 ∧ romByteAt 0x808B = 0x7E ∧
    romByteAt 0x808C = 0x8D ∧ romByteAt 0x808D = 0x00 ∧ romByteAt 0x808E = 0x20 := by
  native_decide

private theorem tick_8082 (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc = 0x8082)
    (hsafe : PrologueSafe 100 n) :
    let n1 := (cpuTick.run n).2
    n1.pc = 0x8085 ∧ n1.prg = smbPrg ∧ n1.ram = n.ram ∧ PrologueSafe 76 n1 := by
  have hfz : n.frozen = false := hsafe.2.2.2.2.2.2
  obtain ⟨s1, hs1⟩ : ∃ s1, (fetch.run n).2 = s1 := ⟨_, rfl⟩
  have hf1 : (fetch.run n).1 = 0xAD := by
    rw [fetch_eq_romByteAt n (by rw [hpc]; decide) hprg, hpc]; exact prologue_rom_bytes.1
  have h1pc : s1.pc = 0x8083 := by rw [← hs1, fetch_run_pc, hpc]; rfl
  have h1prg : s1.prg = smbPrg := by
    rw [← hs1]; change (busRead { n with pc := n.pc + 1 } n.pc).1.prg = smbPrg; rw [busRead_prg]; exact hprg
  have h1ram : s1.ram = n.ram := by
    rw [← hs1]; change (busRead { n with pc := n.pc + 1 } n.pc).1.ram = n.ram; exact busRead_ram ..
  have h1s : PrologueSafe 94 s1 := by
    rw [← hs1]; exact busRead_prologueSafe _ _ 94 (by rw [hpc]; decide) hsafe
  obtain ⟨s2, hs2⟩ : ∃ s2, (fetch.run s1).2 = s2 := ⟨_, rfl⟩
  have hf2 : (fetch.run s1).1 = 0x78 := by
    rw [fetch_eq_romByteAt s1 (by rw [h1pc]; decide) h1prg, h1pc]; exact prologue_rom_bytes.2.1
  have h2pc : s2.pc = 0x8084 := by rw [← hs2, fetch_run_pc, h1pc]; rfl
  have h2prg : s2.prg = smbPrg := by
    rw [← hs2]; change (busRead { s1 with pc := s1.pc + 1 } s1.pc).1.prg = smbPrg; rw [busRead_prg]; exact h1prg
  have h2ram : s2.ram = n.ram := by
    rw [← hs2]; change (busRead { s1 with pc := s1.pc + 1 } s1.pc).1.ram = n.ram; exact (busRead_ram ..).trans h1ram
  have h2s : PrologueSafe 88 s2 := by
    rw [← hs2]; exact busRead_prologueSafe _ _ 88 (by rw [h1pc]; decide) h1s
  obtain ⟨s3, hs3⟩ : ∃ s3, (fetch.run s2).2 = s3 := ⟨_, rfl⟩
  have hf3 : (fetch.run s2).1 = 0x07 := by
    rw [fetch_eq_romByteAt s2 (by rw [h2pc]; decide) h2prg, h2pc]; exact prologue_rom_bytes.2.2.1
  have h3pc : s3.pc = 0x8085 := by rw [← hs3, fetch_run_pc, h2pc]; rfl
  have h3prg : s3.prg = smbPrg := by
    rw [← hs3]; change (busRead { s2 with pc := s2.pc + 1 } s2.pc).1.prg = smbPrg; rw [busRead_prg]; exact h2prg
  have h3ram : s3.ram = n.ram := by
    rw [← hs3]; change (busRead { s2 with pc := s2.pc + 1 } s2.pc).1.ram = n.ram; exact (busRead_ram ..).trans h2ram
  have h3s : PrologueSafe 82 s3 := by
    rw [← hs3]; exact busRead_prologueSafe _ _ 82 (by rw [h2pc]; decide) h2s
  obtain ⟨s4, hs4⟩ : ∃ s4, (busRead (withTa s3 0x0778) 0x0778).1 = s4 := ⟨_, rfl⟩
  have h4s : PrologueSafe 76 s4 := by
    rw [← hs4]; exact busRead_prologueSafe (withTa s3 0x0778) 0x0778 76 (by decide) h3s
  have htick := cpuTick_lda_abr n s1 s2 s3 0x78 0x07 0x0778 hfz
    hf1 hs1 hf2 hs2 hf3 hs3 (by decide) (by rw [hs4]; exact h4s.2.2.2.1)
  rw [htick, hs4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change s4.pc = 0x8085; rw [← hs4]; exact (busRead_pc ..).trans h3pc
  · change s4.prg = smbPrg; rw [← hs4]; exact (busRead_prg ..).trans h3prg
  · change s4.ram = n.ram; rw [← hs4]; exact (busRead_ram ..).trans h3ram
  · change PrologueSafe 76 s4; exact h4s

private theorem tick_8085 (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc = 0x8085)
    (hsafe : PrologueSafe 76 n) :
    let n1 := (cpuTick.run n).2
    n1.pc = 0x8087 ∧ n1.prg = smbPrg ∧ n1.ram = n.ram ∧
    (n1.a &&& 0x80 != 0) = false ∧ PrologueSafe 64 n1 := by
  have hfz : n.frozen = false := hsafe.2.2.2.2.2.2
  have hf1 : (fetch.run n).1 = 0x29 := by
    rw [fetch_eq_romByteAt n (by rw [hpc]; decide) hprg, hpc]; exact prologue_rom_bytes.2.2.2.1
  have h1pc : (fetch.run n).2.pc = 0x8086 := by rw [fetch_run_pc, hpc]; rfl
  have h1prg : (fetch.run n).2.prg = smbPrg := by
    change (busRead { n with pc := n.pc + 1 } n.pc).1.prg = smbPrg; rw [busRead_prg]; exact hprg
  have h1ram : (fetch.run n).2.ram = n.ram := by
    change (busRead { n with pc := n.pc + 1 } n.pc).1.ram = n.ram; exact busRead_ram ..
  have h1a : (fetch.run n).2.a = n.a := by
    change (busRead { n with pc := n.pc + 1 } n.pc).1.a = n.a; exact busRead_a ..
  have h1s : PrologueSafe 70 (fetch.run n).2 :=
    busRead_prologueSafe _ _ 70 (by rw [hpc]; decide) hsafe
  let s1 := (fetch.run n).2
  have hf2 : (fetch.run s1).1 = 0x7F := by
    rw [fetch_eq_romByteAt s1 (by rw [h1pc]; decide) h1prg, h1pc]; exact prologue_rom_bytes.2.2.2.2.1
  have h2pc : (fetch.run s1).2.pc = 0x8087 := by rw [fetch_run_pc, h1pc]; rfl
  have h2prg : (fetch.run s1).2.prg = smbPrg := by
    change (busRead { s1 with pc := s1.pc + 1 } s1.pc).1.prg = smbPrg; rw [busRead_prg]; exact h1prg
  have h2ram : (fetch.run s1).2.ram = n.ram := by
    change (busRead { s1 with pc := s1.pc + 1 } s1.pc).1.ram = n.ram; exact (busRead_ram ..).trans h1ram
  have h2s : PrologueSafe 64 (fetch.run s1).2 :=
    busRead_prologueSafe _ _ 64 (by rw [h1pc]; decide) h1s
  have hop : opTable[(fetch.run n).1.toNat]! = (Mn.AND, Mode.imm) := by rw [hf1]; rfl
  have haddr_eq : ((addr Mode.imm).run s1).2 = { (fetch.run s1).2 with rm := 0x7F } := by
    rw [addr_imm_run, hf2]
  let sPost := ((exec Mn.AND).run ((addr Mode.imm).run s1).2).2
  have hpost_safe : PrologueSafe 64 sPost := by
    dsimp only [sPost]; rw [exec_and_run, haddr_eq]; exact h2s
  have htick_eq : (cpuTick.run n).2 = sPost :=
    cpuTick_run_core_snd n Mn.AND Mode.imm hfz (congrArg Prod.fst hop) (congrArg Prod.snd hop)
      hpost_safe.2.2.2.1
  rw [htick_eq]
  refine ⟨?_, ?_, ?_, ?_, hpost_safe⟩
  · dsimp only [sPost]; rw [exec_and_run, haddr_eq]; exact h2pc
  · dsimp only [sPost]; rw [exec_and_run, haddr_eq]; exact h2prg
  · dsimp only [sPost]; rw [exec_and_run, haddr_eq]; exact h2ram
  · dsimp only [sPost]; rw [exec_and_run, haddr_eq]
    exact (by decide : ∀ v : UInt8, ((v &&& 0x7F) &&& 0x80 != 0) = false) _

private theorem tick_8087 (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc = 0x8087)
    (hsz : n.ram.size = 0x800) (ha : (n.a &&& 0x80 != 0) = false) (hsafe : PrologueSafe 64 n) :
    let n1 := (cpuTick.run n).2
    n1.pc = 0x808A ∧ n1.prg = smbPrg ∧ n1.ram.size = 0x800 ∧
    (n1.ram.get! 0x778 &&& 0x80) = 0 ∧ (n1.a &&& 0x80 != 0) = false ∧ PrologueSafe 40 n1 := by
  have hfz : n.frozen = false := hsafe.2.2.2.2.2.2
  obtain ⟨s1, hs1⟩ : ∃ s1, (fetch.run n).2 = s1 := ⟨_, rfl⟩
  have hf1 : (fetch.run n).1 = 0x8D := by
    rw [fetch_eq_romByteAt n (by rw [hpc]; decide) hprg, hpc]; exact prologue_rom_bytes.2.2.2.2.2.1
  have h1pc : s1.pc = 0x8088 := by rw [← hs1, fetch_run_pc, hpc]; rfl
  have h1prg : s1.prg = smbPrg := by
    rw [← hs1]; change (busRead { n with pc := n.pc + 1 } n.pc).1.prg = smbPrg; rw [busRead_prg]; exact hprg
  have h1ram : s1.ram = n.ram := by
    rw [← hs1]; change (busRead { n with pc := n.pc + 1 } n.pc).1.ram = n.ram; exact busRead_ram ..
  have h1a : s1.a = n.a := by
    rw [← hs1]; change (busRead { n with pc := n.pc + 1 } n.pc).1.a = n.a; exact busRead_a ..
  have h1s : PrologueSafe 58 s1 := by
    rw [← hs1]; exact busRead_prologueSafe _ _ 58 (by rw [hpc]; decide) hsafe
  obtain ⟨s2, hs2⟩ : ∃ s2, (fetch.run s1).2 = s2 := ⟨_, rfl⟩
  have hf2 : (fetch.run s1).1 = 0x78 := by
    rw [fetch_eq_romByteAt s1 (by rw [h1pc]; decide) h1prg, h1pc]; exact prologue_rom_bytes.2.2.2.2.2.2.1
  have h2pc : s2.pc = 0x8089 := by rw [← hs2, fetch_run_pc, h1pc]; rfl
  have h2prg : s2.prg = smbPrg := by
    rw [← hs2]; change (busRead { s1 with pc := s1.pc + 1 } s1.pc).1.prg = smbPrg; rw [busRead_prg]; exact h1prg
  have h2ram : s2.ram = n.ram := by
    rw [← hs2]; change (busRead { s1 with pc := s1.pc + 1 } s1.pc).1.ram = n.ram; exact (busRead_ram ..).trans h1ram
  have h2a : s2.a = n.a := by
    rw [← hs2]; change (busRead { s1 with pc := s1.pc + 1 } s1.pc).1.a = n.a; exact (busRead_a ..).trans h1a
  have h2s : PrologueSafe 52 s2 := by
    rw [← hs2]; exact busRead_prologueSafe _ _ 52 (by rw [h1pc]; decide) h1s
  obtain ⟨s3, hs3⟩ : ∃ s3, (fetch.run s2).2 = s3 := ⟨_, rfl⟩
  have hf3 : (fetch.run s2).1 = 0x07 := by
    rw [fetch_eq_romByteAt s2 (by rw [h2pc]; decide) h2prg, h2pc]; exact prologue_rom_bytes.2.2.2.2.2.2.2.1
  have h3pc : s3.pc = 0x808A := by rw [← hs3, fetch_run_pc, h2pc]; rfl
  have h3prg : s3.prg = smbPrg := by
    rw [← hs3]; change (busRead { s2 with pc := s2.pc + 1 } s2.pc).1.prg = smbPrg; rw [busRead_prg]; exact h2prg
  have h3ram : s3.ram = n.ram := by
    rw [← hs3]; change (busRead { s2 with pc := s2.pc + 1 } s2.pc).1.ram = n.ram; exact (busRead_ram ..).trans h2ram
  have h3a : s3.a = n.a := by
    rw [← hs3]; change (busRead { s2 with pc := s2.pc + 1 } s2.pc).1.a = n.a; exact (busRead_a ..).trans h2a
  have h3s : PrologueSafe 46 s3 := by
    rw [← hs3]; exact busRead_prologueSafe _ _ 46 (by rw [h2pc]; decide) h2s
  have hpost_safe : PrologueSafe 40 (rawWrite (withTa s3 0x0778) 0x0778 s3.a) :=
    rawWrite_prologueSafe_nonCtrl (withTa s3 0x0778) 0x0778 s3.a 40 h3s
      (by decide) (by decide) (by decide)
  have htick := cpuTick_sta_abw n s1 s2 s3 0x78 0x07 0x0778 hfz
    hf1 hs1 hf2 hs2 hf3 hs3 (by decide) hpost_safe.2.2.2.1
  rw [htick]
  have hram_eq : (rawWrite (withTa s3 0x0778) 0x0778 s3.a).ram = s3.ram.set! 0x778 s3.a := by
    rw [rawWrite_ram]; simp only [show (0x0778 : UInt16) < 0x2000 by decide, ↓reduceIte]; rfl
  have hsz3 : s3.ram.size = 0x800 := by rw [h3ram]; exact hsz
  have ha3 : (s3.a &&& 0x80 != 0) = false := by rw [h3a]; exact ha
  have ha0 : s3.a &&& 0x80 = 0 :=
    (by decide : ∀ x : UInt8, (x &&& 0x80 != 0) = false → x &&& 0x80 = 0) _ ha3
  refine ⟨?_, ?_, ?_, ?_, ?_, hpost_safe⟩
  · rw [rawWrite_pc]; exact h3pc
  · rw [rawWrite_prg]; exact h3prg
  · rw [hram_eq, ByteArray.size_set!]; exact hsz3
  · rw [hram_eq]
    have hidx : 0x778 < s3.ram.size := by omega
    have h1 : 0x778 < (s3.ram.set! 0x778 s3.a).size := by rw [ByteArray.size_set!]; exact hidx
    have h2 : (s3.ram.set! 0x778 s3.a).get! 0x778 = (s3.ram.set! 0x778 s3.a)[0x778]'h1 := by
      change (s3.ram.set! 0x778 s3.a).data[0x778]! = (s3.ram.set! 0x778 s3.a).data[0x778]'h1
      exact getElem!_pos (s3.ram.set! 0x778 s3.a).data 0x778 h1
    rw [h2, ByteArray.getElem_set! s3.ram 0x778 0x778 s3.a hidx hidx]
    simp [ha0]
  · rw [rawWrite_a]; exact ha3

private theorem tick_808a (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc = 0x808A)
    (hsafe : PrologueSafe 40 n) :
    let n1 := (cpuTick.run n).2
    n1.pc = 0x808C ∧ n1.prg = smbPrg ∧ n1.ram = n.ram ∧
    (n1.a &&& 0x80 != 0) = false ∧ PrologueSafe 28 n1 := by
  have hfz : n.frozen = false := hsafe.2.2.2.2.2.2
  have hf1 : (fetch.run n).1 = 0x29 := by
    rw [fetch_eq_romByteAt n (by rw [hpc]; decide) hprg, hpc]; exact prologue_rom_bytes.2.2.2.2.2.2.2.2.1
  have h1pc : (fetch.run n).2.pc = 0x808B := by rw [fetch_run_pc, hpc]; rfl
  have h1prg : (fetch.run n).2.prg = smbPrg := by
    change (busRead { n with pc := n.pc + 1 } n.pc).1.prg = smbPrg; rw [busRead_prg]; exact hprg
  have h1ram : (fetch.run n).2.ram = n.ram := by
    change (busRead { n with pc := n.pc + 1 } n.pc).1.ram = n.ram; exact busRead_ram ..
  have h1s : PrologueSafe 34 (fetch.run n).2 :=
    busRead_prologueSafe _ _ 34 (by rw [hpc]; decide) hsafe
  let s1 := (fetch.run n).2
  have hf2 : (fetch.run s1).1 = 0x7E := by
    rw [fetch_eq_romByteAt s1 (by rw [h1pc]; decide) h1prg, h1pc]; exact prologue_rom_bytes.2.2.2.2.2.2.2.2.2.1
  have h2pc : (fetch.run s1).2.pc = 0x808C := by rw [fetch_run_pc, h1pc]; rfl
  have h2prg : (fetch.run s1).2.prg = smbPrg := by
    change (busRead { s1 with pc := s1.pc + 1 } s1.pc).1.prg = smbPrg; rw [busRead_prg]; exact h1prg
  have h2ram : (fetch.run s1).2.ram = n.ram := by
    change (busRead { s1 with pc := s1.pc + 1 } s1.pc).1.ram = n.ram; exact (busRead_ram ..).trans h1ram
  have h2s : PrologueSafe 28 (fetch.run s1).2 :=
    busRead_prologueSafe _ _ 28 (by rw [h1pc]; decide) h1s
  have hop : opTable[(fetch.run n).1.toNat]! = (Mn.AND, Mode.imm) := by rw [hf1]; rfl
  have haddr_eq : ((addr Mode.imm).run s1).2 = { (fetch.run s1).2 with rm := 0x7E } := by
    rw [addr_imm_run, hf2]
  let sPost := ((exec Mn.AND).run ((addr Mode.imm).run s1).2).2
  have hpost_safe : PrologueSafe 28 sPost := by
    dsimp only [sPost]; rw [exec_and_run, haddr_eq]; exact h2s
  have htick_eq : (cpuTick.run n).2 = sPost :=
    cpuTick_run_core_snd n Mn.AND Mode.imm hfz (congrArg Prod.fst hop) (congrArg Prod.snd hop)
      hpost_safe.2.2.2.1
  rw [htick_eq]
  refine ⟨?_, ?_, ?_, ?_, hpost_safe⟩
  · dsimp only [sPost]; rw [exec_and_run, haddr_eq]; exact h2pc
  · dsimp only [sPost]; rw [exec_and_run, haddr_eq]; exact h2prg
  · dsimp only [sPost]; rw [exec_and_run, haddr_eq]; exact h2ram
  · dsimp only [sPost]; rw [exec_and_run, haddr_eq]
    exact (by decide : ∀ v : UInt8, ((v &&& 0x7E) &&& 0x80 != 0) = false) _

private theorem tick_808c (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc = 0x808C)
    (ha : (n.a &&& 0x80 != 0) = false) (hsafe : PrologueSafe 28 n) :
    let n1 := (cpuTick.run n).2
    n1.pc = 0x808F ∧ n1.ram = n.ram ∧ NmiQuiet n1 := by
  have hfz : n.frozen = false := hsafe.2.2.2.2.2.2
  obtain ⟨s1, hs1⟩ : ∃ s1, (fetch.run n).2 = s1 := ⟨_, rfl⟩
  have hf1 : (fetch.run n).1 = 0x8D := by
    rw [fetch_eq_romByteAt n (by rw [hpc]; decide) hprg, hpc]; exact prologue_rom_bytes.2.2.2.2.2.2.2.2.2.2.1
  have h1pc : s1.pc = 0x808D := by rw [← hs1, fetch_run_pc, hpc]; rfl
  have h1prg : s1.prg = smbPrg := by
    rw [← hs1]; change (busRead { n with pc := n.pc + 1 } n.pc).1.prg = smbPrg; rw [busRead_prg]; exact hprg
  have h1ram : s1.ram = n.ram := by
    rw [← hs1]; change (busRead { n with pc := n.pc + 1 } n.pc).1.ram = n.ram; exact busRead_ram ..
  have h1a : s1.a = n.a := by
    rw [← hs1]; change (busRead { n with pc := n.pc + 1 } n.pc).1.a = n.a; exact busRead_a ..
  have h1s : PrologueSafe 22 s1 := by
    rw [← hs1]; exact busRead_prologueSafe _ _ 22 (by rw [hpc]; decide) hsafe
  obtain ⟨s2, hs2⟩ : ∃ s2, (fetch.run s1).2 = s2 := ⟨_, rfl⟩
  have hf2 : (fetch.run s1).1 = 0x00 := by
    rw [fetch_eq_romByteAt s1 (by rw [h1pc]; decide) h1prg, h1pc]; exact prologue_rom_bytes.2.2.2.2.2.2.2.2.2.2.2.1
  have h2pc : s2.pc = 0x808E := by rw [← hs2, fetch_run_pc, h1pc]; rfl
  have h2prg : s2.prg = smbPrg := by
    rw [← hs2]; change (busRead { s1 with pc := s1.pc + 1 } s1.pc).1.prg = smbPrg; rw [busRead_prg]; exact h1prg
  have h2ram : s2.ram = n.ram := by
    rw [← hs2]; change (busRead { s1 with pc := s1.pc + 1 } s1.pc).1.ram = n.ram; exact (busRead_ram ..).trans h1ram
  have h2a : s2.a = n.a := by
    rw [← hs2]; change (busRead { s1 with pc := s1.pc + 1 } s1.pc).1.a = n.a; exact (busRead_a ..).trans h1a
  have h2s : PrologueSafe 16 s2 := by
    rw [← hs2]; exact busRead_prologueSafe _ _ 16 (by rw [h1pc]; decide) h1s
  obtain ⟨s3, hs3⟩ : ∃ s3, (fetch.run s2).2 = s3 := ⟨_, rfl⟩
  have hf3 : (fetch.run s2).1 = 0x20 := by
    rw [fetch_eq_romByteAt s2 (by rw [h2pc]; decide) h2prg, h2pc]; exact prologue_rom_bytes.2.2.2.2.2.2.2.2.2.2.2.2
  have h3pc : s3.pc = 0x808F := by rw [← hs3, fetch_run_pc, h2pc]; rfl
  have h3ram : s3.ram = n.ram := by
    rw [← hs3]; change (busRead { s2 with pc := s2.pc + 1 } s2.pc).1.ram = n.ram; exact (busRead_ram ..).trans h2ram
  have h3a : s3.a = n.a := by
    rw [← hs3]; change (busRead { s2 with pc := s2.pc + 1 } s2.pc).1.a = n.a; exact (busRead_a ..).trans h2a
  have h3s : PrologueSafe 10 s3 := by
    rw [← hs3]; exact busRead_prologueSafe _ _ 10 (by rw [h2pc]; decide) h2s
  have hq : NmiQuiet (rawWrite (withTa s3 0x2000) 0x2000 s3.a) :=
    rawWrite_prologueSafe_2000_off (withTa s3 0x2000) s3.a (by rw [h3a]; exact ha) h3s.2.2.1
  have htick := cpuTick_sta_abw n s1 s2 s3 0x00 0x20 0x2000 hfz
    hf1 hs1 hf2 hs2 hf3 hs3 (by decide) hq.2.2.2
  rw [htick]
  refine ⟨?_, ?_, hq⟩
  · rw [rawWrite_pc]; exact h3pc
  · rw [rawWrite_ram]; simp only [show ¬ ((0x2000 : UInt16) < 0x2000) by decide, ↓reduceIte]; exact h3ram

/-- Executing SMB's 5-instruction NMI prologue (`$8082..$808C`) from a clean state
    lands at `$808F`, clears bit 7 of `$0778`, and establishes `NmiQuiet`. -/
theorem tickN_nmi_prologue_quiet (n : Nes)
    (hprg : n.prg = smbPrg) (hsz : n.ram.size = 0x800)
    (hpc : n.pc = 0x8082) (hsafe : PrologueSafe 100 n) :
    (NesMario.Bounds.tickN 5 n).pc = 0x808F ∧
    NmiQuiet (NesMario.Bounds.tickN 5 n) ∧
    ((NesMario.Bounds.tickN 5 n).ram.get! 0x778 &&& 0x80) = 0 := by
  have t1 := tick_8082 n hprg hpc hsafe
  have t2 := tick_8085 _ t1.2.1 t1.1 t1.2.2.2
  have t3 := tick_8087 _ t2.2.1 t2.1 (by rw [t2.2.2.1, t1.2.2.1]; exact hsz) t2.2.2.2.1 t2.2.2.2.2
  have t4 := tick_808a _ t3.2.1 t3.1 t3.2.2.2.2.2
  have t5 := tick_808c _ t4.2.1 t4.1 t4.2.2.2.1 t4.2.2.2.2
  change (cpuTick.run (cpuTick.run (cpuTick.run (cpuTick.run (cpuTick.run n).2).2).2).2).2.pc = 0x808F ∧
    NmiQuiet (cpuTick.run (cpuTick.run (cpuTick.run (cpuTick.run (cpuTick.run n).2).2).2).2).2 ∧
    ((cpuTick.run (cpuTick.run (cpuTick.run (cpuTick.run (cpuTick.run n).2).2).2).2).2.ram.get! 0x778 &&& 0x80) = 0
  refine ⟨t5.1, t5.2.2, ?_⟩
  rw [t5.2.1, t4.2.2.1]; exact t3.2.2.2.1

/-! ## Part E: Verified ROM write & mask certificates over non-IRQ `shapeTable` -/

private def nonIrqNodes : List (UInt16 × UInt8 × UInt8) :=
  shapeTable.toList.filter (fun e => e.2.1 != 3)

private def isDirectPpuCtrlWrite (pc : UInt16) : Bool :=
  writesMemMn (staticMn pc) && match staticMode pc with
    | .abw | .abr => isPpuCtrl (romWordAt (pc + 1))
    | _ => false

private def isIndexedPpuCtrlWrite (pc : UInt16) : Bool :=
  writesMemMn (staticMn pc) && match staticMode pc with
    | .axw | .ayw | .axm | .aym =>
      (List.range 256).any (fun i => isPpuCtrl (romWordAt (pc + 1) + i.toUInt16))
    | _ => false

private def isIndirectWrite (pc : UInt16) : Bool :=
  writesMemMn (staticMn pc) && match staticMode pc with
    | .ixr | .ixw | .iym | .iyr | .iyw => true
    | _ => false

private def isDirectMirror778Write (pc : UInt16) : Bool :=
  writesMemMn (staticMn pc) && match staticMode pc with
    | .abw | .abr =>
      let a := romWordAt (pc + 1)
      a < 0x2000 && (a &&& 0x7FF == 0x778)
    | _ => false

private def isIndexedMirror778Write (pc : UInt16) : Bool :=
  writesMemMn (staticMn pc) && match staticMode pc with
    | .axw | .ayw | .axm | .aym =>
      (List.range 256).any (fun i =>
        let a := romWordAt (pc + 1) + i.toUInt16
        a < 0x2000 && (a &&& 0x7FF == 0x778))
    | _ => false

theorem ppuCtrl_census_complete :
    (nonIrqNodes.filter (fun e => isDirectPpuCtrlWrite e.1)).map (·.1) =
      [0x8004, 0x808C, 0x816C, 0x817E, 0x8EED] ∧
    (nonIrqNodes.filter (fun e => isIndexedPpuCtrlWrite e.1)).map (·.1) = [] ∧
    (nonIrqNodes.filter (fun e => isIndirectWrite e.1)).map (·.1) =
      [0x871C, 0x90DC, 0x94F7, 0xB9B5, 0xBD4B, 0xBE35, 0xBEF4, 0xDE20, 0xE007] := by
  native_decide

theorem mirror778_census_complete :
    (nonIrqNodes.filter (fun e => isDirectMirror778Write e.1)).map (·.1) =
      [0x8087, 0x8EF0, 0x908E, 0x9094, 0xAFED] ∧
    (nonIrqNodes.filter (fun e => isIndexedMirror778Write e.1)).length = 39 := by
  native_decide

theorem writePPUReg1_callers :
    nonIrqNodes.filter (fun e =>
      let mn := staticMn e.1
      (mn == .JSR || mn == .JMP) && romWordAt (e.1 + 1) == 0x8EED) =
      [(0x8054, 0, 2), (0x8E23, 1, 2), (0x8EA9, 1, 3)] := by
  native_decide

theorem nmi_vector_and_bytes :
    romWordAt 0xFFFA = 0x8082 ∧
    [romByteAt 0x816C, romByteAt 0x816D, romByteAt 0x816E,
     romByteAt 0x8178, romByteAt 0x8179, romByteAt 0x817A,
     romByteAt 0x817B, romByteAt 0x817C, romByteAt 0x817D,
     romByteAt 0x817E, romByteAt 0x817F, romByteAt 0x8180, romByteAt 0x8181] =
      [0x8D, 0x00, 0x20, 0xAD, 0x02, 0x20, 0x68, 0x09, 0x80, 0x8D, 0x00, 0x20, 0x40] ∧
    [romByteAt 0x8E1F, romByteAt 0x8E20, romByteAt 0x8E21, romByteAt 0x8E22] =
      [0x09, 0x10, 0x29, 0xF0] ∧
    [romByteAt 0x8EA3, romByteAt 0x8EA4, romByteAt 0x8EA7, romByteAt 0x8EA8] =
      [0x09, 0x04, 0x29, 0xFB] ∧
    [romByteAt 0xAFE9, romByteAt 0xAFEA] = [0x29, 0xFE] := by
  native_decide

#print axioms cpuTick_ppuNmiInv
#print axioms cpuTick_nmiDelayInv
#print axioms cpuTick_nmiQuiet
#print axioms cpuTick_817e_no_interrupt
#print axioms tickN_nmi_prologue_quiet
#print axioms ppuCtrl_census_complete

end NesMario


