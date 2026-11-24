import NesMario.Nes
import NesMario.Ppu
import NesMario.Cpu
import NesMario.Frame

/-!
# `step` does not read `cyc` or `fault` (stage 1 of the abs-commutation proof, part A)

`Nes.cyc` (the APU half-frame parity counter) is written by `apuTick` and never read.
`Nes.fault` is only ever written (`n.fault <|> some msg`, always together with `frozen := true`) and
read by nothing.  Every other field of `Nes` is read somewhere by `cpuTick`/`Ppu.tick`.

`Nes.clean` erases exactly those two fields, and the goal is one frame of emulation commuting with
it:

  `clean (step pad n) = clean (step pad (clean n))`.

This file contains the *scaffolding* of that argument — the normaliser, its 84 projection lemmas,
`ite_proj` (pushing an arbitrary `F : Nes → α` through an `ite`) and the `_clean` lemmas for the
`@[inline]` PPU helpers — plus the older `CongF` formulation.  S6 found that this `clean`-based
formulation cannot be driven by `dsimp`: normalising inside an `ite` *condition* leaves the `ite`'s
`Decidable` instance behind, and the resulting goal is no longer type-correct at `implicit`
transparency.  The working formulation is `Junky` in `NesMario/Proofs/StepCong.lean`, which
normalises with projection `simp` lemmas instead and is proved there for 10 of the PPU primitives.

The PPU pixel-pipeline fields (`bd*`, `bs*`, the `fg*` set, `zeroLine`, `zeroShould`, `evalStep`)
stay carried here — the "washout" lemmas that would let us drop them are a separate and much harder
question, see `notes/45-abs-commutation-proof.md` §8.5.
-/
namespace NesMario

/-- Erase the two fields that no emulator primitive reads. -/
@[reducible] def Nes.clean (n : Nes) : Nes := { n with cyc := 0, fault := none }

theorem Nes.clean_idem (n : Nes) : Nes.clean (Nes.clean n) = Nes.clean n := rfl

@[simp] theorem Nes.clean_a (n : Nes) : (Nes.clean n).a = n.a := rfl
@[simp] theorem Nes.clean_x (n : Nes) : (Nes.clean n).x = n.x := rfl
@[simp] theorem Nes.clean_y (n : Nes) : (Nes.clean n).y = n.y := rfl
@[simp] theorem Nes.clean_s (n : Nes) : (Nes.clean n).s = n.s := rfl
@[simp] theorem Nes.clean_p (n : Nes) : (Nes.clean n).p = n.p := rfl
@[simp] theorem Nes.clean_pc (n : Nes) : (Nes.clean n).pc = n.pc := rfl
@[simp] theorem Nes.clean_ta (n : Nes) : (Nes.clean n).ta = n.ta := rfl
@[simp] theorem Nes.clean_rm (n : Nes) : (Nes.clean n).rm = n.rm := rfl
@[simp] theorem Nes.clean_frozen (n : Nes) : (Nes.clean n).frozen = n.frozen := rfl
@[simp] theorem Nes.clean_nmiLine (n : Nes) : (Nes.clean n).nmiLine = n.nmiLine := rfl
@[simp] theorem Nes.clean_nmiEdge (n : Nes) : (Nes.clean n).nmiEdge = n.nmiEdge := rfl
@[simp] theorem Nes.clean_nmiDelay (n : Nes) : (Nes.clean n).nmiDelay = n.nmiDelay := rfl
@[simp] theorem Nes.clean_nmiShould (n : Nes) : (Nes.clean n).nmiShould = n.nmiShould := rfl
@[simp] theorem Nes.clean_cyc (n : Nes) : (Nes.clean n).cyc = 0 := rfl
@[simp] theorem Nes.clean_ram (n : Nes) : (Nes.clean n).ram = n.ram := rfl
@[simp] theorem Nes.clean_oam (n : Nes) : (Nes.clean n).oam = n.oam := rfl
@[simp] theorem Nes.clean_vram (n : Nes) : (Nes.clean n).vram = n.vram := rfl
@[simp] theorem Nes.clean_prgRam (n : Nes) : (Nes.clean n).prgRam = n.prgRam := rfl
@[simp] theorem Nes.clean_pal (n : Nes) : (Nes.clean n).pal = n.pal := rfl
@[simp] theorem Nes.clean_prg (n : Nes) : (Nes.clean n).prg = n.prg := rfl
@[simp] theorem Nes.clean_chr (n : Nes) : (Nes.clean n).chr = n.chr := rfl
@[simp] theorem Nes.clean_openBus (n : Nes) : (Nes.clean n).openBus = n.openBus := rfl
@[simp] theorem Nes.clean_pad1 (n : Nes) : (Nes.clean n).pad1 = n.pad1 := rfl
@[simp] theorem Nes.clean_pad2 (n : Nes) : (Nes.clean n).pad2 = n.pad2 := rfl
@[simp] theorem Nes.clean_sh1 (n : Nes) : (Nes.clean n).sh1 = n.sh1 := rfl
@[simp] theorem Nes.clean_sh2 (n : Nes) : (Nes.clean n).sh2 = n.sh2 := rfl
@[simp] theorem Nes.clean_apuLatch (n : Nes) : (Nes.clean n).apuLatch = n.apuLatch := rfl
@[simp] theorem Nes.clean_dmaPending (n : Nes) : (Nes.clean n).dmaPending = n.dmaPending := rfl
@[simp] theorem Nes.clean_dmaPage (n : Nes) : (Nes.clean n).dmaPage = n.dmaPage := rfl
@[simp] theorem Nes.clean_dx (n : Nes) : (Nes.clean n).dx = n.dx := rfl
@[simp] theorem Nes.clean_dy (n : Nes) : (Nes.clean n).dy = n.dy := rfl
@[simp] theorem Nes.clean_frameReady (n : Nes) : (Nes.clean n).frameReady = n.frameReady := rfl
@[simp] theorem Nes.clean_rend (n : Nes) : (Nes.clean n).rend = n.rend := rfl
@[simp] theorem Nes.clean_rendDelayed (n : Nes) : (Nes.clean n).rendDelayed = n.rendDelayed := rfl
@[simp] theorem Nes.clean_preventVbl (n : Nes) : (Nes.clean n).preventVbl = n.preventVbl := rfl
@[simp] theorem Nes.clean_incMode (n : Nes) : (Nes.clean n).incMode = n.incMode := rfl
@[simp] theorem Nes.clean_fgTable (n : Nes) : (Nes.clean n).fgTable = n.fgTable := rfl
@[simp] theorem Nes.clean_bgTable (n : Nes) : (Nes.clean n).bgTable = n.bgTable := rfl
@[simp] theorem Nes.clean_fgLarge (n : Nes) : (Nes.clean n).fgLarge = n.fgLarge := rfl
@[simp] theorem Nes.clean_nmiEnable (n : Nes) : (Nes.clean n).nmiEnable = n.nmiEnable := rfl
@[simp] theorem Nes.clean_gray (n : Nes) : (Nes.clean n).gray = n.gray := rfl
@[simp] theorem Nes.clean_bgLeft (n : Nes) : (Nes.clean n).bgLeft = n.bgLeft := rfl
@[simp] theorem Nes.clean_fgLeft (n : Nes) : (Nes.clean n).fgLeft = n.fgLeft := rfl
@[simp] theorem Nes.clean_bgOn (n : Nes) : (Nes.clean n).bgOn = n.bgOn := rfl
@[simp] theorem Nes.clean_fgOn (n : Nes) : (Nes.clean n).fgOn = n.fgOn := rfl
@[simp] theorem Nes.clean_emph (n : Nes) : (Nes.clean n).emph = n.emph := rfl
@[simp] theorem Nes.clean_overflow (n : Nes) : (Nes.clean n).overflow = n.overflow := rfl
@[simp] theorem Nes.clean_zeroHit (n : Nes) : (Nes.clean n).zeroHit = n.zeroHit := rfl
@[simp] theorem Nes.clean_vblank (n : Nes) : (Nes.clean n).vblank = n.vblank := rfl
@[simp] theorem Nes.clean_decay (n : Nes) : (Nes.clean n).decay = n.decay := rfl
@[simp] theorem Nes.clean_dc0 (n : Nes) : (Nes.clean n).dc0 = n.dc0 := rfl
@[simp] theorem Nes.clean_dc1 (n : Nes) : (Nes.clean n).dc1 = n.dc1 := rfl
@[simp] theorem Nes.clean_dc2 (n : Nes) : (Nes.clean n).dc2 = n.dc2 := rfl
@[simp] theorem Nes.clean_oddLatch (n : Nes) : (Nes.clean n).oddLatch = n.oddLatch := rfl
@[simp] theorem Nes.clean_w (n : Nes) : (Nes.clean n).w = n.w := rfl
@[simp] theorem Nes.clean_t (n : Nes) : (Nes.clean n).t = n.t := rfl
@[simp] theorem Nes.clean_v (n : Nes) : (Nes.clean n).v = n.v := rfl
@[simp] theorem Nes.clean_dv (n : Nes) : (Nes.clean n).dv = n.dv := rfl
@[simp] theorem Nes.clean_fineX (n : Nes) : (Nes.clean n).fineX = n.fineX := rfl
@[simp] theorem Nes.clean_rdDelay (n : Nes) : (Nes.clean n).rdDelay = n.rdDelay := rfl
@[simp] theorem Nes.clean_wrDelay (n : Nes) : (Nes.clean n).wrDelay = n.wrDelay := rfl
@[simp] theorem Nes.clean_buf (n : Nes) : (Nes.clean n).buf = n.buf := rfl
@[simp] theorem Nes.clean_bd0 (n : Nes) : (Nes.clean n).bd0 = n.bd0 := rfl
@[simp] theorem Nes.clean_bd1 (n : Nes) : (Nes.clean n).bd1 = n.bd1 := rfl
@[simp] theorem Nes.clean_bd2 (n : Nes) : (Nes.clean n).bd2 = n.bd2 := rfl
@[simp] theorem Nes.clean_bd3 (n : Nes) : (Nes.clean n).bd3 = n.bd3 := rfl
@[simp] theorem Nes.clean_bs0 (n : Nes) : (Nes.clean n).bs0 = n.bs0 := rfl
@[simp] theorem Nes.clean_bs1 (n : Nes) : (Nes.clean n).bs1 = n.bs1 := rfl
@[simp] theorem Nes.clean_bs2 (n : Nes) : (Nes.clean n).bs2 = n.bs2 := rfl
@[simp] theorem Nes.clean_bs3 (n : Nes) : (Nes.clean n).bs3 = n.bs3 := rfl
@[simp] theorem Nes.clean_fgData (n : Nes) : (Nes.clean n).fgData = n.fgData := rfl
@[simp] theorem Nes.clean_fgSh (n : Nes) : (Nes.clean n).fgSh = n.fgSh := rfl
@[simp] theorem Nes.clean_fgAttr (n : Nes) : (Nes.clean n).fgAttr = n.fgAttr := rfl
@[simp] theorem Nes.clean_fgPos (n : Nes) : (Nes.clean n).fgPos = n.fgPos := rfl
@[simp] theorem Nes.clean_fgDp (n : Nes) : (Nes.clean n).fgDp = n.fgDp := rfl
@[simp] theorem Nes.clean_fgCount (n : Nes) : (Nes.clean n).fgCount = n.fgCount := rfl
@[simp] theorem Nes.clean_fgCountNext (n : Nes) : (Nes.clean n).fgCountNext = n.fgCountNext := rfl
@[simp] theorem Nes.clean_oamPtr (n : Nes) : (Nes.clean n).oamPtr = n.oamPtr := rfl
@[simp] theorem Nes.clean_fgRdDelay (n : Nes) : (Nes.clean n).fgRdDelay = n.fgRdDelay := rfl
@[simp] theorem Nes.clean_fgAddr (n : Nes) : (Nes.clean n).fgAddr = n.fgAddr := rfl
@[simp] theorem Nes.clean_zeroLine (n : Nes) : (Nes.clean n).zeroLine = n.zeroLine := rfl
@[simp] theorem Nes.clean_zeroShould (n : Nes) : (Nes.clean n).zeroShould = n.zeroShould := rfl
@[simp] theorem Nes.clean_evalStep (n : Nes) : (Nes.clean n).evalStep = n.evalStep := rfl
@[simp] theorem Nes.clean_fault (n : Nes) : (Nes.clean n).fault = none := rfl

/-! ## Congruence boilerplate -/

/-- `f` does not read the junk fields: it gives the same state, up to junk, on `n` and `clean n`. -/
def CongF (f : Nes → Nes) : Prop := ∀ n, Nes.clean (f n) = Nes.clean (f (Nes.clean n))

/-- `CongF` for a function that also returns a value. -/
def CongG {α : Type} (f : Nes → Nes × α) : Prop :=
  ∀ n, (f n).2 = (f (Nes.clean n)).2 ∧ Nes.clean (f n).1 = Nes.clean (f (Nes.clean n)).1

theorem CongF.comp {f g : Nes → Nes} (hg : CongF g) (hf : CongF f) : CongF (g ∘ f) := by
  intro n
  show Nes.clean (g (f n)) = Nes.clean (g (f (Nes.clean n)))
  rw [hg (f n), hg (f (Nes.clean n)), hf n]

/-! ## `clean` commutes with control flow -/

theorem clean_ite (c : Prop) [Decidable c] (A B : Nes) :
    Nes.clean (if c then A else B) = if c then Nes.clean A else Nes.clean B := by
  by_cases h : c <;> simp [h]

theorem ite_proj {α : Type} (F : Nes → α) (c : Prop) [Decidable c] (A B : Nes) :
    F (if c then A else B) = if c then F A else F B := by
  by_cases h : c <;> simp [h]

/-! ## Value helpers commute with `clean` -/

@[simp] theorem Ppu.maskOn_clean (n : Nes) : Ppu.maskOn (Nes.clean n) = Ppu.maskOn n := by
  simp [Ppu.maskOn]
@[simp] theorem Ppu.idle_clean (n : Nes) : Ppu.idle (Nes.clean n) = Ppu.idle n := by simp [Ppu.idle]
@[simp] theorem Ppu.inc_clean (n : Nes) : Ppu.inc (Nes.clean n) = Ppu.inc n := by unfold Ppu.inc; rfl
@[simp] theorem Ppu.inRange_clean (n : Nes) (sy : UInt8) :
    Ppu.inRange (Nes.clean n) sy = Ppu.inRange n sy := by unfold Ppu.inRange; rfl
@[simp] theorem Ppu.vread_clean (n : Nes) (a : UInt16) : Ppu.vread (Nes.clean n) a = Ppu.vread n a := by
  simp [Ppu.vread]

/-- Solve `CongF f` by peeling one `if` at a time. -/
macro "congf" : tactic =>
  `(tactic| (intro n
             repeat' (first | rfl | (split <;> simp_all))
             all_goals (dsimp only [Nes.clean]; rfl)))

end NesMario

