import NesMario.Proofs.Cong

/-!
# `cyc` and `fault` are dead: the primitive transitions commute with erasing them

Stage 1 of the abs-commutation proof (`notes/45`, `notes/46`), part A — the CPU/bus half is in
`NesMario/Proofs/StepCongCpu.lean`.

`Nes.cyc` is written by `apuTick` and read by nothing; `Nes.fault` is only ever written (`n.fault <|>
some msg`, always together with `frozen := true`) and read by nothing.  Everything else in `Nes` is
read somewhere, so `Nes.clean` is the *finest* erasure of `Nes` that all primitives commute with
without further analysis.

The workhorse is the `Junky` predicate

    `Junky f  :=  ∀ n c d, f (n.setJunk c d) = (f n).setJunk c d`

— one equation, no case analysis on the junk values (`c`, `d` are universally quantified), closed
under composition (`Junky.comp`) and under the `StateM` combinators (`bind`, `map`, `modify`,
`modifyGet`).  The `junky` tactic discharges it for a *single* `if`/`let`-layer of the model.

## What the `junky` tactic has to work around (see `notes/45`, S6 section)

1. The two sides of a `Junky` goal have `if`-conditions that are propositionally but not
   syntactically equal (`(n.setJunk c d).rend = true` vs `n.rend = true`), and an `ite` carries its
   `Decidable` instance as an explicit argument.  Normalising *inside* a condition with `dsimp`
   leaves a goal that is not type-correct at `implicit` transparency ("Application type mismatch …
   `instDecidableEqBool`"), so `rfl` and `simp` then both fail.  Fix: normalise the conditions with
   the 82 `Nes.setJunk_<field>` `simp` lemmas (not with `dsimp`), then split and discharge each
   branch with `if_pos`/`if_neg` (those lemmas are instance-polymorphic).  This is what `junky`
   does, and it closes every definition that is a single `if` (with `let`s inside the *branches*).
2. Definitions that are chains of `let`s over the whole 84-field record fail: `dsimp`/`simp` zeta
   expands each intermediate state into the 84-field record literal, which then also appears inside
   the *guards* of the following `if`s; the resulting goals exceed `maxHeartbeats` even at 2M
   heartbeats.  `Ppu.decayStep`, `Ppu.tickCommon`, `Ppu.loadBg`, `Ppu.dotVisible`,
   `Ppu.dotPrerender`, `Ppu.tickWrap`, `Ppu.tickNoWrap` and `Ppu.tick` are of this kind and are
   *not* proved in this file: they are collected in `PpuDotBodyJunkFree` and proved by the cell
   decomposition of `NesMario/Proofs/StepCongPpu.lean` (`ppuDotBodyJunkFree`).  That split is the
   one sketched for `ds1`/`ds2`/`ds3` below: single-`if` cells composed with `Junky.comp`, the
   composition being definitionally equal to the original chain, so the model is not restated.
-/
namespace NesMario

/-! ## The junk relation -/

/-- Overwrite the two junk fields. -/
def Nes.setJunk (n : Nes) (c : Nat) (d : Option String) : Nes := { n with cyc := c, fault := d }

@[simp] theorem Nes.setJunk_ite (b : Bool) (A B : Nes) (c : Nat) (d : Option String) :
    (if b then A else B).setJunk c d = (if b then A.setJunk c d else B.setJunk c d) := by
  cases b <;> rfl

@[simp] theorem Nes.setJunk_zero (n : Nes) : n.setJunk 0 none = Nes.clean n := rfl

@[simp] theorem Nes.setJunk_apply_cyc (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).cyc = c := rfl
@[simp] theorem Nes.setJunk_apply_fault (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).fault = d := rfl

/-- `f` does not read the two junk fields. -/
def Junky (f : Nes → Nes) : Prop :=
  ∀ (n : Nes) (c : Nat) (d : Option String), f (n.setJunk c d) = (f n).setJunk c d

/-- `Junky` for a state-and-value function (state first). -/
def JunkyG {α : Type} (f : Nes → Nes × α) : Prop :=
  ∀ (n : Nes) (c : Nat) (d : Option String),
    f (n.setJunk c d) = ((f n).1.setJunk c d, (f n).2)

/-- `Junky` for a `StateM Nes` program (value first). -/
def JunkyM {α : Type} (f : M α) : Prop :=
  ∀ (n : Nes) (c : Nat) (d : Option String),
    f.run (n.setJunk c d) = ((f.run n).1, (f.run n).2.setJunk c d)

theorem Junky.id : Junky id := fun _ _ _ => rfl

theorem Junky.comp {f g : Nes → Nes} (hg : Junky g) (hf : Junky f) : Junky (g ∘ f) := by
  intro n c d
  show g (f (n.setJunk c d)) = (g (f n)).setJunk c d
  rw [hf, hg]

@[simp] theorem Nes.setJunk_a (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).a = n.a := rfl
@[simp] theorem Nes.setJunk_x (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).x = n.x := rfl
@[simp] theorem Nes.setJunk_y (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).y = n.y := rfl
@[simp] theorem Nes.setJunk_s (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).s = n.s := rfl
@[simp] theorem Nes.setJunk_p (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).p = n.p := rfl
@[simp] theorem Nes.setJunk_pc (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).pc = n.pc := rfl
@[simp] theorem Nes.setJunk_ta (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).ta = n.ta := rfl
@[simp] theorem Nes.setJunk_rm (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).rm = n.rm := rfl
@[simp] theorem Nes.setJunk_frozen (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).frozen = n.frozen := rfl
@[simp] theorem Nes.setJunk_nmiLine (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).nmiLine = n.nmiLine := rfl
@[simp] theorem Nes.setJunk_nmiEdge (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).nmiEdge = n.nmiEdge := rfl
@[simp] theorem Nes.setJunk_nmiDelay (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).nmiDelay = n.nmiDelay := rfl
@[simp] theorem Nes.setJunk_nmiShould (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).nmiShould = n.nmiShould := rfl
@[simp] theorem Nes.setJunk_ram (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).ram = n.ram := rfl
@[simp] theorem Nes.setJunk_oam (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).oam = n.oam := rfl
@[simp] theorem Nes.setJunk_vram (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).vram = n.vram := rfl
@[simp] theorem Nes.setJunk_prgRam (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).prgRam = n.prgRam := rfl
@[simp] theorem Nes.setJunk_pal (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).pal = n.pal := rfl
@[simp] theorem Nes.setJunk_prg (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).prg = n.prg := rfl
@[simp] theorem Nes.setJunk_chr (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).chr = n.chr := rfl
@[simp] theorem Nes.setJunk_openBus (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).openBus = n.openBus := rfl
@[simp] theorem Nes.setJunk_pad1 (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).pad1 = n.pad1 := rfl
@[simp] theorem Nes.setJunk_pad2 (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).pad2 = n.pad2 := rfl
@[simp] theorem Nes.setJunk_sh1 (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).sh1 = n.sh1 := rfl
@[simp] theorem Nes.setJunk_sh2 (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).sh2 = n.sh2 := rfl
@[simp] theorem Nes.setJunk_apuLatch (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).apuLatch = n.apuLatch := rfl
@[simp] theorem Nes.setJunk_dmaPending (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).dmaPending = n.dmaPending := rfl
@[simp] theorem Nes.setJunk_dmaPage (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).dmaPage = n.dmaPage := rfl
@[simp] theorem Nes.setJunk_dx (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).dx = n.dx := rfl
@[simp] theorem Nes.setJunk_dy (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).dy = n.dy := rfl
@[simp] theorem Nes.setJunk_frameReady (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).frameReady = n.frameReady := rfl
@[simp] theorem Nes.setJunk_rend (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).rend = n.rend := rfl
@[simp] theorem Nes.setJunk_rendDelayed (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).rendDelayed = n.rendDelayed := rfl
@[simp] theorem Nes.setJunk_preventVbl (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).preventVbl = n.preventVbl := rfl
@[simp] theorem Nes.setJunk_incMode (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).incMode = n.incMode := rfl
@[simp] theorem Nes.setJunk_fgTable (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).fgTable = n.fgTable := rfl
@[simp] theorem Nes.setJunk_bgTable (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).bgTable = n.bgTable := rfl
@[simp] theorem Nes.setJunk_fgLarge (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).fgLarge = n.fgLarge := rfl
@[simp] theorem Nes.setJunk_nmiEnable (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).nmiEnable = n.nmiEnable := rfl
@[simp] theorem Nes.setJunk_gray (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).gray = n.gray := rfl
@[simp] theorem Nes.setJunk_bgLeft (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).bgLeft = n.bgLeft := rfl
@[simp] theorem Nes.setJunk_fgLeft (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).fgLeft = n.fgLeft := rfl
@[simp] theorem Nes.setJunk_bgOn (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).bgOn = n.bgOn := rfl
@[simp] theorem Nes.setJunk_fgOn (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).fgOn = n.fgOn := rfl
@[simp] theorem Nes.setJunk_emph (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).emph = n.emph := rfl
@[simp] theorem Nes.setJunk_overflow (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).overflow = n.overflow := rfl
@[simp] theorem Nes.setJunk_zeroHit (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).zeroHit = n.zeroHit := rfl
@[simp] theorem Nes.setJunk_vblank (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).vblank = n.vblank := rfl
@[simp] theorem Nes.setJunk_decay (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).decay = n.decay := rfl
@[simp] theorem Nes.setJunk_dc0 (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).dc0 = n.dc0 := rfl
@[simp] theorem Nes.setJunk_dc1 (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).dc1 = n.dc1 := rfl
@[simp] theorem Nes.setJunk_dc2 (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).dc2 = n.dc2 := rfl
@[simp] theorem Nes.setJunk_oddLatch (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).oddLatch = n.oddLatch := rfl
@[simp] theorem Nes.setJunk_w (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).w = n.w := rfl
@[simp] theorem Nes.setJunk_t (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).t = n.t := rfl
@[simp] theorem Nes.setJunk_v (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).v = n.v := rfl
@[simp] theorem Nes.setJunk_dv (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).dv = n.dv := rfl
@[simp] theorem Nes.setJunk_fineX (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).fineX = n.fineX := rfl
@[simp] theorem Nes.setJunk_rdDelay (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).rdDelay = n.rdDelay := rfl
@[simp] theorem Nes.setJunk_wrDelay (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).wrDelay = n.wrDelay := rfl
@[simp] theorem Nes.setJunk_buf (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).buf = n.buf := rfl
@[simp] theorem Nes.setJunk_bd0 (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).bd0 = n.bd0 := rfl
@[simp] theorem Nes.setJunk_bd1 (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).bd1 = n.bd1 := rfl
@[simp] theorem Nes.setJunk_bd2 (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).bd2 = n.bd2 := rfl
@[simp] theorem Nes.setJunk_bd3 (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).bd3 = n.bd3 := rfl
@[simp] theorem Nes.setJunk_bs0 (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).bs0 = n.bs0 := rfl
@[simp] theorem Nes.setJunk_bs1 (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).bs1 = n.bs1 := rfl
@[simp] theorem Nes.setJunk_bs2 (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).bs2 = n.bs2 := rfl
@[simp] theorem Nes.setJunk_bs3 (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).bs3 = n.bs3 := rfl
@[simp] theorem Nes.setJunk_fgData (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).fgData = n.fgData := rfl
@[simp] theorem Nes.setJunk_fgSh (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).fgSh = n.fgSh := rfl
@[simp] theorem Nes.setJunk_fgAttr (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).fgAttr = n.fgAttr := rfl
@[simp] theorem Nes.setJunk_fgPos (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).fgPos = n.fgPos := rfl
@[simp] theorem Nes.setJunk_fgDp (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).fgDp = n.fgDp := rfl
@[simp] theorem Nes.setJunk_fgCount (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).fgCount = n.fgCount := rfl
@[simp] theorem Nes.setJunk_fgCountNext (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).fgCountNext = n.fgCountNext := rfl
@[simp] theorem Nes.setJunk_oamPtr (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).oamPtr = n.oamPtr := rfl
@[simp] theorem Nes.setJunk_fgRdDelay (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).fgRdDelay = n.fgRdDelay := rfl
@[simp] theorem Nes.setJunk_fgAddr (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).fgAddr = n.fgAddr := rfl
@[simp] theorem Nes.setJunk_zeroLine (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).zeroLine = n.zeroLine := rfl
@[simp] theorem Nes.setJunk_zeroShould (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).zeroShould = n.zeroShould := rfl
@[simp] theorem Nes.setJunk_evalStep (n : Nes) (c : Nat) (d : Option String) :
    (n.setJunk c d).evalStep = n.evalStep := rfl
/-- `Junky` for a pipeline whose first stage reads the (junk-free) `dx` of the incoming state. -/
theorem Junky.dxPipe {f : UInt16 → Nes → Nes} (hf : ∀ x, Junky (f x)) :
    Junky (fun n => f n.dx n) := by
  intro n c d
  show f (n.setJunk c d).dx (n.setJunk c d) = _
  rw [Nes.setJunk_dx]
  exact hf n.dx n c d

/-- `Junky` for `f n.dx (g n)`. -/
theorem Junky.dxComp {f : UInt16 → Nes → Nes} {g : Nes → Nes}
    (hf : ∀ x, Junky (f x)) (hg : Junky g) : Junky (fun n => f n.dx (g n)) := by
  intro n c d
  show f (n.setJunk c d).dx (g (n.setJunk c d)) = _
  rw [Nes.setJunk_dx, hg]
  exact hf n.dx (g n) c d

/-- Discharge `Junky f` for one *single-`if* layer of the model (see the module docstring for why
multi-`let` chains are not handled by this tactic). -/
macro "junky" f:ident : tactic =>
  `(tactic| (intro n c d
             unfold $f
             try simp only [Nes.setJunk_ite, Nes.setJunk_a, Nes.setJunk_x, Nes.setJunk_y, Nes.setJunk_s, Nes.setJunk_p, Nes.setJunk_pc, Nes.setJunk_ta, Nes.setJunk_rm, Nes.setJunk_frozen, Nes.setJunk_nmiLine, Nes.setJunk_nmiEdge, Nes.setJunk_nmiDelay, Nes.setJunk_nmiShould, Nes.setJunk_ram, Nes.setJunk_oam, Nes.setJunk_vram, Nes.setJunk_prgRam, Nes.setJunk_pal, Nes.setJunk_prg, Nes.setJunk_chr, Nes.setJunk_openBus, Nes.setJunk_pad1, Nes.setJunk_pad2, Nes.setJunk_sh1, Nes.setJunk_sh2, Nes.setJunk_apuLatch, Nes.setJunk_dmaPending, Nes.setJunk_dmaPage, Nes.setJunk_dx, Nes.setJunk_dy, Nes.setJunk_frameReady, Nes.setJunk_rend, Nes.setJunk_rendDelayed, Nes.setJunk_preventVbl, Nes.setJunk_incMode, Nes.setJunk_fgTable, Nes.setJunk_bgTable, Nes.setJunk_fgLarge, Nes.setJunk_nmiEnable, Nes.setJunk_gray, Nes.setJunk_bgLeft, Nes.setJunk_fgLeft, Nes.setJunk_bgOn, Nes.setJunk_fgOn, Nes.setJunk_emph, Nes.setJunk_overflow, Nes.setJunk_zeroHit, Nes.setJunk_vblank, Nes.setJunk_decay, Nes.setJunk_dc0, Nes.setJunk_dc1, Nes.setJunk_dc2, Nes.setJunk_oddLatch, Nes.setJunk_w, Nes.setJunk_t, Nes.setJunk_v, Nes.setJunk_dv, Nes.setJunk_fineX, Nes.setJunk_rdDelay, Nes.setJunk_wrDelay, Nes.setJunk_buf, Nes.setJunk_bd0, Nes.setJunk_bd1, Nes.setJunk_bd2, Nes.setJunk_bd3, Nes.setJunk_bs0, Nes.setJunk_bs1, Nes.setJunk_bs2, Nes.setJunk_bs3, Nes.setJunk_fgData, Nes.setJunk_fgSh, Nes.setJunk_fgAttr, Nes.setJunk_fgPos, Nes.setJunk_fgDp, Nes.setJunk_fgCount, Nes.setJunk_fgCountNext, Nes.setJunk_oamPtr, Nes.setJunk_fgRdDelay, Nes.setJunk_fgAddr, Nes.setJunk_zeroLine, Nes.setJunk_zeroShould, Nes.setJunk_evalStep]
             repeat' (first
               | rfl
               | (simp only [Nes.setJunk_ite, Nes.setJunk_a, Nes.setJunk_x, Nes.setJunk_y, Nes.setJunk_s, Nes.setJunk_p, Nes.setJunk_pc, Nes.setJunk_ta, Nes.setJunk_rm, Nes.setJunk_frozen, Nes.setJunk_nmiLine, Nes.setJunk_nmiEdge, Nes.setJunk_nmiDelay, Nes.setJunk_nmiShould, Nes.setJunk_ram, Nes.setJunk_oam, Nes.setJunk_vram, Nes.setJunk_prgRam, Nes.setJunk_pal, Nes.setJunk_prg, Nes.setJunk_chr, Nes.setJunk_openBus, Nes.setJunk_pad1, Nes.setJunk_pad2, Nes.setJunk_sh1, Nes.setJunk_sh2, Nes.setJunk_apuLatch, Nes.setJunk_dmaPending, Nes.setJunk_dmaPage, Nes.setJunk_dx, Nes.setJunk_dy, Nes.setJunk_frameReady, Nes.setJunk_rend, Nes.setJunk_rendDelayed, Nes.setJunk_preventVbl, Nes.setJunk_incMode, Nes.setJunk_fgTable, Nes.setJunk_bgTable, Nes.setJunk_fgLarge, Nes.setJunk_nmiEnable, Nes.setJunk_gray, Nes.setJunk_bgLeft, Nes.setJunk_fgLeft, Nes.setJunk_bgOn, Nes.setJunk_fgOn, Nes.setJunk_emph, Nes.setJunk_overflow, Nes.setJunk_zeroHit, Nes.setJunk_vblank, Nes.setJunk_decay, Nes.setJunk_dc0, Nes.setJunk_dc1, Nes.setJunk_dc2, Nes.setJunk_oddLatch, Nes.setJunk_w, Nes.setJunk_t, Nes.setJunk_v, Nes.setJunk_dv, Nes.setJunk_fineX, Nes.setJunk_rdDelay, Nes.setJunk_wrDelay, Nes.setJunk_buf, Nes.setJunk_bd0, Nes.setJunk_bd1, Nes.setJunk_bd2, Nes.setJunk_bd3, Nes.setJunk_bs0, Nes.setJunk_bs1, Nes.setJunk_bs2, Nes.setJunk_bs3, Nes.setJunk_fgData, Nes.setJunk_fgSh, Nes.setJunk_fgAttr, Nes.setJunk_fgPos, Nes.setJunk_fgDp, Nes.setJunk_fgCount, Nes.setJunk_fgCountNext, Nes.setJunk_oamPtr, Nes.setJunk_fgRdDelay, Nes.setJunk_fgAddr, Nes.setJunk_zeroLine, Nes.setJunk_zeroShould, Nes.setJunk_evalStep])
               | (split <;> simp_all only [if_pos, if_neg, Nes.setJunk_ite, Nes.setJunk_a, Nes.setJunk_x, Nes.setJunk_y, Nes.setJunk_s, Nes.setJunk_p, Nes.setJunk_pc, Nes.setJunk_ta, Nes.setJunk_rm, Nes.setJunk_frozen, Nes.setJunk_nmiLine, Nes.setJunk_nmiEdge, Nes.setJunk_nmiDelay, Nes.setJunk_nmiShould, Nes.setJunk_ram, Nes.setJunk_oam, Nes.setJunk_vram, Nes.setJunk_prgRam, Nes.setJunk_pal, Nes.setJunk_prg, Nes.setJunk_chr, Nes.setJunk_openBus, Nes.setJunk_pad1, Nes.setJunk_pad2, Nes.setJunk_sh1, Nes.setJunk_sh2, Nes.setJunk_apuLatch, Nes.setJunk_dmaPending, Nes.setJunk_dmaPage, Nes.setJunk_dx, Nes.setJunk_dy, Nes.setJunk_frameReady, Nes.setJunk_rend, Nes.setJunk_rendDelayed, Nes.setJunk_preventVbl, Nes.setJunk_incMode, Nes.setJunk_fgTable, Nes.setJunk_bgTable, Nes.setJunk_fgLarge, Nes.setJunk_nmiEnable, Nes.setJunk_gray, Nes.setJunk_bgLeft, Nes.setJunk_fgLeft, Nes.setJunk_bgOn, Nes.setJunk_fgOn, Nes.setJunk_emph, Nes.setJunk_overflow, Nes.setJunk_zeroHit, Nes.setJunk_vblank, Nes.setJunk_decay, Nes.setJunk_dc0, Nes.setJunk_dc1, Nes.setJunk_dc2, Nes.setJunk_oddLatch, Nes.setJunk_w, Nes.setJunk_t, Nes.setJunk_v, Nes.setJunk_dv, Nes.setJunk_fineX, Nes.setJunk_rdDelay, Nes.setJunk_wrDelay, Nes.setJunk_buf, Nes.setJunk_bd0, Nes.setJunk_bd1, Nes.setJunk_bd2, Nes.setJunk_bd3, Nes.setJunk_bs0, Nes.setJunk_bs1, Nes.setJunk_bs2, Nes.setJunk_bs3, Nes.setJunk_fgData, Nes.setJunk_fgSh, Nes.setJunk_fgAttr, Nes.setJunk_fgPos, Nes.setJunk_fgDp, Nes.setJunk_fgCount, Nes.setJunk_fgCountNext, Nes.setJunk_oamPtr, Nes.setJunk_fgRdDelay, Nes.setJunk_fgAddr, Nes.setJunk_zeroLine, Nes.setJunk_zeroShould, Nes.setJunk_evalStep]))))


/-! ## The single-`if` PPU primitives -/

@[simp] theorem incX_j : Junky Ppu.incX := by junky Ppu.incX
@[simp] theorem incY_j : Junky Ppu.incY := by junky Ppu.incY
@[simp] theorem resetX_j : Junky Ppu.resetX := by junky Ppu.resetX
@[simp] theorem resetY_j : Junky Ppu.resetY := by junky Ppu.resetY
@[simp] theorem clearFg_j : Junky Ppu.clearFg := by junky Ppu.clearFg
@[simp] theorem resetFg_j : Junky Ppu.resetFg := by junky Ppu.resetFg
@[simp] theorem updFgOne_j (i : Nat) : Junky (fun n => Ppu.updFgOne n i) := by junky Ppu.updFgOne
@[simp] theorem evalFg_j : Junky Ppu.evalFg := by junky Ppu.evalFg
@[simp] theorem loadFg_j : Junky Ppu.loadFg := by junky Ppu.loadFg
@[simp] theorem blend_j : Junky Ppu.blend := by junky Ppu.blend

/-! ## The PPU dot body

The eight dot-body functions are chains of `let`s over the whole record; see the module docstring,
item 2.  They are exactly the PPU dot body, and nothing else.  Their `Junky` proofs live in
`NesMario/Proofs/StepCongPpu.lean` (the cells) and are bundled here so that a consumer can take the
whole dot body as one hypothesis, e.g. before the CPU/bus half is assembled. -/

/-- The PPU dot body does not read `cyc`/`fault`.

Inhabited by `ppuDotBodyJunkFree` (`NesMario/Proofs/StepCongPpu.lean`): each of the eight
`let`-chains is split into single-`if` cells, so no field of this structure is a hypothesis. -/
structure PpuDotBodyJunkFree : Prop where
  /-- `PPU::load_bg`. -/
  loadBg : Junky Ppu.loadBg
  /-- `PPU::decay_step`. -/
  decayStep : Junky Ppu.decayStep
  /-- `PPU::tick_common`. -/
  tickCommon : Junky Ppu.tickCommon
  /-- `PPU::dot_visible` (visible lines). -/
  dotVisible : Junky Ppu.dotVisible
  /-- `PPU::dot_prerender` (the pre-render line). -/
  dotPrerender : Junky Ppu.dotPrerender
  /-- `PPU::tick_line` on the wrap dot. -/
  tickWrap : Junky Ppu.tickWrap
  /-- `PPU::tick_line` on every other dot. -/
  tickNoWrap : Junky Ppu.tickNoWrap
  /-- `PPU::tick`. -/
  tick : Junky Ppu.tick

end NesMario
