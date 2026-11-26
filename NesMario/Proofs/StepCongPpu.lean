import NesMario.Proofs.StepCong

/-!
# The PPU dot body does not read `cyc`/`fault`

`NesMario/Proofs/StepCong.lean` reduces the PPU half of stage 1 to `PpuDotBodyJunkFree`: the eight
dot-body functions must leave the two junk fields `cyc` and `fault` alone.  Those eight are
`let`-chains — the model mirrors cynes, where the dot body is a sequence of record updates — and the
`junky` tactic of `StepCong` cannot see through a chain: zeta-expanding `let s := {…84 fields…}`
inlines the whole record literal into every later guard, and the record-eta comparison blows the
heartbeat budget (measured: >2M heartbeats, see `notes/45-abs-commutation-proof.md`).

The fix is the one sketched in the `StepCong` module docstring: decompose each chain into
single-`if` *cells*, prove the cells, and recover the chain by composition.  Four combinators do
all the work:

* `Junky.ite` / `Junky.iteP` — one `if`, guard reading no junk field (Bool / Prop guard);
* `Junky.pre` / `Junky.preComp` — a cell whose guard depends on an early junk-free summary of the
  incoming state (the dot number `dx`, the line `dy`, `rend`, `fgOn`, …), plus the state itself;
* `Junky.comp` — composition, i.e. the chain itself;
* `junky_upd` — a cell that is a plain record update (no `if` at the top).

A chain `let s := f n; let k := …; body` *is* `body k (f n)` after zeta, so the composed cells are
definitionally equal to the model definitions: the final `exact`/`rfl` closes against `Ppu.loadBg`,
`Ppu.tick`, … unchanged.  This file therefore adds no restatement of the model.

A guard may read any field of the whole record, as long as it reads no junk field: the two guard
values are then related by `rfl` (`(n.setJunk c d).f` reduces to `n.f` definitionally).  That `rfl`
is exactly what the `junky` tactic could not exploit inside a chain, and it is why every `hc`/`hp`
below is a one-liner.
-/

namespace NesMario

/-! ## Helper facts about `Nes.setJunk` -/

@[simp] theorem Nes.setJunk_vread (n : Nes) (c : Nat) (d : Option String) (a : UInt16) :
    Ppu.vread (n.setJunk c d) a = Ppu.vread n a := rfl
@[simp] theorem Nes.setJunk_maskOn (n : Nes) (c : Nat) (d : Option String) :
    Ppu.maskOn (n.setJunk c d) = Ppu.maskOn n := rfl
@[simp] theorem Nes.setJunk_inRange (n : Nes) (c : Nat) (d : Option String) (sd : UInt8) :
    Ppu.inRange (n.setJunk c d) sd = Ppu.inRange n sd := rfl

/-! ## The cells -/

theorem Junky.ite {c : Nes → Bool} (hc : ∀ n c' d', c (n.setJunk c' d') = c n)
    {f g : Nes → Nes} (hf : Junky f) (hg : Junky g) :
    Junky (fun n => if c n then f n else g n) := by
  intro n c' d'
  dsimp only
  rw [hc n c' d']
  by_cases h : c n
  · simp only [h, ite_true]; exact hf n c' d'
  · simp only [h]; exact hg n c' d'

theorem Junky.iteP {p : Nes → Prop} [DecidablePred p] (hp : ∀ n c d, p (n.setJunk c d) ↔ p n)
    {f g : Nes → Nes} (hf : Junky f) (hg : Junky g) :
    Junky (fun n => if p n then f n else g n) := by
  intro n c' d'
  dsimp only
  by_cases h : p n
  · have h' : p (n.setJunk c' d') := (hp n c' d').mpr h
    simp only [h, h', ite_true]
    exact hf n c' d'
  · have h' : ¬ p (n.setJunk c' d') := fun hh => h ((hp n c' d').mp hh)
    simp only [h, h']
    exact hg n c' d'

/-- A cell that reads only the junk-free summary `p` of its incoming state. -/
theorem Junky.pre {α : Type} {p : Nes → α} (hp : ∀ n c d, p (n.setJunk c d) = p n)
    {f : α → Nes → Nes} (hf : ∀ a, Junky (f a)) : Junky (fun n => f (p n) n) := by
  intro n c d
  show f (p (n.setJunk c d)) (n.setJunk c d) = _
  rw [hp]
  exact hf (p n) n c d

/-- A cell that reads the junk-free summary `p` of its incoming state, the state itself having
already gone through the previous cell `g`. -/
theorem Junky.preComp {α : Type} {p : Nes → α} (hp : ∀ n c d, p (n.setJunk c d) = p n)
    {f : α → Nes → Nes} (hf : ∀ a, Junky (f a)) {g : Nes → Nes} (hg : Junky g) :
    Junky (fun n => f (p n) (g n)) := by
  intro n c d
  show f (p (n.setJunk c d)) (g (n.setJunk c d)) = _
  rw [hp, hg]
  exact hf (p n) (g n) c d

/-- A cell that is a plain record update (no `if` at the top). -/
macro "junky_upd" : tactic =>
  `(tactic| (intro n c d
             simp only [Nes.setJunk, Nes.setJunk_ite, Nes.setJunk_vread, Nes.setJunk_maskOn,
                        Nes.setJunk_inRange]
             try rfl))

/-! ## `Ppu.updFg` (a `foldl`, used by both dot bodies) -/

theorem junky_foldl_updFgOne (l : List Nat) :
    Junky (fun n : Nes => l.foldl Ppu.updFgOne n) := by
  induction l with
  | nil => exact (Junky.id : Junky (fun n : Nes => n))
  | cons a t ih =>
    rw [show (fun n : Nes => (a :: t).foldl Ppu.updFgOne n)
          = (fun n => t.foldl Ppu.updFgOne (Ppu.updFgOne n a)) from by
        funext n; rw [List.foldl_cons]]
    exact ih.comp (updFgOne_j a)

theorem updFg_j : Junky Ppu.updFg := by
  have hbody : ∀ q : Bool × Nat, Junky (fun n : Nes =>
      if !q.1 then n else (List.range q.2).foldl Ppu.updFgOne n) := by
    intro q
    exact Junky.ite (c := fun _ => !q.1) (fun _ _ _ => rfl) Junky.id (junky_foldl_updFgOne _)
  exact Junky.pre (p := fun n : Nes => (n.fgOn, n.fgCountNext.toNat)) (by intro m c d; rfl) hbody

/-! ## `PPU::load_background_shifters` -/

theorem loadBg_j : Junky Ppu.loadBg := by
  -- the `update_background_shifters` cell
  have hshift : Junky (fun n : Nes => if Ppu.maskOn n then
      { n with bs0 := n.bs0 <<< 1, bs1 := n.bs1 <<< 1, bs2 := n.bs2 <<< 1, bs3 := n.bs3 <<< 1 }
      else n) := by
    refine Junky.ite (c := Ppu.maskOn) (by intro m c d; rfl) ?_ Junky.id
    junky_upd
  -- the dot-phase dispatch, over the dot number, the pre-fetch `rend` and the shifted state
  have hchain : ∀ p : UInt16 × Bool, Junky (fun s : Nes =>
      if !p.2 then s
      else if p.1 == 1 then
        { s with
          bs0 := (s.bs0 &&& 0xFF00) ||| s.bd2.toUInt16
          bs1 := (s.bs1 &&& 0xFF00) ||| s.bd3.toUInt16
          bs2 := (s.bs2 &&& 0xFF00) ||| (if s.bd1 &&& 1 != 0 then 0xFF else 0)
          bs3 := (s.bs3 &&& 0xFF00) ||| (if s.bd1 &&& 2 != 0 then 0xFF else 0)
          bd0 := Ppu.vread s (0x2000 ||| (s.v &&& 0x0FFF)) }
      else if p.1 == 3 then
        (let a : UInt16 := (0x23C0 : UInt16) ||| (s.v &&& (0x0C00 : UInt16)) |||
            ((s.v >>> 4) &&& (0x38 : UInt16)) ||| ((s.v >>> 2) &&& (0x07 : UInt16))
        let b := Ppu.vread s a
        let b := if s.v &&& 0x0040 != 0 then b >>> 4 else b
        let b := if s.v &&& 0x0002 != 0 then b >>> 2 else b
        { s with bd1 := b &&& 3 })
      else if p.1 == 5 then
        (let a := (if s.bgTable then (0x1000 : UInt16) else 0) ||| (s.bd0.toUInt16 <<< 4) |||
            (s.v >>> 12)
        { s with bd2 := Ppu.vread s a })
      else if p.1 == 7 then
        (let a := (if s.bgTable then (0x1000 : UInt16) else 0) ||| (s.bd0.toUInt16 <<< 4) |||
            (s.v >>> 12)
        { s with bd3 := Ppu.vread s (a + 8) })
      else if p.1 == 0 then Ppu.incX s
      else s) := by
    intro p
    refine Junky.ite (c := fun s => !p.2) (fun _ _ _ => rfl) Junky.id ?_
    refine Junky.ite (c := fun s => p.1 == 1) (fun _ _ _ => rfl) ?_ ?_
    · junky_upd
    refine Junky.ite (c := fun s => p.1 == 3) (fun _ _ _ => rfl) ?_ ?_
    · junky_upd
    refine Junky.ite (c := fun s => p.1 == 5) (fun _ _ _ => rfl) ?_ ?_
    · junky_upd
    refine Junky.ite (c := fun s => p.1 == 7) (fun _ _ _ => rfl) ?_ ?_
    · junky_upd
    exact Junky.ite (c := fun s => p.1 == 0) (fun _ _ _ => rfl) incX_j Junky.id
  exact Junky.preComp (p := fun n : Nes => (n.dx &&& 7, n.rend)) (by intro m c d; rfl) hchain hshift

/-! ## `PPU::decay_step` -/

theorem decayStep_j : Junky Ppu.decayStep := by
  have h0 : Junky (fun n : Nes => if n.dc0 > 0 then
      (let d := n.dc0 - 1
       { n with dc0 := d, decay := if d == 0 then n.decay &&& 0x3F else n.decay }) else n) := by
    refine Junky.iteP (p := fun n => n.dc0 > 0) (by intro m c d; rfl) ?_ Junky.id
    junky_upd
  have h1 : Junky (fun n : Nes => if n.dc1 > 0 then
      (let d := n.dc1 - 1
       { n with dc1 := d, decay := if d == 0 then n.decay &&& 0xDF else n.decay }) else n) := by
    refine Junky.iteP (p := fun n => n.dc1 > 0) (by intro m c d; rfl) ?_ Junky.id
    junky_upd
  have h2 : Junky (fun n : Nes => if n.dc2 > 0 then
      (let d := n.dc2 - 1
       { n with dc2 := d, decay := if d == 0 then n.decay &&& 0xE0 else n.decay }) else n) := by
    refine Junky.iteP (p := fun n => n.dc2 > 0) (by intro m c d; rfl) ?_ Junky.id
    junky_upd
  exact Junky.comp h2 (Junky.comp h1 h0)

/-! ## `PPU::tick_common` -/

theorem tickCommon_j : Junky Ppu.tickCommon := by
  -- the `rendDelayed`/`rend` edge, with its OAM-address increment side effect
  have h1inner : ∀ r : Bool, Junky (fun m : Nes =>
      if (m.dy < 240 || m.dy == 261) && !r && m.dx >= 65 && m.dx <= 256 then
        { m with oamPtr := m.oamPtr + 1 }
      else m) := by
    intro r
    refine Junky.ite (c := fun m =>
        (m.dy < 240 || m.dy == 261) && !r && m.dx >= 65 && m.dx <= 256)
      (fun _ _ _ => rfl) ?_ Junky.id
    junky_upd
  have h1 : Junky (fun n : Nes => if n.rendDelayed != n.rend then
      (let m := { n with rendDelayed := n.rend }
       if (m.dy < 240 || m.dy == 261) && !m.rendDelayed && m.dx >= 65 && m.dx <= 256 then
         { m with oamPtr := m.oamPtr + 1 }
       else m)
    else n) := by
    have hupd : Junky (fun n : Nes => { n with rendDelayed := n.rend }) := by junky_upd
    have hbody : Junky (fun n : Nes => (fun m : Nes =>
        if (m.dy < 240 || m.dy == 261) && !m.rendDelayed && m.dx >= 65 && m.dx <= 256 then
          { m with oamPtr := m.oamPtr + 1 } else m) ({ n with rendDelayed := n.rend })) :=
      Junky.preComp (p := fun n : Nes => n.rend) (by intro m c d; rfl) h1inner hupd
    exact Junky.ite (c := fun n => n.rendDelayed != n.rend) (fun _ _ _ => rfl) hbody Junky.id
  -- `rend` catches up with the mask
  have h2 : Junky (fun n : Nes => if n.rend != (Ppu.maskOn n) then
      { n with rend := Ppu.maskOn n } else n) := by
    refine Junky.ite (c := fun n => n.rend != (Ppu.maskOn n)) (fun _ _ _ => rfl) ?_ Junky.id
    junky_upd
  -- the write delay (`t`→`v` copy)
  have h3 : Junky (fun n : Nes => if n.wrDelay > 0 then
      (let m := { n with wrDelay := n.wrDelay - 1 }
       if m.wrDelay == 0 then { m with v := m.dv, t := m.dv } else m)
    else n) := by
    have hupd : Junky (fun n : Nes => { n with wrDelay := n.wrDelay - 1 }) := by junky_upd
    have hcell : Junky (fun m : Nes => if m.wrDelay == 0 then { m with v := m.dv, t := m.dv }
      else m) := by
      refine Junky.ite (c := fun m => m.wrDelay == 0) (fun _ _ _ => rfl) ?_ Junky.id
      junky_upd
    have hbody : Junky (fun n : Nes => (fun m : Nes => if m.wrDelay == 0 then
        { m with v := m.dv, t := m.dv } else m) ({ n with wrDelay := n.wrDelay - 1 })) :=
      Junky.comp hcell hupd
    exact Junky.iteP (p := fun n => n.wrDelay > 0) (by intro m c d; rfl) hbody Junky.id
  -- the read delay countdown
  have h4 : Junky (fun n : Nes => if n.rdDelay > 0 then { n with rdDelay := n.rdDelay - 1 }
      else n) := by
    refine Junky.iteP (p := fun n => n.rdDelay > 0) (by intro m c d; rfl) ?_ Junky.id
    junky_upd
  exact Junky.comp h4 (Junky.comp h3 (Junky.comp h2 h1))

/-! ## `PPU::dot_visible` -/

theorem dotVisible_j : Junky Ppu.dotVisible := by
  have hbody : ∀ x : UInt16, Junky (
      (fun n : Nes => if x > 0 && x < 257 then Ppu.blend n else n) ∘
      ((fun n : Nes => if x < 65 then Ppu.clearFg n
                       else if x < 257 then Ppu.evalFg n
                       else if x < 321 then Ppu.loadFg n else n) ∘
       ((fun n : Nes => if x >= 2 && x < 257 then Ppu.updFg n else n) ∘
        ((fun n : Nes => if x == 256 then Ppu.incY n
                         else if x == 257 then Ppu.resetX n else n) ∘
         (fun n : Nes => if x < 257 || (x >= 321 && x < 337) then Ppu.loadBg n else n))))) := by
    intro x
    have h1 : Junky (fun n : Nes =>
        if x < 257 || (x >= 321 && x < 337) then Ppu.loadBg n else n) :=
      Junky.ite (c := fun _ => x < 257 || (x >= 321 && x < 337)) (fun _ _ _ => rfl)
        loadBg_j Junky.id
    have h2 : Junky (fun n : Nes =>
        if x == 256 then Ppu.incY n else if x == 257 then Ppu.resetX n else n) :=
      Junky.ite (c := fun _ => x == 256) (fun _ _ _ => rfl) incY_j
        (Junky.ite (c := fun _ => x == 257) (fun _ _ _ => rfl) resetX_j Junky.id)
    have h3 : Junky (fun n : Nes => if x >= 2 && x < 257 then Ppu.updFg n else n) :=
      Junky.ite (c := fun _ => x >= 2 && x < 257) (fun _ _ _ => rfl) updFg_j Junky.id
    have h4 : Junky (fun n : Nes => if x < 65 then Ppu.clearFg n
        else if x < 257 then Ppu.evalFg n else if x < 321 then Ppu.loadFg n else n) :=
      Junky.iteP (p := fun _ => x < 65) (fun _ _ _ => Iff.rfl) clearFg_j
        (Junky.iteP (p := fun _ => x < 257) (fun _ _ _ => Iff.rfl) evalFg_j
          (Junky.iteP (p := fun _ => x < 321) (fun _ _ _ => Iff.rfl) loadFg_j Junky.id))
    have h5 : Junky (fun n : Nes => if x > 0 && x < 257 then Ppu.blend n else n) :=
      Junky.ite (c := fun _ => x > 0 && x < 257) (fun _ _ _ => rfl) blend_j Junky.id
    exact Junky.comp h5 (Junky.comp h4 (Junky.comp h3 (Junky.comp h2 h1)))
  exact Junky.pre (p := fun n : Nes => n.dx) (by intro m c d; rfl) hbody

/-! ## `PPU::dot_prerender` -/

theorem dotPrerender_j : Junky Ppu.dotPrerender := by
  have hbody : ∀ x : UInt16, Junky (
      (fun n : Nes => if n.rend && x == 339 && n.oddLatch then { n with dx := 340 } else n) ∘
      ((fun n : Nes => if x > 1 then (if x < 257 then Ppu.updFg n
                                      else if x < 321 then Ppu.loadFg n else n) else n) ∘
       ((fun n : Nes => if x == 256 then Ppu.incY n
                        else if x == 257 then Ppu.resetX n
                        else if x >= 280 && x < 305 then Ppu.resetY n else n) ∘
        ((fun n : Nes => if x < 257 || (x >= 321 && x < 337) then Ppu.loadBg n else n) ∘
         (fun n : Nes => if x == 1 then { n with vblank := false, nmiLine := false } else n))))) := by
    intro x
    have h1 : Junky (fun n : Nes =>
        if x == 1 then { n with vblank := false, nmiLine := false } else n) := by
      refine Junky.ite (c := fun _ => x == 1) (fun _ _ _ => rfl) ?_ Junky.id
      junky_upd
    have h2 : Junky (fun n : Nes =>
        if x < 257 || (x >= 321 && x < 337) then Ppu.loadBg n else n) :=
      Junky.ite (c := fun _ => x < 257 || (x >= 321 && x < 337)) (fun _ _ _ => rfl)
        loadBg_j Junky.id
    have h3 : Junky (fun n : Nes => if x == 256 then Ppu.incY n
        else if x == 257 then Ppu.resetX n
        else if x >= 280 && x < 305 then Ppu.resetY n else n) :=
      Junky.ite (c := fun _ => x == 256) (fun _ _ _ => rfl) incY_j
        (Junky.ite (c := fun _ => x == 257) (fun _ _ _ => rfl) resetX_j
          (Junky.ite (c := fun _ => x >= 280 && x < 305) (fun _ _ _ => rfl) resetY_j Junky.id))
    have h4 : Junky (fun n : Nes => if x > 1 then (if x < 257 then Ppu.updFg n
        else if x < 321 then Ppu.loadFg n else n) else n) :=
      Junky.iteP (p := fun _ => x > 1) (fun _ _ _ => Iff.rfl)
        (Junky.iteP (p := fun _ => x < 257) (fun _ _ _ => Iff.rfl) updFg_j
          (Junky.iteP (p := fun _ => x < 321) (fun _ _ _ => Iff.rfl) loadFg_j Junky.id)) Junky.id
    have h5 : Junky (fun n : Nes =>
        if n.rend && x == 339 && n.oddLatch then { n with dx := 340 } else n) := by
      refine Junky.ite (c := fun n => n.rend && x == 339 && n.oddLatch) (fun _ _ _ => rfl) ?_ Junky.id
      junky_upd
    exact Junky.comp h5 (Junky.comp h4 (Junky.comp h3 (Junky.comp h2 h1)))
  exact Junky.pre (p := fun n : Nes => n.dx) (by intro m c d; rfl) hbody

/-! ## `PPU::tick_line` on the wrap dot -/

theorem tickWrap_j : Junky Ppu.tickWrap := by
  have h1 : Junky (fun n : Nes => { n with dx := 0, dy := n.dy + 1 }) := by junky_upd
  have h2 : Junky (fun n : Nes => if n.dy > 261 then
      Ppu.decayStep { n with dy := 0, fgCount := 0, oddLatch := !n.oddLatch } else n) := by
    have hupd : Junky (fun n : Nes => { n with dy := 0, fgCount := 0, oddLatch := !n.oddLatch }) := by
      junky_upd
    refine Junky.iteP (p := fun n => n.dy > 261) (by intro m c d; rfl) ?_ Junky.id
    exact Junky.comp decayStep_j hupd
  have h4 : Junky (fun n : Nes => if n.dy == 261 then
      { n with overflow := false, zeroHit := false, fgSh := zeros 0x10 } else n) := by
    refine Junky.ite (c := fun n => n.dy == 261) (fun _ _ _ => rfl) ?_ Junky.id
    junky_upd
  exact Junky.comp tickCommon_j (Junky.comp h4 (Junky.comp resetFg_j (Junky.comp h2 h1)))

/-! ## `PPU::tick_line` on every other dot -/

theorem tickNoWrap_j : Junky Ppu.tickNoWrap := by
  have hinc : Junky (fun n : Nes => { n with dx := n.dx + 1 }) := by junky_upd
  have hdisp : ∀ x : UInt16, Junky (fun n : Nes =>
      if n.dy < 240 then Ppu.dotVisible n
      else if n.dy == 240 && x == 0 then n
      else if n.dy == 261 then Ppu.dotPrerender n
      else if x == 0 && n.dy == 241 then
        (let m := if !n.preventVbl then
            { n with vblank := true, nmiLine := n.nmiLine || n.nmiEnable } else n
         { m with preventVbl := false, frameReady := true })
      else n) := by
    intro x
    refine Junky.iteP (p := fun n => n.dy < 240) (by intro m c d; rfl) dotVisible_j ?_
    refine Junky.ite (c := fun n => n.dy == 240 && x == 0) (fun _ _ _ => rfl) Junky.id ?_
    refine Junky.ite (c := fun n => n.dy == 261) (fun _ _ _ => rfl) dotPrerender_j ?_
    refine Junky.ite (c := fun n => x == 0 && n.dy == 241) (fun _ _ _ => rfl) ?_ Junky.id
    have hpre : Junky (fun n : Nes => if !n.preventVbl then
        { n with vblank := true, nmiLine := n.nmiLine || n.nmiEnable } else n) := by
      refine Junky.ite (c := fun n => !n.preventVbl) (fun _ _ _ => rfl) ?_ Junky.id
      junky_upd
    have htail : Junky (fun n : Nes => { n with preventVbl := false, frameReady := true }) := by
      junky_upd
    exact Junky.comp htail hpre
  exact Junky.comp tickCommon_j
    (Junky.preComp (p := fun n : Nes => n.dx) (by intro m c d; rfl) hdisp hinc)

/-! ## `PPU::tick` -/

theorem tick_j : Junky Ppu.tick := by
  refine Junky.iteP (p := fun n => n.dx > 339) (by intro m c d; rfl) tickWrap_j ?_
  exact tickNoWrap_j

/-! ## The bundle -/

/-- The PPU dot body is junk-free: stage 1 needs no hypothesis for it. -/
theorem ppuDotBodyJunkFree : PpuDotBodyJunkFree :=
  ⟨loadBg_j, decayStep_j, tickCommon_j, dotVisible_j, dotPrerender_j, tickWrap_j,
   tickNoWrap_j, tick_j⟩

end NesMario
