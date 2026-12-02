import NesMario.Bounds.RouteSegment
import NesMario.Proofs.Fetch
import NesMario.Proofs.BootSmb

/-!
# Exact CPU instructions which affect route bytes

These are instruction-body equations, not yet a claim about which PCs are reachable.
The frame-level law additionally needs fetch/decode, NMI, and `stepAux` sequencing.
-/

namespace NesMario.Bounds

open NesMario

/-- Exact RAM effect of the official `INC` instruction body.  The real 6502 performs a
dummy write of the old value and then writes `rm + 1`; only the final value survives. -/
theorem exec_inc_ram (n : Nes) (hsize : n.ram.size = 0x800) :
    ((NesMario.exec .INC).run n).2.ram =
      if n.ta < 0x2000 then n.ram.set! (n.ta &&& 0x7ff).toNat (n.rm + 1) else n.ram := by
  simp [NesMario.exec, NesMario.rmw, NesMario.getTa, NesMario.flag, NesMario.modP,
    NesMario.setRm, NesMario.wr, rawWrite_ram]
  change (rawWrite _ n.ta (n.rm + 1)).ram = _
  rw [rawWrite_ram]
  simp only [rawWrite_ram, rawWrite_ta]
  by_cases hta : n.ta < 0x2000
  · simp only [hta, ↓reduceIte]
    apply byteArray_set!_set!_same
    rw [hsize]
    change n.ta.toNat &&& 0x7ff < 0x800
    have hle : n.ta.toNat &&& 0x7ff ≤ 0x7ff := Nat.and_le_right
    omega
  · simp only [hta, ↓reduceIte]

/-- Specialize exact `INC` to `LevelNumber` (`$b2fd`). -/
theorem exec_inc_level_ram (n : Nes) (hsize : n.ram.size = 0x800)
    (hta : n.ta = 0x75c) (hrm : n.rm = UInt8.ofNat (Smb.levelNumber n.ram)) :
    ((NesMario.exec .INC).run n).2.ram =
      n.ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber n.ram + 1)) := by
  rw [exec_inc_ram n hsize, hta, hrm]
  simp [UInt8.ofNat_add]

/-- Exact RAM effect of `STA`. -/
theorem exec_sta_ram (n : Nes) :
    ((NesMario.exec .STA).run n).2.ram =
      if n.ta < 0x2000 then n.ram.set! (n.ta &&& 0x7ff).toNat n.a else n.ram := by
  simp [NesMario.exec, NesMario.getTa, NesMario.wr]
  change (rawWrite _ n.ta n.a).ram = _
  rw [rawWrite_ram, UInt16.toNat_and, UInt16.toNat_ofNat]

/-- Exact RAM effect of `STX`. -/
theorem exec_stx_ram (n : Nes) :
    ((NesMario.exec .STX).run n).2.ram =
      if n.ta < 0x2000 then n.ram.set! (n.ta &&& 0x7ff).toNat n.x else n.ram := by
  simp [NesMario.exec, NesMario.getTa, NesMario.wr]
  change (rawWrite _ n.ta n.x).ram = _
  rw [rawWrite_ram, UInt16.toNat_and, UInt16.toNat_ofNat]

/-- Exact RAM effect of `STY`. -/
theorem exec_sty_ram (n : Nes) :
    ((NesMario.exec .STY).run n).2.ram =
      if n.ta < 0x2000 then n.ram.set! (n.ta &&& 0x7ff).toNat n.y else n.ram := by
  simp [NesMario.exec, NesMario.getTa, NesMario.wr]
  change (rawWrite _ n.ta n.y).ram = _
  rw [rawWrite_ram, UInt16.toNat_and, UInt16.toNat_ofNat]

/-- Specialize exact `INC` to `AreaNumber` (`$b315`). -/
theorem exec_inc_area_ram (n : Nes) (hsize : n.ram.size = 0x800)
    (hta : n.ta = 0x760) (hrm : n.rm = UInt8.ofNat (Smb.areaNumber n.ram)) :
    ((NesMario.exec .INC).run n).2.ram =
      n.ram.set! 0x760 (UInt8.ofNat (Smb.areaNumber n.ram + 1)) := by
  rw [exec_inc_ram n hsize, hta, hrm]
  simp [UInt8.ofNat_add]

/-- A stack write is outside all three route-byte mirrors. -/
theorem stack_address_not_route (s : UInt8) :
    ¬ (((0x100 : UInt16) ||| s.toUInt16) < 0x2000 ∧
      ((((0x100 : UInt16) ||| s.toUInt16) &&& 0x7ff).toNat = 0x75c ∨
       (((0x100 : UInt16) ||| s.toUInt16) &&& 0x7ff).toNat = 0x75f ∨
       (((0x100 : UInt16) ||| s.toUInt16) &&& 0x7ff).toNat = 0x760)) := by
  revert s
  decide

/-- Pushing a byte preserves the route key. -/
theorem push_machineRouteKey (n : Nes) (v : UInt8) (hsize : n.ram.size = 0x800) :
    machineRouteKey ((NesMario.push v).run n).2 = machineRouteKey n := by
  simp [NesMario.push, NesMario.wr]
  change machineRouteKey (rawWrite _ ((0x100 : UInt16) ||| n.s.toUInt16) v) = _
  exact ramRouteKey_rawWrite_of_not_route _ _ _ hsize (stack_address_not_route n.s)

@[simp] theorem push_ram_size (n : Nes) (v : UInt8) :
    ((NesMario.push v).run n).2.ram.size = n.ram.size := by
  simp [NesMario.push, NesMario.wr]
  change (rawWrite _ ((0x100 : UInt16) ||| n.s.toUInt16) v).ram.size = _
  rw [rawWrite_ram_size]

@[simp] theorem rd_machineRouteKey (n : Nes) (a : UInt16) :
    machineRouteKey ((NesMario.rd a).run n).2 = machineRouteKey n := by
  simp [NesMario.rd]
  change ramRouteKey (busRead n a).1.ram = ramRouteKey n.ram
  rw [busRead_ram]

@[simp] theorem rd_ram_size (n : Nes) (a : UInt16) :
    ((NesMario.rd a).run n).2.ram.size = n.ram.size := by
  simp [NesMario.rd]
  change (busRead n a).1.ram.size = _
  rw [busRead_ram]

@[simp] theorem pullS_machineRouteKey (n : Nes) :
    machineRouteKey ((NesMario.pullS).run n).2 = machineRouteKey n := by
  rfl

/-- A state-monad computation preserves 2 KiB RAM and the projected route key. -/
def RouteInv {α : Type} (m : M α) : Prop :=
  ∀ n : Nes, n.ram.size = 0x800 →
    (m.run n).2.ram.size = 0x800 ∧ machineRouteKey (m.run n).2 = machineRouteKey n

theorem RouteInv.pure {α : Type} (a : α) : RouteInv (pure a) := by
  intro n hn
  exact ⟨hn, rfl⟩

theorem RouteInv.bind {α β : Type} {m : M α} {f : α → M β}
    (hm : RouteInv m) (hf : ∀ a, RouteInv (f a)) : RouteInv (m >>= f) := by
  intro n hn
  have hmn := hm n hn
  have hf' := hf (m.run n).1 (m.run n).2 hmn.1
  change ((f (m.run n).1).run (m.run n).2).2.ram.size = 0x800 ∧
    machineRouteKey ((f (m.run n).1).run (m.run n).2).2 = machineRouteKey n
  exact ⟨hf'.1, hf'.2.trans hmn.2⟩

theorem RouteInv.get : RouteInv (get : M Nes) := by
  intro n hn
  exact ⟨hn, rfl⟩

theorem RouteInv.modify {f : Nes → Nes} (hf : ∀ n, (f n).ram = n.ram) :
    RouteInv (modify f) := by
  intro n hn
  change (f n).ram.size = 0x800 ∧ ramRouteKey (f n).ram = ramRouteKey n.ram
  rw [hf]
  exact ⟨hn, rfl⟩

theorem RouteInv.modifyGet {α : Type} {f : Nes → α × Nes}
    (hf : ∀ n, (f n).2.ram = n.ram) : RouteInv (modifyGet f) := by
  intro n hn
  change (f n).2.ram.size = 0x800 ∧ ramRouteKey (f n).2.ram = ramRouteKey n.ram
  rw [hf]
  exact ⟨hn, rfl⟩

theorem RouteInv.setTa (a : UInt16) : RouteInv (NesMario.setTa a) := by
  apply RouteInv.modify
  intro n
  rfl

theorem RouteInv.setRm (v : UInt8) : RouteInv (NesMario.setRm v) := by
  apply RouteInv.modify
  intro n
  rfl

theorem RouteInv.getTa : RouteInv NesMario.getTa := by
  apply RouteInv.bind RouteInv.get
  intro n
  exact RouteInv.pure n.ta

theorem RouteInv.rd (a : UInt16) : RouteInv (NesMario.rd a) := by
  intro n hn
  exact ⟨by simp [hn], by simp⟩

theorem RouteInv.fetch : RouteInv NesMario.fetch := by
  unfold NesMario.fetch
  refine RouteInv.bind (RouteInv.modifyGet (f := fun n => (n.pc, { n with pc := n.pc + 1 })) ?_) ?_
  · intro n
    rfl
  · intro pc
    exact RouteInv.rd pc

theorem RouteInv.rdM (a : UInt16) : RouteInv (NesMario.rdM a) := by
  unfold NesMario.rdM
  apply RouteInv.bind (RouteInv.rd a)
  intro v
  exact RouteInv.setRm v

theorem RouteInv.rdM_getTa : RouteInv (do let a ← NesMario.getTa; NesMario.rdM a) := by
  apply RouteInv.bind RouteInv.getTa
  intro a
  exact RouteInv.rdM a

theorem RouteInv.push (v : UInt8) : RouteInv (NesMario.push v) := by
  intro n hn
  exact ⟨by simp [hn], by apply push_machineRouteKey; exact hn⟩

theorem RouteInv.fault (msg : String) : RouteInv (NesMario.fault msg) := by
  apply RouteInv.modify
  intro n
  rfl

theorem RouteInv.modP (f : UInt8 → UInt8) : RouteInv (NesMario.modP f) := by
  apply RouteInv.modify
  intro n
  rfl

theorem RouteInv.ite {α : Type} {c : Prop} [Decidable c] {a b : M α}
    (ha : RouteInv a) (hb : RouteInv b) : RouteInv (if c then a else b) := by
  split <;> assumption

theorem RouteInv.mAbw : RouteInv NesMario.mAbw := by
  unfold NesMario.mAbw
  apply RouteInv.bind RouteInv.fetch
  intro lo
  apply RouteInv.bind RouteInv.fetch
  intro hi
  exact RouteInv.setTa _

theorem RouteInv.mAbsIdx (i : UInt8) (fix : Bool) : RouteInv (NesMario.mAbsIdx i fix) := by
  unfold NesMario.mAbsIdx
  apply RouteInv.bind RouteInv.fetch
  intro lo
  apply RouteInv.bind RouteInv.fetch
  intro hi
  apply RouteInv.bind (RouteInv.rdM _)
  intro u
  apply RouteInv.ite
  · apply RouteInv.bind (RouteInv.setTa _)
    intro u'
    apply RouteInv.ite
    · exact RouteInv.rdM _
    · exact RouteInv.pure ()
  · exact RouteInv.setTa _

theorem RouteInv.mIxw : RouteInv NesMario.mIxw := by
  unfold NesMario.mIxw
  apply RouteInv.bind RouteInv.fetch
  intro p
  apply RouteInv.bind (RouteInv.rdM _)
  intro u
  apply RouteInv.bind RouteInv.get
  intro s
  apply RouteInv.bind (RouteInv.rd _)
  intro lo
  apply RouteInv.bind (RouteInv.rd _)
  intro hi
  exact RouteInv.setTa _

theorem RouteInv.mIy (fix : Bool) : RouteInv (NesMario.mIy fix) := by
  unfold NesMario.mIy
  apply RouteInv.bind RouteInv.fetch
  intro p
  apply RouteInv.bind (RouteInv.rd _)
  intro lo
  apply RouteInv.bind RouteInv.get
  intro s
  apply RouteInv.bind (RouteInv.rd _)
  intro hi
  apply RouteInv.bind (RouteInv.rdM _)
  intro u
  apply RouteInv.ite
  · apply RouteInv.bind (RouteInv.setTa _)
    intro u'
    apply RouteInv.ite
    · exact RouteInv.rdM _
    · exact RouteInv.pure ()
  · exact RouteInv.setTa _

theorem RouteInv.mZi (i : UInt8) : RouteInv (NesMario.mZi i) := by
  unfold NesMario.mZi
  apply RouteInv.bind RouteInv.fetch
  intro z
  apply RouteInv.bind (RouteInv.rdM _)
  intro u
  exact RouteInv.setTa _

set_option maxHeartbeats 2000000 in
theorem RouteInv.addr (mode : Mode) : RouteInv (NesMario.addr mode) := by
  unfold NesMario.addr
  split
  · apply RouteInv.bind RouteInv.get
    intro s
    exact RouteInv.rdM _
  · apply RouteInv.bind RouteInv.get
    intro s
    exact RouteInv.rdM _
  · apply RouteInv.bind RouteInv.fetch
    intro v
    exact RouteInv.setRm v
  · exact RouteInv.mAbw
  · apply RouteInv.bind RouteInv.mAbw
    intro u
    exact RouteInv.rdM_getTa
  · apply RouteInv.bind RouteInv.get
    intro s
    change RouteInv (NesMario.mAbsIdx s.x true)
    exact RouteInv.mAbsIdx s.x true
  · apply RouteInv.bind RouteInv.get
    intro s
    change RouteInv (NesMario.mAbsIdx s.x false)
    exact RouteInv.mAbsIdx s.x false
  · apply RouteInv.bind RouteInv.get
    intro s
    apply RouteInv.bind (RouteInv.mAbsIdx s.x false)
    intro u
    exact RouteInv.rdM_getTa
  · apply RouteInv.bind RouteInv.get
    intro s
    change RouteInv (NesMario.mAbsIdx s.y true)
    exact RouteInv.mAbsIdx s.y true
  · apply RouteInv.bind RouteInv.get
    intro s
    change RouteInv (NesMario.mAbsIdx s.y false)
    exact RouteInv.mAbsIdx s.y false
  · apply RouteInv.bind RouteInv.get
    intro s
    apply RouteInv.bind (RouteInv.mAbsIdx s.y false)
    intro u
    exact RouteInv.rdM_getTa
  · exact RouteInv.mIxw
  · apply RouteInv.bind RouteInv.mIxw
    intro u
    exact RouteInv.rdM_getTa
  · exact RouteInv.mIy true
  · exact RouteInv.mIy false
  · apply RouteInv.bind (RouteInv.mIy false)
    intro u
    exact RouteInv.rdM_getTa
  · apply RouteInv.bind RouteInv.fetch
    intro z
    exact RouteInv.setTa _
  · apply RouteInv.bind RouteInv.fetch
    intro z
    apply RouteInv.bind (RouteInv.setTa _)
    intro u
    exact RouteInv.rdM_getTa
  · apply RouteInv.bind RouteInv.get
    intro s
    change RouteInv (NesMario.mZi s.x)
    exact RouteInv.mZi s.x
  · apply RouteInv.bind RouteInv.get
    intro s
    apply RouteInv.bind (RouteInv.mZi s.x)
    intro u
    exact RouteInv.rdM_getTa
  · apply RouteInv.bind RouteInv.get
    intro s
    change RouteInv (NesMario.mZi s.y)
    exact RouteInv.mZi s.y
  · apply RouteInv.bind RouteInv.get
    intro s
    apply RouteInv.bind (RouteInv.mZi s.y)
    intro u
    exact RouteInv.rdM_getTa
  · apply RouteInv.bind RouteInv.fetch
    intro o
    exact RouteInv.setTa _
  · apply RouteInv.bind RouteInv.fetch
    intro lo
    apply RouteInv.bind RouteInv.fetch
    intro hi
    apply RouteInv.bind (RouteInv.rd _)
    intro l
    apply RouteInv.bind (RouteInv.rd _)
    intro h
    exact RouteInv.setTa _

set_option maxHeartbeats 2000000 in
/-- The complete NMI/IRQ interrupt sequence preserves route state. -/
theorem interrupt_routeInv : RouteInv NesMario.interrupt := by
  have htail : ∀ nmi : Bool, RouteInv (do
      modify fun n => { n with nmiShould := false }
      let s ← get
      push (s.p ||| Flag.U)
      modP (· ||| Flag.I)
      let lo ← rd (if nmi = true then 0xfffa else 0xfffe)
      let hi ← rd ((if nmi = true then 0xfffa else 0xfffe) + 1)
      modify fun n => { n with pc := lo.toUInt16 ||| hi.toUInt16 <<< 8 }) := by
    intro nmi
    apply RouteInv.bind (RouteInv.modify (by intro n; rfl))
    intro u0
    apply RouteInv.bind RouteInv.get
    intro s4
    apply RouteInv.bind (RouteInv.push _)
    intro u1
    apply RouteInv.bind (RouteInv.modP _)
    intro u2
    apply RouteInv.bind (RouteInv.rd _)
    intro lo
    apply RouteInv.bind (RouteInv.rd _)
    intro hi
    apply RouteInv.modify
    intro n
    rfl
  unfold NesMario.interrupt
  apply RouteInv.bind RouteInv.get
  intro s0
  apply RouteInv.bind (RouteInv.rd _)
  intro u0
  apply RouteInv.bind RouteInv.get
  intro s1
  apply RouteInv.bind (RouteInv.rd _)
  intro u1
  apply RouteInv.bind RouteInv.get
  intro s2
  apply RouteInv.bind (RouteInv.push _)
  intro u2
  apply RouteInv.bind (RouteInv.push _)
  intro u3
  apply RouteInv.bind RouteInv.get
  intro s3
  apply RouteInv.ite
  · exact htail s3.nmiShould
  · apply RouteInv.bind (RouteInv.fault _)
    intro u4
    exact htail s3.nmiShould

theorem interrupt_machineRouteKey (n : Nes) (hsize : n.ram.size = 0x800) :
    machineRouteKey ((NesMario.interrupt).run n).2 = machineRouteKey n :=
  (interrupt_routeInv n hsize).2

/-- The tail of `cpuTick`: optional NMI service after an instruction body. -/
def withNmi (m : M Unit) : M Unit := do
  m
  if (← get).nmiDelay then NesMario.interrupt

theorem withNmi_machineRouteKey (m : M Unit) (n : Nes)
    (hsize : (m.run n).2.ram.size = 0x800) :
    machineRouteKey ((withNmi m).run n).2 = machineRouteKey (m.run n).2 := by
  unfold withNmi
  simp only [StateT.run_bind, StateT.run_get]
  change machineRouteKey
    ((if (m.run n).2.nmiDelay = true then NesMario.interrupt else pure ()).run (m.run n).2).2 = _
  by_cases hd : (m.run n).2.nmiDelay = true
  · simp only [hd, ↓reduceIte]
    exact interrupt_machineRouteKey _ hsize
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- Transport a route relation through a route-preserving prefix computation. -/
theorem routeStepOrReset_bind_left {α : Type} {m : M α} {f : α → M Unit}
    (hm : RouteInv m)
    (hf : ∀ a n, n.ram.size = 0x800 → (machineRouteKey n).Valid →
      RouteStepOrReset (machineRouteKey n) (machineRouteKey ((f a).run n).2)) :
    ∀ n, n.ram.size = 0x800 → (machineRouteKey n).Valid →
      RouteStepOrReset (machineRouteKey n) (machineRouteKey ((m >>= f).run n).2) := by
  intro n hn hv
  have hm' := hm n hn
  have hv' : (machineRouteKey (m.run n).2).Valid := by
    rw [hm'.2]
    exact hv
  have hf' := hf (m.run n).1 (m.run n).2 hm'.1 hv'
  change RouteStepOrReset (machineRouteKey n)
    (machineRouteKey ((f (m.run n).1).run (m.run n).2).2)
  simpa only [hm'.2] using hf'

/-- Bind only the actual value and state returned by the prefix computation. -/
theorem routeStepOrReset_bind_at {α : Type} {m : M α} {f : α → M Unit} {n : Nes}
    (hm : RouteInv m)
    (hf : (m.run n).2.ram.size = 0x800 → (machineRouteKey (m.run n).2).Valid →
      RouteStepOrReset (machineRouteKey (m.run n).2)
        (machineRouteKey ((f (m.run n).1).run (m.run n).2).2))
    (hn : n.ram.size = 0x800) (hv : (machineRouteKey n).Valid) :
    RouteStepOrReset (machineRouteKey n) (machineRouteKey ((m >>= f).run n).2) := by
  have hm' := hm n hn
  have hv' : (machineRouteKey (m.run n).2).Valid := by
    rw [hm'.2]
    exact hv
  have hf' := hf hm'.1 hv'
  change RouteStepOrReset (machineRouteKey n)
    (machineRouteKey ((f (m.run n).1).run (m.run n).2).2)
  simpa only [hm'.2] using hf'

theorem withNmi_routeStepOrReset {m : M Unit} {n : Nes} {before : RouteKey}
    (hsize : (m.run n).2.ram.size = 0x800)
    (h : RouteStepOrReset before (machineRouteKey (m.run n).2)) :
    RouteStepOrReset before (machineRouteKey ((withNmi m).run n).2) := by
  rw [withNmi_machineRouteKey m n hsize]
  exact h

/-- The game-specific obligation for one decoded instruction body. -/
def ExecRouteLaw (mn : Mn) : Prop :=
  ∀ n : Nes, n.ram.size = 0x800 → (machineRouteKey n).Valid →
    ((NesMario.exec mn).run n).2.ram.size = 0x800 ∧
    RouteStepOrReset (machineRouteKey n) (machineRouteKey ((NesMario.exec mn).run n).2)

/-- Exact STA body writes its effective address, with no hidden route guard. -/
theorem exec_sta_world_ram (n : Nes) (hta : n.ta = 0x075f) :
    ((NesMario.exec .STA).run n).2.ram = n.ram.set! 0x075f n.a := by
  unfold NesMario.exec
  simp only [StateT.run_get, StateT.run_bind, StateT.run_pure]
  change (rawWrite n n.ta n.a).ram = _
  rw [rawWrite_ram]
  simp [hta]

set_option maxRecDepth 100000 in
/-- The universal all-opcode route law is impossible even on valid zeroed RAM. -/
theorem not_execRouteLaw_STA : ¬ ExecRouteLaw .STA := by
  intro h
  let n : Nes := { (default : Nes) with
    ram := NesMario.zeros 0x800, ta := 0x075f, a := 8 }
  have hn : n.ram.size = 0x800 := by rfl
  have hvalid : (machineRouteKey n).Valid := by
    change 0 < 8 ∧ 0 < 4 ∧ 0 < worldSize 0
    decide
  have hr := h n hn hvalid
  have hout : machineRouteKey ((NesMario.exec .STA).run n).2 = ⟨8, 0, 0⟩ := by
    unfold machineRouteKey ramRouteKey
    rw [exec_sta_world_ram n rfl]
    simp only [RouteKey.mk.injEq]
    change Smb.r8 ((NesMario.zeros 0x800).set! 0x75f 8) 0x75f = 8 ∧
      Smb.r8 ((NesMario.zeros 0x800).set! 0x75f 8) 0x75c = 0 ∧
      Smb.r8 ((NesMario.zeros 0x800).set! 0x75f 8) 0x760 = 0
    have hi : 0x75f < (NesMario.zeros 0x800).size := by decide
    rw [r8_set_eq _ _ _ hi]
    rw [r8_set_ne _ 0x75f 0x75c 8 hi (by decide) (by decide)]
    rw [r8_set_ne _ 0x75f 0x760 8 hi (by decide) (by decide)]
    decide
  have hv : (machineRouteKey ((NesMario.exec .STA).run n).2).Valid :=
    routeStepOrReset_valid hvalid hr.2
  rw [hout] at hv
  have hbad : ¬ (⟨8, 0, 0⟩ : RouteKey).Valid := by
    change ¬ (8 < 8 ∧ 0 < 4 ∧ 0 < worldSize 8)
    decide
  exact hbad hv

/-- Program-level facts needed to make a decoded instruction route-safe.  `rel n opc`
tracks the actual opcode through fetch and addressing; it replaces the impossible
assertion that every opcode is safe at every valid-RAM state. -/
structure RouteDecodeDomain where
  state : Nes → Prop
  rel : Nes → UInt8 → Prop
  pcRom : ∀ n : Nes, state n → n.ram.size = 0x800 → (machineRouteKey n).Valid → n.pc ≥ 0x8000
  initial : ∀ n : Nes, state n → n.ram.size = 0x800 → (machineRouteKey n).Valid →
    rel n (rawRead n n.pc).2
  fetch : ∀ (n : Nes) (opc : UInt8), state n → rel n opc → n.ram.size = 0x800 →
    (machineRouteKey n).Valid → rel (NesMario.fetch.run n).2 opc
  addr : ∀ (md : Mode) (n : Nes) (opc : UInt8), rel n opc → n.ram.size = 0x800 →
    (machineRouteKey n).Valid → rel ((NesMario.addr md).run n).2 opc
  body : ∀ (n : Nes) (opc : UInt8), rel n opc → n.ram.size = 0x800 →
    (machineRouteKey n).Valid →
    ((NesMario.exec opTable[opc.toNat]!.fst).run n).2.ram.size = 0x800 ∧
    RouteStepOrReset (machineRouteKey n)
      (machineRouteKey ((NesMario.exec opTable[opc.toNat]!.fst).run n).2)

/-- Exact decode states reachable from a hard-boot frame state.  The frame constructor
records the opcode at the old PC; fetch and addressing retain that opcode explicitly. -/
inductive DecodeReachable (rom : ByteArray) : Nes → UInt8 → Prop where
  | frame (n : Nes) : BootReachable rom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid → DecodeReachable rom n (rawRead n n.pc).2
  | fetch {n : Nes} {opc : UInt8} : DecodeReachable rom n opc →
      DecodeReachable rom (NesMario.fetch.run n).2 opc
  | addr {md : Mode} {n : Nes} {opc : UInt8} : DecodeReachable rom n opc →
      DecodeReachable rom ((NesMario.addr md).run n).2 opc

/-- The fixed hard-boot entry has an exact decoded opcode, with no arbitrary-state premise. -/
theorem smb_boot_decodeReachable :
    DecodeReachable smbRom smbBootState (rawRead smbBootState smbBootState.pc).2 :=
  DecodeReachable.frame smbBootState smb_bootReachable smb_boot_ram_size
    smb_boot_routeKey_valid

/-- A concrete post-boot decode domain.  Only ROM-PC reachability and instruction-body
safety remain as game-specific premises; fetch/addressing tracking is by construction. -/
def decodeDomain (rom : ByteArray)
    (hpc : ∀ n : Nes, BootReachable rom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid → n.pc ≥ 0x8000)
    (hbody : ∀ (n : Nes) (opc : UInt8), DecodeReachable rom n opc →
      n.ram.size = 0x800 → (machineRouteKey n).Valid →
      ((NesMario.exec opTable[opc.toNat]!.fst).run n).2.ram.size = 0x800 ∧
      RouteStepOrReset (machineRouteKey n)
        (machineRouteKey ((NesMario.exec opTable[opc.toNat]!.fst).run n).2)) :
    RouteDecodeDomain where
  state := BootReachable rom
  rel := DecodeReachable rom
  pcRom := hpc
  initial n hns hn hv := DecodeReachable.frame n hns hn hv
  fetch n opc _ hrel _ _ := DecodeReachable.fetch hrel
  addr md n opc hrel _ _ := DecodeReachable.addr hrel
  body := hbody

set_option maxRecDepth 1000000 in
/-- Fetch, addressing, and NMI transport a decode-domain body law through `cpuTick`. -/
theorem cpuTick_routeStepOrReset (D : RouteDecodeDomain) :
    ∀ n : Nes, D.state n → n.ram.size = 0x800 → (machineRouteKey n).Valid →
      RouteStepOrReset (machineRouteKey n) (machineRouteKey ((NesMario.cpuTick).run n).2) := by
  intro n hns hn hv
  unfold NesMario.cpuTick
  simp only [StateT.run_get, StateT.run_bind, StateT.run_pure]
  change RouteStepOrReset (machineRouteKey n)
    (machineRouteKey ((if n.frozen then (pure () : StateM Nes Unit)
      else (do
        let opc ← NesMario.fetch
        let (mn, md) := opTable[opc.toNat]!
        NesMario.addr md
        NesMario.exec mn
        if (← get).nmiDelay then NesMario.interrupt)).run n).2)
  by_cases hf : n.frozen = true
  · rw [hf]
    exact Or.inl (Or.inl rfl)
  · have hf' : n.frozen = false := by
      cases h : n.frozen with
      | false => rfl
      | true => exact (hf h).elim
    rw [hf']
    change RouteStepOrReset (machineRouteKey n)
      (machineRouteKey ((do
        let opc ← NesMario.fetch
        let (mn, md) := opTable[opc.toNat]!
        NesMario.addr md
        withNmi (NesMario.exec mn)).run n).2)
    have hpc := D.pcRom n hns hn hv
    refine routeStepOrReset_bind_at RouteInv.fetch ?_ hn hv
    intro hn1 hv1
    have hrel0 : D.rel n (NesMario.fetch.run n).1 := by
      have hi := D.initial n hns hn hv
      rw [← fetch_run_rom_value n hpc] at hi
      exact hi
    have hrel1 := D.fetch n (NesMario.fetch.run n).1 hns hrel0 hn hv
    dsimp only
    refine routeStepOrReset_bind_at (RouteInv.addr _) ?_ hn1 hv1
    intro hn2 hv2
    have hrel2 := D.addr opTable[(NesMario.fetch.run n).1.toNat]!.snd
      (NesMario.fetch.run n).2 (NesMario.fetch.run n).1 hrel1 hn1 hv1
    have he := D.body
      ((NesMario.addr opTable[(NesMario.fetch.run n).1.toNat]!.snd).run
        (NesMario.fetch.run n).2).2
      (NesMario.fetch.run n).1 hrel2 hn2 hv2
    change RouteStepOrReset
      (machineRouteKey ((NesMario.addr opTable[(NesMario.fetch.run n).1.toNat]!.snd).run
        (NesMario.fetch.run n).2).2)
      (machineRouteKey ((withNmi
        (NesMario.exec opTable[(NesMario.fetch.run n).1.toNat]!.fst)).run
          ((NesMario.addr opTable[(NesMario.fetch.run n).1.toNat]!.snd).run
            (NesMario.fetch.run n).2).2).2)
    simpa only [withNmi] using withNmi_routeStepOrReset he.1 he.2

/-- The post-boot specialization leaves exactly the ROM-PC and decoded-body obligations. -/
theorem boot_cpuTick_routeStepOrReset (rom : ByteArray)
    (hpc : ∀ n : Nes, BootReachable rom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid → n.pc ≥ 0x8000)
    (hbody : ∀ (n : Nes) (opc : UInt8), DecodeReachable rom n opc →
      n.ram.size = 0x800 → (machineRouteKey n).Valid →
      ((NesMario.exec opTable[opc.toNat]!.fst).run n).2.ram.size = 0x800 ∧
      RouteStepOrReset (machineRouteKey n)
        (machineRouteKey ((NesMario.exec opTable[opc.toNat]!.fst).run n).2)) :
    ∀ n : Nes, BootReachable rom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid →
      RouteStepOrReset (machineRouteKey n) (machineRouteKey ((NesMario.cpuTick).run n).2) :=
  cpuTick_routeStepOrReset (decodeDomain rom hpc hbody)

/-- Exact `INC LevelNumber`, including a possible NMI immediately after the instruction. -/
theorem exec_inc_level_withNmi (n : Nes) (hsize : n.ram.size = 0x800)
    (hta : n.ta = 0x75c) (hrm : n.rm = UInt8.ofNat (Smb.levelNumber n.ram)) :
    machineRouteKey ((withNmi (NesMario.exec .INC)).run n).2 =
      ramRouteKey (n.ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber n.ram + 1))) := by
  have hout : ((NesMario.exec .INC).run n).2.ram.size = 0x800 := by
    rw [exec_inc_ram n hsize]
    split <;> simp [ByteArray.size_set!, hsize]
  rw [withNmi_machineRouteKey _ _ hout]
  change ramRouteKey ((NesMario.exec .INC).run n).2.ram = _
  rw [exec_inc_level_ram n hsize hta hrm]

end NesMario.Bounds
