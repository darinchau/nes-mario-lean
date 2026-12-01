import NesMario.Proofs.StepCongPpu

/-!
# CPU/bus congruence for the frame abstraction

The PPU proofs use `Junky`, which preserves the values of the ignored fields.  That relation is
intentionally stronger than what the CPU needs: `apuTick` increments `Nes.cyc`.  This file uses
`CongF`/`CongG` (and the state-monad version `CongM`) instead.  Thus every result below is about
observable state after `Nes.clean`, not about preserving junk itself.
-/
namespace NesMario

/-- A state-monad computation does not observe the fields erased by `Nes.clean`. -/
def CongM {α : Type} (f : M α) : Prop :=
  ∀ n : Nes,
    (f.run n).1 = (f.run (Nes.clean n)).1 ∧
    Nes.clean (f.run n).2 = Nes.clean (f.run (Nes.clean n)).2

 theorem CongM.pure {α : Type} (a : α) : CongM (pure a : M α) := by
  intro n
  exact ⟨rfl, rfl⟩

 theorem CongM.bind {α β : Type} {f : M α} {g : α → M β}
    (hf : CongM f) (hg : ∀ a, CongM (g a)) : CongM (f >>= g) := by
  intro n
  have h := hf n
  have h' := hg (f.run n).1 (f.run n).2
  have h'' := hg (f.run n).1 (f.run (Nes.clean n)).2
  have hrun : (g (f.run n).1).run (Nes.clean (f.run n).2) =
      (g (f.run n).1).run (Nes.clean (f.run (Nes.clean n)).2) := by
    rw [h.2]
  change
    ((g (f.run n).1).run (f.run n).2).1 =
      ((g (f.run (Nes.clean n)).1).run (f.run (Nes.clean n)).2).1 ∧
    Nes.clean (((g (f.run n).1).run (f.run n).2).2) =
      Nes.clean (((g (f.run (Nes.clean n)).1).run (f.run (Nes.clean n)).2).2)
  rw [← h.1]
  constructor
  · calc
      ((g (f.run n).1).run (f.run n).2).1 =
          ((g (f.run n).1).run (Nes.clean (f.run n).2)).1 := h'.1
      _ = ((g (f.run n).1).run (Nes.clean (f.run (Nes.clean n)).2)).1 :=
        congrArg Prod.fst hrun
      _ = ((g (f.run n).1).run (f.run (Nes.clean n)).2).1 := h''.1.symm
  · calc
      Nes.clean (((g (f.run n).1).run (f.run n).2).2) =
          Nes.clean (((g (f.run n).1).run (Nes.clean (f.run n).2)).2) := h'.2
      _ = Nes.clean (((g (f.run n).1).run (Nes.clean (f.run (Nes.clean n)).2)).2) :=
        congrArg (fun r => Nes.clean r.2) hrun
      _ = Nes.clean (((g (f.run n).1).run (f.run (Nes.clean n)).2).2) := h''.2.symm

 theorem CongM.modify {f : Nes → Nes} (hf : CongF f) : CongM (modify f) := by
  intro n
  exact ⟨rfl, hf n⟩

 theorem CongM.modifyGet {α : Type} {f : Nes → α × Nes}
    (hf : ∀ n, (f n).1 = (f (Nes.clean n)).1 ∧
      Nes.clean (f n).2 = Nes.clean (f (Nes.clean n)).2) : CongM (modifyGet f) := by
  intro n
  exact hf n

 theorem CongM.getProj {α : Type} (f : Nes → α)
    (hf : ∀ n, f (Nes.clean n) = f n) : CongM (get >>= fun n => Pure.pure (f n)) := by
  intro n
  change f n = f (Nes.clean n) ∧ Nes.clean n = Nes.clean (Nes.clean n)
  exact ⟨(hf n).symm, (Nes.clean_idem n).symm⟩

 theorem CongF.ofJunky {f : Nes → Nes} (hf : Junky f) : CongF f := by
  intro n
  have h : f (Nes.clean n) = Nes.clean (f n) := by
    simpa only [Nes.setJunk_zero] using hf n 0 none
  have h' := congrArg Nes.clean h
  rw [Nes.clean_idem] at h'
  exact h'.symm

 theorem CongG.ofJunky {α : Type} {f : Nes → Nes × α} (hf : JunkyG f) : CongG f := by
  intro n
  have h : f (Nes.clean n) = (Nes.clean (f n).1, (f n).2) := by
    simpa only [Nes.setJunk_zero] using hf n 0 none
  have hv := congrArg Prod.snd h
  have hs := congrArg (fun p : Nes × α => Nes.clean p.1) h
  rw [Nes.clean_idem] at hs
  exact ⟨hv.symm, hs.symm⟩

 theorem poll_cong : CongF poll := by
  intro n
  rfl

 theorem apuTick_cong : CongF apuTick := by
  intro n
  rfl

 theorem CongF.id : CongF (fun n => n) := by
  intro n
  rfl

 theorem tick_cong : CongF Ppu.tick := CongF.ofJunky tick_j

 theorem ppu3pre_cong : CongF ppu3pre := by
  exact CongF.comp tick_cong (CongF.comp tick_cong CongF.id)

set_option maxHeartbeats 200000 in
 theorem vwrite_j (a : UInt16) (v : UInt8) : Junky (fun n => Ppu.vwrite n a v) := by
  junky Ppu.vwrite
  all_goals (repeat' split)
  all_goals simp_all [Nes.setJunk]

 theorem vwrite_cong (a : UInt16) (v : UInt8) : CongF (fun n => Ppu.vwrite n a v) :=
  CongF.ofJunky (vwrite_j a v)

/-- The two cells used by PPU register 7 writes.  Naming them keeps the proof compositional. -/
def regWrite7First (n : Nes) (val : UInt8) : Nes :=
  if (n.v &&& 0x3FFF) >= 0x3F00 || Ppu.idle n then Ppu.vwrite n n.v val
  else Ppu.vwrite n n.v (n.v &&& 0xFF).toUInt8

def regWrite7Second (n : Nes) : Nes :=
  if Ppu.idle n then { n with v := (n.v + Ppu.inc n) &&& 0x7FFF } else Ppu.incY (Ppu.incX n)

def regWrite7Body (n : Nes) (val : UInt8) : Nes :=
  regWrite7Second (regWrite7First n val)

set_option maxHeartbeats 200000 in
 theorem regWrite7Body_j (val : UInt8) : Junky (fun n => regWrite7Body n val) := by
  have hv1 : Junky (fun n : Nes => Ppu.vwrite n n.v val) :=
    Junky.pre (p := fun n : Nes => n.v) (by intros; rfl) (fun a => vwrite_j a val)
  have hv2 : Junky (fun n : Nes => Ppu.vwrite n n.v (n.v &&& 0xFF).toUInt8) :=
    Junky.pre (p := fun n : Nes => (n.v, (n.v &&& 0xFF).toUInt8)) (by intros; rfl)
      (fun p => vwrite_j p.1 p.2)
  have hfirst : Junky (fun n : Nes =>
      if (n.v &&& 0x3FFF) >= 0x3F00 || Ppu.idle n then Ppu.vwrite n n.v val
      else Ppu.vwrite n n.v (n.v &&& 0xFF).toUInt8) := by
    apply Junky.ite (c := fun n : Nes => (n.v &&& 0x3FFF) >= 0x3F00 || Ppu.idle n)
    · intros; rfl
    · exact hv1
    · exact hv2
  have hsecond : Junky (fun n : Nes =>
      if Ppu.idle n then { n with v := (n.v + Ppu.inc n) &&& 0x7FFF }
      else Ppu.incY (Ppu.incX n)) := by
    apply Junky.ite (c := Ppu.idle)
    · intros; rfl
    · intro n c d; rfl
    · exact incY_j.comp incX_j
  change Junky (fun n : Nes => regWrite7Second (regWrite7First n val))
  exact hsecond.comp hfirst

 theorem nmiLine_aux (b v l : Bool) :
    (!b && (if v = true then true else l)) = (!b && (v || l)) := by
  cases b <;> cases v <;> cases l <;> rfl

set_option maxHeartbeats 200000 in
 theorem regWrite_j (r : UInt16) (v : UInt8) : Junky (fun n => Ppu.regWrite n r v) := by
  have hinit : Junky (fun n : Nes =>
      { n with dc0 := 30, dc1 := 30, dc2 := 30, decay := v }) := by
    intro n c d
    rfl
  have h7 : Junky (fun n : Nes => regWrite7Body
      ({ n with dc0 := 30, dc1 := 30, dc2 := 30, decay := v }) v) :=
    (regWrite7Body_j v).comp hinit
  intro n c d
  unfold Ppu.regWrite
  split
  case h_1 =>
    simp_all [Nes.setJunk]
    exact nmiLine_aux (decide (v &&& 128 = 0)) n.vblank n.nmiLine
  case h_7 => exact h7 n c d
  all_goals simp_all [Nes.setJunk]
  all_goals (repeat' split)
  all_goals (try simp_all [Ppu.idle])
  all_goals try rfl

 theorem regWrite_cong (r : UInt16) (v : UInt8) : CongF (fun n => Ppu.regWrite n r v) :=
  CongF.ofJunky (regWrite_j r v)

def regRead7First (n : Nes) : Nes :=
  if (n.v &&& 0x3FFF) >= 0x3F00 then
    { n with decay := (n.decay &&& 0xC0) ||| (Ppu.vread n n.v &&& 0x3F), dc0 := 30, dc2 := 30,
             buf := Ppu.vread n (n.v - 0x1000) }
  else { n with decay := n.buf, buf := Ppu.vread n n.v, dc0 := 30, dc1 := 30, dc2 := 30 }

def regRead7State (n : Nes) : Nes :=
  { regWrite7Second (regRead7First n) with rdDelay := 6 }

set_option maxHeartbeats 200000 in
 theorem regRead7State_j : Junky regRead7State := by
  have hfirst : Junky regRead7First := by
    apply Junky.iteP (p := fun n : Nes => (n.v &&& 0x3FFF) >= 0x3F00)
    · intros; rfl
    · intro n c d; rfl
    · intro n c d; rfl
  have hsecond : Junky (fun n : Nes => regWrite7Second n) := by
    apply Junky.ite (c := Ppu.idle)
    · intros; rfl
    · intro n c d; rfl
    · exact incY_j.comp incX_j
  have hlast : Junky (fun n : Nes => { n with rdDelay := 6 }) := by
    intro n c d; rfl
  exact hlast.comp (hsecond.comp hfirst)

 theorem regRead7State_jg : JunkyG (fun n => (regRead7State n, (regRead7State n).decay)) := by
  intro n c d
  change (regRead7State (n.setJunk c d), (regRead7State (n.setJunk c d)).decay) =
    ((regRead7State n).setJunk c d, (regRead7State n).decay)
  rw [regRead7State_j n c d]
  rfl

set_option maxHeartbeats 200000 in
 theorem regRead_j (r : UInt16) : JunkyG (fun n => Ppu.regRead n r) := by
  intro n c d
  unfold Ppu.regRead
  split
  case h_3 =>
    dsimp only
    split
    · simp_all [Nes.setJunk]
    · rename_i h
      change ¬ (n.rdDelay != 0) = true at h
      simp only [h]
      calc
        _ = (regRead7State (n.setJunk c d), (regRead7State (n.setJunk c d)).decay) := by rfl
        _ = _ := regRead7State_jg n c d
  all_goals simp_all [Nes.setJunk]
  all_goals try rfl

 theorem regRead_cong (r : UInt16) : CongG (fun n => Ppu.regRead n r) :=
  CongG.ofJunky (regRead_j r)

 theorem CongM.getBind {α : Type} {f : Nes → M α}
    (hf : ∀ n, CongM (f n)) (hfc : ∀ n, f (Nes.clean n) = f n) :
    CongM (get >>= f) := by
  intro n
  change ((f n).run n).1 = ((f (Nes.clean n)).run (Nes.clean n)).1 ∧
    Nes.clean ((f n).run n).2 = Nes.clean ((f (Nes.clean n)).run (Nes.clean n)).2
  rw [hfc n]
  simpa only [CongM] using hf n n

 theorem readCpu_cong (a : UInt16) : CongG (fun n => readCpu n a) := by
  intro n
  unfold readCpu
  split
  · constructor <;> rfl
  split
  · exact regRead_cong (a &&& 7) n
  all_goals (repeat' split)
  all_goals constructor <;> rfl

 theorem writeCpu_cong (a : UInt16) (v : UInt8) : CongF (fun n => writeCpu n a v) := by
  have hinit : CongF (fun n : Nes => { n with openBus := v }) := by
    intro n
    rfl
  have hppu : CongF (fun n : Nes => Ppu.regWrite ({ n with openBus := v }) (a &&& 7) v) :=
    (regWrite_cong (a &&& 7) v).comp hinit
  intro n
  unfold writeCpu
  split
  · rfl
  split
  · exact hppu n
  all_goals (repeat' split)
  all_goals rfl

 theorem CongG.compValue {α : Type} {f : Nes → Nes × α} {g g' : α → Nes → Nes}
    (hf : CongG f) (hg : ∀ a, CongF (g a)) (hg' : ∀ a, CongF (g' a))
    (hgg' : ∀ a n, Nes.clean (g a n) = Nes.clean (g' a n)) :
    CongG (fun n => (g (f n).2 (f n).1, (f n).2)) := by
  intro n
  have h := hf n
  constructor
  · exact h.1
  · calc
      Nes.clean (g (f n).2 (f n).1) =
          Nes.clean (g (f n).2 (Nes.clean (f n).1)) := hg _ _
      _ = Nes.clean (g (f (Nes.clean n)).2 (Nes.clean (f n).1)) := by rw [h.1]
      _ = Nes.clean (g' (f (Nes.clean n)).2 (Nes.clean (f n).1)) := hgg' _ _
      _ = Nes.clean (g' (f (Nes.clean n)).2 (Nes.clean (f (Nes.clean n)).1)) := by rw [h.2]
      _ = Nes.clean (g' (f (Nes.clean n)).2 (f (Nes.clean n)).1) := by
        simpa only [Nes.clean_idem] using (hg' (f (Nes.clean n)).2 (f (Nes.clean n)).1).symm
      _ = Nes.clean (g (f (Nes.clean n)).2 (f (Nes.clean n)).1) := (hgg' _ _).symm

 theorem CongF.compValue {α : Type} {f : Nes → Nes × α} {g g' : α → Nes → Nes}
    {k : Nes → Nes} (hf : CongG f) (hg : ∀ a, CongF (g a))
    (hg' : ∀ a, CongF (g' a)) (hgg' : ∀ a n, Nes.clean (g a n) = Nes.clean (g' a n))
    (hk : CongF k) :
    CongF (fun n => k (g (f n).2 (f n).1)) := by
  have hstate : CongF (fun n => g (f n).2 (f n).1) := by
    intro n
    exact (CongG.compValue hf hg hg' hgg' n).2
  exact hk.comp hstate

 theorem CongG.comp {α : Type} {f : Nes → Nes × α} {g : Nes → Nes}
    (hf : CongG f) (hg : CongF g) : CongG (f ∘ g) := by
  intro n
  have h0 := hf (g n)
  have h1 := hf (g (Nes.clean n))
  have hc := hg n
  show (f (g n)).2 = (f (g (Nes.clean n))).2 ∧
    Nes.clean (f (g n)).1 = Nes.clean (f (g (Nes.clean n))).1
  constructor
  · calc
      (f (g n)).2 = (f (Nes.clean (g n))).2 := h0.1
      _ = (f (Nes.clean (g (Nes.clean n)))).2 := by rw [hc]
      _ = (f (g (Nes.clean n))).2 := h1.1.symm
  · calc
      Nes.clean (f (g n)).1 = Nes.clean (f (Nes.clean (g n))).1 := h0.2
      _ = Nes.clean (f (Nes.clean (g (Nes.clean n)))).1 := by rw [hc]
      _ = Nes.clean (f (g (Nes.clean n))).1 := h1.2.symm

 theorem rawRead_pre_cong (a : UInt16) : CongG (fun n => readCpu (ppu3pre (apuTick n)) a) := by
  have hpre : CongF (fun n => ppu3pre (apuTick n)) := ppu3pre_cong.comp apuTick_cong
  exact (readCpu_cong a).comp hpre

 theorem rawRead_cong (a : UInt16) : CongG (fun n => rawRead n a) := by
  have hpost : CongF (fun n => poll (Ppu.tick n)) := poll_cong.comp tick_cong
  have hg : ∀ v : UInt8, CongF (fun n => poll (Ppu.tick { n with openBus := v })) := by
    intro v
    exact hpost.comp (fun n => rfl)
  simpa only [rawRead] using
    CongG.compValue (rawRead_pre_cong a) hg hg (fun _ _ => rfl)

 theorem rawWrite_cong (a : UInt16) (v : UInt8) : CongF (fun n => rawWrite n a v) := by
  have hpre : CongF (fun n => ppu3pre (apuTick n)) := ppu3pre_cong.comp apuTick_cong
  have hw := (writeCpu_cong a v).comp hpre
  have hpost : CongF (fun n => poll (Ppu.tick n)) := poll_cong.comp tick_cong
  exact hpost.comp hw

 theorem rawDummy_cong : CongF rawDummy := by
  have hpre : CongF (fun n => ppu3pre (apuTick n)) := ppu3pre_cong.comp apuTick_cong
  have hpost : CongF (fun n => poll (Ppu.tick n)) := poll_cong.comp tick_cong
  exact hpost.comp hpre

 theorem dmaLoop_cong (base : UInt16) (i : Nat) : ∀ fuel : Nat, CongF (dmaLoop base i fuel) := by
  intro fuel
  induction fuel generalizing i with
  | zero => intro n; rfl
  | succ fuel ih =>
    simpa only [dmaLoop] using
      (CongF.compValue (rawRead_cong (base + i.toUInt16))
        (fun v => rawWrite_cong 0x2004 v) (fun v => rawWrite_cong 0x2004 v)
        (fun _ _ => rfl) (ih (i + 1)))

private def dmaPre0 (n : Nes) : Nes := { n with dmaPending := false }
private def dmaPre1 (n : Nes) : Nes := if !n.apuLatch then rawDummy n else n
private def dmaPre (n : Nes) : Nes := rawDummy (dmaPre1 (dmaPre0 n))

private theorem dmaPre0_cong : CongF dmaPre0 := by
  intro n
  rfl

private theorem dmaPre1_cong : CongF dmaPre1 := by
  intro n
  unfold dmaPre1
  by_cases h : (!n.apuLatch) = true
  · simpa only [h, ite_true] using rawDummy_cong n
  · simp only [h, Bool.false_eq_true, ite_false]

private theorem dmaPre_cong : CongF dmaPre := by
  have h : CongF (rawDummy ∘ dmaPre1 ∘ dmaPre0) :=
    CongF.comp rawDummy_cong (CongF.comp dmaPre1_cong dmaPre0_cong)
  unfold dmaPre
  simpa only [Function.comp_def] using h

private theorem dmaLoop_after {f : Nes → Nes} (hf : CongF f)
    (hbase : ∀ n, (f n).dmaPage = (f (Nes.clean n)).dmaPage) :
    CongF (fun n => dmaLoop ((f n).dmaPage.toUInt16 <<< 8) 0 256 (f n)) := by
  intro n
  calc
    Nes.clean (dmaLoop ((f n).dmaPage.toUInt16 <<< 8) 0 256 (f n)) =
        Nes.clean (dmaLoop ((f n).dmaPage.toUInt16 <<< 8) 0 256 (Nes.clean (f n))) :=
      dmaLoop_cong ((f n).dmaPage.toUInt16 <<< 8) 0 256 (f n)
    _ = Nes.clean (dmaLoop ((f n).dmaPage.toUInt16 <<< 8) 0 256
        (Nes.clean (f (Nes.clean n)))) := by rw [hf n]
    _ = Nes.clean (dmaLoop ((f n).dmaPage.toUInt16 <<< 8) 0 256 (f (Nes.clean n))) :=
      (dmaLoop_cong ((f n).dmaPage.toUInt16 <<< 8) 0 256 (f (Nes.clean n))).symm
    _ = Nes.clean (dmaLoop ((f (Nes.clean n)).dmaPage.toUInt16 <<< 8) 0 256
        (f (Nes.clean n))) := by rw [hbase n]

 theorem dma_cong : CongF dma := by
  have hbase : ∀ n, (dmaPre n).dmaPage = (dmaPre (Nes.clean n)).dmaPage := by
    intro n
    have h := congrArg (fun m : Nes => m.dmaPage) (dmaPre_cong n)
    simpa only [Nes.clean_dmaPage] using h
  unfold dma
  exact dmaLoop_after dmaPre_cong hbase

/-! ## State-monad primitives and instruction helpers -/

/-- A field read, with the same definitional reduction as `(← get).field` in a `do` block. -/
def getField (f : Nes → α) : M α := get >>= fun n => pure (f n)

theorem getField_cong {α : Type} (f : Nes → α)
    (hf : ∀ n, f (Nes.clean n) = f n) : CongM (getField f) := by
  exact CongM.getProj f hf

theorem CongM.getBindField {α β : Type} (f : Nes → α) (g : α → M β)
    (hf : ∀ n, f (Nes.clean n) = f n) (hg : ∀ a, CongM (g a)) :
    CongM (get >>= fun n => g (f n)) := by
  change CongM (getField f >>= g)
  exact CongM.bind (getField_cong f hf) hg

private theorem dmaGuard_cong : CongF (fun n => if n.dmaPending then dma n else n) := by
  intro n
  by_cases h : n.dmaPending = true
  · simpa only [h, ite_true] using dma_cong n
  · simp only [h, Bool.false_eq_true, ite_false]

theorem busRead_cong (a : UInt16) : CongG (fun n => busRead n a) := by
  have h := (rawRead_cong a).comp dmaGuard_cong
  simpa only [busRead, Function.comp_def] using h

theorem dummyRead_cong : CongF dummyRead := by
  have h := rawDummy_cong.comp dmaGuard_cong
  unfold dummyRead
  simpa only [Function.comp_def] using h

theorem rd_cong (a : UInt16) : CongM (rd a) := by
  intro n
  exact busRead_cong a n

theorem wr_cong (a : UInt16) (v : UInt8) : CongM (wr a v) := by
  exact CongM.modify (rawWrite_cong a v)

theorem fault_cong (msg : String) : CongM (fault msg) := by
  apply CongM.modify
  intro n
  rfl

theorem setTa_cong (a : UInt16) : CongM (setTa a) := by
  apply CongM.modify
  intro n
  rfl

theorem setRm_cong (v : UInt8) : CongM (setRm v) := by
  apply CongM.modify
  intro n
  rfl

theorem fetch_cong : CongM fetch := by
  unfold fetch
  apply CongM.bind
  · apply CongM.modifyGet
    intro n
    exact ⟨rfl, rfl⟩
  · intro pc
    exact rd_cong pc

theorem rdM_cong (a : UInt16) : CongM (rdM a) := by
  unfold rdM
  apply CongM.bind
  · exact rd_cong a
  · intro v
    exact setRm_cong v

theorem getTa_cong : CongM getTa := by
  exact getField_cong (fun n => n.ta) (fun n => rfl)

theorem getPc_cong : CongM (getField (fun n => n.pc)) :=
  getField_cong (fun n => n.pc) (fun n => rfl)

theorem getRm_cong : CongM (getField (fun n => n.rm)) :=
  getField_cong (fun n => n.rm) (fun n => rfl)

theorem getA_cong : CongM (getField (fun n => n.a)) :=
  getField_cong (fun n => n.a) (fun n => rfl)

theorem getX_cong : CongM (getField (fun n => n.x)) :=
  getField_cong (fun n => n.x) (fun n => rfl)

theorem getY_cong : CongM (getField (fun n => n.y)) :=
  getField_cong (fun n => n.y) (fun n => rfl)

theorem getS_cong : CongM (getField (fun n => n.s)) :=
  getField_cong (fun n => n.s) (fun n => rfl)

theorem getP_cong : CongM (getField (fun n => n.p)) :=
  getField_cong (fun n => n.p) (fun n => rfl)

theorem modP_cong (f : UInt8 → UInt8) : CongM (modP f) := by
  apply CongM.modify
  intro n
  rfl

theorem flag_cong (f : UInt8) : CongM (flag f) := by
  exact getField_cong (fun n => n.p &&& f != 0) (fun n => rfl)

theorem setA_cong (v : UInt8) : CongM (setA v) := by
  apply CongM.modify
  intro n
  rfl

theorem setX_cong (v : UInt8) : CongM (setX v) := by
  apply CongM.modify
  intro n
  rfl

theorem setY_cong (v : UInt8) : CongM (setY v) := by
  apply CongM.modify
  intro n
  rfl

theorem push_cong (v : UInt8) : CongM (push v) := by
  unfold push
  apply CongM.bind
  · apply CongM.modifyGet
    intro n
    exact ⟨rfl, rfl⟩
  · intro s
    exact wr_cong (0x100 ||| s.toUInt16) v

theorem pullS_cong : CongM pullS := by
  apply CongM.modifyGet
  intro n
  exact ⟨rfl, rfl⟩

theorem mAbw_cong : CongM mAbw := by
  unfold mAbw
  apply CongM.bind
  · exact fetch_cong
  · intro lo
    apply CongM.bind
    · exact fetch_cong
    · intro hi
      exact setTa_cong _

theorem mAbsIdx_cong (i : UInt8) (fix : Bool) : CongM (mAbsIdx i fix) := by
  unfold mAbsIdx
  apply CongM.bind
  · exact fetch_cong
  · intro lo
    apply CongM.bind
    · exact fetch_cong
    · intro hi
      apply CongM.bind
      · exact rdM_cong _
      · intro _
        split
        · apply CongM.bind
          · exact setTa_cong _
          · intro _
            split
            · exact rdM_cong _
            · exact CongM.pure ()
        · exact setTa_cong _

theorem mIxw_cong : CongM mIxw := by
  unfold mIxw
  apply CongM.bind
  · exact fetch_cong
  · intro p
    apply CongM.bind
    · exact rdM_cong _
    · intro _
      change CongM (do
        let x ← getField (fun n => n.x)
        let p := p + x
        let lo ← rd p.toUInt16
        let hi ← rd (p + 1).toUInt16
        setTa (lo.toUInt16 ||| (hi.toUInt16 <<< 8)))
      apply CongM.bind
      · exact getX_cong
      · intro x
        apply CongM.bind
        · exact rd_cong _
        · intro lo
          apply CongM.bind
          · exact rd_cong _
          · intro hi
            exact setTa_cong _

theorem mIy_cong (fix : Bool) : CongM (mIy fix) := by
  unfold mIy
  apply CongM.bind
  · exact fetch_cong
  · intro p
    apply CongM.bind
    · exact rd_cong _
    · intro lo
      change CongM (do
        let y ← getField (fun n => n.y)
        let tr : UInt16 := lo.toUInt16 + y.toUInt16
        let hi ← rd (p + 1).toUInt16
        let ta : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
        rdM ta
        if tr &&& 0xFF00 != 0 then
          setTa (ta + 0x100)
          if fix then rdM (ta + 0x100)
        else setTa ta)
      apply CongM.bind
      · exact getY_cong
      · intro y
        apply CongM.bind
        · exact rd_cong _
        · intro hi
          apply CongM.bind
          · exact rdM_cong _
          · intro _
            split
            · apply CongM.bind
              · exact setTa_cong _
              · intro _
                split
                · exact rdM_cong _
                · exact CongM.pure ()
            · exact setTa_cong _

theorem mZi_cong (i : UInt8) : CongM (mZi i) := by
  unfold mZi
  apply CongM.bind
  · exact fetch_cong
  · intro z
    apply CongM.bind
    · exact rdM_cong _
    · intro _
      exact setTa_cong _

theorem addr_cong (m : Mode) : CongM (addr m) := by
  cases m <;> simp only [addr]
  · apply CongM.bind
    · exact mAbw_cong
    · intro _
      apply CongM.bind
      · exact getTa_cong
      · intro ta
        exact rdM_cong ta
  · exact mAbw_cong
  · apply CongM.getBindField (fun n => n.pc)
    · intro n
      rfl
    · intro pc
      exact rdM_cong pc
  · apply CongM.getBindField (fun n => n.x) (fun x => do
      mAbsIdx x false
      let ta ← getTa
      rdM ta)
    · intro n
      rfl
    · intro x
      apply CongM.bind
      · exact mAbsIdx_cong x false
      · intro _
        apply CongM.bind
        · exact getTa_cong
        · intro ta
          exact rdM_cong ta
  · apply CongM.getBindField (fun n => n.x) (fun x => mAbsIdx x true)
    · intro n
      rfl
    · intro x
      exact mAbsIdx_cong x true
  · apply CongM.getBindField (fun n => n.x) (fun x => mAbsIdx x false)
    · intro n
      rfl
    · intro x
      exact mAbsIdx_cong x false
  · apply CongM.getBindField (fun n => n.y) (fun y => do
      mAbsIdx y false
      let ta ← getTa
      rdM ta)
    · intro n
      rfl
    · intro y
      apply CongM.bind
      · exact mAbsIdx_cong y false
      · intro _
        apply CongM.bind
        · exact getTa_cong
        · intro ta
          exact rdM_cong ta
  · apply CongM.getBindField (fun n => n.y) (fun y => mAbsIdx y true)
    · intro n
      rfl
    · intro y
      exact mAbsIdx_cong y true
  · apply CongM.getBindField (fun n => n.y) (fun y => mAbsIdx y false)
    · intro n
      rfl
    · intro y
      exact mAbsIdx_cong y false
  · apply CongM.bind
    · exact fetch_cong
    · intro v
      exact setRm_cong v
  · apply CongM.getBindField (fun n => n.pc)
    · intro n
      rfl
    · intro pc
      exact rdM_cong pc
  · apply CongM.bind
    · exact fetch_cong
    · intro lo
      apply CongM.bind
      · exact fetch_cong
      · intro hi
        apply CongM.bind
        · exact rd_cong _
        · intro l
          apply CongM.bind
          · exact rd_cong _
          · intro h
            exact setTa_cong _
  · apply CongM.bind
    · exact mIxw_cong
    · intro _
      apply CongM.bind
      · exact getTa_cong
      · intro ta
        exact rdM_cong ta
  · exact mIxw_cong
  · apply CongM.bind
    · exact mIy_cong false
    · intro _
      apply CongM.bind
      · exact getTa_cong
      · intro ta
        exact rdM_cong ta
  · exact mIy_cong true
  · exact mIy_cong false
  · apply CongM.bind
    · exact fetch_cong
    · intro o
      exact setTa_cong _
  · apply CongM.bind
    · exact fetch_cong
    · intro v
      apply CongM.bind
      · exact setTa_cong _
      · intro _
        apply CongM.bind
        · exact getTa_cong
        · intro ta
          exact rdM_cong ta
  · apply CongM.bind
    · exact fetch_cong
    · intro v
      exact setTa_cong _
  · apply CongM.getBindField (fun n => n.x) (fun x => do
      mZi x
      let ta ← getTa
      rdM ta)
    · intro n
      rfl
    · intro x
      apply CongM.bind
      · exact mZi_cong x
      · intro _
        apply CongM.bind
        · exact getTa_cong
        · intro ta
          exact rdM_cong ta
  · apply CongM.getBindField (fun n => n.x)
    · intro n
      rfl
    · intro x
      exact mZi_cong x
  · apply CongM.getBindField (fun n => n.y) (fun y => do
      mZi y
      let ta ← getTa
      rdM ta)
    · intro n
      rfl
    · intro y
      apply CongM.bind
      · exact mZi_cong y
      · intro _
        apply CongM.bind
        · exact getTa_cong
        · intro ta
          exact rdM_cong ta
  · apply CongM.getBindField (fun n => n.y)
    · intro n
      rfl
    · intro y
      exact mZi_cong y

end NesMario
