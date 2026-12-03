import NesMario.Bounds.RouteSegment
import NesMario.Bounds.RouteCpu
import NesMario.Proofs.RamSize

/-!
# Multi-tick route frames

One `Nes.step` contains many CPU ticks.  The original `MachineRouteWalkLaw` deliberately
uses one graph edge per frame; this module adds the more general transitive relation needed
when a frame contains several route changes.  No concrete SMB invariant is asserted here.
-/
namespace NesMario.Bounds

open NesMario

set_option maxRecDepth 1000000

/-- Zero or more route-preserving or route-graph steps, including reset-destination steps. -/
inductive RouteStepOrResetStar : RouteKey → RouteKey → Prop where
  | refl (a : RouteKey) : RouteStepOrResetStar a a
  | step {a b c : RouteKey} : RouteStepOrReset a b →
      RouteStepOrResetStar b c → RouteStepOrResetStar a c

namespace RouteStepOrResetStar

theorem trans {a b c : RouteKey} (hab : RouteStepOrResetStar a b)
    (hbc : RouteStepOrResetStar b c) : RouteStepOrResetStar a c := by
  induction hab with
  | refl => exact hbc
  | step hab hbc ih => exact .step hab (ih hbc)

theorem valid {a b : RouteKey} (h : RouteStepOrResetStar a b)
    (ha : a.Valid) : b.Valid := by
  induction h with
  | refl => exact ha
  | step hab hbc ih => exact ih (routeStepOrReset_valid ha hab)

end RouteStepOrResetStar

/-- A frame law which permits any finite number of route changes during the frame. -/
def MachineRouteFrameLaw (entry : Nes) : Prop :=
  ∀ (pads : List UInt8) (pad : UInt8),
    RouteStepOrResetStar (machineRouteKey (Endgame.run NesMario.step entry pads))
      (machineRouteKey (NesMario.step pad (Endgame.run NesMario.step entry pads)))

theorem machineRouteValid_of_frameLaw (entry : Nes)
    (h0 : (machineRouteKey entry).Valid)
    (hwalk : MachineRouteFrameLaw entry) : MachineRouteValid entry := by
  intro pads
  induction pads generalizing entry with
  | nil =>
    intro key hk
    have hk' : key = machineRouteKey entry := by
      simpa [machineKeyTrace, machineRams, machineRouteKey] using hk
    simpa [hk'] using h0
  | cons pad pads ih =>
    intro key hk
    have hstep : RouteStepOrResetStar (machineRouteKey entry)
        (machineRouteKey (NesMario.step pad entry)) := hwalk [] pad
    have hnext : (machineRouteKey (NesMario.step pad entry)).Valid :=
      RouteStepOrResetStar.valid hstep h0
    have hlawnext : MachineRouteFrameLaw (NesMario.step pad entry) := by
      intro qs pad'
      exact hwalk (pad :: qs) pad'
    simp only [machineKeyTrace, machineRams, List.map_cons, List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact h0
    · exact ih (NesMario.step pad entry) hnext hlawnext key hk

/-- An additional semantic restriction needed by the original one-edge-per-frame API. -/
def MachineRouteAtomic (entry : Nes) : Prop :=
  ∀ (pads : List UInt8) (pad : UInt8),
    RouteStepOrResetStar (machineRouteKey (Endgame.run NesMario.step entry pads))
      (machineRouteKey (NesMario.step pad (Endgame.run NesMario.step entry pads))) →
    RouteStepOrReset (machineRouteKey (Endgame.run NesMario.step entry pads))
      (machineRouteKey (NesMario.step pad (Endgame.run NesMario.step entry pads)))

theorem machineRouteWalkLaw_of_frameLaw (entry : Nes)
    (hframe : MachineRouteFrameLaw entry) (hatomic : MachineRouteAtomic entry) :
    MachineRouteWalkLaw entry := by
  intro pads pad
  exact hatomic pads pad (hframe pads pad)

theorem routeWalk_machineKeyTrace_of_frameLaw (entry : Nes) (pads : List UInt8)
    (hframe : MachineRouteFrameLaw entry) (hatomic : MachineRouteAtomic entry) :
    routeWalk (machineKeyTrace entry pads) :=
  routeWalk_machineKeyTrace entry pads (machineRouteWalkLaw_of_frameLaw entry hframe hatomic)

/-- A closed invariant for all intermediate states of a frame loop.  The extra constructors
are deliberately explicit: a frame can clear its latch or set a fault without a CPU tick. -/
structure TickRouteInvariant where
  inv : Nes → Prop
  boot : inv smbBootState
  pad : ∀ n p, inv n → inv { n with pad1 := p }
  frame : ∀ n, inv n → inv { n with frameReady := false }
  fault : ∀ n, inv n → inv (n.setFault "step: out of fuel")
  tick : ∀ n, inv n → inv ((NesMario.cpuTick.run n).2)
  tickRoute : ∀ n, inv n →
    RouteStepOrReset (machineRouteKey n)
      (machineRouteKey ((NesMario.cpuTick.run n).2))

namespace TickRouteInvariant

theorem stepAux_inv (I : TickRouteInvariant) (pad : UInt8) (fuel : Nat) (n : Nes)
    (hn : I.inv n) : I.inv (NesMario.stepAux pad fuel n) := by
  induction fuel generalizing n with
  | zero => exact I.fault n hn
  | succ fuel ih =>
    rw [NesMario.stepAux_succ]
    split
    · exact I.frame n hn
    · simp only
      split
      · exact I.tick n hn
      · exact ih _ (I.tick n hn)

theorem step_inv (I : TickRouteInvariant) (pad : UInt8) (n : Nes)
    (hn : I.inv n) : I.inv (NesMario.step pad n) := by
  unfold NesMario.step
  exact I.stepAux_inv pad 200000 _ (I.pad n pad hn)

theorem stepAux_star (I : TickRouteInvariant) (pad : UInt8) (fuel : Nat) (n : Nes)
    (hn : I.inv n) :
    RouteStepOrResetStar (machineRouteKey n)
      (machineRouteKey (NesMario.stepAux pad fuel n)) := by
  induction fuel generalizing n with
  | zero =>
    rw [NesMario.stepAux_zero]
    exact .refl _
  | succ fuel ih =>
    rw [NesMario.stepAux_succ]
    split
    · exact .refl _
    · simp only
      split
      · exact .step (I.tickRoute n hn) (.refl _)
      · exact .step (I.tickRoute n hn) (ih _ (I.tick n hn))

theorem step_star (I : TickRouteInvariant) (pad : UInt8) (n : Nes)
    (hn : I.inv n) :
    RouteStepOrResetStar (machineRouteKey n)
      (machineRouteKey (NesMario.step pad n)) := by
  unfold NesMario.step
  exact I.stepAux_star pad 200000 _ (I.pad n pad hn)

end TickRouteInvariant

/-- A closed post-boot relation containing both frame endpoints and intermediate CPU states. -/
inductive TickReachable (rom : ByteArray) : Nes → Prop where
  | boot : TickReachable rom smbBootState
  | step {n : Nes} (p : UInt8) : TickReachable rom n →
      TickReachable rom (NesMario.step p n)
  | tick {n : Nes} : TickReachable rom n →
      TickReachable rom ((NesMario.cpuTick.run n).2)
  | pad {n : Nes} (p : UInt8) : TickReachable rom n →
      TickReachable rom { n with pad1 := p }
  | frame {n : Nes} : TickReachable rom n →
      TickReachable rom { n with frameReady := false }
  | fault {n : Nes} : TickReachable rom n →
      TickReachable rom (n.setFault "step: out of fuel")

/-- Decode tracking over the closed tick relation. -/
inductive TickDecodeReachable (rom : ByteArray) : Nes → UInt8 → Prop where
  | frame (n : Nes) : TickReachable rom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid → TickDecodeReachable rom n (rawRead n n.pc).2
  | fetch {n : Nes} {opc : UInt8} : TickDecodeReachable rom n opc →
      TickDecodeReachable rom (NesMario.fetch.run n).2 opc
  | addr {md : Mode} {n : Nes} {opc : UInt8} : TickDecodeReachable rom n opc →
      TickDecodeReachable rom ((NesMario.addr md).run n).2 opc

/-- The closed post-boot domain, with only the game-specific PC and body fields left open. -/
def tickDecodeDomain (rom : ByteArray)
    (hpc : ∀ n : Nes, TickReachable rom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid → n.pc ≥ 0x8000)
    (hbody : ∀ (n : Nes) (opc : UInt8), TickDecodeReachable rom n opc →
      n.ram.size = 0x800 → (machineRouteKey n).Valid →
      ((NesMario.exec opTable[opc.toNat]!.fst).run n).2.ram.size = 0x800 ∧
      RouteStepOrReset (machineRouteKey n)
        (machineRouteKey ((NesMario.exec opTable[opc.toNat]!.fst).run n).2)) :
    RouteDecodeDomain where
  state := TickReachable rom
  rel := TickDecodeReachable rom
  pcRom := hpc
  initial n hns hn hv := TickDecodeReachable.frame n hns hn hv
  fetch n opc _ hrel _ _ := TickDecodeReachable.fetch hrel
  addr md n opc hrel _ _ := TickDecodeReachable.addr hrel
  body := hbody

theorem tick_cpuTick_routeStepOrReset (rom : ByteArray)
    (hpc : ∀ n : Nes, TickReachable rom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid → n.pc ≥ 0x8000)
    (hbody : ∀ (n : Nes) (opc : UInt8), TickDecodeReachable rom n opc →
      n.ram.size = 0x800 → (machineRouteKey n).Valid →
      ((NesMario.exec opTable[opc.toNat]!.fst).run n).2.ram.size = 0x800 ∧
      RouteStepOrReset (machineRouteKey n)
        (machineRouteKey ((NesMario.exec opTable[opc.toNat]!.fst).run n).2))
    (n : Nes) (hn : TickReachable rom n) (hsize : n.ram.size = 0x800)
    (hvalid : (machineRouteKey n).Valid) :
    RouteStepOrReset (machineRouteKey n)
      (machineRouteKey ((NesMario.cpuTick.run n).2)) :=
  cpuTick_routeStepOrReset (tickDecodeDomain rom hpc hbody) n hn hsize hvalid

/-- Build the closed frame invariant from the two remaining game-specific obligations. -/
def tickRouteInvariant (rom : ByteArray)
    (hpc : ∀ n : Nes, TickReachable rom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid → n.pc ≥ 0x8000)
    (hbody : ∀ (n : Nes) (opc : UInt8), TickDecodeReachable rom n opc →
      n.ram.size = 0x800 → (machineRouteKey n).Valid →
      ((NesMario.exec opTable[opc.toNat]!.fst).run n).2.ram.size = 0x800 ∧
      RouteStepOrReset (machineRouteKey n)
        (machineRouteKey ((NesMario.exec opTable[opc.toNat]!.fst).run n).2)) :
    TickRouteInvariant where
  inv n := TickReachable rom n ∧ n.ram.size = 0x800 ∧ (machineRouteKey n).Valid
  boot := ⟨TickReachable.boot, smb_boot_ram_size, smb_boot_routeKey_valid⟩
  pad n p hn := ⟨TickReachable.pad p hn.1, hn.2.1, hn.2.2⟩
  frame n hn := ⟨TickReachable.frame hn.1, hn.2.1, hn.2.2⟩
  fault n hn := ⟨TickReachable.fault hn.1, hn.2.1, hn.2.2⟩
  tick n hn := by
    have hr := tick_cpuTick_routeStepOrReset rom hpc hbody n hn.1 hn.2.1 hn.2.2
    exact ⟨TickReachable.tick hn.1, (cpuTick_ramSize n).trans hn.2.1,
      routeStepOrReset_valid hn.2.2 hr⟩
  tickRoute n hn := tick_cpuTick_routeStepOrReset rom hpc hbody n hn.1 hn.2.1 hn.2.2

theorem TickRouteInvariant.run_inv (I : TickRouteInvariant) (entry : Nes)
    (pads : List UInt8) (hn : I.inv entry) :
    I.inv (Endgame.run NesMario.step entry pads) := by
  induction pads generalizing entry with
  | nil => exact hn
  | cons p ps ih => exact ih _ (I.step_inv p entry hn)

theorem boot_machineRouteFrameLaw (rom : ByteArray)
    (hpc : ∀ n : Nes, TickReachable rom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid → n.pc ≥ 0x8000)
    (hbody : ∀ (n : Nes) (opc : UInt8), TickDecodeReachable rom n opc →
      n.ram.size = 0x800 → (machineRouteKey n).Valid →
      ((NesMario.exec opTable[opc.toNat]!.fst).run n).2.ram.size = 0x800 ∧
      RouteStepOrReset (machineRouteKey n)
        (machineRouteKey ((NesMario.exec opTable[opc.toNat]!.fst).run n).2)) :
    MachineRouteFrameLaw smbBootState := by
  let I := tickRouteInvariant rom hpc hbody
  have hrun : ∀ pads : List UInt8,
      I.inv (Endgame.run NesMario.step smbBootState pads) := by
    intro pads
    exact I.run_inv smbBootState pads I.boot
  intro pads p
  exact I.step_star p _ (hrun pads)

theorem boot_machineRouteValid_of_tickDomain (rom : ByteArray)
    (hpc : ∀ n : Nes, TickReachable rom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid → n.pc ≥ 0x8000)
    (hbody : ∀ (n : Nes) (opc : UInt8), TickDecodeReachable rom n opc →
      n.ram.size = 0x800 → (machineRouteKey n).Valid →
      ((NesMario.exec opTable[opc.toNat]!.fst).run n).2.ram.size = 0x800 ∧
      RouteStepOrReset (machineRouteKey n)
        (machineRouteKey ((NesMario.exec opTable[opc.toNat]!.fst).run n).2)) :
    MachineRouteValid smbBootState :=
  machineRouteValid_of_frameLaw smbBootState smb_boot_routeKey_valid
    (boot_machineRouteFrameLaw rom hpc hbody)

/-- With an explicit one-event-per-frame premise, the same closed domain feeds the existing
`MachineRouteWalkLaw` and therefore the path-duration interface. -/
theorem boot_machineRouteWalkLaw_of_tickDomain
    (hpc : ∀ n : Nes, TickReachable smbRom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid → n.pc ≥ 0x8000)
    (hbody : ∀ (n : Nes) (opc : UInt8), TickDecodeReachable smbRom n opc →
      n.ram.size = 0x800 → (machineRouteKey n).Valid →
      ((NesMario.exec opTable[opc.toNat]!.fst).run n).2.ram.size = 0x800 ∧
      RouteStepOrReset (machineRouteKey n)
        (machineRouteKey ((NesMario.exec opTable[opc.toNat]!.fst).run n).2))
    (hatomic : MachineRouteAtomic smbBootState) :
    MachineRouteWalkLaw smbBootState := by
  exact machineRouteWalkLaw_of_frameLaw smbBootState
    (boot_machineRouteFrameLaw smbRom hpc hbody) hatomic

end NesMario.Bounds
