import NesMario.Bounds.RouteGraph
import NesMario.Proofs.CpuRam

/-!
# Post-boot route domain and validity

The route graph is intended for states reachable from the repository's hard-console
boot recipe, not arbitrary `Nes` records.  This file makes that domain explicit and
proves the boot/RAM and generic induction facts that do not depend on SMB dispatch.

The remaining game-specific obligation is still `MachineRouteStepLaw`: a valid entry
key alone cannot prove that arbitrary controller inputs preserve table-valid RAM.
-/

namespace NesMario.Bounds

open NesMario

/-- Successful iNES parsing returns the structure whose CPU RAM is zero-filled. -/
theorem ofINes_ram {rom : ByteArray} {n : Nes} (h : Nes.ofINes rom = .ok n) :
    n.ram = zeros 0x800 := by
  simp [Nes.ofINes] at h
  split at h <;> split at h <;> split at h <;> cases h <;> rfl

/-- Dummy reads change timing and peripheral state, not CPU RAM. -/
theorem dummies_ram (n : Nes) (k : Nat) : (NesMario.dummies n k).ram = n.ram := by
  have fold : ∀ (l : List Nat) (s : Nes),
      (l.foldl (fun n _ => NesMario.dummyRead n) s).ram = s.ram := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons a l ih => intro s; simpa using ih (NesMario.dummyRead s)
  exact fold (List.range k) n

set_option maxHeartbeats 1000000 in
/-- The hard-console power-on constructor has zero-filled CPU RAM. -/
theorem power_ram {rom : ByteArray} {n : Nes} (h : NesMario.power rom = .ok n) :
    n.ram = zeros 0x800 := by
  have hm := congrArg (fun x : Except String Nes => x.map (fun s => s.ram)) h
  cases hof : Nes.ofINes rom with
  | error e =>
    simp only [NesMario.power, hof, bind, pure, Except.pure, Except.map, Except.bind] at hm
    cases hm
  | ok base =>
    have hb := ofINes_ram hof
    simp only [NesMario.power, hof, bind, pure, Except.pure, Except.map, Except.bind,
      NesMario.Bounds.dummies_ram] at hm
    have heq := Except.ok.inj hm
    exact heq.symm.trans hb

/-- Reset writes APU registers and timing state, but does not write CPU RAM. -/
theorem reset_ram (n : Nes) : (NesMario.reset n).ram = n.ram := by
  simp [NesMario.reset, dummies_ram, rawWrite_ram]

set_option maxRecDepth 100000 in
/-- The route key of a successful power-on state is valid. -/
theorem power_routeKey_valid {rom : ByteArray} {n : Nes} (h : NesMario.power rom = .ok n) :
    (machineRouteKey n).Valid := by
  rw [machineRouteKey, ramRouteKey, power_ram h]
  simp only [RouteKey.Valid]
  constructor
  · decide
  constructor
  · decide
  · decide

/-- Reset preserves the route projection. -/
theorem reset_routeKey (n : Nes) : machineRouteKey (NesMario.reset n) = machineRouteKey n := by
  simp [machineRouteKey, reset_ram]

/-- A valid predecessor and one candidate route step give a valid successor. -/
theorem routeStep_valid {before after : RouteKey}
    (hbefore : before.Valid) (hstep : RouteStep before after) : after.Valid := by
  rcases hstep with rfl | ⟨e, he, hdest⟩
  · exact hbefore
  · rw [← hdest]
    exact routeEdges_closed ((mem_routeKeys_iff_valid before).mpr hbefore) he

/-- A valid entry key and the one-frame law prove validity of every raw frame key. -/
theorem machineRouteValid_of_stepLaw (entry : Nes)
    (h0 : (machineRouteKey entry).Valid) (hlaw : MachineRouteStepLaw entry) :
    MachineRouteValid entry := by
  intro pads
  induction pads generalizing entry with
  | nil =>
    intro key hk
    have hk' : key = machineRouteKey entry := by
      simpa [machineKeyTrace, machineRams, machineRouteKey] using hk
    simpa [hk'] using h0
  | cons pad pads ih =>
    intro key hk
    have hstep : RouteStep (machineRouteKey entry)
        (machineRouteKey (NesMario.step pad entry)) := by
      exact hlaw [] pad
    have hnext : (machineRouteKey (NesMario.step pad entry)).Valid :=
      routeStep_valid h0 hstep
    have hlawnext : MachineRouteStepLaw (NesMario.step pad entry) := by
      intro qs
      exact hlaw (pad :: qs)
    simp only [machineKeyTrace, machineRams, List.map_cons, List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact h0
    · exact ih (NesMario.step pad entry) hnext hlawnext key hk

/-- States reachable after the repository's `boot` constructor, including the boot
state itself and every finite controller-input suffix. -/
def BootReachable (rom : ByteArray) (entry : Nes) : Prop :=
  ∃ base, NesMario.boot rom = .ok base ∧ ∃ pads, entry = Endgame.run NesMario.step base pads

/-- The intended route domain: a post-boot reachable state with valid table indices.
The step law is separate because it is the remaining game-code preservation proof. -/
def RouteEntryOk (rom : ByteArray) (entry : Nes) : Prop :=
  BootReachable rom entry ∧ (machineRouteKey entry).Valid

/-- Under the intended domain, the step law discharges the complete validity invariant. -/
theorem routeEntryOk_machineRouteValid {rom : ByteArray} {entry : Nes}
    (hentry : RouteEntryOk rom entry) (hlaw : MachineRouteStepLaw entry) :
    MachineRouteValid entry :=
  machineRouteValid_of_stepLaw entry hentry.2 hlaw

end NesMario.Bounds
