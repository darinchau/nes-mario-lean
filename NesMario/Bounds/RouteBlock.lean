import NesMario.Bounds.RouteFrame
import NesMario.Proofs.RouteBody
import NesMario.Proofs.RouteRmw

/-!
# Multi-tick route counterexamples and sound frame-level block composition

Single-tick `RouteStepOrReset` (`TickRouteInvariant.tickRoute`) fails on SMB's real
multi-instruction route writers (`NextArea`, `NextWorld`, `HandlePipeEntry`, and 2P
`SwapPlayers`), because intermediate ticks update `$075c`, `$075f`, and `$0760`
separately. This module proves those counterexamples on the exact machine and replaces
single-tick atomicity with `FrameRouteInvariant` and multi-tick block composition on
`stepAux`/`step`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace NesMario.Bounds

open NesMario

/-! ## Part A: Refuting single-tick `RouteStepOrReset` on multi-byte route writes -/

theorem not_routeStepOrReset_of_bool {a b : RouteKey}
    (hne : a ≠ b)
    (hedge : (routeEdges a).any (fun e => e.dest == b) = false)
    (hreset : isReset a b = false) :
    ¬ RouteStepOrReset a b := by
  intro h
  rcases h with (rfl | ⟨e, he, hdest⟩) | hr
  · exact hne rfl
  · have ht : (routeEdges a).any (fun e => e.dest == b) = true :=
      List.any_eq_true.mpr ⟨e, he, by simp [hdest]⟩
    rw [hedge] at ht
    contradiction
  · have ht : isReset a b = true := routeReset_iff.mp hr
    rw [hreset] at ht
    contradiction

/-- Mid-transition of `NextArea` (`$b2fd: INC $075c` before `$b315: INC $0760`) from 1-1
produces valid key `(0, 1, 0)`, which is neither a graph edge nor a reset. -/
theorem nextArea_mid_not_routeStepOrReset :
    (⟨0, 0, 0⟩ : RouteKey).Valid ∧ (⟨0, 1, 0⟩ : RouteKey).Valid ∧
      ¬ RouteStepOrReset ⟨0, 0, 0⟩ ⟨0, 1, 0⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · change 0 < 8 ∧ 0 < 4 ∧ 0 < worldSize 0; decide
  · change 0 < 8 ∧ 1 < 4 ∧ 0 < worldSize 0; decide
  · exact not_routeStepOrReset_of_bool (by decide) (by decide) (by decide)

/-- Exact CPU body witness for `$b2fd: INC $075c` on valid zero RAM:
one tick produces a valid key that violates `RouteStepOrReset`. -/
theorem exec_inc_level_counterexample :
    ∃ n : Nes, n.ram.size = 0x800 ∧ (machineRouteKey n).Valid ∧
      (machineRouteKey ((NesMario.exec .INC).run n).2).Valid ∧
      ¬ RouteStepOrReset (machineRouteKey n)
        (machineRouteKey ((NesMario.exec .INC).run n).2) := by
  let n : Nes := { (default : Nes) with
    ram := NesMario.zeros 0x800, ta := 0x075c, rm := 0 }
  have hram : n.ram.size = 0x800 := rfl
  have hkey0 : machineRouteKey n = ⟨0, 0, 0⟩ := by
    unfold machineRouteKey ramRouteKey Smb.worldNumber Smb.levelNumber Smb.areaNumber Smb.r8
    decide
  have hkey1 : machineRouteKey ((NesMario.exec .INC).run n).2 = ⟨0, 1, 0⟩ := by
    have hrm : n.rm = UInt8.ofNat (Smb.levelNumber n.ram) := by
      unfold Smb.levelNumber Smb.r8
      decide
    have hinc := exec_inc_level_ram n hram rfl hrm
    have hl0 : Smb.levelNumber n.ram = 0 := by
      unfold Smb.levelNumber Smb.r8
      decide
    rw [hl0] at hinc
    unfold machineRouteKey ramRouteKey
    rw [hinc]
    simp only [RouteKey.mk.injEq]
    change Smb.r8 ((NesMario.zeros 0x800).set! 0x75c 1) 0x75f = 0 ∧
      Smb.r8 ((NesMario.zeros 0x800).set! 0x75c 1) 0x75c = 1 ∧
      Smb.r8 ((NesMario.zeros 0x800).set! 0x75c 1) 0x760 = 0
    have hi : 0x75c < (NesMario.zeros 0x800).size := by decide
    rw [r8_set_ne _ 0x75c 0x75f 1 hi (by decide) (by decide),
      r8_set_eq _ _ _ hi,
      r8_set_ne _ 0x75c 0x760 1 hi (by decide) (by decide)]
    decide
  refine ⟨n, hram, ?_, ?_, ?_⟩
  · rw [hkey0]; exact nextArea_mid_not_routeStepOrReset.1
  · rw [hkey1]; exact nextArea_mid_not_routeStepOrReset.2.1
  · rw [hkey0, hkey1]; exact nextArea_mid_not_routeStepOrReset.2.2

/-- Mid-transition of `PlayerEndWorld` (`$846f: STA $0760` with `A = 0` before `$8472`/`$8478`)
from `1-4` `(0, 3, 3)` produces `(0, 3, 0)`, violating `RouteStepOrReset`. -/
theorem nextWorld_mid_not_routeStepOrReset :
    (⟨0, 3, 3⟩ : RouteKey).Valid ∧ (⟨0, 3, 0⟩ : RouteKey).Valid ∧
      ¬ RouteStepOrReset ⟨0, 3, 3⟩ ⟨0, 3, 0⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · change 0 < 8 ∧ 3 < 4 ∧ 3 < worldSize 0; decide
  · change 0 < 8 ∧ 3 < 4 ∧ 0 < worldSize 0; decide
  · exact not_routeStepOrReset_of_bool (by decide) (by decide) (by decide)

/-- Mid-transition of `HandlePipeEntry` warp (`$df26: STY $075f` with `Y = 3` before
`$df3b`/`$df3e`) from `1-2` `(0, 1, 2)` produces `(3, 1, 2)`, violating `RouteStepOrReset`. -/
theorem warp_mid_not_routeStepOrReset :
    (⟨0, 1, 2⟩ : RouteKey).Valid ∧ (⟨3, 1, 2⟩ : RouteKey).Valid ∧
      ¬ RouteStepOrReset ⟨0, 1, 2⟩ ⟨3, 1, 2⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · change 0 < 8 ∧ 1 < 4 ∧ 2 < worldSize 0; decide
  · change 3 < 8 ∧ 1 < 4 ∧ 2 < worldSize 3; decide
  · exact not_routeStepOrReset_of_bool (by decide) (by decide) (by decide)

/-- In 2-player mode, `SwapPlayers` (`$929e: STA $075a,x`) can swap from Luigi at `(0, 0, 0)`
back to Mario at `(3, 1, 1)` in a single frame, which is neither a graph edge nor a `(·, 0, 0)` reset. -/
theorem swapPlayers_2p_not_routeStepOrReset :
    (⟨0, 0, 0⟩ : RouteKey).Valid ∧ (⟨3, 1, 1⟩ : RouteKey).Valid ∧
      ¬ RouteStepOrReset ⟨0, 0, 0⟩ ⟨3, 1, 1⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · change 0 < 8 ∧ 0 < 4 ∧ 0 < worldSize 0; decide
  · change 3 < 8 ∧ 1 < 4 ∧ 1 < worldSize 3; decide
  · exact not_routeStepOrReset_of_bool (by decide) (by decide) (by decide)

/-! ## Part B: Sound frame-level invariant and multi-tick block composition -/

/-- A frame-boundary route invariant: route transitions are only required to settle
by the end of each `Nes.step` frame, permitting multi-instruction atomic updates inside a frame. -/
structure FrameRouteInvariant (entry : Nes) where
  inv : Nes → Prop
  entry_inv : inv entry
  step_inv : ∀ n p, inv n → inv (NesMario.step p n)
  step_route : ∀ n p, inv n →
    RouteStepOrReset (machineRouteKey n) (machineRouteKey (NesMario.step p n))

namespace FrameRouteInvariant

private theorem run_inv_of (inv : Nes → Prop)
    (hstep : ∀ n p, inv n → inv (NesMario.step p n)) :
    ∀ (pads : List UInt8) (n : Nes), inv n →
      inv (Endgame.run NesMario.step n pads)
  | [], _, hn => hn
  | p :: ps, n, hn => run_inv_of inv hstep ps (NesMario.step p n) (hstep n p hn)

theorem run_inv {entry : Nes} (I : FrameRouteInvariant entry) (pads : List UInt8) :
    I.inv (Endgame.run NesMario.step entry pads) :=
  run_inv_of I.inv I.step_inv pads entry I.entry_inv

theorem walkLaw {entry : Nes} (I : FrameRouteInvariant entry) :
    MachineRouteWalkLaw entry := by
  intro pads pad
  exact I.step_route _ pad (I.run_inv pads)

theorem valid {entry : Nes} (I : FrameRouteInvariant entry)
    (h0 : (machineRouteKey entry).Valid) :
    MachineRouteValid entry :=
  machineRouteValid_of_walkLaw entry h0 I.walkLaw

end FrameRouteInvariant

/-- Iterate `cpuTick` `k` times without intermediate frame checks. -/
def tickN : Nat → Nes → Nes
  | 0, n => n
  | k + 1, n => tickN k (NesMario.cpuTick.run n).2

@[simp] theorem tickN_zero (n : Nes) : tickN 0 n = n := rfl

@[simp] theorem tickN_succ (k : Nat) (n : Nes) :
    tickN (k + 1) n = tickN k (NesMario.cpuTick.run n).2 := rfl

theorem tickN_add (k1 k2 : Nat) (n : Nes) :
    tickN (k1 + k2) n = tickN k2 (tickN k1 n) := by
  induction k1 generalizing n with
  | zero => simp [tickN]
  | succ k1 ih =>
    rw [Nat.succ_add, tickN_succ, tickN_succ]
    exact ih (NesMario.cpuTick.run n).2

/-- Split a non-terminating prefix of `k` CPU ticks out of `stepAux`. -/
theorem stepAux_split_tickN (pad : UInt8) (k fuel : Nat) (n : Nes)
    (hrun : ∀ i, i < k →
      (tickN i n).frameReady = false ∧ ((NesMario.cpuTick.run (tickN i n)).2).frozen = false) :
    NesMario.stepAux pad (k + fuel) n = NesMario.stepAux pad fuel (tickN k n) := by
  induction k generalizing n with
  | zero => simp [tickN]
  | succ k ih =>
    have h0 := hrun 0 (Nat.zero_lt_succ k)
    simp only [tickN_zero] at h0
    rw [Nat.succ_add, NesMario.stepAux_succ_of_not_frameReady pad (k + fuel) n h0.1]
    simp only [h0.2, Bool.false_eq_true, ↓reduceIte, tickN_succ]
    exact ih (NesMario.cpuTick.run n).2 (fun i hi => hrun (i + 1) (Nat.succ_lt_succ hi))

/-- Any tick invariant that preserves `machineRouteKey` lifts across the remainder of `stepAux`. -/
theorem stepAux_routeKey_eq (P : Nes → Prop)
    (hpres : ∀ s, P s → P (NesMario.cpuTick.run s).2)
    (hroute : ∀ s, P s → machineRouteKey (NesMario.cpuTick.run s).2 = machineRouteKey s)
    (pad : UInt8) (fuel : Nat) (n : Nes) (hn : P n) :
    machineRouteKey (NesMario.stepAux pad fuel n) = machineRouteKey n := by
  induction fuel generalizing n with
  | zero =>
    rw [NesMario.stepAux_zero]
    rfl
  | succ fuel ih =>
    rw [NesMario.stepAux_succ]
    split
    · rfl
    · simp only
      split
      · exact hroute n hn
      · rw [ih _ (hpres n hn), hroute n hn]

/-- A multi-tick atomic route-write block sandwiched between route-preserving prefix and
suffix segments yields `RouteStepOrReset` over the whole `stepAux` execution. -/
theorem stepAux_block_routeStepOrReset
    (pad : UInt8) (k1 k2 fuel : Nat) (n : Nes)
    (hrun : ∀ i, i < k1 + k2 →
      (tickN i n).frameReady = false ∧ ((NesMario.cpuTick.run (tickN i n)).2).frozen = false)
    (hpre : machineRouteKey (tickN k1 n) = machineRouteKey n)
    (hblock : RouteStepOrReset (machineRouteKey (tickN k1 n))
      (machineRouteKey (tickN k2 (tickN k1 n))))
    (P2 : Nes → Prop) (hp2 : P2 (tickN k2 (tickN k1 n)))
    (hpres2 : ∀ s, P2 s → P2 (NesMario.cpuTick.run s).2)
    (hroute2 : ∀ s, P2 s → machineRouteKey (NesMario.cpuTick.run s).2 = machineRouteKey s) :
    RouteStepOrReset (machineRouteKey n)
      (machineRouteKey (NesMario.stepAux pad (k1 + k2 + fuel) n)) := by
  rw [stepAux_split_tickN pad (k1 + k2) fuel n hrun, tickN_add]
  rw [stepAux_routeKey_eq P2 hpres2 hroute2 pad fuel _ hp2]
  rwa [← hpre]

/-- Frame-level wrapper for `stepAux_block_routeStepOrReset`, matching `FrameRouteInvariant.step_route`. -/
theorem step_block_routeStepOrReset
    (pad : UInt8) (k1 k2 : Nat) (n : Nes) (hlen : k1 + k2 ≤ 200000)
    (hrun : ∀ i, i < k1 + k2 →
      (tickN i { n with pad1 := pad }).frameReady = false ∧
      ((NesMario.cpuTick.run (tickN i { n with pad1 := pad })).2).frozen = false)
    (hpre : machineRouteKey (tickN k1 { n with pad1 := pad }) = machineRouteKey n)
    (hblock : RouteStepOrReset (machineRouteKey (tickN k1 { n with pad1 := pad }))
      (machineRouteKey (tickN k2 (tickN k1 { n with pad1 := pad }))))
    (P2 : Nes → Prop) (hp2 : P2 (tickN k2 (tickN k1 { n with pad1 := pad })))
    (hpres2 : ∀ s, P2 s → P2 (NesMario.cpuTick.run s).2)
    (hroute2 : ∀ s, P2 s → machineRouteKey (NesMario.cpuTick.run s).2 = machineRouteKey s) :
    RouteStepOrReset (machineRouteKey n) (machineRouteKey (NesMario.step pad n)) := by
  unfold NesMario.step
  have hfuel : k1 + k2 + (200000 - (k1 + k2)) = 200000 := Nat.add_sub_cancel' hlen
  rw [← hfuel]
  exact stepAux_block_routeStepOrReset pad k1 k2 (200000 - (k1 + k2)) { n with pad1 := pad }
    hrun hpre hblock P2 hp2 hpres2 hroute2

end NesMario.Bounds

#print axioms NesMario.Bounds.nextArea_mid_not_routeStepOrReset
#print axioms NesMario.Bounds.exec_inc_level_counterexample
#print axioms NesMario.Bounds.nextWorld_mid_not_routeStepOrReset
#print axioms NesMario.Bounds.warp_mid_not_routeStepOrReset
#print axioms NesMario.Bounds.swapPlayers_2p_not_routeStepOrReset
#print axioms NesMario.Bounds.FrameRouteInvariant.walkLaw
#print axioms NesMario.Bounds.step_block_routeStepOrReset
