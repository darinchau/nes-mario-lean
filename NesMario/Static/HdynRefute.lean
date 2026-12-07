import NesMario.Static.CfgStep
import NesMario.Bounds.RouteOnePlayer
import NesMario.Proofs.RouteBody

/-!
# Refutation of the direct-CFG dynamic-transfer obligation `hdyn`

`NesMario.Static.tickReachable_pc_mem_cfgNodes` takes one premise, `hdyn`: every
`TickReachable` state at a `cfgUnresolved` site (`RTS`, `RTI`, `$8E16: jmp ($0006)`)
steps to a `cfgNodes` PC.

The original `cfgNodes` (1,084 nodes, commit `ec3d1bf`) was the closure of the three
hardware vectors under *direct* control flow only, so it contained none of the 173
distinct `JumpEngine` dispatch targets. The Lean CPU model reaches `$8E16` from the boot
state after 45,718 pure `cpuTick`s (no controller input, no frame boundary) and
dispatches to `$8231` (`OperMode` entry 0). `not_hdyn_of_missing` states the refutation
for any node set omitting `$8231`; it was instantiated and kernel-checked against the
1,084-node graph in `ec3d1bf`.

The regenerated `cfgNodes` (10,708 nodes) is seeded with all 247 intended dispatch
entries, and `hdynWitness_succ_mem_cfgNodes` checks that this first dispatch now lands
on a node.

Witnesses are evaluated with `native_decide`; the reachability argument is kernel-checked.

The unrelativized store premise `hstore` of `boot_machineRouteWalkLaw_of_official` is
likewise false: after 25,836 boot ticks, `InitializeMemory` executes
`$90DC: sta ($06),y` with effective address `$0760` (`AreaNumber`). Route bytes are
written legitimately, so store/RMW safety must be stated outside the route-writer
blocks, not over every decoded state.
-/

set_option maxRecDepth 1000000

namespace NesMario.Static

open NesMario NesMario.Bounds

/-- `tickN` stays inside `TickReachable`. -/
theorem tickReachable_tickN (rom : ByteArray) :
    ∀ (k : Nat) (n : Nes), TickReachable rom n → TickReachable rom (tickN k n)
  | 0, _, h => h
  | k + 1, _, h => tickReachable_tickN rom k _ (TickReachable.tick h)

/-- Number of pure CPU ticks from `smbBootState` to the first `JumpEngine` dispatch. -/
def hdynWitnessTicks : Nat := 45718

/-- The boot-reachable state sitting on `$8E16: jmp ($0006)`. -/
def hdynWitness : Nes := tickN hdynWitnessTicks smbBootState

theorem hdynWitness_reachable : TickReachable smbRom hdynWitness :=
  tickReachable_tickN smbRom hdynWitnessTicks smbBootState TickReachable.boot

theorem hdynWitness_pc : hdynWitness.pc = 0x8E16 := by native_decide

theorem hdynWitness_succ_pc : (NesMario.cpuTick.run hdynWitness).2.pc = 0x8231 := by
  native_decide

theorem pc_8e16_mem_cfgUnresolved : (0x8E16 : UInt16) ∈ cfgUnresolved.toList := by
  native_decide

/-- Any node set that omits `$8231` makes the `hdyn` premise false. -/
theorem not_hdyn_of_missing (U N : List UInt16) (hU : (0x8E16 : UInt16) ∈ U)
    (hN : (0x8231 : UInt16) ∉ N) :
    ¬ (∀ n : Nes, TickReachable smbRom n → n.pc ∈ U →
        (NesMario.cpuTick.run n).2.pc ∈ N) := by
  intro h
  have hm := h hdynWitness hdynWitness_reachable (by rw [hdynWitness_pc]; exact hU)
  rw [hdynWitness_succ_pc] at hm
  exact hN hm

/-- Any node set that omits `$8231` is not closed over reachable PCs. -/
theorem not_reachable_pc_mem_of_missing (N : List UInt16) (hN : (0x8231 : UInt16) ∉ N) :
    ¬ (∀ n : Nes, TickReachable smbRom n → n.pc ∈ N) := by
  intro h
  have hm := h _ (TickReachable.tick hdynWitness_reachable)
  rw [hdynWitness_succ_pc] at hm
  exact hN hm

/-- The dispatch-closed `cfgNodes` contains the first dispatch target. -/
theorem hdynWitness_succ_mem_cfgNodes :
    (NesMario.cpuTick.run hdynWitness).2.pc ∈ cfgNodes.toList := by
  rw [hdynWitness_succ_pc]; native_decide

/-! ## Unrelativized `hstore` -/

/-- Boot ticks to the `InitializeMemory` store that clears `AreaNumber` (`$0760`). -/
def hstoreWitnessTicks : Nat := 25836

def hstoreFrame : Nes := tickN hstoreWitnessTicks smbBootState

/-- Generic decode closure: a reachable frame state, fetched and address-decoded.
Stated over a variable state so the kernel never has to evaluate the witness. -/
theorem tickDecodeReachable_of_frame (n : Nes) (h : TickReachable smbRom n)
    (hs : n.ram.size = 0x800) (hv : (machineRouteKey n).Valid) :
    TickDecodeReachable smbRom
      (((NesMario.addr (opTable[(rawRead n n.pc).2.toNat]!).2).run
        (NesMario.fetch.run n).2).2) (rawRead n n.pc).2 :=
  TickDecodeReachable.addr (TickDecodeReachable.fetch (TickDecodeReachable.frame n h hs hv))

theorem hstoreFrame_pc : hstoreFrame.pc = 0x90DC := by native_decide

theorem hstoreOpc_eq : (rawRead hstoreFrame hstoreFrame.pc).2 = 0x91 := by native_decide

theorem hstoreDecoded_ta :
    (((NesMario.addr (opTable[(rawRead hstoreFrame hstoreFrame.pc).2.toNat]!).2).run
      (NesMario.fetch.run hstoreFrame).2).2).ta = 0x0760 := by native_decide

theorem hstoreFrame_size : hstoreFrame.ram.size = 0x800 := by native_decide

theorem hstoreFrame_valid : (machineRouteKey hstoreFrame).Valid := by
  unfold RouteKey.Valid
  native_decide

theorem hstoreFrame_reachable : TickReachable smbRom hstoreFrame :=
  tickReachable_tickN smbRom hstoreWitnessTicks smbBootState TickReachable.boot

theorem hstoreOpc_store :
    RouteStoreMn (opTable[(rawRead hstoreFrame hstoreFrame.pc).2.toNat]!).1 = true := by
  rw [hstoreOpc_eq]; decide

/-- The `hstore` premise of `boot_machineRouteWalkLaw_of_official` is false. -/
theorem not_hstore :
    ¬ (∀ (n : Nes) (opc : UInt8), TickDecodeReachable smbRom n opc →
        RouteStoreMn opTable[opc.toNat]!.fst = true → NonRouteStoreAddr n) := by
  intro h
  have hs := h _ _ (tickDecodeReachable_of_frame hstoreFrame hstoreFrame_reachable
    hstoreFrame_size hstoreFrame_valid) hstoreOpc_store
  apply hs
  rw [hstoreDecoded_ta]
  decide

end NesMario.Static

#print axioms NesMario.Static.not_hdyn_of_missing
#print axioms NesMario.Static.not_reachable_pc_mem_of_missing
#print axioms NesMario.Static.hdynWitness_succ_mem_cfgNodes
#print axioms NesMario.Static.not_hstore
