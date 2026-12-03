import NesMario.Proofs.RouteExec
import NesMario.Proofs.BootSmb

/-!
# The concrete first post-boot CPU tick

This is a base case for the program-reachability induction.  `BootDecode` starts only
at the fixed ROM boot entry, unlike the general `DecodeReachable` relation whose frame
constructor ranges over every reachable frame.  Later frames still need their own
control-flow and route-body proofs.
-/

namespace NesMario.Bounds

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

open NesMario

inductive BootDecode : Nes → UInt8 → Prop where
  | base : BootDecode smbBootState (rawRead smbBootState smbBootState.pc).2
  | fetch {n : Nes} {opc : UInt8} : BootDecode n opc →
      BootDecode (NesMario.fetch.run n).2 opc
  | addr {md : Mode} {n : Nes} {opc : UInt8} : BootDecode n opc →
      BootDecode ((NesMario.addr md).run n).2 opc

theorem bootDecode_opcode {n : Nes} {opc : UInt8} (h : BootDecode n opc) : opc = 0x78 := by
  induction h with
  | base => exact smb_boot_opcode_value
  | fetch _ ih => exact ih
  | addr _ ih => exact ih

def bootOnlyDomain : RouteDecodeDomain where
  state := fun n => n = smbBootState
  rel := BootDecode
  pcRom := by
    intro n hstate _hn _hv
    subst n
    exact smb_boot_pc_rom
  initial := by
    intro n hstate _hn _hv
    subst n
    exact BootDecode.base
  fetch := by
    intro n opc _hstate hrel _hn _hv
    exact BootDecode.fetch hrel
  addr := by
    intro md n opc hrel _hn _hv
    exact BootDecode.addr hrel
  body := by
    intro n opc hrel hn hv
    have ho := bootDecode_opcode hrel
    subst opc
    have hp : RoutePureMn opTable[(0x78 : UInt8).toNat]!.fst = true := by decide
    exact execRouteLaw_of_routePure hp n hn hv

/-- The first exact CPU tick from the hard-console boot entry preserves the route
relation.  This does not assert the same fact for later frames. -/
theorem smb_boot_cpuTick_routeStepOrReset :
    RouteStepOrReset (machineRouteKey smbBootState)
      (machineRouteKey ((NesMario.cpuTick.run smbBootState).2)) :=
  cpuTick_routeStepOrReset bootOnlyDomain smbBootState rfl
    smb_boot_ram_size smb_boot_routeKey_valid

end NesMario.Bounds
