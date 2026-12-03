import NesMario.Rom
import NesMario.Proofs.Prg
import NesMario.Proofs.RamSize
import NesMario.Bounds.RouteDomain

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace NesMario

/-- Power-on retains the PRG image supplied by the fixed ROM. -/
theorem smb_power_prg : smbPowerState.prg = smbPrg := by
  unfold smbPowerState
  rw [dummies_prg]
  rfl

/-- The hard-console boot entry retains the fixed ROM PRG image. -/
theorem smb_boot_prg : smbBootState.prg = smbPrg := by
  unfold smbBootState
  rw [reset_prg, step_prg]
  exact smb_power_prg

/-- Boot reloads the reset vector after the one zero-input frame. -/
theorem smb_boot_pc : smbBootState.pc = vecAt smbMachine 0xFFFC := by
  unfold smbBootState
  rw [reset_pc]
  unfold vecAt
  rw [step_prg, smb_power_prg]
  rfl

/-- Concrete boot RAM has the hardware size, proved by step invariants rather than frame reduction. -/
theorem smb_boot_ram_size : smbBootState.ram.size = 0x800 := by
  unfold smbBootState
  rw [Bounds.reset_ram, step_ram_size]
  exact Bounds.power_ram_size smb_power

/-- The fixed boot entry starts at the valid `(0,0,0)` route key. -/
theorem smb_boot_routeKey_valid : (Bounds.machineRouteKey smbBootState).Valid := by
  unfold Bounds.RouteKey.Valid
  native_decide

/-- The reset vector is a ROM address for the supplied SMB image. -/
theorem smb_boot_pc_rom : smbBootState.pc ≥ 0x8000 := by
  rw [smb_boot_pc]
  native_decide

/-- The first post-boot fetch reads the fixed ROM at the reset-vector PC. -/
theorem smb_boot_opcode :
    (NesMario.fetch.run smbBootState).1 =
      smbPrg.get! (smbBootState.pc - 0x8000).toNat := by
  rw [fetch_run_rom _ smb_boot_pc_rom, smb_boot_prg]

/-- The same fact for the exact raw bus read used to form a decode relation. -/
theorem smb_boot_raw_opcode :
    (rawRead smbBootState smbBootState.pc).2 =
      smbPrg.get! (smbBootState.pc - 0x8000).toNat := by
  rw [rawRead_rom _ _ smb_boot_pc_rom, smb_boot_prg]

/-- The reset vector in the supplied image is `$8000`. -/
theorem smb_boot_pc_value : smbBootState.pc = 0x8000 := by
  rw [smb_boot_pc]
  native_decide

/-- The first decoded opcode is `SEI` (`$78`). -/
theorem smb_boot_opcode_value : (rawRead smbBootState smbBootState.pc).2 = 0x78 := by
  rw [smb_boot_raw_opcode, smb_boot_pc_value]
  native_decide

end NesMario
