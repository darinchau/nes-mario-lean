import NesMario.Bounds.RouteBlock
import NesMario.Proofs.CpuRegs

/-!
# 1-Player Multi-Tick Route Blocks and `FrameRouteInvariant`

Specializing to 1-player mode (`NumberOfPlayers` at `$077A` = `0`):
- `TransposePlayers` (`$9282`) takes 3 ticks to exit at `$92A9` without touching RAM,
  excluding 2P `SwapPlayers` (`$929E`).
- All five 1P route-writer routines (`Pipe` at `$B315`, `PlayerEndWorld` at `$846D`,
  `GoContinue` at `$830E`, `NextArea` flagpole at `$B2FD`, and `HandlePipeEntry` warp
  at `$DF26`) are verified as exact multi-tick `tickN` transitions on `NesMario.cpuTick`.
- `OnePlayerFrameCase` and `onePlayerFrameRouteInvariant` assemble these blocks into a
  concrete `FrameRouteInvariant smbBootState`, yielding `MachineRouteWalkLaw smbBootState`,
  `MachineRouteValid smbBootState`, and `routePathsFrom` segment membership.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace NesMario.Bounds

open NesMario

/-! ## Part A: 1-player predicate and RAM/tick helpers -/

/-- `NumberOfPlayers` at `$077A`: `0` = 1-player game, `1` = 2-player alternating game. -/
def numPlayers (ram : Smb.Ram) : Nat := Smb.r8 ram 0x77a

/-- Machine state is in 1-player mode (`NumberOfPlayers = 0`). -/
def IsOnePlayer (n : Nes) : Prop := numPlayers n.ram = 0

/-- At hard-console boot, `$077A` is `0` (`InitializeMemory` clears `$0700-$07FF`). -/
theorem smb_boot_isOnePlayer : IsOnePlayer smbBootState := by
  unfold IsOnePlayer numPlayers Smb.r8
  native_decide

/-- All `k` ticks starting at `n` are unfrozen and raise no final interrupt. -/
def BlockClean (k : Nat) (n : Nes) : Prop :=
  ∀ i, i < k → TickClean (tickN i n)

theorem BlockClean.head {k : Nat} {n : Nes} (h : BlockClean (k + 1) n) : TickClean n :=
  h 0 (Nat.zero_lt_succ k)

theorem BlockClean.tail {k : Nat} {n : Nes} (h : BlockClean (k + 1) n) :
    BlockClean k (NesMario.cpuTick.run n).2 :=
  fun i hi => h (i + 1) (Nat.succ_lt_succ hi)

theorem BlockClean.take {k1 k2 : Nat} {n : Nes} (hle : k1 ≤ k2) (h : BlockClean k2 n) :
    BlockClean k1 n :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hle)

theorem tickN_prg : ∀ k n, (tickN k n).prg = n.prg
  | 0, _ => rfl
  | k + 1, n => (tickN_prg k (NesMario.cpuTick.run n).2).trans (cpuTick_prg n)

theorem tickN_ram_size : ∀ k n, (tickN k n).ram.size = n.ram.size
  | 0, _ => rfl
  | k + 1, n => (tickN_ram_size k (NesMario.cpuTick.run n).2).trans (cpuTick_ramSize n)

theorem get!_eq_ofNat_r8 (ram : ByteArray) {i : Nat} (hi : i < ram.size) :
    ram.get! i = UInt8.ofNat (Smb.r8 ram i) := by
  unfold Smb.r8
  simp only [hi, ↓reduceDIte]
  have hget : ram.get! i = ram[i]'hi := by
    change (if h : i < ram.size then ram[i] else 0) = ram[i]'hi
    simp [hi]
  rw [hget]
  exact (UInt8.ofNat_toNat).symm

theorem get!_eq_zero_of_r8_zero (ram : ByteArray) {i : Nat} (hi : i < ram.size)
    (h0 : Smb.r8 ram i = 0) : ram.get! i = 0 := by
  rw [get!_eq_ofNat_r8 ram hi, h0]
  rfl

theorem get!_add_one_eq_ofNat_r8 (ram : ByteArray) {i : Nat} (hi : i < ram.size) :
    ram.get! i + 1 = UInt8.ofNat (Smb.r8 ram i + 1) := by
  rw [get!_eq_ofNat_r8 ram hi, UInt8.ofNat_add]
  rfl

theorem numPlayers_set_ne (ram : Smb.Ram) (i : Nat) (v : UInt8)
    (hi : i < ram.size) (hsize : 0x77a < ram.size) (hne : i ≠ 0x77a) :
    numPlayers (ram.set! i v) = numPlayers ram := by
  unfold numPlayers
  exact r8_set_ne ram i 0x77a v hi hsize hne

theorem ramRouteKey_set_nonRoute (ram : Smb.Ram) (i : Nat) (v : UInt8)
    (hi : i < ram.size) (hsize : ram.size = 0x800)
    (h1 : i ≠ 0x75c) (h2 : i ≠ 0x75f) (h3 : i ≠ 0x760) :
    ramRouteKey (ram.set! i v) = ramRouteKey ram := by
  simp only [ramRouteKey, Smb.worldNumber, Smb.levelNumber, Smb.areaNumber]
  rw [r8_set_ne ram i 0x75f v hi (by omega) h2,
    r8_set_ne ram i 0x75c v hi (by omega) h1,
    r8_set_ne ram i 0x760 v hi (by omega) h3]

theorem routeStepOrReset_to_zero_zero (before : RouteKey) (w : Nat) (hw : w < 8) :
    RouteStepOrReset before ⟨w, 0, 0⟩ := by
  by_cases heq : before = ⟨w, 0, 0⟩
  · exact Or.inl (Or.inl heq)
  · exact Or.inr ⟨heq, rfl, rfl, hw, (by decide : (0 : Nat) < 4), worldSize_pos hw⟩

private theorem pc_succ {pc a : UInt16} (b : UInt16) (hpc : pc = a) (h : a + 1 = b) :
    pc + 1 = b := by
  rw [hpc, h]

/-! ## Part B: Exact ROM byte/word certificates (`super-mario.nes`) -/

private theorem romByte_9282 : Static.romByteAt 0x9282 = 0x38 := by native_decide
private theorem romByte_9283 : Static.romByteAt 0x9283 = 0xAD := by native_decide
private theorem romWord_9284 : Static.romWordAt 0x9284 = 0x077A := by native_decide
private theorem romByte_9286 : Static.romByteAt 0x9286 = 0xF0 := by native_decide
private theorem romByte_9287 : Static.romByteAt 0x9287 = 0x21 := by native_decide

private theorem romByte_b315 : Static.romByteAt 0xB315 = 0xEE := by native_decide
private theorem romWord_b316 : Static.romWordAt 0xB316 = 0x0760 := by native_decide

private theorem romByte_846d : Static.romByteAt 0x846D = 0xA9 := by native_decide
private theorem romByte_846e : Static.romByteAt 0x846E = 0x00 := by native_decide
private theorem romByte_846f : Static.romByteAt 0x846F = 0x8D := by native_decide
private theorem romWord_8470 : Static.romWordAt 0x8470 = 0x0760 := by native_decide
private theorem romByte_8472 : Static.romByteAt 0x8472 = 0x8D := by native_decide
private theorem romWord_8473 : Static.romWordAt 0x8473 = 0x075C := by native_decide
private theorem romByte_8475 : Static.romByteAt 0x8475 = 0x8D := by native_decide
private theorem romWord_8476 : Static.romWordAt 0x8476 = 0x0772 := by native_decide
private theorem romByte_8478 : Static.romByteAt 0x8478 = 0xEE := by native_decide
private theorem romWord_8479 : Static.romWordAt 0x8479 = 0x075F := by native_decide

private theorem romByte_830e : Static.romByteAt 0x830E = 0x8D := by native_decide
private theorem romWord_830f : Static.romWordAt 0x830F = 0x075F := by native_decide
private theorem romByte_8311 : Static.romByteAt 0x8311 = 0x8D := by native_decide
private theorem romWord_8312 : Static.romWordAt 0x8312 = 0x0766 := by native_decide
private theorem romByte_8314 : Static.romByteAt 0x8314 = 0xA2 := by native_decide
private theorem romByte_8315 : Static.romByteAt 0x8315 = 0x00 := by native_decide
private theorem romByte_8316 : Static.romByteAt 0x8316 = 0x8E := by native_decide
private theorem romWord_8317 : Static.romWordAt 0x8317 = 0x0760 := by native_decide

private theorem romByte_b2fd : Static.romByteAt 0xB2FD = 0xEE := by native_decide
private theorem romWord_b2fe : Static.romWordAt 0xB2FE = 0x075C := by native_decide
private theorem romByte_b300 : Static.romByteAt 0xB300 = 0xAD := by native_decide
private theorem romWord_b301 : Static.romWordAt 0xB301 = 0x075C := by native_decide
private theorem romByte_b303 : Static.romByteAt 0xB303 = 0xC9 := by native_decide
private theorem romByte_b304 : Static.romByteAt 0xB304 = 0x03 := by native_decide
private theorem romByte_b305 : Static.romByteAt 0xB305 = 0xD0 := by native_decide
private theorem romByte_b306 : Static.romByteAt 0xB306 = 0x0E := by native_decide
private theorem romByte_b307 : Static.romByteAt 0xB307 = 0xAC := by native_decide
private theorem romByte_b30a : Static.romByteAt 0xB30A = 0xAD := by native_decide
private theorem romByte_b30d : Static.romByteAt 0xB30D = 0xD9 := by native_decide
private theorem romByte_b310 : Static.romByteAt 0xB310 = 0x90 := by native_decide
private theorem romByte_b311 : Static.romByteAt 0xB311 = 0x03 := by native_decide
private theorem romByte_b312 : Static.romByteAt 0xB312 = 0xEE := by native_decide
private theorem romWord_b313 : Static.romWordAt 0xB313 = 0x075D := by native_decide

private theorem romByte_df26 : Static.romByteAt 0xDF26 = 0x8C := by native_decide
private theorem romWord_df27 : Static.romWordAt 0xDF27 = 0x075F := by native_decide
private theorem romByte_df29 : Static.romByteAt 0xDF29 = 0xBE := by native_decide
private theorem romByte_df2c : Static.romByteAt 0xDF2C = 0xBD := by native_decide
private theorem romByte_df2f : Static.romByteAt 0xDF2F = 0x8D := by native_decide
private theorem romWord_df30 : Static.romWordAt 0xDF30 = 0x0750 := by native_decide
private theorem romByte_df32 : Static.romByteAt 0xDF32 = 0xA9 := by native_decide
private theorem romByte_df34 : Static.romByteAt 0xDF34 = 0x85 := by native_decide
private theorem romByte_df35 : Static.romByteAt 0xDF35 = 0xFC := by native_decide
private theorem romByte_df36 : Static.romByteAt 0xDF36 = 0xA9 := by native_decide
private theorem romByte_df37 : Static.romByteAt 0xDF37 = 0x00 := by native_decide
private theorem romByte_df38 : Static.romByteAt 0xDF38 = 0x8D := by native_decide
private theorem romWord_df39 : Static.romWordAt 0xDF39 = 0x0751 := by native_decide
private theorem romByte_df3b : Static.romByteAt 0xDF3B = 0x8D := by native_decide
private theorem romWord_df3c : Static.romWordAt 0xDF3C = 0x0760 := by native_decide
private theorem romByte_df3e : Static.romByteAt 0xDF3E = 0x8D := by native_decide
private theorem romWord_df3f : Static.romWordAt 0xDF3F = 0x075C := by native_decide

/-! ## Part C: Exact multi-tick 1P block transitions on `cpuTick` / `tickN` -/

/-- In 1-player mode (`NumberOfPlayers = 0`), `TransposePlayers` (`$9282`) takes 3 ticks to
branch directly to `ExTrans` (`$92A9`), preserving RAM identically and never entering
2P `SwapPlayers` (`$929E`). -/
theorem tickN_transposePlayers_1p_skip (n : Nes)
    (hprg : n.prg = smbPrg) (hsize : n.ram.size = 0x800)
    (hpc : n.pc = 0x9282) (h1p : IsOnePlayer n) (hclean : BlockClean 3 n) :
    (tickN 3 n).pc = 0x92A9 ∧ (tickN 3 n).ram = n.ram := by
  -- Tick 0: `$9282: SEC`
  have ht0 : opTable[(Static.romByteAt 0x9282).toNat]! = (.SEC, .imp) := by
    rw [romByte_9282]; rfl
  have hs1 := cpuTick_pure_linear n hprg (by rw [hpc]; decide) hclean.head .SEC .imp rfl rfl
    (by rw [hpc]; exact ht0)
  let s1 := (NesMario.cpuTick.run n).2
  have hs1_pc : s1.pc = 0x9283 := by change (NesMario.cpuTick.run n).2.pc = _; rw [hs1.1, hpc]; rfl
  have hs1_ram : s1.ram = n.ram := hs1.2.1
  have hs1_prg : s1.prg = smbPrg := hs1.2.2.trans hprg
  -- Tick 1: `$9283: LDA $077A`
  have hs2 := cpuTick_lda_abr_ram s1 hs1_prg (by rw [hs1_pc]; decide) (by rw [hs1_pc]; decide)
    (by rw [hs1_pc]; decide) hclean.tail.head (by rw [hs1_pc]; exact romByte_9283)
    (by rw [hs1_pc]; change Static.romWordAt 0x9284 < 0x2000; rw [romWord_9284]; decide)
  let s2 := (NesMario.cpuTick.run s1).2
  have hs2_pc : s2.pc = 0x9286 := by rw [hs2.1, hs1_pc]; rfl
  have hs2_ram : s2.ram = n.ram := hs2.2.1.trans hs1_ram
  have hs2_prg : s2.prg = smbPrg := hs2.2.2.1.trans hs1_prg
  have hs2_a : s2.a = 0 := by
    have ha := hs2.2.2.2.1
    rw [pc_succ 0x9284 hs1_pc rfl, romWord_9284, hs1_ram] at ha
    have hand : (0x077A &&& 0x7FF : UInt16).toNat = 0x77A := by decide
    rw [hand, get!_eq_zero_of_r8_zero n.ram (by omega) h1p] at ha
    exact ha
  have hs2_z : (s2.p &&& Flag.Z != 0) = true := by
    have hp := hs2.2.2.2.2.2.2
    rw [pc_succ 0x9284 hs1_pc rfl, romWord_9284, hs1_ram] at hp
    have hand : (0x077A &&& 0x7FF : UInt16).toNat = 0x77A := by decide
    rw [hand, get!_eq_zero_of_r8_zero n.ram (by omega) h1p] at hp
    rw [hp, setNZ_Z_test]
    rfl
  -- Tick 2: `$9286: BEQ +$21` -> `$92A9`
  have ht2 : opTable[(Static.romByteAt 0x9286).toNat]! = (.BEQ, .rel) := by
    rw [romByte_9286]; rfl
  have hs3 := cpuTick_branch_exact s2 hs2_prg (by rw [hs2_pc]; decide) (by rw [hs2_pc]; decide)
    hclean.tail.tail.head .BEQ rfl (by rw [hs2_pc]; exact ht2)
  have hcond : BranchCond .BEQ s2.p = true := hs2_z
  have hs3_pc : (NesMario.cpuTick.run s2).2.pc = 0x92A9 := by
    rw [hs3.1, hcond]
    simp only [↓reduceIte]
    rw [pc_succ 0x9287 hs2_pc rfl, romByte_9287, hs2_pc]
    decide
  have hs3_ram : (NesMario.cpuTick.run s2).2.ram = n.ram := hs3.2.1.trans hs2_ram
  exact ⟨hs3_pc, hs3_ram⟩

/-- Ordinary pipe area advance (`$B315: INC $0760`), 1 tick to `$B318`, yielding `.pipe` `RouteStep`. -/
theorem tickN_pipe_nextArea (n : Nes)
    (hprg : n.prg = smbPrg) (hsize : n.ram.size = 0x800) (hvalid : (machineRouteKey n).Valid)
    (harea : (machineRouteKey n).area + 1 < worldSize (machineRouteKey n).world)
    (hpc : n.pc = 0xB315) (hclean : BlockClean 1 n) :
    (tickN 1 n).pc = 0xB318 ∧
      (tickN 1 n).ram.size = 0x800 ∧
      numPlayers (tickN 1 n).ram = numPlayers n.ram ∧
      RouteStep (machineRouteKey n) (machineRouteKey (tickN 1 n)) := by
  have hs1 := cpuTick_inc_abr_ram n hprg hsize (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; decide) hclean.head (by rw [hpc]; exact romByte_b315)
    (by rw [hpc]; change Static.romWordAt 0xB316 < 0x2000; rw [romWord_b316]; decide)
  have hand : (0x0760 &&& 0x7FF : UInt16).toNat = 0x760 := by decide
  have hram : (NesMario.cpuTick.run n).2.ram =
      n.ram.set! 0x760 (UInt8.ofNat (Smb.areaNumber n.ram + 1)) := by
    rw [hs1.2.1, pc_succ 0xB316 hpc rfl, romWord_b316, hand]
    congr 1
    exact get!_add_one_eq_ofNat_r8 n.ram (by omega)
  refine ⟨by change (NesMario.cpuTick.run n).2.pc = _; rw [hs1.1, hpc]; rfl,
    ?_, ?_, ?_⟩
  · change (NesMario.cpuTick.run n).2.ram.size = 0x800
    rw [hram, ByteArray.size_set!, hsize]
  · change numPlayers (NesMario.cpuTick.run n).2.ram = numPlayers n.ram
    rw [hram]
    exact numPlayers_set_ne n.ram 0x760 _ (by omega) (by omega) (by decide)
  · change RouteStep (ramRouteKey n.ram) (ramRouteKey (NesMario.cpuTick.run n).2.ram)
    rw [hram]
    exact routeStep_pipe_set n.ram hsize hvalid harea

/-- `PlayerEndWorld` castle transition (`$846D..$847A`), 5 ticks to `$847B`, yielding `.world` `RouteStep`. -/
theorem tickN_nextWorld (n : Nes)
    (hprg : n.prg = smbPrg) (hsize : n.ram.size = 0x800) (hvalid : (machineRouteKey n).Valid)
    (hlevel : (machineRouteKey n).level = 3) (hworld : (machineRouteKey n).world + 1 < 8)
    (hpc : n.pc = 0x846D) (hclean : BlockClean 5 n) :
    (tickN 5 n).pc = 0x847B ∧
      (tickN 5 n).ram.size = 0x800 ∧
      numPlayers (tickN 5 n).ram = numPlayers n.ram ∧
      RouteStep (machineRouteKey n) (machineRouteKey (tickN 5 n)) := by
  -- Tick 0: `$846D: LDA #$00`
  have hs1 := cpuTick_lda_imm n hprg (by rw [hpc]; decide) (by rw [hpc]; decide) hclean.head
    (by rw [hpc]; exact romByte_846d)
  let s1 := (NesMario.cpuTick.run n).2
  have hs1_pc : s1.pc = 0x846F := by change (NesMario.cpuTick.run n).2.pc = _; rw [hs1.1, hpc]; rfl
  have hs1_ram : s1.ram = n.ram := hs1.2.1
  have hs1_prg : s1.prg = smbPrg := hs1.2.2.1.trans hprg
  have hs1_a : s1.a = 0 := by rw [hs1.2.2.2.1, pc_succ 0x846E hpc rfl, romByte_846e]
  -- Tick 1: `$846F: STA $0760`
  have hs2 := cpuTick_sta_abw_ram s1 hs1_prg (by rw [hs1_pc]; decide) (by rw [hs1_pc]; decide)
    (by rw [hs1_pc]; decide) hclean.tail.head (by rw [hs1_pc]; exact romByte_846f)
    (by rw [hs1_pc]; change Static.romWordAt 0x8470 < 0x2000; rw [romWord_8470]; decide)
  let s2 := (NesMario.cpuTick.run s1).2
  have hs2_pc : s2.pc = 0x8472 := by rw [hs2.1, hs1_pc]; rfl
  have hs2_ram : s2.ram = n.ram.set! 0x760 0 := by
    rw [hs2.2.1, pc_succ 0x8470 hs1_pc rfl, romWord_8470, hs1_ram, hs1_a]; rfl
  have hs2_prg : s2.prg = smbPrg := hs2.2.2.1.trans hs1_prg
  have hs2_a : s2.a = 0 := hs2.2.2.2.1.trans hs1_a
  have hs2_size : s2.ram.size = 0x800 := by rw [hs2_ram, ByteArray.size_set!, hsize]
  -- Tick 2: `$8472: STA $075C`
  have hs3 := cpuTick_sta_abw_ram s2 hs2_prg (by rw [hs2_pc]; decide) (by rw [hs2_pc]; decide)
    (by rw [hs2_pc]; decide) hclean.tail.tail.head (by rw [hs2_pc]; exact romByte_8472)
    (by rw [hs2_pc]; change Static.romWordAt 0x8473 < 0x2000; rw [romWord_8473]; decide)
  let s3 := (NesMario.cpuTick.run s2).2
  have hs3_pc : s3.pc = 0x8475 := by rw [hs3.1, hs2_pc]; rfl
  have hs3_ram : s3.ram = (n.ram.set! 0x760 0).set! 0x75c 0 := by
    rw [hs3.2.1, pc_succ 0x8473 hs2_pc rfl, romWord_8473, hs2_ram, hs2_a]; rfl
  have hs3_prg : s3.prg = smbPrg := hs3.2.2.1.trans hs2_prg
  have hs3_size : s3.ram.size = 0x800 := by
    rw [hs3_ram, ByteArray.size_set!, ByteArray.size_set!, hsize]
  -- Tick 3: `$8475: STA $0772` (OperMode_Task — non-route)
  have hs4 := cpuTick_sta_abw_ram s3 hs3_prg (by rw [hs3_pc]; decide) (by rw [hs3_pc]; decide)
    (by rw [hs3_pc]; decide) hclean.tail.tail.tail.head (by rw [hs3_pc]; exact romByte_8475)
    (by rw [hs3_pc]; change Static.romWordAt 0x8476 < 0x2000; rw [romWord_8476]; decide)
  let s4 := (NesMario.cpuTick.run s3).2
  have hs4_pc : s4.pc = 0x8478 := by rw [hs4.1, hs3_pc]; rfl
  have hs4_ram : s4.ram = s3.ram.set! 0x772 s3.a := by
    rw [hs4.2.1, pc_succ 0x8476 hs3_pc rfl, romWord_8476]; rfl
  have hs4_prg : s4.prg = smbPrg := hs4.2.2.1.trans hs3_prg
  have hs4_size : s4.ram.size = 0x800 := by rw [hs4_ram, ByteArray.size_set!, hs3_size]
  -- Tick 4: `$8478: INC $075F`
  have hs5 := cpuTick_inc_abr_ram s4 hs4_prg hs4_size (by rw [hs4_pc]; decide) (by rw [hs4_pc]; decide)
    (by rw [hs4_pc]; decide) hclean.tail.tail.tail.tail.head (by rw [hs4_pc]; exact romByte_8478)
    (by rw [hs4_pc]; change Static.romWordAt 0x8479 < 0x2000; rw [romWord_8479]; decide)
  let s5 := (NesMario.cpuTick.run s4).2
  have hand5 : (0x075F &&& 0x7FF : UInt16).toNat = 0x75f := by decide
  have hw4 : Smb.worldNumber s4.ram = Smb.worldNumber n.ram := by
    rw [hs4_ram]
    change Smb.r8 (s3.ram.set! 0x772 s3.a) 0x75f = Smb.r8 n.ram 0x75f
    rw [r8_set_ne s3.ram 0x772 0x75f _ (by omega) (by omega) (by decide), hs3_ram,
      r8_set_ne (n.ram.set! 0x760 0) 0x75c 0x75f 0 (by simp [ByteArray.size_set!, hsize])
        (by simp [ByteArray.size_set!, hsize]) (by decide),
      r8_set_ne n.ram 0x760 0x75f 0 (by omega) (by omega) (by decide)]
  have hs5_ram : s5.ram = s4.ram.set! 0x75f (UInt8.ofNat (Smb.worldNumber n.ram + 1)) := by
    change (NesMario.cpuTick.run s4).2.ram = _
    rw [hs5.2.1, pc_succ 0x8479 hs4_pc rfl, romWord_8479, hand5,
      get!_add_one_eq_ofNat_r8 s4.ram (by omega)]
    change s4.ram.set! 0x75f (UInt8.ofNat (Smb.worldNumber s4.ram + 1)) = _
    rw [hw4]
  have hs5_size : s5.ram.size = 0x800 := by rw [hs5_ram, ByteArray.size_set!, hs4_size]
  have hw5 : Smb.worldNumber s5.ram = Smb.worldNumber n.ram + 1 := by
    rw [hs5_ram]
    change Smb.r8 (s4.ram.set! 0x75f _) 0x75f = _
    rw [r8_set_eq s4.ram 0x75f _ (by omega), UInt8.toNat_ofNat']
    have hwlt : Smb.worldNumber n.ram < 8 := hvalid.1
    exact Nat.mod_eq_of_lt (by omega)
  have hl5 : Smb.levelNumber s5.ram = 0 := by
    rw [hs5_ram]
    change Smb.r8 (s4.ram.set! 0x75f _) 0x75c = 0
    rw [r8_set_ne s4.ram 0x75f 0x75c _ (by omega) (by omega) (by decide), hs4_ram,
      r8_set_ne s3.ram 0x772 0x75c _ (by omega) (by omega) (by decide), hs3_ram]
    exact r8_set_eq _ 0x75c 0 (by simp [ByteArray.size_set!, hsize])
  have ha5 : Smb.areaNumber s5.ram = 0 := by
    rw [hs5_ram]
    change Smb.r8 (s4.ram.set! 0x75f _) 0x760 = 0
    rw [r8_set_ne s4.ram 0x75f 0x760 _ (by omega) (by omega) (by decide), hs4_ram,
      r8_set_ne s3.ram 0x772 0x760 _ (by omega) (by omega) (by decide), hs3_ram,
      r8_set_ne (n.ram.set! 0x760 0) 0x75c 0x760 0 (by simp [ByteArray.size_set!, hsize])
        (by simp [ByteArray.size_set!, hsize]) (by decide)]
    exact r8_set_eq n.ram 0x760 0 (by omega)
  have hkey5 : machineRouteKey s5 =
      ramRouteKey (((n.ram.set! 0x760 0).set! 0x75c 0).set!
        0x75f (UInt8.ofNat (Smb.worldNumber n.ram + 1))) := by
    rw [ramRouteKey_nextWorld_set n.ram hsize hvalid]
    change ramRouteKey s5.ram = _
    simp only [ramRouteKey]
    rw [hw5, hl5, ha5]
  have h1p5 : numPlayers s5.ram = numPlayers n.ram := by
    rw [hs5_ram, numPlayers_set_ne s4.ram 0x75f _ (by omega) (by omega) (by decide),
      hs4_ram, numPlayers_set_ne s3.ram 0x772 _ (by omega) (by omega) (by decide),
      hs3_ram, numPlayers_set_ne (n.ram.set! 0x760 0) 0x75c _
        (by simp [ByteArray.size_set!, hsize]) (by simp [ByteArray.size_set!, hsize]) (by decide)]
    exact numPlayers_set_ne n.ram 0x760 _ (by omega) (by omega) (by decide)
  refine ⟨by change s5.pc = 0x847B; rw [hs5.1, hs4_pc]; rfl, hs5_size, h1p5, ?_⟩
  change RouteStep (ramRouteKey n.ram) (machineRouteKey s5)
  rw [hkey5]
  exact routeStep_nextWorld_set n.ram hsize hvalid hlevel hworld

/-- `GoContinue` (`$830E..$8318`), 4 ticks to `$8319`, landing at `⟨n.a.toNat, 0, 0⟩`. -/
theorem tickN_goContinue (n : Nes)
    (hprg : n.prg = smbPrg) (hsize : n.ram.size = 0x800)
    (hla : Smb.levelNumber n.ram = 0) (ha : n.a.toNat < 8)
    (hpc : n.pc = 0x830E) (hclean : BlockClean 4 n) :
    (tickN 4 n).pc = 0x8319 ∧
      (tickN 4 n).ram.size = 0x800 ∧
      numPlayers (tickN 4 n).ram = numPlayers n.ram ∧
      machineRouteKey (tickN 4 n) = ⟨n.a.toNat, 0, 0⟩ ∧
      RouteStepOrReset (machineRouteKey n) (machineRouteKey (tickN 4 n)) := by
  -- Tick 0: `$830E: STA $075F`
  have hs1 := cpuTick_sta_abw_ram n hprg (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; decide) hclean.head (by rw [hpc]; exact romByte_830e)
    (by rw [hpc]; change Static.romWordAt 0x830F < 0x2000; rw [romWord_830f]; decide)
  let s1 := (NesMario.cpuTick.run n).2
  have hs1_pc : s1.pc = 0x8311 := by change (NesMario.cpuTick.run n).2.pc = _; rw [hs1.1, hpc]; rfl
  have hs1_ram : s1.ram = n.ram.set! 0x75f n.a := by
    rw [hs1.2.1, pc_succ 0x830F hpc rfl, romWord_830f]; rfl
  have hs1_prg : s1.prg = smbPrg := hs1.2.2.1.trans hprg
  have hs1_size : s1.ram.size = 0x800 := by rw [hs1_ram, ByteArray.size_set!, hsize]
  -- Tick 1: `$8311: STA $0766` (OffScr_WorldNumber — non-route)
  have hs2 := cpuTick_sta_abw_ram s1 hs1_prg (by rw [hs1_pc]; decide) (by rw [hs1_pc]; decide)
    (by rw [hs1_pc]; decide) hclean.tail.head (by rw [hs1_pc]; exact romByte_8311)
    (by rw [hs1_pc]; change Static.romWordAt 0x8312 < 0x2000; rw [romWord_8312]; decide)
  let s2 := (NesMario.cpuTick.run s1).2
  have hs2_pc : s2.pc = 0x8314 := by rw [hs2.1, hs1_pc]; rfl
  have hs2_ram : s2.ram = s1.ram.set! 0x766 s1.a := by
    rw [hs2.2.1, pc_succ 0x8312 hs1_pc rfl, romWord_8312]; rfl
  have hs2_prg : s2.prg = smbPrg := hs2.2.2.1.trans hs1_prg
  have hs2_size : s2.ram.size = 0x800 := by rw [hs2_ram, ByteArray.size_set!, hs1_size]
  -- Tick 2: `$8314: LDX #$00`
  have hs3 := cpuTick_ldx_imm s2 hs2_prg (by rw [hs2_pc]; decide) (by rw [hs2_pc]; decide)
    hclean.tail.tail.head (by rw [hs2_pc]; exact romByte_8314)
  let s3 := (NesMario.cpuTick.run s2).2
  have hs3_pc : s3.pc = 0x8316 := by rw [hs3.1, hs2_pc]; rfl
  have hs3_ram : s3.ram = s2.ram := hs3.2.1
  have hs3_prg : s3.prg = smbPrg := hs3.2.2.1.trans hs2_prg
  have hs3_x : s3.x = 0 := by rw [hs3.2.2.2.2.1, pc_succ 0x8315 hs2_pc rfl, romByte_8315]
  -- Tick 3: `$8316: STX $0760`
  have hs4 := cpuTick_stx_abw_ram s3 hs3_prg (by rw [hs3_pc]; decide) (by rw [hs3_pc]; decide)
    (by rw [hs3_pc]; decide) hclean.tail.tail.tail.head (by rw [hs3_pc]; exact romByte_8316)
    (by rw [hs3_pc]; change Static.romWordAt 0x8317 < 0x2000; rw [romWord_8317]; decide)
  let s4 := (NesMario.cpuTick.run s3).2
  have hs4_ram : s4.ram = s2.ram.set! 0x760 0 := by
    rw [hs4.2.1, pc_succ 0x8317 hs3_pc rfl, romWord_8317, hs3_ram, hs3_x]; rfl
  have hs4_size : s4.ram.size = 0x800 := by rw [hs4_ram, ByteArray.size_set!, hs2_size]
  have hw4 : Smb.worldNumber s4.ram = n.a.toNat := by
    rw [hs4_ram]
    change Smb.r8 (s2.ram.set! 0x760 0) 0x75f = _
    rw [r8_set_ne s2.ram 0x760 0x75f 0 (by omega) (by omega) (by decide), hs2_ram,
      r8_set_ne s1.ram 0x766 0x75f s1.a (by omega) (by omega) (by decide), hs1_ram]
    exact r8_set_eq n.ram 0x75f n.a (by omega)
  have hl4 : Smb.levelNumber s4.ram = 0 := by
    rw [hs4_ram]
    change Smb.r8 (s2.ram.set! 0x760 0) 0x75c = 0
    rw [r8_set_ne s2.ram 0x760 0x75c 0 (by omega) (by omega) (by decide), hs2_ram,
      r8_set_ne s1.ram 0x766 0x75c s1.a (by omega) (by omega) (by decide), hs1_ram,
      r8_set_ne n.ram 0x75f 0x75c n.a (by omega) (by omega) (by decide)]
    exact hla
  have ha4 : Smb.areaNumber s4.ram = 0 := by
    rw [hs4_ram]
    change Smb.r8 (s2.ram.set! 0x760 0) 0x760 = 0
    rw [r8_set_eq s2.ram 0x760 0 (by omega)]
    rfl
  have hkey4 : machineRouteKey s4 = ⟨n.a.toNat, 0, 0⟩ := by
    change ramRouteKey s4.ram = _
    simp only [ramRouteKey]
    rw [hw4, hl4, ha4]
  have h1p4 : numPlayers s4.ram = numPlayers n.ram := by
    rw [hs4_ram, numPlayers_set_ne s2.ram 0x760 0 (by omega) (by omega) (by decide),
      hs2_ram, numPlayers_set_ne s1.ram 0x766 s1.a (by omega) (by omega) (by decide),
      hs1_ram, numPlayers_set_ne n.ram 0x75f n.a (by omega) (by omega) (by decide)]
  have hs4_eq : s4 = tickN 4 n := rfl
  refine ⟨by rw [← hs4_eq]; change s4.pc = 0x8319; rw [hs4.1, hs3_pc]; rfl,
    by rw [← hs4_eq, hs4_size], by rw [← hs4_eq, h1p4], by rw [← hs4_eq, hkey4], ?_⟩
  rw [← hs4_eq, hkey4]
  exact routeStepOrReset_to_zero_zero (machineRouteKey n) n.a.toNat ha

/-- Exact tick count taken by `NextArea` from `$B2FD` until reaching `$B318` (5, 9, or 10). -/
def nextAreaTicks (sb : Nes) : Nat :=
  if Smb.levelNumber sb.ram < 2 then 5
  else if (tickN 8 sb).pc = 0xB315 then 9 else 10

theorem nextAreaTicks_mem (sb : Nes) :
    nextAreaTicks sb = 5 ∨ nextAreaTicks sb = 9 ∨ nextAreaTicks sb = 10 := by
  unfold nextAreaTicks
  by_cases h1 : Smb.levelNumber sb.ram < 2
  · simp only [h1, ↓reduceIte]; exact Or.inl trivial
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (tickN 8 sb).pc = 0xB315
    · simp only [h2, ↓reduceIte]; exact Or.inr (Or.inl trivial)
    · simp only [h2, ↓reduceIte]; exact Or.inr (Or.inr trivial)

private theorem nextArea_prefix (n : Nes)
    (hprg : n.prg = smbPrg) (hsize : n.ram.size = 0x800) (_hvalid : (machineRouteKey n).Valid)
    (hlevel : (machineRouteKey n).level < 3)
    (hpc : n.pc = 0xB2FD) (hclean : BlockClean 3 n) :
    (tickN 3 n).pc = 0xB305 ∧
      (tickN 3 n).ram = n.ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber n.ram + 1)) ∧
      (tickN 3 n).prg = smbPrg ∧
      (tickN 3 n).a = UInt8.ofNat (Smb.levelNumber n.ram + 1) ∧
      ((tickN 3 n).p &&& Flag.Z != 0) = (Smb.levelNumber n.ram + 1 == 3) := by
  -- Tick 0: `$B2FD: INC $075C`
  have hs1 := cpuTick_inc_abr_ram n hprg hsize (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; decide) hclean.head (by rw [hpc]; exact romByte_b2fd)
    (by rw [hpc]; change Static.romWordAt 0xB2FE < 0x2000; rw [romWord_b2fe]; decide)
  let s1 := (NesMario.cpuTick.run n).2
  have hs1_pc : s1.pc = 0xB300 := by change (NesMario.cpuTick.run n).2.pc = _; rw [hs1.1, hpc]; rfl
  have hand1 : (0x075C &&& 0x7FF : UInt16).toNat = 0x75c := by decide
  have hs1_ram : s1.ram = n.ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber n.ram + 1)) := by
    rw [hs1.2.1, pc_succ 0xB2FE hpc rfl, romWord_b2fe, hand1,
      get!_add_one_eq_ofNat_r8 n.ram (by omega)]
    rfl
  have hs1_prg : s1.prg = smbPrg := hs1.2.2.trans hprg
  have hs1_size : s1.ram.size = 0x800 := by rw [hs1_ram, ByteArray.size_set!, hsize]
  -- Tick 1: `$B300: LDA $075C`
  have hs2 := cpuTick_lda_abr_ram s1 hs1_prg (by rw [hs1_pc]; decide) (by rw [hs1_pc]; decide)
    (by rw [hs1_pc]; decide) hclean.tail.head (by rw [hs1_pc]; exact romByte_b300)
    (by rw [hs1_pc]; change Static.romWordAt 0xB301 < 0x2000; rw [romWord_b301]; decide)
  let s2 := (NesMario.cpuTick.run s1).2
  have hs2_pc : s2.pc = 0xB303 := by rw [hs2.1, hs1_pc]; rfl
  have hs2_ram : s2.ram = s1.ram := hs2.2.1
  have hs2_prg : s2.prg = smbPrg := hs2.2.2.1.trans hs1_prg
  have hs2_a : s2.a = UInt8.ofNat (Smb.levelNumber n.ram + 1) := by
    rw [hs2.2.2.2.1, pc_succ 0xB301 hs1_pc rfl, romWord_b301, hand1, hs1_ram,
      get!_eq_ofNat_r8 _ (by rw [← hs1_ram]; omega)]
    change UInt8.ofNat (Smb.r8 (n.ram.set! 0x75c _) 0x75c) = _
    rw [r8_set_eq n.ram 0x75c _ (by omega), UInt8.ofNat_toNat]
  -- Tick 2: `$B303: CMP #$03`
  have hs3 := cpuTick_cmp_imm s2 hs2_prg (by rw [hs2_pc]; decide) (by rw [hs2_pc]; decide)
    hclean.tail.tail.head (by rw [hs2_pc]; exact romByte_b303)
  have hs3_pc : (tickN 3 n).pc = 0xB305 := by
    change (NesMario.cpuTick.run s2).2.pc = 0xB305; rw [hs3.1, hs2_pc]; rfl
  have hs3_ram : (tickN 3 n).ram = s1.ram := hs3.2.1.trans hs2_ram
  have hs3_prg : (tickN 3 n).prg = smbPrg := hs3.2.2.1.trans hs2_prg
  have hs3_a : (tickN 3 n).a = UInt8.ofNat (Smb.levelNumber n.ram + 1) := hs3.2.2.2.1.trans hs2_a
  have hbeq : (UInt8.ofNat (Smb.levelNumber n.ram + 1) == (3 : UInt8)) =
      (Smb.levelNumber n.ram + 1 == 3) := by
    change Smb.levelNumber n.ram < 3 at hlevel
    have hl : Smb.levelNumber n.ram = 0 ∨ Smb.levelNumber n.ram = 1 ∨
        Smb.levelNumber n.ram = 2 := by omega
    rcases hl with h0 | h0 | h0 <;> simp [h0] <;> decide
  have hs3_z : ((tickN 3 n).p &&& Flag.Z != 0) = (Smb.levelNumber n.ram + 1 == 3) := by
    change ((NesMario.cpuTick.run s2).2.p &&& Flag.Z != 0) = _
    rw [hs3.2.2.2.2.2.2, pc_succ 0xB304 hs2_pc rfl, romByte_b304, hs2_a, setNZ_Z_test,
      uint8_sub_eq_zero, hbeq]
  exact ⟨hs3_pc, hs3_ram.trans hs1_ram, hs3_prg, hs3_a, hs3_z⟩

/-- `NextArea` flagpole (`$B2FD` to `$B318` in 5, 9, or 10 ticks), yielding `.flagpole` `RouteStep`. -/
theorem tickN_nextArea_flagpole (n : Nes)
    (hprg : n.prg = smbPrg) (hsize : n.ram.size = 0x800) (hvalid : (machineRouteKey n).Valid)
    (hlevel : (machineRouteKey n).level < 3)
    (harea : (machineRouteKey n).area + 1 < worldSize (machineRouteKey n).world)
    (hpc : n.pc = 0xB2FD) (hclean : BlockClean (nextAreaTicks n) n) :
    (tickN (nextAreaTicks n) n).pc = 0xB318 ∧
      (tickN (nextAreaTicks n) n).ram.size = 0x800 ∧
      numPlayers (tickN (nextAreaTicks n) n).ram = numPlayers n.ram ∧
      RouteStep (machineRouteKey n) (machineRouteKey (tickN (nextAreaTicks n) n)) := by
  by_cases hlt2 : Smb.levelNumber n.ram < 2
  · have hlen : nextAreaTicks n = 5 := by simp [nextAreaTicks, hlt2]
    rw [hlen]
    rw [hlen] at hclean
    have hpre := nextArea_prefix n hprg hsize hvalid hlevel hpc (hclean.take (by omega))
    let s3 := tickN 3 n
    have ht3 : opTable[(Static.romByteAt 0xB305).toNat]! = (.BNE, .rel) := by
      rw [romByte_b305]; rfl
    have hs4 := cpuTick_branch_exact s3 hpre.2.2.1 (by rw [hpre.1]; decide)
      (by rw [hpre.1]; decide) (hclean 3 (by decide)) .BNE rfl (by rw [hpre.1]; exact ht3)
    have hneq : (Smb.levelNumber n.ram + 1 == 3) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    have hcond : BranchCond .BNE s3.p = true := by
      change (!(s3.p &&& Flag.Z != 0)) = true
      rw [hpre.2.2.2.2, hneq]
      rfl
    let s4 := (NesMario.cpuTick.run s3).2
    have hs3_pc : s3.pc = 0xB305 := hpre.1
    have hs4_pc : s4.pc = 0xB315 := by
      rw [hs4.1, hcond]
      simp only [↓reduceIte]
      rw [pc_succ 0xB306 hs3_pc rfl, romByte_b306, hs3_pc]
      decide
    have hs4_ram : s4.ram = s3.ram := hs4.2.1
    have hs4_prg : s4.prg = smbPrg := hs4.2.2.trans hpre.2.2.1
    have hs4_size : s4.ram.size = 0x800 := by
      rw [hs4_ram, hpre.2.1, ByteArray.size_set!, hsize]
    have hs5 := cpuTick_inc_abr_ram s4 hs4_prg hs4_size (by rw [hs4_pc]; decide)
      (by rw [hs4_pc]; decide) (by rw [hs4_pc]; decide) (hclean 4 (by decide))
      (by rw [hs4_pc]; exact romByte_b315)
      (by rw [hs4_pc]; change Static.romWordAt 0xB316 < 0x2000; rw [romWord_b316]; decide)
    have hand5 : (0x0760 &&& 0x7FF : UInt16).toNat = 0x760 := by decide
    have hs4_area : Smb.areaNumber s4.ram = Smb.areaNumber n.ram := by
      rw [hs4_ram, hpre.2.1]
      exact r8_set_ne n.ram 0x75c 0x760 _ (by omega) (by omega) (by decide)
    have hram5 : (tickN 5 n).ram =
        (n.ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber n.ram + 1))).set!
          0x760 (UInt8.ofNat (Smb.areaNumber n.ram + 1)) := by
      change (NesMario.cpuTick.run s4).2.ram = _
      rw [hs5.2.1, pc_succ 0xB316 hs4_pc rfl, romWord_b316, hand5,
        get!_add_one_eq_ofNat_r8 s4.ram (by omega)]
      change s4.ram.set! 0x760 (UInt8.ofNat (Smb.areaNumber s4.ram + 1)) = _
      rw [hs4_area, hs4_ram, hpre.2.1]
    have h1p5 : numPlayers (tickN 5 n).ram = numPlayers n.ram := by
      rw [hram5,
        numPlayers_set_ne _ 0x760 _ (by simp [ByteArray.size_set!, hsize])
          (by simp [ByteArray.size_set!, hsize]) (by decide),
        numPlayers_set_ne n.ram 0x75c _ (by omega) (by omega) (by decide)]
    refine ⟨by change (NesMario.cpuTick.run s4).2.pc = 0xB318; rw [hs5.1, hs4_pc]; rfl,
      by rw [hram5, ByteArray.size_set!, ByteArray.size_set!, hsize], h1p5, ?_⟩
    change RouteStep (ramRouteKey n.ram) (ramRouteKey (tickN 5 n).ram)
    rw [hram5]
    exact routeStep_nextArea_set n.ram hsize hvalid hlevel harea
  · have hnt : ¬ Smb.levelNumber n.ram < 2 := hlt2
    have hclean5 : BlockClean 5 n := by
      apply hclean.take
      unfold nextAreaTicks
      simp only [hnt, ↓reduceIte]
      split <;> decide
    have hpre := nextArea_prefix n hprg hsize hvalid hlevel hpc (hclean5.take (by omega))
    let s3 := tickN 3 n
    have ht3 : opTable[(Static.romByteAt 0xB305).toNat]! = (.BNE, .rel) := by
      rw [romByte_b305]; rfl
    have hs4 := cpuTick_branch_exact s3 hpre.2.2.1 (by rw [hpre.1]; decide)
      (by rw [hpre.1]; decide) (hclean5 3 (by decide)) .BNE rfl (by rw [hpre.1]; exact ht3)
    have hl2 : Smb.levelNumber n.ram = 2 := by
      change Smb.levelNumber n.ram < 3 at hlevel; omega
    have hbeq : (Smb.levelNumber n.ram + 1 == 3) = true := by rw [hl2]; rfl
    have hcond : BranchCond .BNE s3.p = false := by
      change (!(s3.p &&& Flag.Z != 0)) = false
      rw [hpre.2.2.2.2, hbeq]
      rfl
    let s4 := (NesMario.cpuTick.run s3).2
    have hs3_pc : s3.pc = 0xB305 := hpre.1
    have hs4_pc : s4.pc = 0xB307 := by
      rw [hs4.1, hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, hs3_pc]
      rfl
    have hs4_ram : s4.ram = s3.ram := hs4.2.1
    have hs4_prg : s4.prg = smbPrg := hs4.2.2.trans hpre.2.2.1
    have hclean8 : BlockClean 8 n := by
      apply hclean.take
      unfold nextAreaTicks
      simp only [hnt, ↓reduceIte]
      split <;> decide
    -- Ticks 4, 5, 6: `$B307 LDY .abr`, `$B30A LDA .abr`, `$B30D CMP .ayr`
    have hs5 := cpuTick_pure_linear s4 hs4_prg (by rw [hs4_pc]; decide) (hclean8 4 (by decide))
      .LDY .abr rfl rfl (by rw [hs4_pc, romByte_b307]; rfl)
    let s5 := (NesMario.cpuTick.run s4).2
    have hs5_pc : s5.pc = 0xB30A := by rw [hs5.1, hs4_pc]; rfl
    have hs5_ram : s5.ram = s4.ram := hs5.2.1
    have hs5_prg : s5.prg = smbPrg := hs5.2.2.trans hs4_prg
    have hs6 := cpuTick_pure_linear s5 hs5_prg (by rw [hs5_pc]; decide) (hclean8 5 (by decide))
      .LDA .abr rfl rfl (by rw [hs5_pc, romByte_b30a]; rfl)
    let s6 := (NesMario.cpuTick.run s5).2
    have hs6_pc : s6.pc = 0xB30D := by rw [hs6.1, hs5_pc]; rfl
    have hs6_ram : s6.ram = s5.ram := hs6.2.1
    have hs6_prg : s6.prg = smbPrg := hs6.2.2.trans hs5_prg
    have hs7 := cpuTick_pure_linear s6 hs6_prg (by rw [hs6_pc]; decide) (hclean8 6 (by decide))
      .CMP .ayr rfl rfl (by rw [hs6_pc, romByte_b30d]; rfl)
    let s7 := (NesMario.cpuTick.run s6).2
    have hs7_pc : s7.pc = 0xB310 := by rw [hs7.1, hs6_pc]; rfl
    have hs7_ram : s7.ram = s6.ram := hs7.2.1
    have hs7_prg : s7.prg = smbPrg := hs7.2.2.trans hs6_prg
    -- Tick 7: `$B310: BCC +$03`
    have ht7 : opTable[(Static.romByteAt 0xB310).toNat]! = (.BCC, .rel) := by
      rw [romByte_b310]; rfl
    have hs8 := cpuTick_branch_exact s7 hs7_prg (by rw [hs7_pc]; decide) (by rw [hs7_pc]; decide)
      (hclean8 7 (by decide)) .BCC rfl (by rw [hs7_pc]; exact ht7)
    let s8 := (NesMario.cpuTick.run s7).2
    have hs8_eq : s8 = tickN 8 n := rfl
    have hs8_ram : s8.ram = n.ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber n.ram + 1)) :=
      hs8.2.1.trans (hs7_ram.trans (hs6_ram.trans (hs5_ram.trans (hs4_ram.trans hpre.2.1))))
    have hs8_prg : s8.prg = smbPrg := hs8.2.2.trans hs7_prg
    have hs8_size : s8.ram.size = 0x800 := by rw [hs8_ram, ByteArray.size_set!, hsize]
    by_cases hcc : BranchCond .BCC s7.p = true
    · have hs8_pc : s8.pc = 0xB315 := by
        rw [hs8.1, hcc]
        simp only [↓reduceIte]
        rw [pc_succ 0xB311 hs7_pc rfl, romByte_b311, hs7_pc]
        decide
      have hs8_pc' : (tickN 8 n).pc = 0xB315 := hs8_pc
      have hlen : nextAreaTicks n = 9 := by
        unfold nextAreaTicks
        simp only [hnt, ↓reduceIte, hs8_pc']
      rw [hlen]
      rw [hlen] at hclean
      have hs9 := cpuTick_inc_abr_ram s8 hs8_prg hs8_size (by rw [hs8_pc]; decide)
        (by rw [hs8_pc]; decide) (by rw [hs8_pc]; decide) (hclean 8 (by decide))
        (by rw [hs8_pc]; exact romByte_b315)
        (by rw [hs8_pc]; change Static.romWordAt 0xB316 < 0x2000; rw [romWord_b316]; decide)
      have hand9 : (0x0760 &&& 0x7FF : UInt16).toNat = 0x760 := by decide
      have hs8_area : Smb.areaNumber s8.ram = Smb.areaNumber n.ram := by
        rw [hs8_ram]
        exact r8_set_ne n.ram 0x75c 0x760 _ (by omega) (by omega) (by decide)
      have hram9 : (tickN 9 n).ram =
          (n.ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber n.ram + 1))).set!
            0x760 (UInt8.ofNat (Smb.areaNumber n.ram + 1)) := by
        change (NesMario.cpuTick.run s8).2.ram = _
        rw [hs9.2.1, pc_succ 0xB316 hs8_pc rfl, romWord_b316, hand9,
          get!_add_one_eq_ofNat_r8 s8.ram (by omega)]
        change s8.ram.set! 0x760 (UInt8.ofNat (Smb.areaNumber s8.ram + 1)) = _
        rw [hs8_area, hs8_ram]
      have h1p9 : numPlayers (tickN 9 n).ram = numPlayers n.ram := by
        rw [hram9,
          numPlayers_set_ne _ 0x760 _ (by simp [ByteArray.size_set!, hsize])
            (by simp [ByteArray.size_set!, hsize]) (by decide),
          numPlayers_set_ne n.ram 0x75c _ (by omega) (by omega) (by decide)]
      refine ⟨by change (NesMario.cpuTick.run s8).2.pc = 0xB318; rw [hs9.1, hs8_pc]; rfl,
        by rw [hram9, ByteArray.size_set!, ByteArray.size_set!, hsize], h1p9, ?_⟩
      change RouteStep (ramRouteKey n.ram) (ramRouteKey (tickN 9 n).ram)
      rw [hram9]
      exact routeStep_nextArea_set n.ram hsize hvalid hlevel harea
    · have hs8_pc : s8.pc = 0xB312 := by
        have hfalse : BranchCond .BCC s7.p = false := Bool.eq_false_iff.mpr hcc
        rw [hs8.1, hfalse]; simp only [Bool.false_eq_true, ↓reduceIte, hs7_pc]; rfl
      have hne : (tickN 8 n).pc ≠ 0xB315 := by rw [← hs8_eq, hs8_pc]; decide
      have hlen : nextAreaTicks n = 10 := by
        unfold nextAreaTicks
        simp only [hnt, ↓reduceIte, hne, ↓reduceIte]
      rw [hlen]
      rw [hlen] at hclean
      -- Tick 8: `$B312: INC $075D` (Hidden1UpFlag — non-route)
      have hs9 := cpuTick_inc_abr_ram s8 hs8_prg hs8_size (by rw [hs8_pc]; decide)
        (by rw [hs8_pc]; decide) (by rw [hs8_pc]; decide) (hclean 8 (by decide))
        (by rw [hs8_pc]; exact romByte_b312)
        (by rw [hs8_pc]; change Static.romWordAt 0xB313 < 0x2000; rw [romWord_b313]; decide)
      let s9 := (NesMario.cpuTick.run s8).2
      have hs9_pc : s9.pc = 0xB315 := by rw [hs9.1, hs8_pc]; rfl
      have hand9 : (0x075D &&& 0x7FF : UInt16).toNat = 0x75d := by decide
      have hs9_ram : s9.ram = s8.ram.set! 0x75d (s8.ram.get! 0x75d + 1) := by
        rw [hs9.2.1, pc_succ 0xB313 hs8_pc rfl, romWord_b313, hand9]
      have hs9_prg : s9.prg = smbPrg := hs9.2.2.trans hs8_prg
      have hs9_size : s9.ram.size = 0x800 := by rw [hs9_ram, ByteArray.size_set!, hs8_size]
      -- Tick 9: `$B315: INC $0760`
      have hs10 := cpuTick_inc_abr_ram s9 hs9_prg hs9_size (by rw [hs9_pc]; decide)
        (by rw [hs9_pc]; decide) (by rw [hs9_pc]; decide) (hclean 9 (by decide))
        (by rw [hs9_pc]; exact romByte_b315)
        (by rw [hs9_pc]; change Static.romWordAt 0xB316 < 0x2000; rw [romWord_b316]; decide)
      let s10 := (NesMario.cpuTick.run s9).2
      have hand10 : (0x0760 &&& 0x7FF : UInt16).toNat = 0x760 := by decide
      have hs10_ram : s10.ram = s9.ram.set! 0x760 (UInt8.ofNat (Smb.areaNumber s9.ram + 1)) := by
        change (NesMario.cpuTick.run s9).2.ram = _
        rw [hs10.2.1, pc_succ 0xB316 hs9_pc rfl, romWord_b316, hand10,
          get!_add_one_eq_ofNat_r8 s9.ram (by omega)]
        rfl
      have hs9_key : ramRouteKey s9.ram = ramRouteKey s8.ram := by
        rw [hs9_ram]
        exact ramRouteKey_set_nonRoute s8.ram 0x75d _ (by omega) hs8_size
          (by decide) (by decide) (by decide)
      have hs8_area : Smb.areaNumber s8.ram = Smb.areaNumber n.ram := by
        rw [hs8_ram]; exact r8_set_ne n.ram 0x75c 0x760 _ (by omega) (by omega) (by decide)
      have hs8_world : Smb.worldNumber s8.ram = Smb.worldNumber n.ram := by
        rw [hs8_ram]; exact r8_set_ne n.ram 0x75c 0x75f _ (by omega) (by omega) (by decide)
      have hs8_level : Smb.levelNumber s8.ram = Smb.levelNumber n.ram + 1 := by
        rw [hs8_ram]
        change Smb.r8 (n.ram.set! 0x75c _) 0x75c = _
        rw [r8_set_eq n.ram 0x75c _ (by omega), UInt8.toNat_ofNat']
        have hlv : Smb.levelNumber n.ram < 3 := hlevel
        exact Nat.mod_eq_of_lt (by omega)
      have hs10_world : Smb.worldNumber s10.ram = Smb.worldNumber n.ram := by
        rw [hs10_ram]
        change Smb.r8 (s9.ram.set! 0x760 _) 0x75f = _
        rw [r8_set_ne s9.ram 0x760 0x75f _ (by omega) (by omega) (by decide)]
        have hw' := congrArg RouteKey.world hs9_key
        exact hw'.trans hs8_world
      have hs10_level : Smb.levelNumber s10.ram = Smb.levelNumber n.ram + 1 := by
        rw [hs10_ram]
        change Smb.r8 (s9.ram.set! 0x760 _) 0x75c = _
        rw [r8_set_ne s9.ram 0x760 0x75c _ (by omega) (by omega) (by decide)]
        have hl' := congrArg RouteKey.level hs9_key
        exact hl'.trans hs8_level
      have hs10_area : Smb.areaNumber s10.ram = Smb.areaNumber n.ram + 1 := by
        rw [hs10_ram]
        change Smb.r8 (s9.ram.set! 0x760 _) 0x760 = _
        rw [r8_set_eq s9.ram 0x760 _ (by omega), UInt8.toNat_ofNat']
        have ha' : Smb.areaNumber s9.ram = Smb.areaNumber n.ram :=
          (congrArg RouteKey.area hs9_key).trans hs8_area
        have hwlt : Smb.worldNumber n.ram < 8 := hvalid.1
        have hws : worldSize (Smb.worldNumber n.ram) ≤ 5 := worldSize_le_five hwlt
        have halt : Smb.areaNumber n.ram + 1 < worldSize (Smb.worldNumber n.ram) := harea
        rw [ha']
        exact Nat.mod_eq_of_lt (by omega)
      have hs10_key : machineRouteKey s10 =
          ramRouteKey ((n.ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber n.ram + 1))).set!
            0x760 (UInt8.ofNat (Smb.areaNumber n.ram + 1))) := by
        rw [ramRouteKey_nextArea_set n.ram hsize hvalid hlevel harea]
        change ramRouteKey s10.ram = _
        simp only [ramRouteKey]
        rw [hs10_world, hs10_level, hs10_area]
      have h1p10 : numPlayers s10.ram = numPlayers n.ram := by
        rw [hs10_ram, numPlayers_set_ne s9.ram 0x760 _ (by omega) (by omega) (by decide),
          hs9_ram, numPlayers_set_ne s8.ram 0x75d _ (by omega) (by omega) (by decide),
          hs8_ram, numPlayers_set_ne n.ram 0x75c _ (by omega) (by omega) (by decide)]
      have hs10_eq : s10 = tickN 10 n := rfl
      refine ⟨by rw [← hs10_eq]; change s10.pc = 0xB318; rw [hs10.1, hs9_pc]; rfl,
        by rw [← hs10_eq, hs10_ram, ByteArray.size_set!, hs9_size],
        by rw [← hs10_eq, h1p10], ?_⟩
      change RouteStep (ramRouteKey n.ram) (machineRouteKey (tickN 10 n))
      rw [← hs10_eq, hs10_key]
      exact routeStep_nextArea_set n.ram hsize hvalid hlevel harea

/-- `HandlePipeEntry` warp branch (`$DF26..$DF40`), 10 ticks to `$DF41`, setting
`machineRouteKey = ⟨n.y.toNat, 0, 0⟩` and preserving `numPlayers`. -/
theorem tickN_handlePipeEntry_warp_key (n : Nes)
    (hprg : n.prg = smbPrg) (hsize : n.ram.size = 0x800)
    (hpc : n.pc = 0xDF26) (hclean : BlockClean 10 n) :
    (tickN 10 n).pc = 0xDF41 ∧
      (tickN 10 n).ram.size = 0x800 ∧
      numPlayers (tickN 10 n).ram = numPlayers n.ram ∧
      machineRouteKey (tickN 10 n) = ⟨n.y.toNat, 0, 0⟩ := by
  -- Tick 0: `$DF26: STY $075F`
  have hs1 := cpuTick_sty_abw_ram n hprg (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; decide) hclean.head (by rw [hpc]; exact romByte_df26)
    (by rw [hpc]; change Static.romWordAt 0xDF27 < 0x2000; rw [romWord_df27]; decide)
  let s1 := (NesMario.cpuTick.run n).2
  have hs1_pc : s1.pc = 0xDF29 := by change (NesMario.cpuTick.run n).2.pc = _; rw [hs1.1, hpc]; rfl
  have hs1_ram : s1.ram = n.ram.set! 0x75f n.y := by
    rw [hs1.2.1, pc_succ 0xDF27 hpc rfl, romWord_df27]; rfl
  have hs1_prg : s1.prg = smbPrg := hs1.2.2.1.trans hprg
  have hs1_size : s1.ram.size = 0x800 := by rw [hs1_ram, ByteArray.size_set!, hsize]
  -- Ticks 1, 2: `$DF29: LDX $9CB4,y`, `$DF2C: LDA $9CBC,x`
  have hs2 := cpuTick_pure_linear s1 hs1_prg (by rw [hs1_pc]; decide) (hclean 1 (by decide))
    .LDX .ayr rfl rfl (by rw [hs1_pc, romByte_df29]; rfl)
  let s2 := (NesMario.cpuTick.run s1).2
  have hs2_pc : s2.pc = 0xDF2C := by rw [hs2.1, hs1_pc]; rfl
  have hs2_ram : s2.ram = s1.ram := hs2.2.1
  have hs2_prg : s2.prg = smbPrg := hs2.2.2.trans hs1_prg
  have hs3 := cpuTick_pure_linear s2 hs2_prg (by rw [hs2_pc]; decide) (hclean 2 (by decide))
    .LDA .axr rfl rfl (by rw [hs2_pc, romByte_df2c]; rfl)
  let s3 := (NesMario.cpuTick.run s2).2
  have hs3_pc : s3.pc = 0xDF2F := by rw [hs3.1, hs2_pc]; rfl
  have hs3_ram : s3.ram = s2.ram := hs3.2.1
  have hs3_prg : s3.prg = smbPrg := hs3.2.2.trans hs2_prg
  -- Tick 3: `$DF2F: STA $0750`
  have hs4 := cpuTick_sta_abw_ram s3 hs3_prg (by rw [hs3_pc]; decide) (by rw [hs3_pc]; decide)
    (by rw [hs3_pc]; decide) (hclean 3 (by decide)) (by rw [hs3_pc]; exact romByte_df2f)
    (by rw [hs3_pc]; change Static.romWordAt 0xDF30 < 0x2000; rw [romWord_df30]; decide)
  let s4 := (NesMario.cpuTick.run s3).2
  have hs4_pc : s4.pc = 0xDF32 := by rw [hs4.1, hs3_pc]; rfl
  have hs4_ram : s4.ram = s1.ram.set! 0x750 s3.a := by
    rw [hs4.2.1, pc_succ 0xDF30 hs3_pc rfl, romWord_df30, hs3_ram, hs2_ram]; rfl
  have hs4_prg : s4.prg = smbPrg := hs4.2.2.1.trans hs3_prg
  have hs4_size : s4.ram.size = 0x800 := by rw [hs4_ram, ByteArray.size_set!, hs1_size]
  -- Tick 4: `$DF32: LDA #$80`
  have hs5 := cpuTick_pure_linear s4 hs4_prg (by rw [hs4_pc]; decide) (hclean 4 (by decide))
    .LDA .imm rfl rfl (by rw [hs4_pc, romByte_df32]; rfl)
  let s5 := (NesMario.cpuTick.run s4).2
  have hs5_pc : s5.pc = 0xDF34 := by rw [hs5.1, hs4_pc]; rfl
  have hs5_ram : s5.ram = s4.ram := hs5.2.1
  have hs5_prg : s5.prg = smbPrg := hs5.2.2.trans hs4_prg
  -- Tick 5: `$DF34: STA $FC`
  have hs6 := cpuTick_sta_zpw s5 hs5_prg (by rw [hs5_pc]; decide) (by rw [hs5_pc]; decide)
    (hclean 5 (by decide)) (by rw [hs5_pc]; exact romByte_df34)
  let s6 := (NesMario.cpuTick.run s5).2
  have hs6_pc : s6.pc = 0xDF36 := by rw [hs6.1, hs5_pc]; rfl
  have hs6_ram : s6.ram = s4.ram.set! 0xFC s5.a := by
    rw [hs6.2.1, pc_succ 0xDF35 hs5_pc rfl, romByte_df35, hs5_ram]; rfl
  have hs6_prg : s6.prg = smbPrg := hs6.2.2.1.trans hs5_prg
  have hs6_size : s6.ram.size = 0x800 := by rw [hs6_ram, ByteArray.size_set!, hs4_size]
  -- Tick 6: `$DF36: LDA #$00`
  have hs7 := cpuTick_lda_imm s6 hs6_prg (by rw [hs6_pc]; decide) (by rw [hs6_pc]; decide)
    (hclean 6 (by decide)) (by rw [hs6_pc]; exact romByte_df36)
  let s7 := (NesMario.cpuTick.run s6).2
  have hs7_pc : s7.pc = 0xDF38 := by rw [hs7.1, hs6_pc]; rfl
  have hs7_ram : s7.ram = s6.ram := hs7.2.1
  have hs7_prg : s7.prg = smbPrg := hs7.2.2.1.trans hs6_prg
  have hs7_a : s7.a = 0 := by rw [hs7.2.2.2.1, pc_succ 0xDF37 hs6_pc rfl, romByte_df37]
  -- Tick 7: `$DF38: STA $0751`
  have hs8 := cpuTick_sta_abw_ram s7 hs7_prg (by rw [hs7_pc]; decide) (by rw [hs7_pc]; decide)
    (by rw [hs7_pc]; decide) (hclean 7 (by decide)) (by rw [hs7_pc]; exact romByte_df38)
    (by rw [hs7_pc]; change Static.romWordAt 0xDF39 < 0x2000; rw [romWord_df39]; decide)
  let s8 := (NesMario.cpuTick.run s7).2
  have hs8_pc : s8.pc = 0xDF3B := by rw [hs8.1, hs7_pc]; rfl
  have hs8_ram : s8.ram = s6.ram.set! 0x751 0 := by
    rw [hs8.2.1, pc_succ 0xDF39 hs7_pc rfl, romWord_df39, hs7_ram, hs7_a]; rfl
  have hs8_prg : s8.prg = smbPrg := hs8.2.2.1.trans hs7_prg
  have hs8_a : s8.a = 0 := hs8.2.2.2.1.trans hs7_a
  have hs8_size : s8.ram.size = 0x800 := by rw [hs8_ram, ByteArray.size_set!, hs6_size]
  -- Tick 8: `$DF3B: STA $0760`
  have hs9 := cpuTick_sta_abw_ram s8 hs8_prg (by rw [hs8_pc]; decide) (by rw [hs8_pc]; decide)
    (by rw [hs8_pc]; decide) (hclean 8 (by decide)) (by rw [hs8_pc]; exact romByte_df3b)
    (by rw [hs8_pc]; change Static.romWordAt 0xDF3C < 0x2000; rw [romWord_df3c]; decide)
  let s9 := (NesMario.cpuTick.run s8).2
  have hs9_pc : s9.pc = 0xDF3E := by rw [hs9.1, hs8_pc]; rfl
  have hs9_ram : s9.ram = s8.ram.set! 0x760 0 := by
    rw [hs9.2.1, pc_succ 0xDF3C hs8_pc rfl, romWord_df3c, hs8_a]; rfl
  have hs9_prg : s9.prg = smbPrg := hs9.2.2.1.trans hs8_prg
  have hs9_a : s9.a = 0 := hs9.2.2.2.1.trans hs8_a
  have hs9_size : s9.ram.size = 0x800 := by rw [hs9_ram, ByteArray.size_set!, hs8_size]
  -- Tick 9: `$DF3E: STA $075C`
  have hs10 := cpuTick_sta_abw_ram s9 hs9_prg (by rw [hs9_pc]; decide) (by rw [hs9_pc]; decide)
    (by rw [hs9_pc]; decide) (hclean 9 (by decide)) (by rw [hs9_pc]; exact romByte_df3e)
    (by rw [hs9_pc]; change Static.romWordAt 0xDF3F < 0x2000; rw [romWord_df3f]; decide)
  let s10 := (NesMario.cpuTick.run s9).2
  have hs10_eq : s10 = tickN 10 n := rfl
  have hs10_ram : s10.ram = s9.ram.set! 0x75c 0 := by
    rw [hs10.2.1, pc_succ 0xDF3F hs9_pc rfl, romWord_df3f, hs9_a]; rfl
  have hs10_size : s10.ram.size = 0x800 := by rw [hs10_ram, ByteArray.size_set!, hs9_size]
  have hw8 : Smb.worldNumber s8.ram = n.y.toNat := by
    rw [hs8_ram]
    change Smb.r8 (s6.ram.set! 0x751 0) 0x75f = _
    rw [r8_set_ne s6.ram 0x751 0x75f 0 (by omega) (by omega) (by decide), hs6_ram,
      r8_set_ne s4.ram 0xFC 0x75f s5.a (by omega) (by omega) (by decide), hs4_ram,
      r8_set_ne s1.ram 0x750 0x75f s3.a (by omega) (by omega) (by decide), hs1_ram]
    exact r8_set_eq n.ram 0x75f n.y (by omega)
  have hw10 : Smb.worldNumber s10.ram = n.y.toNat := by
    rw [hs10_ram]
    change Smb.r8 (s9.ram.set! 0x75c 0) 0x75f = _
    rw [r8_set_ne s9.ram 0x75c 0x75f 0 (by omega) (by omega) (by decide), hs9_ram,
      r8_set_ne s8.ram 0x760 0x75f 0 (by omega) (by omega) (by decide)]
    exact hw8
  have hl10 : Smb.levelNumber s10.ram = 0 := by
    rw [hs10_ram]
    change Smb.r8 (s9.ram.set! 0x75c 0) 0x75c = 0
    rw [r8_set_eq s9.ram 0x75c 0 (by omega)]
    rfl
  have ha10 : Smb.areaNumber s10.ram = 0 := by
    rw [hs10_ram]
    change Smb.r8 (s9.ram.set! 0x75c 0) 0x760 = 0
    rw [r8_set_ne s9.ram 0x75c 0x760 0 (by omega) (by omega) (by decide), hs9_ram]
    exact r8_set_eq s8.ram 0x760 0 (by omega)
  have h1p10 : numPlayers s10.ram = numPlayers n.ram := by
    rw [hs10_ram, numPlayers_set_ne s9.ram 0x75c 0 (by omega) (by omega) (by decide),
      hs9_ram, numPlayers_set_ne s8.ram 0x760 0 (by omega) (by omega) (by decide),
      hs8_ram, numPlayers_set_ne s6.ram 0x751 0 (by omega) (by omega) (by decide),
      hs6_ram, numPlayers_set_ne s4.ram 0xFC s5.a (by omega) (by omega) (by decide),
      hs4_ram, numPlayers_set_ne s1.ram 0x750 s3.a (by omega) (by omega) (by decide),
      hs1_ram, numPlayers_set_ne n.ram 0x75f n.y (by omega) (by omega) (by decide)]
  refine ⟨by rw [← hs10_eq, hs10.1, hs9_pc]; rfl, hs10_size, h1p10, ?_⟩
  rw [← hs10_eq]
  change ramRouteKey s10.ram = _
  simp only [ramRouteKey]
  rw [hw10, hl10, ha10]

/-- `HandlePipeEntry` warp branch yields a graph `.warp*` edge when warp alignment holds. -/
theorem tickN_handlePipeEntry_warp_edge (n : Nes)
    (key : RouteKey) (ptr choice : Nat) (dest : RouteKey)
    (hprg : n.prg = smbPrg) (hsize : n.ram.size = 0x800)
    (hchoice : choice < 3) (hram : machineRouteKey n = key)
    (hptr : ptr ∈ warpPointers key) (hdest : warpDestination key ptr choice = some dest)
    (hworld : n.y.toNat = dest.world) (hlevel : dest.level = 0) (harea : dest.area = 0)
    (hpc : n.pc = 0xDF26) (hclean : BlockClean 10 n) :
    RouteStep (machineRouteKey n) (machineRouteKey (tickN 10 n)) := by
  have hk := tickN_handlePipeEntry_warp_key n hprg hsize hpc hclean
  have hw := routeStep_warp_set n.ram key ptr choice n.y dest hsize hchoice hram hptr hdest
    hworld hlevel harea
  rw [ramRouteKey_world_reset_set n.ram hsize n.y] at hw
  change RouteStep (machineRouteKey n) ⟨n.y.toNat, 0, 0⟩ at hw
  rwa [← hk.2.2.2] at hw

/-- For any valid world register `n.y.toNat < 8`, `HandlePipeEntry` yields `RouteStepOrReset`. -/
theorem tickN_handlePipeEntry_warp_stepOrReset (n : Nes)
    (hprg : n.prg = smbPrg) (hsize : n.ram.size = 0x800) (hy : n.y.toNat < 8)
    (hpc : n.pc = 0xDF26) (hclean : BlockClean 10 n) :
    RouteStepOrReset (machineRouteKey n) (machineRouteKey (tickN 10 n)) := by
  have hk := tickN_handlePipeEntry_warp_key n hprg hsize hpc hclean
  rw [hk.2.2.2]
  exact routeStepOrReset_to_zero_zero (machineRouteKey n) n.y.toNat hy

/-! ## Part D: Sound 1P `FrameRouteInvariant` assembly and path-census bridge -/

/-- Exact specification of the single multi-tick 1P route-writer block inside a frame. -/
inductive OnePlayerBlock (sb : Nes) : Nat → Prop where
  | pipe : sb.pc = 0xB315 → BlockClean 1 sb →
      (machineRouteKey sb).area + 1 < worldSize (machineRouteKey sb).world →
      OnePlayerBlock sb 1
  | nextWorld : sb.pc = 0x846D → BlockClean 5 sb →
      (machineRouteKey sb).level = 3 → (machineRouteKey sb).world + 1 < 8 →
      OnePlayerBlock sb 5
  | goContinue : sb.pc = 0x830E → BlockClean 4 sb →
      Smb.levelNumber sb.ram = 0 → sb.a.toNat < 8 →
      OnePlayerBlock sb 4
  | flagpole : sb.pc = 0xB2FD → BlockClean (nextAreaTicks sb) sb →
      (machineRouteKey sb).level < 3 →
      (machineRouteKey sb).area + 1 < worldSize (machineRouteKey sb).world →
      OnePlayerBlock sb (nextAreaTicks sb)
  | warp : sb.pc = 0xDF26 → BlockClean 10 sb → sb.y.toNat < 8 →
      OnePlayerBlock sb 10
  | initReset (k2 : Nat) : machineRouteKey (tickN k2 sb) = ⟨0, 0, 0⟩ →
      OnePlayerBlock sb k2

/-- Every `OnePlayerBlock` produces a valid `RouteStepOrReset`. -/
theorem onePlayerBlock_routeStepOrReset (sb : Nes) (k2 : Nat)
    (hprg : sb.prg = smbPrg) (hsize : sb.ram.size = 0x800) (hvalid : (machineRouteKey sb).Valid)
    (hb : OnePlayerBlock sb k2) :
    RouteStepOrReset (machineRouteKey sb) (machineRouteKey (tickN k2 sb)) := by
  cases hb with
  | pipe hpc hclean harea =>
    exact Or.inl (tickN_pipe_nextArea sb hprg hsize hvalid harea hpc hclean).2.2.2
  | nextWorld hpc hclean hlevel hworld =>
    exact Or.inl (tickN_nextWorld sb hprg hsize hvalid hlevel hworld hpc hclean).2.2.2
  | goContinue hpc hclean hla ha =>
    exact (tickN_goContinue sb hprg hsize hla ha hpc hclean).2.2.2.2
  | flagpole hpc hclean hlevel harea =>
    exact Or.inl (tickN_nextArea_flagpole sb hprg hsize hvalid hlevel harea hpc hclean).2.2.2
  | warp hpc hclean hy =>
    exact tickN_handlePipeEntry_warp_stepOrReset sb hprg hsize hy hpc hclean
  | initReset _ hk =>
    rw [hk]
    exact routeStepOrReset_to_zero_zero (machineRouteKey sb) 0 (by decide)

/-- Per-frame transition witness in 1P mode: either a route-preserving frame or a single
1P route-writer block `[k1, k1 + k2)` sandwiched between route-preserving segments. -/
def OnePlayerFrameCase (n : Nes) (pad : UInt8) : Prop :=
  (∃ P : Nes → Prop,
    P { n with pad1 := pad } ∧
    (∀ s, P s → P (NesMario.cpuTick.run s).2) ∧
    (∀ s, P s → machineRouteKey (NesMario.cpuTick.run s).2 = machineRouteKey s)) ∨
  (∃ k1 k2 : Nat, k1 + k2 ≤ 200000 ∧
    (∀ i, i < k1 + k2 →
      (tickN i { n with pad1 := pad }).frameReady = false ∧
      ((NesMario.cpuTick.run (tickN i { n with pad1 := pad })).2).frozen = false) ∧
    machineRouteKey (tickN k1 { n with pad1 := pad }) = machineRouteKey n ∧
    (∃ P2 : Nes → Prop,
      P2 (tickN k2 (tickN k1 { n with pad1 := pad })) ∧
      (∀ s, P2 s → P2 (NesMario.cpuTick.run s).2) ∧
      (∀ s, P2 s → machineRouteKey (NesMario.cpuTick.run s).2 = machineRouteKey s)) ∧
    OnePlayerBlock (tickN k1 { n with pad1 := pad }) k2)

/-- Every 1P frame satisfying `OnePlayerFrameCase` satisfies `RouteStepOrReset`. -/
theorem onePlayerFrameCase_routeStepOrReset (n : Nes) (pad : UInt8)
    (hprg : n.prg = smbPrg) (hsize : n.ram.size = 0x800) (hvalid : (machineRouteKey n).Valid)
    (hcase : OnePlayerFrameCase n pad) :
    RouteStepOrReset (machineRouteKey n) (machineRouteKey (NesMario.step pad n)) := by
  rcases hcase with ⟨P, hp, hpres, hroute⟩ | ⟨k1, k2, hlen, hrun, hpre, ⟨P2, hp2, hpres2, hroute2⟩, hb⟩
  · unfold NesMario.step
    have heq : machineRouteKey (NesMario.stepAux pad 200000 { n with pad1 := pad }) =
        machineRouteKey { n with pad1 := pad } :=
      stepAux_routeKey_eq P hpres hroute pad 200000 { n with pad1 := pad } hp
    exact Or.inl (Or.inl heq.symm)
  · let sb := tickN k1 { n with pad1 := pad }
    have hsb_prg : sb.prg = smbPrg := (tickN_prg k1 { n with pad1 := pad }).trans hprg
    have hsb_size : sb.ram.size = 0x800 := (tickN_ram_size k1 { n with pad1 := pad }).trans hsize
    have hsb_valid : (machineRouteKey sb).Valid := by
      change (machineRouteKey (tickN k1 { n with pad1 := pad })).Valid
      rw [hpre]; exact hvalid
    have hblock : RouteStepOrReset (machineRouteKey sb) (machineRouteKey (tickN k2 sb)) :=
      onePlayerBlock_routeStepOrReset sb k2 hsb_prg hsb_size hsb_valid hb
    exact step_block_routeStepOrReset pad k1 k2 n hlen hrun hpre hblock P2 hp2 hpres2 hroute2

/-- Assemble a `FrameRouteInvariant smbBootState` from any 1P frame invariant `Inv`
whose frames satisfy `OnePlayerFrameCase`. -/
def onePlayerFrameRouteInvariant (Inv : Nes → Prop)
    (hboot : Inv smbBootState)
    (hstep : ∀ n p, Inv n → Inv (NesMario.step p n))
    (h1p : ∀ n, Inv n → IsOnePlayer n)
    (hcase : ∀ n p, Inv n → OnePlayerFrameCase n p) :
    FrameRouteInvariant smbBootState where
  inv n := Inv n ∧ IsOnePlayer n ∧ n.prg = smbPrg ∧ n.ram.size = 0x800 ∧ (machineRouteKey n).Valid
  entry_inv := ⟨hboot, smb_boot_isOnePlayer, smb_boot_prg, smb_boot_ram_size, smb_boot_routeKey_valid⟩
  step_inv n p hn := by
    have hr := onePlayerFrameCase_routeStepOrReset n p hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2 (hcase n p hn.1)
    exact ⟨hstep n p hn.1, h1p _ (hstep n p hn.1), by rw [step_prg, hn.2.2.1],
      by rw [step_ram_size, hn.2.2.2.1], routeStepOrReset_valid hn.2.2.2.2 hr⟩
  step_route n p hn :=
    onePlayerFrameCase_routeStepOrReset n p hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2 (hcase n p hn.1)

theorem onePlayer_isOnePlayer (Inv : Nes → Prop)
    (hboot : Inv smbBootState) (hstep : ∀ n p, Inv n → Inv (NesMario.step p n))
    (h1p : ∀ n, Inv n → IsOnePlayer n) (hcase : ∀ n p, Inv n → OnePlayerFrameCase n p)
    (pads : List UInt8) :
    IsOnePlayer (Endgame.run NesMario.step smbBootState pads) :=
  ((onePlayerFrameRouteInvariant Inv hboot hstep h1p hcase).run_inv pads).2.1

theorem onePlayer_walkLaw (Inv : Nes → Prop)
    (hboot : Inv smbBootState) (hstep : ∀ n p, Inv n → Inv (NesMario.step p n))
    (h1p : ∀ n, Inv n → IsOnePlayer n) (hcase : ∀ n p, Inv n → OnePlayerFrameCase n p) :
    MachineRouteWalkLaw smbBootState :=
  (onePlayerFrameRouteInvariant Inv hboot hstep h1p hcase).walkLaw

theorem onePlayer_valid (Inv : Nes → Prop)
    (hboot : Inv smbBootState) (hstep : ∀ n p, Inv n → Inv (NesMario.step p n))
    (h1p : ∀ n, Inv n → IsOnePlayer n) (hcase : ∀ n p, Inv n → OnePlayerFrameCase n p) :
    MachineRouteValid smbBootState :=
  (onePlayerFrameRouteInvariant Inv hboot hstep h1p hcase).valid smb_boot_routeKey_valid

theorem onePlayer_last_segment_mem_routePaths (Inv : Nes → Prop)
    (hboot : Inv smbBootState) (hstep : ∀ n p, Inv n → Inv (NesMario.step p n))
    (h1p : ∀ n, Inv n → IsOnePlayer n) (hcase : ∀ n p, Inv n → OnePlayerFrameCase n p)
    (pads : List UInt8)
    (hfinish : machineRouteKey (Endgame.run NesMario.step smbBootState pads) = ⟨7, 3, 3⟩) :
    ∃ seg start, (splitResets (machineKeyTrace smbBootState pads)).getLast? = some seg ∧
      compressKeys seg ∈ routePathsFrom start :=
  machine_last_segment_mem_routePaths smbBootState pads smb_boot_routeKey_valid
    (onePlayer_walkLaw Inv hboot hstep h1p hcase) hfinish

end NesMario.Bounds

#print axioms NesMario.Bounds.tickN_transposePlayers_1p_skip
#print axioms NesMario.Bounds.tickN_nextArea_flagpole
#print axioms NesMario.Bounds.tickN_nextWorld
#print axioms NesMario.Bounds.tickN_goContinue
#print axioms NesMario.Bounds.tickN_handlePipeEntry_warp_edge
#print axioms NesMario.Bounds.onePlayerFrameRouteInvariant
#print axioms NesMario.Bounds.onePlayer_last_segment_mem_routePaths
