import NesMario.Bounds.RouteCpu
import NesMario.Proofs.GenBus
import NesMario.Proofs.CpuStatus

/-!
# Conservative exact instruction-body route proofs

`RoutePureMn` excludes stores, read-modify-writes, stack writers, and branches.
For the remaining bodies, the exact CPU implementation performs no CPU-RAM write.
This is a semantic reduction, not a claim that every reachable opcode is in this class.
-/

namespace NesMario.Bounds

open NesMario

set_option maxHeartbeats 1000000
set_option maxRecDepth 1000000

/-- Instruction bodies whose exact implementation cannot write CPU RAM. -/
def RoutePureMn : Mn → Bool
  | .STA | .STX | .STY | .SAX | .SHA | .SHX | .SHY | .TAS | .ARR
  | .PLA | .PLP | .LAX | .ANE | .JMP | .RTS | .RTI
  | .ASL | .LSR | .ROL | .ROR | .INC | .DEC | .SLO | .RLA | .SRE | .RRA
  | .DCP | .ISC | .USB | .PHA | .PHP | .JSR | .BRK
  | .BCC | .BCS | .BEQ | .BMI | .BNE | .BPL | .BVC | .BVS => false
  | _ => true

/-- Exact RAM preservation for the conservative pure-body class. -/
theorem exec_ram_of_routePure (mn : Mn) (h : RoutePureMn mn = true) (n : Nes) :
    ((NesMario.exec mn).run n).2.ram = n.ram := by
  cases mn <;> simp_all [RoutePureMn]
  all_goals simp [NesMario.exec, setA, setX, setY, modP, setNZ, setFlag, flag,
    adc, cmp, accOp, aslF, lsrF, rolF, rorF,
    StateT.run, StateT.run_get, StateT.run_bind, StateT.run_pure, StateT.run_modify,
    pureId, bindId, mapId]
  all_goals try rfl
  all_goals try (split <;> rfl)
  all_goals rfl

/-- Pure bodies preserve both the RAM size and projected route key. -/
theorem routeInv_exec_of_routePure {mn : Mn} (h : RoutePureMn mn = true) :
    RouteInv (NesMario.exec mn) := by
  intro n hn
  have hr := exec_ram_of_routePure mn h n
  constructor
  · rw [hr]
    exact hn
  · simp [machineRouteKey, hr]

/-- A pure body is a no-op route step, hence satisfies the exact body law. -/
theorem execRouteLaw_of_routePure {mn : Mn} (h : RoutePureMn mn = true) :
    ExecRouteLaw mn := by
  intro n hn _hv
  have hi := routeInv_exec_of_routePure h n hn
  refine ⟨hi.1, Or.inl (Or.inl ?_)⟩
  exact hi.2.symm

/-- Ordinary store bodies are RAM writes at the decoded address. -/
def RouteStoreMn : Mn → Bool
  | .STA | .STX | .STY | .SAX => true
  | _ => false

/-- The decoded store value for the ordinary store opcodes. -/
def storeRouteValue (mn : Mn) (n : Nes) : UInt8 :=
  match mn with
  | .STA => n.a
  | .STX => n.x
  | .STY => n.y
  | _ => n.a &&& n.x

/-- Exact ordinary store bodies use the effective address in `ta`. -/
theorem exec_ram_STA_exact (n : Nes) :
    ((NesMario.exec .STA).run n).2.ram = (NesMario.rawWrite n n.ta n.a).ram := by
  change (NesMario.rawWrite n n.ta n.a).ram = _
  rfl

theorem exec_ram_STX_exact (n : Nes) :
    ((NesMario.exec .STX).run n).2.ram = (NesMario.rawWrite n n.ta n.x).ram := by
  change (NesMario.rawWrite n n.ta n.x).ram = _
  rfl

theorem exec_ram_STY_exact (n : Nes) :
    ((NesMario.exec .STY).run n).2.ram = (NesMario.rawWrite n n.ta n.y).ram := by
  change (NesMario.rawWrite n n.ta n.y).ram = _
  rfl

theorem exec_ram_SAX_exact (n : Nes) :
    ((NesMario.exec .SAX).run n).2.ram =
      (NesMario.rawWrite n n.ta (n.a &&& n.x)).ram := by
  change (NesMario.rawWrite n n.ta (n.a &&& n.x)).ram = _
  rfl

/-- Ordinary stores preserve RAM size and change at most one route-visible byte. -/
theorem exec_ram_store_of_routeStore (n : Nes) (mn : Mn)
    (h : RouteStoreMn mn = true) :
    ((NesMario.exec mn).run n).2.ram =
      (NesMario.rawWrite n n.ta (storeRouteValue mn n)).ram := by
  cases mn <;> simp only [RouteStoreMn] at h
  all_goals try { exact (Bool.false_eq_true.mp h).elim }
  case STA => exact exec_ram_STA_exact n
  case STX => exact exec_ram_STX_exact n
  case STY => exact exec_ram_STY_exact n
  case SAX => exact exec_ram_SAX_exact n

/-- An effective store address outside the world/level/area bytes. -/
def NonRouteStoreAddr (n : Nes) : Prop :=
  ¬ (n.ta < 0x2000 ∧
    ((n.ta &&& 0x7ff).toNat = 0x75c ∨
     (n.ta &&& 0x7ff).toNat = 0x75f ∨
     (n.ta &&& 0x7ff).toNat = 0x760))

/-- A store outside route bytes preserves the route projection. -/
theorem routeStep_store_of_nonRoute (n : Nes)
    (mn : Mn) (h : RouteStoreMn mn = true)
    (hsize : n.ram.size = 0x800) (hnot : NonRouteStoreAddr n) :
    RouteStep (machineRouteKey n)
      (machineRouteKey ((NesMario.exec mn).run n).2) := by
  have hram : ((NesMario.exec mn).run n).2.ram =
      (NesMario.rawWrite n n.ta (storeRouteValue mn n)).ram :=
    exec_ram_store_of_routeStore n mn h
  have hraw := routeStep_rawWrite_of_not_route n n.ta
    (storeRouteValue mn n) hsize hnot
  simpa only [machineRouteKey, hram] using hraw

/-- A non-route store satisfies the exact CPU-body route law. -/
theorem exec_routeStepOrReset_of_store_nonRoute (n : Nes)
    (mn : Mn) (h : RouteStoreMn mn = true) (hsize : n.ram.size = 0x800)
    (_hvalid : (machineRouteKey n).Valid) (hnot : NonRouteStoreAddr n) :
    ((NesMario.exec mn).run n).2.ram.size = 0x800 ∧
      RouteStepOrReset (machineRouteKey n)
        (machineRouteKey ((NesMario.exec mn).run n).2) := by
  have hram := exec_ram_store_of_routeStore n mn h
  refine ⟨?_, Or.inl ?_⟩
  · rw [hram]
    exact (rawWrite_ram_size n n.ta (storeRouteValue mn n)).trans hsize
  · exact routeStep_store_of_nonRoute n mn h hsize hnot

/-- Post-boot CPU transport for the verified pure-body fragment.  This is not yet
    a complete program instruction law. -/
theorem boot_cpuTick_routeStepOrReset_pure (rom : ByteArray)
    (hpc : ∀ n : Nes, BootReachable rom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid → n.pc ≥ 0x8000)
    (hop : ∀ (n : Nes) (opc : UInt8), DecodeReachable rom n opc →
      n.ram.size = 0x800 → (machineRouteKey n).Valid →
      RoutePureMn opTable[opc.toNat]!.fst = true) :
    ∀ n : Nes, BootReachable rom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid →
      RouteStepOrReset (machineRouteKey n)
        (machineRouteKey ((NesMario.cpuTick).run n).2) := by
  apply boot_cpuTick_routeStepOrReset rom hpc
  intro n opc hdec hn hv
  exact execRouteLaw_of_routePure (hop n opc hdec hn hv) n hn hv

end NesMario.Bounds
