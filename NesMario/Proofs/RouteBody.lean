import NesMario.Proofs.RouteExtra
import NesMario.Proofs.RouteControl
import NesMario.Proofs.RouteRmw
import NesMario.Bounds.RouteFrame

/-!
# Complete guarded instruction-body dispatcher

The ordinary instruction bodies are partitioned into exact route-safe classes.
Only stores and read-modify-writes need an effective-address side condition.
The remaining program-level proof is to establish this predicate on decoded
post-boot states; no universal all-state route claim is made.
-/

namespace NesMario.Bounds

open NesMario

/-- A decoded body is covered by one of the exact route-safe fragments. -/
def RouteBodySafe (n : Nes) (mn : Mn) : Prop :=
  RoutePureMn mn = true ∨ RouteBranchMn mn = true ∨ RouteControlMn mn = true ∨
  RouteExtraMn mn = true ∨ mn = .BRK ∨
  (RouteStoreMn mn = true ∧ NonRouteStoreAddr n) ∨
  (RouteRmwMn mn = true ∧ RouteAddressSafe n.ta)

/-- The official 6502 instruction families, including accumulator shift/rotate forms. -/
def OfficialMn : Mn → Bool
  | .ADC | .AND | .ASL | .AAL | .BCC | .BCS | .BEQ | .BIT | .BMI | .BNE | .BPL
  | .BRK | .BVC | .BVS | .CLC | .CLD | .CLI | .CLV | .CMP | .CPX | .CPY
  | .DEC | .DEX | .DEY | .EOR | .INC | .INX | .INY | .JMP | .JSR
  | .LDA | .LDX | .LDY | .LSR | .LAR | .NOP | .ORA | .PHA | .PHP | .PLA | .PLP
  | .ROL | .RAL | .ROR | .RAR | .RTI | .RTS | .SBC | .SEC | .SED | .SEI
  | .STA | .STX | .STY | .TAX | .TAY | .TSX | .TXA | .TXS | .TYA => true
  | _ => false

/-- Official bodies are covered, subject only to store/RMW address side conditions. -/
theorem routeBodySafe_of_official (n : Nes) (mn : Mn) (hoff : OfficialMn mn = true)
    (hstore : RouteStoreMn mn = true → NonRouteStoreAddr n)
    (hrmw : RouteRmwMn mn = true → RouteAddressSafe n.ta) :
    RouteBodySafe n mn := by
  cases mn <;> simp_all [OfficialMn, RouteBodySafe, RoutePureMn, RouteBranchMn,
    RouteControlMn, RouteExtraMn, RouteStoreMn, RouteRmwMn]

/-- Dispatch a guarded body to its exact route proof. -/
theorem execRouteLaw_of_routeBodySafe (n : Nes) (mn : Mn)
    (hsize : n.ram.size = 0x800) (hvalid : (machineRouteKey n).Valid)
    (hsafe : RouteBodySafe n mn) :
    ((NesMario.exec mn).run n).2.ram.size = 0x800 ∧
      RouteStepOrReset (machineRouteKey n)
        (machineRouteKey ((NesMario.exec mn).run n).2) := by
  rcases hsafe with hp | hb | hc | he | hbrk | hs | hr
  · exact execRouteLaw_of_routePure hp n hsize hvalid
  · exact execRouteLaw_of_routeBranch hb n hsize hvalid
  · exact execRouteLaw_of_control hc n hsize hvalid
  · exact execRouteLaw_of_routeExtra he n hsize hvalid
  · subst mn
    have hi := routeInv_exec_BRK n hsize
    exact ⟨hi.1, Or.inl (Or.inl hi.2.symm)⟩
  · exact exec_routeStepOrReset_of_store_nonRoute n mn hs.1 hsize hvalid hs.2
  · have hsize' := (NesMario.exec_ramSize mn n).trans hsize
    exact ⟨hsize', exec_rmw_route n mn hr.1 hsize hr.2⟩

/-- Construct a decode domain from a reachable body-safety proof. -/
def decodeDomain_of_routeBodySafe (rom : ByteArray)
    (hpc : ∀ n : Nes, BootReachable rom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid → n.pc ≥ 0x8000)
    (hsafe : ∀ (n : Nes) (opc : UInt8), DecodeReachable rom n opc →
      n.ram.size = 0x800 → (machineRouteKey n).Valid →
      RouteBodySafe n opTable[opc.toNat]!.fst) :
    RouteDecodeDomain :=
  decodeDomain rom hpc (fun n opc hdec hn hv =>
    execRouteLaw_of_routeBodySafe n opTable[opc.toNat]!.fst hn hv
      (hsafe n opc hdec hn hv))

/-- Fixed-ROM decode construction using official opcodes and explicit address safety. -/
def decodeDomain_of_official (rom : ByteArray)
    (hpc : ∀ n : Nes, BootReachable rom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid → n.pc ≥ 0x8000)
    (hoff : ∀ (n : Nes) (opc : UInt8), DecodeReachable rom n opc →
      OfficialMn opTable[opc.toNat]!.fst = true)
    (hstore : ∀ (n : Nes) (opc : UInt8), DecodeReachable rom n opc →
      RouteStoreMn opTable[opc.toNat]!.fst = true → NonRouteStoreAddr n)
    (hrmw : ∀ (n : Nes) (opc : UInt8), DecodeReachable rom n opc →
      RouteRmwMn opTable[opc.toNat]!.fst = true → RouteAddressSafe n.ta) :
    RouteDecodeDomain :=
  decodeDomain_of_routeBodySafe rom hpc (fun n opc hdec _ _ =>
    routeBodySafe_of_official n _ (hoff n opc hdec)
      (hstore n opc hdec) (hrmw n opc hdec))

/-- The complete guarded fixed-ROM route walk, with only program-specific premises left. -/
theorem boot_machineRouteWalkLaw_of_official
    (hpc : ∀ n : Nes, TickReachable smbRom n → n.ram.size = 0x800 →
      (machineRouteKey n).Valid → n.pc ≥ 0x8000)
    (hoff : ∀ (n : Nes) (opc : UInt8), TickDecodeReachable smbRom n opc →
      OfficialMn opTable[opc.toNat]!.fst = true)
    (hstore : ∀ (n : Nes) (opc : UInt8), TickDecodeReachable smbRom n opc →
      RouteStoreMn opTable[opc.toNat]!.fst = true → NonRouteStoreAddr n)
    (hrmw : ∀ (n : Nes) (opc : UInt8), TickDecodeReachable smbRom n opc →
      RouteRmwMn opTable[opc.toNat]!.fst = true → RouteAddressSafe n.ta)
    (hatomic : MachineRouteAtomic smbBootState) :
    MachineRouteWalkLaw smbBootState := by
  apply boot_machineRouteWalkLaw_of_tickDomain hpc ?_ hatomic
  intro n opc hdec hn hv
  exact execRouteLaw_of_routeBodySafe n opTable[opc.toNat]!.fst hn hv
    (routeBodySafe_of_official n _ (hoff n opc hdec)
      (hstore n opc hdec) (hrmw n opc hdec))

end NesMario.Bounds

#print axioms NesMario.Bounds.execRouteLaw_of_routeBodySafe
#print axioms NesMario.Bounds.decodeDomain_of_routeBodySafe
