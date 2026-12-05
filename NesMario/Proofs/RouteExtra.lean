import NesMario.Proofs.RouteBranch

/-!
# Additional exact route-safe instruction bodies

Stack operations and absolute/indirect jumps do not write the three route bytes.
The stack address exclusion is proved in `RouteCpu.stack_address_not_route`.
-/

namespace NesMario.Bounds

open NesMario

/-- Stack operations and JMP, which have no route-byte writes. -/
def RouteExtraMn : Mn → Bool
  | .PHA | .PHP | .PLA | .PLP | .JMP => true
  | _ => false

/-- Pulling a stack address changes only the stack pointer. -/
theorem RouteInv.pullS : RouteInv NesMario.pullS := by
  apply RouteInv.modifyGet
  intro n
  rfl

/-- Setting A changes no RAM. -/
theorem RouteInv.setA (v : UInt8) : RouteInv (NesMario.setA v) := by
  apply RouteInv.modify
  intro n
  rfl

/-- Stack/jump bodies preserve route state. -/
theorem routeInv_exec_of_routeExtra (mn : Mn) (h : RouteExtraMn mn = true) :
    RouteInv (NesMario.exec mn) := by
  cases mn <;> simp_all [RouteExtraMn]
  case JMP =>
    simp only [NesMario.exec]
    apply RouteInv.bind RouteInv.get
    intro rm
    apply RouteInv.modify
    intro n
    rfl
  case PHA =>
    simp only [NesMario.exec]
    apply RouteInv.bind RouteInv.get
    intro rm
    apply RouteInv.bind RouteInv.get
    intro s
    exact RouteInv.push s.a
  case PHP =>
    simp only [NesMario.exec]
    apply RouteInv.bind RouteInv.get
    intro rm
    apply RouteInv.bind RouteInv.get
    intro s
    exact RouteInv.push _
  case PLA =>
    simp only [NesMario.exec]
    apply RouteInv.bind RouteInv.get
    intro rm
    apply RouteInv.bind RouteInv.pullS
    intro sp
    apply RouteInv.bind RouteInv.get
    intro s
    apply RouteInv.bind (RouteInv.rd _)
    intro u
    apply RouteInv.bind (RouteInv.rd _)
    intro v
    exact RouteInv.setA v
  case PLP =>
    simp only [NesMario.exec]
    apply RouteInv.bind RouteInv.get
    intro rm
    apply RouteInv.bind RouteInv.pullS
    intro sp
    apply RouteInv.bind RouteInv.get
    intro s
    apply RouteInv.bind (RouteInv.rd _)
    intro u
    apply RouteInv.bind (RouteInv.rd _)
    intro p
    exact RouteInv.modP _

/-- The BRK body changes control flow and stack state, but no route byte. -/
theorem routeInv_exec_BRK : RouteInv (NesMario.exec .BRK) := by
  simp only [NesMario.exec]
  apply RouteInv.bind RouteInv.get
  intro rm
  apply RouteInv.bind (RouteInv.modify (by intro n; rfl))
  intro u0
  apply RouteInv.bind RouteInv.get
  intro pc
  apply RouteInv.bind (RouteInv.push _)
  intro u1
  apply RouteInv.bind (RouteInv.push _)
  intro u2
  apply RouteInv.bind RouteInv.get
  intro s0
  apply RouteInv.bind (RouteInv.modify (by intro n; rfl))
  intro u3
  apply RouteInv.bind RouteInv.get
  intro s1
  apply RouteInv.bind (RouteInv.push _)
  intro u4
  apply RouteInv.bind (RouteInv.modP _)
  intro u5
  apply RouteInv.bind (RouteInv.rd _)
  intro lo
  apply RouteInv.bind (RouteInv.rd _)
  intro hi
  apply RouteInv.modify
  intro n
  rfl

/-- Stack and jump bodies satisfy the exact route law. -/
theorem execRouteLaw_of_routeExtra {mn : Mn} (h : RouteExtraMn mn = true) :
    ExecRouteLaw mn := by
  intro n hn _hv
  have hi := routeInv_exec_of_routeExtra mn h n hn
  exact ⟨hi.1, Or.inl (Or.inl hi.2.symm)⟩

end NesMario.Bounds

#print axioms NesMario.Bounds.routeInv_exec_of_routeExtra
#print axioms NesMario.Bounds.execRouteLaw_of_routeExtra
