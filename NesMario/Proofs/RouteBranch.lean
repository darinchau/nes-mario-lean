import NesMario.Proofs.RouteExec

/-!
# Exact route preservation for conditional branches

Branch bodies can change the program counter and perform dummy reads, but never
write CPU RAM.  This closes the ordinary branch fragment of the instruction law.
-/

namespace NesMario.Bounds

open NesMario

/-- The eight ordinary conditional branch instructions. -/
def RouteBranchMn : Mn → Bool
  | .BCC | .BCS | .BEQ | .BMI | .BNE | .BPL | .BVC | .BVS => true
  | _ => false

/-- Reading a status flag preserves route state. -/
theorem RouteInv.flag (f : UInt8) : RouteInv (NesMario.flag f) := by
  unfold NesMario.flag
  exact RouteInv.bind RouteInv.get (fun n => RouteInv.pure _)

/-- The complete conditional-branch computation preserves route state. -/
theorem RouteInv.branch (cond : Bool) : RouteInv (NesMario.branch cond) := by
  unfold NesMario.branch
  apply RouteInv.ite
  · apply RouteInv.bind RouteInv.get
    intro s
    apply RouteInv.bind (RouteInv.rd _)
    intro u
    apply RouteInv.bind RouteInv.getTa
    intro ta
    apply RouteInv.ite
    · apply RouteInv.bind (RouteInv.rd _)
      intro u'
      apply RouteInv.modify
      intro n
      rfl
    · apply RouteInv.modify
      intro n
      rfl
  · exact RouteInv.pure ()

/-- Conditional branch bodies preserve route state. -/
theorem routeInv_exec_of_routeBranch (mn : Mn) (h : RouteBranchMn mn = true) :
    RouteInv (NesMario.exec mn) := by
  cases mn <;> simp_all [RouteBranchMn]
  all_goals
    unfold NesMario.exec
    apply RouteInv.bind RouteInv.get
    intro rm
    apply RouteInv.bind (RouteInv.flag _)
    intro c
    exact RouteInv.branch _

/-- Conditional branches satisfy the exact instruction-body route law. -/
theorem execRouteLaw_of_routeBranch {mn : Mn} (h : RouteBranchMn mn = true) :
    ExecRouteLaw mn := by
  intro n hn _hv
  have hi := routeInv_exec_of_routeBranch mn h n hn
  refine ⟨hi.1, Or.inl (Or.inl ?_)⟩
  exact hi.2.symm

end NesMario.Bounds

#print axioms NesMario.Bounds.routeInv_exec_of_routeBranch
#print axioms NesMario.Bounds.execRouteLaw_of_routeBranch
