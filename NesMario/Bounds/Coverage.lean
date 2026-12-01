import NesMario.Endgame.Axe
import NesMario.Nes

/-!
# Route coverage and alternative lower bounds

The assembled route theorem bounds a *decomposed* run.  It does not show that every
finishing controller sequence has that decomposition.  This file supplies the missing
composition layer without making that canonicity assumption.

A `RouteCase` is one route class: a predicate identifying the class and a lower bound proved
for members of that class.  `RouteCoverage` says that every finishing run belongs to at least
one listed case.  Different cases may have different bounds; the bound available for an
arbitrary finishing run is the minimum of all case bounds.

The machine-facing definitions below use finite lists of P1 bytes and the checked world-8
axe predicate.  They intentionally do not claim anything about power-on setup, P2 input,
sub-frame input, or a total `finishFrame` function.  Those are separate interface obligations.
-/

namespace NesMario.Bounds

universe u

variable {α : Type u}

/-- One route class and its proved duration bound.  `lower` is required only for finishing
runs, so non-finishing or malformed runs need not be assigned a fictitious duration. -/
structure RouteCase (α : Type u) (duration : α → Nat) (finished : α → Prop) where
  name : String
  holds : α → Prop
  bound : Nat
  lower : ∀ r, holds r → finished r → bound ≤ duration r

/-- Every finishing run is covered by at least one route case.  This is the explicit
replacement for a universal `hK` route-canonicity premise. -/
def RouteCoverage {duration : α → Nat} {finished : α → Prop}
    (cases : List (RouteCase α duration finished)) : Prop :=
  ∀ r, finished r → ∃ c, c ∈ cases ∧ c.holds r

/-- The uniform bound supplied by a finite collection of route cases.  Empty coverage gives
zero; an empty case list can still be sound when no run finishes. -/
def routeFloor {duration : α → Nat} {finished : α → Prop} :
    List (RouteCase α duration finished) → Nat
  | [] => 0
  | c :: cs => min c.bound (routeFloor cs)

@[simp] theorem routeFloor_nil {duration : α → Nat} {finished : α → Prop} :
    routeFloor ([] : List (RouteCase α duration finished)) = 0 := rfl

@[simp] theorem routeFloor_cons {duration : α → Nat} {finished : α → Prop}
    (c : RouteCase α duration finished) (cs : List (RouteCase α duration finished)) :
    routeFloor (c :: cs) = min c.bound (routeFloor cs) := rfl

/-- The floor is no larger than every individual case bound. -/
theorem routeFloor_le_case {duration : α → Nat} {finished : α → Prop}
    {cases : List (RouteCase α duration finished)} {c : RouteCase α duration finished}
    (hc : c ∈ cases) : routeFloor cases ≤ c.bound := by
  induction cases with
  | nil => simp at hc
  | cons d ds ih =>
    rw [routeFloor_cons]
    rcases List.mem_cons.mp hc with h | h
    · cases h
      exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih h)

/-- Adding an alternative route case preserves coverage. -/
theorem RouteCoverage.cons {duration : α → Nat} {finished : α → Prop}
    (c : RouteCase α duration finished) {cases : List (RouteCase α duration finished)}
    (hcov : RouteCoverage cases) : RouteCoverage (c :: cases) := by
  intro r hr
  obtain ⟨d, hd, hdr⟩ := hcov r hr
  exact ⟨d, List.mem_cons_of_mem _ hd, hdr⟩

/-- Appending more alternatives preserves any existing coverage proof. -/
theorem RouteCoverage.append {duration : α → Nat} {finished : α → Prop}
    {left right : List (RouteCase α duration finished)}
    (hcov : RouteCoverage left) : RouteCoverage (left ++ right) := by
  intro r hr
  obtain ⟨c, hc, hcr⟩ := hcov r hr
  exact ⟨c, List.mem_append_left _ hc, hcr⟩

/-- A single case gives coverage when its predicate contains every finishing run. -/
theorem routeCoverage_singleton {duration : α → Nat} {finished : α → Prop}
    (c : RouteCase α duration finished)
    (h : ∀ r, finished r → c.holds r) : RouteCoverage [c] := by
  intro r hr
  exact ⟨c, List.mem_singleton_self _, h r hr⟩

/-- Coverage gives a bound for whichever case contains the current finishing run. -/
theorem exists_case_bound {duration : α → Nat} {finished : α → Prop}
    {cases : List (RouteCase α duration finished)} (hcov : RouteCoverage cases)
    {r : α} (hr : finished r) :
    ∃ c, c ∈ cases ∧ c.holds r ∧ c.bound ≤ duration r := by
  obtain ⟨c, hc, hcr⟩ := hcov r hr
  exact ⟨c, hc, hcr, c.lower r hcr hr⟩

/-- The minimum of all case bounds is a lower bound for every covered finishing run. -/
theorem routeFloor_le_duration {duration : α → Nat} {finished : α → Prop}
    {cases : List (RouteCase α duration finished)} (hcov : RouteCoverage cases)
    {r : α} (hr : finished r) : routeFloor cases ≤ duration r := by
  obtain ⟨c, hc, _, hbound⟩ := exists_case_bound hcov hr
  exact Nat.le_trans (routeFloor_le_case hc) hbound

/-! ## Machine specialization -/

/-- A finite P1 input prefix reaches the strict RTA end predicate. -/
def machineFinished (entry : Nes) (pads : List UInt8) : Prop :=
  Endgame.isAxeEnd (Nes.ram (Endgame.run NesMario.step entry pads)) = true

/-- A route case for the exact machine, with duration equal to the number of P1 frame inputs. -/
abbrev MachineRouteCase (entry : Nes) :=
  RouteCase (List UInt8) List.length (machineFinished entry)

/-- Route coverage for all finite P1 input prefixes that reach the world-8 axe predicate. -/
def MachineRouteCoverage (entry : Nes) (cases : List (MachineRouteCase entry)) : Prop :=
  RouteCoverage cases

/-- Construct a machine case from a lower bound stated directly for its input predicate. -/
def machineRouteCase (entry : Nes) (name : String) (holds : List UInt8 → Prop) (bound : Nat)
    (lower : ∀ pads, holds pads → machineFinished entry pads → bound ≤ pads.length) :
    MachineRouteCase entry :=
  { name, holds, bound, lower }

/-- **Global soundness skeleton.**  If route cases cover every finishing P1 run and their
minimum bound is at least `M`, then no such run reaches the strict axe predicate in fewer than
`M` frame steps.  `M > 0` avoids the special `Nat` subtraction convention at zero in
`AxeEndOptimalFrom`. -/
theorem axeEndOptimal_of_machineRouteCoverage (M : Nat) (entry : Nes)
    {cases : List (MachineRouteCase entry)} (hcov : MachineRouteCoverage entry cases)
    (hfloor : M ≤ routeFloor cases) (hM : 0 < M) :
    Endgame.AxeEndOptimalFrom NesMario.step Nes.ram entry M := by
  intro hreach
  obtain ⟨pads, hlen, hgoal⟩ := hreach
  have hfinished : machineFinished entry pads := hgoal
  have hbound : routeFloor cases ≤ pads.length := routeFloor_le_duration hcov hfinished
  have htarget : M ≤ pads.length := Nat.le_trans hfloor hbound
  omega

/-- The 17,671-frame TAS objective, with route coverage still explicit rather than assumed. -/
theorem tasObjective_of_machineRouteCoverage (entry : Nes)
    {cases : List (MachineRouteCase entry)} (hcov : MachineRouteCoverage entry cases)
    (hfloor : 17671 ≤ routeFloor cases) :
    Endgame.AxeEndOptimalFrom NesMario.step Nes.ram entry 17671 :=
  axeEndOptimal_of_machineRouteCoverage 17671 entry hcov hfloor (by decide)

/-! ## The checked control-to-axe objective -/

/-- RAM snapshots for a finite P1 input prefix, including the entry snapshot at index zero. -/
def machineRams (entry : Nes) : List UInt8 → List Smb.Ram
  | [] => [Nes.ram entry]
  | p :: ps => Nes.ram entry :: machineRams (NesMario.step p entry) ps

@[simp] theorem machineRams_nil (entry : Nes) :
    machineRams entry [] = [Nes.ram entry] := rfl

@[simp] theorem machineRams_cons (entry : Nes) (p : UInt8) (ps : List UInt8) :
    machineRams entry (p :: ps) = Nes.ram entry :: machineRams (NesMario.step p entry) ps := rfl

/-- The trace has one entry snapshot plus one snapshot for each supplied input. -/
theorem machineRams_length (entry : Nes) (pads : List UInt8) :
    (machineRams entry pads).length = pads.length + 1 := by
  induction pads generalizing entry with
  | nil => rfl
  | cons p ps ih =>
    simp only [machineRams_cons, List.length_cons, ih]

/-- The existing checked objective, evaluated on a finite exact-machine trace. -/
def machineObjective (entry : Nes) (pads : List UInt8) : Option Nat :=
  Smb.objective (machineRams entry pads)

/-- A trace has an objective value exactly when it contains both boundary events. -/
def machineObjectiveFinished (entry : Nes) (pads : List UInt8) : Prop :=
  ∃ d, machineObjective entry pads = some d

/-- Total duration view for route cases; the value is used only after `machineObjectiveFinished`. -/
def machineObjectiveDuration (entry : Nes) (pads : List UInt8) : Nat :=
  (machineObjective entry pads).getD 0

/-- A route case whose duration is the checked control-to-axe objective. -/
abbrev MachineObjectiveCase (entry : Nes) :=
  RouteCase (List UInt8) (machineObjectiveDuration entry) (machineObjectiveFinished entry)

/-- Coverage for every finite exact-machine trace with a defined control-to-axe objective. -/
def MachineObjectiveCoverage (entry : Nes) (cases : List (MachineObjectiveCase entry)) : Prop :=
  RouteCoverage cases

/-- Construct an objective-level machine case without hiding its route predicate or lower bound. -/
def machineObjectiveCase (entry : Nes) (name : String) (holds : List UInt8 → Prop) (bound : Nat)
    (lower : ∀ pads, holds pads → machineObjectiveFinished entry pads → bound ≤
      machineObjectiveDuration entry pads) : MachineObjectiveCase entry :=
  { name, holds, bound, lower }

/-- Route coverage implies a lower bound on the actual checked objective value. -/
theorem objective_lower_of_machineObjectiveCoverage (entry : Nes)
    {cases : List (MachineObjectiveCase entry)} (hcov : MachineObjectiveCoverage entry cases)
    {pads : List UInt8} {d : Nat} (hobj : machineObjective entry pads = some d) :
    routeFloor cases ≤ d := by
  have hfinished : machineObjectiveFinished entry pads := ⟨d, hobj⟩
  have hbound := routeFloor_le_duration hcov hfinished
  simpa [machineObjectiveDuration, hobj] using hbound

/-- The target objective bound, with all route alternatives still represented explicitly. -/
theorem tasObjective_lower_of_machineObjectiveCoverage (entry : Nes)
    {cases : List (MachineObjectiveCase entry)} (hcov : MachineObjectiveCoverage entry cases)
    (hfloor : 17671 ≤ routeFloor cases) :
    ∀ pads d, machineObjective entry pads = some d → 17671 ≤ d := by
  intro pads d hobj
  exact Nat.le_trans hfloor (objective_lower_of_machineObjectiveCoverage entry hcov hobj)

end NesMario.Bounds

#print axioms NesMario.Bounds.routeFloor_le_duration
#print axioms NesMario.Bounds.axeEndOptimal_of_machineRouteCoverage
#print axioms NesMario.Bounds.tasObjective_of_machineRouteCoverage
#print axioms NesMario.Bounds.objective_lower_of_machineObjectiveCoverage
#print axioms NesMario.Bounds.tasObjective_lower_of_machineObjectiveCoverage
