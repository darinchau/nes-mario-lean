import NesMario.Bounds.RouteGraph
import NesMario.Bounds.Coverage

/-!
# Finite route paths to machine duration cases

A path census alone is not a lower bound.  This module supplies the final
composition step: a lower bound for every listed path becomes a finite machine
route case, and coverage of all finishing traces yields the route floor.
-/

namespace NesMario.Bounds

/-- Build one machine case for each listed graph path, using its supplied duration bound. -/
def pathRouteCases (entry : Nes) (paths : List (List RouteKey))
    (bound : List RouteKey → Nat)
    (lower : ∀ path pads, machineRouteTrace entry pads = path →
      machineFinished entry pads → bound path ≤ pads.length) :
    List (MachineRouteCase entry) :=
  paths.map (fun path => pathRouteCase entry path (bound path) (lower path))

/-- If every finishing compressed trace is listed, the path cases cover all finishing runs. -/
theorem pathRouteCases_coverage (entry : Nes) (paths : List (List RouteKey))
    (bound : List RouteKey → Nat)
    (lower : ∀ path pads, machineRouteTrace entry pads = path →
      machineFinished entry pads → bound path ≤ pads.length)
    (hcover : GraphTraceCoverage entry paths) :
    RouteCoverage (pathRouteCases entry paths bound lower) := by
  intro pads hfinished
  have hp := (hcover pads hfinished).1
  refine ⟨pathRouteCase entry (machineRouteTrace entry pads)
    (bound (machineRouteTrace entry pads)) (lower _), ?_, ?_⟩
  · exact List.mem_map.mpr ⟨machineRouteTrace entry pads, hp, rfl⟩
  · rfl

/-- The finite path floor bounds every covered finishing input list. -/
theorem pathRouteCases_floor (entry : Nes) (paths : List (List RouteKey))
    (bound : List RouteKey → Nat)
    (lower : ∀ path pads, machineRouteTrace entry pads = path →
      machineFinished entry pads → bound path ≤ pads.length)
    (hcover : GraphTraceCoverage entry paths)
    {pads : List UInt8} (hfinished : machineFinished entry pads) :
    routeFloor (pathRouteCases entry paths bound lower) ≤ pads.length :=
  routeFloor_le_duration (pathRouteCases_coverage entry paths bound lower hcover) hfinished

end NesMario.Bounds

#print axioms NesMario.Bounds.pathRouteCases_coverage
#print axioms NesMario.Bounds.pathRouteCases_floor
