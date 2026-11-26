/-
  `allgate` — builds iff the whole `NesMario` library typechecks.

  It imports `NesMario.All`, the aggregator.  Because it is a default target, a plain
  `lake build` now typechecks every module, including ones no other file imports.
-/
import NesMario.All

def main : IO UInt32 := do
  IO.println "allgate: NesMario.All (every module) typechecks"
  return 0
