import tools.Gate

/-- Fuzz driver over the cycle-exact model. -/
def main (args : List String) : IO UInt32 := gateMain NesMario.Nes args
