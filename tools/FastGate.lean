import tools.Gate

/-- Fuzz driver over the fast model. -/
def main (args : List String) : IO UInt32 := gateMain NesMario.Fast.Nes args
