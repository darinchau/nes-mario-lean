import NesMario
open NesMario

/-- `nesmario replay ROM PADS OUT [skip]`: PADS is one byte per frame (controller 1).
Writes the 2 KiB RAM after each frame to OUT (concatenated). -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["replay", romP, padsP, outP] =>
    let rom ← IO.FS.readBinFile romP
    let pads ← IO.FS.readBinFile padsP
    let m0 ← match boot rom with
      | .ok m => pure m
      | .error e => do IO.eprintln s!"boot failed: {e}"; return 1
    let h ← IO.FS.Handle.mk outP .write
    let mut m := m0
    let t0 ← IO.monoMsNow
    for i in [0:pads.size] do
      m := ((frame (pads.get! i)).run m).2
      if let some e := m.fault then
        IO.eprintln s!"frame {i}: fault {e}"; return 2
      h.write m.ram
    let t1 ← IO.monoMsNow
    IO.eprintln s!"{pads.size} frames in {t1 - t0} ms, cycles {m.cpu.cyc}"
    return 0
  | _ => IO.eprintln "usage: nesmario replay ROM PADS OUT"; return 1
