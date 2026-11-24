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
      m := step (pads.get! i) m
      if let some e := m.fault then
        IO.eprintln s!"frame {i}: fault {e}"; return 2
      h.write m.ram
    let t1 ← IO.monoMsNow
    IO.eprintln s!"{pads.size} frames in {t1 - t0} ms, cycles {m.cyc}"
    return 0
  | ["cover", romP, padsP, outP] =>
    let rom ← IO.FS.readBinFile romP
    let pads ← IO.FS.readBinFile padsP
    -- `boot` is `reset (step 0 (power rom))`, so the boot frame's own freeze flag is only visible
    -- before the reset; report it separately (`bootcrashed`) instead of re-deriving it.
    let (bootFrozen, m0) ← match power rom with
      | .error e => do IO.eprintln s!"boot failed: {e}"; return 1
      | .ok n =>
        let n := step 0 n
        pure (n.frozen, reset n)
    let h ← IO.FS.Handle.mk outP .write
    let mut m := m0
    let mut hits := Array.replicate 256 0
    for i in [0:pads.size] do
      let (m', h') := stepTrace (pads.get! i) m hits
      m := m'; hits := h'
      if let some e := m.fault then
        IO.eprintln s!"frame {i}: fault {e}"; return 2
      h.write m.ram
    for i in [0:256] do
      IO.println s!"{i} {hits[i]!}"
    IO.println s!"crashed {if m.frozen then 1 else 0}"
    IO.println s!"bootcrashed {if bootFrozen then 1 else 0}"
    IO.println s!"state {m.pc} {m.a} {m.x} {m.y} {m.s} {m.p}"
    return 0
  | _ => IO.eprintln "usage: nesmario replay ROM PADS OUT | nesmario cover ROM PADS OUT"; return 1
