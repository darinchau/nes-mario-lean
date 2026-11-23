import NesMario
import NesMario.Fast.Model
open NesMario

/-!
# `fasttool` — driver for the fast model (`NesMario/Fast/Model.lean`)

`fasttool replay ROM PADS OUT [CYCFILE]` — pads one byte per frame; writes 2 KiB of RAM per
frame and, optionally, the cumulative CPU cycle count as little-endian u32 per frame.

`fasttool bench` — micro-benchmarks of the per-dot / per-bus-access primitives, used to build
the profile in `notes/34-fast-model.md`. Times are wall clock, min of 3 runs in-process.
-/

@[inline] def u32bytes (c : UInt32) : ByteArray :=
  ByteArray.mk #[c.toUInt8, (c >>> 8).toUInt8, (c >>> 16).toUInt8, (c >>> 24).toUInt8]

def replayMain (args : List String) : IO UInt32 := do
  match args with
  | romP :: padsP :: outP :: rest =>
    let cycP := rest.head?
    let rom ← IO.FS.readBinFile romP
    let pads ← IO.FS.readBinFile padsP
    let m0 ← match NesMario.Fast.boot rom with
      | .ok m => pure m
      | .error e => do IO.eprintln s!"boot failed: {e}"; return 1
    let h ← IO.FS.Handle.mk outP .write
    let hc : Option IO.FS.Handle ← match cycP with
      | some p => some <$> IO.FS.Handle.mk p .write
      | none => pure none
    let mut m := m0
    let t0 ← IO.monoMsNow
    for i in [0:pads.size] do
      m := NesMario.Fast.step (pads.get! i) m
      if let some e := m.fault then
        IO.eprintln s!"frame {i}: fault {e}"; return 2
      h.write m.ram
      if let some hc := hc then
        hc.write (u32bytes m.cyc.toUInt32)
    let t1 ← IO.monoMsNow
    IO.eprintln s!"{pads.size} frames in {t1 - t0} ms, cycles {m.cyc}"
    IO.eprintln s!"visible lines: {m.nFastLine} skipped (fast), {m.nSlowLine} exact"
    return 0
  | _ => IO.eprintln "usage: fasttool replay ROM PADS OUT [CYCFILE]"; return 1

-- ---------------------------------------------------------------- micro-benchmarks

def loopTick (n : Nat) (s : NesMario.Fast.Nes) : NesMario.Fast.Nes := Id.run do
  let mut s := s
  for _ in [0:n] do
    s := NesMario.Fast.Ppu.tick s
  return s

def loopBusRead (n : Nat) (s : NesMario.Fast.Nes) : NesMario.Fast.Nes := Id.run do
  let mut s := s
  for _ in [0:n] do
    s := (NesMario.Fast.busRead s 0x0010).1
  return s

def loopRawDummy (n : Nat) (s : NesMario.Fast.Nes) : NesMario.Fast.Nes := Id.run do
  let mut s := s
  for _ in [0:n] do
    s := NesMario.Fast.rawDummy s
  return s

def loopInstr (n : Nat) (s : NesMario.Fast.Nes) : NesMario.Fast.Nes := Id.run do
  let mut s := s
  for _ in [0:n] do
    s := (NesMario.Fast.cpuTick.run s).2
  return s

def loopBare (n : Nat) : Nat := Id.run do
  let mut acc := 0
  for _ in [0:n] do
    acc := acc + 1
  return acc

def benchMain : IO UInt32 := do
  let rom ← IO.FS.readBinFile "super-mario.nes"
  let st ← match NesMario.Fast.boot rom with
    | .ok m => pure m
    | .error e => do IO.eprintln s!"boot failed: {e}"; return 1
  -- one rendered frame of dots, and an idle one (drawing disabled: `rend := false`)
  let vis := { st with rend := true, rendDelayed := true, dy := 100, dx := 0 }
  let idle := { vis with rend := false, rendDelayed := false }
  let timeIt (name : String) (n : Nat) (f : Nat → Nat) : IO Unit := do
    let mut best := 0
    let mut acc := 0
    for _ in [0:3] do
      let t0 ← IO.monoNanosNow
      acc := f n
      let t1 ← IO.monoNanosNow
      let d := t1 - t0
      if best == 0 || d < best then best := d
    IO.println s!"{name} {best.toFloat / n.toFloat} ns/op (acc {acc})"
  let n := 2000000
  timeIt "bare-loop   " n (fun n => loopBare n)
  timeIt "ppu-tick    " n (fun n => (loopTick n vis).dx.toNat)
  timeIt "bus-read-ram" n (fun n => (loopBusRead n vis).dx.toNat)
  timeIt "raw-dummy   " n (fun n => (loopRawDummy n vis).dx.toNat)
  timeIt "cpu-instr   " n (fun n => (loopInstr n st).cyc)
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "replay" :: rest => replayMain rest
  | ["bench"] => benchMain
  | _ => IO.eprintln "usage: fasttool (replay ROM PADS OUT [CYCFILE] | bench)"; return 1
