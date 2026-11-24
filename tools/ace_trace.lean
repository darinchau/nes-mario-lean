import NesMario.Nes
open NesMario

/-- FNV-1a 64 over the 2 KiB of CPU RAM, exactly as `NES::trace_ram_hash` in the traced cynes
build, so that a memory divergence can be attributed to a single instruction. -/
def ramHash (n : Nes) : UInt64 :=
  n.ram.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001B3) 0xCBF29CE484222325

/-- One line per instruction, printed before it executes. Field order and meaning match
`tools/cynes_trace/trace.cpp` (which prints the same CPU fields in hex, plus PPU internals).
`TRACE_RAM_HASH=1` adds a trailing `rh=` field to both tracers. -/
def line (f k : Nat) (n : Nes) (hash : Bool) : String :=
  let opc := (readCpu n n.pc).2
  let h := if hash then s!" rh={ramHash n}" else ""
  s!"{f} {k} pc={n.pc.toNat} op={opc.toNat} s={n.p.toNat} sp={n.s.toNat} a={n.a.toNat} x={n.x.toNat} y={n.y.toNat} d={n.dx.toNat},{n.dy.toNat} nmi={n.nmiShould}{h}"

/-- Trace one frame's instructions. `labelBase` shifts the printed frame number. -/
partial def trFrame (n : Nes) (label : Nat) (traced : Bool) (maxk : Nat) (hash : Bool) :
    IO Nes := do
  let mut n := n
  let mut k := 0
  let mut done := false
  while !done && k < 200000 do
    if n.frameReady then
      done := true
    else
      if traced && k < maxk then
        IO.println (line label k n hash)
      n := (cpuTick.run n).2
      if n.frozen then done := true
      k := k + 1
  return n

partial def tr (n : Nes) (pads : ByteArray) (frames : Nat) (f : Nat) (to : Nat) (maxk : Nat)
    (labelBase : Nat) (hash : Bool) : IO Unit := do
  if f >= frames then return
  let pad := pads.get! f
  let n := { n with pad1 := pad }
  let n ← trFrame n (f + labelBase) (f >= to) maxk hash
  let opc := (readCpu n n.pc).2
  let _ := opc
  IO.println s!"END f={f + labelBase} frozen={n.frozen} pc={n.pc.toNat} sp={n.s.toNat} s={n.p.toNat} a={n.a.toNat} x={n.x.toNat} y={n.y.toNat} d={n.dx.toNat},{n.dy.toNat}"
  tr { n with frameReady := false } pads frames (f + 1) to maxk labelBase hash

/-- The boot frame (`power` → one frame with no input → `reset`), traced as frame 0. -/
def bootTraced (rom : ByteArray) : Except String Nes := do
  let n ← power rom
  return n

partial def trBoot (n : Nes) (maxk : Nat) (hash : Bool) : IO Nes := do
  let n ← trFrame n 0 true maxk hash
  IO.println s!"BOOT-END frozen={n.frozen} pc={n.pc.toNat} sp={n.s.toNat} s={n.p.toNat} a={n.a.toNat} x={n.x.toNat} y={n.y.toNat} d={n.dx.toNat},{n.dy.toNat}"
  return n

def main (args : List String) : IO Unit := do
  let rom ← IO.FS.readBinFile args[0]!
  let pads ← IO.FS.readBinFile args[1]!
  let frames := (args[2]!).toNat!
  let to := (args[3]!).toNat!
  let maxk := (args[4]!).toNat!
  let bootMode := args[5]?.getD "0" == "boot"
  let hash ← match ← IO.getEnv "TRACE_RAM_HASH" with
    | some v => pure (v != "0")
    | none => pure false
  match bootTraced rom with
  | .error e => IO.println s!"boot failed: {e}"
  | .ok n0 =>
    if bootMode then
      let n1 ← trBoot n0 maxk hash
      tr (reset { n1 with frameReady := false }) pads frames 0 to maxk 1 hash
    else
      tr (reset (step 0 n0)) pads frames 0 to maxk 0 hash
