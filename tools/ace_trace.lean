import NesMario.Nes
open NesMario

partial def tr (n : Nes) (pads : ByteArray) (frames : Nat) (f : Nat) (to : Nat) (maxk : Nat) : IO Unit := do
  if f >= frames then return
  let pad := pads.get! f
  let mut n := { n with pad1 := pad }
  let mut k := 0
  let mut done := false
  while !done && k < 200000 do
    if n.frameReady then
      done := true
    else
      if f >= to && k < maxk then
        let opc := (readCpu n n.pc).2
        IO.println s!"{f} {k} pc={n.pc.toNat} op={opc.toNat} s={n.p.toNat} sp={n.s.toNat} a={n.a.toNat} x={n.x.toNat} y={n.y.toNat} d={n.dx.toNat},{n.dy.toNat} nmi={n.nmiShould}"
      n := (cpuTick.run n).2
      if n.frozen then done := true
      k := k + 1
  IO.println s!"END f={f} frozen={n.frozen} pc={n.pc.toNat} sp={n.s.toNat} s={n.p.toNat} a={n.a.toNat} x={n.x.toNat} y={n.y.toNat} d={n.dx.toNat},{n.dy.toNat}"
  tr { n with frameReady := false } pads frames (f + 1) to maxk

def main (args : List String) : IO Unit := do
  let rom ← IO.FS.readBinFile args[0]!
  let pads ← IO.FS.readBinFile args[1]!
  let frames := (args[2]!).toNat!
  let to := (args[3]!).toNat!
  let maxk := (args[4]!).toNat!
  match boot rom with
  | .error e => IO.println s!"boot failed: {e}"
  | .ok n0 => tr n0 pads frames 0 to maxk
