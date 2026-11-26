import NesMario.Endgame.Room4WaterStep

open NesMario.Room4WaterStep

private def sameMotion (a b : Motion) : Bool :=
  a.sf == b.sf && a.abs == b.abs && a.face == b.face && a.dir == b.dir && a.running == b.running

private def motion (s x f d r : Nat) : Motion :=
  ⟨.ofNat 16 s, .ofNat 8 x, .ofNat 8 f, .ofNat 8 d, .ofNat 8 r⟩

private def check (row : List Nat) : Bool := Id.run do
  let [s,x,f,d,r,pad,filtered,s',x',f',d',r'] := row | return false
  let a := motion s x f d r
  let b := motion s' x' f' d' r'
  if sameMotion a b then return true -- idle witness
  for p in [pad,filtered,0] do
    for k in [:32] do
      let u := Input.mk (.ofNat 8 p) (.ofNat 8 (k%4)) (k.testBit 2) (k.testBit 3) (k.testBit 4) false
      if sameMotion (update a u) b then return true
  return false

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected one trace file"
  let lines ← IO.FS.lines path
  if lines.isEmpty then throw <| IO.userError "empty trace"
  for line in lines do
    let some row := (line.splitOn " ").mapM String.toNat? | throw <| IO.userError line
    unless check row do throw <| IO.userError s!"no modeled path: {line}"
  IO.println s!"{lines.size} distinct transitions admitted by Room4WaterStep.update"
