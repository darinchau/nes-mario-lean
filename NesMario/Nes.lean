import NesMario.Cpu
/-!
# Frame-level semantics

SMB runs entirely inside the NMI handler: after reset, `Start` initialises and spins in
`EndlessLoop` (`$8057: jmp $8057`). A *frame* is: latch the pad state, take the NMI, and run
until control returns to `EndlessLoop`. This matches cynes `step()` (one PPU frame), as long as
the handler finishes within a frame (no lag); see notes/40-lean-model.md.
-/
namespace NesMario

def endlessLoop : UInt16 := 0x8057

/-- Run instructions until `pc = target` or a fault. `fuel` bounds the instruction count. -/
def runUntil (target : UInt16) : Nat → M Bool
  | 0 => do fault s!"runUntil ${target}: out of fuel"; return false
  | n + 1 => do
    step
    let m ← get
    if m.fault.isSome then return false
    if m.cpu.pc == target then return true
    runUntil target n

/-- Power-on + reset code up to the first `EndlessLoop` iteration. RAM is zero at power on
(matches cynes). -/
def boot (rom : ByteArray) : Except String Machine := do
  let m ← Machine.ofINes rom
  let lo := m.prg.get! 0x7FFC; let hi := m.prg.get! 0x7FFD
  let m := { m with cpu := { pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) } }
  let (_, m) := (runUntil endlessLoop 1000000).run m
  match m.fault with
  | some e => throw e
  | none => return m

/-- One frame with controller-1 state `pad` (bit order A,B,Select,Start,Up,Down,Left,Right
from MSB to LSB, i.e. the order the game shifts them in). -/
def frame (pad : UInt8) : M Unit := do
  modify fun m => { m with pad1 := pad }
  interrupt 0xFFFA false
  let _ ← runUntil endlessLoop 1000000

def runFrames (pads : Array UInt8) (m : Machine) : Machine :=
  pads.foldl (fun m p => if m.fault.isSome then m else ((frame p).run m).2) m

end NesMario
