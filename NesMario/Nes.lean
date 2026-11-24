import NesMario.Cpu
/-!
# Power-on, reset and frame stepping (cynes `NES::NES`, `NES::reset`, `NES::step`)

Our reference boot recipe (tools/replay.py): power on (with cynes' uninitialised
`PPU::_frame_ready` forced to `false`), `step` once with no input, `reset`, then FM2 frame `i`
is `step i`.
-/
namespace NesMario
open Flag

def vecAt (n : Nes) (a : UInt16) : UInt16 :=
  (n.prg.get! (a - 0x8000).toNat).toUInt16 ||| ((n.prg.get! (a + 1 - 0x8000).toNat).toUInt16 <<< 8)

def dummies (n : Nes) (k : Nat) : Nes := (List.range k).foldl (fun n _ => dummyRead n) n

def power (rom : ByteArray) : Except String Nes := do
  let n ← Nes.ofINes rom
  let n := { n with s := 0xFD, p := I, pc := vecAt n 0xFFFC,
                    dx := 0xFF00, dy := 0xFF00, vblank := true, overflow := true }
  return dummies n 8

/-- `NES::reset` (`src/nes.cpp:46-54`). `PPU::reset` (`src/ppu.cpp:202-244`) also clears the
frame latch that decides whether the pre-render line drops dot 339 (`_latch_cycle = false`), so it
must be reset here as well: leaving it set leaves the odd-frame dot skip one frame out of phase for
the whole run (the boot frame always toggles it once). -/
def reset (n : Nes) : Nes :=
  let n := { n with frozen := false, nmiLine := false, s := n.s - 3, p := n.p ||| I,
                    pc := vecAt n 0xFFFC,
                    dx := 0xFF00, dy := 0xFF00, rend := false, rendDelayed := false,
                    preventVbl := false, incMode := false, fgTable := false, bgTable := false,
                    fgLarge := false, nmiEnable := false, gray := false, bgLeft := false,
                    fgLeft := false, bgOn := false, fgOn := false, emph := 0, w := false,
                    t := 0, v := 0, fineX := 0, wrDelay := 0, rdDelay := 0, buf := 0,
                    oddLatch := false, apuLatch := false }
  let n := rawWrite n 0x4015 0
  let n := rawWrite n 0x4017 0
  dummies n 8

/-- `NES::step` for one frame: run instructions until the PPU reaches dot (241,1).

Written as a plain recursion (instead of the `Id.run do … for … return …` form, whose
`ForInStep` desugaring has no usable equation lemmas) so that the frame loop can be reasoned
about by induction on `fuel`; the semantics are the loop's, iteration for iteration. -/
def stepAux (pad : UInt8) : Nat → Nes → Nes
  | 0, n => n.setFault "step: out of fuel"
  | fuel + 1, n =>
    if n.frameReady then { n with frameReady := false }
    else
      let n := (cpuTick.run n).2
      if n.frozen then n else stepAux pad fuel n

def step (pad : UInt8) (n : Nes) (fuel : Nat := 200000) : Nes := stepAux pad fuel { n with pad1 := pad }

@[simp] theorem stepAux_zero (pad : UInt8) (n : Nes) : stepAux pad 0 n = n.setFault "step: out of fuel" := rfl

@[simp] theorem stepAux_succ (pad : UInt8) (fuel : Nat) (n : Nes) :
    stepAux pad (fuel + 1) n =
      (if n.frameReady then { n with frameReady := false }
       else
         let n := (cpuTick.run n).2
         if n.frozen then n else stepAux pad fuel n) := rfl

@[simp] theorem stepAux_succ_of_frameReady (pad : UInt8) (fuel : Nat) (n : Nes) (h : n.frameReady = true) :
    stepAux pad (fuel + 1) n = { n with frameReady := false } := by
  simp [stepAux_succ, h]

@[simp] theorem stepAux_succ_of_not_frameReady (pad : UInt8) (fuel : Nat) (n : Nes) (h : n.frameReady = false) :
    stepAux pad (fuel + 1) n =
      (let m := (cpuTick.run n).2; if m.frozen then m else stepAux pad fuel m) := by
  simp [stepAux_succ, h]

@[simp] theorem step_eq (pad : UInt8) (n : Nes) (fuel : Nat) :
    step pad n fuel = stepAux pad fuel { n with pad1 := pad } := rfl

def boot (rom : ByteArray) : Except String Nes := do
  let n ← power rom
  return reset (step 0 n)

end NesMario
