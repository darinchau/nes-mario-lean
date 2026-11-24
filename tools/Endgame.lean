import tools.Gate
import NesMario.Endgame.Axe

/-!
# `endgametool` — the axe end (task B1, `notes/47-endgame-8-4.md`)

* `endgametool room`
  The constants of `NesMario.Endgame`: room entrance `x24`, axe `x24` threshold, the room-level
  frame bound, and the movie's own numbers.

* `endgametool foot RAMDUMP FRAME`
  `footMetatile` / `x24` of a raw RAM dump (`2048` bytes per frame, as written by
  `nesmario replay`), so the Lean geometry can be diffed against `tools/endgame/endstate.py`.

* `endgametool bfs ROM FM2 M` (cycle-exact model) / `bfs-fast` (fast model)
  **Lean re-check of the backward claim.**  Replays the movie from power-on to
  `state_at(17867 - M)`, then exhaustively enumerates every pad sequence of length `1 .. M-1`
  and counts the states with `OperMode = 2` (`Smb.isAxe`).
-/

open NesMario
open NesMario.Endgame
open Smb (isAxe)

/-- Bitmask of one FM2 port field: character `i` selects bit `i` (`R L D U T S B A`). -/
def padOf (field : String) : UInt8 := Id.run do
  let mut m : UInt8 := 0
  let cs := field.toList
  for i in [0:8] do
    if cs.getD i '.' != '.' then
      m := m ||| UInt8.ofNat (1 <<< i)
  return m

/-- Controller-1 pad byte per movie frame, from the body of an FM2 file. -/
def fm2Pads (body : String) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for line in body.splitOn "\n" do
    if line.startsWith "|" then
      let fields := line.splitOn "|"
      match fields with
      | _ :: _cmd :: p1 :: _ => out := out.push (padOf p1)
      | _ => pure ()
  return out

/-- First goal state of the reference movie (`OperMode` first equals 2 at this frame). -/
def axeState : Nat := 17867

/-- Movie frame of the 8-4 final-room control start the room bound is rooted at. -/
def roomControlStart : Nat := 17588

def roomCmd : IO UInt32 := do
  let minFrames := (axeTouchX24 - roomEntryX24 + 639) / 640
  IO.println s!"axeMetatile        = {axeMetatile}"
  IO.println s!"roomEntryX24       = {roomEntryX24}"
  IO.println s!"axeTouchX24        = {axeTouchX24}"
  IO.println s!"gap                = {axeTouchX24 - roomEntryX24}"
  IO.println s!"room lower bound   = {minFrames} frames (theorem `finalRoom_frames_ge`)"
  IO.println s!"movie              = {axeState - roomControlStart} frames from frame {roomControlStart}"
  IO.println s!"slack              = {(axeState - roomControlStart) - minFrames} frames"
  return 0

def framesOf (buf : ByteArray) : List Smb.Ram :=
  let n := buf.size / 0x800
  (List.range n).map fun i => buf.extract (i * 0x800) (i * 0x800 + 0x800)

/-- Dump the parsed pad stream as hex (`pads`), for diffing against `tools/fm2.py`. -/
def padsCmd (fm2P : String) : IO UInt32 := do
  let body ← IO.FS.readFile fm2P
  let pads := fm2Pads body
  let hex := pads.toList.map fun b => String.ofList (Nat.toDigits 16 (b.toNat : Nat))
  IO.println s!"{pads.size} pads"
  IO.println (String.intercalate " " (hex.map fun s => if s.length == 1 then "0" ++ s else s))
  return 0

def footCmd (ramP : String) (frameS : String) : IO UInt32 := do
  let buf ← IO.FS.readBinFile ramP
  let frames := framesOf buf
  let some fr := frameS.toNat? | IO.eprintln s!"bad frame: {frameS}"; return 1
  match frames[fr]? with
  | none => IO.eprintln s!"frame {fr} out of range ({frames.length} frames)"; return 1
  | some ram =>
    let x := Smb.playerXPosition ram
    let y := Smb.playerYPosition ram
    IO.println s!"frame {fr}: x24={x24 ram} page={Smb.playerPageLoc ram} x={x} y={y} \
      footBufferIndex={footBufferIndex x y} footMetatile={footMetatile ram} \
      oper={Smb.operMode ram} world={worldNumber ram} isAxeEnd={isAxeEnd ram}"
    return 0

/-- Replay `frames` movie frames from power-on. -/
def replayTo (σ : Type) [Emu σ] (rom : ByteArray) (pads : ByteArray) (frames : Nat) :
    Except String σ := do
  let mut m ← Emu.boot rom
  for i in [0:frames] do
    let p := if h : i < pads.size then pads[i] else 0
    m := Emu.step p m
    if let some e := Emu.fault m then
      throw s!"frame {i}: fault {e}"
  return m

/-- Exhaustive enumeration of all pad sequences of length `1 .. m-1` from `s0`. -/
def bfsLevels (σ : Type) [Emu σ] (s0 : σ) (m : Nat) : IO Nat := do
  let mut frontier : List σ := [s0]
  let mut total := 0
  for d in [1:m] do
    let mut next : List σ := []
    let mut goals := 0
    let mut xmax := 0
    for s in frontier do
      for p in [0:256] do
        let s' := Emu.step (UInt8.ofNat p) s
        if isAxeEnd (Emu.ram s') then goals := goals + 1 else next := s' :: next
        let u := x24 (Emu.ram s')
        if u > xmax then xmax := u
        total := total + 1
    IO.println s!"  depth {d}/{m - 1}: {frontier.length} states x 256 pads = \
      {frontier.length * 256} expansions, goals={goals}, x24max={xmax}"
    frontier := next
  return total

def bfsRun (σ : Type) [Emu σ] (romP fm2P mS : String) : IO UInt32 := do
  let some m := mS.toNat? | IO.eprintln s!"bad M: {mS}"; return 1
  if m < 2 then IO.eprintln "M must be at least 2"; return 1
  let rom ← IO.FS.readBinFile romP
  let body ← IO.FS.readFile fm2P
  let pads := fm2Pads body
  let root := axeState - m
  IO.println s!"{romP}: {rom.size} bytes; {fm2P}: {pads.size} frames; root = state_at({root}) M={m}"
  match replayTo σ rom pads root with
  | Except.error e => IO.eprintln s!"replay failed: {e}"; return 2
  | Except.ok s0 =>
    let ram0 := Emu.ram s0
    IO.println s!"root: OperMode={Smb.operMode ram0} x24={x24 ram0} \
      footMetatile={footMetatile ram0} world={worldNumber ram0}"
    let t0 ← IO.monoMsNow
    let n ← bfsLevels σ s0 m
    let t1 ← IO.monoMsNow
    IO.println s!"{n} expansions in {t1 - t0} ms"
    return 0

/-- `endgametool bfs` — cycle-exact model. -/
def bfsExact (romP fm2P mS : String) : IO UInt32 := bfsRun NesMario.Nes romP fm2P mS

/-- `endgametool bfs-fast` — fast model. -/
def bfsFast (romP fm2P mS : String) : IO UInt32 := bfsRun NesMario.Fast.Nes romP fm2P mS

def main (args : List String) : IO UInt32 := do
  match args with
  | ["room"] => roomCmd
  | ["foot", ramP, frameS] => footCmd ramP frameS
  | ["pads", fm2P] => padsCmd fm2P
  | ["bfs", romP, fm2P, mS] => bfsExact romP fm2P mS
  | ["bfs-fast", romP, fm2P, mS] => bfsFast romP fm2P mS
  | _ =>
    IO.eprintln "usage: endgametool room"
    IO.eprintln "       endgametool foot RAMDUMP FRAME"
    IO.eprintln "       endgametool pads FM2"
    IO.eprintln "       endgametool bfs|bfs-fast ROM FM2 M"
    return 1
