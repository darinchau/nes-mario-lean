import NesMario.Smb

/-!
  `smbtool` — command-line front end for `NesMario.Smb`.

  * `smbtool milestones RAMDUMP` — CSV milestone table + the objective line, for a raw RAM dump
    written by `nesmario replay ROM PADS OUT` (2048 bytes of RAM per frame, concatenated).
  * `smbtool objective RAMDUMP` — only the objective line.
  * `smbtool addresses` — the `Smb.addressTable` (ROM labels with their addresses).

  The CSV format is shared with `tools/smb_milestones.py`, which computes the same table from
  cynes RAM: gate G3 of task T3 is a row-for-row diff of the two outputs.
-/

open Smb

/-- Split a concatenated RAM dump into one 2 KiB snapshot per frame. -/
def framesOf (buf : ByteArray) : List Ram :=
  let n := buf.size / 0x800
  (List.range n).map fun i => buf.extract (i * 0x800) (i * 0x800 + 0x800)

/-- The objective line, in the same format as `tools/smb_ram.py`. -/
def objLine (frames : List Ram) : String :=
  match Smb.controlFrame frames, Smb.axeFrame frames, Smb.objective frames with
  | some c, some a, some n => s!"OBJ control={c} axe={a} frames={n}"
  | _, _, _ => "OBJ none"

def milestonesCmd (ramP : String) : IO UInt32 := do
  let buf ← IO.FS.readBinFile ramP
  if buf.size % 0x800 != 0 then
    IO.eprintln s!"{ramP}: size {buf.size} is not a multiple of 2048"
    return 1
  let frames := framesOf buf
  let rows := Smb.milestones frames
  let out := String.intercalate "\n" (Smb.rowHeader :: rows.map Smb.Row.csv) ++ "\n"
  IO.print out
  IO.println (objLine frames)
  IO.eprintln s!"{frames.length} frames"
  return 0

def objectiveCmd (ramP : String) : IO UInt32 := do
  let buf ← IO.FS.readBinFile ramP
  let frames := framesOf buf
  IO.println (objLine frames)
  return 0

/-- `hex4 n` = `n` as four lowercase hex digits (`$0770` style addresses). -/
def hex4 (n : Nat) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (k : Nat) (acc : List Char) : List Char :=
    if k = 0 then acc else go (k / 16) (digits.getD (k % 16) '0' :: acc)
  let ds := go n []
  String.ofList (List.replicate (4 - ds.length) '0' ++ ds)

def addressesCmd : IO UInt32 := do
  for (label, addr) in Smb.addressTable do
    IO.println s!"{label} ${hex4 addr}"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["milestones", ramP] => milestonesCmd ramP
  | ["objective", ramP] => objectiveCmd ramP
  | ["addresses"] => addressesCmd
  | _ =>
    IO.eprintln "usage: smbtool {milestones|objective} RAMDUMP   (RAMDUMP = 2048 bytes per frame)"
    IO.eprintln "       smbtool addresses"
    return 1
