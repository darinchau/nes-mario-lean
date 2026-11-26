import NesMario.Nes
import NesMario.Bounds.Scenery
import NesMario.Bounds.Column
open NesMario
open NesMario.Bounds

/-!
`scenerygate`: check `Bounds/Scenery.render` and `Bounds/Parser.mergeValue` against the exact CPU
model over a whole movie.

* at every `RendBBuf $94d3` (entry, before `jsr ProcessAreaData`) the 13 bytes `$06a1..$06ad` must
  equal `render` of the eight header bytes, *unless* `BackloadingFlag $0728` is set (then `$93ff`
  skipped the scenery pass and `$94d3` is not reached from it — it is reached only via the
  fall-through, so this case cannot occur; counted anyway);
* at every `$9503` (the merge's `rts`) the 13 cells of the column `BlockBufferColumnPos $06a0`
  must equal `mergeValue` of `$06a1..$06ad`.

Usage: `lake exe scenerygate ROM PADS [frames]`.
-/

def rb (n : Nes) (a : Nat) : Nat := (n.ram.get! a).toNat

def hdrOf (n : Nes) : Hdr :=
  ⟨rb n 0x742, rb n 0x741, rb n 0x725, rb n 0x726, rb n 0x74E, rb n 0x75F, rb n 0x743, rb n 0x727⟩

def mtBuf (n : Nes) : List Nat := (List.range 13).map fun i => rb n (0x6A1 + i)

/-- Column base of `BlockBufferColumnPos` (`GetBlockBufferAddr $9be1`). -/
def colCells (n : Nes) : List Nat :=
  let c := rb n 0x6A0
  let base := 0x500 + 0xD0 * ((c / 16) % 2) + c % 16
  (List.range 13).map fun r => rb n (base + 16 * r)

def cursorOf (n : Nes) : ColumnCursor := ⟨rb n 0x725, rb n 0x726, rb n 0x6A0⟩

structure Stats where
  pending : Option (Nat × ColumnCursor) := none
  loads : Nat := 0
  advances : Nat := 0
  renders : Nat := 0
  renderBad : Nat := 0
  merges : Nat := 0
  mergeBad : Nat := 0
  outDomain : Nat := 0
  firstBad : Option String := none

partial def runFrame (n : Nes) (f : Nat) (st : Stats) : Nes × Stats := Id.run do
  let mut n := n
  let mut st := st
  let mut k := 0
  while !n.frameReady && !n.frozen && k < 200000 do
    let pc := n.pc.toNat
    if pc == 0x8FF3 || pc == 0x92DB then
      let load := pc == 0x8FF3
      let want := if load then ColumnCursor.load (rb n 0x75B) (rb n 0x752) (rb n 0x751)
        (rb n 0x71C) (rb n 0x726) else (cursorOf n).advance
      if st.pending.isSome then
        st := { st with firstBad := st.firstBad <|> some s!"overlapping cursor entry f={f}" }
      st := { st with pending := some (if load then 0x9021 else 0x92F6, want) }
    else if pc == 0x9021 || pc == 0x92F6 then
      let got := cursorOf n
      if st.pending != some (pc, got) then
        st := { st with firstBad := st.firstBad <|> some s!"cursor f={f} pc={pc} expected={repr st.pending} got={repr got}" }
      st := { st with
        pending := none
        loads := st.loads + (if pc == 0x9021 then 1 else 0)
        advances := st.advances + (if pc == 0x92F6 then 1 else 0) }
    else if pc == 0x94D3 then
      let h := hdrOf n
      if !(h.bg < 4 && h.fg < 4 && h.page < 128 && h.col < 16 && h.area < 4 && h.terr < 16) then
        st := { st with outDomain := st.outDomain + 1 }
      let got := mtBuf n
      st := { st with renders := st.renders + 1 }
      if render h != some got then
        st := { st with renderBad := st.renderBad + 1,
                        firstBad := st.firstBad <|> some s!"render f={f} hdr={repr h} want={repr (render h)} got={got}" }
    else if pc == 0x9503 then
      let want := (mtBuf n).map mergeValue
      let got := colCells n
      st := { st with merges := st.merges + 1 }
      if want != got then
        st := { st with mergeBad := st.mergeBad + 1,
                        firstBad := st.firstBad <|> some s!"merge f={f} col={rb n 0x6A0} want={want} got={got}" }
    n := (cpuTick.run n).2
    k := k + 1
  if !n.frameReady || n.frozen then
    st := { st with firstBad := st.firstBad <|> some s!"incomplete frame {f} pc={n.pc}" }
  return ({ n with frameReady := false }, st)

def main (args : List String) : IO UInt32 := do
  let rom ← IO.FS.readBinFile args[0]!
  let pads ← IO.FS.readBinFile args[1]!
  let frames := (args[2]?.bind String.toNat?).getD pads.size
  match boot rom with
  | .error e => IO.println s!"boot failed: {e}"; return 2
  | .ok n0 =>
    let mut n := n0
    let mut st : Stats := {}
    for f in [0:min frames pads.size] do
      let (n', st') := runFrame { n with pad1 := pads.get! f } f st
      n := n'
      st := st'
      if st.firstBad.isSome then
        IO.println s!"FAIL {repr st.firstBad}"
        return 1
    IO.println s!"cursor checks     {st.loads} loads  {st.advances} advances"
    IO.println s!"frames            {min frames pads.size}"
    IO.println s!"render checks     {st.renders}  mismatches {st.renderBad}  out-of-domain {st.outDomain}"
    IO.println s!"merge checks      {st.merges}  mismatches {st.mergeBad}"
    if let some s := st.firstBad then IO.println s!"first mismatch    {s}"
    let ok := st.renderBad == 0 && st.mergeBad == 0 && st.outDomain == 0 && st.renders > 0 &&
      st.merges > 0 && st.loads > 0 && st.advances > 0 && st.pending.isNone
    IO.println (if ok then "PASS" else "FAIL")
    return if ok then 0 else 1
