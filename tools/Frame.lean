import NesMario.Frame
/-!
# `frametool` — frame-boundary instrumentation and abstraction diff-testing

Subcommands (all input/output paths are plain files):

* `frames ROM PADS CSV`
  Replay `PADS` (1 byte/frame) from `boot` and write one CSV row per frame boundary: CPU registers,
  PPU dot/registers, NMI latch, PPU latches, `FrameCounter`, and the step trace of the frame.

* `abscheck ROM PADS SAMPLES OUT HORIZON [--ablate=all|a,b,c] [--lo=N] [--hi=N] [--seqs=6]`
  Replay the TAS once; at every boundary whose frame index is listed in `SAMPLES`, run the true
  state and `concretize (abs s)` forward `HORIZON` frames under (seq 0) the TAS inputs and
  (seqs 1..) independent pseudo-random inputs, comparing RAM after every frame.  `--ablate`
  overwrites the named fields of the concretized machine with canonical values, which is what
  "not carrying that field in `GameState`" amounts to.
-/
open NesMario

/-- `Handle.write` takes bytes in this Lean version. -/
def w (h : IO.FS.Handle) (s : String) : IO Unit := h.write s.toUTF8

def u8s (b : UInt8) : String := toString b.toNat
def u16s (b : UInt16) : String := toString b.toNat
def bs (b : Bool) : String := if b then "1" else "0"

/-- Canonical ("invented") value for a field that the abstraction does not carry. -/
def ablate1 (name : String) (n : Nes) : Nes :=
  match name with
  | "oam" => { n with oam := zeros 0x100 }
  | "vram" => { n with vram := zeros 0x800 }
  | "pal" => { n with pal := zeros 0x20 }
  | "a" => { n with a := 0 }
  | "x" => { n with x := 0 }
  | "y" => { n with y := 0 }
  | "s" => { n with s := 0xFD }
  | "p" => { n with p := Flag.I }
  | "pc" => { n with pc := 0x8057 }
  | "nmiLine" => { n with nmiLine := false }
  | "nmiEdge" => { n with nmiEdge := false }
  | "nmiDelay" => { n with nmiDelay := false }
  | "nmiShould" => { n with nmiShould := false }
  | "openBus" => { n with openBus := 0 }
  | "sh1" => { n with sh1 := 0 }
  | "sh2" => { n with sh2 := 0 }
  | "apuLatch" => { n with apuLatch := false }
  | "dmaPending" => { n with dmaPending := false }
  | "dmaPage" => { n with dmaPage := 2 }
  | "dx" => { n with dx := 241 }
  | "dy" => { n with dy := 241 }
  | "vblank" => { n with vblank := true }
  | "zeroHit" => { n with zeroHit := false }
  | "overflow" => { n with overflow := false }
  | "preventVbl" => { n with preventVbl := false }
  | "nmiEnable" => { n with nmiEnable := true }
  | "rend" => { n with rend := true }
  | "rendDelayed" => { n with rendDelayed := n.rend }
  | "oddLatch" => { n with oddLatch := false }
  | "incMode" => { n with incMode := true }
  | "fgTable" => { n with fgTable := false }
  | "bgTable" => { n with bgTable := false }
  | "fgLarge" => { n with fgLarge := false }
  | "gray" => { n with gray := false }
  | "bgLeft" => { n with bgLeft := true }
  | "fgLeft" => { n with fgLeft := true }
  | "bgOn" => { n with bgOn := true }
  | "fgOn" => { n with fgOn := true }
  | "emph" => { n with emph := 0 }
  | "w" => { n with w := false }
  | "t" => { n with t := 0 }
  | "v" => { n with v := 0 }
  | "dv" => { n with dv := 0 }
  | "fineX" => { n with fineX := 0 }
  | "wrDelay" => { n with wrDelay := 0 }
  | "rdDelay" => { n with rdDelay := 0 }
  | "buf" => { n with buf := 0 }
  | "decay" => { n with decay := 0 }
  | "dc0" => { n with dc0 := 0 }
  | "dc1" => { n with dc1 := 0 }
  | "dc2" => { n with dc2 := 0 }
  | "oamPtr" => { n with oamPtr := 0 }
  -- PPU pixel pipeline (carried by `GameState` since the L5 stage-1 close: the ablation here is
  -- "what would happen if the pipeline were *not* carried", i.e. canonicalised at the boundary).
  | "bd0" => { n with bd0 := 0 }
  | "bd1" => { n with bd1 := 0 }
  | "bd2" => { n with bd2 := 0 }
  | "bd3" => { n with bd3 := 0 }
  | "bs0" => { n with bs0 := 0 }
  | "bs1" => { n with bs1 := 0 }
  | "bs2" => { n with bs2 := 0 }
  | "bs3" => { n with bs3 := 0 }
  | "fgData" => { n with fgData := zeros 0x20 }
  | "fgSh" => { n with fgSh := zeros 0x10 }
  | "fgAttr" => { n with fgAttr := zeros 8 }
  | "fgPos" => { n with fgPos := zeros 8 }
  | "fgDp" => { n with fgDp := 0 }
  | "fgCount" => { n with fgCount := 0 }
  | "fgCountNext" => { n with fgCountNext := 0 }
  | "fgRdDelay" => { n with fgRdDelay := 0 }
  | "fgAddr" => { n with fgAddr := 0 }
  | "zeroLine" => { n with zeroLine := false }
  | "zeroShould" => { n with zeroShould := false }
  | "evalStep" => { n with evalStep := 0 }
  | _ => n

/-- Every field name `ablate` understands, i.e. every non-RAM field of `GameState`. -/
def allAblations : List String :=
  ["oam", "vram", "pal", "a", "x", "y", "s", "p", "pc", "nmiLine", "nmiEdge", "nmiDelay",
   "nmiShould", "openBus", "sh1", "sh2", "apuLatch", "dmaPending", "dmaPage", "dx", "dy",
   "vblank", "zeroHit", "overflow", "preventVbl", "nmiEnable", "rend", "rendDelayed", "oddLatch",
   "incMode", "fgTable", "bgTable", "fgLarge", "gray", "bgLeft", "fgLeft", "bgOn", "fgOn", "emph",
   "w", "t", "v", "dv", "fineX", "wrDelay", "rdDelay", "buf", "decay", "dc0", "dc1", "dc2",
   "oamPtr", "bd0", "bd1", "bd2", "bd3", "bs0", "bs1", "bs2", "bs3", "fgData", "fgSh",
   "fgAttr", "fgPos", "fgDp", "fgCount", "fgCountNext", "fgRdDelay", "fgAddr", "zeroLine",
   "zeroShould", "evalStep"]

/-- Ablate one or several fields at once.  A comma-separated name is folded left-to-right, so
`drop:a,x,y` builds a *single* candidate in which all of those fields are canonicalised. -/
def ablate (name : String) (n : Nes) : Nes :=
  (name.splitOn ",").foldl (fun acc x => ablate1 x acc) n

/-- Pseudo-random controller byte, deterministic in the seed (xorshift64\*). -/
def prng (s : UInt64) : UInt64 × UInt8 :=
  let s := s ^^^ (s >>> 12)
  let s := s ^^^ (s <<< 25)
  let s := s ^^^ (s >>> 27)
  (s, ((s * 2685821657736338717) >>> 40).toUInt8)

def ramDiff (a b : ByteArray) : Option (Nat × UInt8 × UInt8) := Id.run do
  for i in [0:0x800] do
    if a.get! i != b.get! i then return some (i, a.get! i, b.get! i)
  return none

def parseFlag (a : String) (name : String) : Option String :=
  let p := "--" ++ name ++ "="
  if a.startsWith p then some ((a.drop p.length).toString) else none

/-- Leading decimal digits of a CSV field ("195:level-start" -> some 195). -/
def leadingNat (s : String) : Option Nat :=
  let ds := s.toList.takeWhile (fun c => c.isDigit)
  if ds.isEmpty then none else String.toNat? (String.ofList ds)

def toNat? (s : String) : Option Nat := s.toNat?

/-- Check one (boundary state, variant, input sequence): run both machines forward `h` frames. -/
def runCheck (rom : ByteArray) (s : Nes) (variant : String) (inputs : Array UInt8) (h : Nat) :
    IO (String × String × String × String × String) := do
  let mut cand ← match concretize rom (abs s) with
    | .ok n => pure n
    | .error e => return ("ERR", "0", "-", "0", e)
  if variant != "" then cand := ablate variant cand
  let mut ref := s
  for j in [0:h] do
    let pad := inputs[j]!
    ref := step pad ref
    cand := step pad cand
    match ramDiff ref.ram cand.ram with
    | some (a, r, c) =>
      return ("DIFF", toString j, toString a, u8s r, u8s c)
    | none =>
      match ref.fault, cand.fault with
      | some _, none => return ("FAULTREF", toString j, "-", "0", "0")
      | none, some e => return ("FAULTCAND", toString j, "-", "0", e)
      | some e1, some e2 => if e1 != e2 then return ("FAULTBOTH", toString j, "-", "0", e2)
      | none, none => pure ()
  return ("OK", "-", "-", "0", "0")

def cmdFrames (rom : ByteArray) (pads : ByteArray) (csvP : String) : IO UInt32 := do
  let m0 ← match boot rom with
    | .ok m => pure m
    | .error e => do IO.eprintln s!"boot failed: {e}"; return 1
  let h ← IO.FS.Handle.mk csvP .write
  w h "k,cyc,pc,a,x,y,s,p,dy,dx,vblank,nmiLine,nmiEdge,nmiDelay,nmiShould,zeroHit,overflow,preventVbl,nmiEnable,rend,rendDelayed,oddLatch,bgOn,fgOn,gray,bgLeft,fgLeft,emph,incMode,fgTable,bgTable,fgLarge,t,v,dv,w,fineX,decay,dc0,dc1,dc2,buf,rdDelay,wrDelay,oamPtr,bd0,bs0,fgDp,fgCount,evalStep,apuLatch,dmaPending,dmaPage,openBus,sh1,sh2,ram09,ram0e,ram75c,ram75f,ram760,ram770,ram772,nInsn,nInNmi,nEndless,nmiTaken,nEntry\n"
  let mut m := m0
  let t0 ← IO.monoMsNow
  for i in [0:pads.size] do
    let (n', tr) := stepFrameTrace (pads.get! i) m
    m := n'
    if let some e := m.fault then
      IO.eprintln s!"frame {i}: fault {e}"; return 2
    let r := m.ram
    w h s!"{i},{m.cyc},{u16s m.pc},{u8s m.a},{u8s m.x},{u8s m.y},{u8s m.s},{u8s m.p},{u16s m.dy},{u16s m.dx},{bs m.vblank},{bs m.nmiLine},{bs m.nmiEdge},{bs m.nmiDelay},{bs m.nmiShould},{bs m.zeroHit},{bs m.overflow},{bs m.preventVbl},{bs m.nmiEnable},{bs m.rend},{bs m.rendDelayed},{bs m.oddLatch},{bs m.bgOn},{bs m.fgOn},{bs m.gray},{bs m.bgLeft},{bs m.fgLeft},{u8s m.emph},{bs m.incMode},{bs m.fgTable},{bs m.bgTable},{bs m.fgLarge},{u16s m.t},{u16s m.v},{u16s m.dv},{bs m.w},{u8s m.fineX},{u8s m.decay},{u8s m.dc0},{u8s m.dc1},{u8s m.dc2},{u8s m.buf},{u8s m.rdDelay},{u8s m.wrDelay},{u8s m.oamPtr},{u8s m.bd0},{u16s m.bs0},{u8s m.fgDp},{u8s m.fgCount},{u8s m.evalStep},{bs m.apuLatch},{bs m.dmaPending},{u8s m.dmaPage},{u8s m.openBus},{u8s m.sh1},{u8s m.sh2},{u8s (r.get! 9)},{u8s (r.get! 0x0e)},{u8s (r.get! 0x75c)},{u8s (r.get! 0x75f)},{u8s (r.get! 0x760)},{u8s (r.get! 0x770)},{u8s (r.get! 0x772)},{tr.nInsn},{tr.nInNmi},{tr.nEndless},{bs tr.nmiTaken},{tr.nEntry}\n"
  let t1 ← IO.monoMsNow
  IO.eprintln s!"{pads.size} frames instrumented in {t1 - t0} ms"
  return 0

def cmdAbsCheck (rom : ByteArray) (pads : ByteArray) (samplesP : String) (outP : String)
    (horizon : Nat) (variants : List String) (lo hi seqs : Nat) : IO UInt32 := do
  let txt ← IO.FS.readFile samplesP
  let mut samples : Array Nat := #[]
  for line in txt.splitOn "\n" do
    let f := (line.splitOn " ").headD ""
    if let some k := leadingNat f then
      if k + horizon < pads.size && k >= lo && k <= hi then samples := samples.push k
  IO.eprintln s!"{samples.size} sample boundaries, horizon {horizon}, {variants.length + 1} variants, {seqs} sequences"
  let m0 ← match boot rom with
    | .ok m => pure m
    | .error e => do IO.eprintln s!"boot failed: {e}"; return 1
  let h ← IO.FS.Handle.mk outP .write
  w h "sample,variant,seq,status,badFrame,badAddr,refVal,candVal,info\n"
  let mut m := m0
  let mut k : Nat := 0
  let mut isSample : Array Bool := Array.replicate pads.size false
  for s in samples do isSample := isSample.set! s true
  let mut rtBad := 0
  let t0 ← IO.monoMsNow
  for i in [0:pads.size] do
    if isSample[i]! then
      -- round-trip check: abs ∘ concretize ∘ abs == abs
      match concretize rom (abs m) with
      | .error e => IO.eprintln s!"sample {i}: concretize failed: {e}"
      | .ok c => if !(abs c == abs m) then
                   rtBad := rtBad + 1
                   w h s!"{i},roundtrip,0,DIFF,-,-,0,0,abs mismatch\n"
      -- input sequences: 0 = TAS, 1..seqs-1 = pseudo-random (seed from the boundary index)
      for q in [0:seqs] do
        let mut inputs : Array UInt8 := #[]
        let mut rs : UInt64 := 0x9E3779B97F4A7C15 + (UInt64.ofNat i) * 0x100000001B3 + (UInt64.ofNat q) * 0x2545F4914F6CDD1D
        for j in [0:horizon] do
          if q == 0 then inputs := inputs.push (pads.get! (i + j))
          else
            let (s', b) := prng rs
            rs := s'
            inputs := inputs.push b
        let (st, bf, ba, rv, cv) ← runCheck rom m "" inputs horizon
        w h s!"{i},none,{q},{st},{bf},{ba},{rv},{cv},\n"
        for v in variants do
          let (st, bf, ba, rv, cv) ← runCheck rom m v inputs horizon
          w h s!"{i},{(v.replace "," "+")},{q},{st},{bf},{ba},{rv},{cv},\n"
      if i % 200 == 0 then IO.eprintln s!"  ... sample {i}"
    m := step (pads.get! i) m
    if let some e := m.fault then
      IO.eprintln s!"frame {i}: fault {e}"; return 2
    k := k + 1
  let t1 ← IO.monoMsNow
  IO.eprintln s!"{k} frames replayed, checks done in {t1 - t0} ms, roundtrip mismatches {rtBad}"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "frames" :: romP :: padsP :: csvP :: _ =>
    cmdFrames (← IO.FS.readBinFile romP) (← IO.FS.readBinFile padsP) csvP
  | "abscheck" :: romP :: padsP :: samplesP :: outP :: rest =>
    let rom ← IO.FS.readBinFile romP
    let pads ← IO.FS.readBinFile padsP
    let mut horizon := 30
    let mut variants : List String := []
    let mut lo := 0
    let mut hi := 1000000
    let mut seqs := 6
    for a in rest do
      if let some v := parseFlag a "horizon" then horizon := (toNat? v).getD 30
      if let some v := parseFlag a "lo" then lo := (toNat? v).getD 0
      if let some v := parseFlag a "hi" then hi := (toNat? v).getD 1000000
      if let some v := parseFlag a "seqs" then seqs := (toNat? v).getD 6
      if let some v := parseFlag a "ablate" then
        variants := if v == "all" then allAblations
          else if v.startsWith "except:" then
            let keep := (v.drop 7).toString.splitOn ","
            allAblations.filter fun x => !keep.contains x
          else if v.startsWith "drop:" then [(v.drop 5).toString]
          else v.splitOn ","
    cmdAbsCheck rom pads samplesP outP horizon variants lo hi seqs
  | _ =>
    IO.eprintln "usage:\n  frametool frames ROM PADS CSV\n  frametool abscheck ROM PADS SAMPLES OUT [--horizon=N] [--ablate=all|a,b] [--lo=N] [--hi=N] [--seqs=N]"
    return 1
