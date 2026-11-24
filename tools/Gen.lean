import NesMario
import NesMario.Gen.Run
import NesMario.Gen.Micro

/-!
# `gentool` — driver for the code-generated straight-line model (`NesMario/Gen/*`)

Subcommands (all take the ROM and a `pads` file with one byte per frame, the
`nesmario replay` convention):

* `gentool replay ROM PADS OUT [CYCFILE]` — 2 KiB of RAM per frame to `OUT`; with `CYCFILE`, the
  cumulative CPU cycle count (bus accesses) as little-endian u64 per frame. This is the G2/G3
  harness: `OUT` is compared byte-for-byte against cynes `.cache/cynes_ram_*.npy`.
* `gentool exactcycles ROM PADS OUT` — same cycle-count file from the cycle-exact model
  (`NesMario.Nes.step`), in-process, for the G2 cycle-identity check.
* `gentool check ROM PADS [N]` — **in-process** differential test: the generated model and the
  cycle-exact model are run in lockstep, frame by frame, comparing all 2 KiB of RAM *and* the
  per-frame cycle count. Prints the first divergence (frame, address, both values) and exits 1.
  This is the G3 gate (stronger than comparing RAM dumps, since it also catches any change in the
  number of bus cycles).
* `gentool instr ROM PADS N` — instruction-level lockstep of the two models, comparing CPU
  registers + beam position + a few PPU latches after every instruction (debugging aid).
* `gentool bench` — micro-benchmarks of the primitives the generated model is built from.
-/

open NesMario

namespace GenTool

def u64bytes (c : UInt64) : ByteArray :=
  ByteArray.mk #[(c &&& 0xFF).toUInt8, ((c >>> 8) &&& 0xFF).toUInt8,
                 ((c >>> 16) &&& 0xFF).toUInt8, ((c >>> 24) &&& 0xFF).toUInt8,
                 ((c >>> 32) &&& 0xFF).toUInt8, ((c >>> 40) &&& 0xFF).toUInt8,
                 ((c >>> 48) &&& 0xFF).toUInt8, ((c >>> 56) &&& 0xFF).toUInt8]

def bootGen (rom : ByteArray) : IO NesMario.Gen.St := do
  match NesMario.Gen.boot rom with
  | .ok m => pure m
  | .error e => do IO.eprintln s!"gen boot failed: {e}"; IO.Process.exit 3

def bootExact (rom : ByteArray) : IO Nes := do
  match NesMario.boot rom with
  | .ok m => pure m
  | .error e => do IO.eprintln s!"exact boot failed: {e}"; IO.Process.exit 3

def replayMain (args : List String) : IO UInt32 := do
  match args with
  | romP :: padsP :: outP :: rest =>
    let cycP := rest.head?
    let rom ← IO.FS.readBinFile romP
    let pads ← IO.FS.readBinFile padsP
    let mut m ← bootGen rom
    let h ← IO.FS.Handle.mk outP .write
    let hc : Option IO.FS.Handle ← match cycP with
      | some p => some <$> IO.FS.Handle.mk p .write
      | none => pure none
    let t0 ← IO.monoMsNow
    for i in [0:pads.size] do
      m := NesMario.Gen.step (pads.get! i) m
      if let some e := m.fault then
        IO.eprintln s!"frame {i}: fault {e}"; return 2
      h.write m.ram
      if let some hc := hc then hc.write (u64bytes m.cyc)
    let t1 ← IO.monoMsNow
    IO.eprintln s!"{pads.size} frames in {t1 - t0} ms, cycles {m.cyc}"
    IO.eprintln s!"  skip-lines {m.nSkipLine} exact-lines {m.nExactLine} materialisations {m.nMat}"
    return 0
  | _ => IO.eprintln "usage: gentool replay ROM PADS OUT [CYCFILE]"; return 1

def exactCyclesMain (args : List String) : IO UInt32 := do
  match args with
  | romP :: padsP :: outP :: _ =>
    let rom ← IO.FS.readBinFile romP
    let pads ← IO.FS.readBinFile padsP
    let mut m ← bootExact rom
    let h ← IO.FS.Handle.mk outP .write
    for i in [0:pads.size] do
      m := NesMario.step (pads.get! i) m
      h.write (u64bytes m.cyc.toUInt64)
    IO.eprintln s!"{pads.size} frames, cycles {m.cyc}"
    return 0
  | _ => IO.eprintln "usage: gentool exactcycles ROM PADS OUT"; return 1

/-- Field-by-field comparison after an instruction (debugging aid). -/
def cmpInstr (i : Nat) (f : NesMario.Gen.St) (e : Nes) : Option String :=
  let chk {α} [BEq α] [ToString α] (n : String) (a : α) (b : α) : Option String :=
    if a == b then none else some s!"{n}: gen {a} exact {b}"
  chk "a" f.a e.a <|> chk "x" f.x e.x <|> chk "y" f.y e.y <|> chk "s" f.s e.s <|>
  chk "p" f.p e.p <|> chk "pc" f.pc e.pc <|> chk "ta" f.ta e.ta <|>
  chk "dx" f.dx e.dx <|> chk "dy" f.dy e.dy <|> (if f.skip then none else chk "v" f.v e.v) <|>
  chk "t" f.t e.t <|>
  chk "w" f.w e.w <|> chk "nmiLine" f.nmiLine e.nmiLine <|>
  chk "nmiEdge" f.nmiEdge e.nmiEdge <|> chk "nmiDelay" f.nmiDelay e.nmiDelay <|>
  chk "nmiShould" f.nmiShould e.nmiShould <|> chk "vblank" f.vblank e.vblank <|>
  chk "zeroHit" f.zeroHit e.zeroHit <|> chk "overflow" f.overflow e.overflow <|>
  chk "openBus" f.openBus e.openBus <|> chk "sh1" f.sh1 e.sh1 <|>
  chk "frameReady" f.frameReady e.frameReady <|>
  (if f.oamStale || (f.skip && f.rend && f.dy < 240 && f.dx > 65) then none
   else chk "oamPtr" f.oamPtr e.oamPtr) <|>
  chk "decay" f.decay e.decay <|> chk "rdDelay" f.rdDelay e.rdDelay <|>
  chk "wrDelay" f.wrDelay e.wrDelay <|> chk "buf" f.buf e.buf <|>
  chk "cyc" f.cyc e.cyc.toUInt64 <|>
  (if f.ram == e.ram then none else
    let bad := (List.range 0x800).find? (fun j => f.ram.get! j != e.ram.get! j)
    some s!"ram[{bad}] gen {bad.map (f.ram.get! ·)} exact {bad.map (e.ram.get! ·)}")

def instrMain (args : List String) : IO UInt32 := do
  match args with
  | romP :: padsP :: nP :: rest =>
    let rom ← IO.FS.readBinFile romP
    let pads ← IO.FS.readBinFile padsP
    let nmax := (nP.toNat?).getD 1000
    let loI := (rest.head?.bind (·.toNat?)).getD 0
    let hiI := (rest.tail.head?.bind (·.toNat?)).getD loI
    let mut f ← bootGen rom
    let mut e ← bootExact rom
    let mut steps := 0
    let mut hist : List String := []
    for fr in [0:pads.size] do
      f := { f with pad1 := pads.get! fr }
      e := { e with pad1 := pads.get! fr }
      let mut go := true
      while go do
        if steps > nmax then
          IO.println s!"ok: {steps} instructions identical (frame {fr})"; return 0
        if f.frameReady != e.frameReady then
          IO.eprintln s!"frame {fr} instruction {steps}: frameReady gen {f.frameReady} exact {e.frameReady}"
          return 1
        if e.frameReady then
          f := { f with frameReady := false }
          e := { e with frameReady := false }
          go := false
        else
          let o0 := f.prg.get! (f.pc.toNat % 0x8000)
          let o1 := f.prg.get! ((f.pc.toNat + 1) % 0x8000)
          hist := s!"pc{f.pc}:{o0},{o1}" :: hist.take 12
          f := NesMario.Gen.cpuTick f
          e := (NesMario.cpuTick.run e).2
          steps := steps + 1
          if steps >= loI && steps <= hiI then
            IO.println s!"{steps} pc{f.pc} gen d({f.dx},{f.dy}) v{f.v} t{f.t} op{f.oamPtr} r{f.rend} sk{f.skip} st{f.oamStale} msk{f.bgOn||f.fgOn} | ex v{e.v}"
          if hiI != 0 && steps > hiI then return 0
          if let some msg := cmpInstr steps f e then
            IO.eprintln s!"frame {fr} instruction {steps}: {msg}"
            IO.eprintln s!"  trace (oldest first): {hist.reverse}"
            IO.eprintln s!"  gen   pc={f.pc} a={f.a} x={f.x} y={f.y} s={f.s} p={f.p} dx={f.dx} dy={f.dy}"
            IO.eprintln s!"  exact pc={e.pc} a={e.a} x={e.x} y={e.y} s={e.s} p={e.p} dx={e.dx} dy={e.dy}"
            return 1
    IO.println s!"ok: {steps} instructions identical over {pads.size} frames"
    return 0
  | _ => IO.eprintln "usage: gentool instr ROM PADS N"; return 1

def checkMain (args : List String) : IO UInt32 := do
  match args with
  | romP :: padsP :: rest =>
    let frames : Nat := match rest.head? with
      | some s => (s.toNat?).getD 0
      | none => 0
    let rom ← IO.FS.readBinFile romP
    let pads ← IO.FS.readBinFile padsP
    let n := if frames == 0 then pads.size else min frames pads.size
    let mut f ← bootGen rom
    let mut e ← bootExact rom
    let t0 ← IO.monoMsNow
    for i in [0:n] do
      f := NesMario.Gen.step (pads.get! i) f
      e := NesMario.step (pads.get! i) e
      if let some msg := f.fault then
        IO.eprintln s!"frame {i}: gen fault: {msg}"; return 2
      if let some msg := e.fault then
        IO.eprintln s!"frame {i}: exact fault: {msg}"; return 2
      if f.cyc != e.cyc.toUInt64 then
        IO.eprintln s!"frame {i}: CYCLE MISMATCH gen {f.cyc} exact {e.cyc}"; return 1
      if f.ram != e.ram then
        let bad := (List.range 0x800).filter (fun j => f.ram.get! j != e.ram.get! j)
        IO.eprintln s!"frame {i}: RAM MISMATCH at {bad.take 8} (of {bad.length})"
        for j in bad.take 8 do
          IO.eprintln s!"  [{j}] gen {f.ram.get! j} exact {e.ram.get! j}"
        return 1
    let t1 ← IO.monoMsNow
    IO.println s!"OK: {n} frames identical (RAM + cycles = {f.cyc}) in {t1 - t0} ms"
    IO.println s!"  skip-lines {f.nSkipLine} exact-lines {f.nExactLine} materialisations {f.nMat}"
    return 0
  | _ => IO.eprintln "usage: gentool check ROM PADS [N]"; return 1


/-- `fuzz` — G3 harness. Replays `START` frames of `PADS` with the generated model only, then
snapshots the frame-boundary state (T1 `GameState`), reconstructs *both* models from it, and runs
the remaining frames in lockstep comparing all of RAM and the per-frame cycle delta. -/
def fuzzMain (args : List String) : IO UInt32 := do
  match args with
  | romP :: padsP :: startP :: nP :: _ =>
    let rom ← IO.FS.readBinFile romP
    let pads ← IO.FS.readBinFile padsP
    let start := (startP.toNat?).getD 0
    let n := (nP.toNat?).getD 300
    let mut g ← bootGen rom
    for i in [0:start] do
      g := NesMario.Gen.step (pads.get! i) g
      if let some e := g.fault then
        IO.eprintln s!"prefix frame {i}: fault {e}"; return 2
    let gs := NesMario.Gen.absG g
    let f ← match NesMario.Gen.concretizeG rom gs with
      | .ok f => pure f
      | .error e => IO.eprintln s!"concretizeG: {e}"; return 3
    let e0 ← match NesMario.concretize rom gs with
      | .ok e => pure e
      | .error e => IO.eprintln s!"concretize: {e}"; return 3
    if NesMario.abs e0 != gs then
      IO.eprintln "snapshot round-trip failed (abs (concretize g) != g)"; return 3
    let mut f := f
    let mut e := e0
    let c0 := f.cyc
    let e0c := e.cyc
    for i in [start:min pads.size (start + n)] do
      let pad := pads.get! i
      f := NesMario.Gen.step pad f
      e := NesMario.step pad e
      let fr := i - start + 1
      if let some msg := f.fault then
        if let some msg2 := e.fault then
          IO.println s!"OK(prefix {start}, {fr} frames): both fault at '{msg}'/'{msg2}'"
          return 0
        IO.eprintln s!"frame {i}: gen fault '{msg}', exact ok"; return 1
      if let some msg := e.fault then
        IO.eprintln s!"frame {i}: exact fault '{msg}', gen ok"; return 1
      if f.cyc - c0 != e.cyc.toUInt64 - e0c.toUInt64 then
        IO.eprintln s!"frame {i}: CYCLE MISMATCH gen {f.cyc - c0} exact {e.cyc.toUInt64 - e0c.toUInt64}"
        return 1
      if f.ram != e.ram then
        let bad := (List.range 0x800).filter (fun j => f.ram.get! j != e.ram.get! j)
        IO.eprintln s!"frame {i}: RAM MISMATCH at {bad.take 8} (of {bad.length})"
        for j in bad.take 8 do
          IO.eprintln s!"  [{j}] gen {f.ram.get! j} exact {e.ram.get! j}"
        return 1
    IO.println s!"OK: prefix {start}, {f.cyc - c0} cycles, RAM identical for {min n (pads.size - start)} frames"
    return 0
  | _ => IO.eprintln "usage: gentool fuzz ROM PADS START N"; return 1


/-- Snapshot whose ByteArrays are private (the model mutates them in place). -/
def absGFresh (s : NesMario.Gen.St) : NesMario.GameState :=
  NesMario.Gen.absG { s with ram := NesMario.Gen.dup s.ram, oam := NesMario.Gen.dup s.oam,
                             vram := NesMario.Gen.dup s.vram, prgRam := NesMario.Gen.dup s.prgRam,
                             pal := NesMario.Gen.dup s.pal }

/-- Reconstruct both models from a frame-boundary snapshot and run one fuzz segment. -/
def fuzzCase (rom : ByteArray) (gs : NesMario.GameState) (pads : ByteArray) (off n : Nat) :
    IO Bool := do
  let f0 ← match NesMario.Gen.concretizeG rom gs with
    | .ok f => pure f
    | .error e => IO.eprintln s!"concretizeG: {e}"; return false
  let e0 ← match NesMario.concretize rom gs with
    | .ok e => pure e
    | .error e => IO.eprintln s!"concretize: {e}"; return false
  let mut f := f0
  let mut e := e0
  let c0 := f.cyc
  let ec0 := e.cyc
  for i in [off:min pads.size (off + n)] do
    let pad := pads.get! i
    f := NesMario.Gen.step pad f
    e := NesMario.step pad e
    let fr := i - off + 1
    match f.fault, e.fault with
    | some m1, some m2 =>
      IO.println s!"    both fault after {fr} frames ('{m1}' / '{m2}')"
      return true
    | some m, none => IO.eprintln s!"    frame {fr}: gen fault '{m}', exact ok"; return false
    | none, some m => IO.eprintln s!"    frame {fr}: exact fault '{m}', gen ok"; return false
    | none, none => pure ()
    if f.cyc - c0 != e.cyc.toUInt64 - ec0.toUInt64 then
      IO.eprintln s!"    frame {fr}: CYCLE MISMATCH gen {f.cyc - c0} exact {e.cyc.toUInt64 - ec0.toUInt64}"
      return false
    if f.ram != e.ram then
      let bad := (List.range 0x800).filter (fun j => f.ram.get! j != e.ram.get! j)
      IO.eprintln s!"    frame {fr}: RAM MISMATCH at {bad.take 8} (of {bad.length})"
      for j in bad.take 8 do
        IO.eprintln s!"      [{j}] gen {f.ram.get! j} exact {e.ram.get! j}"
      return false
  IO.println s!"    ok: {f.cyc - c0} cycles, {min n (pads.size - off)} frames"
  return true

/-- `fuzzmulti` — G3 gate. One pass over the TAS (`TASPADS`); at every frame index listed in
`STARTS` (comma separated) take a frame-boundary snapshot and run the corresponding `N`-frame
segment of `FUZZPADS` (case `k` uses frames `k*N .. k*N+N-1`) in lockstep on both models. -/
partial def fuzzGo (rom tas fuzz : ByteArray) (starts : Array Nat) (n : Nat)
    (g : NesMario.Gen.St) (i idx nfail fuel : Nat) : IO UInt32 := do
  if i >= tas.size || fuel == 0 then
    IO.println s!"fuzzmulti: {starts.size - nfail}/{starts.size} cases identical (last TAS frame {i})"
    if nfail == 0 then return 0 else return 1
  else
    let mut g := g
    let mut idx := idx
    let mut nfail := nfail
    if starts[idx]? == some i then
      IO.println s!"  case {idx}: TAS frame {i} (pc={g.pc} ram9={g.ram.get! 9})"
      let ok ← fuzzCase rom (absGFresh g) fuzz (idx * n) n
      if !ok then nfail := nfail + 1
      idx := idx + 1
    g := NesMario.Gen.step (tas.get! i) g
    match g.fault with
    | some m => IO.eprintln s!"TAS replay fault at frame {i}: {m}"; return 2
    | none => fuzzGo rom tas fuzz starts n g (i + 1) idx nfail (fuel - 1)

/-- `cover` — the generated model with `nesmario cover`'s output contract: 2 KiB of RAM per frame
plus per-opcode execution counts and the freeze flags. Added for `tools/ace_fuzz.py --model gen`,
which runs arbitrary (fuzz-generated) NROM programs against cynes. -/
def coverMain (args : List String) : IO UInt32 := do
  match args with
  | romP :: padsP :: outP :: _ =>
    let rom ← IO.FS.readBinFile romP
    let pads ← IO.FS.readBinFile padsP
    let (bootFrozen, m0) ← match NesMario.Gen.power rom with
      | .error e => do IO.eprintln s!"boot failed: {e}"; return 1
      | .ok s =>
        let s := NesMario.Gen.step 0 s
        pure (s.frozen, NesMario.Gen.reset s)
    let h ← IO.FS.Handle.mk outP .write
    let mut m := m0
    let mut hits := Array.replicate 256 0
    for i in [0:pads.size] do
      let (m', h') := NesMario.Gen.stepTrace (pads.get! i) m hits
      m := m'; hits := h'
      if let some e := m.fault then
        IO.eprintln s!"frame {i}: fault {e}"; return 2
      h.write m.ram
    for i in [0:256] do
      IO.println s!"{i} {hits[i]!}"
    IO.println s!"crashed {if m.frozen then 1 else 0}"
    IO.println s!"bootcrashed {if bootFrozen then 1 else 0}"
    IO.println s!"state {m.pc} {m.a} {m.x} {m.y} {m.s} {m.p}"
    return 0
  | _ => IO.eprintln "usage: gentool cover ROM PADS OUT"; return 1

def fuzzMultiMain (args : List String) : IO UInt32 := do
  match args with
  | romP :: tasP :: fuzzP :: startsP :: rest =>
    let n : Nat := match rest.head? with
      | some s => (s.toNat?).getD 300
      | none => 300
    let rom ← IO.FS.readBinFile romP
    let tas ← IO.FS.readBinFile tasP
    let fuzz ← IO.FS.readBinFile fuzzP
    let starts := ((startsP.splitOn ",").filterMap (fun s => s.toNat?)).toArray
    IO.println s!"fuzzmulti: {starts.size} cases x {n} frames"
    let g ← bootGen rom
    fuzzGo rom tas fuzz starts n g 0 0 0 (tas.size + 10)
  | _ => IO.eprintln "usage: gentool fuzzmulti ROM TASPADS FUZZPADS STARTS N"; return 1

-- ---------------------------------------------------------------- micro-benchmarks

def benchMain : IO UInt32 := do
  let s : GenMicro.S := {}
  let gs : NesMario.Gen.St := { chr := ByteArray.empty, prg := ByteArray.empty }
  let timeIt (name : String) (n : Nat) (f : Nat → Nat) : IO Unit := do
    let mut best := 0
    let mut acc := 0
    for _ in [0:5] do
      let t0 ← IO.monoNanosNow
      acc := f n
      let t1 ← IO.monoNanosNow
      let d := t1 - t0
      if best == 0 || d < best then best := d
    IO.println s!"{name} {best.toFloat / n.toFloat} ns/op (acc {acc})"
  let n := 2000000
  timeIt "bare-loop     " n (fun n => GenMicro.loopBare n)
  timeIt "pseudo-instr  " n (fun n => (GenMicro.loopPseudo n s).cyc.toNat)
  timeIt "struct-update " n (fun n => (NesMario.Gen.loopUpd n gs).dx.toNat)
  timeIt "cyc3-skip     " n (fun n => (NesMario.Gen.loopCyc3 n gs).cyc.toNat)
  timeIt "ram-rdA+wrA   " (n / 2) (fun n => (NesMario.Gen.loopBus n gs).cyc.toNat)
  let bg : NesMario.Gen.Big := {}
  timeIt "big-immutable " n (fun n => (NesMario.Gen.loopBig n bg).cyc.toNat)
  let m := 500000
  timeIt "upd x1        " (m * 1) (fun _ => (NesMario.Gen.loopUpdN 1 m gs).dx.toNat)
  timeIt "upd x4        " (m * 4) (fun _ => (NesMario.Gen.loopUpdN 4 m gs).dx.toNat)
  timeIt "upd x16       " (m * 16) (fun _ => (NesMario.Gen.loopUpdN 16 m gs).dx.toNat)
  timeIt "fuse x1       " (m * 1) (fun _ => (NesMario.Gen.loopUpdN 1 m gs).dx.toNat)
  timeIt "fuse x10fields" (m * 10) (fun _ => (NesMario.Gen.loopFuseN 10 m gs).dx.toNat)
  let ib : NesMario.Gen.ImmBig := {}
  timeIt "imm-set!      " n (fun n => (NesMario.Gen.loopImmSet n ib).dx.toNat)
  timeIt "local-set!    " n (fun n => (NesMario.Gen.loopLocSet n ib).dx.toNat)
  timeIt "pass-St(noinl)" n (fun n => (NesMario.Gen.loopPass n gs).dx.toNat)
  let sm : NesMario.Gen.Small := {}
  timeIt "pass-small    " n (fun n => (NesMario.Gen.loopPassSmall n sm).dx.toNat)
  timeIt "apu+cyc(1upd) " n (fun n => (NesMario.Gen.loopApuCyc n gs).cyc.toNat)
  timeIt "poll(1upd)    " n (fun n => (NesMario.Gen.loopPoll n gs).nMat.toNat)
  timeIt "adv1-skip     " n (fun n => (NesMario.Gen.loopAdv1Fast n gs).nMat.toNat)
  timeIt "adv3-skip     " n (fun n => (NesMario.Gen.loopAdv3Fast n gs).nMat.toNat)
  timeIt "adv3b-noinl   " n (fun n => (NesMario.Gen.loopAdv3B n gs).nMat.toNat)
  timeIt "adv3b-pure    " n (fun n => (NesMario.Gen.loopAdv3Pure n gs).nMat.toNat)
  return 0

end GenTool

def main (args : List String) : IO UInt32 := do
  match args with
  | "replay" :: rest => GenTool.replayMain rest
  | "exactcycles" :: rest => GenTool.exactCyclesMain rest
  | "instr" :: rest => GenTool.instrMain rest
  | "check" :: rest => GenTool.checkMain rest
  | "fuzz" :: rest => GenTool.fuzzMain rest
  | "fuzzmulti" :: rest => GenTool.fuzzMultiMain rest
  | "cover" :: rest => GenTool.coverMain rest
  | ["bench"] => GenTool.benchMain
  | _ =>
    IO.eprintln "usage: gentool (replay|exactcycles|instr|check|bench) ..."
    return 1
