import NesMario.Bounds.Assembled
import NesMario.Bounds.Accel
import NesMario.Bounds.EightFour
import NesMario.Bounds.EndLevel
import NesMario.Bounds.Handoff
import NesMario.Bounds.Level
import NesMario.Bounds.Load
import NesMario.Bounds.Physics
import NesMario.Bounds.Timer
import NesMario.Cpu
import NesMario.Frame
import NesMario.Nes

/-!
  `boundstool` — front end for `NesMario.Bounds.*` (task R1, `notes/38-lower-bounds.md`).

  * `boundstool ladder FILE` — machine-checks the per-level lower-bound table: every row's proven
    travel bound must satisfy `bound ≤ TAS control frames`, and the composed full-game bound is
    printed. `FILE` is `.cache/bounds_ladder.txt` from `tools/bounds_emit.py`.
  * `boundstool timergate FILE` — machine-checks the frame-rule hand-off model of
    `NesMario.Bounds.Timer` against every shifted-arrival experiment: `outPh d phi arrival` must
    equal the frame at which `controlStart` really resumes. `FILE` is `.cache/bounds_timer.txt`.
  * `boundstool physgate ROM [samples]` — runs the *real* `MoveObjectHorizontally` (`$bf0f`) and
    `ImposeFriction` (`$b5cc`) routines from the ROM on the cycle-exact Lean CPU and compares the
    result with the extracted pure functions, exhaustively over their input bytes (plus `samples`
    pseudo-random 8-byte draws for `ImposeFriction`).
-/

open NesMario

namespace Tools.Bounds

/-! ### small helpers -/

def fields (line : String) : List String :=
  ((line.splitOn " ").flatMap fun s => s.splitOn "\t").filter (fun s => s != "")

def stripComment (line : String) : String :=
  match line.splitOn "#" with
  | [] => ""
  | h :: _ => h

/-- `(a + b - 1) / b`, the number of frames at most `b` units/frame need for `a` units. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Read a text file as lines. -/
def lines (path : String) : IO (List String) := do
  let s ← IO.FS.readFile path
  return s.splitOn "\n"

/-! ### `ladder` -/

structure Row where
  world : Nat
  level : Nat
  area : Nat
  ctrl : Nat
  dist : Nat
  excess : Nat
  tasFrames : Nat
  proven : Nat
  deriving Inhabited

def Row.parse (l : List String) : Option Row :=
  match l with
  | ["LEVEL", w, lv, a, c, d, e, t, p] =>
    some { world := w.toNat!, level := lv.toNat!, area := a.toNat!, ctrl := c.toNat!,
           dist := d.toNat!, excess := e.toNat!, tasFrames := t.toNat!, proven := p.toNat! }
  | _ => none

def MAXADV : Nat := 640

def ladderCmd (path : String) : IO UInt32 := do
  let ls ← lines path
  let mut rows : List Row := []
  let mut stretches : List (Nat × Nat × Nat × Nat) := []   -- key, frames, net, bound
  let mut bad := 0
  for raw in ls do
    let l := fields (stripComment raw)
    if l.isEmpty then continue
    match Row.parse l with
    | some r => rows := rows ++ [r]
    | none =>
      match l with
      | ["STRETCH", w, lv, a, fr, net, b] =>
        stretches := stretches ++
          [(w.toNat! * 10000 + lv.toNat! * 100 + a.toNat!, fr.toNat!, net.toNat!, b.toNat!)]
      | _ => bad := bad + 1
  -- 1. every stretch bound must be the recomputed frame-rule value ceil(net / 640)
  let mut sBad := 0
  for (k, fr, net, b) in stretches do
    let pred := ceilDiv net MAXADV
    if pred != b then
      sBad := sBad + 1
      IO.eprintln s!"STRETCH MISMATCH key {k} frames {fr} net {net}: file {b} recomputed {pred}"
  IO.println "level      ctrl  travel24  excess  proven  gap  tas   sumStretches  nStr"
  let mut totCtrl := 0
  let mut totProven := 0
  let mut totTas := 0
  let mut ok := true
  for r in rows do
    let key := r.world * 10000 + r.level * 100 + r.area
    let mut sSum := 0
    let mut sN := 0
    for (k, _, _, b) in stretches do
      if k == key then
        sSum := sSum + b
        sN := sN + 1
    let gap := r.ctrl - r.proven
    IO.println s!"{r.world+1}-{r.level+1}-{r.area}  {r.ctrl} {r.dist} {r.excess} {r.proven} {gap} {r.tasFrames}   {sSum}  {sN}"
    totCtrl := totCtrl + r.ctrl
    totProven := totProven + r.proven
    totTas := totTas + r.tasFrames
    if r.proven > r.ctrl then
      ok := false
      IO.eprintln s!"FAIL row {r.world}-{r.level}-{r.area}: proven {r.proven} > ctrl {r.ctrl}"
    if sSum != r.proven then
      ok := false
      IO.eprintln s!"FAIL row {r.world}-{r.level}-{r.area}: stretch sum {sSum} != proven {r.proven}"
  let handoffFrames := 14 * 50
  IO.println s!"rows {rows.length}  stretches {stretches.length}  TAS control frames {totCtrl}  proven travel {totProven}  shortfall {totCtrl - totProven}  TAS segment frames {totTas}  unparsed {bad}  stretch-formula fails {sBad}"
  IO.println s!"COMPOSED proven lower bound = travel {totProven} + hand-offs {handoffFrames} = {totProven + handoffFrames} frames  vs TAS 17671 (gap {17671 - (totProven + handoffFrames)})"
  if !ok || bad != 0 || sBad != 0 then return 1
  return 0

/-! ### `timergate` -/

structure Handoff where
  h : Nat
  d : Nat
  phi : Nat
  n : Nat
  obs : List (Nat × Nat) := []

def timerCmd (path : String) : IO UInt32 := do
  let ls ← lines path
  let mut cur : Option Handoff := none
  let mut hs : List Handoff := []
  let mut bad := 0
  for raw in ls do
    let l := fields (stripComment raw)
    if l.isEmpty then continue
    match l with
    | ["HANDOFF", h, d, phi, n] =>
      match cur with
      | some x => hs := hs ++ [x]
      | none => pure ()
      cur := some { h := h.toNat!, d := d.toNat!, phi := phi.toNat!, n := n.toNat! }
    | ["OBS", a, o] =>
      match cur with
      | some c => cur := some { c with obs := c.obs ++ [(a.toNat!, o.toNat!)] }
      | none => bad := bad + 1
    | _ => bad := bad + 1
  match cur with
  | some x => hs := hs ++ [x]
  | none => pure ()
  let mut checked := 0
  let mut fails := 0
  let mut minDur := 1000
  for x in hs do
    let mut hMin := 1000
    let mut hFails := 0
    for (a, o) in x.obs do
      checked := checked + 1
      let pred := NesMario.Bounds.outPh x.d x.phi a
      if pred != o then
        fails := fails + 1
        hFails := hFails + 1
        IO.eprintln s!"MISMATCH handoff {x.h}: arrival {a} model {pred} observed {o}"
      if o - a < hMin then hMin := o - a
    if hMin < minDur then minDur := hMin
    IO.println s!"handoff {x.h} d {x.d} phi {x.phi} obs {x.obs.length} min measured duration {hMin} mismatches {hFails}"
  IO.println s!"TOTAL handoffs {hs.length} predictions checked {checked} mismatches {fails} min measured duration {minDur}"
  if fails != 0 || bad != 0 then return 1
  return 0

/-! ### `physgate` -/

def rom : IO ByteArray := IO.FS.readBinFile "super-mario.nes"

def ramOf (n : Nes) (a : Nat) : Nat := (n.ram.get! a).toNat

def setBytes (n : Nes) (pairs : List (Nat × Nat)) : Nes :=
  pairs.foldl (fun n (a, v) => { n with ram := n.ram.set! a (UInt8.ofNat v) }) n

/-- Run instructions until `pc` reaches `target` (the fragment's continuation point) or fuel runs
out. Fuel is a hard bound so a wrong entry address cannot hang the checker. -/
def runUntilPc (n : Nes) (target : UInt16) (fuel : Nat) : Nes := Id.run do
  let mut n := n
  for _ in [0:fuel] do
    if n.pc == target then return n
    n := (cpuTick.run n).2
  return n

/-- A fresh machine whose RAM is `base` and whose CPU is parked at `pc`. -/
def machine (rom : ByteArray) (pc : UInt16) (ram : List (Nat × Nat)) : Except String Nes :=
  match Nes.ofINes rom with
  | .error e => .error e
  | .ok n => .ok (setBytes { n with pc := pc, x := 0, y := 0, s := 0xFD, p := 0x24, a := 0 } ram)

/-- `MoveObjectHorizontally` (`$bf0f`) against `NesMario.Bounds.movePos`, exhaustively over the whole
`speed × moveForce` byte domain (2^16) times a few position pairs (carry into `x`/`page`). -/
def moveGate (rom : ByteArray) (pairs : List (Nat × Nat)) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut fails := 0
  for (page, xb) in pairs do
    for s in [0:256] do
      for mf in [0:256] do
        match machine rom 0xBF0F [(0x0057, s), (0x0400, mf), (0x070e, 0),
                                  (0x006d, page), (0x0086, xb)] with
        | .error e => IO.eprintln s!"rom error {e}"; return (checked, fails + 1)
        | .ok n0 =>
          let n := runUntilPc n0 0xBF4C 64
          let (p', x', m') := (ramOf n 0x006d, ramOf n 0x0086, ramOf n 0x0400)
          let model := NesMario.Bounds.movePos s page xb mf
          let rom24 := p' * 65536 + x' * 256 + m'
          checked := checked + 1
          if n.pc != 0xBF4C || rom24 != model then
            fails := fails + 1
            if fails ≤ 10 then
              IO.eprintln s!"MISMATCH move s={s} mf={mf} page={page} x={xb}:                  rom={(p', x', m')} -> {rom24} pc={n.pc} model={model}"
  return (checked, fails)

/-- `ImposeFriction` (`$b5cc`) against `NesMario.Bounds.imposeFriction`, exhaustively over
`speed × FrictionAdderLow × FrictionAdderHigh` (2^17) for both branches selected by the
`Left_Right_Buttons & Player_CollisionBits` test. -/
def frictGate (rom : ByteArray) (maxL maxR : Nat) (lrcs : List Nat) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut fails := 0
  for lrc in lrcs do
    for fh in [0:2] do
      for s in [0:256] do
        for fl in [0:256] do
          match machine rom 0xB5CC [(0x0057, s), (0x0705, 0x40), (0x0702, fl), (0x0701, fh),
                                    (0x0450, maxL), (0x0456, maxR), (0x0490, lrc)] with
          | .error e => IO.eprintln s!"rom error {e}"; return (checked, fails + 1)
          | .ok n0 =>
            let n := runUntilPc { n0 with a := UInt8.ofNat lrc } 0xB623 64
            let (sp', mf', abs') := (ramOf n 0x0057, ramOf n 0x0705, ramOf n 0x0700)
            let (msp, mmf, mabs) := NesMario.Bounds.imposeFriction s 0x40 lrc fl fh maxL maxR
            checked := checked + 1
            if n.pc != 0xB623 || sp' != msp || mf' != mmf || abs' != mabs then
              fails := fails + 1
              if fails ≤ 10 then
                IO.eprintln s!"MISMATCH frict s={s} fl={fl} fh={fh} lrc={lrc}:                    rom={sp'},{mf'},{abs'} pc={n.pc} model={msp},{mmf},{mabs}"
  return (checked, fails)

/-- `xorshift`-style 32-bit LCG, used to sample the full 8-byte `ImposeFriction` input domain. -/
def nextRand (seed : Nat) : Nat := (seed * 1103515245 + 12345) % 2147483648

def randGate (rom : ByteArray) (samples : Nat) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut fails := 0
  let mut seed := 20240517
  for _ in [0:samples] do
    -- eight bytes from the generator: speed, moveForce, fl, fh, maxL, maxR, bits, buttons
    let mut bs : List Nat := []
    for _ in [0:8] do
      seed := nextRand seed
      bs := bs ++ [seed % 256]
    match bs with
    | [s, mf, fl, fh, maxL, maxR, bits, btn] =>
      match machine rom 0xB5CC [(0x0057, s), (0x0705, mf), (0x0702, fl), (0x0701, fh),
                                (0x0450, maxL), (0x0456, maxR), (0x0490, bits)] with
      | .error e => IO.eprintln s!"rom error {e}"; return (checked, fails + 1)
      | .ok n0 =>
        let n := runUntilPc { n0 with a := UInt8.ofNat btn } 0xB623 64
        let (sp', mf', abs') := (ramOf n 0x0057, ramOf n 0x0705, ramOf n 0x0700)
        let (msp, mmf, mabs) := NesMario.Bounds.imposeFriction s mf (btn &&& bits) fl fh maxL maxR
        checked := checked + 1
        if n.pc != 0xB623 || sp' != msp || mf' != mmf || abs' != mabs then
          fails := fails + 1
          if fails ≤ 10 then
            IO.eprintln s!"MISMATCH rand: rom={sp'},{mf'},{abs'} model={msp},{mmf},{mabs}                inputs s={s} mf={mf} fl={fl} fh={fh} maxL={maxL} maxR={maxR} bits={bits} btn={btn}"
    | _ => pure ()
  return (checked, fails)

def physCmd (romPath : String) (samples : Nat) : IO UInt32 := do
  let r ← IO.FS.readBinFile romPath
  IO.println s!"ROM {romPath} ({r.size} bytes)"
  let (n1, f1) ← moveGate r [(0x00, 0x00), (0x00, 0xFF), (0x7F, 0xFF)]
  IO.println s!"MoveObjectHorizontally $bf0f: checked {n1} mismatches {f1}"
  let (n2, f2) ← frictGate r 0xD8 0x28 [0x01, 0x02]
  IO.println s!"ImposeFriction $b5cc (exhaustive): checked {n2} mismatches {f2}"
  let (n3, f3) ← randGate r samples
  IO.println s!"ImposeFriction $b5cc (random 8-byte): checked {n3} mismatches {f3}"
  IO.println s!"TOTAL checked {n1 + n2 + n3} mismatches {f1 + f2 + f3}"
  if f1 + f2 + f3 != 0 then return 1
  return 0

/-! ### `boundstool levelcanon ROM` — ROM level-data decode (task S2)

Prints a canonical text listing of `NesMario.Bounds.Level`'s decode: the pointer table for all
128 area pointers, every object of every route-area stream, and the route's per-leg distances.
`tools/bounds_level.py canon-lean` prints the same lines from the independent Python decoder, so
the two can be compared with `diff` (gate G2 of `notes/44-route-lower-bound.md`). -/

open NesMario.Bounds in
def levelCanonCmd : IO UInt32 := do
  let mut out : Array String := #[]
  for p in List.range 128 do
    out := out.push s!"P {p} {areaType p} {areaDataAddr p}"
  -- objects of every area stream, in the order of first appearance on the route
  for ptr in (route.map (fun l => l.ptr)).eraseDups do
    let base := areaDataAddr ptr
    for o in decodeArea ptr do
      out := out.push s!"O {base} {o.off} {o.page} {o.col} {o.row} {o.kind} {o.id} {o.x}"
  for l in route do
    out := out.push s!"L {legS l} {legT l} {legD l} {legBound l} {legBoundFrozen l}"
  for line in out do
    IO.println line
  IO.println s!"BOUND {routeBound} {routeBoundFrozen}"
  return 0

open NesMario.Bounds in
/-- `eightfour`: print the decoded 8-4 chain (`notes/48` §4) with its breakdown. -/
def eightFourCmd : IO UInt32 := do
  IO.println "== 8-4 decoded sections (S5) =="
  IO.println "  name      spawn  trig    D(px)   D(sub)   cap   bound  tasMax"
  for s in SEC84 do
    IO.println s!"  {s.name}  {s.spawn}  {s.trig}  {s.trig - s.spawn}  {secSub s}  {s.cap}  {secBound s}  {s.tasMax}"
  IO.println s!"  sections total              {secSum}"
  IO.println s!"  hand-off rungs (measured)   {HANDRUNG} = {HANDRUNG.sum}"
  IO.println s!"  hand-off rungs (proven)     {HANDRUNG_PROVEN} = {HANDRUNG_PROVEN.sum}"
  IO.println s!"  eightFourBound              {eightFourBound}"
  IO.println s!"  eightFourBoundProven        {eightFourBoundProven}"
  IO.println "== composed bound (notes/48 §5) =="
  IO.println s!"  notes/44 legs replaced      {legBoundFrozen leg84A} + {legBoundFrozen leg84B} + {legBoundFrozen leg84C}"
  IO.println s!"  routeBoundFrozen            11576"
  IO.println s!"  routeBound84 (measured)     {routeBound84}"
  IO.println s!"  routeBound84Proven          {routeBound84Proven}"
  IO.println s!"  TAS                         17671"
  IO.println s!"  gap                          {17671 - routeBound84}"
  IO.println "== with the capped acceleration ramp (notes/48 §3) =="
  IO.println "  section   D(px)  flat  ramp"
  for s in SEC84 do
    IO.println s!"  {s.name}  {s.trig - s.spawn}  {secBound s}  {secBoundRamp s}"
  IO.println s!"  secSumRamp                  {secSumRamp}"
  IO.println s!"  eightFourBoundRamp          {eightFourBoundRamp}"
  IO.println s!"  eightFourBoundRampProven    {eightFourBoundRampProven}"
  IO.println s!"  routeBoundRamp              {routeBoundRamp}"
  IO.println s!"  routeBoundRampFrozen        {routeBoundRampFrozen}"
  IO.println s!"  routeBoundRamp84            {routeBoundRamp84}"
  IO.println s!"  routeBoundRamp84Proven      {routeBoundRamp84Proven}"
  IO.println s!"  gap                         {17671 - routeBoundRamp84}"
  return 0

open NesMario.Bounds in
/-- `handoff`: print the area-reload rung of the pipe hand-off (`notes/55`, `Handoff.lean`). -/
def handoffCmd : IO UInt32 := do
  IO.println "== pipe hand-off rung (B1) =="
  IO.println s!"  ChangeAreaTimer vertical    {changeAreaTimerVertical}   (`HandlePipeEntry` `$defa`)"
  IO.println s!"  ChangeAreaTimer side p0     {changeAreaTimerSidePage0}   (`$dde2`, data `$de03`)"
  IO.println s!"  ColumnSets init             {columnSetsInit}  -> parser frames {parserFrames}"
  IO.println s!"  ScreenRoutines ladder       {screenLadder}  (ROM orbit: {IsLadder screenLadder})"
  IO.println s!"  one-frame subtasks          {oneFrameSubtasks}"
  IO.println s!"  screenRoutineFrames         {screenRoutineFrames}"
  IO.println s!"  reload (m=0..spawn)         {reloadFrames}"
  IO.println s!"  handoffFrames (rung)        {handoffFrames}"
  IO.println s!"  rise                        {riseFrames}  (y {riseFrom} -> {riseStop - 1}, `$b09b`)"
  IO.println s!"  vertical hand-off           {pipeHandoffVertical}  (48 + 26 + 96)"
  IO.println s!"  side hand-off               {pipeHandoffSide}  (52 + 26 + 96)"
  IO.println s!"  measured rungs (`EightFour`) {HANDRUNG}"
  IO.println s!"  proven rungs   (`EightFour`) {HANDRUNG_PROVEN}"
  IO.println s!"  routeBoundRamp84            {routeBoundRamp84}"
  IO.println s!"  routeBoundRamp84Proven      {routeBoundRamp84Proven}"
  return 0

open NesMario.Bounds in
/-- `headline`: print the assembled L7 result (`NesMario/Bounds/Assembled.lean`). -/
def headlineCmd : IO UInt32 := do
  IO.println "== assembled headline (L7) =="
  IO.println "  travel theorem   : routeLowerBoundRamp84     (run = routePrefix ++ SEC84 ++ 4 hand-offs)"
  IO.println "  end-level        : flagTaskDelay_ge + endLevelBound"
  IO.println s!"  travel bound        {routeBoundRamp84Proven}"
  IO.println s!"  end-of-level (A1)   {endLevelBound}"
  IO.println s!"  headline            {routeBoundRamp84Proven + endLevelBound}"
  IO.println s!"  level loads (B2)    {loadFramesTotal}   ({loadsInRoute} * {levelLoadFrames})"
  IO.println s!"  headline w/ loads   {routeBoundRamp84Proven + endLevelBound + loadFramesTotal}"
  IO.println s!"  gap to TAS          {17671 - (routeBoundRamp84Proven + endLevelBound + loadFramesTotal)}"
  IO.println "  still hypotheses    : hK (route canonicity), per-part trajectory facts (L5), hD (ges partition)"
  return 0

open NesMario.Bounds in
/-- `load`: print rung B2, the level-load reload (`notes/60`, `Load.lean`). -/
def loadCmd : IO UInt32 := do
  IO.println "== level-load reload (B2) =="
  IO.println s!"  ScreenTimer armed with    {loadTicks}   (`$88a5` `lda #$07`, one tick per firing frame)"
  IO.println s!"  subtask 7 hold            {loadHoldFrames 20 100 + 0} for phase=20 arm=100   (range 126..146)"
  IO.println "  ladder per load           task0 1 + srt 0..4 5 + srt6 1 + hold + srt8 12 + srt 9..12 4 + task2 1 + spawn 1"
  IO.println s!"  levelLoadFrames           {levelLoadFrames}"
  IO.println s!"  loads on the route        {loadsInRoute}   (1-1, 4-1, 4-2, 8-1, 8-2, 8-3, 8-4)"
  IO.println s!"  loadFramesTotal           {loadFramesTotal}   (measured 1,145)"
  IO.println s!"  travel + end + loads      {routeBoundRamp84Proven + endLevelBound + loadFramesTotal}"
  IO.println s!"  gap to TAS                {17671 - (routeBoundRamp84Proven + endLevelBound + loadFramesTotal)}"
  return 0

open NesMario.Bounds in
/-- `endlevel`: print rung A1, the `DelayToAreaEnd` constants (`notes/58`, `EndLevel.lean`). -/
def endLevelCmd : IO UInt32 := do
  IO.println "== end-of-level constants (A1) =="
  IO.println s!"  DelayToAreaEnd ticks       {delayTicks}   (`$d399`, one tick per firing frame)"
  IO.println s!"  interval period           {period}"
  IO.println s!"  wait (phase p, arrival a) {flagTaskDelayFrames 20 100} for p=20 a=100   (range 106..126)"
  IO.println s!"  flagpoles                 {flagpoles}"
  IO.println s!"  endLevelBound             {endLevelBound}"
  IO.println s!"  routeBoundRamp84Proven    {routeBoundRamp84Proven}"
  IO.println s!"  composed bound            {routeBoundRamp84Proven + endLevelBound}"
  IO.println s!"  gap to TAS                {17671 - (routeBoundRamp84Proven + endLevelBound)}"
  return 0

end Tools.Bounds

def main (args : List String) : IO UInt32 :=
  match args with
  | ["ladder", p] => Tools.Bounds.ladderCmd p
  | ["timergate", p] => Tools.Bounds.timerCmd p
  | ["physgate", r] => Tools.Bounds.physCmd r 20000
  | ["physgate", r, n] => Tools.Bounds.physCmd r n.toNat!
  | ["levelcanon"] => Tools.Bounds.levelCanonCmd
  | ["eightfour"] => Tools.Bounds.eightFourCmd
  | ["handoff"] => Tools.Bounds.handoffCmd
  | ["endlevel"] => Tools.Bounds.endLevelCmd
  | ["headline"] => Tools.Bounds.headlineCmd
  | ["load"] => Tools.Bounds.loadCmd
  | _ => do
    IO.eprintln s!"usage: boundstool ladder FILE | timergate FILE | physgate ROM [SAMPLES] | levelcanon | eightfour | handoff | endlevel | load | headline"
    return 2
