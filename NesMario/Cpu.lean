import NesMario.Ppu
/-!
# Bus + 6502 core (bus-access-exact port of cynes `nes.cpp` / `cpu.cpp` / `apu.cpp` DMA)

Every CPU bus access is one CPU cycle: APU latch toggle (+ pending OAM DMA before reads),
two PPU dots, the access, one PPU dot, NMI poll. Addressing modes and instructions perform
exactly the dummy reads/writes cynes performs, so register side effects (`$2002`, `$2007`,
`$4016`) and NMI timing match.
-/
namespace NesMario
open Flag

@[inline] def setFlag (p f : UInt8) (b : Bool) : UInt8 := if b then p ||| f else p &&& ~~~f
@[inline] def setNZ (p v : UInt8) : UInt8 :=
  setFlag (setFlag p Z (v == 0)) N (v &&& 0x80 != 0)

/-- `CPU::poll` (IRQ lines are never asserted with I set; not modelled). -/
@[inline] def poll (n : Nes) : Nes :=
  let sh := n.nmiShould || (!n.nmiEdge && n.nmiLine)
  { n with nmiDelay := n.nmiShould, nmiShould := sh, nmiEdge := n.nmiLine }

@[inline] def apuTick (n : Nes) : Nes := { n with apuLatch := !n.apuLatch, cyc := n.cyc + 1 }

/-- `NES::read_cpu` (no timing). -/
def readCpu (n : Nes) (a : UInt16) : Nes × UInt8 :=
  if a < 0x2000 then (n, n.ram.get! (a &&& 0x7FF).toNat)
  else if a < 0x4000 then Ppu.regRead n (a &&& 7)
  else if a == 0x4016 then ({ n with sh1 := n.sh1 <<< 1 }, ((n.openBus &&& (0xE0 : UInt8)) ||| (n.sh1 >>> 7) : UInt8))
  else if a == 0x4017 then ({ n with sh2 := n.sh2 <<< 1 }, ((n.openBus &&& (0xE0 : UInt8)) ||| (n.sh2 >>> 7) : UInt8))
  else if a == 0x4015 then (n.setFault "read $4015 (APU status not modelled)", n.openBus)
  else if a >= 0x8000 then (n, n.prg.get! (a - 0x8000).toNat)
  else if a >= 0x6000 then (n.setFault s!"PRG-RAM read ${a} (random-initialised in cynes)", n.openBus)
  else (n, n.openBus)

/-- `NES::write_cpu` (no timing). -/
def writeCpu (n : Nes) (a : UInt16) (v : UInt8) : Nes :=
  let n := { n with openBus := v }
  if a < 0x2000 then { n with ram := n.ram.set! (a &&& 0x7FF).toNat v }
  else if a < 0x4000 then Ppu.regWrite n (a &&& 7) v
  else if a == 0x4016 then (if v &&& 1 == 0 then { n with sh1 := n.pad1, sh2 := n.pad2 } else n)
  else if a == 0x4014 then { n with dmaPending := true, dmaPage := v }
  else if a == 0x4015 then (if v &&& 0x10 != 0 then n.setFault "DMC enabled (not modelled)" else n)
  else n

@[inline] def ppu3pre (n : Nes) : Nes := Ppu.tick (Ppu.tick n)

@[inline] def rawRead (n : Nes) (a : UInt16) : Nes × UInt8 :=
  let (n, v) := readCpu (ppu3pre (apuTick n)) a
  (poll (Ppu.tick { n with openBus := v }), v)

@[inline] def rawWrite (n : Nes) (a : UInt16) (v : UInt8) : Nes :=
  poll (Ppu.tick (writeCpu (ppu3pre (apuTick n)) a v))

@[inline] def rawDummy (n : Nes) : Nes := poll (Ppu.tick (ppu3pre (apuTick n)))

/-- `APU::perform_pending_dma`: 1-2 alignment cycles + 256 read/write pairs. -/
def dma (n : Nes) : Nes := Id.run do
  let mut n := { n with dmaPending := false }
  if !n.apuLatch then n := rawDummy n
  n := rawDummy n
  let base := n.dmaPage.toUInt16 <<< 8
  for i in [0:256] do
    let (n', v) := rawRead n (base + i.toUInt16)
    n := rawWrite n' 0x2004 v
  return n

/-- `NES::read`. -/
@[inline] def busRead (n : Nes) (a : UInt16) : Nes × UInt8 :=
  rawRead (if n.dmaPending then dma n else n) a

/-- `NES::dummy_read`. -/
@[inline] def dummyRead (n : Nes) : Nes := rawDummy (if n.dmaPending then dma n else n)

abbrev M := StateM Nes

@[inline] def rd (a : UInt16) : M UInt8 := modifyGet fun n => let (n, v) := busRead n a; (v, n)
@[inline] def wr (a : UInt16) (v : UInt8) : M Unit := modify fun n => rawWrite n a v
@[inline] def fault (msg : String) : M Unit := modify fun n => n.setFault msg

@[inline] def fetch : M UInt8 := do
  let pc ← modifyGet fun n => (n.pc, { n with pc := n.pc + 1 })
  rd pc
@[inline] def setTa (a : UInt16) : M Unit := modify fun n => { n with ta := a }
@[inline] def setRm (v : UInt8) : M Unit := modify fun n => { n with rm := v }
@[inline] def rdM (a : UInt16) : M Unit := do setRm (← rd a)
@[inline] def getTa : M UInt16 := return (← get).ta

-- Addressing modes (cynes `addr_*`).
inductive Mode
  | abr | abw | acc | axm | axr | axw | aym | ayr | ayw | imm | imp | ind | ixr | ixw | iym | iyr
  | iyw | rel | zpr | zpw | zxr | zxw | zyr | zyw
  deriving Repr, BEq, Inhabited

def mAbw : M Unit := do
  let lo ← fetch; let hi ← fetch
  setTa (lo.toUInt16 ||| (hi.toUInt16 <<< 8))

/-- `addr_axr`/`addr_axw` (and Y variants): `fix` = perform the second read when crossing. -/
def mAbsIdx (i : UInt8) (fix : Bool) : M Unit := do
  let lo ← fetch
  let tr : UInt16 := lo.toUInt16 + i.toUInt16
  let hi ← fetch
  let ta : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
  rdM ta
  if tr &&& 0xFF00 != 0 then
    setTa (ta + 0x100)
    if fix then rdM (ta + 0x100)
  else setTa ta

def mIxw : M Unit := do
  let p ← fetch
  rdM p.toUInt16
  let p := p + (← get).x
  let lo ← rd p.toUInt16
  let hi ← rd (p + 1).toUInt16
  setTa (lo.toUInt16 ||| (hi.toUInt16 <<< 8))

def mIy (fix : Bool) : M Unit := do
  let p ← fetch
  let lo ← rd p.toUInt16
  let tr : UInt16 := lo.toUInt16 + (← get).y.toUInt16
  let hi ← rd (p + 1).toUInt16
  let ta : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
  rdM ta
  if tr &&& 0xFF00 != 0 then
    setTa (ta + 0x100)
    if fix then rdM (ta + 0x100)
  else setTa ta

def mZi (i : UInt8) : M Unit := do
  let z ← fetch
  rdM z.toUInt16
  setTa (z + i).toUInt16

def addr (m : Mode) : M Unit := do
  match m with
  | .imp | .acc => rdM (← get).pc
  | .imm => setRm (← fetch)
  | .abw => mAbw
  | .abr => mAbw; rdM (← getTa)
  | .axr => mAbsIdx (← get).x true
  | .axw => mAbsIdx (← get).x false
  | .axm => mAbsIdx (← get).x false; rdM (← getTa)
  | .ayr => mAbsIdx (← get).y true
  | .ayw => mAbsIdx (← get).y false
  | .aym => mAbsIdx (← get).y false; rdM (← getTa)
  | .ixw => mIxw
  | .ixr => mIxw; rdM (← getTa)
  | .iyr => mIy true
  | .iyw => mIy false
  | .iym => mIy false; rdM (← getTa)
  | .zpw => setTa (← fetch).toUInt16
  | .zpr => setTa (← fetch).toUInt16; rdM (← getTa)
  | .zxw => mZi (← get).x
  | .zxr => mZi (← get).x; rdM (← getTa)
  | .zyw => mZi (← get).y
  | .zyr => mZi (← get).y; rdM (← getTa)
  | .rel =>
    let o ← fetch
    setTa (if o &&& 0x80 != 0 then o.toUInt16 ||| 0xFF00 else o.toUInt16)
  | .ind =>
    let lo ← fetch; let hi ← fetch
    let ptr := lo.toUInt16 ||| (hi.toUInt16 <<< 8)
    let l ← rd ptr
    let h ← rd (if ptr &&& 0xFF == 0xFF then ptr &&& 0xFF00 else ptr + 1)
    setTa (l.toUInt16 ||| (h.toUInt16 <<< 8))

/-- Official mnemonics; `AAL/LAR/RAL/RAR` are the accumulator forms of ASL/LSR/ROL/ROR. -/
inductive Mn
  | AAL | ADC | AND | ASL | BCC | BCS | BEQ | BIT | BMI | BNE | BPL | BRK | BVC | BVS | CLC | CLD
  | CLI | CLV | CMP | CPX | CPY | DEC | DEX | DEY | EOR | ILL | INC | INX | INY | JMP | JSR | LAR
  | LDA | LDX | LDY | LSR | NOP | ORA | PHA | PHP | PLA | PLP | RAL | RAR | ROL | ROR | RTI | RTS
  | SBC | SEC | SED | SEI | STA | STX | STY | TAX | TAY | TSX | TXA | TXS | TYA
  deriving Repr, BEq, Inhabited

/-- Decode table generated from cynes `ADDRESSING_MODES`/`INSTRUCTIONS` (official opcodes only;
the addressing mode of unofficial entries is kept for reference). -/
def opTable : Array (Mn × Mode) := #[
    (.BRK, .imp), (.ORA, .ixr), (.ILL, .acc), (.ILL, .ixr), (.ILL, .zpr), (.ORA, .zpr), (.ASL, .zpr), (.ILL, .zpr),
    (.PHP, .imp), (.ORA, .imm), (.AAL, .acc), (.ILL, .imm), (.ILL, .abr), (.ORA, .abr), (.ASL, .abr), (.ILL, .abr),
    (.BPL, .rel), (.ORA, .iyr), (.ILL, .acc), (.ILL, .iym), (.ILL, .zxr), (.ORA, .zxr), (.ASL, .zxr), (.ILL, .zxr),
    (.CLC, .imp), (.ORA, .ayr), (.ILL, .imp), (.ILL, .aym), (.ILL, .axr), (.ORA, .axr), (.ASL, .axm), (.ILL, .axm),
    (.JSR, .abw), (.AND, .ixr), (.ILL, .acc), (.ILL, .ixr), (.BIT, .zpr), (.AND, .zpr), (.ROL, .zpr), (.ILL, .zpr),
    (.PLP, .imp), (.AND, .imm), (.RAL, .acc), (.ILL, .imm), (.BIT, .abr), (.AND, .abr), (.ROL, .abr), (.ILL, .abr),
    (.BMI, .rel), (.AND, .iyr), (.ILL, .acc), (.ILL, .iym), (.ILL, .zxr), (.AND, .zxr), (.ROL, .zxr), (.ILL, .zxr),
    (.SEC, .imp), (.AND, .ayr), (.ILL, .imp), (.ILL, .aym), (.ILL, .axr), (.AND, .axr), (.ROL, .axm), (.ILL, .axm),
    (.RTI, .imp), (.EOR, .ixr), (.ILL, .acc), (.ILL, .ixr), (.ILL, .zpr), (.EOR, .zpr), (.LSR, .zpr), (.ILL, .zpr),
    (.PHA, .imp), (.EOR, .imm), (.LAR, .acc), (.ILL, .imm), (.JMP, .abw), (.EOR, .abr), (.LSR, .abr), (.ILL, .abr),
    (.BVC, .rel), (.EOR, .iyr), (.ILL, .acc), (.ILL, .iym), (.ILL, .zxr), (.EOR, .zxr), (.LSR, .zxr), (.ILL, .zxr),
    (.CLI, .imp), (.EOR, .ayr), (.ILL, .imp), (.ILL, .aym), (.ILL, .axr), (.EOR, .axr), (.LSR, .axm), (.ILL, .axm),
    (.RTS, .imp), (.ADC, .ixr), (.ILL, .acc), (.ILL, .ixr), (.ILL, .zpr), (.ADC, .zpr), (.ROR, .zpr), (.ILL, .zpr),
    (.PLA, .imp), (.ADC, .imm), (.RAR, .acc), (.ILL, .imm), (.JMP, .ind), (.ADC, .abr), (.ROR, .abr), (.ILL, .abr),
    (.BVS, .rel), (.ADC, .iyr), (.ILL, .acc), (.ILL, .iym), (.ILL, .zxr), (.ADC, .zxr), (.ROR, .zxr), (.ILL, .zxr),
    (.SEI, .imp), (.ADC, .ayr), (.ILL, .imp), (.ILL, .aym), (.ILL, .axr), (.ADC, .axr), (.ROR, .axm), (.ILL, .axm),
    (.ILL, .imm), (.STA, .ixw), (.ILL, .imm), (.ILL, .ixw), (.STY, .zpw), (.STA, .zpw), (.STX, .zpw), (.ILL, .zpw),
    (.DEY, .imp), (.ILL, .imm), (.TXA, .imp), (.ILL, .imm), (.STY, .abw), (.STA, .abw), (.STX, .abw), (.ILL, .abw),
    (.BCC, .rel), (.STA, .iyw), (.ILL, .acc), (.ILL, .iyw), (.STY, .zxw), (.STA, .zxw), (.STX, .zyw), (.ILL, .zyw),
    (.TYA, .imp), (.STA, .ayw), (.TXS, .imp), (.ILL, .ayw), (.ILL, .axw), (.STA, .axw), (.ILL, .ayw), (.ILL, .ayw),
    (.LDY, .imm), (.LDA, .ixr), (.LDX, .imm), (.ILL, .ixr), (.LDY, .zpr), (.LDA, .zpr), (.LDX, .zpr), (.ILL, .zpr),
    (.TAY, .imp), (.LDA, .imm), (.TAX, .imp), (.ILL, .imm), (.LDY, .abr), (.LDA, .abr), (.LDX, .abr), (.ILL, .abr),
    (.BCS, .rel), (.LDA, .iyr), (.ILL, .acc), (.ILL, .iyr), (.LDY, .zxr), (.LDA, .zxr), (.LDX, .zyr), (.ILL, .zyr),
    (.CLV, .imp), (.LDA, .ayr), (.TSX, .imp), (.ILL, .ayr), (.LDY, .axr), (.LDA, .axr), (.LDX, .ayr), (.ILL, .ayr),
    (.CPY, .imm), (.CMP, .ixr), (.ILL, .imm), (.ILL, .ixr), (.CPY, .zpr), (.CMP, .zpr), (.DEC, .zpr), (.ILL, .zpr),
    (.INY, .imp), (.CMP, .imm), (.DEX, .imp), (.ILL, .imm), (.CPY, .abr), (.CMP, .abr), (.DEC, .abr), (.ILL, .abr),
    (.BNE, .rel), (.CMP, .iyr), (.ILL, .acc), (.ILL, .iym), (.ILL, .zxr), (.CMP, .zxr), (.DEC, .zxr), (.ILL, .zxr),
    (.CLD, .imp), (.CMP, .ayr), (.ILL, .imp), (.ILL, .aym), (.ILL, .axr), (.CMP, .axr), (.DEC, .axm), (.ILL, .axm),
    (.CPX, .imm), (.SBC, .ixr), (.ILL, .imm), (.ILL, .ixr), (.CPX, .zpr), (.SBC, .zpr), (.INC, .zpr), (.ILL, .zpr),
    (.INX, .imp), (.SBC, .imm), (.NOP, .imp), (.ILL, .imm), (.CPX, .abr), (.SBC, .abr), (.INC, .abr), (.ILL, .abr),
    (.BEQ, .rel), (.SBC, .iyr), (.ILL, .acc), (.ILL, .iym), (.ILL, .zxr), (.SBC, .zxr), (.INC, .zxr), (.ILL, .zxr),
    (.SED, .imp), (.SBC, .ayr), (.ILL, .imp), (.ILL, .aym), (.ILL, .axr), (.SBC, .axr), (.INC, .axm), (.ILL, .axm)
]

@[inline] def push (v : UInt8) : M Unit := do
  let s ← modifyGet fun n => (n.s, { n with s := n.s - 1 })
  wr (0x100 ||| s.toUInt16) v

@[inline] def modP (f : UInt8 → UInt8) : M Unit := modify fun n => { n with p := f n.p }
@[inline] def flag (f : UInt8) : M Bool := return (← get).p &&& f != 0
@[inline] def setA (v : UInt8) : M Unit := modify fun n => { n with a := v, p := setNZ n.p v }
@[inline] def setX (v : UInt8) : M Unit := modify fun n => { n with x := v, p := setNZ n.p v }
@[inline] def setY (v : UInt8) : M Unit := modify fun n => { n with y := v, p := setNZ n.p v }

def adc (m : UInt8) : M Unit := modify fun n =>
  let r : UInt16 := n.a.toUInt16 + m.toUInt16 + (if n.p &&& C != 0 then 1 else 0)
  let ov := (~~~(n.a ^^^ m) &&& (n.a ^^^ r.toUInt8) &&& 0x80) != 0
  { n with a := r.toUInt8, p := setNZ (setFlag (setFlag n.p C (r &&& 0xFF00 != 0)) V ov) r.toUInt8 }

def cmp (r m : UInt8) : M Unit := modP fun p => setNZ (setFlag p C (r >= m)) (r - m)

/-- Memory read-modify-write: dummy write of the old value, then the new value. -/
def rmw (f : UInt8 → Bool → UInt8 × Option Bool) : M Unit := do
  let ta ← getTa
  let m := (← get).rm
  wr ta m
  let (r, c) := f m (← flag C)
  modP fun p => setNZ (match c with | some c => setFlag p C c | none => p) r
  setRm r
  wr ta r

def accOp (f : UInt8 → Bool → UInt8 × Bool) : M Unit := do
  let (r, c) := f (← get).a (← flag C)
  modify fun n => { n with a := r, p := setNZ (setFlag n.p C c) r }

def aslF (m : UInt8) (_ : Bool) : UInt8 × Bool := (m <<< 1, m &&& 0x80 != 0)
def lsrF (m : UInt8) (_ : Bool) : UInt8 × Bool := (m >>> 1, m &&& 1 != 0)
def rolF (m : UInt8) (c : Bool) : UInt8 × Bool := ((m <<< 1) ||| (if c then 1 else 0), m &&& 0x80 != 0)
def rorF (m : UInt8) (c : Bool) : UInt8 × Bool := ((m >>> 1) ||| (if c then 0x80 else 0), m &&& 1 != 0)

def branch (cond : Bool) : M Unit := do
  if cond then
    let pc := (← get).pc
    let _ ← rd pc
    let tr := (← getTa) + pc
    if tr &&& 0xFF00 != pc &&& 0xFF00 then let _ ← rd pc
    modify fun n => { n with pc := tr }

def pullS : M UInt16 := modifyGet fun n => let s := n.s + 1; ((0x100 : UInt16) ||| s.toUInt16, { n with s })

def exec (mn : Mn) : M Unit := do
  let rm := (← get).rm
  match mn with
  | .LDA => setA rm
  | .LDX => setX rm
  | .LDY => setY rm
  | .STA => wr (← getTa) (← get).a
  | .STX => wr (← getTa) (← get).x
  | .STY => wr (← getTa) (← get).y
  | .ADC => adc rm
  | .SBC => adc (rm ^^^ 0xFF)
  | .AND => setA ((← get).a &&& rm)
  | .ORA => setA ((← get).a ||| rm)
  | .EOR => setA ((← get).a ^^^ rm)
  | .CMP => cmp (← get).a rm
  | .CPX => cmp (← get).x rm
  | .CPY => cmp (← get).y rm
  | .BIT => modify fun n =>
      { n with p := setFlag (setFlag (setFlag n.p Z (n.a &&& rm == 0)) V (rm &&& 0x40 != 0)) N (rm &&& 0x80 != 0) }
  | .ASL => rmw fun m c => let (r, c) := aslF m c; (r, some c)
  | .LSR => rmw fun m c => let (r, c) := lsrF m c; (r, some c)
  | .ROL => rmw fun m c => let (r, c) := rolF m c; (r, some c)
  | .ROR => rmw fun m c => let (r, c) := rorF m c; (r, some c)
  | .INC => rmw fun m _ => (m + 1, none)
  | .DEC => rmw fun m _ => (m - 1, none)
  | .AAL => accOp aslF
  | .LAR => accOp lsrF
  | .RAL => accOp rolF
  | .RAR => accOp rorF
  | .INX => setX ((← get).x + 1)
  | .INY => setY ((← get).y + 1)
  | .DEX => setX ((← get).x - 1)
  | .DEY => setY ((← get).y - 1)
  | .TAX => setX (← get).a
  | .TAY => setY (← get).a
  | .TXA => setA (← get).x
  | .TYA => setA (← get).y
  | .TSX => setX (← get).s
  | .TXS => modify fun n => { n with s := n.x }
  | .CLC => modP (setFlag · C false)
  | .SEC => modP (setFlag · C true)
  | .CLI => modP (setFlag · I false); fault "CLI (IRQs not modelled)"
  | .SEI => modP (setFlag · I true)
  | .CLD => modP (setFlag · D false)
  | .SED => modP (setFlag · D true)
  | .CLV => modP (setFlag · V false)
  | .NOP => pure ()
  | .BCC => branch !(← flag C)
  | .BCS => branch (← flag C)
  | .BNE => branch !(← flag Z)
  | .BEQ => branch (← flag Z)
  | .BPL => branch !(← flag N)
  | .BMI => branch (← flag N)
  | .BVC => branch !(← flag V)
  | .BVS => branch (← flag V)
  | .JMP => modify fun n => { n with pc := n.ta }
  | .JSR =>
    let _ ← rd (← get).pc
    let pc := (← get).pc - 1
    push (pc >>> 8).toUInt8; push pc.toUInt8
    modify fun n => { n with pc := n.ta }
  | .RTS =>
    let s ← pullS
    let _ ← rd (← get).pc; let _ ← rd (← get).pc
    let lo ← rd s
    let s ← pullS
    let hi ← rd s
    modify fun n => { n with pc := (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + 1 }
  | .RTI =>
    let s ← pullS
    let _ ← rd (← get).pc
    let p ← rd s
    modP fun _ => p &&& 0xCF
    let lo ← rd (← pullS); let hi ← rd (← pullS)
    modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) }
    if p &&& I == 0 then fault "RTI cleared I (IRQs not modelled)"
  | .PHA => push (← get).a
  | .PHP => push ((← get).p ||| B ||| U)
  | .PLA =>
    let s ← pullS
    let _ ← rd (← get).pc
    setA (← rd s)
  | .PLP =>
    let s ← pullS
    let _ ← rd (← get).pc
    let p ← rd s
    modP fun _ => p &&& 0xCF
    if p &&& I == 0 then fault "PLP cleared I (IRQs not modelled)"
  | .BRK =>
    modify fun n => { n with pc := n.pc + 1 }
    let pc := (← get).pc
    push (pc >>> 8).toUInt8; push pc.toUInt8
    let vec : UInt16 := if (← get).nmiShould then 0xFFFA else 0xFFFE
    modify fun n => { n with nmiShould := false }
    push ((← get).p ||| B ||| U)
    modP (· ||| I)
    let lo ← rd vec; let hi ← rd (vec + 1)
    modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8), nmiDelay := false }
  | .ILL => pure ()

/-- Interrupt sequence at the end of `CPU::tick`. -/
def interrupt : M Unit := do
  let _ ← rd (← get).pc; let _ ← rd (← get).pc
  let pc := (← get).pc
  push (pc >>> 8).toUInt8; push pc.toUInt8
  let nmi := (← get).nmiShould
  unless nmi do fault "IRQ sequence (not modelled)"
  let vec : UInt16 := if nmi then 0xFFFA else 0xFFFE
  modify fun n => { n with nmiShould := false }
  push ((← get).p ||| U)
  modP (· ||| I)
  let lo ← rd vec; let hi ← rd (vec + 1)
  modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) }

/-- `CPU::tick`: one instruction (+ interrupt sequence). -/
def cpuTick : M Unit := do
  if (← get).frozen then return
  let pc0 := (← get).pc
  let opc ← fetch
  let (mn, md) := opTable[opc.toNat]!
  if mn == .ILL then
    fault s!"unofficial opcode ${opc} at ${pc0}"
    return
  addr md
  exec mn
  if (← get).nmiDelay then interrupt

end NesMario
