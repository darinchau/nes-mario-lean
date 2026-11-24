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
  else if a >= 0x6000 then (n, n.prgRam.get! (a - 0x6000).toNat)
  /- `$4020-$5FFF` (expansion) is unmapped in cynes' NROM, so `Mapper::read_cpu` returns
  `get_open_bus()`. -/
  else (n, n.openBus)

/-- `NES::write_cpu` (no timing). -/
def writeCpu (n : Nes) (a : UInt16) (v : UInt8) : Nes :=
  let n := { n with openBus := v }
  if a < 0x2000 then { n with ram := n.ram.set! (a &&& 0x7FF).toNat v }
  else if a < 0x4000 then Ppu.regWrite n (a &&& 7) v
  else if a == 0x4016 then (if v &&& 1 == 0 then { n with sh1 := n.pad1, sh2 := n.pad2 } else n)
  else if a == 0x4014 then { n with dmaPending := true, dmaPage := v }
  else if a == 0x4015 then (if v &&& 0x10 != 0 then n.setFault "DMC enabled (not modelled)" else n)
  else if a >= 0x6000 && a < 0x8000 then { n with prgRam := n.prgRam.set! (a - 0x6000).toNat v }
  else n

@[inline] def ppu3pre (n : Nes) : Nes := Ppu.tick (Ppu.tick n)

@[inline] def rawRead (n : Nes) (a : UInt16) : Nes × UInt8 :=
  let (n, v) := readCpu (ppu3pre (apuTick n)) a
  (poll (Ppu.tick { n with openBus := v }), v)

@[inline] def rawWrite (n : Nes) (a : UInt16) (v : UInt8) : Nes :=
  poll (Ppu.tick (writeCpu (ppu3pre (apuTick n)) a v))

@[inline] def rawDummy (n : Nes) : Nes := poll (Ppu.tick (ppu3pre (apuTick n)))

/-- The 256 OAM `read`/`write` pairs of a DMA, as an explicit recursion on a fuel argument.

(`Id.run do … for i in [0:256]` has *no* equation lemmas, which blocks every proof about `dma`;
see `NesMario/Proofs/Cong.lean`.  The fuel is always `256` at the call site, and `i` counts
`0, 1, …, 255` exactly as the `for` loop did, so this is behaviour-identical — pinned by
`python tools/difftest.py` on the full TAS, which performs an OAM DMA on every frame.) -/
def dmaLoop (base : UInt16) (i : Nat) : Nat → Nes → Nes
  | 0, n => n
  | fuel + 1, n =>
    let (n', v) := rawRead n (base + i.toUInt16)
    dmaLoop base (i + 1) fuel (rawWrite n' 0x2004 v)

/-- `APU::perform_pending_dma`: 1-2 alignment cycles + 256 read/write pairs. -/
def dma (n : Nes) : Nes :=
  let n := { n with dmaPending := false }
  let n := if !n.apuLatch then rawDummy n else n
  let n := rawDummy n
  dmaLoop (n.dmaPage.toUInt16 <<< 8) 0 256 n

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

/-- Mnemonics; `AAL/LAR/RAL/RAR` are the accumulator forms of ASL/LSR/ROL/ROR, and the
unofficial opcodes follow cynes' naming (`SLO RLA SRE RRA SAX LAX DCP ISC ANC ALR ARR SBX LAS
SHA SHX SHY TAS ANE LXA USB JAM`). -/
inductive Mn
  | AAL | ADC | ALR | ANC | AND | ANE | ARR | ASL | BCC | BCS | BEQ | BIT | BMI | BNE | BPL | BRK
  | BVC | BVS | CLC | CLD | CLI | CLV | CMP | CPX | CPY | DCP | DEC | DEX | DEY | EOR | INC | INX
  | INY | ISC | JAM | JMP | JSR | LAR | LAS | LAX | LDA | LDX | LDY | LSR | LXA | NOP | ORA | PHA
  | PHP | PLA | PLP | RAL | RAR | RLA | ROL | ROR | RRA | RTI | RTS | SAX | SBC | SBX | SEC | SED
  | SEI | SHA | SHX | SHY | SLO | SRE | STA | STX | STY | TAS | TAX | TAY | TSX | TXA | TXS | TYA
  | USB
  deriving Repr, BEq, Inhabited

/-- Decode table generated verbatim from cynes `src/cpu.cpp` `ADDRESSING_MODES`/`INSTRUCTIONS`
(`python tools/ace_opcodes.py --check` verifies it; `--emit` regenerates it). -/
def opTable : Array (Mn × Mode) := #[
    (.BRK, .imp), (.ORA, .ixr), (.JAM, .acc), (.SLO, .ixr), (.NOP, .zpr), (.ORA, .zpr), (.ASL, .zpr), (.SLO, .zpr),
    (.PHP, .imp), (.ORA, .imm), (.AAL, .acc), (.ANC, .imm), (.NOP, .abr), (.ORA, .abr), (.ASL, .abr), (.SLO, .abr),
    (.BPL, .rel), (.ORA, .iyr), (.JAM, .acc), (.SLO, .iym), (.NOP, .zxr), (.ORA, .zxr), (.ASL, .zxr), (.SLO, .zxr),
    (.CLC, .imp), (.ORA, .ayr), (.NOP, .imp), (.SLO, .aym), (.NOP, .axr), (.ORA, .axr), (.ASL, .axm), (.SLO, .axm),
    (.JSR, .abw), (.AND, .ixr), (.JAM, .acc), (.RLA, .ixr), (.BIT, .zpr), (.AND, .zpr), (.ROL, .zpr), (.RLA, .zpr),
    (.PLP, .imp), (.AND, .imm), (.RAL, .acc), (.ANC, .imm), (.BIT, .abr), (.AND, .abr), (.ROL, .abr), (.RLA, .abr),
    (.BMI, .rel), (.AND, .iyr), (.JAM, .acc), (.RLA, .iym), (.NOP, .zxr), (.AND, .zxr), (.ROL, .zxr), (.RLA, .zxr),
    (.SEC, .imp), (.AND, .ayr), (.NOP, .imp), (.RLA, .aym), (.NOP, .axr), (.AND, .axr), (.ROL, .axm), (.RLA, .axm),
    (.RTI, .imp), (.EOR, .ixr), (.JAM, .acc), (.SRE, .ixr), (.NOP, .zpr), (.EOR, .zpr), (.LSR, .zpr), (.SRE, .zpr),
    (.PHA, .imp), (.EOR, .imm), (.LAR, .acc), (.ALR, .imm), (.JMP, .abw), (.EOR, .abr), (.LSR, .abr), (.SRE, .abr),
    (.BVC, .rel), (.EOR, .iyr), (.JAM, .acc), (.SRE, .iym), (.NOP, .zxr), (.EOR, .zxr), (.LSR, .zxr), (.SRE, .zxr),
    (.CLI, .imp), (.EOR, .ayr), (.NOP, .imp), (.SRE, .aym), (.NOP, .axr), (.EOR, .axr), (.LSR, .axm), (.SRE, .axm),
    (.RTS, .imp), (.ADC, .ixr), (.JAM, .acc), (.RRA, .ixr), (.NOP, .zpr), (.ADC, .zpr), (.ROR, .zpr), (.RRA, .zpr),
    (.PLA, .imp), (.ADC, .imm), (.RAR, .acc), (.ARR, .imm), (.JMP, .ind), (.ADC, .abr), (.ROR, .abr), (.RRA, .abr),
    (.BVS, .rel), (.ADC, .iyr), (.JAM, .acc), (.RRA, .iym), (.NOP, .zxr), (.ADC, .zxr), (.ROR, .zxr), (.RRA, .zxr),
    (.SEI, .imp), (.ADC, .ayr), (.NOP, .imp), (.RRA, .aym), (.NOP, .axr), (.ADC, .axr), (.ROR, .axm), (.RRA, .axm),
    (.NOP, .imm), (.STA, .ixw), (.NOP, .imm), (.SAX, .ixw), (.STY, .zpw), (.STA, .zpw), (.STX, .zpw), (.SAX, .zpw),
    (.DEY, .imp), (.NOP, .imm), (.TXA, .imp), (.ANE, .imm), (.STY, .abw), (.STA, .abw), (.STX, .abw), (.SAX, .abw),
    (.BCC, .rel), (.STA, .iyw), (.JAM, .acc), (.SHA, .iyw), (.STY, .zxw), (.STA, .zxw), (.STX, .zyw), (.SAX, .zyw),
    (.TYA, .imp), (.STA, .ayw), (.TXS, .imp), (.TAS, .ayw), (.SHY, .axw), (.STA, .axw), (.SHX, .ayw), (.SHA, .ayw),
    (.LDY, .imm), (.LDA, .ixr), (.LDX, .imm), (.LAX, .ixr), (.LDY, .zpr), (.LDA, .zpr), (.LDX, .zpr), (.LAX, .zpr),
    (.TAY, .imp), (.LDA, .imm), (.TAX, .imp), (.LXA, .imm), (.LDY, .abr), (.LDA, .abr), (.LDX, .abr), (.LAX, .abr),
    (.BCS, .rel), (.LDA, .iyr), (.JAM, .acc), (.LAX, .iyr), (.LDY, .zxr), (.LDA, .zxr), (.LDX, .zyr), (.LAX, .zyr),
    (.CLV, .imp), (.LDA, .ayr), (.TSX, .imp), (.LAS, .ayr), (.LDY, .axr), (.LDA, .axr), (.LDX, .ayr), (.LAX, .ayr),
    (.CPY, .imm), (.CMP, .ixr), (.NOP, .imm), (.DCP, .ixr), (.CPY, .zpr), (.CMP, .zpr), (.DEC, .zpr), (.DCP, .zpr),
    (.INY, .imp), (.CMP, .imm), (.DEX, .imp), (.SBX, .imm), (.CPY, .abr), (.CMP, .abr), (.DEC, .abr), (.DCP, .abr),
    (.BNE, .rel), (.CMP, .iyr), (.JAM, .acc), (.DCP, .iym), (.NOP, .zxr), (.CMP, .zxr), (.DEC, .zxr), (.DCP, .zxr),
    (.CLD, .imp), (.CMP, .ayr), (.NOP, .imp), (.DCP, .aym), (.NOP, .axr), (.CMP, .axr), (.DEC, .axm), (.DCP, .axm),
    (.CPX, .imm), (.SBC, .ixr), (.NOP, .imm), (.ISC, .ixr), (.CPX, .zpr), (.SBC, .zpr), (.INC, .zpr), (.ISC, .zpr),
    (.INX, .imp), (.SBC, .imm), (.NOP, .imp), (.USB, .imm), (.CPX, .abr), (.SBC, .abr), (.INC, .abr), (.ISC, .abr),
    (.BEQ, .rel), (.SBC, .iyr), (.JAM, .acc), (.ISC, .iym), (.NOP, .zxr), (.SBC, .zxr), (.INC, .zxr), (.ISC, .zxr),
    (.SED, .imp), (.SBC, .ayr), (.NOP, .imp), (.ISC, .aym), (.NOP, .axr), (.SBC, .axr), (.INC, .axm), (.ISC, .axm)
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
  -- Unofficial read-modify-write opcodes (`op_dcp`/`op_isc`/`op_rla`/`op_rra`/`op_slo`/`op_sre`):
  -- cynes writes the old value to the target, computes, then writes the result, and its flag
  -- order is reproduced exactly (e.g. `DCP` sets C/Z/N from the compare against the *decremented*
  -- value, `RRA`/`ISC` feed the ALU with a carry that is then overwritten by the ALU's carry).
  | .SLO => do
    let ta ← getTa
    let m := (← get).rm
    wr ta m
    let r := m <<< 1
    modP (setFlag · C (m &&& 0x80 != 0))
    setA ((← get).a ||| r)
    wr ta r
    setRm r
  | .RLA => do
    let ta ← getTa
    let m := (← get).rm
    wr ta m
    let r := (if (← flag C) then (1 : UInt8) else 0) ||| (m <<< 1)
    modP (setFlag · C (m &&& 0x80 != 0))
    setA ((← get).a &&& r)
    wr ta r
    setRm r
  | .SRE => do
    let ta ← getTa
    let m := (← get).rm
    wr ta m
    let r := m >>> 1
    modP (setFlag · C (m &&& 0x01 != 0))
    setA ((← get).a ^^^ r)
    wr ta r
    setRm r
  | .RRA => do
    let ta ← getTa
    let m := (← get).rm
    wr ta m
    let c0 := m &&& 0x01 != 0
    let r := (if (← flag C) then (0x80 : UInt8) else 0) ||| (m >>> 1)
    modP (setFlag · C c0)
    adc r
    wr ta r
    setRm r
  | .DCP => do
    let ta ← getTa
    let m := (← get).rm
    wr ta m
    let r := m - 1
    let a := (← get).a
    cmp a r
    wr ta r
    setRm r
  | .ISC => do
    let ta ← getTa
    let m := (← get).rm
    wr ta m
    let r := m + 1
    adc (r ^^^ 0xFF)
    wr ta r
    setRm r
  | .SAX => wr (← getTa) ((← get).a &&& (← get).x)
  -- Unofficial read opcodes.
  | .LAX => setA rm; setX rm
  | .LXA => setA rm; setX rm
  | .LAS => modify fun n => let r := n.rm &&& n.s; { n with a := r, x := r, s := r }
  | .ANC => do
    let a := (← get).a &&& rm
    setA a
    modP (setFlag · C (a &&& 0x80 != 0))
  | .ALR => do
    let a := (← get).a &&& rm
    modP (setFlag · C (a &&& 0x01 != 0))
    setA (a >>> 1)
  | .ARR => do
    let a := (← get).a &&& rm
    let r := (if (← flag C) then (0x80 : UInt8) else 0) ||| (a >>> 1)
    let p := setNZ (setFlag (setFlag (← get).p C (r &&& 0x40 != 0)) V
      ((r &&& 0x40 != 0) != (r &&& 0x20 != 0))) r
    modify fun n => { n with a := r, p := p }
  | .SBX => do
    let ax := (← get).x &&& (← get).a
    let r := ax - rm
    modify fun n => { n with x := r, p := setNZ (setFlag n.p C (ax >= rm)) r }
  | .ANE => modify fun n => { n with a := (n.a ||| 0xEE) &&& n.x &&& rm }
  | .USB => adc (rm ^^^ 0xFF)
  -- Unofficial stores; the "unstable" high-byte behaviour is copied from cynes verbatim.
  | .SHA => do
    let ta ← getTa
    let ah : UInt8 := (ta >>> 8).toUInt8 + 1
    wr ta ((← get).a &&& (← get).x &&& ah)
  | .SHX => do
    let ta ← getTa
    let ah : UInt8 := (ta >>> 8).toUInt8 + 1
    let v := (← get).x &&& ah
    wr ((v.toUInt16 <<< 8) ||| (ta &&& 0xFF)) v
  | .SHY => do
    let ta ← getTa
    let ah : UInt8 := (ta >>> 8).toUInt8 + 1
    let v := (← get).y &&& ah
    wr ((v.toUInt16 <<< 8) ||| (ta &&& 0xFF)) v
  | .TAS => do
    let ta ← getTa
    let ah : UInt8 := (ta >>> 8).toUInt8 + 1
    let s := (← get).a &&& (← get).x
    modify fun n => { n with s := s }
    wr ta (s &&& ah)
  -- `op_jam`: cynes sets `_frozen`; `NES::step` then returns immediately for every later frame.
  | .JAM => modify fun n => { n with frozen := true }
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
  | .CLI => modP (setFlag · I false)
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
  let opc ← fetch
  let (mn, md) := opTable[opc.toNat]!
  addr md
  exec mn
  if (← get).nmiDelay then interrupt

/-- Like `Nes.step` (see `NesMario/Nes.lean`), but also counts how many times each opcode byte was
*executed*. The byte is read from the CPU bus at `pc`, i.e. exactly the byte `fetch` is about to
consume, so the counts describe the same instruction stream cynes executes. Used only by
`tools/ace_fuzz.py` (gate G3) for opcode coverage; `Nes.step` is untouched, so the replay path
that difftest exercises is unchanged. -/
def stepTrace (pad : UInt8) (n : Nes) (hits : Array Nat) : Nes × Array Nat := Id.run do
  let mut n := { n with pad1 := pad }
  let mut hits := hits
  for _ in [0:200000] do
    if n.frameReady then return ({ n with frameReady := false }, hits)
    if n.frozen then return (n, hits)
    let opc := (readCpu n n.pc).2
    hits := hits.set! opc.toNat (hits[opc.toNat]! + 1)
    n := (cpuTick.run n).2
  return (n.setFault "stepTrace: out of fuel", hits)

end NesMario
