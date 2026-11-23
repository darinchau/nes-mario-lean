import NesMario.Machine
/-!
# MOS 6502 (2A03: no decimal mode) instruction semantics

All 151 official opcodes. Unofficial opcodes set `Machine.fault` (the cartridge SMB never
executes them on intended paths; reaching one is itself a finding).
Cycle counts: base + page-cross (+1 on reads) + branch taken (+1) / page (+1).
-/
namespace NesMario
open Flag

@[inline] def getCpu : M Cpu := return (← get).cpu
@[inline] def modCpu (f : Cpu → Cpu) : M Unit := modify fun m => { m with cpu := f m.cpu }
@[inline] def addCyc (n : Nat) : M Unit := modCpu fun c => { c with cyc := c.cyc + n }

@[inline] def setFlag (p f : UInt8) (b : Bool) : UInt8 := if b then p ||| f else p &&& ~~~f
@[inline] def setNZ (p v : UInt8) : UInt8 :=
  setFlag (setFlag p Z (v == 0)) N (v &&& 0x80 != 0)

@[inline] def fetch8 : M UInt8 := do
  let c ← getCpu
  modCpu fun c => { c with pc := c.pc + 1 }
  read c.pc

@[inline] def fetch16 : M UInt16 := do
  let lo ← fetch8; let hi ← fetch8
  return lo.toUInt16 ||| (hi.toUInt16 <<< 8)

@[inline] def read16zp (a : UInt8) : M UInt16 := do
  let lo ← read a.toUInt16; let hi ← read (a + 1).toUInt16
  return lo.toUInt16 ||| (hi.toUInt16 <<< 8)

@[inline] def push (v : UInt8) : M Unit := do
  let c ← getCpu
  write (0x100 ||| c.s.toUInt16) v
  modCpu fun c => { c with s := c.s - 1 }

@[inline] def pull : M UInt8 := do
  modCpu fun c => { c with s := c.s + 1 }
  read (0x100 ||| (← getCpu).s.toUInt16)

@[inline] def pageCross (a b : UInt16) : Bool := (a &&& 0xFF00) != (b &&& 0xFF00)

/-- Addressing modes. `penalty`: whether a page-crossing indexed read costs +1 cycle. -/
inductive Mode | imp | acc | imm | zp | zpx | zpy | abs | abx | aby | ind | izx | izy | rel
  deriving Repr, BEq, Inhabited

/-- Effective address for memory modes; `pen` adds the page-cross cycle. -/
def ea (mode : Mode) (pen : Bool) : M UInt16 := do
  match mode with
  | .zp  => return (← fetch8).toUInt16
  | .zpx => return ((← fetch8) + (← getCpu).x).toUInt16
  | .zpy => return ((← fetch8) + (← getCpu).y).toUInt16
  | .abs => fetch16
  | .abx | .aby =>
    let b ← fetch16
    let c ← getCpu
    let i := if mode == .abx then c.x else c.y
    let a := b + i.toUInt16
    if pen && pageCross a b then addCyc 1
    return a
  | .izx => read16zp ((← fetch8) + (← getCpu).x)
  | .izy =>
    let b ← read16zp (← fetch8)
    let a := b + (← getCpu).y.toUInt16
    if pen && pageCross a b then addCyc 1
    return a
  | .ind =>
    let p ← fetch16
    let lo ← read p
    let hi ← read ((p &&& 0xFF00) ||| ((p + 1) &&& 0x00FF))   -- JMP ($xxFF) bug
    return lo.toUInt16 ||| (hi.toUInt16 <<< 8)
  | _ => do fault s!"ea: bad mode {repr mode}"; return 0

@[inline] def operand (mode : Mode) : M UInt8 := do
  match mode with
  | .imm => fetch8
  | .acc => return (← getCpu).a
  | m => read (← ea m true)

/-- Read-modify-write helper: returns (address?, old value). -/
def rmwLoad (mode : Mode) : M (Option UInt16 × UInt8) := do
  if mode == .acc then return (none, (← getCpu).a)
  let a ← ea mode false
  return (some a, ← read a)

def rmwStore (a : Option UInt16) (v : UInt8) : M Unit := do
  match a with
  | none => modCpu fun c => { c with a := v }
  | some a => write a v

def adcCore (v : UInt8) : M Unit := modCpu fun c =>
  let carry : UInt16 := if c.p &&& C != 0 then 1 else 0
  let sum : UInt16 := c.a.toUInt16 + v.toUInt16 + carry
  let r := sum.toUInt8
  let ov := (~~~(c.a ^^^ v) &&& (c.a ^^^ r) &&& 0x80) != 0
  let p := setFlag (setFlag (setNZ c.p r) C (sum > 0xFF)) V ov
  { c with a := r, p }

def compare (reg v : UInt8) : M Unit := modCpu fun c =>
  { c with p := setFlag (setNZ c.p (reg - v)) C (reg >= v) }

def branch (cond : Bool) : M Unit := do
  let off ← fetch8
  if cond then
    let c ← getCpu
    let tgt := c.pc + off.toInt8.toInt16.toUInt16
    addCyc (if pageCross c.pc tgt then 2 else 1)
    modCpu fun c => { c with pc := tgt }

def interrupt (vec : UInt16) (brk : Bool) : M Unit := do
  let c ← getCpu
  push (c.pc >>> 8).toUInt8; push c.pc.toUInt8
  push (c.p ||| U ||| (if brk then B else 0))
  let lo ← read vec; let hi ← read (vec + 1)
  modCpu fun c => { c with p := c.p ||| I, pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8), cyc := c.cyc + 7 }

inductive Mn | ADC | AND | ASL | BCC | BCS | BEQ | BIT | BMI | BNE | BPL | BRK | BVC | BVS | CLC | CLD | CLI | CLV | CMP | CPX | CPY | DEC | DEX | DEY | EOR | INC | INX | INY | JMP | JSR | LDA | LDX | LDY | LSR | NOP | ORA | PHA | PHP | PLA | PLP | ROL | ROR | RTI | RTS | SBC | SEC | SED | SEI | STA | STX | STY | TAX | TAY | TSX | TXA | TXS | TYA | ILL
  deriving Repr, BEq, Inhabited

/-- (mnemonic index, mode, base cycles) decode table entry. -/
structure Op where
  mn : Mn
  mode : Mode
  cyc : Nat
  deriving Inhabited

def opTable : Array Op := Id.run do
  let mut t : Array Op := Array.replicate 256 { mn := .ILL, mode := .imp, cyc := 2 }
  let ent : List (Nat × Mn × Mode × Nat) := [
    (0x69,.ADC,.imm,2),(0x65,.ADC,.zp,3),(0x75,.ADC,.zpx,4),(0x6D,.ADC,.abs,4),(0x7D,.ADC,.abx,4),(0x79,.ADC,.aby,4),(0x61,.ADC,.izx,6),(0x71,.ADC,.izy,5),
    (0x29,.AND,.imm,2),(0x25,.AND,.zp,3),(0x35,.AND,.zpx,4),(0x2D,.AND,.abs,4),(0x3D,.AND,.abx,4),(0x39,.AND,.aby,4),(0x21,.AND,.izx,6),(0x31,.AND,.izy,5),
    (0x0A,.ASL,.acc,2),(0x06,.ASL,.zp,5),(0x16,.ASL,.zpx,6),(0x0E,.ASL,.abs,6),(0x1E,.ASL,.abx,7),
    (0x90,.BCC,.rel,2),(0xB0,.BCS,.rel,2),(0xF0,.BEQ,.rel,2),(0x30,.BMI,.rel,2),(0xD0,.BNE,.rel,2),(0x10,.BPL,.rel,2),(0x50,.BVC,.rel,2),(0x70,.BVS,.rel,2),
    (0x24,.BIT,.zp,3),(0x2C,.BIT,.abs,4),(0x00,.BRK,.imp,7),
    (0x18,.CLC,.imp,2),(0xD8,.CLD,.imp,2),(0x58,.CLI,.imp,2),(0xB8,.CLV,.imp,2),
    (0xC9,.CMP,.imm,2),(0xC5,.CMP,.zp,3),(0xD5,.CMP,.zpx,4),(0xCD,.CMP,.abs,4),(0xDD,.CMP,.abx,4),(0xD9,.CMP,.aby,4),(0xC1,.CMP,.izx,6),(0xD1,.CMP,.izy,5),
    (0xE0,.CPX,.imm,2),(0xE4,.CPX,.zp,3),(0xEC,.CPX,.abs,4),(0xC0,.CPY,.imm,2),(0xC4,.CPY,.zp,3),(0xCC,.CPY,.abs,4),
    (0xC6,.DEC,.zp,5),(0xD6,.DEC,.zpx,6),(0xCE,.DEC,.abs,6),(0xDE,.DEC,.abx,7),(0xCA,.DEX,.imp,2),(0x88,.DEY,.imp,2),
    (0x49,.EOR,.imm,2),(0x45,.EOR,.zp,3),(0x55,.EOR,.zpx,4),(0x4D,.EOR,.abs,4),(0x5D,.EOR,.abx,4),(0x59,.EOR,.aby,4),(0x41,.EOR,.izx,6),(0x51,.EOR,.izy,5),
    (0xE6,.INC,.zp,5),(0xF6,.INC,.zpx,6),(0xEE,.INC,.abs,6),(0xFE,.INC,.abx,7),(0xE8,.INX,.imp,2),(0xC8,.INY,.imp,2),
    (0x4C,.JMP,.abs,3),(0x6C,.JMP,.ind,5),(0x20,.JSR,.abs,6),
    (0xA9,.LDA,.imm,2),(0xA5,.LDA,.zp,3),(0xB5,.LDA,.zpx,4),(0xAD,.LDA,.abs,4),(0xBD,.LDA,.abx,4),(0xB9,.LDA,.aby,4),(0xA1,.LDA,.izx,6),(0xB1,.LDA,.izy,5),
    (0xA2,.LDX,.imm,2),(0xA6,.LDX,.zp,3),(0xB6,.LDX,.zpy,4),(0xAE,.LDX,.abs,4),(0xBE,.LDX,.aby,4),
    (0xA0,.LDY,.imm,2),(0xA4,.LDY,.zp,3),(0xB4,.LDY,.zpx,4),(0xAC,.LDY,.abs,4),(0xBC,.LDY,.abx,4),
    (0x4A,.LSR,.acc,2),(0x46,.LSR,.zp,5),(0x56,.LSR,.zpx,6),(0x4E,.LSR,.abs,6),(0x5E,.LSR,.abx,7),
    (0xEA,.NOP,.imp,2),
    (0x09,.ORA,.imm,2),(0x05,.ORA,.zp,3),(0x15,.ORA,.zpx,4),(0x0D,.ORA,.abs,4),(0x1D,.ORA,.abx,4),(0x19,.ORA,.aby,4),(0x01,.ORA,.izx,6),(0x11,.ORA,.izy,5),
    (0x48,.PHA,.imp,3),(0x08,.PHP,.imp,3),(0x68,.PLA,.imp,4),(0x28,.PLP,.imp,4),
    (0x2A,.ROL,.acc,2),(0x26,.ROL,.zp,5),(0x36,.ROL,.zpx,6),(0x2E,.ROL,.abs,6),(0x3E,.ROL,.abx,7),
    (0x6A,.ROR,.acc,2),(0x66,.ROR,.zp,5),(0x76,.ROR,.zpx,6),(0x6E,.ROR,.abs,6),(0x7E,.ROR,.abx,7),
    (0x40,.RTI,.imp,6),(0x60,.RTS,.imp,6),
    (0xE9,.SBC,.imm,2),(0xE5,.SBC,.zp,3),(0xF5,.SBC,.zpx,4),(0xED,.SBC,.abs,4),(0xFD,.SBC,.abx,4),(0xF9,.SBC,.aby,4),(0xE1,.SBC,.izx,6),(0xF1,.SBC,.izy,5),
    (0x38,.SEC,.imp,2),(0xF8,.SED,.imp,2),(0x78,.SEI,.imp,2),
    (0x85,.STA,.zp,3),(0x95,.STA,.zpx,4),(0x8D,.STA,.abs,4),(0x9D,.STA,.abx,5),(0x99,.STA,.aby,5),(0x81,.STA,.izx,6),(0x91,.STA,.izy,6),
    (0x86,.STX,.zp,3),(0x96,.STX,.zpy,4),(0x8E,.STX,.abs,4),(0x84,.STY,.zp,3),(0x94,.STY,.zpx,4),(0x8C,.STY,.abs,4),
    (0xAA,.TAX,.imp,2),(0xA8,.TAY,.imp,2),(0xBA,.TSX,.imp,2),(0x8A,.TXA,.imp,2),(0x9A,.TXS,.imp,2),(0x98,.TYA,.imp,2)]
  for (o, mn, mode, cyc) in ent do
    t := t.set! o { mn, mode, cyc }
  return t

/-- Execute one instruction. -/
def step : M Unit := do
  let pc0 := (← getCpu).pc
  let opc ← fetch8
  let op := opTable[opc.toNat]!
  addCyc op.cyc
  let md := op.mode
  let setA (v : UInt8) : M Unit := modCpu fun c => { c with a := v, p := setNZ c.p v }
  let setX (v : UInt8) : M Unit := modCpu fun c => { c with x := v, p := setNZ c.p v }
  let setY (v : UInt8) : M Unit := modCpu fun c => { c with y := v, p := setNZ c.p v }
  let flag (f : UInt8) : M Bool := return (← getCpu).p &&& f != 0
  let setF (f : UInt8) (b : Bool) : M Unit := modCpu fun c => { c with p := setFlag c.p f b }
  match op.mn with
  | .LDA => setA (← operand md)
  | .LDX => setX (← operand md)
  | .LDY => setY (← operand md)
  | .STA => write (← ea md false) (← getCpu).a
  | .STX => write (← ea md false) (← getCpu).x
  | .STY => write (← ea md false) (← getCpu).y
  | .ADC => adcCore (← operand md)
  | .SBC => adcCore (~~~(← operand md))
  | .AND => let v ← operand md; setA ((← getCpu).a &&& v)
  | .ORA => let v ← operand md; setA ((← getCpu).a ||| v)
  | .EOR => let v ← operand md; setA ((← getCpu).a ^^^ v)
  | .CMP => let v ← operand md; compare (← getCpu).a v
  | .CPX => let v ← operand md; compare (← getCpu).x v
  | .CPY => let v ← operand md; compare (← getCpu).y v
  | .BIT =>
    let v ← operand md
    modCpu fun c => { c with p := setFlag (setFlag (setFlag c.p Z (c.a &&& v == 0)) N (v &&& 0x80 != 0)) V (v &&& 0x40 != 0) }
  | .ASL | .LSR | .ROL | .ROR =>
    let (a, v) ← rmwLoad md
    let cin := (← flag C)
    let (r, cout) := match op.mn with
      | .ASL => (v <<< 1, v &&& 0x80 != 0)
      | .LSR => (v >>> 1, v &&& 1 != 0)
      | .ROL => ((v <<< 1) ||| (if cin then 1 else 0), v &&& 0x80 != 0)
      | _     => ((v >>> 1) ||| (if cin then 0x80 else 0), v &&& 1 != 0)
    rmwStore a r
    modCpu fun c => { c with p := setFlag (setNZ c.p r) C cout }
  | .INC | .DEC =>
    let (a, v) ← rmwLoad md
    let r := if op.mn == Mn.INC then v + 1 else v - 1
    rmwStore a r
    modCpu fun c => { c with p := setNZ c.p r }
  | .INX => setX ((← getCpu).x + 1)
  | .INY => setY ((← getCpu).y + 1)
  | .DEX => setX ((← getCpu).x - 1)
  | .DEY => setY ((← getCpu).y - 1)
  | .TAX => setX (← getCpu).a
  | .TAY => setY (← getCpu).a
  | .TXA => setA (← getCpu).x
  | .TYA => setA (← getCpu).y
  | .TSX => setX (← getCpu).s
  | .TXS => modCpu fun c => { c with s := c.x }
  | .PHA => push (← getCpu).a
  | .PHP => push ((← getCpu).p ||| B ||| U)
  | .PLA => setA (← pull)
  | .PLP => let v ← pull; modCpu fun c => { c with p := (v &&& ~~~B) ||| U }
  | .CLC => setF C false
  | .SEC => setF C true
  | .CLI => setF I false
  | .SEI => setF I true
  | .CLD => setF D false
  | .SED => setF D true
  | .CLV => setF V false
  | .NOP => pure ()
  | .BCC => branch !(← flag C)
  | .BCS => branch (← flag C)
  | .BNE => branch !(← flag Z)
  | .BEQ => branch (← flag Z)
  | .BPL => branch !(← flag N)
  | .BMI => branch (← flag N)
  | .BVC => branch !(← flag V)
  | .BVS => branch (← flag V)
  | .JMP => let a ← ea md false; modCpu fun c => { c with pc := a }
  | .JSR =>
    let a ← fetch16
    let ret := (← getCpu).pc - 1
    push (ret >>> 8).toUInt8; push ret.toUInt8
    modCpu fun c => { c with pc := a }
  | .RTS =>
    let lo ← pull; let hi ← pull
    modCpu fun c => { c with pc := (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + 1 }
  | .RTI =>
    let p ← pull; let lo ← pull; let hi ← pull
    modCpu fun c => { c with p := (p &&& ~~~B) ||| U, pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) }
  | .BRK =>
    let _ ← fetch8
    interrupt 0xFFFE true
  | _ =>
    fault s!"illegal opcode ${opc} at ${pc0}"

end NesMario
