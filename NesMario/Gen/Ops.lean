import NesMario.Gen.Exec

/-!
# Generated straight-line model (R2): per-opcode code

**Generated file — do not edit.** Produced by `tools/gen_ops.py` from the decode table in
`NesMario/Cpu.lean` (`opTable`, itself generated from cynes `src/cpu.cpp`). Regenerate with

```bash
python tools/gen_ops.py            # rewrite
python tools/gen_ops.py --check    # verify committed copy is current
```

Each `op_XX` is one 6502 opcode: the addressing-mode bus accesses of `NesMario/Cpu.lean`'s `addr`
are emitted straight-line (in cynes order, including dummy reads, dummy writes and the
page-crossing extra read), followed by the `exec` body from `NesMario/Gen/Exec.lean`. The
dispatcher is a 256-way `match`, which C compiles to a switch/jump table.
-/
namespace NesMario.Gen

/-- opcode 0x00: BRK imp -/
def op_00 (s : St) : St :=
  let s := rdA s s.pc
  e_BRK s

/-- opcode 0x01: ORA ixr -/
def op_01 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_ORA s s.rm

/-- opcode 0x02: JAM acc -/
def op_02 (s : St) : St :=
  let s := rdA s s.pc
  e_JAM s

/-- opcode 0x03: SLO ixr -/
def op_03 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_SLO s

/-- opcode 0x04: NOP zpr -/
def op_04 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_NOP s

/-- opcode 0x05: ORA zpr -/
def op_05 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_ORA s s.rm

/-- opcode 0x06: ASL zpr -/
def op_06 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_ASL s

/-- opcode 0x07: SLO zpr -/
def op_07 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_SLO s

/-- opcode 0x08: PHP imp -/
def op_08 (s : St) : St :=
  let s := rdA s s.pc
  e_PHP s

/-- opcode 0x09: ORA imm -/
def op_09 (s : St) : St :=
  let s := fch s
  e_ORA s s.rm

/-- opcode 0x0a: AAL acc -/
def op_0A (s : St) : St :=
  let s := rdA s s.pc
  e_AAL s

/-- opcode 0x0b: ANC imm -/
def op_0B (s : St) : St :=
  let s := fch s
  e_ANC s s.rm

/-- opcode 0x0c: NOP abr -/
def op_0C (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_NOP s

/-- opcode 0x0d: ORA abr -/
def op_0D (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_ORA s s.rm

/-- opcode 0x0e: ASL abr -/
def op_0E (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_ASL s

/-- opcode 0x0f: SLO abr -/
def op_0F (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_SLO s

/-- opcode 0x10: BPL rel -/
def op_10 (s : St) : St :=
  let s := fch s
  let o := s.rm
  let s := { s with ta := (if o &&& 0x80 != 0 then o.toUInt16 ||| 0xFF00 else o.toUInt16) }
  e_BPL s

/-- opcode 0x11: ORA iyr -/
def op_11 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_ORA s s.rm
  else
    let s := { s with ta := ta }
    e_ORA s s.rm

/-- opcode 0x12: JAM acc -/
def op_12 (s : St) : St :=
  let s := rdA s s.pc
  e_JAM s

/-- opcode 0x13: SLO iym -/
def op_13 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_SLO s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_SLO s

/-- opcode 0x14: NOP zxr -/
def op_14 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_NOP s

/-- opcode 0x15: ORA zxr -/
def op_15 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_ORA s s.rm

/-- opcode 0x16: ASL zxr -/
def op_16 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_ASL s

/-- opcode 0x17: SLO zxr -/
def op_17 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_SLO s

/-- opcode 0x18: CLC imp -/
def op_18 (s : St) : St :=
  let s := rdA s s.pc
  e_CLC s

/-- opcode 0x19: ORA ayr -/
def op_19 (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_ORA s s.rm
  else
    let s := { s with ta := ta }
    e_ORA s s.rm

/-- opcode 0x1a: NOP imp -/
def op_1A (s : St) : St :=
  let s := rdA s s.pc
  e_NOP s

/-- opcode 0x1b: SLO aym -/
def op_1B (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_SLO s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_SLO s

/-- opcode 0x1c: NOP axr -/
def op_1C (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_NOP s
  else
    let s := { s with ta := ta }
    e_NOP s

/-- opcode 0x1d: ORA axr -/
def op_1D (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_ORA s s.rm
  else
    let s := { s with ta := ta }
    e_ORA s s.rm

/-- opcode 0x1e: ASL axm -/
def op_1E (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_ASL s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_ASL s

/-- opcode 0x1f: SLO axm -/
def op_1F (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_SLO s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_SLO s

/-- opcode 0x20: JSR abw -/
def op_20 (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  e_JSR s

/-- opcode 0x21: AND ixr -/
def op_21 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_AND s s.rm

/-- opcode 0x22: JAM acc -/
def op_22 (s : St) : St :=
  let s := rdA s s.pc
  e_JAM s

/-- opcode 0x23: RLA ixr -/
def op_23 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_RLA s

/-- opcode 0x24: BIT zpr -/
def op_24 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_BIT s s.rm

/-- opcode 0x25: AND zpr -/
def op_25 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_AND s s.rm

/-- opcode 0x26: ROL zpr -/
def op_26 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_ROL s

/-- opcode 0x27: RLA zpr -/
def op_27 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_RLA s

/-- opcode 0x28: PLP imp -/
def op_28 (s : St) : St :=
  let s := rdA s s.pc
  e_PLP s

/-- opcode 0x29: AND imm -/
def op_29 (s : St) : St :=
  let s := fch s
  e_AND s s.rm

/-- opcode 0x2a: RAL acc -/
def op_2A (s : St) : St :=
  let s := rdA s s.pc
  e_RAL s

/-- opcode 0x2b: ANC imm -/
def op_2B (s : St) : St :=
  let s := fch s
  e_ANC s s.rm

/-- opcode 0x2c: BIT abr -/
def op_2C (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_BIT s s.rm

/-- opcode 0x2d: AND abr -/
def op_2D (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_AND s s.rm

/-- opcode 0x2e: ROL abr -/
def op_2E (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_ROL s

/-- opcode 0x2f: RLA abr -/
def op_2F (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_RLA s

/-- opcode 0x30: BMI rel -/
def op_30 (s : St) : St :=
  let s := fch s
  let o := s.rm
  let s := { s with ta := (if o &&& 0x80 != 0 then o.toUInt16 ||| 0xFF00 else o.toUInt16) }
  e_BMI s

/-- opcode 0x31: AND iyr -/
def op_31 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_AND s s.rm
  else
    let s := { s with ta := ta }
    e_AND s s.rm

/-- opcode 0x32: JAM acc -/
def op_32 (s : St) : St :=
  let s := rdA s s.pc
  e_JAM s

/-- opcode 0x33: RLA iym -/
def op_33 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_RLA s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_RLA s

/-- opcode 0x34: NOP zxr -/
def op_34 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_NOP s

/-- opcode 0x35: AND zxr -/
def op_35 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_AND s s.rm

/-- opcode 0x36: ROL zxr -/
def op_36 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_ROL s

/-- opcode 0x37: RLA zxr -/
def op_37 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_RLA s

/-- opcode 0x38: SEC imp -/
def op_38 (s : St) : St :=
  let s := rdA s s.pc
  e_SEC s

/-- opcode 0x39: AND ayr -/
def op_39 (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_AND s s.rm
  else
    let s := { s with ta := ta }
    e_AND s s.rm

/-- opcode 0x3a: NOP imp -/
def op_3A (s : St) : St :=
  let s := rdA s s.pc
  e_NOP s

/-- opcode 0x3b: RLA aym -/
def op_3B (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_RLA s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_RLA s

/-- opcode 0x3c: NOP axr -/
def op_3C (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_NOP s
  else
    let s := { s with ta := ta }
    e_NOP s

/-- opcode 0x3d: AND axr -/
def op_3D (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_AND s s.rm
  else
    let s := { s with ta := ta }
    e_AND s s.rm

/-- opcode 0x3e: ROL axm -/
def op_3E (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_ROL s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_ROL s

/-- opcode 0x3f: RLA axm -/
def op_3F (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_RLA s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_RLA s

/-- opcode 0x40: RTI imp -/
def op_40 (s : St) : St :=
  let s := rdA s s.pc
  e_RTI s

/-- opcode 0x41: EOR ixr -/
def op_41 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_EOR s s.rm

/-- opcode 0x42: JAM acc -/
def op_42 (s : St) : St :=
  let s := rdA s s.pc
  e_JAM s

/-- opcode 0x43: SRE ixr -/
def op_43 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_SRE s

/-- opcode 0x44: NOP zpr -/
def op_44 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_NOP s

/-- opcode 0x45: EOR zpr -/
def op_45 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_EOR s s.rm

/-- opcode 0x46: LSR zpr -/
def op_46 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_LSR s

/-- opcode 0x47: SRE zpr -/
def op_47 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_SRE s

/-- opcode 0x48: PHA imp -/
def op_48 (s : St) : St :=
  let s := rdA s s.pc
  e_PHA s

/-- opcode 0x49: EOR imm -/
def op_49 (s : St) : St :=
  let s := fch s
  e_EOR s s.rm

/-- opcode 0x4a: LAR acc -/
def op_4A (s : St) : St :=
  let s := rdA s s.pc
  e_LAR s

/-- opcode 0x4b: ALR imm -/
def op_4B (s : St) : St :=
  let s := fch s
  e_ALR s s.rm

/-- opcode 0x4c: JMP abw -/
def op_4C (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  e_JMP s

/-- opcode 0x4d: EOR abr -/
def op_4D (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_EOR s s.rm

/-- opcode 0x4e: LSR abr -/
def op_4E (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_LSR s

/-- opcode 0x4f: SRE abr -/
def op_4F (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_SRE s

/-- opcode 0x50: BVC rel -/
def op_50 (s : St) : St :=
  let s := fch s
  let o := s.rm
  let s := { s with ta := (if o &&& 0x80 != 0 then o.toUInt16 ||| 0xFF00 else o.toUInt16) }
  e_BVC s

/-- opcode 0x51: EOR iyr -/
def op_51 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_EOR s s.rm
  else
    let s := { s with ta := ta }
    e_EOR s s.rm

/-- opcode 0x52: JAM acc -/
def op_52 (s : St) : St :=
  let s := rdA s s.pc
  e_JAM s

/-- opcode 0x53: SRE iym -/
def op_53 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_SRE s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_SRE s

/-- opcode 0x54: NOP zxr -/
def op_54 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_NOP s

/-- opcode 0x55: EOR zxr -/
def op_55 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_EOR s s.rm

/-- opcode 0x56: LSR zxr -/
def op_56 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_LSR s

/-- opcode 0x57: SRE zxr -/
def op_57 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_SRE s

/-- opcode 0x58: CLI imp -/
def op_58 (s : St) : St :=
  let s := rdA s s.pc
  e_CLI s

/-- opcode 0x59: EOR ayr -/
def op_59 (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_EOR s s.rm
  else
    let s := { s with ta := ta }
    e_EOR s s.rm

/-- opcode 0x5a: NOP imp -/
def op_5A (s : St) : St :=
  let s := rdA s s.pc
  e_NOP s

/-- opcode 0x5b: SRE aym -/
def op_5B (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_SRE s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_SRE s

/-- opcode 0x5c: NOP axr -/
def op_5C (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_NOP s
  else
    let s := { s with ta := ta }
    e_NOP s

/-- opcode 0x5d: EOR axr -/
def op_5D (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_EOR s s.rm
  else
    let s := { s with ta := ta }
    e_EOR s s.rm

/-- opcode 0x5e: LSR axm -/
def op_5E (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_LSR s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_LSR s

/-- opcode 0x5f: SRE axm -/
def op_5F (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_SRE s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_SRE s

/-- opcode 0x60: RTS imp -/
def op_60 (s : St) : St :=
  let s := rdA s s.pc
  e_RTS s

/-- opcode 0x61: ADC ixr -/
def op_61 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_ADC s s.rm

/-- opcode 0x62: JAM acc -/
def op_62 (s : St) : St :=
  let s := rdA s s.pc
  e_JAM s

/-- opcode 0x63: RRA ixr -/
def op_63 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_RRA s

/-- opcode 0x64: NOP zpr -/
def op_64 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_NOP s

/-- opcode 0x65: ADC zpr -/
def op_65 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_ADC s s.rm

/-- opcode 0x66: ROR zpr -/
def op_66 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_ROR s

/-- opcode 0x67: RRA zpr -/
def op_67 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_RRA s

/-- opcode 0x68: PLA imp -/
def op_68 (s : St) : St :=
  let s := rdA s s.pc
  e_PLA s

/-- opcode 0x69: ADC imm -/
def op_69 (s : St) : St :=
  let s := fch s
  e_ADC s s.rm

/-- opcode 0x6a: RAR acc -/
def op_6A (s : St) : St :=
  let s := rdA s s.pc
  e_RAR s

/-- opcode 0x6b: ARR imm -/
def op_6B (s : St) : St :=
  let s := fch s
  e_ARR s s.rm

/-- opcode 0x6c: JMP ind -/
def op_6C (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let ptr := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ptr
  let l := s.rm
  let s := rdA s (if ptr &&& 0xFF == 0xFF then ptr &&& 0xFF00 else ptr + 1)
  let s := { s with ta := l.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  e_JMP s

/-- opcode 0x6d: ADC abr -/
def op_6D (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_ADC s s.rm

/-- opcode 0x6e: ROR abr -/
def op_6E (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_ROR s

/-- opcode 0x6f: RRA abr -/
def op_6F (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_RRA s

/-- opcode 0x70: BVS rel -/
def op_70 (s : St) : St :=
  let s := fch s
  let o := s.rm
  let s := { s with ta := (if o &&& 0x80 != 0 then o.toUInt16 ||| 0xFF00 else o.toUInt16) }
  e_BVS s

/-- opcode 0x71: ADC iyr -/
def op_71 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_ADC s s.rm
  else
    let s := { s with ta := ta }
    e_ADC s s.rm

/-- opcode 0x72: JAM acc -/
def op_72 (s : St) : St :=
  let s := rdA s s.pc
  e_JAM s

/-- opcode 0x73: RRA iym -/
def op_73 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_RRA s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_RRA s

/-- opcode 0x74: NOP zxr -/
def op_74 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_NOP s

/-- opcode 0x75: ADC zxr -/
def op_75 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_ADC s s.rm

/-- opcode 0x76: ROR zxr -/
def op_76 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_ROR s

/-- opcode 0x77: RRA zxr -/
def op_77 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_RRA s

/-- opcode 0x78: SEI imp -/
def op_78 (s : St) : St :=
  let s := rdA s s.pc
  e_SEI s

/-- opcode 0x79: ADC ayr -/
def op_79 (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_ADC s s.rm
  else
    let s := { s with ta := ta }
    e_ADC s s.rm

/-- opcode 0x7a: NOP imp -/
def op_7A (s : St) : St :=
  let s := rdA s s.pc
  e_NOP s

/-- opcode 0x7b: RRA aym -/
def op_7B (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_RRA s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_RRA s

/-- opcode 0x7c: NOP axr -/
def op_7C (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_NOP s
  else
    let s := { s with ta := ta }
    e_NOP s

/-- opcode 0x7d: ADC axr -/
def op_7D (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_ADC s s.rm
  else
    let s := { s with ta := ta }
    e_ADC s s.rm

/-- opcode 0x7e: ROR axm -/
def op_7E (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_ROR s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_ROR s

/-- opcode 0x7f: RRA axm -/
def op_7F (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_RRA s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_RRA s

/-- opcode 0x80: NOP imm -/
def op_80 (s : St) : St :=
  let s := fch s
  e_NOP s

/-- opcode 0x81: STA ixw -/
def op_81 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  e_STA s

/-- opcode 0x82: NOP imm -/
def op_82 (s : St) : St :=
  let s := fch s
  e_NOP s

/-- opcode 0x83: SAX ixw -/
def op_83 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  e_SAX s

/-- opcode 0x84: STY zpw -/
def op_84 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  e_STY s

/-- opcode 0x85: STA zpw -/
def op_85 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  e_STA s

/-- opcode 0x86: STX zpw -/
def op_86 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  e_STX s

/-- opcode 0x87: SAX zpw -/
def op_87 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  e_SAX s

/-- opcode 0x88: DEY imp -/
def op_88 (s : St) : St :=
  let s := rdA s s.pc
  e_DEY s

/-- opcode 0x89: NOP imm -/
def op_89 (s : St) : St :=
  let s := fch s
  e_NOP s

/-- opcode 0x8a: TXA imp -/
def op_8A (s : St) : St :=
  let s := rdA s s.pc
  e_TXA s

/-- opcode 0x8b: ANE imm -/
def op_8B (s : St) : St :=
  let s := fch s
  e_ANE s s.rm

/-- opcode 0x8c: STY abw -/
def op_8C (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  e_STY s

/-- opcode 0x8d: STA abw -/
def op_8D (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  e_STA s

/-- opcode 0x8e: STX abw -/
def op_8E (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  e_STX s

/-- opcode 0x8f: SAX abw -/
def op_8F (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  e_SAX s

/-- opcode 0x90: BCC rel -/
def op_90 (s : St) : St :=
  let s := fch s
  let o := s.rm
  let s := { s with ta := (if o &&& 0x80 != 0 then o.toUInt16 ||| 0xFF00 else o.toUInt16) }
  e_BCC s

/-- opcode 0x91: STA iyw -/
def op_91 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_STA s
  else
    let s := { s with ta := ta }
    e_STA s

/-- opcode 0x92: JAM acc -/
def op_92 (s : St) : St :=
  let s := rdA s s.pc
  e_JAM s

/-- opcode 0x93: SHA iyw -/
def op_93 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_SHA s
  else
    let s := { s with ta := ta }
    e_SHA s

/-- opcode 0x94: STY zxw -/
def op_94 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  e_STY s

/-- opcode 0x95: STA zxw -/
def op_95 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  e_STA s

/-- opcode 0x96: STX zyw -/
def op_96 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.y).toUInt16 }
  e_STX s

/-- opcode 0x97: SAX zyw -/
def op_97 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.y).toUInt16 }
  e_SAX s

/-- opcode 0x98: TYA imp -/
def op_98 (s : St) : St :=
  let s := rdA s s.pc
  e_TYA s

/-- opcode 0x99: STA ayw -/
def op_99 (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_STA s
  else
    let s := { s with ta := ta }
    e_STA s

/-- opcode 0x9a: TXS imp -/
def op_9A (s : St) : St :=
  let s := rdA s s.pc
  e_TXS s

/-- opcode 0x9b: TAS ayw -/
def op_9B (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_TAS s
  else
    let s := { s with ta := ta }
    e_TAS s

/-- opcode 0x9c: SHY axw -/
def op_9C (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_SHY s
  else
    let s := { s with ta := ta }
    e_SHY s

/-- opcode 0x9d: STA axw -/
def op_9D (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_STA s
  else
    let s := { s with ta := ta }
    e_STA s

/-- opcode 0x9e: SHX ayw -/
def op_9E (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_SHX s
  else
    let s := { s with ta := ta }
    e_SHX s

/-- opcode 0x9f: SHA ayw -/
def op_9F (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_SHA s
  else
    let s := { s with ta := ta }
    e_SHA s

/-- opcode 0xa0: LDY imm -/
def op_A0 (s : St) : St :=
  let s := fch s
  e_LDY s s.rm

/-- opcode 0xa1: LDA ixr -/
def op_A1 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_LDA s s.rm

/-- opcode 0xa2: LDX imm -/
def op_A2 (s : St) : St :=
  let s := fch s
  e_LDX s s.rm

/-- opcode 0xa3: LAX ixr -/
def op_A3 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_LAX s s.rm

/-- opcode 0xa4: LDY zpr -/
def op_A4 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_LDY s s.rm

/-- opcode 0xa5: LDA zpr -/
def op_A5 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_LDA s s.rm

/-- opcode 0xa6: LDX zpr -/
def op_A6 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_LDX s s.rm

/-- opcode 0xa7: LAX zpr -/
def op_A7 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_LAX s s.rm

/-- opcode 0xa8: TAY imp -/
def op_A8 (s : St) : St :=
  let s := rdA s s.pc
  e_TAY s

/-- opcode 0xa9: LDA imm -/
def op_A9 (s : St) : St :=
  let s := fch s
  e_LDA s s.rm

/-- opcode 0xaa: TAX imp -/
def op_AA (s : St) : St :=
  let s := rdA s s.pc
  e_TAX s

/-- opcode 0xab: LXA imm -/
def op_AB (s : St) : St :=
  let s := fch s
  e_LXA s s.rm

/-- opcode 0xac: LDY abr -/
def op_AC (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_LDY s s.rm

/-- opcode 0xad: LDA abr -/
def op_AD (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_LDA s s.rm

/-- opcode 0xae: LDX abr -/
def op_AE (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_LDX s s.rm

/-- opcode 0xaf: LAX abr -/
def op_AF (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_LAX s s.rm

/-- opcode 0xb0: BCS rel -/
def op_B0 (s : St) : St :=
  let s := fch s
  let o := s.rm
  let s := { s with ta := (if o &&& 0x80 != 0 then o.toUInt16 ||| 0xFF00 else o.toUInt16) }
  e_BCS s

/-- opcode 0xb1: LDA iyr -/
def op_B1 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_LDA s s.rm
  else
    let s := { s with ta := ta }
    e_LDA s s.rm

/-- opcode 0xb2: JAM acc -/
def op_B2 (s : St) : St :=
  let s := rdA s s.pc
  e_JAM s

/-- opcode 0xb3: LAX iyr -/
def op_B3 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_LAX s s.rm
  else
    let s := { s with ta := ta }
    e_LAX s s.rm

/-- opcode 0xb4: LDY zxr -/
def op_B4 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_LDY s s.rm

/-- opcode 0xb5: LDA zxr -/
def op_B5 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_LDA s s.rm

/-- opcode 0xb6: LDX zyr -/
def op_B6 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.y).toUInt16 }
  let s := rdA s s.ta
  e_LDX s s.rm

/-- opcode 0xb7: LAX zyr -/
def op_B7 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.y).toUInt16 }
  let s := rdA s s.ta
  e_LAX s s.rm

/-- opcode 0xb8: CLV imp -/
def op_B8 (s : St) : St :=
  let s := rdA s s.pc
  e_CLV s

/-- opcode 0xb9: LDA ayr -/
def op_B9 (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_LDA s s.rm
  else
    let s := { s with ta := ta }
    e_LDA s s.rm

/-- opcode 0xba: TSX imp -/
def op_BA (s : St) : St :=
  let s := rdA s s.pc
  e_TSX s

/-- opcode 0xbb: LAS ayr -/
def op_BB (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_LAS s s.rm
  else
    let s := { s with ta := ta }
    e_LAS s s.rm

/-- opcode 0xbc: LDY axr -/
def op_BC (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_LDY s s.rm
  else
    let s := { s with ta := ta }
    e_LDY s s.rm

/-- opcode 0xbd: LDA axr -/
def op_BD (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_LDA s s.rm
  else
    let s := { s with ta := ta }
    e_LDA s s.rm

/-- opcode 0xbe: LDX ayr -/
def op_BE (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_LDX s s.rm
  else
    let s := { s with ta := ta }
    e_LDX s s.rm

/-- opcode 0xbf: LAX ayr -/
def op_BF (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_LAX s s.rm
  else
    let s := { s with ta := ta }
    e_LAX s s.rm

/-- opcode 0xc0: CPY imm -/
def op_C0 (s : St) : St :=
  let s := fch s
  e_CPY s s.rm

/-- opcode 0xc1: CMP ixr -/
def op_C1 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_CMP s s.rm

/-- opcode 0xc2: NOP imm -/
def op_C2 (s : St) : St :=
  let s := fch s
  e_NOP s

/-- opcode 0xc3: DCP ixr -/
def op_C3 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_DCP s

/-- opcode 0xc4: CPY zpr -/
def op_C4 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_CPY s s.rm

/-- opcode 0xc5: CMP zpr -/
def op_C5 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_CMP s s.rm

/-- opcode 0xc6: DEC zpr -/
def op_C6 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_DEC s

/-- opcode 0xc7: DCP zpr -/
def op_C7 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_DCP s

/-- opcode 0xc8: INY imp -/
def op_C8 (s : St) : St :=
  let s := rdA s s.pc
  e_INY s

/-- opcode 0xc9: CMP imm -/
def op_C9 (s : St) : St :=
  let s := fch s
  e_CMP s s.rm

/-- opcode 0xca: DEX imp -/
def op_CA (s : St) : St :=
  let s := rdA s s.pc
  e_DEX s

/-- opcode 0xcb: SBX imm -/
def op_CB (s : St) : St :=
  let s := fch s
  e_SBX s s.rm

/-- opcode 0xcc: CPY abr -/
def op_CC (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_CPY s s.rm

/-- opcode 0xcd: CMP abr -/
def op_CD (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_CMP s s.rm

/-- opcode 0xce: DEC abr -/
def op_CE (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_DEC s

/-- opcode 0xcf: DCP abr -/
def op_CF (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_DCP s

/-- opcode 0xd0: BNE rel -/
def op_D0 (s : St) : St :=
  let s := fch s
  let o := s.rm
  let s := { s with ta := (if o &&& 0x80 != 0 then o.toUInt16 ||| 0xFF00 else o.toUInt16) }
  e_BNE s

/-- opcode 0xd1: CMP iyr -/
def op_D1 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_CMP s s.rm
  else
    let s := { s with ta := ta }
    e_CMP s s.rm

/-- opcode 0xd2: JAM acc -/
def op_D2 (s : St) : St :=
  let s := rdA s s.pc
  e_JAM s

/-- opcode 0xd3: DCP iym -/
def op_D3 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_DCP s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_DCP s

/-- opcode 0xd4: NOP zxr -/
def op_D4 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_NOP s

/-- opcode 0xd5: CMP zxr -/
def op_D5 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_CMP s s.rm

/-- opcode 0xd6: DEC zxr -/
def op_D6 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_DEC s

/-- opcode 0xd7: DCP zxr -/
def op_D7 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_DCP s

/-- opcode 0xd8: CLD imp -/
def op_D8 (s : St) : St :=
  let s := rdA s s.pc
  e_CLD s

/-- opcode 0xd9: CMP ayr -/
def op_D9 (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_CMP s s.rm
  else
    let s := { s with ta := ta }
    e_CMP s s.rm

/-- opcode 0xda: NOP imp -/
def op_DA (s : St) : St :=
  let s := rdA s s.pc
  e_NOP s

/-- opcode 0xdb: DCP aym -/
def op_DB (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_DCP s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_DCP s

/-- opcode 0xdc: NOP axr -/
def op_DC (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_NOP s
  else
    let s := { s with ta := ta }
    e_NOP s

/-- opcode 0xdd: CMP axr -/
def op_DD (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_CMP s s.rm
  else
    let s := { s with ta := ta }
    e_CMP s s.rm

/-- opcode 0xde: DEC axm -/
def op_DE (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_DEC s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_DEC s

/-- opcode 0xdf: DCP axm -/
def op_DF (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_DCP s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_DCP s

/-- opcode 0xe0: CPX imm -/
def op_E0 (s : St) : St :=
  let s := fch s
  e_CPX s s.rm

/-- opcode 0xe1: SBC ixr -/
def op_E1 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_SBC s s.rm

/-- opcode 0xe2: NOP imm -/
def op_E2 (s : St) : St :=
  let s := fch s
  e_NOP s

/-- opcode 0xe3: ISC ixr -/
def op_E3 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let p := p + s.x
  let s := rdA s p.toUInt16
  let lo := s.rm
  let s := rdA s (p + 1).toUInt16
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_ISC s

/-- opcode 0xe4: CPX zpr -/
def op_E4 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_CPX s s.rm

/-- opcode 0xe5: SBC zpr -/
def op_E5 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_SBC s s.rm

/-- opcode 0xe6: INC zpr -/
def op_E6 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_INC s

/-- opcode 0xe7: ISC zpr -/
def op_E7 (s : St) : St :=
  let s := fch s
  let s := { s with ta := s.rm.toUInt16 }
  let s := rdA s s.ta
  e_ISC s

/-- opcode 0xe8: INX imp -/
def op_E8 (s : St) : St :=
  let s := rdA s s.pc
  e_INX s

/-- opcode 0xe9: SBC imm -/
def op_E9 (s : St) : St :=
  let s := fch s
  e_SBC s s.rm

/-- opcode 0xea: NOP imp -/
def op_EA (s : St) : St :=
  let s := rdA s s.pc
  e_NOP s

/-- opcode 0xeb: USB imm -/
def op_EB (s : St) : St :=
  let s := fch s
  e_USB s s.rm

/-- opcode 0xec: CPX abr -/
def op_EC (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_CPX s s.rm

/-- opcode 0xed: SBC abr -/
def op_ED (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_SBC s s.rm

/-- opcode 0xee: INC abr -/
def op_EE (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_INC s

/-- opcode 0xef: ISC abr -/
def op_EF (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }
  let s := rdA s s.ta
  e_ISC s

/-- opcode 0xf0: BEQ rel -/
def op_F0 (s : St) : St :=
  let s := fch s
  let o := s.rm
  let s := { s with ta := (if o &&& 0x80 != 0 then o.toUInt16 ||| 0xFF00 else o.toUInt16) }
  e_BEQ s

/-- opcode 0xf1: SBC iyr -/
def op_F1 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_SBC s s.rm
  else
    let s := { s with ta := ta }
    e_SBC s s.rm

/-- opcode 0xf2: JAM acc -/
def op_F2 (s : St) : St :=
  let s := rdA s s.pc
  e_JAM s

/-- opcode 0xf3: ISC iym -/
def op_F3 (s : St) : St :=
  let s := fch s
  let p := s.rm
  let s := rdA s p.toUInt16
  let lo := s.rm
  let tr := lo.toUInt16 + s.y.toUInt16
  let s := rdA s (p + 1).toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_ISC s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_ISC s

/-- opcode 0xf4: NOP zxr -/
def op_F4 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_NOP s

/-- opcode 0xf5: SBC zxr -/
def op_F5 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_SBC s s.rm

/-- opcode 0xf6: INC zxr -/
def op_F6 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_INC s

/-- opcode 0xf7: ISC zxr -/
def op_F7 (s : St) : St :=
  let s := fch s
  let z := s.rm
  let s := rdA s z.toUInt16
  let s := { s with ta := (z + s.x).toUInt16 }
  let s := rdA s s.ta
  e_ISC s

/-- opcode 0xf8: SED imp -/
def op_F8 (s : St) : St :=
  let s := rdA s s.pc
  e_SED s

/-- opcode 0xf9: SBC ayr -/
def op_F9 (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_SBC s s.rm
  else
    let s := { s with ta := ta }
    e_SBC s s.rm

/-- opcode 0xfa: NOP imp -/
def op_FA (s : St) : St :=
  let s := rdA s s.pc
  e_NOP s

/-- opcode 0xfb: ISC aym -/
def op_FB (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.y.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_ISC s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_ISC s

/-- opcode 0xfc: NOP axr -/
def op_FC (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_NOP s
  else
    let s := { s with ta := ta }
    e_NOP s

/-- opcode 0xfd: SBC axr -/
def op_FD (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    let s := rdA s (ta + 0x100)
    e_SBC s s.rm
  else
    let s := { s with ta := ta }
    e_SBC s s.rm

/-- opcode 0xfe: INC axm -/
def op_FE (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_INC s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_INC s

/-- opcode 0xff: ISC axm -/
def op_FF (s : St) : St :=
  let s := fch s
  let lo := s.rm
  let s := fch s
  let tr := lo.toUInt16 + s.x.toUInt16
  let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)
  let s := rdA s ta
  if tr &&& 0xFF00 != 0 then
    let s := { s with ta := ta + 0x100 }
    e_ISC s
  else
    let s := { s with ta := ta }
    let s := rdA s s.ta
    e_ISC s

/-- Decode + execute one opcode byte. -/
def dispatch (opc : UInt8) (s : St) : St :=
  match opc with
  | 0 => op_00 s
  | 1 => op_01 s
  | 2 => op_02 s
  | 3 => op_03 s
  | 4 => op_04 s
  | 5 => op_05 s
  | 6 => op_06 s
  | 7 => op_07 s
  | 8 => op_08 s
  | 9 => op_09 s
  | 10 => op_0A s
  | 11 => op_0B s
  | 12 => op_0C s
  | 13 => op_0D s
  | 14 => op_0E s
  | 15 => op_0F s
  | 16 => op_10 s
  | 17 => op_11 s
  | 18 => op_12 s
  | 19 => op_13 s
  | 20 => op_14 s
  | 21 => op_15 s
  | 22 => op_16 s
  | 23 => op_17 s
  | 24 => op_18 s
  | 25 => op_19 s
  | 26 => op_1A s
  | 27 => op_1B s
  | 28 => op_1C s
  | 29 => op_1D s
  | 30 => op_1E s
  | 31 => op_1F s
  | 32 => op_20 s
  | 33 => op_21 s
  | 34 => op_22 s
  | 35 => op_23 s
  | 36 => op_24 s
  | 37 => op_25 s
  | 38 => op_26 s
  | 39 => op_27 s
  | 40 => op_28 s
  | 41 => op_29 s
  | 42 => op_2A s
  | 43 => op_2B s
  | 44 => op_2C s
  | 45 => op_2D s
  | 46 => op_2E s
  | 47 => op_2F s
  | 48 => op_30 s
  | 49 => op_31 s
  | 50 => op_32 s
  | 51 => op_33 s
  | 52 => op_34 s
  | 53 => op_35 s
  | 54 => op_36 s
  | 55 => op_37 s
  | 56 => op_38 s
  | 57 => op_39 s
  | 58 => op_3A s
  | 59 => op_3B s
  | 60 => op_3C s
  | 61 => op_3D s
  | 62 => op_3E s
  | 63 => op_3F s
  | 64 => op_40 s
  | 65 => op_41 s
  | 66 => op_42 s
  | 67 => op_43 s
  | 68 => op_44 s
  | 69 => op_45 s
  | 70 => op_46 s
  | 71 => op_47 s
  | 72 => op_48 s
  | 73 => op_49 s
  | 74 => op_4A s
  | 75 => op_4B s
  | 76 => op_4C s
  | 77 => op_4D s
  | 78 => op_4E s
  | 79 => op_4F s
  | 80 => op_50 s
  | 81 => op_51 s
  | 82 => op_52 s
  | 83 => op_53 s
  | 84 => op_54 s
  | 85 => op_55 s
  | 86 => op_56 s
  | 87 => op_57 s
  | 88 => op_58 s
  | 89 => op_59 s
  | 90 => op_5A s
  | 91 => op_5B s
  | 92 => op_5C s
  | 93 => op_5D s
  | 94 => op_5E s
  | 95 => op_5F s
  | 96 => op_60 s
  | 97 => op_61 s
  | 98 => op_62 s
  | 99 => op_63 s
  | 100 => op_64 s
  | 101 => op_65 s
  | 102 => op_66 s
  | 103 => op_67 s
  | 104 => op_68 s
  | 105 => op_69 s
  | 106 => op_6A s
  | 107 => op_6B s
  | 108 => op_6C s
  | 109 => op_6D s
  | 110 => op_6E s
  | 111 => op_6F s
  | 112 => op_70 s
  | 113 => op_71 s
  | 114 => op_72 s
  | 115 => op_73 s
  | 116 => op_74 s
  | 117 => op_75 s
  | 118 => op_76 s
  | 119 => op_77 s
  | 120 => op_78 s
  | 121 => op_79 s
  | 122 => op_7A s
  | 123 => op_7B s
  | 124 => op_7C s
  | 125 => op_7D s
  | 126 => op_7E s
  | 127 => op_7F s
  | 128 => op_80 s
  | 129 => op_81 s
  | 130 => op_82 s
  | 131 => op_83 s
  | 132 => op_84 s
  | 133 => op_85 s
  | 134 => op_86 s
  | 135 => op_87 s
  | 136 => op_88 s
  | 137 => op_89 s
  | 138 => op_8A s
  | 139 => op_8B s
  | 140 => op_8C s
  | 141 => op_8D s
  | 142 => op_8E s
  | 143 => op_8F s
  | 144 => op_90 s
  | 145 => op_91 s
  | 146 => op_92 s
  | 147 => op_93 s
  | 148 => op_94 s
  | 149 => op_95 s
  | 150 => op_96 s
  | 151 => op_97 s
  | 152 => op_98 s
  | 153 => op_99 s
  | 154 => op_9A s
  | 155 => op_9B s
  | 156 => op_9C s
  | 157 => op_9D s
  | 158 => op_9E s
  | 159 => op_9F s
  | 160 => op_A0 s
  | 161 => op_A1 s
  | 162 => op_A2 s
  | 163 => op_A3 s
  | 164 => op_A4 s
  | 165 => op_A5 s
  | 166 => op_A6 s
  | 167 => op_A7 s
  | 168 => op_A8 s
  | 169 => op_A9 s
  | 170 => op_AA s
  | 171 => op_AB s
  | 172 => op_AC s
  | 173 => op_AD s
  | 174 => op_AE s
  | 175 => op_AF s
  | 176 => op_B0 s
  | 177 => op_B1 s
  | 178 => op_B2 s
  | 179 => op_B3 s
  | 180 => op_B4 s
  | 181 => op_B5 s
  | 182 => op_B6 s
  | 183 => op_B7 s
  | 184 => op_B8 s
  | 185 => op_B9 s
  | 186 => op_BA s
  | 187 => op_BB s
  | 188 => op_BC s
  | 189 => op_BD s
  | 190 => op_BE s
  | 191 => op_BF s
  | 192 => op_C0 s
  | 193 => op_C1 s
  | 194 => op_C2 s
  | 195 => op_C3 s
  | 196 => op_C4 s
  | 197 => op_C5 s
  | 198 => op_C6 s
  | 199 => op_C7 s
  | 200 => op_C8 s
  | 201 => op_C9 s
  | 202 => op_CA s
  | 203 => op_CB s
  | 204 => op_CC s
  | 205 => op_CD s
  | 206 => op_CE s
  | 207 => op_CF s
  | 208 => op_D0 s
  | 209 => op_D1 s
  | 210 => op_D2 s
  | 211 => op_D3 s
  | 212 => op_D4 s
  | 213 => op_D5 s
  | 214 => op_D6 s
  | 215 => op_D7 s
  | 216 => op_D8 s
  | 217 => op_D9 s
  | 218 => op_DA s
  | 219 => op_DB s
  | 220 => op_DC s
  | 221 => op_DD s
  | 222 => op_DE s
  | 223 => op_DF s
  | 224 => op_E0 s
  | 225 => op_E1 s
  | 226 => op_E2 s
  | 227 => op_E3 s
  | 228 => op_E4 s
  | 229 => op_E5 s
  | 230 => op_E6 s
  | 231 => op_E7 s
  | 232 => op_E8 s
  | 233 => op_E9 s
  | 234 => op_EA s
  | 235 => op_EB s
  | 236 => op_EC s
  | 237 => op_ED s
  | 238 => op_EE s
  | 239 => op_EF s
  | 240 => op_F0 s
  | 241 => op_F1 s
  | 242 => op_F2 s
  | 243 => op_F3 s
  | 244 => op_F4 s
  | 245 => op_F5 s
  | 246 => op_F6 s
  | 247 => op_F7 s
  | 248 => op_F8 s
  | 249 => op_F9 s
  | 250 => op_FA s
  | 251 => op_FB s
  | 252 => op_FC s
  | 253 => op_FD s
  | 254 => op_FE s
  | 255 => op_FF s
  | _ => s.setFault "gen: unreachable opcode"

/-- `CPU::tick`: fetch, execute, then the interrupt sequence. -/
@[inline] def cpuTick (s0 : St) : St :=
  if s0.frozen then s0 else
  let s := fch s0
  let s := dispatch s.rm s
  if s.nmiDelay then interrupt s else s

end NesMario.Gen
