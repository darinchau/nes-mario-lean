import NesMario.Gen.Basic

/-!
# Micro-benchmarks guiding the codegen model (throwaway, but committed for the note)

Measures the primitives the generated model is built from, so the design in
`notes/39-codegen-model.md` is based on numbers rather than guesses.
-/
namespace GenMicro

structure S where
  a : UInt8 := 0
  x : UInt8 := 0
  y : UInt8 := 0
  s : UInt8 := 0
  p : UInt8 := 0
  pc : UInt16 := 0
  dx : UInt16 := 0
  dy : UInt16 := 0
  cyc : UInt64 := 0
  ram : ByteArray := ByteArray.mk (Array.replicate 0x800 0)
  deriving Inhabited

/-- RAM read through `ByteArray.get!` (the safe/extern path). -/
@[inline] def ld (s : S) (i : UInt16) : UInt8 := s.ram.get! (i &&& 0x7FF).toNat
/-- RAM write through `ByteArray.set!`. -/
@[inline] def st (s : S) (i : UInt16) (v : UInt8) : S :=
  { s with ram := s.ram.set! (i &&& 0x7FF).toNat v }

@[inline] def dotFast (s : S) : S := if s.dx < 339 then { s with dx := s.dx + 1 } else s
@[inline] def dot2 (s : S) : S := if s.dx < 339 then { s with dx := s.dx + 2 } else dotFast (dotFast s)

/-- A fake instruction: fetch, read, write, poll-ish. -/
@[inline] def pseudoInstr (s : S) : S :=
  let s := { s with cyc := s.cyc + 1, dx := s.dx + 2 }
  let opc := ld s s.pc
  let s := { s with pc := s.pc + 1 }
  let s := { s with cyc := s.cyc + 1, dx := (dot2 s).dx }
  let v := ld s (s.pc + opc.toUInt16)
  let s := { s with a := s.a ^^^ v, pc := s.pc + 1 }
  let s := { s with cyc := s.cyc + 1, dx := (dot2 s).dx }
  let s := st s (0x400 + opc.toUInt16) v
  { s with cyc := s.cyc + 1, dx := (dotFast s).dx }

def loopPseudo (n : Nat) (s0 : S) : S := Id.run do
  let mut s := s0
  for _ in [0:n] do
    s := pseudoInstr s
  return s

def loopBare (n : Nat) : Nat := Id.run do
  let mut acc := 0
  for _ in [0:n] do
    acc := acc + 1
  return acc

end GenMicro

/-! ## Benchmarks on the real `St` -/

namespace NesMario.Gen

/-- Minimal struct update on the real 90-field `St` (measures the cost of one `{s with …}`). -/
def loopUpd (n : Nat) (s0 : St) : St := Id.run do
  let mut s := s0
  for _ in [0:n] do
    s := { s with dx := s.dx + 1 }
  return s

/-- One `cyc3` (3 skipped dots + APU latch + cycle + NMI poll) on a skipping line. -/
def loopCyc3 (n : Nat) (s0 : St) : St := Id.run do
  let mut s := { s0 with skip := true, dx := 0 }
  for _ in [0:n] do
    if s.dx > 330 then s := { s with dx := 0 }
    s := cyc3 s
  return s

/-- RAM read+write through `rdA`/`wrA` (3 dots each) on a skipping line. -/
def loopBus (n : Nat) (s0 : St) : St := Id.run do
  let mut s := { s0 with skip := true, dx := 0 }
  for i in [0:n] do
    if s.dx > 330 then s := { s with dx := 0 }
    let a : UInt16 := (i &&& 0x7FF).toUInt16
    let s1 := rdA s a
    s := wrA s1 a (s1.rm + 1)
  return s


/-- Fake big immutable state: 48 × UInt64 (~400 bytes) + hot fields. -/
structure Big where
  w0 : UInt64 := 0
  w1 : UInt64 := 0
  w2 : UInt64 := 0
  w3 : UInt64 := 0
  w4 : UInt64 := 0
  w5 : UInt64 := 0
  w6 : UInt64 := 0
  w7 : UInt64 := 0
  w8 : UInt64 := 0
  w9 : UInt64 := 0
  w10 : UInt64 := 0
  w11 : UInt64 := 0
  w12 : UInt64 := 0
  w13 : UInt64 := 0
  w14 : UInt64 := 0
  w15 : UInt64 := 0
  w16 : UInt64 := 0
  w17 : UInt64 := 0
  w18 : UInt64 := 0
  w19 : UInt64 := 0
  w20 : UInt64 := 0
  w21 : UInt64 := 0
  w22 : UInt64 := 0
  w23 : UInt64 := 0
  w24 : UInt64 := 0
  w25 : UInt64 := 0
  w26 : UInt64 := 0
  w27 : UInt64 := 0
  w28 : UInt64 := 0
  w29 : UInt64 := 0
  w30 : UInt64 := 0
  w31 : UInt64 := 0
  w32 : UInt64 := 0
  w33 : UInt64 := 0
  w34 : UInt64 := 0
  w35 : UInt64 := 0
  w36 : UInt64 := 0
  w37 : UInt64 := 0
  w38 : UInt64 := 0
  w39 : UInt64 := 0
  w40 : UInt64 := 0
  w41 : UInt64 := 0
  w42 : UInt64 := 0
  w43 : UInt64 := 0
  w44 : UInt64 := 0
  w45 : UInt64 := 0
  w46 : UInt64 := 0
  w47 : UInt64 := 0
  ram : ByteArray := ByteArray.mk (Array.replicate 0x800 0)
  dx : UInt16 := 0
  hz : UInt16 := 0xFFFF
  flag : Bool := false
  cyc : UInt64 := 0

/-- Cycle loop over the big immutable state: doc timing style. -/
def loopBig (n : Nat) (s0 : Big) : Big := Id.run do
  let mut s := s0
  for _ in [0:n] do
    s := if s.flag then
           { s with dx := 0, flag := false }
         else if s.dx > 330 then
           { s with dx := 1, flag := true, cyc := s.cyc + 3, hz := s.hz + 1 }
         else
           { s with dx := s.dx + 3, cyc := s.cyc + 3 }
  return s


/-- 1 update vs N updates per iteration on the real `St` (is `{s with}` copy- or field-bound?) -/
def loopUpdN (k : Nat) (n : Nat) (s0 : St) : St := Id.run do
  let mut s := s0
  for _ in [0:n] do
    for _ in [0:k] do
      s := { s with dx := s.dx + 1 }
  return s

/-- same but fusing k field updates into ONE structure update -/
def loopFuseN (k : Nat) (n : Nat) (s0 : St) : St := Id.run do
  let mut s := s0
  for _ in [0:n] do
    let a := s.dx + 1
    s := { s with dx := a, cyc := s.cyc + 1, w := !s.w, buf := s.buf + 1, fineX := s.fineX + 1,
                  apuLatch := !s.apuLatch, sh1 := s.sh1 + 1, ta := s.ta + 1, rm := s.rm + 1,
                  openBus := s.openBus + 1 }
  return s

/-- ByteArray in an immutable struct: is `set!` in place? -/
structure ImmBig where
  ram : ByteArray := ByteArray.mk (Array.replicate 0x800 0)
  dx : UInt64 := 0

def loopImmSet (n : Nat) (s0 : ImmBig) : ImmBig := Id.run do
  let mut s := s0
  let mut i := 0
  for _ in [0:n] do
    s := { s with ram := s.ram.set! i 7, dx := s.dx + 1 }
    i := (i + 1) &&& 0x7FF
  return s

/-- same but RAM in a mutable local (no struct copy at all) -/
def loopLocSet (n : Nat) (s0 : ImmBig) : ImmBig := Id.run do
  let mut ram := s0.ram
  let mut dx := s0.dx
  let mut i := 0
  for _ in [0:n] do
    ram := ram.set! i 7
    dx := dx + 1
    i := (i + 1) &&& 0x7FF
  return { ram := ram, dx := dx }


/-- Call-boundary cost: `St` passed to a non-inlined function and returned (measures the 772-byte copy). -/
@[noinline] def passSt (s : St) : St := { s with dx := s.dx + 1 }

def loopPass (n : Nat) (s0 : St) : St := Id.run do
  let mut s := s0
  for _ in [0:n] do
    s := passSt s
  return s

/-- Same, small struct (no ByteArray, 20 fields). -/
structure Small where
  dx : UInt16 := 0
  dy : UInt16 := 0
  cyc : UInt64 := 0
  a : UInt8 := 0
  x : UInt8 := 0
  y : UInt8 := 0
  s : UInt8 := 0
  p : UInt8 := 0
  fl : UInt32 := 0
  hz : UInt16 := 0xFFFF

@[noinline] def passSmall (s : Small) : Small := { s with dx := s.dx + 1 }

def loopPassSmall (n : Nat) (s0 : Small) : Small := Id.run do
  let mut s := s0
  for _ in [0:n] do
    s := passSmall s
  return s


def loopApuCyc (n : Nat) (s0 : St) : St := Id.run do
  let mut s := s0
  for _ in [0:n] do
    s := { s with apuLatch := !s.apuLatch, cyc := s.cyc + 1 }
  return s

def loopAdv1Fast (n : Nat) (s0 : St) : St := Id.run do
  let mut s := { s0 with skip := true }
  for _ in [0:n] do
    s := adv1 s
  return s

def loopAdv3Fast (n : Nat) (s0 : St) : St := Id.run do
  let mut s := { s0 with skip := true }
  for _ in [0:n] do
    s := { s with dx := s.dx &&& 0x1FF }
    s := adv3 s
  return s

def loopPoll (n : Nat) (s0 : St) : St := Id.run do
  let mut s := s0
  for _ in [0:n] do
    s := poll s
  return s


@[noinline] def coldTriple (s : St) : St := dotFull (dotFull (dotFull s))

/-- adv3 with the cold path behind a noinline call (hypothesis: keeps the hot path in-place). -/
@[inline] def adv3b (s : St) : St :=
  if s.skip && s.dx + 3 <= 339 then { s with dx := s.dx + 3 } else coldTriple s

def loopAdv3B (n : Nat) (s0 : St) : St := Id.run do
  let mut s := { s0 with skip := true }
  for _ in [0:n] do
    s := { s with dx := s.dx &&& 0x1FF }
    s := adv3b s
  return s

/-- same, but also keeping the dx wrap check out (pure fast path) -/
def loopAdv3Pure (n : Nat) (s0 : St) : St := Id.run do
  let mut s := { s0 with skip := true }
  for _ in [0:n] do
    s := adv3b s
  return s

end NesMario.Gen
