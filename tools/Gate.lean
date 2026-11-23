import NesMario.Nes
import NesMario.Fast.Model

/-!
# Differential fuzz driver shared by the cycle-exact and the fast Lean model

One binary per model (`gateexact` imports `NesMario`, `gatefast` imports `NesMario.Fast`), both
driven by the same `Emu` typeclass instance, so the two runs are byte-for-byte comparable.

`gate > <rom> <pads> <outdir> <ks> <seed> <nfuzz>`

1. Boot the model, replay the TAS pad stream (`<pads>`, one byte per frame) up to `max ks`,
   snapshotting the state at every frame boundary listed in `<ks>` (comma separated).
2. From each snapshot, run `nfuzz` frames with pseudo-random inputs (same stream for both
   models: splitmix64 from `seed + index`) and write:
   * `<outdir>/ram_<i>.bin`   — 0x800 RAM bytes per frame,
   * `<outdir>/cyc_<i>.bin`   — `cyc` (total CPU cycles since power-on) per frame, u64 LE,
   * `<outdir>/pads_<i>.bin`  — the input bytes used (so cynes can replay them).
-/

open NesMario

/-- Minimal interface both models provide. -/
class Emu (σ : Type) where
  boot : ByteArray → Except String σ
  step : UInt8 → σ → σ
  ram : σ → ByteArray
  cyc : σ → Nat
  isFrozen : σ → Bool
  fault : σ → Option String

instance : Emu NesMario.Nes where
  boot := NesMario.boot
  step := fun p n => NesMario.step p n
  ram := fun n => n.ram
  cyc := fun n => n.cyc
  isFrozen := fun n => n.frozen
  fault := fun n => n.fault

instance : Emu NesMario.Fast.Nes where
  boot := NesMario.Fast.boot
  step := fun p n => NesMario.Fast.step p n
  ram := fun n => n.ram
  cyc := fun n => n.cyc
  isFrozen := fun n => n.frozen
  fault := fun n => n.fault

/-- splitmix64: tiny deterministic PRNG, identical in both binaries. -/
@[inline] def mix64 (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

structure Rng where
  st : UInt64

def Rng.next (r : Rng) : UInt64 × Rng := ((mix64 r.st), { st := r.st + 0x9E3779B97F4A7C15 })

/-- One fuzz input byte, biased towards playable input: 30% fully random (all 256 values,
incl. Start/Select), the rest "hold Right" runs with sustained A/B jumps, Left/Up/Down, and
occasional B-dashes. Game bit order: R=1 L=2 D=4 U=8 Start=0x10 Select=0x20 B=0x40 A=0x80. -/
def genPad (r : Rng) : UInt8 × Rng := Id.run do
  let (v, r) := r.next
  let m := (v >>> 3) % 10
  let pad : UInt8 :=
    if m < 3 then (v &&& 0xFF).toUInt8
    else
      let right : UInt8 := if (v >>> 8) % 10 < 8 then 0x01 else 0
      let left : UInt8 := if (v >>> 12) % 10 == 0 then 0x02 else 0
      let up : UInt8 := if (v >>> 16) % 10 == 0 then 0x08 else 0
      let down : UInt8 := if (v >>> 20) % 10 == 0 then 0x04 else 0
      let a : UInt8 := if (v >>> 24) % 10 < 5 then 0x80 else 0
      let b : UInt8 := if (v >>> 28) % 10 < 4 then 0x40 else 0
      let st : UInt8 := if (v >>> 32) % 40 == 0 then 0x10 + (if (v >>> 36) % 2 == 0 then 0x20 else 0) else 0
      st ||| right ||| left ||| up ||| down ||| a ||| b
  return (pad, r)

def parseKs (s : String) : List Nat :=
  (s.splitOn ",").filterMap fun x => x.toNat?

def u64le (b : ByteArray) (v : Nat) : ByteArray := Id.run do
  let v := v.toUInt64
  let mut b := b
  for i in [0:8] do
    b := b.push ((v >>> (8 * i).toUInt64) &&& 0xFF).toUInt8
  return b

def gateMain (σ : Type) [Emu σ] (args : List String) : IO UInt32 := do
  match args with
  | [rom, pads, outdir, ksStr, seedStr, nfuzzStr] =>
    let romBytes ← IO.FS.readBinFile rom
    let padBytes ← IO.FS.readBinFile pads
    let ks := parseKs ksStr
    let seed := seedStr.toNat?.getD 1
    let nfuzz := nfuzzStr.toNat?.getD 300
    let maxK := ks.foldl max 0
    if maxK == 0 then IO.eprintln "no snapshots"; return 1
    let st0 ← match Emu.boot romBytes with
      | .ok s => pure s
      | .error e => IO.eprintln s!"boot failed: {e}"; return 1
    let mut s := st0
    let mut snaps : Array σ := #[]
    let t0 ← IO.monoMsNow
    for f in [0:maxK + 1] do
      if ks.contains f then snaps := snaps.push s
      if f < maxK then
        s := Emu.step (padBytes.get! f) s
        if Emu.isFrozen s then
          IO.eprintln s!"frozen during TAS prefix at frame {f}: {Emu.fault s}"
          return 2
    let t1 ← IO.monoMsNow
    IO.eprintln s!"prefix {maxK} frames in {t1 - t0} ms ({snaps.size} snapshots)"
    for h : i in [0:snaps.size] do
      let mut sm := snaps[i]
      let mut r := Rng.mk (UInt64.ofNat (seed + i))
      let mut ram := ByteArray.empty
      let mut cyc := ByteArray.empty
      let mut pads := ByteArray.empty
      let c0 := Emu.cyc sm
      for _ in [0:nfuzz] do
        let (p, r') := genPad r
        r := r'
        pads := pads.push p
        sm := Emu.step p sm
        ram := ram ++ Emu.ram sm
        cyc := u64le cyc (Emu.cyc sm - c0)
        if Emu.isFrozen sm then
          IO.eprintln s!"frozen during fuzz run {i}: {Emu.fault sm}"
          return 3
      IO.FS.writeBinFile (outdir ++ s!"/ram_{i}.bin") ram
      IO.FS.writeBinFile (outdir ++ s!"/cyc_{i}.bin") cyc
      IO.FS.writeBinFile (outdir ++ s!"/pads_{i}.bin") pads
    IO.eprintln s!"{snaps.size} fuzz runs x {nfuzz} frames done"
    return 0
  | _ => IO.eprintln "usage: gate ROM PADS OUTDIR KS SEED NFUZZ"; return 1
