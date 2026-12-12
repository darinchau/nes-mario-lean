import NesMario.Proofs.StackInv
import NesMario.Proofs.EffectiveAddr
import NesMario.Bounds.RouteOnePlayer

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace NesMario.Proofs

open NesMario NesMario.Static NesMario.Bounds

/-!
# Milestone 4 Side A: Static Stack Closure, `FramesTailWF` Uniqueness, `StackClosureInv`, & Route Bridge
-/

/-! ## Part A: Static Stack-Depth, Root/Pre-`$8046`, & APU/DMA Certificate -/

def isBootPrefixPc (pc : UInt16) : Bool :=
  0x8000 ≤ pc && pc ≤ 0x8009

def isPre8046Pc (pc : UInt16) : Bool :=
  (0x8000 ≤ pc && pc ≤ 0x8045) || (0x90CC ≤ pc && pc ≤ 0x90E6)

def liveIntraSuccs (pc : UInt16) : List UInt16 :=
  let mn := staticMn pc
  let md := staticMode pc
  let next := pc + modeLength md
  if pc == 0x8E16 then []
  else match branchFlag mn with
  | some _ =>
    let t := next + signExtend (romByteAt (pc + 1))
    (if isPruned pc next then [] else [next]) ++ (if isPruned pc t then [] else [t])
  | none =>
    match mn with
    | .JSR =>
      let t := romWordAt (pc + 1)
      if t == 0x8E04 then
        match siteLength pc with
        | none => []
        | some len => (List.range len).map (siteTarget pc)
      else [next]
    | .JMP => if md != .ind then [romWordAt (pc + 1)] else []
    | .RTS | .RTI | .BRK | .JAM | .TSX => []
    | _ => [next]

private def setMaskBit (arr : ByteArray) (pc : UInt16) : ByteArray :=
  if pc < 0x8000 then arr else arr.set! (pc - 0x8000).toNat 1

private def hasMaskBit (arr : ByteArray) (pc : UInt16) : Bool :=
  if pc < 0x8000 then false else arr.get! (pc - 0x8000).toNat == 1

private def noNmiStep (arr : ByteArray) : ByteArray :=
  shapeTable.foldl (fun a e =>
    let pc := e.1; let k := e.2.1
    if k ≤ 2 && hasMaskBit a pc then
      let a1 := (liveIntraSuccs pc).foldl setMaskBit a
      if staticMn pc == .JSR && romWordAt (pc + 1) != 0x8E04 then
        setMaskBit (setMaskBit a1 (romWordAt (pc + 1))) (pc + 3)
      else a1
    else a) arr

private def iterNoNmi : Nat → ByteArray → ByteArray
  | 0, arr => arr
  | n + 1, arr => iterNoNmi n (noNmiStep arr)

private def noNmiMaskArr : ByteArray :=
  let init := (ByteArray.mk (Array.replicate 0x8000 0)).set! 0 1
  iterNoNmi 15 init

def noNmiNodes : Array UInt16 :=
  (shapeTable.filter fun e => e.2.1 ≤ 2 && hasMaskBit noNmiMaskArr e.1).map (·.1)

def isNoNmiPc (pc : UInt16) : Bool :=
  noNmiNodes.contains pc

private def updateBudget (arr : ByteArray) (pc : UInt16) (w : Nat) : ByteArray :=
  if pc < 0x8000 then arr
  else
    let idx := (pc - 0x8000).toNat
    let cur := arr.get! idx
    if cur == 0xFF || cur.toNat < w then arr.set! idx w.toUInt8 else arr

private def budgetStep (onlyNoNmi : Bool) (arr : ByteArray) : ByteArray :=
  shapeTable.foldl (fun a e =>
    let pc := e.1; let k := e.2.1; let d := e.2.2
    let active := if onlyNoNmi then k ≤ 2 && isNoNmiPc pc else k ≤ 2 && !inJumpEngine pc
    if active && 0x8000 ≤ pc then
      let u := (a.get! (pc - 0x8000).toNat).toNat
      if u < 0xFF then
        let a1 := (liveIntraSuccs pc).foldl (fun acc v =>
          if !inJumpEngine v then updateBudget acc v u else acc) a
        if staticMn pc == .JSR && romWordAt (pc + 1) != 0x8E04 then
          let cal := romWordAt (pc + 1)
          let ret := pc + 3
          let a2 := if !inJumpEngine cal then updateBudget a1 cal (u + d.toNat) else a1
          if !inJumpEngine ret then updateBudget a2 ret u else a2
        else a1
      else a
    else a) arr

private def iterBudget (onlyNoNmi : Bool) : Nat → ByteArray → ByteArray
  | 0, arr => arr
  | n + 1, arr => iterBudget onlyNoNmi n (budgetStep onlyNoNmi arr)

private def callerBudgetArr : ByteArray :=
  let base := ByteArray.mk (Array.replicate 0x8000 0xFF)
  let init := shapeTable.foldl (fun a e =>
    let pc := e.1; let k := e.2.1
    if pc < 0x8000 then a
    else if k == 0 then a.set! (pc - 0x8000).toNat 0
    else if k == 2 then a.set! (pc - 0x8000).toNat 7
    else a) base
  iterBudget false 16 init

def callerBudget (pc : UInt16) : Nat :=
  if pc < 0x8000 then 0 else (callerBudgetArr.get! (pc - 0x8000).toNat).toNat

private def noNmiBudgetArr : ByteArray :=
  let init := (ByteArray.mk (Array.replicate 0x8000 0xFF)).set! 0 0
  iterBudget true 16 init

def noNmiBudget (pc : UInt16) : Nat :=
  if pc < 0x8000 then 0 else (noNmiBudgetArr.get! (pc - 0x8000).toNat).toNat

def nonJeIyrSites : List UInt16 :=
  nonIrqShapePcs.filter fun pc => staticMode pc == .iyr && pc != 0x8E0D && pc != 0x8E12

def watchedApuDmaPcs : List UInt16 :=
  [0x80B3] ++ w4015DirectSites ++
    [0xF2D3, 0xF38D, 0xF38E, 0xF391, 0xF393, 0xF396, 0xF399, 0xF39B, 0xF3AB, 0xF3AF, 0x8004, 0x8009]

def readJoypadPcs : List UInt16 :=
  [0x8E5E, 0x8E61, 0x8E62, 0x8E63, 0x8E66, 0x8E69,
   0x8E6A, 0x8E6C, 0x8E6D, 0x8E70, 0x8E72, 0x8E73, 0x8E75, 0x8E76, 0x8E77, 0x8E78,
   0x8E79, 0x8E7B, 0x8E7E, 0x8E7F, 0x8E81, 0x8E84, 0x8E86, 0x8E87, 0x8E89, 0x8E8C,
   0x8E8D, 0x8E8E, 0x8E91]

private def allShapeSuccs (pc : UInt16) : List UInt16 :=
  let intra := liveIntraSuccs pc
  if staticMn pc == .JSR && romWordAt (pc + 1) != 0x8E04 then
    romWordAt (pc + 1) :: (pc + 3) :: intra
  else intra

private def shapePreds (target : UInt16) : List UInt16 :=
  (shapeTable.toList.filter fun e =>
    e.2.1 ≤ 2 && (liveIntraSuccs e.1).contains target).map (·.1)

private def isSortedStrict : List UInt16 → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => x < y && isSortedStrict (y :: rest)

def noNmiCert : Bool :=
  noNmiNodes.size == 98 &&
  isSortedStrict noNmiNodes.toList &&
  isNoNmiPc 0x8000 &&
  shapeTable.toList.all fun e =>
    let pc := e.1; let k := e.2.1; let d := e.2.2
    if k ≤ 2 then
      (if k == 0 then isNoNmiPc pc else true) &&
      (if isNoNmiPc pc then
        !inJumpEngine pc &&
        dispatchSites.toList.all (fun s => s.1 != pc) &&
        noNmiBudget pc + (d.toNat - 2) ≤ 4 &&
        (liveIntraSuccs pc).all isNoNmiPc &&
        (if staticMn pc == .JSR then
          romWordAt (pc + 1) != 0x8E04 &&
          isNoNmiPc (romWordAt (pc + 1)) &&
          isNoNmiPc (pc + 3)
        else true)
      else true)
    else true

def bootPrefixCert : Bool :=
  isBootPrefixPc 0x8000 &&
  shapePreds 0x8009 == [0x8007] &&
  staticMn 0x8007 == .LDX && staticMode 0x8007 == .imm && romByteAt 0x8008 == 0xFF &&
  romByteAt 0x8009 == 0x9A &&
  shapeTable.toList.all fun e =>
    let pc := e.1; let k := e.2.1; let d := e.2.2
    if k ≤ 2 then
      if isBootPrefixPc pc then
        k == 0 && d == 2 && !inJumpEngine pc &&
        staticMn pc != .JSR && staticMn pc != .PHA && staticMn pc != .PHP &&
        staticMn pc != .PLA && staticMn pc != .PLP && staticMn pc != .RTS && staticMn pc != .RTI &&
        (staticMn pc != .TXS || pc == 0x8009) &&
        (if pc == 0x8009 then liveIntraSuccs pc == [0x800A] && !isBootPrefixPc 0x800A
         else (liveIntraSuccs pc).all isBootPrefixPc)
      else
        staticMn pc != .TXS &&
        (allShapeSuccs pc).all (fun v => !isBootPrefixPc v)
    else true

def pre8046Cert : Bool :=
  isPre8046Pc 0x8000 &&
  shapePreds 0x8004 == [0x8002] &&
  staticMn 0x8002 == .LDA && staticMode 0x8002 == .imm && romByteAt 0x8003 == 0x10 &&
  staticMn 0x8004 == .STA && staticMode 0x8004 == .abw && romWordAt 0x8005 == 0x2000 &&
  shapeTable.toList.all fun e =>
    let pc := e.1; let k := e.2.1
    if k ≤ 2 then
      (if isNoNmiPc pc && !isPre8046Pc pc then
        (allShapeSuccs pc).all (fun v => !isPre8046Pc v)
      else true) &&
      (if isPre8046Pc pc then
        (k == 0 || k == 1) && !inJumpEngine pc &&
        (if staticMn pc == .JSR then
          pc == 0x802B && romWordAt (pc + 1) == 0x90CC && isPre8046Pc 0x802E
        else true) &&
        (if writesMemMn (staticMn pc) then
          (staticMn pc == .STA || staticMn pc == .STX || staticMn pc == .STY) &&
          (match staticMode pc with
           | .abw | .abr => !isPpuCtrl (romWordAt (pc + 1)) || pc == 0x8004
           | .zpw | .zxw | .zyw => true
           | .iyw => pc == 0x90DC
           | _ => false)
        else true)
      else true)
    else true

def budgetCert : Bool :=
  callerBudget 0x8000 == 0 &&
  callerBudget 0x8082 == 7 &&
  dispatchSites.toList.all (fun s =>
    s.2 ≤ 55 &&
    callerBudget s.1 + 2 ≤ 26 &&
    (List.range s.2).all (fun a => callerBudget s.1 ≤ callerBudget (siteTarget s.1 a))) &&
  shapeTable.toList.all fun e =>
    let pc := e.1; let k := e.2.1; let d := e.2.2
    if k ≤ 2 && !inJumpEngine pc then
      (if k == 0 then callerBudget pc == 0 && d ≤ 4 else true) &&
      callerBudget pc < 0xFF &&
      callerBudget pc + (d.toNat - 2) ≤ 35 &&
      (if isNoNmiPc pc then noNmiBudget pc < 0xFF && noNmiBudget pc + (d.toNat - 2) ≤ 4 else true) &&
      (liveIntraSuccs pc).all (fun v =>
        inJumpEngine v ||
        (callerBudget pc ≤ callerBudget v && (!isNoNmiPc pc || noNmiBudget pc ≤ noNmiBudget v))) &&
      (if staticMn pc == .JSR && romWordAt (pc + 1) != 0x8E04 then
        let cal := romWordAt (pc + 1); let ret := pc + 3
        !inJumpEngine cal && !inJumpEngine ret &&
        shapeAt cal == some (1, 2) &&
        callerBudget pc + d.toNat ≤ callerBudget cal &&
        callerBudget pc ≤ callerBudget ret &&
        (!isNoNmiPc pc || (noNmiBudget pc + d.toNat ≤ noNmiBudget cal && noNmiBudget pc ≤ noNmiBudget ret))
      else true)
    else if k ≤ 2 && inJumpEngine pc then
      k == 1
    else true

private def isJsrCallee (pc : UInt16) : Bool :=
  shapeTable.any fun e => e.2.1 ≤ 2 && staticMn e.1 == .JSR && romWordAt (e.1 + 1) == pc && romWordAt (e.1 + 1) != 0x8E04

private def isJsrRet (pc : UInt16) : Bool :=
  shapeTable.any fun e => e.2.1 ≤ 2 && staticMn e.1 == .JSR && romWordAt (e.1 + 1) != 0x8E04 && e.1 + 3 == pc

private def isJeTarget (pc : UInt16) : Bool :=
  dispatchSites.any fun s => (List.range s.2).any fun a => siteTarget s.1 a == pc

private def modifiesX (mn : Mn) : Bool :=
  match mn with
  | .LDX | .INX | .DEX | .TAX | .TSX | .LAX | .LXA | .LAS | .SBX => true
  | _ => false

def apuDmaCert : Bool :=
  (watchedApuDmaPcs ++ readJoypadPcs).all (fun w =>
    w != 0x8000 && w != 0x8082 && !inJumpEngine w &&
    !(isNoNmiPc w && !isPre8046Pc w) &&
    !isJeTarget w &&
    (if w == 0x8E6A then !isJsrRet w
     else if w == 0x8E69 then !isJsrCallee w
     else !isJsrCallee w && !isJsrRet w)) &&
  -- 0x80B3
  shapePreds 0x80B3 == [0x80B1] &&
  staticMn 0x80B1 == .LDA && staticMode 0x80B1 == .imm && romByteAt 0x80B2 == 0x02 &&
  -- w4015DirectSites
  shapePreds 0x803E == [0x803C] && staticMn 0x803C == .LDA && staticMode 0x803C == .imm && romByteAt 0x803D == 0x0F &&
  shapePreds 0xF2E0 == [0xF2DE] && staticMn 0xF2DE == .LDA && staticMode 0xF2DE == .imm && romByteAt 0xF2DF == 0x0F &&
  shapePreds 0xF2FF == [0xF2FD] && staticMn 0xF2FD == .LDA && staticMode 0xF2FD == .imm && romByteAt 0xF2FE == 0x00 &&
  shapePreds 0xF30A == [0xF308] && staticMn 0xF308 == .LDA && staticMode 0xF308 == .imm && romByteAt 0xF309 == 0x0F &&
  shapePreds 0xF335 == [0xF333] && staticMn 0xF333 == .LDA && staticMode 0xF333 == .imm && romByteAt 0xF334 == 0x00 &&
  shapePreds 0xF4AD == [0xF4AB] && staticMn 0xF4AB == .LDX && staticMode 0xF4AB == .imm && romByteAt 0xF4AC == 0x0E &&
  shapePreds 0xF4B2 == [0xF4B0] && staticMn 0xF4B0 == .LDX && staticMode 0xF4B0 == .imm && romByteAt 0xF4B1 == 0x0F &&
  shapePreds 0xF573 == [0xF571] && staticMn 0xF571 == .LDX && staticMode 0xF571 == .imm && romByteAt 0xF572 == 0x0D &&
  shapePreds 0xF578 == [0xF576] && staticMn 0xF576 == .LDX && staticMode 0xF576 == .imm && romByteAt 0xF577 == 0x0F &&
  shapePreds 0xF732 == [0xF730] && staticMn 0xF730 == .LDA && staticMode 0xF730 == .imm && romByteAt 0xF731 == 0x0B &&
  shapePreds 0xF737 == [0xF735] && staticMn 0xF735 == .LDA && staticMode 0xF735 == .imm && romByteAt 0xF736 == 0x0F &&
  shapePreds 0xF2D5 == [0xF2D3] && shapePreds 0xF2D3 == [0xF2D0] &&
  staticMn 0xF2D0 == .LDA && staticMode 0xF2D0 == .abr &&
  staticMn 0xF2D3 == .BNE && romByteAt 0xF2D4 == 0x04 &&
  -- 0xF38D..0xF39B, 0xF3AB, 0xF3AF
  shapePreds 0xF3AB == [0xF3A9] && staticMn 0xF3A9 == .LDX && staticMode 0xF3A9 == .imm && romByteAt 0xF3AA == 0x04 &&
  shapePreds 0xF3AF == [0xF3AD] && staticMn 0xF3AD == .LDX && staticMode 0xF3AD == .imm && romByteAt 0xF3AE == 0x08 &&
  shapePreds 0xF38D == [0xF38B, 0xF3AB, 0xF3AF] &&
  staticMn 0xF38B == .LDX && staticMode 0xF38B == .imm && romByteAt 0xF38C == 0x00 &&
  shapePreds 0xF38E == [0xF38D] && shapePreds 0xF391 == [0xF38E] && shapePreds 0xF393 == [0xF391] &&
  shapePreds 0xF396 == [0xF393] && shapePreds 0xF399 == [0xF396] && shapePreds 0xF39B == [0xF399] &&
  ([0xF38D, 0xF38E, 0xF391, 0xF393, 0xF396, 0xF399, 0xF39B] : List UInt16).all (fun pc =>
    !modifiesX (staticMn pc) && staticMn pc != .JSR && staticMn pc != .RTS && staticMn pc != .RTI) &&
  staticMn 0xF393 == .STA && staticMode 0xF393 == .axw && romWordAt 0xF394 == 0x4002 &&
  staticMn 0xF39B == .STA && staticMode 0xF39B == .axw && romWordAt 0xF39C == 0x4003 &&
  -- ReadJoypads 0x8E5C..0x8E91 (ensuring n.x <= 1 at 0x8E6D: LDA $4016,X)
  staticMn 0x8E5C == .LDA && staticMode 0x8E5C == .imm && romByteAt 0x8E5D == 0x01 &&
  shapePreds 0x8E5E == [0x8E5C] && staticMn 0x8E5E == .STA && staticMode 0x8E5E == .abw &&
  shapePreds 0x8E61 == [0x8E5E] && staticMn 0x8E61 == .LAR && staticMode 0x8E61 == .acc &&
  shapePreds 0x8E62 == [0x8E61] && staticMn 0x8E62 == .TAX &&
  shapePreds 0x8E63 == [0x8E62] && staticMn 0x8E63 == .STA && staticMode 0x8E63 == .abw &&
  shapePreds 0x8E66 == [0x8E63] && staticMn 0x8E66 == .JSR && romWordAt 0x8E67 == 0x8E6A &&
  shapePreds 0x8E69 == [0x8E66] && staticMn 0x8E69 == .INX &&
  shapePreds 0x8E6A == [0x8E69] &&
  shapeTable.toList.all (fun e =>
    if e.2.1 ≤ 2 && staticMn e.1 == .JSR && e.1 + 3 == 0x8E69 then e.1 == 0x8E66 else true) &&
  shapeTable.toList.all (fun e =>
    if e.2.1 ≤ 2 && staticMn e.1 == .JSR && romWordAt (e.1 + 1) == 0x8E6A then e.1 == 0x8E66 else true) &&
  (readJoypadPcs.filter (fun pc => pc ≥ 0x8E6A)).all (fun pc =>
    !modifiesX (staticMn pc) && staticMn pc != .JSR && staticMn pc != .RTI && staticMn pc != .TXS &&
    (liveIntraSuccs pc).all (fun v => readJoypadPcs.contains v && 0x8E6A ≤ v) &&
    (pc == 0x8E6A || (shapePreds pc).all (fun p => p ≥ 0x8E6A && p ≤ 0x8E91))) &&
  readJoypadPcs.all (fun pc => (shapeAt pc).map (·.1) == some 1) &&
  shapeTable.toList.all (fun e =>
    if 0x8E6A ≤ e.1 && e.1 ≤ 0x8E91 then readJoypadPcs.contains e.1 else true) &&
  -- No non-RTS in 0x8E5C..0x8E69 exits 0x8E5C..0x8E69
  ([0x8E5C, 0x8E5E, 0x8E61, 0x8E62, 0x8E63, 0x8E66, 0x8E69] : List UInt16).all (fun pc =>
    !modifiesX (staticMn pc) || pc == 0x8E62 || pc == 0x8E69) &&
  staticMn 0x8E6D == .LDA && staticMode 0x8E6D == .axr &&
  -- Indexed 0x4015 dummy/final read check over all shaped nodes k <= 2
  shapeTable.toList.all (fun e =>
    let pc := e.1; let k := e.2.1
    if k ≤ 2 then
      match staticMode pc with
      | .axr | .axw | .axm | .ayr | .ayw | .aym =>
        let lo := romByteAt (pc + 1)
        let hi := romByteAt (pc + 1 + 1)
        let w := lo.toUInt16 ||| (hi.toUInt16 <<< 8)
        (List.range 256).all fun i =>
          let tr := lo.toUInt16 + i.toUInt16
          let dummy := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
          let final := w + i.toUInt16
          if dummy == 0x4015 || final == 0x4015 then
            (pc == 0x8E6D && i == 0xFF) || (pc == 0xF393 && i == 0x13) || (pc == 0xF39B && i == 0x12)
          else true
      | _ => true
    else true)

def iyrCensusCert : Bool :=
  staticMode 0x8E0D == .iyr && staticMode 0x8E12 == .iyr &&
  staticMn 0x8E0D == .LDA && staticMn 0x8E12 == .LDA &&
  romByteAt 0x8E0E == 0x04 && romByteAt 0x8E13 == 0x04 &&
  (nonIrqShapePcs.filter fun pc => staticMode pc == .iyr && pc != 0x8E0D && pc != 0x8E12) == nonJeIyrSites &&
  nonJeIyrSites.length == 49 &&
  nonJeIyrSites.all (fun pc => staticMn pc == .LDA) &&
  (nonIrqShapePcs.filter fun pc => staticMode pc == .ixr || staticMode pc == .ixw || staticMode pc == .iym) == [] &&
  (List.range 256).all (fun i =>
    let p := opTable[i]!
    (if OfficialMn p.1 && p.2 == .abr then readsMemMn p.1 else true) &&
    (if OfficialMn p.1 && p.2 == .iyw then writesMemMn p.1 else true) &&
    (if OfficialMn p.1 && writesMemMn p.1 && (p.1 != .STA && p.1 != .STX && p.1 != .STY) then
      readsMemMn p.1 && (p.2 == .zpr || p.2 == .zxr || p.2 == .abr || p.2 == .axm)
    else true)) &&
  dispatchSites.toList.all (fun s =>
    (List.range s.2).all fun a =>
      let p0 := (s.1 + 2) + (2 * a).toUInt16
      let p1 := (s.1 + 2) + (2 * a + 1).toUInt16
      p0 ≥ 0x8000 && p1 ≥ 0x8000 && ((s.1 + 2) >>> 8).toUInt8 != 0x40 &&
      (s.1 + 2).toNat + 2 * a + 1 < 0x10000)

theorem noNmiCert_true : noNmiCert = true := by native_decide
theorem bootPrefixCert_true : bootPrefixCert = true := by native_decide
theorem pre8046Cert_true : pre8046Cert = true := by native_decide
theorem budgetCert_true : budgetCert = true := by native_decide
theorem apuDmaCert_true : apuDmaCert = true := by native_decide
theorem iyrCensusCert_true : iyrCensusCert = true := by native_decide

def stackClosureCert : Bool :=
  noNmiCert && bootPrefixCert && pre8046Cert && budgetCert && apuDmaCert && iyrCensusCert

theorem stackClosureCert_true : stackClosureCert = true := by
  simp only [stackClosureCert, noNmiCert_true, bootPrefixCert_true, pre8046Cert_true,
    budgetCert_true, apuDmaCert_true, iyrCensusCert_true, Bool.and_self]

/-! ## Part B: `FramesTailWF` Uniqueness & `notLiveStackAddr_of_highStack_safe_ge` -/

theorem stackMatches_prefix_eq (ram : ByteArray) :
    ∀ (sp : UInt8) (xs ys : List UInt8),
      xs.length = ys.length →
      StackMatches ram sp xs →
      StackMatches ram sp ys →
      xs = ys
  | _, [], [], _, _, _ => rfl
  | sp, x :: xs, y :: ys, hlen, ⟨hx, htx⟩, ⟨hy, hty⟩ => by
    have hxy : x = y := hx.symm.trans hy
    have hrest := stackMatches_prefix_eq ram (sp + 1) xs ys (Nat.succ.inj hlen) htx hty
    exact hxy ▸ hrest ▸ rfl

private theorem stackMatches_append_split (ram : ByteArray) :
    ∀ (xs ys : List UInt8) (sp : UInt8),
      StackMatches ram sp (xs ++ ys) →
      StackMatches ram sp xs ∧ StackMatches ram (sp + UInt8.ofNat xs.length) ys
  | [], ys, sp, hm => ⟨trivial, by simpa using hm⟩
  | _ :: xs, ys, sp, ⟨h0, htail⟩ => by
    have ih := stackMatches_append_split ram xs ys (sp + 1) htail
    have hadd : (sp + 1) + UInt8.ofNat xs.length = sp + UInt8.ofNat (xs.length + 1) := by
      apply UInt8.toNat.inj
      rw [UInt8.toNat_add, UInt8.toNat_add, UInt8.toNat_add]
      change (((sp.toNat + 1) % 256 + xs.length % 256) % 256) = (sp.toNat + (xs.length + 1) % 256) % 256
      omega
    exact ⟨⟨h0, ih.1⟩, hadd ▸ ih.2⟩

private theorem u8_add_ofNat_eq (sp : UInt8) (n : Nat) (h : sp.toNat + n ≤ 0xFF) :
    (sp + UInt8.ofNat n).toNat = sp.toNat + n := by
  rw [UInt8.toNat_add]
  change (sp.toNat + n % 256) % 256 = sp.toNat + n
  omega

theorem framesTailWF_unique (ram : ByteArray) :
    ∀ (fs1 fs2 : List Frame) (k d : UInt8) (ct1 ct2 : List UInt8) (sp : UInt8),
      FramesTailWF k d ct1 fs1 →
      FramesTailWF k d ct2 fs2 →
      StackMatches ram sp (ct1 ++ fs1.flatMap Frame.bytes) →
      StackMatches ram sp (ct2 ++ fs2.flatMap Frame.bytes) →
      sp.toNat + (ct1 ++ fs1.flatMap Frame.bytes).length ≤ 0xFF →
      sp.toNat + (ct2 ++ fs2.flatMap Frame.bytes).length ≤ 0xFF →
      ct1 = ct2 ∧ fs1 = fs2
  | [], fs2, k, d, ct1, ct2, sp, hw1, hw2, hm1, hm2, hb1, hb2 => by
    dsimp [FramesTailWF] at hw1
    split at hw1
    · rename_i hk0
      have hk : k = 0 := beq_iff_eq.mp hk0
      subst hk
      cases fs2 with
      | nil =>
        dsimp [FramesTailWF] at hw2
        have hlen : ct1.length = ct2.length := by omega
        simp only [List.flatMap_nil, List.append_nil] at hm1 hm2
        exact ⟨stackMatches_prefix_eq ram sp ct1 ct2 hlen hm1 hm2, rfl⟩
      | cons f2 rest2 =>
        cases f2 <;> simp [FramesTailWF] at hw2
    · exact False.elim hw1
  | Frame.disp _ _ _ _ :: _, _, _, _, _, _, _, hw1, _, _, _, _, _ => by
    simp [FramesTailWF] at hw1
  | Frame.call ret1 ck1 cd1 cts1 :: rest1, fs2, k, d, ct1, ct2, sp, hw1, hw2, hm1, hm2, hb1, hb2 => by
    dsimp [FramesTailWF] at hw1
    split at hw1
    · rename_i hk1
      have hk : k = 1 := beq_iff_eq.mp hk1
      subst hk
      cases fs2 with
      | nil => simp [FramesTailWF] at hw2
      | cons f2 rest2 =>
        cases f2 with
        | disp _ _ _ _ => simp [FramesTailWF] at hw2
        | nmi _ _ _ _ _ => simp [FramesTailWF] at hw2
        | call ret2 ck2 cd2 cts2 =>
          simp only [FramesTailWF, beq_self_eq_true, ↓reduceIte] at hw1 hw2
          rcases hw1 with ⟨hl1, _, hsh1, _, _, _, htail1⟩
          rcases hw2 with ⟨hl2, _, hsh2, _, _, _, htail2⟩
          have hclen : ct1.length = ct2.length := by omega
          have hm1s := stackMatches_append_split ram ct1 _ sp hm1
          have hm2s := stackMatches_append_split ram ct2 _ sp hm2
          have hct : ct1 = ct2 := stackMatches_prefix_eq ram sp ct1 ct2 hclen hm1s.1 hm2s.1
          subst hct
          let sp1 := sp + UInt8.ofNat ct1.length
          have hsp1 : sp1.toNat = sp.toNat + ct1.length := by
            simp only [List.length_append] at hb1
            exact u8_add_ofNat_eq sp ct1.length (by omega)
          have hb1' : sp1.toNat + ((Frame.call ret1 ck1 cd1 cts1 :: rest1).flatMap Frame.bytes).length ≤ 0xFF := by
            simp only [List.length_append] at hb1
            rw [hsp1]; omega
          have hb2' : sp1.toNat + ((Frame.call ret2 ck2 cd2 cts2 :: rest2).flatMap Frame.bytes).length ≤ 0xFF := by
            simp only [List.length_append] at hb2
            rw [hsp1]; omega
          have hpop1 := ramWord_of_stackMatches_rts
            (ram := ram) (s := sp1) (ret := ret1) (rest := cts1 ++ rest1.flatMap Frame.bytes)
            (by simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using hb1')
            (by simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using hm1s.2)
          have hpop2 := ramWord_of_stackMatches_rts
            (ram := ram) (s := sp1) (ret := ret2) (rest := cts2 ++ rest2.flatMap Frame.bytes)
            (by simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using hb2')
            (by simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using hm2s.2)
          have hret : ret1 = ret2 := hpop1.1.symm.trans hpop2.1
          subst hret
          rw [hsh1] at hsh2
          injection hsh2 with hp
          have hck : ck1 = ck2 := congrArg Prod.fst hp
          have hcd : cd1 = cd2 := congrArg Prod.snd hp
          subst hck hcd
          have ih := framesTailWF_unique ram rest1 rest2 ck1 cd1 cts1 cts2 (sp1 + 2)
            htail1 htail2 hpop1.2.1 hpop2.2.1 hpop1.2.2 hpop2.2.2
          exact ⟨rfl, by rw [ih.1, ih.2]⟩
    · exact False.elim hw1
  | Frame.nmi p1 ret1 pk1 pd1 pts1 :: rest1, fs2, k, d, ct1, ct2, sp, hw1, hw2, hm1, hm2, hb1, hb2 => by
    dsimp [FramesTailWF] at hw1
    split at hw1
    · rename_i hk2
      have hk : k = 2 := beq_iff_eq.mp hk2
      subst hk
      cases fs2 with
      | nil => simp [FramesTailWF] at hw2
      | cons f2 rest2 =>
        cases f2 with
        | disp _ _ _ _ => simp [FramesTailWF] at hw2
        | call _ _ _ _ => simp [FramesTailWF] at hw2
        | nmi p2 ret2 pk2 pd2 pts2 =>
          simp only [FramesTailWF, beq_self_eq_true, ↓reduceIte] at hw1 hw2
          rcases hw1 with ⟨hl1, _, hsh1, _, _, _, _, htail1⟩
          rcases hw2 with ⟨hl2, _, hsh2, _, _, _, _, htail2⟩
          have hclen : ct1.length = ct2.length := by omega
          have hm1s := stackMatches_append_split ram ct1 _ sp hm1
          have hm2s := stackMatches_append_split ram ct2 _ sp hm2
          have hct : ct1 = ct2 := stackMatches_prefix_eq ram sp ct1 ct2 hclen hm1s.1 hm2s.1
          subst hct
          let sp1 := sp + UInt8.ofNat ct1.length
          have hsp1 : sp1.toNat = sp.toNat + ct1.length := by
            simp only [List.length_append] at hb1
            exact u8_add_ofNat_eq sp ct1.length (by omega)
          have hb1' : sp1.toNat + ((Frame.nmi p1 ret1 pk1 pd1 pts1 :: rest1).flatMap Frame.bytes).length ≤ 0xFF := by
            simp only [List.length_append] at hb1
            rw [hsp1]; omega
          have hb2' : sp1.toNat + ((Frame.nmi p2 ret2 pk2 pd2 pts2 :: rest2).flatMap Frame.bytes).length ≤ 0xFF := by
            simp only [List.length_append] at hb2
            rw [hsp1]; omega
          have hpop1 := ramWord_of_stackMatches_rti
            (ram := ram) (s := sp1) (p := p1) (ret := ret1) (rest := pts1 ++ rest1.flatMap Frame.bytes)
            (by simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using hb1')
            (by simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using hm1s.2)
          have hpop2 := ramWord_of_stackMatches_rti
            (ram := ram) (s := sp1) (p := p2) (ret := ret2) (rest := pts2 ++ rest2.flatMap Frame.bytes)
            (by simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using hb2')
            (by simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using hm2s.2)
          have hp_eq : p1 = p2 := hpop1.1.symm.trans hpop2.1
          have hret : ret1 = ret2 := hpop1.2.1.symm.trans hpop2.2.1
          subst hp_eq hret
          rw [hsh1] at hsh2
          injection hsh2 with hp
          have hpk : pk1 = pk2 := congrArg Prod.fst hp
          have hpd : pd1 = pd2 := congrArg Prod.snd hp
          subst hpk hpd
          have ih := framesTailWF_unique ram rest1 rest2 pk1 pd1 pts1 pts2 (sp1 + 3)
            htail1 htail2 hpop1.2.2.1 hpop2.2.2.1 hpop1.2.2.2 hpop2.2.2.2
          exact ⟨rfl, by rw [ih.1, ih.2]⟩
    · exact False.elim hw1

theorem notLiveStackAddr_of_isHighStackAddr_false_ge (sp : UInt8) (a : UInt16)
    (hs : 0xDC ≤ sp.toNat) (hf : isHighStackAddr a = false) :
    NotLiveStackAddr sp a := by
  intro ha ⟨hlo, hhi⟩
  have h1 : decide (a < 0x2000) = true := decide_eq_true ha
  have h2 : decide (0x1DC < (a &&& 0x7FF).toNat) = true := decide_eq_true (by omega)
  have h3 : decide ((a &&& 0x7FF).toNat < 0x200) = true := decide_eq_true (by omega)
  dsimp only [isHighStackAddr] at hf
  rw [h1, h2, h3] at hf
  cases hf

private theorem isHighStackAddr_lt_1DC_false (a : UInt16) (ha : a.toNat ≤ 0x1DC) :
    isHighStackAddr a = false := by
  have hand : (a &&& (0x7FF : UInt16)).toNat ≤ a.toNat := by
    rw [UInt16.toNat_and]; exact Nat.and_le_left
  have h0 : decide (0x1DC < (a &&& 0x7FF).toNat) = false := decide_eq_false (by omega)
  dsimp only [isHighStackAddr]
  rw [h0]
  simp

private theorem u8_toNat_toUInt16_eq' (x : UInt8) : x.toNat.toUInt16 = x.toUInt16 := by
  apply UInt16.toNat.inj
  have hx := x.toNat_lt
  rw [UInt8.toNat_toUInt16]
  change x.toNat % 65536 = x.toNat
  omega

private theorem static_writesMem_mode_cases' (n : Nes) (h : StackInv n)
    (hw : writesMemMn (staticMn n.pc) = true) :
    staticMode n.pc = .zpw ∨ staticMode n.pc = .zpr ∨ staticMode n.pc = .zxw ∨
    staticMode n.pc = .zxr ∨ staticMode n.pc = .zyw ∨ staticMode n.pc = .abw ∨
    staticMode n.pc = .abr ∨ staticMode n.pc = .axw ∨ staticMode n.pc = .axm ∨
    staticMode n.pc = .ayw ∨ staticMode n.pc = .iyw ∨ staticMode n.pc = .ixw := by
  have hoff : OfficialMn (staticMn n.pc) = true := by
    have ho := stackInv_official n h
    rwa [fetch_eq_romByteAt n (stackInv_pc_rom n h) h.1] at ho
  have hi := List.all_eq_true.mp opTable_writesMem_modes (romByteAt n.pc).toNat
    (List.mem_range.mpr (romByteAt n.pc).toNat_lt)
  have hcond : (OfficialMn (staticMn n.pc) && writesMemMn (staticMn n.pc)) = true := by
    simp [hoff, hw]
  dsimp only [staticMn, staticMode] at *
  simp only [hcond, ↓reduceIte] at hi
  cases hm : opTable[(romByteAt n.pc).toNat]!.2 with
  | zpw => left; rfl
  | zpr => right; left; rfl
  | zxw => right; right; left; rfl
  | zxr => right; right; right; left; rfl
  | zyw => right; right; right; right; left; rfl
  | abw => right; right; right; right; right; left; rfl
  | abr => right; right; right; right; right; right; left; rfl
  | axw => right; right; right; right; right; right; right; left; rfl
  | axm => right; right; right; right; right; right; right; right; left; rfl
  | ayw => right; right; right; right; right; right; right; right; right; left; rfl
  | iyw => right; right; right; right; right; right; right; right; right; right; left; rfl
  | ixw => right; right; right; right; right; right; right; right; right; right; right; rfl
  | _ => rw [hm] at hi; exact absurd hi (by decide)

theorem isHighStackAddr_of_highStack_safe (n : Nes) (h : StackInv n)
    (hw : writesMemMn (staticMn n.pc) = true)
    (hax : n.pc ∈ highStackAbsXSites → n.x.toNat ≤ 0xA8)
    (hiy : n.pc ∈ highStackIywSites →
      isHighStackAddr (((n.ram.get! (romByteAt (n.pc + 1)).toNat).toUInt16 |||
        ((n.ram.get! (romByteAt (n.pc + 1) + 1).toNat).toUInt16 <<< 8)) + n.y.toUInt16) = false) :
    isHighStackAddr (((addr (staticMode n.pc)).run (fetch.run n).2).2.ta) = false := by
  rcases h.2.2.2.2.2 with ⟨k, d, curTemps, fs, ⟨hsh, hk2, _⟩, _, _⟩
  have hcert := List.all_eq_true.mp cfgNode_shapeAt_highStack_sound n.pc (stackInv_pc_mem_cfgNodes n h)
  rw [hsh] at hcert
  dsimp only at hcert
  have hnotk : (!decide (k ≤ 2)) = false := by simp [hk2]
  rw [hnotk, Bool.false_or] at hcert
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨hdir, hax_mem⟩, hay⟩, hiy_mem⟩
  have hprg := h.1
  have hsz := h.2.1
  have hpc := stackInv_pc_rom n h
  have hend := stackInv_pc_end_lt n h
  rcases static_writesMem_mode_cases' n h hw with
    hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
  · have hta := postFetch_addr_zpw_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    exact isHighStackAddr_lt_1DC_false _ (by have := (romByteAt (n.pc + 1)).toNat_lt; rw [UInt8.toNat_toUInt16]; omega)
  · have hta := postFetch_addr_zpr_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    exact isHighStackAddr_lt_1DC_false _ (by have := (romByteAt (n.pc + 1)).toNat_lt; rw [UInt8.toNat_toUInt16]; omega)
  · have hta := postFetch_addr_zxw_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    exact isHighStackAddr_lt_1DC_false _ (by have := (romByteAt (n.pc + 1) + n.x).toNat_lt; rw [UInt8.toNat_toUInt16]; omega)
  · have hta := postFetch_addr_zxr_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    exact isHighStackAddr_lt_1DC_false _ (by have := (romByteAt (n.pc + 1) + n.x).toNat_lt; rw [UInt8.toNat_toUInt16]; omega)
  · have hta := postFetch_addr_zyw_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    exact isHighStackAddr_lt_1DC_false _ (by have := (romByteAt (n.pc + 1) + n.y).toNat_lt; rw [UInt8.toNat_toUInt16]; omega)
  · have hta := postFetch_addr_abw_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    dsimp [mayHitHighDirect] at hdir; rw [hw, hm] at hdir; exact Bool.eq_false_iff.mpr (by simpa using hdir)
  · have hta := postFetch_addr_abr_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    dsimp [mayHitHighDirect] at hdir; rw [hw, hm] at hdir; exact Bool.eq_false_iff.mpr (by simpa using hdir)
  · have hta := postFetch_addr_absX_ta n .axw (Or.inl rfl) hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    rcases hax_mem with hf | hmem
    · dsimp [mayHitHighAbsX] at hf
      rw [hw, hm] at hf
      have hfalse : (List.range 256).any (fun i => isHighStackAddr (romWordAt (n.pc + 1) + i.toUInt16)) = false := by
        simpa using hf
      exact Bool.eq_false_iff.mpr fun ht =>
        have htrue : (List.range 256).any (fun i => isHighStackAddr (romWordAt (n.pc + 1) + i.toUInt16)) = true :=
          List.any_eq_true.mpr ⟨n.x.toNat, List.mem_range.mpr n.x.toNat_lt,
            by rw [u8_toNat_toUInt16_eq']; exact ht⟩
        by rw [htrue] at hfalse; cases hfalse
    · have hp := List.all_eq_true.mp highStack_absX_props n.pc hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      have hx := hax hmem
      have hhi := hp.2
      have hsum : (romWordAt (n.pc + 1) + n.x.toUInt16).toNat ≤ 0x1DC := by
        rw [UInt16.toNat_add, UInt8.toNat_toUInt16]
        omega
      exact isHighStackAddr_lt_1DC_false _ hsum
  · have hta := postFetch_addr_absX_ta n .axm (Or.inr (Or.inr rfl)) hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    rcases hax_mem with hf | hmem
    · dsimp [mayHitHighAbsX] at hf
      rw [hw, hm] at hf
      have hfalse : (List.range 256).any (fun i => isHighStackAddr (romWordAt (n.pc + 1) + i.toUInt16)) = false := by
        simpa using hf
      exact Bool.eq_false_iff.mpr fun ht =>
        have htrue : (List.range 256).any (fun i => isHighStackAddr (romWordAt (n.pc + 1) + i.toUInt16)) = true :=
          List.any_eq_true.mpr ⟨n.x.toNat, List.mem_range.mpr n.x.toNat_lt,
            by rw [u8_toNat_toUInt16_eq']; exact ht⟩
        by rw [htrue] at hfalse; cases hfalse
    · have hp := List.all_eq_true.mp highStack_absX_props n.pc hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      have hx := hax hmem
      have hhi := hp.2
      have hsum : (romWordAt (n.pc + 1) + n.x.toUInt16).toNat ≤ 0x1DC := by
        rw [UInt16.toNat_add, UInt8.toNat_toUInt16]
        omega
      exact isHighStackAddr_lt_1DC_false _ hsum
  · have hta := postFetch_addr_absY_ta n .ayw (Or.inl rfl) hprg hpc (by simpa [hm] using hend)
    rw [hm, hta]
    dsimp [mayHitHighAbsY] at hay
    rw [hw, hm] at hay
    have hfalse : (List.range 256).any (fun i => isHighStackAddr (romWordAt (n.pc + 1) + i.toUInt16)) = false := by
      simpa using hay
    exact Bool.eq_false_iff.mpr fun ht =>
      have htrue : (List.range 256).any (fun i => isHighStackAddr (romWordAt (n.pc + 1) + i.toUInt16)) = true :=
        List.any_eq_true.mpr ⟨n.y.toNat, List.mem_range.mpr n.y.toNat_lt,
          by rw [u8_toNat_toUInt16_eq']; exact ht⟩
      by rw [htrue] at hfalse; cases hfalse
  · have hmem : n.pc ∈ highStackIywSites := by
      rcases hiy_mem with hf | hmem
      · dsimp [isIndirectWrite] at hf; simp [hw, hm] at hf
      · exact hmem
    have hta := postFetch_addr_iy_ta n .iyw (Or.inl rfl) hprg hsz hpc (by simpa [hm] using hend)
    rw [hm, hta]
    exact hiy hmem
  · have hmem : n.pc ∈ highStackIywSites := by
      rcases hiy_mem with hf | hmem
      · dsimp [isIndirectWrite] at hf; simp [hw, hm] at hf
      · exact hmem
    have hp := List.all_eq_true.mp highStack_iyw_props n.pc hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rw [hm] at hp
    cases hp.1.1

theorem notLiveStackAddr_of_highStack_safe_ge (n : Nes) (h : StackInv n)
    (hs : 0xDC ≤ n.s.toNat) (hw : writesMemMn (staticMn n.pc) = true)
    (hax : n.pc ∈ highStackAbsXSites → n.x.toNat ≤ 0xA8)
    (hiy : n.pc ∈ highStackIywSites →
      isHighStackAddr (((n.ram.get! (romByteAt (n.pc + 1)).toNat).toUInt16 |||
        ((n.ram.get! (romByteAt (n.pc + 1) + 1).toNat).toUInt16 <<< 8)) + n.y.toUInt16) = false) :
    NotLiveStackAddr n.s (((addr (staticMode n.pc)).run (fetch.run n).2).2.ta) :=
  notLiveStackAddr_of_isHighStackAddr_false_ge n.s _ hs
    (isHighStackAddr_of_highStack_safe n h hw hax hiy)

/-! ## Part C: `StackClosureInv`, `ReducedStepSide`, SP Headroom `0xDC ≤ n.s.toNat`, & Fault-Freedom -/

def InNmiNow (k : UInt8) (fs : List Frame) : Prop :=
  InNmi k fs

def NoNmiFrames (pc : UInt16) : List Frame → Prop
  | [] => isNoNmiPc pc = true
  | Frame.call ret _ _ _ :: rest =>
      isNoNmiPc pc = true ∧ isNoNmiPc ret = true ∧ NoNmiFrames ret rest ∧
      (isPre8046Pc pc = false → isPre8046Pc ret = false)
  | Frame.disp _ _ _ _ :: _ => False
  | Frame.nmi _ _ _ _ _ :: _ => False

def Pre8046Frames : List Frame → Prop
  | [] => True
  | Frame.call ret _ _ _ :: rest => isPre8046Pc ret = true ∧ Pre8046Frames rest
  | Frame.disp _ _ _ _ :: _ => False
  | Frame.nmi _ _ _ _ _ :: _ => False

def w4015ASites : List UInt16 :=
  [0x803E, 0xF2E0, 0xF2FF, 0xF30A, 0xF335, 0xF732, 0xF737]

def w4015XSites : List UInt16 :=
  [0xF4AD, 0xF4B2, 0xF573, 0xF578]

def f38dSites : List UInt16 :=
  [0xF38D, 0xF38E, 0xF391, 0xF393, 0xF396, 0xF399, 0xF39B]

def isLocalAny (pc : UInt16) : Bool :=
  pc == 0x8004 || pc == 0x8009 || pc == 0x80B3 ||
  w4015ASites.contains pc || w4015XSites.contains pc ||
  pc == 0xF2D3 || pc == 0xF2D5 || pc == 0xF3AB || pc == 0xF3AF ||
  f38dSites.contains pc ||
  pc == 0x8E5E || pc == 0x8E61 || pc == 0x8E62 || pc == 0x8E63 || pc == 0x8E66 ||
  pc == 0x8E69 || (0x8E6A ≤ pc && pc ≤ 0x8E91)

private def edgeLocalOk (pc v : UInt16) : Bool :=
  let mn := staticMn pc
  let md := staticMode pc
  (!isLocalAny v) ||
  (v == 0x8004 && pc == 0x8002 && mn == .LDA && md == .imm && romByteAt (pc + 1) == 0x10) ||
  (v == 0x8009 && pc == 0x8007 && mn == .LDX && md == .imm && romByteAt (pc + 1) == 0xFF) ||
  (v == 0x80B3 && pc == 0x80B1 && mn == .LDA && md == .imm && romByteAt (pc + 1) == 0x02) ||
  (w4015ASites.contains v && mn == .LDA && md == .imm && (romByteAt (pc + 1) &&& 0x10) == 0 && v == pc + 2) ||
  (w4015XSites.contains v && mn == .LDX && md == .imm && (romByteAt (pc + 1) &&& 0x10) == 0 && v == pc + 2) ||
  (v == 0xF2D3 && pc == 0xF2D0 && mn == .LDA && md == .abr) ||
  (v == 0xF2D5 && pc == 0xF2D3 && mn == .BNE && v == pc + 2) ||
  (v == 0xF3AB && pc == 0xF3A9 && mn == .LDX && md == .imm && romByteAt (pc + 1) == 0x04) ||
  (v == 0xF3AF && pc == 0xF3AD && mn == .LDX && md == .imm && romByteAt (pc + 1) == 0x08) ||
  (v == 0xF38D && pc == 0xF38B && mn == .LDX && md == .imm && romByteAt (pc + 1) == 0x00) ||
  (v == 0xF38D && pc == 0xF3AB && mn == .BNE) ||
  (v == 0xF38D && pc == 0xF3AF && mn == .BNE) ||
  (f38dSites.contains v && f38dSites.contains pc &&
    !modifiesX mn && mn != .JSR) ||
  (v == 0x8E5E && pc == 0x8E5C && mn == .LDA && md == .imm && romByteAt (pc + 1) == 0x01) ||
  (v == 0x8E61 && pc == 0x8E5E && mn == .STA && md == .abw) ||
  (v == 0x8E62 && pc == 0x8E61 && mn == .LAR && md == .acc) ||
  (v == 0x8E63 && pc == 0x8E62 && mn == .TAX) ||
  (v == 0x8E66 && pc == 0x8E63 && mn == .STA && md == .abw) ||
  (v == 0x8E69 && pc == 0x8E66 && mn == .JSR && v == pc + 3) ||
  (v == 0x8E6A && pc == 0x8E66 && mn == .JSR && romWordAt (pc + 1) == 0x8E6A) ||
  (v == 0x8E6A && pc == 0x8E69 && mn == .INX && v == pc + 1) ||
  (0x8E6A ≤ v && v ≤ 0x8E91 && 0x8E6A ≤ pc && pc ≤ 0x8E91 &&
    !modifiesX mn && mn != .JSR)

private def f38dStepOk (pc : UInt16) : Bool :=
  !f38dSites.contains pc ||
  (let mn := staticMn pc
   !modifiesX mn && mn != .JSR && mn != .RTS && mn != .RTI &&
   !(mn == .JMP && staticMode pc == .ind) &&
   (allShapeSuccs pc).all (fun v => f38dSites.contains v || !isLocalAny v))

private def joyLoopStepOk (pc : UInt16) : Bool :=
  !(0x8E6A ≤ pc && pc ≤ 0x8E91) ||
  (let mn := staticMn pc
   !modifiesX mn && mn != .JSR && mn != .RTI &&
   !(mn == .JMP && staticMode pc == .ind) &&
   (mn != .RTS || pc == 0x8E8C || pc == 0x8E91) &&
   (mn == .RTS || (allShapeSuccs pc).all (fun v => 0x8E6A ≤ v && v ≤ 0x8E91)))

private def jsrOkForLocal (pc : UInt16) : Bool :=
  staticMn pc != .JSR ||
  (let callee := romWordAt (pc + 1)
   let ret := pc + 3
   if callee == 0x8E04 then
     dispatchSites.toList.any (fun s => s.1 == pc) &&
     (shapeAt pc == some (1, 2)) &&
     (match shapeAt ret with | none => true | _ => false)
   else
     (!isLocalAny ret || ret == 0x8E69) &&
     (pc != 0x8E66 || (callee == 0x8E6A && ret == 0x8E69)) &&
     (!isLocalAny callee || callee == 0x8E6A))

def apuLocalStepCert : Bool :=
  shapeTable.toList.all (fun e =>
    let pc := e.1; let k := e.2.1
    if k ≤ 2 then
      (!isLocalAny pc || (pc != 0x8000 && pc != 0x8082 && (!(k == 0) || isPre8046Pc pc))) &&
      (isPre8046Pc pc || !isBootPrefixPc pc) &&
      (!(isPre8046Pc pc && k == 0) || (0x8000 ≤ pc && pc ≤ 0x8045)) &&
      (!(isPre8046Pc pc && k != 0) ||
        (k == 1 && (allShapeSuccs pc).all fun v =>
          isPre8046Pc v && match shapeAt v with | some (vk, _) => vk != 0 | none => false)) &&
      (isPre8046Pc pc || (allShapeSuccs pc).all fun v => !(0x8000 ≤ v && v ≤ 0x8045)) &&
      f38dStepOk pc && joyLoopStepOk pc && jsrOkForLocal pc &&
      (allShapeSuccs pc).all (edgeLocalOk pc)
    else true) &&
  dispatchSites.toList.all (fun (site, len) =>
    0x8000 ≤ site && site.toNat + 4 + 2 * len < 0x10000 && len ≤ 60 &&
    (List.range len).all fun i =>
      let t := siteTarget site i
      (shapeAt t == some (1, 2)) && !inJumpEngine t &&
      !isBootPrefixPc t && !isPre8046Pc t && !isLocalAny t)

theorem apuLocalStepCert_true : apuLocalStepCert = true := by native_decide

def FrameBoundsOk : List Frame → Prop
  | [] => True
  | Frame.call ret ck _ _ :: rest =>
      (rest.flatMap Frame.bytes).length ≤ callerBudget ret ∧
      (¬ InNmi ck rest → (rest.flatMap Frame.bytes).length ≤ noNmiBudget ret) ∧
      FrameBoundsOk rest ∧
      isBootPrefixPc ret = false ∧
      (isLocalAny ret = false ∨ ret = 0x8E69)
  | Frame.disp site len idx _ :: rest =>
      (site, len) ∈ dispatchSites.toList ∧ idx < len ∧
      (rest.flatMap Frame.bytes).length ≤ callerBudget (siteTarget site idx) ∧
      (rest.flatMap Frame.bytes).length ≤ 24 ∧
      FrameBoundsOk rest
  | Frame.nmi _ ret pk _ _ :: rest =>
      pk = 0 ∧ rest = [] ∧
      isNoNmiPc ret = true ∧ isPre8046Pc ret = false ∧ isBootPrefixPc ret = false

def BoundedFrames (pc : UInt16) (k d : UInt8) (fs : List Frame) : Prop :=
  FrameBoundsOk fs ∧
  if inJumpEngine pc then
    True
  else
    (fs.flatMap Frame.bytes).length ≤ callerBudget pc ∧
    (¬ InNmi k fs → (fs.flatMap Frame.bytes).length ≤ noNmiBudget pc) ∧
    (d.toNat - 2) + (fs.flatMap Frame.bytes).length ≤ 35

def DmaSafeInv (n : Nes) : Prop :=
  n.dmaPending = true → n.dmaPage ≠ 0x40

def ApuDmaLocalInv (n : Nes) : Prop :=
  (n.pc = 0x8004 → n.a = 0x10) ∧
  (n.pc = 0x8009 → n.x = 0xFF) ∧
  (n.pc = 0x80B3 → n.a = 0x02) ∧
  (n.pc ∈ ([0x803E, 0xF2E0, 0xF2FF, 0xF30A, 0xF335, 0xF732, 0xF737] : List UInt16) →
    (n.a &&& 0x10) = 0) ∧
  (n.pc ∈ ([0xF4AD, 0xF4B2, 0xF573, 0xF578] : List UInt16) →
    (n.x &&& 0x10) = 0) ∧
  (n.pc = 0xF2D3 → ((n.p &&& Flag.Z != 0) → n.a = 0)) ∧
  (n.pc = 0xF2D5 → n.a = 0) ∧
  (n.pc = 0xF3AB → n.x = 0x04) ∧
  (n.pc = 0xF3AF → n.x = 0x08) ∧
  (n.pc ∈ ([0xF38D, 0xF38E, 0xF391, 0xF393, 0xF396, 0xF399, 0xF39B] : List UInt16) →
    (n.x = 0x00 ∨ n.x = 0x04 ∨ n.x = 0x08)) ∧
  (n.pc = 0x8E5E → n.a = 0x01) ∧
  (n.pc = 0x8E61 → n.a = 0x01) ∧
  (n.pc = 0x8E62 → n.a = 0x00) ∧
  ((n.pc = 0x8E63 ∨ n.pc = 0x8E66) → n.x = 0x00) ∧
  (n.pc = 0x8E69 → n.x = 0x00) ∧
  ((0x8E6A ≤ n.pc ∧ n.pc ≤ 0x8E91) → n.x ≤ 1) ∧
  (∀ k d ct fs,
    FramesWF n n.pc k d ct fs →
    StackMatches n.ram n.s (ct ++ fs.flatMap Frame.bytes) →
    n.s.toNat + (ct ++ fs.flatMap Frame.bytes).length ≤ 0xFF →
    match fs with
    | Frame.call 0x8E69 _ _ _ :: rest =>
        n.x = 0x00 ∧ 0x8E6A ≤ n.pc ∧ n.pc ≤ 0x8E91 ∧
        ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ rest
    | _ => ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ fs)

def DispatchSafe (n : Nes) : Prop :=
  ∀ len, (n.pc, len) ∈ dispatchSites.toList → n.a.toNat < len

def iyBase (n : Nes) (pc : UInt16) : UInt16 :=
  (n.ram.get! (romByteAt (pc + 1)).toNat).toUInt16 |||
    ((n.ram.get! (romByteAt (pc + 1) + 1).toNat).toUInt16 <<< 8)

def iyTarget (n : Nes) : UInt16 :=
  iyBase n n.pc + n.y.toUInt16

def iyDummyTarget (n : Nes) : UInt16 :=
  ((n.ram.get! (romByteAt (n.pc + 1)).toNat + n.y).toUInt16) |||
    ((n.ram.get! (romByteAt (n.pc + 1) + 1).toNat).toUInt16 <<< 8)

def ReducedStepSide (n : Nes) : Prop :=
  DispatchSafe n ∧
  (n.pc ∈ highStackAbsXSites → n.x.toNat ≤ 0xA8) ∧
  ((n.pc ∈ highStackIywSites →
      isHighStackAddr (iyTarget n) = false ∧
      iyTarget n ≠ 0x4014 ∧ iyTarget n ≠ 0x4015 ∧
      isPpuCtrl (iyTarget n) = false ∧
      iyDummyTarget n ≠ 0x4015) ∧
   (n.pc ∈ nonJeIyrSites →
      iyTarget n ≠ 0x4015 ∧ iyDummyTarget n ≠ 0x4015)) ∧
  (let s1 := ((addr (staticMode n.pc)).run (fetch.run n).2).2
   let s2 := ((exec (staticMn n.pc)).run s1).2
   s2.nmiDelay = true → ∃ d0, shapeAt s2.pc = some (0, d0))

def StackClosureInv (n : Nes) : Prop :=
  StackInv n ∧
  DmaSafeInv n ∧
  ApuDmaLocalInv n ∧
  ∃ (k d : UInt8) (curTemps : List UInt8) (fs : List Frame),
    FramesWF n n.pc k d curTemps fs ∧
    StackMatches n.ram n.s (curTemps ++ fs.flatMap Frame.bytes) ∧
    n.s.toNat + (curTemps ++ fs.flatMap Frame.bytes).length ≤ 0xFF ∧
    BoundedFrames n.pc k d fs ∧
    (¬ InNmiNow k fs → NoNmiFrames n.pc fs ∧ (isPre8046Pc n.pc = true → Pre8046Frames fs ∧ NmiQuiet n)) ∧
    (if isBootPrefixPc n.pc then n.s = 0xFC
     else n.s.toNat + (curTemps ++ fs.flatMap Frame.bytes).length = 0xFF)

/-! ### Helper Lemmas: Static Certificates & Low-Level Machine Transitions -/

private theorem noNmi_of_shape {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) (hk : k ≤ 2) :
    (k = 0 → isNoNmiPc pc = true) ∧
    (isNoNmiPc pc = true →
      inJumpEngine pc = false ∧
      (∀ len, (pc, len) ∉ dispatchSites.toList) ∧
      noNmiBudget pc + (d.toNat - 2) ≤ 4 ∧
      (∀ v ∈ liveIntraSuccs pc, isNoNmiPc v = true) ∧
      (staticMn pc = .JSR →
        romWordAt (pc + 1) ≠ 0x8E04 ∧
        isNoNmiPc (romWordAt (pc + 1)) = true ∧
        isNoNmiPc (pc + 3) = true)) := by
  have hcert := noNmiCert_true
  dsimp [noNmiCert] at hcert
  simp only [Bool.and_eq_true] at hcert
  have hall := List.all_eq_true.mp hcert.2 (pc, k, d) (shapeAt_mem_shapeTable hsh)
  split at hall
  · simp only [Bool.and_eq_true] at hall
    rcases hall with ⟨hk0, hnn⟩
    refine ⟨fun hk0' => ?_, fun hnpc => ?_⟩
    · subst hk0'
      split at hk0
      · exact hk0
      · exfalso; contradiction
    · split at hnn
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hnn
        rcases hnn with ⟨⟨⟨⟨hnje, hds⟩, hbd⟩, hintra⟩, hjsr⟩
        refine ⟨Bool.eq_false_iff.mpr (fun ht => by rw [ht] at hnje; cases hnje),
          fun len hmem => by
            have h1 := List.all_eq_true.mp hds (pc, len) hmem
            simp at h1,
          hbd,
          fun v hv => List.all_eq_true.mp hintra v hv,
          fun hm => ?_⟩
        split at hjsr
        · simp only [Bool.and_eq_true, bne_iff_ne] at hjsr
          exact ⟨hjsr.1.1, hjsr.1.2, hjsr.2⟩
        · exfalso; apply ‹¬ (staticMn pc == .JSR) = true›
          rw [hm]; decide
      · exfalso; exact absurd hnpc ‹_›
  · exfalso; exact absurd hk ‹_›

private theorem budget_of_shape {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) (hk : k ≤ 2) (hnje : inJumpEngine pc = false) :
    (k = 0 → callerBudget pc = 0 ∧ d ≤ 4) ∧
    callerBudget pc < 0xFF ∧
    callerBudget pc + (d.toNat - 2) ≤ 35 ∧
    (isNoNmiPc pc = true → noNmiBudget pc < 0xFF ∧ noNmiBudget pc + (d.toNat - 2) ≤ 4) ∧
    (∀ v ∈ liveIntraSuccs pc, inJumpEngine v = false →
      callerBudget pc ≤ callerBudget v ∧
      (isNoNmiPc pc = true → noNmiBudget pc ≤ noNmiBudget v)) ∧
    (staticMn pc = .JSR → romWordAt (pc + 1) ≠ 0x8E04 →
      inJumpEngine (romWordAt (pc + 1)) = false ∧
      inJumpEngine (pc + 3) = false ∧
      shapeAt (romWordAt (pc + 1)) = some (1, 2) ∧
      callerBudget pc + d.toNat ≤ callerBudget (romWordAt (pc + 1)) ∧
      callerBudget pc ≤ callerBudget (pc + 3) ∧
      (isNoNmiPc pc = true →
        noNmiBudget pc + d.toNat ≤ noNmiBudget (romWordAt (pc + 1)) ∧
        noNmiBudget pc ≤ noNmiBudget (pc + 3))) := by
  have hcert := budgetCert_true
  dsimp [budgetCert] at hcert
  simp only [Bool.and_eq_true] at hcert
  have hall := List.all_eq_true.mp hcert.2 (pc, k, d) (shapeAt_mem_shapeTable hsh)
  split at hall
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    rcases hall with ⟨⟨⟨⟨⟨hk0, hcb⟩, hmax⟩, hnn⟩, hintra⟩, hjsr⟩
    refine ⟨fun hk' => ?_,
      hcb, hmax, fun hnpc => by
        split at hnn
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hnn; exact hnn
        · exfalso; exact absurd hnpc ‹_›,
      fun v hv hvnje => by
        have hi := List.all_eq_true.mp hintra v hv
        simp only [hvnje, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
          Bool.not_eq_true'] at hi
        exact ⟨hi.1, fun hnpc => hi.2.resolve_left (by simp [hnpc])⟩,
      fun hm hne => by
        split at hjsr
        · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hjsr
          rcases hjsr with ⟨⟨⟨⟨⟨hn1, hn2⟩, hcal⟩, hc1⟩, hc2⟩, hnnb⟩
          exact ⟨hn1, hn2, beq_iff_eq.mp hcal, hc1, hc2, fun hnpc => hnnb.resolve_left (by simp [hnpc])⟩
        · exfalso; apply ‹¬ ((staticMn pc == .JSR) = true ∧ (romWordAt (pc + 1) != 0x8E04) = true)›
          refine ⟨?_, bne_iff_ne.mpr hne⟩
          rw [hm]; decide⟩
    subst hk'
    split at hk0
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk0
      exact hk0
    · exfalso; apply ‹¬ ((0 : UInt8) == 0) = true›; decide
  · exfalso; apply ‹¬ (decide (k ≤ 2) = true ∧ (!inJumpEngine pc) = true)›
    simp [hk, hnje]

private theorem dispatchBudget_of_mem {site : UInt16} {len : Nat}
    (hmem : (site, len) ∈ dispatchSites.toList) :
    len ≤ 55 ∧ callerBudget site + 2 ≤ 26 ∧
    ∀ a < len, callerBudget site ≤ callerBudget (siteTarget site a) := by
  have hc := budgetCert_true
  dsimp [budgetCert] at hc
  simp only [Bool.and_eq_true] at hc
  have hd := List.all_eq_true.mp hc.1.2 (site, len) hmem
  dsimp only at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  exact ⟨hd.1.1, hd.1.2, fun a ha => of_decide_eq_true (List.all_eq_true.mp hd.2 a (List.mem_range.mpr ha))⟩

private theorem inJumpEngine_k1 {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) (hk : k ≤ 2) (hje : inJumpEngine pc = true) :
    k = 1 := by
  have hcert := budgetCert_true
  dsimp [budgetCert] at hcert
  simp only [Bool.and_eq_true] at hcert
  have hall := List.all_eq_true.mp hcert.2 (pc, k, d) (shapeAt_mem_shapeTable hsh)
  split at hall
  · exfalso; simp [hje] at *
  · split at hall
    · exact beq_iff_eq.mp hall
    · exfalso; simp [hk, hje] at *

private theorem official_ind_eq_jmp :
    (List.range 256).all (fun i =>
      let p := opTable[i]!
      if OfficialMn p.1 && (p.2 == .ind) then p.1 == .JMP else true) = true := by
  decide

private theorem k0_implies_inJumpEngine_false {pc : UInt16} {d : UInt8}
    (hsh : shapeAt pc = some (0, d)) : inJumpEngine pc = false := by
  cases hje : inJumpEngine pc with
  | false => rfl
  | true =>
    have hk1 := inJumpEngine_k1 hsh (by decide) hje
    cases hk1

private theorem framesLen_le_35 (n : Nes)
    {k d : UInt8} {ct : List UInt8} {fs : List Frame}
    (hwf : FramesWF n n.pc k d ct fs) (hbf : BoundedFrames n.pc k d fs) :
    (ct ++ fs.flatMap Frame.bytes).length ≤ 35 := by
  rcases hbf with ⟨hfb, hrest⟩
  by_cases hje : inJumpEngine n.pc = true
  · rcases hwf with ⟨_, _, hje_body⟩
    simp only [hje, ↓reduceIte] at hje_body
    rcases hje_body with ⟨rfl, rfl, site, len, idx, rem, rest, rfl, _, _, _, _⟩
    simp only [List.nil_append, List.flatMap_cons, List.length_append]
    rcases hfb with ⟨_, _, _, h24, _⟩
    have hrem : (Frame.disp site len idx rem).bytes.length ≤ 2 := by
      cases rem with
      | zero => simp [Frame.bytes]
      | succ rem1 =>
        cases rem1 with
        | zero => simp [Frame.bytes]
        | succ rem2 =>
          cases rem2 with
          | zero => simp [Frame.bytes]
          | succ _ => simp [Frame.bytes]
    omega
  · have hnje : inJumpEngine n.pc = false := Bool.eq_false_iff.mpr hje
    rcases hwf with ⟨_, _, hwf_tail⟩
    simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hwf_tail hrest
    have hct_len : ct.length = d.toNat - 2 := by
      cases fs with
      | nil =>
        dsimp [FramesTailWF] at hwf_tail
        split at hwf_tail
        · omega
        · cases hwf_tail
      | cons f rest =>
        cases f <;> simp only [FramesTailWF] at hwf_tail <;> split at hwf_tail <;> first | omega | cases hwf_tail
    rw [List.length_append, hct_len]
    exact hrest.2.2

theorem stackClosureInv_sp_ge_dc (n : Nes) (h : StackClosureInv n) :
    0xDC ≤ n.s.toNat := by
  rcases h with ⟨_, _, _, k, d, ct, fs, hwf, _, _, hbf, _, hsp⟩
  by_cases hb : isBootPrefixPc n.pc = true
  · simp only [hb, ↓reduceIte] at hsp
    rw [hsp]; decide
  · have hbf' : isBootPrefixPc n.pc = false := Bool.eq_false_iff.mpr hb
    simp only [hbf', Bool.false_eq_true, ↓reduceIte] at hsp
    have hlen := framesLen_le_35 n hwf hbf
    omega

/-! ### Fault-Freedom & DMA Preservation Lemmas -/

private theorem writeCpu_frozen_safe (n : Nes) (a : UInt16) (v : UInt8)
    (hsafe : a ≠ 0x4015 ∨ (v &&& 0x10 != 0) = false) :
    (writeCpu n a v).frozen = n.frozen := by
  unfold writeCpu
  split
  · rfl
  · split
    · exact Ppu_regWrite_frozen ..
    · split
      · split <;> rfl
      · split
        · rfl
        · split
          · rename_i heq
            have ha : a = 0x4015 := beq_iff_eq.mp heq
            rcases hsafe with hne | hv
            · exact absurd ha hne
            · simp [hv]
          · split <;> rfl

private theorem ite_dmaPage {p : Prop} [Decidable p] (a b : Nes) :
    (if p then a else b).dmaPage = (if p then a.dmaPage else b.dmaPage) := by split <;> rfl
private theorem vwrite_dmaPage (n : Nes) (a : UInt16) (v : UInt8) :
    (Ppu.vwrite n a v).dmaPage = n.dmaPage := by simp [Ppu.vwrite, ite_dmaPage]
private theorem incX_dmaPage (n : Nes) : (Ppu.incX n).dmaPage = n.dmaPage := by simp [Ppu.incX, ite_dmaPage]
private theorem incY_dmaPage (n : Nes) : (Ppu.incY n).dmaPage = n.dmaPage := by simp [Ppu.incY, ite_dmaPage]
private theorem resetX_dmaPage (n : Nes) : (Ppu.resetX n).dmaPage = n.dmaPage := by simp [Ppu.resetX, ite_dmaPage]
private theorem resetY_dmaPage (n : Nes) : (Ppu.resetY n).dmaPage = n.dmaPage := by simp [Ppu.resetY, ite_dmaPage]
private theorem loadBg_dmaPage (n : Nes) : (Ppu.loadBg n).dmaPage = n.dmaPage := by
  simp [Ppu.loadBg, incX_dmaPage, ite_dmaPage]
private theorem resetFg_dmaPage (n : Nes) : (Ppu.resetFg n).dmaPage = n.dmaPage := rfl
private theorem clearFg_dmaPage (n : Nes) : (Ppu.clearFg n).dmaPage = n.dmaPage := by simp [Ppu.clearFg, ite_dmaPage]
private theorem evalFg_dmaPage (n : Nes) : (Ppu.evalFg n).dmaPage = n.dmaPage := by simp [Ppu.evalFg, ite_dmaPage]
private theorem updFgOne_dmaPage (n : Nes) (i : Nat) :
    (Ppu.updFgOne n i).dmaPage = n.dmaPage := by simp [Ppu.updFgOne, ite_dmaPage]
private theorem updFg_dmaPage (n : Nes) : (Ppu.updFg n).dmaPage = n.dmaPage := by
  have fold (l : List Nat) (s : Nes) : (l.foldl Ppu.updFgOne s).dmaPage = s.dmaPage := by
    induction l generalizing s with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons, ih, updFgOne_dmaPage]
  simp [Ppu.updFg, fold, ite_dmaPage]
private theorem loadFg_dmaPage (n : Nes) : (Ppu.loadFg n).dmaPage = n.dmaPage := by simp [Ppu.loadFg, ite_dmaPage]
private theorem blend_dmaPage (n : Nes) : (Ppu.blend n).dmaPage = n.dmaPage := by simp [Ppu.blend, ite_dmaPage]
private theorem decayStep_dmaPage (n : Nes) : (Ppu.decayStep n).dmaPage = n.dmaPage := by simp [Ppu.decayStep, ite_dmaPage]
private theorem tickCommon_dmaPage (n : Nes) : (Ppu.tickCommon n).dmaPage = n.dmaPage := by simp [Ppu.tickCommon, ite_dmaPage]
private theorem dotVisible_dmaPage (n : Nes) : (Ppu.dotVisible n).dmaPage = n.dmaPage := by
  simp [Ppu.dotVisible, ite_dmaPage, loadBg_dmaPage, incY_dmaPage, resetX_dmaPage,
    updFg_dmaPage, clearFg_dmaPage, evalFg_dmaPage, loadFg_dmaPage, blend_dmaPage]

private theorem Ppu_tick_dmaPage (n : Nes) : (Ppu.tick n).dmaPage = n.dmaPage := by
  simp [Ppu.tick, Ppu.tickWrap, Ppu.tickNoWrap, Ppu.dotPrerender,
    tickCommon_dmaPage, resetFg_dmaPage, decayStep_dmaPage, dotVisible_dmaPage,
    loadBg_dmaPage, incY_dmaPage, resetX_dmaPage, resetY_dmaPage,
    updFg_dmaPage, loadFg_dmaPage, ite_dmaPage]

private theorem Ppu_regWrite_dmaPage (n : Nes) (r : UInt16) (v : UInt8) :
    (Ppu.regWrite n r v).dmaPage = n.dmaPage := by
  unfold Ppu.regWrite; split <;> simp [ite_dmaPage, vwrite_dmaPage, incX_dmaPage, incY_dmaPage]

private theorem writeCpu_dmaPage_of_ne (n : Nes) (a : UInt16) (v : UInt8) (hne : a ≠ 0x4014) :
    (writeCpu n a v).dmaPage = n.dmaPage := by
  unfold writeCpu
  split
  · rfl
  · split
    · exact Ppu_regWrite_dmaPage ..
    · split
      · split <;> rfl
      · split
        · rename_i heq; exact absurd (beq_iff_eq.mp heq) hne
        · split
          · split <;> rfl
          · split <;> rfl

private theorem writeCpu_dmaSafe (n : Nes) (a : UInt16) (v : UInt8)
    (hd : DmaSafeInv n) (h4014 : a = 0x4014 → v ≠ 0x40) :
    DmaSafeInv (writeCpu n a v) := by
  intro hpend
  by_cases ha : a = 0x4014
  · subst ha
    have hpage : (writeCpu n 0x4014 v).dmaPage = v := by simp [writeCpu]
    rw [hpage]
    exact h4014 rfl
  · rw [writeCpu_dmaPage_of_ne n a v ha]
    rw [writeCpu_dmaPending_ne n a v ha] at hpend
    exact hd hpend

private theorem rawRead_frozen_ne (n : Nes) (a : UInt16) (ha : a ≠ 0x4015) :
    (rawRead n a).1.frozen = n.frozen := by
  dsimp [rawRead, ppu3pre, poll, apuTick]
  rw [Ppu_tick_frozen, readCpu_frozen_ne _ a ha, Ppu_tick_frozen, Ppu_tick_frozen]

private theorem rawRead_dmaPending (n : Nes) (a : UInt16) :
    (rawRead n a).1.dmaPending = n.dmaPending := by
  dsimp [rawRead, ppu3pre, poll, apuTick]
  rw [Ppu_tick_dmaPending, readCpu_dmaPending, Ppu_tick_dmaPending, Ppu_tick_dmaPending]

private theorem rawWrite_frozen_safe (n : Nes) (a : UInt16) (v : UInt8)
    (hsafe : a ≠ 0x4015 ∨ (v &&& 0x10 != 0) = false) :
    (rawWrite n a v).frozen = n.frozen := by
  dsimp [rawWrite, ppu3pre, poll, apuTick]
  rw [Ppu_tick_frozen, writeCpu_frozen_safe _ a v hsafe, Ppu_tick_frozen, Ppu_tick_frozen]

private theorem rawWrite_dmaPending_ne (n : Nes) (a : UInt16) (v : UInt8) (hne : a ≠ 0x4014) :
    (rawWrite n a v).dmaPending = n.dmaPending := by
  dsimp [rawWrite, ppu3pre, poll, apuTick]
  rw [Ppu_tick_dmaPending, writeCpu_dmaPending_ne _ a v hne, Ppu_tick_dmaPending, Ppu_tick_dmaPending]

private theorem rawWrite_dmaSafe (n : Nes) (a : UInt16) (v : UInt8)
    (hd : DmaSafeInv n) (h4014 : a = 0x4014 → v ≠ 0x40) :
    DmaSafeInv (rawWrite n a v) := by
  intro hpend
  dsimp [rawWrite, ppu3pre, poll, apuTick] at hpend ⊢
  rw [Ppu_tick_dmaPending] at hpend
  rw [Ppu_tick_dmaPage]
  exact writeCpu_dmaSafe _ a v (by
    intro hp
    rw [Ppu_tick_dmaPending, Ppu_tick_dmaPending] at hp
    rw [Ppu_tick_dmaPage, Ppu_tick_dmaPage]
    exact hd hp) h4014 hpend

private theorem rawDummy_frozen (n : Nes) : (rawDummy n).frozen = n.frozen := by
  dsimp [rawDummy, ppu3pre, poll, apuTick]
  rw [Ppu_tick_frozen, Ppu_tick_frozen, Ppu_tick_frozen]

private theorem rawDummy_dmaPending (n : Nes) : (rawDummy n).dmaPending = n.dmaPending := by
  dsimp [rawDummy, ppu3pre, poll, apuTick]
  rw [Ppu_tick_dmaPending, Ppu_tick_dmaPending, Ppu_tick_dmaPending]

private theorem rawDummy_dmaPage (n : Nes) : (rawDummy n).dmaPage = n.dmaPage := by
  dsimp [rawDummy, ppu3pre, poll, apuTick]
  rw [Ppu_tick_dmaPage, Ppu_tick_dmaPage, Ppu_tick_dmaPage]

private theorem dmaPage_add_ne_4015 (page : UInt8) (hp : page ≠ 0x40) (i : Nat) (hi : i < 256) :
    (page.toUInt16 <<< 8) + i.toUInt16 ≠ 0x4015 := by
  intro h
  have h1 : ((page.toUInt16 <<< 8) + i.toUInt16).toNat = 0x4015 := congrArg UInt16.toNat h
  have hpv := page.toNat_lt
  have hsh : (page.toUInt16 <<< 8).toNat = page.toNat * 256 := by
    rw [UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, Nat.shiftLeft_eq]
    have h8 : (8 : UInt16).toNat % 16 = 8 := rfl
    rw [h8]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt16.toNat_add, hsh] at h1
  have hi2 : i.toUInt16.toNat = i := by
    change i % 65536 = i; omega
  rw [hi2] at h1
  have heq : page.toNat = 0x40 := by omega
  exact hp (UInt8.toNat.inj heq)

private theorem dmaLoop_pres (base : UInt16)
    (hne : ∀ i : Nat, i < 256 → base + i.toUInt16 ≠ 0x4015) :
    ∀ i fuel (n : Nes), i + fuel ≤ 256 →
      (dmaLoop base i fuel n).frozen = n.frozen ∧
      (dmaLoop base i fuel n).dmaPending = n.dmaPending
  | _, 0, _, _ => ⟨rfl, rfl⟩
  | i, fuel + 1, n, hb => by
    dsimp [dmaLoop]
    have ih := dmaLoop_pres base hne (i + 1) fuel
      (rawWrite (rawRead n (base + i.toUInt16)).1 0x2004 (rawRead n (base + i.toUInt16)).2)
      (by omega)
    have h2004 : (0x2004 : UInt16) ≠ 0x4015 := by decide
    have h2004_14 : (0x2004 : UInt16) ≠ 0x4014 := by decide
    have hfz := rawWrite_frozen_safe (rawRead n (base + i.toUInt16)).1 0x2004
      (rawRead n (base + i.toUInt16)).2 (Or.inl h2004)
    have hdp := rawWrite_dmaPending_ne (rawRead n (base + i.toUInt16)).1 0x2004
      (rawRead n (base + i.toUInt16)).2 h2004_14
    rw [ih.1, ih.2, hfz, hdp, rawRead_frozen_ne n _ (hne i (by omega)), rawRead_dmaPending]
    exact ⟨rfl, rfl⟩

private theorem dma_pres_safe (n : Nes) (hp : n.dmaPage ≠ 0x40) :
    (dma n).frozen = n.frozen ∧ (dma n).dmaPending = false := by
  dsimp [dma]
  let n1 := if !({ n with dmaPending := false }).apuLatch then rawDummy { n with dmaPending := false } else { n with dmaPending := false }
  let n2 := rawDummy n1
  have hn2_dp : n2.dmaPage = n.dmaPage := by
    dsimp [n2, n1]
    rw [rawDummy_dmaPage]
    split <;> simp [rawDummy_dmaPage]
  have hp' : ∀ i : Nat, i < 256 → (n2.dmaPage.toUInt16 <<< 8) + i.toUInt16 ≠ 0x4015 := by
    rw [hn2_dp]; exact dmaPage_add_ne_4015 n.dmaPage hp
  have hdl := dmaLoop_pres (n2.dmaPage.toUInt16 <<< 8) hp' 0 256 n2 (by omega)
  have h1 : n1.frozen = n.frozen := by dsimp [n1]; split <;> simp [rawDummy_frozen]
  have h2 : n1.dmaPending = false := by dsimp [n1]; split <;> simp [rawDummy_dmaPending]
  change (dmaLoop (n2.dmaPage.toUInt16 <<< 8) 0 256 n2).frozen = n.frozen ∧
      (dmaLoop (n2.dmaPage.toUInt16 <<< 8) 0 256 n2).dmaPending = false
  rw [hdl.1, hdl.2]
  dsimp [n2]
  rw [rawDummy_frozen, rawDummy_dmaPending, h1, h2]
  exact ⟨rfl, rfl⟩

private theorem busRead_safe (n : Nes) (hd : DmaSafeInv n) (a : UInt16) (ha : a ≠ 0x4015) :
    (busRead n a).1.frozen = n.frozen ∧ (busRead n a).1.dmaPending = false := by
  unfold busRead
  split
  · rename_i hpend
    have hdma := dma_pres_safe n (hd hpend)
    rw [rawRead_frozen_ne _ a ha, rawRead_dmaPending]
    exact hdma
  · rename_i hnp
    have hnp' : n.dmaPending = false := Bool.eq_false_iff.mpr hnp
    rw [rawRead_frozen_ne n a ha, rawRead_dmaPending, hnp']
    exact ⟨rfl, rfl⟩

private theorem fetch_safe (n : Nes) (hd : DmaSafeInv n) (hpc : n.pc ≥ 0x8000) :
    (fetch.run n).2.frozen = n.frozen ∧ (fetch.run n).2.dmaPending = false := by
  have hne : n.pc ≠ 0x4015 := by
    intro h; rw [h] at hpc; cases (by decide : ¬ (0x4015 : UInt16) ≥ 0x8000) hpc
  simpa [fetch, StateT.run_bind, StateT.run_modifyGet, rd] using
    busRead_safe { n with pc := n.pc + 1 } hd n.pc hne

private theorem u16_lo_hi_toNat' (lo hi : UInt8) :
    (lo.toUInt16 ||| (hi.toUInt16 <<< 8)).toNat = lo.toNat + hi.toNat * 256 := by
  have hlo := lo.toNat_lt
  have hsh : (hi.toUInt16 <<< 8).toNat = hi.toNat * 256 := by
    rw [UInt16.toNat_shiftLeft]
    change (hi.toNat <<< (8 % 16)) % 65536 = hi.toNat * 256
    rw [Nat.shiftLeft_eq]
    have hp : 2 ^ (8 % 16) = 256 := by decide
    rw [hp]
    have hhi := hi.toNat_lt
    omega
  rw [UInt16.toNat_or, hsh]
  change lo.toNat ||| hi.toNat * 256 = lo.toNat + hi.toNat * 256
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hmul : lo.toNat + hi.toNat * 256 = 2 ^ 8 * hi.toNat + lo.toNat := by omega
  rw [hmul, Nat.testBit_two_pow_mul_add _ _ _]
  · by_cases hi8 : i < 8
    · simp only [hi8, ↓reduceIte]
      have ht0 : (hi.toNat * 256).testBit i = false := by
        have h0 : 2 ^ 8 * hi.toNat + 0 = hi.toNat * 256 := by omega
        rw [← h0, Nat.testBit_two_pow_mul_add _ _ _]
        · simp [hi8]
        · decide
      rw [ht0, Bool.or_false]
    · simp only [hi8, ↓reduceIte]
      have ht0 : lo.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      have ht1 : (hi.toNat * 256).testBit i = hi.toNat.testBit (i - 8) := by
        have h0 : 2 ^ 8 * hi.toNat + 0 = hi.toNat * 256 := by omega
        rw [← h0, Nat.testBit_two_pow_mul_add _ _ _]
        · simp [hi8]
        · decide
      rw [ht0, ht1, Bool.false_or]
  · exact hlo

private theorem mIy_ta_dummy_eq (lo hi y : UInt8) :
    let tr : UInt16 := lo.toUInt16 + y.toUInt16
    ((tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)) =
      ((lo + y).toUInt16 ||| (hi.toUInt16 <<< 8)) := by
  dsimp only
  have hlo := lo.toNat_lt; have hy := y.toNat_lt
  have htr : (lo.toUInt16 + y.toUInt16).toNat = lo.toNat + y.toNat := by
    rw [UInt16.toNat_add]; change (lo.toNat + y.toNat) % 65536 = _; omega
  have hlow : ((lo.toUInt16 + y.toUInt16) &&& 0xFF) = (lo + y).toUInt16 := by
    apply UInt16.toNat.inj
    rw [UInt16.toNat_and, htr]
    change (lo.toNat + y.toNat) &&& 255 = (lo.toNat + y.toNat) % 256
    rw [Nat.and_two_pow_sub_one_eq_mod _ 8]
  rw [hlow]

private theorem mAbsIdx_ta_math' (lo hi idx : UInt8) :
    (let tr : UInt16 := lo.toUInt16 + idx.toUInt16
     let ta : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
     if tr &&& (0xFF00 : UInt16) != 0 then ta + 0x100 else ta) =
    (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + idx.toUInt16 := by
  dsimp only
  have hlo := lo.toNat_lt; have hhi := hi.toNat_lt; have hidx := idx.toNat_lt
  have htr : (lo.toUInt16 + idx.toUInt16).toNat = lo.toNat + idx.toNat := by
    rw [UInt16.toNat_add]; change (lo.toNat + idx.toNat) % 65536 = _; omega
  have hlow : ((lo.toUInt16 + idx.toUInt16) &&& 0xFF) = (lo + idx).toUInt16 := by
    apply UInt16.toNat.inj
    rw [UInt16.toNat_and, htr]
    change (lo.toNat + idx.toNat) &&& 255 = (lo.toNat + idx.toNat) % 256
    rw [Nat.and_two_pow_sub_one_eq_mod _ 8]
  rw [hlow]
  have hta_nat : ((lo + idx).toUInt16 ||| (hi.toUInt16 <<< 8)).toNat =
      (lo.toNat + idx.toNat) % 256 + hi.toNat * 256 := by
    rw [u16_lo_hi_toNat']; rfl
  have hrhs_nat : ((lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + idx.toUInt16).toNat =
      (lo.toNat + hi.toNat * 256 + idx.toNat) % 65536 := by
    rw [UInt16.toNat_add, u16_lo_hi_toNat']; rfl
  by_cases hc : lo.toNat + idx.toNat < 256
  · have hhi0 : ((lo.toUInt16 + idx.toUInt16) &&& (0xFF00 : UInt16)) = 0 := by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi'
      simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]
      by_cases h8 : i < 8
      · have hm : ((0xFF00 : UInt16).toBitVec).getLsbD i = false := by
          rw [BitVec.getLsbD]; change (65280 : Nat).testBit i = false
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hm]; simp
      · have hzero : (lo.toUInt16 + idx.toUInt16).toBitVec.getLsbD i = false := by
          rw [BitVec.getLsbD, UInt16.toNat_toBitVec, htr]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show lo.toNat + idx.toNat < 2 ^ 8 by omega)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ i by omega)))
        rw [hzero]; simp
    simp only [hhi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    apply UInt16.toNat.inj; rw [hta_nat, hrhs_nat]; omega
  · have hhi1 : ((lo.toUInt16 + idx.toUInt16) &&& (0xFF00 : UInt16) != 0) = true := by
      have hne : ((lo.toUInt16 + idx.toUInt16) &&& (0xFF00 : UInt16)) ≠ 0 := by
        intro h0
        have hb := congrArg (fun x : UInt16 => x.toBitVec.getLsbD 8) h0
        simp only [UInt16.toBitVec_and, BitVec.getLsbD_and] at hb
        have h1 : (0xFF00 : UInt16).toBitVec.getLsbD 8 = true := by decide
        have h2 : (lo.toUInt16 + idx.toUInt16).toBitVec.getLsbD 8 = true := by
          rw [BitVec.getLsbD, UInt16.toNat_toBitVec, htr]
          have : (lo.toNat + idx.toNat) / 256 = 1 := by omega
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, this]
        rw [h1, h2] at hb; cases hb
      exact bne_iff_ne.mpr hne
    simp only [hhi1, ↓reduceIte]
    apply UInt16.toNat.inj; rw [UInt16.toNat_add, hta_nat, hrhs_nat]
    change ((lo.toNat + idx.toNat) % 256 + hi.toNat * 256 + 256) % 65536 = _
    omega

private def nodeStaticBasicCert : Bool :=
  shapeTable.toList.all fun e =>
    let pc := e.1; let k := e.2.1; let d := e.2.2
    if k ≤ 2 then
      let mn := staticMn pc; let md := staticMode pc
      0x8000 ≤ pc &&
      pc.toNat + (modeLength md).toNat < 0x10000 &&
      d ≤ 4 && (2 ≤ d || inJumpEngine pc) &&
      OfficialMn mn &&
      mn != .BRK && mn != .JAM && mn != .TSX &&
      (mn != .TXS || pc == 0x8009) &&
      (!(mn == .JMP && md == .ind) || pc == 0x8E16)
    else true

private theorem nodeStaticBasicCert_true : nodeStaticBasicCert = true := by native_decide

private theorem nodeStaticOk_of_shape {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) (hk : k ≤ 2) :
    0x8000 ≤ pc ∧
    pc.toNat + (modeLength (staticMode pc)).toNat < 0x10000 ∧
    d ≤ 4 ∧ (2 ≤ d ∨ inJumpEngine pc = true) ∧
    OfficialMn (staticMn pc) = true ∧
    staticMn pc ≠ .BRK ∧ staticMn pc ≠ .JAM ∧ staticMn pc ≠ .TSX ∧
    (staticMn pc = .TXS → pc = 0x8009) ∧
    (staticMn pc = .JMP ∧ staticMode pc = .ind → pc = 0x8E16) := by
  have hc := nodeStaticBasicCert_true
  dsimp [nodeStaticBasicCert] at hc
  have hok := List.all_eq_true.mp hc (pc, k, d) (shapeAt_mem_shapeTable hsh)
  split at hok
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; rw [h] at h6; exact absurd (by decide : (Mn.BRK != .BRK) = false) (by simp [h6])
    · intro h; rw [h] at h7; exact absurd (by decide : (Mn.JAM != .JAM) = false) (by simp [h7])
    · intro h; rw [h] at h8; exact absurd (by decide : (Mn.TSX != .TSX) = false) (by simp [h8])
    · intro h
      rcases h9 with hf | heq
      · rw [h] at hf; exact absurd (by decide : (Mn.TXS != .TXS) = false) (by simp [hf])
      · exact heq
    · rintro ⟨hm, hmd⟩
      rcases h10 with hf | heq
      · rw [hm, hmd] at hf; exact absurd (by decide : (!(Mn.JMP == .JMP && Mode.ind == .ind)) = false) (by simp [hf])
      · exact heq
  · exfalso; exact absurd hk ‹_›

private theorem nonIrq_shape_mem_nonIrqShapePcs {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) (hk : k ≤ 2) :
    pc ∈ nonIrqShapePcs :=
  List.mem_filterMap.mpr ⟨(pc, k, d), shapeAt_mem_shapeTable hsh, by simp [hk]⟩

private theorem u16_pc_succ_rom {pc : UInt16} (hpc : 0x8000 ≤ pc) (hlt : pc.toNat + 2 ≤ 0x10000) :
    0x8000 ≤ pc + 1 := by
  rw [UInt16.le_iff_toNat_le, UInt16.toNat_add]
  have h := UInt16.le_iff_toNat_le.mp hpc
  have hm : (pc.toNat + 1) % 65536 = pc.toNat + 1 := Nat.mod_eq_of_lt (by omega)
  change 32768 ≤ (pc.toNat + 1) % 65536
  rw [hm]; exact Nat.le_trans h (Nat.le_succ _)

private theorem u16_pc_succ2_rom {pc : UInt16} (hpc : 0x8000 ≤ pc) (hlt : pc.toNat + 3 ≤ 0x10000) :
    0x8000 ≤ pc + 1 + 1 := by
  rw [UInt16.le_iff_toNat_le, UInt16.toNat_add, UInt16.toNat_add]
  have h := UInt16.le_iff_toNat_le.mp hpc
  have hm1 : (pc.toNat + 1) % 65536 = pc.toNat + 1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : ((pc.toNat + 1) % 65536 + 1) % 65536 = pc.toNat + 2 := by
    rw [hm1]; exact Nat.mod_eq_of_lt (by omega)
  change 32768 ≤ ((pc.toNat + 1) % 65536 + 1) % 65536
  rw [hm2]; exact Nat.le_trans h (by omega)

private theorem u16_lt_2000_ne_4015 (a : UInt16) (ha : a.toNat < 0x2000) : a ≠ 0x4015 := by
  intro h; rw [h] at ha; exact absurd ha (by decide)

private theorem u8_toUInt16_ne_4015 (x : UInt8) : x.toUInt16 ≠ 0x4015 :=
  u16_lt_2000_ne_4015 x.toUInt16 (by rw [UInt8.toNat_toUInt16]; exact Nat.lt_trans x.toNat_lt (by decide))

private theorem u8_toUInt16_ne_4014 (x : UInt8) : x.toUInt16 ≠ 0x4014 := by
  intro h; have h1 := congrArg UInt16.toNat h; rw [UInt8.toNat_toUInt16] at h1
  have hlt := x.toNat_lt; change x.toNat = 16404 at h1; omega

private theorem rdM_safe (s : Nes) (hfz : s.frozen = false) (hdp : s.dmaPending = false)
    (a : UInt16) (ha : a ≠ 0x4015) :
    ((rdM a).run s).2.frozen = false ∧ ((rdM a).run s).2.dmaPending = false := by
  dsimp [rdM, rd, setRm]
  have hbr := busRead_safe s (fun hp => by rw [hp] at hdp; cases hdp) a ha
  exact ⟨hbr.1.trans hfz, hbr.2⟩

private theorem mAbw_safe (s : Nes) (_hprg : s.prg = smbPrg) (hfz : s.frozen = false)
    (hdp : s.dmaPending = false) (hpc0 : 0x8000 ≤ s.pc) (hpc1 : 0x8000 ≤ s.pc + 1) :
    (mAbw.run s).2.frozen = false ∧ (mAbw.run s).2.dmaPending = false := by
  have hd0 : DmaSafeInv s := fun hp => by rw [hp] at hdp; cases hdp
  have hf1 := fetch_safe s hd0 hpc0
  have hd1 : DmaSafeInv (fetch.run s).2 := fun hp => by rw [hp] at hf1; cases hf1.2
  have hf2 := fetch_safe (fetch.run s).2 hd1 (by rw [fetch_run_pc]; exact hpc1)
  dsimp [mAbw, setTa]
  exact ⟨hf2.1.trans (hf1.1.trans hfz), hf2.2⟩

private theorem setRm_frozen (s : Nes) (v : UInt8) : ((setRm v).run s).2.frozen = s.frozen := rfl
private theorem setRm_dmaPending (s : Nes) (v : UInt8) : ((setRm v).run s).2.dmaPending = s.dmaPending := rfl
private theorem setTa_frozen (s : Nes) (a : UInt16) : ((setTa a).run s).2.frozen = s.frozen := rfl
private theorem setTa_dmaPending (s : Nes) (a : UInt16) : ((setTa a).run s).2.dmaPending = s.dmaPending := rfl

private theorem mAbsIdx_safe (s : Nes) (i : UInt8) (fix : Bool)
    (hprg : s.prg = smbPrg) (hfz : s.frozen = false) (hdp : s.dmaPending = false)
    (hpc0 : 0x8000 ≤ s.pc) (hpc1 : 0x8000 ≤ s.pc + 1)
    (hdum : ((romByteAt s.pc).toUInt16 + i.toUInt16 &&& (0xFF : UInt16)) ||| (romByteAt (s.pc + 1)).toUInt16 <<< 8 ≠ 0x4015)
    (hfin : (fix = true ∧ (((romByteAt s.pc).toUInt16 + i.toUInt16 &&& (0xFF00 : UInt16)) != 0) = true) →
      ((romByteAt s.pc).toUInt16 ||| (romByteAt (s.pc + 1)).toUInt16 <<< 8) + i.toUInt16 ≠ 0x4015) :
    ((mAbsIdx i fix).run s).2.frozen = false ∧ ((mAbsIdx i fix).run s).2.dmaPending = false := by
  have hd0 : DmaSafeInv s := fun hp => by rw [hp] at hdp; cases hdp
  have h1 := fetch_safe s hd0 hpc0
  have hd1 : DmaSafeInv (fetch.run s).2 := fun hp => by rw [hp] at h1; cases h1.2
  have h2 := fetch_safe (fetch.run s).2 hd1 (by rw [fetch_run_pc]; exact hpc1)
  have hlo : (fetch.run s).1 = romByteAt s.pc := fetch_eq_romByteAt s hpc0 hprg
  have hhi : (fetch.run (fetch.run s).2).1 = romByteAt (s.pc + 1) := by
    rw [fetch_eq_romByteAt _ (by rw [fetch_run_pc]; exact hpc1) (by rw [fetch_run_prg, hprg]), fetch_run_pc]
  dsimp only [mAbsIdx]
  rw [StateT.run_bind, bindId]
  rw [hlo]
  rw [StateT.run_bind, bindId]
  rw [hhi]
  rw [StateT.run_bind, bindId]
  have h3 := rdM_safe (fetch.run (fetch.run s).2).2 (h2.1.trans (h1.1.trans hfz)) h2.2
    (((romByteAt s.pc).toUInt16 + i.toUInt16 &&& (0xFF : UInt16)) ||| (romByteAt (s.pc + 1)).toUInt16 <<< 8) hdum
  split
  · rename_i hcross
    cases fix
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure, bindId, pureId,
        setTa_frozen, setTa_dmaPending]
      exact h3
    · simp only [↓reduceIte]
      rw [StateT.run_bind, bindId]
      have hfin_ne : (((romByteAt s.pc).toUInt16 + i.toUInt16 &&& (0xFF : UInt16)) |||
            (romByteAt (s.pc + 1)).toUInt16 <<< 8) + 0x100 ≠ 0x4015 := by
        have hm := mAbsIdx_ta_math' (romByteAt s.pc) (romByteAt (s.pc + 1)) i
        simp only [hcross, ↓reduceIte] at hm
        rw [hm]
        exact hfin ⟨rfl, hcross⟩
      apply rdM_safe
      · rw [setTa_frozen]; exact h3.1
      · rw [setTa_dmaPending]; exact h3.2
      · exact hfin_ne
  · rw [setTa_frozen, setTa_dmaPending]
    exact h3

private theorem hi_ne_40_or_lo_hi_ne_4015 (a hi : UInt8) (hhi : hi ≠ 0x40) :
    (a.toUInt16 ||| (hi.toUInt16 <<< 8)) ≠ 0x4015 := by
  intro heq
  have hn := congrArg UInt16.toNat heq
  rw [u16_lo_hi_toNat'] at hn
  have ha := a.toNat_lt
  have h4015 : (0x4015 : UInt16).toNat = 16405 := rfl
  have h64 : (0x40 : UInt8).toNat = 64 := rfl
  rw [h4015] at hn
  exact hhi (UInt8.toNat.inj (by rw [h64]; omega))

private theorem u16_lo_hi_self' (w : UInt16) :
    w.toUInt8.toUInt16 ||| ((w >>> 8).toUInt8.toUInt16 <<< 8) = w := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt16, UInt16.toBitVec_toUInt8, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · simp [h8, hi]
  · have hsub : i - 8 < 8 := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp [h8, hi, show i - 8 < 16 by omega, hsub, hadd]

private theorem apu_ax_safe_of_shape {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) (hk : k ≤ 2)
    (hmd : staticMode pc = .axr ∨ staticMode pc = .axw ∨ staticMode pc = .axm ∨
      staticMode pc = .ayr ∨ staticMode pc = .ayw ∨ staticMode pc = .aym) (i : UInt8) :
    let lo := romByteAt (pc + 1)
    let hi := romByteAt (pc + 1 + 1)
    let w := lo.toUInt16 ||| (hi.toUInt16 <<< 8)
    let tr := lo.toUInt16 + i.toUInt16
    let dummy := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
    let final := w + i.toUInt16
    dummy = 0x4015 ∨ final = 0x4015 →
      (pc = 0x8E6D ∧ i = 0xFF) ∨ (pc = 0xF393 ∧ i = 0x13) ∨ (pc = 0xF39B ∧ i = 0x12) := by
  have hc := apuDmaCert_true
  dsimp [apuDmaCert] at hc
  simp only [Bool.and_eq_true] at hc
  have hall := List.all_eq_true.mp hc.2 (pc, k, d) (shapeAt_mem_shapeTable hsh)
  split at hall
  · have hi_m : (List.range 256).all (fun j =>
        let lo := romByteAt (pc + 1)
        let hi := romByteAt (pc + 1 + 1)
        let w := lo.toUInt16 ||| (hi.toUInt16 <<< 8)
        let tr := lo.toUInt16 + j.toUInt16
        let dummy := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
        let final := w + j.toUInt16
        if dummy == 0x4015 || final == 0x4015 then
          (pc == 0x8E6D && j == 0xFF) || (pc == 0xF393 && j == 0x13) || (pc == 0xF39B && j == 0x12)
        else true) = true := by
      rcases hmd with h | h | h | h | h | h <;> simp only [h] at hall <;> exact hall
    have hj := List.all_eq_true.mp hi_m i.toNat (List.mem_range.mpr i.toNat_lt)
    dsimp only
    rw [u8_toNat_toUInt16_eq'] at hj
    intro hhit
    have hcond : (((romByteAt (pc + 1)).toUInt16 + i.toUInt16 &&& (0xFF : UInt16)) |||
        (romByteAt (pc + 1 + 1)).toUInt16 <<< 8 == 0x4015 ||
        ((romByteAt (pc + 1)).toUInt16 ||| (romByteAt (pc + 1 + 1)).toUInt16 <<< 8) + i.toUInt16 == 0x4015) = true := by
      rcases hhit with h' | h' <;> simp [h']
    simp only [hcond, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hj
    rcases hj with (⟨hpc, hval⟩ | ⟨hpc, hval⟩) | ⟨hpc, hval⟩
    · exact Or.inl ⟨hpc, UInt8.toNat.inj hval⟩
    · exact Or.inr (Or.inl ⟨hpc, UInt8.toNat.inj hval⟩)
    · exact Or.inr (Or.inr ⟨hpc, UInt8.toNat.inj hval⟩)
  · exfalso; exact absurd hk ‹_›

private theorem mode_zpr_group {m : Mode}
    (h : (m == .zpr || m == .zxr || m == .abr || m == .axm) = true) :
    m = .zpr ∨ m = .zxr ∨ m = .abr ∨ m = .axm := by
  cases m <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))
    | cases h

private theorem iyr_census_props :
    romByteAt 0x8E0E = 0x04 ∧ romByteAt 0x8E13 = 0x04 ∧
    (nonIrqShapePcs.filter fun pc => staticMode pc == .iyr && pc != 0x8E0D && pc != 0x8E12) = nonJeIyrSites ∧
    (nonIrqShapePcs.filter fun pc => staticMode pc == .ixr || staticMode pc == .ixw || staticMode pc == .iym) = [] ∧
    (∀ i : Nat, i < 256 →
      let p := opTable[i]!
      (OfficialMn p.1 = true → p.2 = .abr → readsMemMn p.1 = true) ∧
      (OfficialMn p.1 = true → p.2 = .iyw → writesMemMn p.1 = true) ∧
      (OfficialMn p.1 = true → writesMemMn p.1 = true → p.1 ≠ .STA → p.1 ≠ .STX → p.1 ≠ .STY →
        readsMemMn p.1 = true ∧ (p.2 = .zpr ∨ p.2 = .zxr ∨ p.2 = .abr ∨ p.2 = .axm))) ∧
    (∀ site len, (site, len) ∈ dispatchSites.toList →
      ∀ a, a < len →
        (site + 2) + (2 * a).toUInt16 ≥ 0x8000 ∧
        (site + 2) + (2 * a + 1).toUInt16 ≥ 0x8000 ∧
        ((site + 2) >>> 8).toUInt8 ≠ 0x40 ∧
        (site + 2).toNat + 2 * a + 1 < 0x10000) := by
  have hc := iyrCensusCert_true
  dsimp [iyrCensusCert] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h8e0e⟩, h8e13⟩, hnj⟩, _⟩, _⟩, hix⟩, hop⟩, hds⟩
  refine ⟨h8e0e, h8e13, hnj, hix, fun i hi => ?_, fun site len hmem a ha => ?_⟩
  · have hi_m := List.all_eq_true.mp hop i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true] at hi_m
    refine ⟨fun hoff habr => ?_, fun hoff hiyw => ?_, fun hoff hwm h1 h2 h3 => ?_⟩
    · have h := hi_m.1.1
      split at h
      · exact h
      · exfalso; apply ‹¬ (OfficialMn opTable[i]!.1 = true ∧ (opTable[i]!.2 == Mode.abr) = true)›
        exact ⟨hoff, by rw [habr]; decide⟩
    · have h := hi_m.1.2
      split at h
      · exact h
      · exfalso; apply ‹¬ (OfficialMn opTable[i]!.1 = true ∧ (opTable[i]!.2 == Mode.iyw) = true)›
        exact ⟨hoff, by rw [hiyw]; decide⟩
    · have h := hi_m.2
      split at h
      · simp only [Bool.and_eq_true] at h
        exact ⟨h.1, mode_zpr_group h.2⟩
      · exfalso; apply ‹¬ _›
        refine ⟨⟨hoff, hwm⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
        · cases hm_eq : opTable[i]!.1 <;> first | exact absurd hm_eq h1 | rfl
        · cases hm_eq : opTable[i]!.1 <;> first | exact absurd hm_eq h2 | rfl
        · cases hm_eq : opTable[i]!.1 <;> first | exact absurd hm_eq h3 | rfl
  · have hs := List.all_eq_true.mp hds (site, len) hmem
    have ha_m := List.all_eq_true.mp hs a (List.mem_range.mpr ha)
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ha_m
    exact ⟨ha_m.1.1.1, ha_m.1.1.2, ha_m.1.2, ha_m.2⟩

private theorem u8_toUInt16_lt_2000' (x : UInt8) : x.toUInt16 < 0x2000 := by
  have := x.toNat_lt
  exact UInt16.lt_iff_toNat_lt.mpr (by rw [UInt8.toNat_toUInt16]; change x.toNat < 8192; omega)

private theorem u8_toUInt16_and_7FF' (x : UInt8) : (x.toUInt16 &&& 0x7FF).toNat = x.toNat := by
  have hx := x.toNat_lt
  rw [UInt16.toNat_and, UInt8.toNat_toUInt16]
  change (x.toNat &&& (2 ^ 11 - 1)) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod _ 11]
  exact Nat.mod_eq_of_lt (by omega)

private theorem mIy_safe (n s0 : Nes) (fix : Bool)
    (_hprg : n.prg = smbPrg) (_hsz : n.ram.size = 0x800)
    (hs0_pc : s0.pc = n.pc + 1) (hs0_prg : s0.prg = smbPrg)
    (hs0_ram : s0.ram = n.ram) (hs0_y : s0.y = n.y)
    (hfz : s0.frozen = false) (hdp : s0.dmaPending = false) (hpc1 : 0x8000 ≤ s0.pc)
    (hdum : iyDummyTarget n ≠ 0x4015) (hfin : fix = true → iyTarget n ≠ 0x4015) :
    ((mIy fix).run s0).2.frozen = false ∧ ((mIy fix).run s0).2.dmaPending = false := by
  have hd0 : DmaSafeInv s0 := fun hp => by rw [hp] at hdp; cases hdp
  have hf1 := fetch_safe s0 hd0 hpc1
  have hp : (fetch.run s0).1 = romByteAt (n.pc + 1) := by
    rw [fetch_eq_romByteAt s0 hpc1 hs0_prg, hs0_pc]
  have h1ram : (fetch.run s0).2.ram = n.ram := by rw [fetch_run_ram, hs0_ram]
  have h1y : (fetch.run s0).2.y = n.y := by rw [fetch_run_y, hs0_y]
  have hd1 : DmaSafeInv (fetch.run s0).2 := fun hp => by rw [hp] at hf1; cases hf1.2
  have hrd_lo := busRead_safe (fetch.run s0).2 hd1 (fetch.run s0).1.toUInt16 (u8_toUInt16_ne_4015 _)
  have hlo_val : ((rd (fetch.run s0).1.toUInt16).run (fetch.run s0).2).1 =
      n.ram.get! (romByteAt (n.pc + 1)).toNat := by
    rw [hp, rd_ram_val _ _ (u8_toUInt16_lt_2000' _), h1ram, u8_toUInt16_and_7FF']
  have h2ram : ((rd (fetch.run s0).1.toUInt16).run (fetch.run s0).2).2.ram = n.ram := by rw [rd_run_ram, h1ram]
  have h2y : ((rd (fetch.run s0).1.toUInt16).run (fetch.run s0).2).2.y = n.y := by rw [rd_run_y, h1y]
  have hd2 : DmaSafeInv ((rd (fetch.run s0).1.toUInt16).run (fetch.run s0).2).2 := fun h => by
    change (busRead (fetch.run s0).2 (fetch.run s0).1.toUInt16).1.dmaPending = true at h
    rw [hrd_lo.2] at h; cases h
  have hrd_hi := busRead_safe ((rd (fetch.run s0).1.toUInt16).run (fetch.run s0).2).2 hd2
    ((fetch.run s0).1 + 1).toUInt16 (u8_toUInt16_ne_4015 _)
  have hhi_val : ((rd ((fetch.run s0).1 + 1).toUInt16).run ((rd (fetch.run s0).1.toUInt16).run (fetch.run s0).2).2).1 =
      n.ram.get! (romByteAt (n.pc + 1) + 1).toNat := by
    rw [rd_ram_val _ _ (u8_toUInt16_lt_2000' _), h2ram, u8_toUInt16_and_7FF', hp]
  have hfz3 : ((rd ((fetch.run s0).1 + 1).toUInt16).run ((rd (fetch.run s0).1.toUInt16).run (fetch.run s0).2).2).2.frozen = false :=
    hrd_hi.1.trans (hrd_lo.1.trans (hf1.1.trans hfz))
  have hdum_ne : ((n.ram.get! (romByteAt (n.pc + 1)).toNat).toUInt16 + n.y.toUInt16 &&& (0xFF : UInt16)) |||
      (n.ram.get! (romByteAt (n.pc + 1) + 1).toNat).toUInt16 <<< 8 ≠ 0x4015 := by
    rw [mIy_ta_dummy_eq]; exact hdum
  dsimp only [mIy]
  rw [StateT.run_bind, bindId]
  rw [StateT.run_bind, bindId]
  rw [hlo_val]
  rw [StateT.run_bind, StateT.run_get, pureId, bindId]
  rw [h2y]
  rw [StateT.run_bind, bindId]
  rw [hhi_val]
  rw [StateT.run_bind, bindId]
  have hrm := rdM_safe ((rd ((fetch.run s0).1 + 1).toUInt16).run ((rd (fetch.run s0).1.toUInt16).run (fetch.run s0).2).2).2
    hfz3 hrd_hi.2 _ hdum_ne
  split
  · rename_i hcross
    cases fix
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure, bindId, pureId,
        setTa_frozen, setTa_dmaPending]
      exact hrm
    · simp only [↓reduceIte]
      rw [StateT.run_bind, bindId]
      have hfin_ne : (((n.ram.get! (romByteAt (n.pc + 1)).toNat).toUInt16 + n.y.toUInt16 &&& (0xFF : UInt16)) |||
            (n.ram.get! (romByteAt (n.pc + 1) + 1).toNat).toUInt16 <<< 8) + 0x100 ≠ 0x4015 := by
        have hm := mAbsIdx_ta_math' (n.ram.get! (romByteAt (n.pc + 1)).toNat)
          (n.ram.get! (romByteAt (n.pc + 1) + 1).toNat) n.y
        simp only [hcross, ↓reduceIte] at hm
        rw [hm]
        exact hfin rfl
      apply rdM_safe
      · rw [setTa_frozen]; exact hrm.1
      · rw [setTa_dmaPending]; exact hrm.2
      · exact hfin_ne
  · rw [setTa_frozen, setTa_dmaPending]
    exact hrm

private theorem getTa_run (s : Nes) : getTa.run s = (s.ta, s) := rfl

private theorem seq_rdM_getTa_safe (m1 : M Unit) (s : Nes)
    (hm1 : (m1.run s).2.frozen = false ∧ (m1.run s).2.dmaPending = false)
    (hta : (m1.run s).2.ta ≠ 0x4015) :
    ((do m1; rdM (← getTa)).run s).2.frozen = false ∧
    ((do m1; rdM (← getTa)).run s).2.dmaPending = false := by
  rw [StateT.run_bind, bindId]
  rw [StateT.run_bind, getTa_run, bindId]
  exact rdM_safe _ hm1.1 hm1.2 _ hta

private theorem mZi_safe (s : Nes) (i : UInt8) (hfz : s.frozen = false) (hdp : s.dmaPending = false)
    (hpc1 : 0x8000 ≤ s.pc) :
    ((mZi i).run s).2.frozen = false ∧ ((mZi i).run s).2.dmaPending = false := by
  have hf1 := fetch_safe s (fun hp => by rw [hp] at hdp; cases hdp) hpc1
  have hne := u8_toUInt16_ne_4015 (fetch.run s).1
  have hrd := rdM_safe (fetch.run s).2 (hf1.1.trans hfz) hf1.2 (fetch.run s).1.toUInt16 hne
  dsimp only [mZi]
  rw [StateT.run_bind, bindId]
  rw [StateT.run_bind, bindId]
  rw [setTa_frozen, setTa_dmaPending]
  exact hrd

private theorem get_run_eq (s : Nes) : (get : M Nes).run s = (s, s) := rfl

private theorem mn_beq_jmp_eq {m : Mn} (h : (m == .JMP) = true) : m = .JMP := by
  cases m <;> first | rfl | cases h

private theorem u16_pc_succ2_rom_of_len3 {pc : UInt16} {m : Mode}
    (hpc : 0x8000 ≤ pc) (hml : modeLength m = 3) (hend : pc.toNat + (modeLength m).toNat < 0x10000) :
    0x8000 ≤ pc + 1 + 1 := by
  rw [hml] at hend
  have h3 : (3 : UInt16).toNat = 3 := rfl
  rw [h3] at hend
  exact u16_pc_succ2_rom hpc (by omega)

private theorem mode_ne_of_beq_false {a b : Mode} (h : (a == b) = false) : a ≠ b := by
  intro heq; rw [heq] at h; cases b <;> cases h

private theorem mZi_ta (s : Nes) (i : UInt8) :
    ((mZi i).run s).2.ta = ((fetch.run s).1 + i).toUInt16 := by
  dsimp only [mZi]
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId]
  rfl

private theorem modeLength_ge_1 (m : Mode) : 1 ≤ (modeLength m).toNat := by
  cases m <;> decide

private theorem addr_safe_step_aux (n s0 : Nes)
    (hs0 : s0 = (fetch.run n).2)
    (h : StackClosureInv n) (hs : ReducedStepSide n)
    (hs0_fz : s0.frozen = false) (hs0_dp : s0.dmaPending = false)
    (hs0_pc : s0.pc = n.pc + 1) (hs0_prg : s0.prg = smbPrg)
    (hs0_ram : s0.ram = n.ram) (hs0_x : s0.x = n.x) (hs0_y : s0.y = n.y) :
    ((addr (staticMode n.pc)).run s0).2.frozen = false ∧
    ((addr (staticMode n.pc)).run s0).2.dmaPending = false := by
  rcases h with ⟨hsi, _, hapu, k, d, ct, fs, hwf, hsm, hlen, hbf, hnn, hbp⟩
  have hprg := hsi.1
  have hsz := hsi.2.1
  have hst := nodeStaticOk_of_shape hwf.1 hwf.2.1
  have hpc0 := hst.1
  have hend := hst.2.1
  have hoff := hst.2.2.2.2.1
  have hpc1 : 0x8000 ≤ s0.pc := by
    have hml := modeLength_ge_1 (staticMode n.pc)
    rw [hs0_pc]
    exact u16_pc_succ_rom hpc0 (by omega)
  have hnin := nonIrq_shape_mem_nonIrqShapePcs hwf.1 hwf.2.1
  dsimp only [addr]
  cases hm : staticMode n.pc with
  | imp =>
    have hne : s0.pc ≠ 0x4015 := fun h => by
      rw [h] at hpc1; cases (by decide : ¬ (0x8000 : UInt16) ≤ 0x4015) hpc1
    rw [StateT.run_bind, StateT.run_get, pureId, bindId]
    exact rdM_safe s0 hs0_fz hs0_dp s0.pc hne
  | acc =>
    have hne : s0.pc ≠ 0x4015 := fun h => by
      rw [h] at hpc1; cases (by decide : ¬ (0x8000 : UInt16) ≤ 0x4015) hpc1
    rw [StateT.run_bind, StateT.run_get, pureId, bindId]
    exact rdM_safe s0 hs0_fz hs0_dp s0.pc hne
  | imm =>
    have hf1 := fetch_safe s0 (fun hp => by rw [hp] at hs0_dp; cases hs0_dp) hpc1
    rw [StateT.run_bind, bindId, setRm_frozen, setRm_dmaPending]
    exact ⟨hf1.1.trans hs0_fz, hf1.2⟩
  | rel =>
    have hf1 := fetch_safe s0 (fun hp => by rw [hp] at hs0_dp; cases hs0_dp) hpc1
    rw [StateT.run_bind, bindId, setTa_frozen, setTa_dmaPending]
    exact ⟨hf1.1.trans hs0_fz, hf1.2⟩
  | zpw =>
    have hf1 := fetch_safe s0 (fun hp => by rw [hp] at hs0_dp; cases hs0_dp) hpc1
    rw [StateT.run_bind, bindId, setTa_frozen, setTa_dmaPending]
    exact ⟨hf1.1.trans hs0_fz, hf1.2⟩
  | zpr =>
    have hf1 := fetch_safe s0 (fun hp => by rw [hp] at hs0_dp; cases hs0_dp) hpc1
    have hne := u8_toUInt16_ne_4015 (fetch.run s0).1
    rw [StateT.run_bind, bindId]
    have hset : ((setTa (fetch.run s0).1.toUInt16).run (fetch.run s0).2).2.frozen = false ∧
        ((setTa (fetch.run s0).1.toUInt16).run (fetch.run s0).2).2.dmaPending = false := by
      rw [setTa_frozen, setTa_dmaPending]; exact ⟨hf1.1.trans hs0_fz, hf1.2⟩
    have hta : ((setTa (fetch.run s0).1.toUInt16).run (fetch.run s0).2).2.ta ≠ 0x4015 := by
      dsimp only [setTa]; exact hne
    exact seq_rdM_getTa_safe (setTa (fetch.run s0).1.toUInt16) (fetch.run s0).2 hset hta
  | zxw =>
    rw [StateT.run_bind, StateT.run_get, pureId, bindId]
    exact mZi_safe s0 s0.x hs0_fz hs0_dp hpc1
  | zxr =>
    rw [StateT.run_bind, bindId, get_run_eq]
    dsimp only
    have hmzi := mZi_safe s0 s0.x hs0_fz hs0_dp hpc1
    have hta := mZi_ta s0 s0.x
    exact seq_rdM_getTa_safe (mZi s0.x) s0 hmzi (by rw [hta]; exact u8_toUInt16_ne_4015 _)
  | zyw =>
    rw [StateT.run_bind, StateT.run_get, pureId, bindId]
    exact mZi_safe s0 s0.y hs0_fz hs0_dp hpc1
  | zyr =>
    rw [StateT.run_bind, bindId, get_run_eq]
    dsimp only
    have hmzi := mZi_safe s0 s0.y hs0_fz hs0_dp hpc1
    have hta := mZi_ta s0 s0.y
    exact seq_rdM_getTa_safe (mZi s0.y) s0 hmzi (by rw [hta]; exact u8_toUInt16_ne_4015 _)
  | abw =>
    have hpc2 : 0x8000 ≤ s0.pc + 1 := by
      rw [hs0_pc]; exact u16_pc_succ2_rom_of_len3 hpc0 (by rw [hm]; decide) hend
    exact mAbw_safe s0 hs0_prg hs0_fz hs0_dp hpc1 hpc2
  | abr =>
    have hpc2 : 0x8000 ≤ s0.pc + 1 := by
      rw [hs0_pc]; exact u16_pc_succ2_rom_of_len3 hpc0 (by rw [hm]; decide) hend
    have hmabw := mAbw_safe s0 hs0_prg hs0_fz hs0_dp hpc1 hpc2
    have hrm : readsMemMn (staticMn n.pc) = true :=
      (iyr_census_props.2.2.2.2.1 (romByteAt n.pc).toNat (romByteAt n.pc).toNat_lt).1 hoff hm
    have hne : romWordAt (n.pc + 1) ≠ 0x4015 := by
      intro h4015
      have hmem := shapeAt_mem_cfgNodes hwf.1
      have hbad : n.pc ∈ cfgNodes.toList.filter (fun pc => readsMemMn (staticMn pc) && mayHitDirectTarget 0x4015 pc) := by
        apply List.mem_filter.mpr
        refine ⟨hmem, ?_⟩
        rw [hrm]
        dsimp only [mayHitDirectTarget]
        rw [hm, h4015]
        decide
      rw [r4015_direct_empty] at hbad; cases hbad
    have hta : (mAbw.run s0).2.ta = romWordAt (n.pc + 1) := by
      have h_abw := addr_abw_ta_rom s0 hs0_prg hpc1 hpc2
      dsimp only [addr] at h_abw
      rw [hs0_pc] at h_abw
      exact h_abw
    exact seq_rdM_getTa_safe mAbw s0 hmabw (by rw [hta]; exact hne)
  | axr =>
    have hpc2 : 0x8000 ≤ s0.pc + 1 := by
      rw [hs0_pc]; exact u16_pc_succ2_rom_of_len3 hpc0 (by rw [hm]; decide) hend
    have hax := apu_ax_safe_of_shape hwf.1 hwf.2.1 (Or.inl hm) n.x
    have hdum : ((romByteAt s0.pc).toUInt16 + s0.x.toUInt16 &&& (0xFF : UInt16)) |||
        (romByteAt (s0.pc + 1)).toUInt16 <<< 8 ≠ 0x4015 := by
      intro heq
      rw [hs0_pc, hs0_x] at heq
      rcases hax (Or.inl heq) with ⟨hpceq, hx⟩ | ⟨hpceq, _⟩ | ⟨hpceq, _⟩
      · have hle : n.x.toNat ≤ 1 := hapu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hpceq]; decide)
        have hxn : n.x.toNat = 255 := congrArg UInt8.toNat hx
        omega
      · rw [hpceq] at hm; exact absurd hm (mode_ne_of_beq_false (by decide))
      · rw [hpceq] at hm; exact absurd hm (mode_ne_of_beq_false (by decide))
    have hfin : (true = true ∧ (((romByteAt s0.pc).toUInt16 + s0.x.toUInt16 &&& (0xFF00 : UInt16)) != 0) = true) →
        ((romByteAt s0.pc).toUInt16 ||| (romByteAt (s0.pc + 1)).toUInt16 <<< 8) + s0.x.toUInt16 ≠ 0x4015 := by
      intro _ heq
      rw [hs0_pc, hs0_x] at heq
      rcases hax (Or.inr heq) with ⟨hpceq, hx⟩ | ⟨hpceq, _⟩ | ⟨hpceq, _⟩
      · have hle : n.x.toNat ≤ 1 := hapu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hpceq]; decide)
        have hxn : n.x.toNat = 255 := congrArg UInt8.toNat hx
        omega
      · rw [hpceq] at hm; exact absurd hm (mode_ne_of_beq_false (by decide))
      · rw [hpceq] at hm; exact absurd hm (mode_ne_of_beq_false (by decide))
    rw [StateT.run_bind, StateT.run_get, pureId, bindId]
    exact mAbsIdx_safe s0 s0.x true hs0_prg hs0_fz hs0_dp hpc1 hpc2 hdum hfin
  | axw =>
    have hpc2 : 0x8000 ≤ s0.pc + 1 := by
      rw [hs0_pc]; exact u16_pc_succ2_rom_of_len3 hpc0 (by rw [hm]; decide) hend
    have hax := apu_ax_safe_of_shape hwf.1 hwf.2.1 (Or.inr (Or.inl hm)) n.x
    have hdum : ((romByteAt s0.pc).toUInt16 + s0.x.toUInt16 &&& (0xFF : UInt16)) |||
        (romByteAt (s0.pc + 1)).toUInt16 <<< 8 ≠ 0x4015 := by
      intro heq
      rw [hs0_pc, hs0_x] at heq
      rcases hax (Or.inl heq) with ⟨hpceq, _⟩ | ⟨hpceq, h13⟩ | ⟨hpceq, h12⟩
      · rw [hpceq] at hm; exact absurd hm (mode_ne_of_beq_false (by decide))
      · have hxs := hapu.2.2.2.2.2.2.2.2.2.1 (by rw [hpceq]; simp)
        rcases hxs with hx | hx | hx <;> (rw [hx] at h13; cases h13)
      · have hxs := hapu.2.2.2.2.2.2.2.2.2.1 (by rw [hpceq]; simp)
        rcases hxs with hx | hx | hx <;> (rw [hx] at h12; cases h12)
    rw [StateT.run_bind, StateT.run_get, pureId, bindId]
    exact mAbsIdx_safe s0 s0.x false hs0_prg hs0_fz hs0_dp hpc1 hpc2 hdum (fun ⟨h, _⟩ => by cases h)
  | axm =>
    have hpc2 : 0x8000 ≤ s0.pc + 1 := by
      rw [hs0_pc]; exact u16_pc_succ2_rom_of_len3 hpc0 (by rw [hm]; decide) hend
    have hax := apu_ax_safe_of_shape hwf.1 hwf.2.1 (Or.inr (Or.inr (Or.inl hm))) n.x
    have hdum : ((romByteAt s0.pc).toUInt16 + s0.x.toUInt16 &&& (0xFF : UInt16)) |||
        (romByteAt (s0.pc + 1)).toUInt16 <<< 8 ≠ 0x4015 := by
      intro heq; rw [hs0_pc, hs0_x] at heq
      rcases hax (Or.inl heq) with ⟨hpceq, _⟩ | ⟨hpceq, _⟩ | ⟨hpceq, _⟩ <;>
        (rw [hpceq] at hm; exact absurd hm (mode_ne_of_beq_false (by decide)))
    have hmab := mAbsIdx_safe s0 s0.x false hs0_prg hs0_fz hs0_dp hpc1 hpc2 hdum (fun ⟨h, _⟩ => by cases h)
    have hta : ((mAbsIdx s0.x false).run s0).2.ta = romWordAt (n.pc + 1) + n.x.toUInt16 := by
      have hm1 := postFetch_addr_absX_ta n .axw (Or.inl rfl) hprg hpc0
        (by rw [show modeLength .axw = modeLength .axm from rfl, ← hm]; exact hend)
      dsimp only [addr] at hm1
      rw [StateT.run_bind, bindId, get_run_eq] at hm1
      dsimp only at hm1
      rw [← hs0] at hm1
      exact hm1
    have hfin : romWordAt (n.pc + 1) + n.x.toUInt16 ≠ 0x4015 := by
      intro heq
      rcases hax (Or.inr heq) with ⟨hpceq, _⟩ | ⟨hpceq, _⟩ | ⟨hpceq, _⟩ <;>
        (rw [hpceq] at hm; exact absurd hm (mode_ne_of_beq_false (by decide)))
    rw [StateT.run_bind, bindId, get_run_eq]
    dsimp only
    exact seq_rdM_getTa_safe (mAbsIdx s0.x false) s0 hmab (by rw [hta]; exact hfin)
  | ayr =>
    have hpc2 : 0x8000 ≤ s0.pc + 1 := by
      rw [hs0_pc]; exact u16_pc_succ2_rom_of_len3 hpc0 (by rw [hm]; decide) hend
    have hax := apu_ax_safe_of_shape hwf.1 hwf.2.1 (Or.inr (Or.inr (Or.inr (Or.inl hm)))) n.y
    have hdum : ((romByteAt s0.pc).toUInt16 + s0.y.toUInt16 &&& (0xFF : UInt16)) |||
        (romByteAt (s0.pc + 1)).toUInt16 <<< 8 ≠ 0x4015 := by
      intro heq; rw [hs0_pc, hs0_y] at heq
      rcases hax (Or.inl heq) with ⟨hpceq, _⟩ | ⟨hpceq, _⟩ | ⟨hpceq, _⟩ <;>
        (rw [hpceq] at hm; exact absurd hm (mode_ne_of_beq_false (by decide)))
    have hfin : (true = true ∧ (((romByteAt s0.pc).toUInt16 + s0.y.toUInt16 &&& (0xFF00 : UInt16)) != 0) = true) →
        ((romByteAt s0.pc).toUInt16 ||| (romByteAt (s0.pc + 1)).toUInt16 <<< 8) + s0.y.toUInt16 ≠ 0x4015 := by
      intro _ heq; rw [hs0_pc, hs0_y] at heq
      rcases hax (Or.inr heq) with ⟨hpceq, _⟩ | ⟨hpceq, _⟩ | ⟨hpceq, _⟩ <;>
        (rw [hpceq] at hm; exact absurd hm (mode_ne_of_beq_false (by decide)))
    rw [StateT.run_bind, StateT.run_get, pureId, bindId]
    exact mAbsIdx_safe s0 s0.y true hs0_prg hs0_fz hs0_dp hpc1 hpc2 hdum hfin
  | ayw =>
    have hpc2 : 0x8000 ≤ s0.pc + 1 := by
      rw [hs0_pc]; exact u16_pc_succ2_rom_of_len3 hpc0 (by rw [hm]; decide) hend
    have hax := apu_ax_safe_of_shape hwf.1 hwf.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm))))) n.y
    have hdum : ((romByteAt s0.pc).toUInt16 + s0.y.toUInt16 &&& (0xFF : UInt16)) |||
        (romByteAt (s0.pc + 1)).toUInt16 <<< 8 ≠ 0x4015 := by
      intro heq; rw [hs0_pc, hs0_y] at heq
      rcases hax (Or.inl heq) with ⟨hpceq, _⟩ | ⟨hpceq, _⟩ | ⟨hpceq, _⟩ <;>
        (rw [hpceq] at hm; exact absurd hm (mode_ne_of_beq_false (by decide)))
    rw [StateT.run_bind, StateT.run_get, pureId, bindId]
    exact mAbsIdx_safe s0 s0.y false hs0_prg hs0_fz hs0_dp hpc1 hpc2 hdum (fun ⟨h, _⟩ => by cases h)
  | aym =>
    have hpc2 : 0x8000 ≤ s0.pc + 1 := by
      rw [hs0_pc]; exact u16_pc_succ2_rom_of_len3 hpc0 (by rw [hm]; decide) hend
    have hax := apu_ax_safe_of_shape hwf.1 hwf.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm))))) n.y
    have hdum : ((romByteAt s0.pc).toUInt16 + s0.y.toUInt16 &&& (0xFF : UInt16)) |||
        (romByteAt (s0.pc + 1)).toUInt16 <<< 8 ≠ 0x4015 := by
      intro heq; rw [hs0_pc, hs0_y] at heq
      rcases hax (Or.inl heq) with ⟨hpceq, _⟩ | ⟨hpceq, _⟩ | ⟨hpceq, _⟩ <;>
        (rw [hpceq] at hm; exact absurd hm (mode_ne_of_beq_false (by decide)))
    have hmab := mAbsIdx_safe s0 s0.y false hs0_prg hs0_fz hs0_dp hpc1 hpc2 hdum (fun ⟨h, _⟩ => by cases h)
    have hta : ((mAbsIdx s0.y false).run s0).2.ta = romWordAt (n.pc + 1) + n.y.toUInt16 := by
      have hm1 := postFetch_addr_absY_ta n .ayw (Or.inl rfl) hprg hpc0
        (by rw [show modeLength .ayw = modeLength .aym from rfl, ← hm]; exact hend)
      dsimp only [addr] at hm1
      rw [StateT.run_bind, bindId, get_run_eq] at hm1
      dsimp only at hm1
      rw [← hs0] at hm1
      exact hm1
    have hfin : romWordAt (n.pc + 1) + n.y.toUInt16 ≠ 0x4015 := by
      intro heq; rcases hax (Or.inr heq) with ⟨hpceq, _⟩ | ⟨hpceq, _⟩ | ⟨hpceq, _⟩ <;>
        (rw [hpceq] at hm; exact absurd hm (mode_ne_of_beq_false (by decide)))
    rw [StateT.run_bind, bindId, get_run_eq]
    dsimp only
    exact seq_rdM_getTa_safe (mAbsIdx s0.y false) s0 hmab (by rw [hta]; exact hfin)
  | ind =>
    have hpc2 : 0x8000 ≤ s0.pc + 1 := by
      rw [hs0_pc]; exact u16_pc_succ2_rom_of_len3 hpc0 (by rw [hm]; decide) hend
    have hf1 := fetch_safe s0 (fun hp => by rw [hp] at hs0_dp; cases hs0_dp) hpc1
    have hd1 : DmaSafeInv (fetch.run s0).2 := fun hp => by rw [hp] at hf1; cases hf1.2
    have hf2 := fetch_safe (fetch.run s0).2 hd1 (by rw [fetch_run_pc]; exact hpc2)
    have hlo : (fetch.run s0).1 = romByteAt (n.pc + 1) := by
      rw [fetch_eq_romByteAt s0 hpc1 hs0_prg, hs0_pc]
    have hhi : (fetch.run (fetch.run s0).2).1 = romByteAt (n.pc + 1 + 1) := by
      rw [fetch_eq_romByteAt _ (by rw [fetch_run_pc]; exact hpc2) (by rw [fetch_run_prg, hs0_prg]), fetch_run_pc, hs0_pc]
    have h8e16 : n.pc = 0x8E16 := by
      have hjmp : staticMn n.pc = .JMP := by
        have h_all := List.all_eq_true.mp official_ind_eq_jmp (romByteAt n.pc).toNat
          (List.mem_range.mpr (romByteAt n.pc).toNat_lt)
        dsimp only [staticMn, staticMode] at *
        have hmd_eq : (opTable[(romByteAt n.pc).toNat]!.2 == .ind) = true := by rw [hm]; decide
        simp only [hoff, hmd_eq, Bool.and_self, ↓reduceIte] at h_all
        exact mn_beq_jmp_eq h_all
      exact hst.2.2.2.2.2.2.2.2.2 ⟨hjmp, hm⟩
    have hw8e17 : romWordAt 0x8E17 = 0x0006 := romWordAt_8e17
    rw [StateT.run_bind, bindId]
    rw [hlo]
    rw [StateT.run_bind, bindId]
    rw [hhi]
    have ptr_eq : (romByteAt (n.pc + 1)).toUInt16 ||| (romByteAt (n.pc + 1 + 1)).toUInt16 <<< 8 = 0x0006 := by
      rw [h8e16]; exact hw8e17
    rw [ptr_eq]
    rw [StateT.run_bind, bindId]
    rw [StateT.run_bind, bindId]
    have hd2 : DmaSafeInv (fetch.run (fetch.run s0).2).2 := fun hp => by rw [hp] at hf2; cases hf2.2
    have hbr1 := busRead_safe (fetch.run (fetch.run s0).2).2 hd2 0x0006 (by decide)
    have hbr2 := busRead_safe (busRead (fetch.run (fetch.run s0).2).2 0x0006).1
      (fun hp => by rw [hp] at hbr1; cases hbr1.2)
      (if (0x0006 : UInt16) &&& 0xFF == 0xFF then 0x0006 &&& 0xFF00 else 0x0006 + 1) (by decide)
    rw [setTa_frozen, setTa_dmaPending]
    exact ⟨hbr2.1.trans (hbr1.1.trans (hf2.1.trans (hf1.1.trans hs0_fz))), hbr2.2⟩
  | ixr =>
    have hbad : n.pc ∈ nonIrqShapePcs.filter fun pc => staticMode pc == .ixr || staticMode pc == .ixw || staticMode pc == .iym :=
      List.mem_filter.mpr ⟨hnin, by rw [hm]; decide⟩
    rw [iyr_census_props.2.2.2.1] at hbad; cases hbad
  | ixw =>
    have hbad : n.pc ∈ nonIrqShapePcs.filter fun pc => staticMode pc == .ixr || staticMode pc == .ixw || staticMode pc == .iym :=
      List.mem_filter.mpr ⟨hnin, by rw [hm]; decide⟩
    rw [iyr_census_props.2.2.2.1] at hbad; cases hbad
  | iym =>
    have hbad : n.pc ∈ nonIrqShapePcs.filter fun pc => staticMode pc == .ixr || staticMode pc == .ixw || staticMode pc == .iym :=
      List.mem_filter.mpr ⟨hnin, by rw [hm]; decide⟩
    rw [iyr_census_props.2.2.2.1] at hbad; cases hbad
  | iyr =>
    have hdum_fin : iyDummyTarget n ≠ 0x4015 ∧ iyTarget n ≠ 0x4015 := by
      by_cases hje_pc : n.pc = 0x8E0D ∨ n.pc = 0x8E12
      · have hjef : inJumpEngine n.pc = true := by
          rcases hje_pc with hpceq | hpceq <;> rw [hpceq] <;> decide
        rcases hwf with ⟨_, _, hje_body⟩
        simp only [hjef, ↓reduceIte] at hje_body
        rcases hje_body with ⟨_, _, site, len, idx, rem, rest, _, hsite, hidx, _, hpcinv⟩
        have hr45 : n.ram.get! 4 = (site + 2).toUInt8 ∧ n.ram.get! 5 = ((site + 2) >>> 8).toUInt8 ∧
            n.y.toNat ≤ 2 * idx + 2 := by
          rcases hpcinv with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
          · exfalso; rcases hje_pc with hpc' | hpc' <;> rw [hpc'] at h0 <;> exact absurd h0.1 (by decide)
          · exfalso; rcases hje_pc with hpc' | hpc' <;> rw [hpc'] at h1 <;> exact absurd h1.1 (by decide)
          · exfalso; rcases hje_pc with hpc' | hpc' <;> rw [hpc'] at h2 <;> exact absurd h2.1 (by decide)
          · exfalso; rcases hje_pc with hpc' | hpc' <;> rw [hpc'] at h3 <;> exact absurd h3.1 (by decide)
          · exfalso; rcases hje_pc with hpc' | hpc' <;> rw [hpc'] at h4 <;> exact absurd h4.1 (by decide)
          · exfalso; rcases hje_pc with hpc' | hpc' <;> rw [hpc'] at h5 <;> exact absurd h5.1 (by decide)
          · exfalso; rcases hje_pc with hpc' | hpc' <;> rw [hpc'] at h6 <;> exact absurd h6.1 (by decide)
          · refine ⟨h7.2.2.2.1, h7.2.2.2.2, ?_⟩
            rw [h7.2.2.1, UInt8.toNat_ofNat']; exact Nat.le_trans (Nat.mod_le _ _) (by omega)
          · exfalso; rcases hje_pc with hpc' | hpc' <;> rw [hpc'] at h8 <;> exact absurd h8.1 (by decide)
          · exfalso; rcases hje_pc with hpc' | hpc' <;> rw [hpc'] at h9 <;> exact absurd h9.1 (by decide)
          · refine ⟨h10.2.2.2.1, h10.2.2.2.2.1, ?_⟩
            rw [h10.2.2.1, UInt8.toNat_ofNat']; exact Nat.mod_le _ _
          · exfalso; rcases hje_pc with hpc' | hpc' <;> rw [hpc'] at h11 <;> exact absurd h11.1 (by decide)
          · exfalso; rcases hje_pc with hpc' | hpc' <;> rw [hpc'] at h12 <;> exact absurd h12.1 (by decide)
        have hzp : romByteAt (n.pc + 1) = 0x04 := by
          rcases hje_pc with hpc' | hpc'
          · rw [hpc']; exact iyr_census_props.1
          · rw [hpc']; exact iyr_census_props.2.1
        have hhi5 : n.ram.get! (romByteAt (n.pc + 1) + 1).toNat = ((site + 2) >>> 8).toUInt8 := by
          rw [hzp]; exact hr45.2.1
        have hbase : iyBase n n.pc = site + 2 := by
          dsimp [iyBase]
          rw [hzp, show (4 : UInt8).toNat = 4 from rfl, show ((4 : UInt8) + 1).toNat = 5 from rfl,
            hr45.1, hr45.2.1, u16_lo_hi_self']
        have hds0 := iyr_census_props.2.2.2.2.2 site len hsite 0 (by omega)
        have hdsi := iyr_census_props.2.2.2.2.2 site len hsite idx hidx
        refine ⟨?_, ?_⟩
        · dsimp [iyDummyTarget]; rw [hhi5]; exact hi_ne_40_or_lo_hi_ne_4015 _ _ hds0.2.2.1
        · dsimp [iyTarget]; rw [hbase]
          intro heq
          have hn := congrArg UInt16.toNat heq
          have hs2 : 0x8000 ≤ (site + 2).toNat := by
            have h0 := UInt16.le_iff_toNat_le.mp hds0.1
            simpa using h0
          have hlt2 := (site + 2).toNat_lt
          have hy := n.y.toNat_lt
          have h4015 : (0x4015 : UInt16).toNat = 16405 := rfl
          rw [UInt16.toNat_add, UInt8.toNat_toUInt16, h4015] at hn
          omega
      · have hmem_je : n.pc ∈ nonJeIyrSites := by
          rw [← iyr_census_props.2.2.1]
          apply List.mem_filter.mpr
          refine ⟨hnin, ?_⟩
          simp only [Bool.and_eq_true, bne_iff_ne]
          exact ⟨⟨by rw [hm]; decide, fun h => hje_pc (Or.inl h)⟩, fun h => hje_pc (Or.inr h)⟩
        have hres := hs.2.2.1.2 hmem_je
        exact ⟨hres.2, hres.1⟩
    exact mIy_safe n s0 true hprg hsz hs0_pc hs0_prg hs0_ram hs0_y hs0_fz hs0_dp hpc1
      hdum_fin.1 (fun _ => hdum_fin.2)
  | iyw =>
    have hwm : writesMemMn (staticMn n.pc) = true :=
      (iyr_census_props.2.2.2.2.1 (romByteAt n.pc).toNat (romByteAt n.pc).toNat_lt).2.1 hoff hm
    have hmem : n.pc ∈ highStackIywSites := by
      rw [← highStack_iyw_exact]
      exact List.mem_filter.mpr ⟨hnin, by simp [isIndirectWrite, hwm, hm]⟩
    have hdum := (hs.2.2.1.1 hmem).2.2.2.2
    exact mIy_safe n s0 false hprg hsz hs0_pc hs0_prg hs0_ram hs0_y hs0_fz hs0_dp hpc1
      hdum (fun h => by cases h)

private theorem addr_safe_step (n : Nes) (h : StackClosureInv n) (hs : ReducedStepSide n) :
    let s1 := ((addr (staticMode n.pc)).run (fetch.run n).2).2
    s1.frozen = false ∧ s1.dmaPending = false := by
  have h' := h
  rcases h' with ⟨hsi, hdma, _, _, _, _, _, hwf, _⟩
  have hst := nodeStaticOk_of_shape hwf.1 hwf.2.1
  have hf := fetch_safe n hdma hst.1
  exact addr_safe_step_aux n (fetch.run n).2 rfl h hs (hf.1.trans hsi.2.2.1) hf.2
    (fetch_run_pc n) (by rw [fetch_run_prg, hsi.1]) (fetch_run_ram n) (fetch_run_x n) (fetch_run_y n)

/-! ### Part C (continued): Static Step Certificates, Safe `exec`/`interrupt`, Boot, & `StackStepSide` -/

private def writesNonStackMemB (mn : Mn) : Bool :=
  mn == .STA || mn == .STX || mn == .STY ||
  mn == .ASL || mn == .LSR || mn == .ROL || mn == .ROR ||
  mn == .INC || mn == .DEC

private def apuDmaWritesCert : Bool :=
  (List.range 256).all (fun i =>
    let mn := (opTable[i]!).1
    !OfficialMn mn || (writesMemMn mn == writesNonStackMemB mn)) &&
  nonIrqShapePcs.all (fun pc =>
    let mn := staticMn pc
    let md := staticMode pc
    let w := romWordAt (pc + 1)
    if writesNonStackMemB mn then
      match md with
      | .zpw | .zpr | .zxw | .zxr | .zyw => true
      | .iyw => true
      | .abw | .abr =>
          if mn == .STA || mn == .STX || mn == .STY then
            (w != 0x4014 || (pc == 0x80B3 && mn == .STA)) &&
            (w != 0x4015 || (pc ∈ w4015DirectSites && (mn == .STA || mn == .STX)))
          else w != 0x4014 && w != 0x4015
      | .axw | .axm =>
          ((w.toNat + 255 < 0x4014) || (0x4015 < w.toNat)) ||
          (pc ∈ ([0xF38D, 0xF38E, 0xF391, 0xF393, 0xF396, 0xF399, 0xF39B] : List UInt16) &&
           mn == .STA && w.toNat + 8 < 0x4014)
      | .ayw | .aym => (w.toNat + 255 < 0x4014) || (0x4015 < w.toNat)
      | _ => false
    else true)

private theorem apuDmaWritesCert_true : apuDmaWritesCert = true := by native_decide

private def stackKindNodeOk (pc : UInt16) (k d : UInt8) : Bool :=
  let mn := staticMn pc
  let md := staticMode pc
  (if mn == .PHA || mn == .PHP then
     md == .imp && modeLength md == 1 &&
     !inJumpEngine pc && !inJumpEngine (pc + 1) &&
     !isBootPrefixPc pc && !isBootPrefixPc (pc + 1) &&
     shapeAt (pc + 1) == some (k, d + 1) && d < 4
   else if mn == .PLA then
     md == .imp && modeLength md == 1 &&
     (inJumpEngine pc ||
       (!inJumpEngine (pc + 1) && 2 < d && shapeAt (pc + 1) == some (k, d - 1) &&
        !isBootPrefixPc pc && !isBootPrefixPc (pc + 1)))
   else if mn == .PLP then
     md == .imp && modeLength md == 1 &&
     !inJumpEngine pc && !inJumpEngine (pc + 1) && 2 < d &&
     shapeAt (pc + 1) == some (k, d - 1) &&
     !isBootPrefixPc pc && !isBootPrefixPc (pc + 1)
   else if mn == .RTS then
     md == .imp && k == 1 && d == 2 && !inJumpEngine pc && !isBootPrefixPc pc
   else if mn == .RTI then
     md == .imp && k == 2 && d == 2 && !inJumpEngine pc && !isBootPrefixPc pc
   else if mn == .JSR then
     let t := romWordAt (pc + 1)
     md == .abw && modeLength md == 3 && !inJumpEngine pc && !isBootPrefixPc pc &&
     !isBootPrefixPc (pc + 3) && !isBootPrefixPc t &&
     (isPre8046Pc pc || (!isPre8046Pc (pc + 3) && (!isNoNmiPc pc || !isPre8046Pc t))) &&
     (t == 0x8E04 || (!inJumpEngine t && !inJumpEngine (pc + 3)))
   else if mn == .JMP then
     if pc == 0x8E16 then md == .ind && k == 1 && d == 0
     else
       let t := romWordAt (pc + 1)
       md == .abw && !inJumpEngine pc && !inJumpEngine t && shapeAt t == some (k, d)
   else if BranchMn mn then
     md == .rel && modeLength md == 2 && !inJumpEngine pc
   else true) &&
  (mn != .TXS || (pc == 0x8009 && md == .imp)) &&
  (inJumpEngine pc || (liveIntraSuccs pc).all fun v => !inJumpEngine v) &&
  (isBootPrefixPc pc || (liveIntraSuccs pc).all fun v => !isBootPrefixPc v) &&
  (!isBootPrefixPc pc ||
    (k == 0 && d == 2 && isPre8046Pc pc &&
     mn != .JSR && mn != .PHA && mn != .PHP && mn != .PLA && mn != .PLP &&
     mn != .RTS && mn != .RTI &&
     ((liveIntraSuccs pc).all fun v => isBootPrefixPc v || pc == 0x8009))) &&
  (!isPre8046Pc pc ||
    (isNoNmiPc pc && mn != .RTI &&
     (mn != .JSR || (pc == 0x802B && romWordAt 0x802C == 0x90CC)) &&
     ((k == 0 && pc ≤ 0x8045) ||
      (k == 1 && 0x90CC ≤ pc && pc ≤ 0x90E6 &&
       (liveIntraSuccs pc).all (fun v => 0x90CC ≤ v && v ≤ 0x90E6))))) &&
  (!(isNoNmiPc pc && !isPre8046Pc pc) || (liveIntraSuccs pc).all fun v => !isPre8046Pc v)

private def pre8046NmiSafeCert : Bool :=
  shapeTable.toList.all fun e =>
    let pc := e.1; let k := e.2.1; let d := e.2.2
    if k ≤ 2 then
      stackKindNodeOk pc k d &&
      (!isPre8046Pc pc ||
        if writesNonStackMemB (staticMn pc) then
          match staticMode pc with
          | .zpw | .zpr | .zxw | .zxr | .zyw => true
          | .iyw => pc == 0x90DC
          | .abw | .abr =>
              (pc == 0x8004 && staticMn pc == .STA && romWordAt 0x8005 == 0x2000) ||
              !isPpuCtrl (romWordAt (pc + 1))
          | .axw | .axm | .ayw | .aym =>
              (List.range 256).all fun i => !isPpuCtrl (romWordAt (pc + 1) + i.toUInt16)
          | _ => false
        else true)
    else true

private theorem pre8046NmiSafeCert_true : pre8046NmiSafeCert = true := by native_decide

private theorem writesMemMn_iff_writesNonStackMemB (mn : Mn) (hoff : OfficialMn mn = true) :
    writesMemMn mn = writesNonStackMemB mn := by
  cases mn <;> first | exact absurd hoff (by decide) | rfl

private theorem stackKind_of_shape {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) (hk : k ≤ 2) :
    stackKindNodeOk pc k d = true := by
  have hc := pre8046NmiSafeCert_true
  dsimp [pre8046NmiSafeCert] at hc
  have ha := List.all_eq_true.mp hc (pc, k, d) (shapeAt_mem_shapeTable hsh)
  simp only [hk, ↓reduceIte, Bool.and_eq_true] at ha
  exact ha.1

private def InvS (s : Nes) : Prop :=
  s.frozen = false ∧ DmaSafeInv s

private theorem invS_bind {α β : Type} {f : M α} {g : α → M β}
    (hf : ∀ s, InvS s → InvS (f.run s).2)
    (hg : ∀ a s, InvS s → InvS ((g a).run s).2)
    (s : Nes) (hs : InvS s) : InvS ((f >>= g).run s).2 :=
  hg _ _ (hf s hs)

private theorem invS_rd (a : UInt16) (ha : a ≠ 0x4015) (s : Nes) (hs : InvS s) :
    InvS ((rd a).run s).2 := by
  have h := busRead_safe s hs.2 a ha
  have hdp : ((rd a).run s).2.dmaPending = false := h.2
  exact ⟨h.1.trans hs.1, fun hp => by rw [hp] at hdp; cases hdp⟩

private theorem stackAddr_ne_4014 (x : UInt8) : (0x100 ||| x.toUInt16) ≠ 0x4014 := by
  revert x; decide

private theorem stackAddr_ne_4015 (x : UInt8) : (0x100 ||| x.toUInt16) ≠ 0x4015 := by
  revert x; decide

private theorem invS_push (v : UInt8) (s : Nes) (hs : InvS s) :
    InvS ((push v).run s).2 := by
  rw [push_run]
  refine ⟨?_, ?_⟩
  · rw [rawWrite_frozen_safe _ _ _ (Or.inl (stackAddr_ne_4015 _))]; exact hs.1
  · exact rawWrite_dmaSafe _ _ _ hs.2 (fun h => absurd h (stackAddr_ne_4014 _))

private theorem invS_modify_pres (f : Nes → Nes)
    (hfz : ∀ s, (f s).frozen = s.frozen)
    (hdp : ∀ s, (f s).dmaPending = s.dmaPending)
    (hdg : ∀ s, (f s).dmaPage = s.dmaPage)
    (s : Nes) (hs : InvS s) : InvS (((modify f : M Unit)).run s).2 := by
  refine ⟨(hfz s).trans hs.1, fun hp => ?_⟩
  rw [show ((modify f : M Unit).run s).2 = f s from rfl, hdp s] at hp
  rw [show ((modify f : M Unit).run s).2 = f s from rfl, hdg s]
  exact hs.2 hp

private def InvSTa (s : Nes) : Prop :=
  s.frozen = false ∧ DmaSafeInv s ∧ s.ta ≠ 0x4014 ∧ s.ta ≠ 0x4015

private theorem invSTa_bind {α β : Type} {f : M α} {g : α → M β}
    (hf : ∀ s, InvSTa s → InvSTa (f.run s).2)
    (hg : ∀ a s, InvSTa s → InvSTa ((g a).run s).2)
    (s : Nes) (hs : InvSTa s) : InvSTa ((f >>= g).run s).2 :=
  hg _ _ (hf s hs)

private theorem invSTa_get {α : Type} (g : Nes → M α)
    (hg : ∀ m, InvSTa m → ∀ s, InvSTa s → InvSTa ((g m).run s).2)
    (s : Nes) (hs : InvSTa s) : InvSTa ((get >>= g).run s).2 :=
  hg s hs s hs

private theorem invSTa_getTa {α : Type} (g : UInt16 → M α)
    (hg : ∀ a, a ≠ 0x4014 → a ≠ 0x4015 → ∀ s, InvSTa s → InvSTa ((g a).run s).2)
    (s : Nes) (hs : InvSTa s) : InvSTa ((getTa >>= g).run s).2 :=
  hg s.ta hs.2.2.1 hs.2.2.2 s hs

private theorem invSTa_flag (b : UInt8) (s : Nes) (hs : InvSTa s) : InvSTa ((flag b).run s).2 := hs
private theorem invSTa_modP (g : UInt8 → UInt8) (s : Nes) (hs : InvSTa s) : InvSTa ((modP g).run s).2 := hs
private theorem invSTa_setRm (v : UInt8) (s : Nes) (hs : InvSTa s) : InvSTa ((setRm v).run s).2 := hs

private theorem invSTa_wr (a : UInt16) (hne4 : a ≠ 0x4014) (hne5 : a ≠ 0x4015) (v : UInt8)
    (s : Nes) (hs : InvSTa s) : InvSTa ((wr a v).run s).2 := by
  refine ⟨(rawWrite_frozen_safe s a v (Or.inl hne5)).trans hs.1,
    rawWrite_dmaSafe s a v hs.2.1 (fun h => absurd h hne4), ?_, ?_⟩ <;>
    exact by change (rawWrite s a v).ta ≠ _; rw [rawWrite_ta]; first | exact hs.2.2.1 | exact hs.2.2.2

private theorem invS_rmw (f : UInt8 → Bool → UInt8 × Option Bool) (s : Nes)
    (hs : InvS s) (hne4 : s.ta ≠ 0x4014) (hne5 : s.ta ≠ 0x4015) :
    InvS ((rmw f).run s).2 := by
  have hs' : InvSTa s := ⟨hs.1, hs.2, hne4, hne5⟩
  have h : InvSTa ((rmw f).run s).2 := by
    unfold rmw
    refine invSTa_getTa _ (fun a ha4 ha5 => ?_) s hs'
    refine invSTa_get _ (fun orig _ => ?_)
    refine invSTa_bind (invSTa_wr a ha4 ha5 orig.rm) (fun _ => ?_)
    refine invSTa_bind (invSTa_flag Flag.C) (fun c s' hs'' => ?_)
    cases f orig.rm c with
    | mk r _ =>
      exact invSTa_bind (invSTa_modP _)
        (fun _ => invSTa_bind (invSTa_setRm r) fun _ => invSTa_wr a ha4 ha5 r) s' hs''
  exact ⟨h.1, h.2.1⟩

private theorem branch_dummy_ge_8000 (pc target : UInt16) (hpc : 0x8000 ≤ pc) :
    ((pc &&& 0xFF00) ||| (target &&& 0xFF)) ≠ 0x4015 := by
  intro h
  have hge : 0x8000 ≤ ((pc &&& 0xFF00) ||| (target &&& 0xFF)) := by
    rw [UInt16.le_iff_toNat_le]
    have hpc' := UInt16.le_iff_toNat_le.mp hpc
    have hbit : (((pc &&& 0xFF00) ||| (target &&& 0xFF)).toBitVec.getLsbD 15) = true := by
      simp only [UInt16.toBitVec_or, UInt16.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
      have hp15 : pc.toBitVec.getLsbD 15 = true := by
        rw [BitVec.getLsbD, UInt16.toNat_toBitVec]
        have hlt := pc.toNat_lt
        have h32 : (2 : Nat) ^ 15 = 32768 := rfl
        have hpcn : 32768 ≤ pc.toNat := hpc'
        have hdiv : pc.toNat / 32768 = 1 := by omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h32, hdiv]
      have hm15 : ((0xFF00 : UInt16).toBitVec.getLsbD 15) = true := by decide
      simp [hp15]
    rw [BitVec.getLsbD, UInt16.toNat_toBitVec] at hbit
    have hlt := ((pc &&& 0xFF00) ||| (target &&& 0xFF)).toNat_lt
    have h32 : (2 : Nat) ^ 15 = 32768 := rfl
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, h32] at hbit
    change 32768 ≤ ((pc &&& 0xFF00) ||| (target &&& 0xFF)).toNat
    have hq : ((pc &&& 0xFF00) ||| (target &&& 0xFF)).toNat / 32768 = 0 ∨
        ((pc &&& 0xFF00) ||| (target &&& 0xFF)).toNat / 32768 = 1 := by omega
    rcases hq with h0 | h1
    · rw [h0] at hbit; cases hbit
    · omega
  rw [h] at hge
  exact absurd hge (by decide)

private theorem pc_ne_4015_of_ge_8000 {pc : UInt16} (hpc : 0x8000 ≤ pc) : pc ≠ 0x4015 := by
  intro h; rw [h] at hpc; exact absurd hpc (by decide)

private theorem invS_rd_pc (a : UInt16) (ha : 0x8000 ≤ a) (s : Nes) (hs : InvS s) :
    InvS ((rd a).run s).2 :=
  invS_rd a (pc_ne_4015_of_ge_8000 ha) s hs

private theorem run_getTa_bind {α : Type} (f : UInt16 → M α) (s : Nes) :
    ((getTa >>= f).run s) = (f s.ta).run s := rfl

private theorem run_modify_bind {α : Type} (g : Nes → Nes) (f : Unit → M α) (s : Nes) :
    ((modify g >>= f).run s) = (f ()).run (g s) := by
  rw [StateT.run_bind, bindId]; rfl

private theorem invS_branch (cond : Bool) (s : Nes) (hs : InvS s) (hpc : 0x8000 ≤ s.pc) :
    InvS ((branch cond).run s).2 := by
  unfold branch
  cases cond
  · exact hs
  · simp only [↓reduceIte]
    rw [show ∀ {α : Type} (f : Nes → M α) (s : Nes), ((get >>= f).run s) = (f s).run s from
        fun f s => by rw [StateT.run_bind, bindId]; rfl,
      StateT.run_bind, bindId]
    have hs1 : InvS ((rd s.pc).run s).2 := invS_rd_pc s.pc hpc s hs
    rw [run_getTa_bind]
    split
    · rw [StateT.run_bind, bindId, StateT.run_modify]
      have hs2 := invS_rd_pc s.pc hpc _ hs1
      exact ⟨hs2.1, hs2.2⟩
    · rw [StateT.run_modify]
      exact ⟨hs1.1, hs1.2⟩

private def FdPres {α : Type} (m : M α) : Prop :=
  ∀ s : Nes,
    (m.run s).2.frozen = s.frozen ∧
    (m.run s).2.dmaPending = s.dmaPending ∧
    (m.run s).2.dmaPage = s.dmaPage

private theorem fdPres_pure {α : Type} (a : α) : FdPres (pure a : M α) :=
  fun _ => ⟨rfl, rfl, rfl⟩

private theorem fdPres_get : FdPres (get : M Nes) :=
  fun _ => ⟨rfl, rfl, rfl⟩

private theorem fdPres_bind {α β : Type} {f : M α} {g : α → M β}
    (hf : FdPres f) (hg : ∀ a, FdPres (g a)) : FdPres (f >>= g) := by
  intro s
  have h1 := hf s
  have h2 := hg (f.run s).1 (f.run s).2
  exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

private theorem fdPres_modP (f : UInt8 → UInt8) : FdPres (modP f) := fun _ => ⟨rfl, rfl, rfl⟩
private theorem fdPres_setA (v : UInt8) : FdPres (setA v) := fun _ => ⟨rfl, rfl, rfl⟩
private theorem fdPres_setX (v : UInt8) : FdPres (setX v) := fun _ => ⟨rfl, rfl, rfl⟩
private theorem fdPres_setY (v : UInt8) : FdPres (setY v) := fun _ => ⟨rfl, rfl, rfl⟩
private theorem fdPres_adc (m : UInt8) : FdPres (adc m) := fun _ => ⟨rfl, rfl, rfl⟩
private theorem fdPres_cmp (r m : UInt8) : FdPres (cmp r m) := fun _ => ⟨rfl, rfl, rfl⟩

private theorem exec_pres_frozen_dma_pure (mn : Mn)
    (hoff : OfficialMn mn = true) (hnb : mn ≠ .BRK) (hnj : mn ≠ .JAM) (hnt : mn ≠ .TSX)
    (hnw : writesNonStackMemB mn = false) (hnbr : BranchMn mn = false)
    (hpha : mn ≠ .PHA) (hphp : mn ≠ .PHP) (hjsr : mn ≠ .JSR)
    (hpla : mn ≠ .PLA) (hplp : mn ≠ .PLP) (hrts : mn ≠ .RTS) (hrti : mn ≠ .RTI)
    (s : Nes) :
    ((exec mn).run s).2.frozen = s.frozen ∧
    ((exec mn).run s).2.dmaPending = s.dmaPending ∧
    ((exec mn).run s).2.dmaPage = s.dmaPage := by
  unfold exec
  refine fdPres_bind fdPres_get (fun rm => ?_) s
  cases mn
  all_goals first
    | exact absurd hoff (by decide)
    | exact absurd hnw (by decide)
    | exact absurd hnbr (by decide)
    | exact absurd rfl hnb
    | exact absurd rfl hnj
    | exact absurd rfl hnt
    | exact absurd rfl hpha
    | exact absurd rfl hphp
    | exact absurd rfl hjsr
    | exact absurd rfl hpla
    | exact absurd rfl hplp
    | exact absurd rfl hrts
    | exact absurd rfl hrti
    | exact fdPres_setA _
    | exact fdPres_setX _
    | exact fdPres_setY _
    | exact fdPres_adc _
    | exact fdPres_modP _
    | exact fdPres_pure _
    | exact fun _ => ⟨rfl, rfl, rfl⟩
    | exact fdPres_bind fdPres_get fun _ => first
        | exact fdPres_setA _ | exact fdPres_setX _ | exact fdPres_setY _ | exact fdPres_cmp _ _

private theorem w_add_u8_ne_4014_4015 (w : UInt16) (i : UInt8)
    (h : w.toNat + 255 < 0x4014 ∨ 0x4015 < w.toNat) :
    w + i.toUInt16 ≠ 0x4014 ∧ w + i.toUInt16 ≠ 0x4015 := by
  have hi := i.toNat_lt
  have hw := w.toNat_lt
  have h4 : (0x4014 : UInt16).toNat = 16404 := rfl
  have h5 : (0x4015 : UInt16).toNat = 16405 := rfl
  by_cases hov : w.toNat + i.toNat < 65536
  · constructor <;> intro heq <;> have hn := congrArg UInt16.toNat heq <;>
      rw [UInt16.toNat_add, UInt8.toNat_toUInt16] at hn <;>
      change (w.toNat + i.toNat) % 65536 = _ at hn <;>
      first | (rw [h4] at hn; omega) | (rw [h5] at hn; omega)
  · constructor <;> intro heq <;> have hn := congrArg UInt16.toNat heq <;>
      rw [UInt16.toNat_add, UInt8.toNat_toUInt16] at hn <;>
      change (w.toNat + i.toNat) % 65536 = _ at hn <;>
      first | (rw [h4] at hn; omega) | (rw [h5] at hn; omega)

private theorem ne_4014_4015_of_lt_256 {a : UInt16} (hlt : a.toNat < 256) :
    a ≠ 0x4014 ∧ a ≠ 0x4015 :=
  ⟨(by intro h; rw [h] at hlt; cases (by decide : ¬ (0x4014 : UInt16).toNat < 256) hlt),
   (by intro h; rw [h] at hlt; cases (by decide : ¬ (0x4015 : UInt16).toNat < 256) hlt)⟩

private theorem mn_beq_eq {a b : Mn} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem apu_write_safe_step (n s0 s1 : Nes) (h : StackClosureInv n)
    (hs : ReducedStepSide n)
    (hs0 : s0 = (fetch.run n).2) (hs1 : s1 = ((addr (staticMode n.pc)).run s0).2)
    (hw : writesNonStackMemB (staticMn n.pc) = true) :
    (s1.ta ≠ 0x4014 ∨ (staticMn n.pc = .STA ∧ n.pc = 0x80B3 ∧ s1.a = 0x02)) ∧
    (s1.ta ≠ 0x4015 ∨
      ((staticMn n.pc = .STA ∧ (s1.a &&& 0x10 != 0) = false) ∨
       (staticMn n.pc = .STX ∧ (s1.x &&& 0x10 != 0) = false))) := by
  rcases h with ⟨hsi, _, hloc, k, d, ct, fs, hwf, _⟩
  have hst := nodeStaticOk_of_shape hwf.1 hwf.2.1
  have hnin := nonIrq_shape_mem_nonIrqShapePcs hwf.1 hwf.2.1
  have hcert := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp apuDmaWritesCert_true).2 n.pc hnin
  dsimp only at hcert
  rw [hw] at hcert
  simp only [↓reduceIte] at hcert
  have hprg := hsi.1
  have hsz := hsi.2.1
  have hpc := hst.1
  have hend := hst.2.1
  have hs1_a : s1.a = n.a := by rw [hs1, addr_run_a, hs0, fetch_run_a]
  have hs1_x : s1.x = n.x := by rw [hs1, addr_run_x, hs0, fetch_run_x]
  have hwm : writesMemMn (staticMn n.pc) = true := by
    rw [writesMemMn_iff_writesNonStackMemB _ hst.2.2.2.2.1, hw]
  rcases static_writesMem_mode_cases' n hsi hwm with
    hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
  · have hta : s1.ta = (romByteAt (n.pc + 1)).toUInt16 := by
      rw [hs1, hs0, hm]; exact postFetch_addr_zpw_ta n hprg hpc (by simpa [hm] using hend)
    have hlt : s1.ta.toNat < 256 := by
      rw [hta, UInt8.toNat_toUInt16]; exact (romByteAt (n.pc + 1)).toNat_lt
    have hne := ne_4014_4015_of_lt_256 hlt
    exact ⟨Or.inl hne.1, Or.inl hne.2⟩
  · have hta : s1.ta = (romByteAt (n.pc + 1)).toUInt16 := by
      rw [hs1, hs0, hm]; exact postFetch_addr_zpr_ta n hprg hpc (by simpa [hm] using hend)
    have hlt : s1.ta.toNat < 256 := by
      rw [hta, UInt8.toNat_toUInt16]; exact (romByteAt (n.pc + 1)).toNat_lt
    have hne := ne_4014_4015_of_lt_256 hlt
    exact ⟨Or.inl hne.1, Or.inl hne.2⟩
  · have hta : s1.ta = (romByteAt (n.pc + 1) + n.x).toUInt16 := by
      rw [hs1, hs0, hm]; exact postFetch_addr_zxw_ta n hprg hpc (by simpa [hm] using hend)
    have hlt : s1.ta.toNat < 256 := by
      rw [hta, UInt8.toNat_toUInt16]; exact (romByteAt (n.pc + 1) + n.x).toNat_lt
    have hne := ne_4014_4015_of_lt_256 hlt
    exact ⟨Or.inl hne.1, Or.inl hne.2⟩
  · have hta : s1.ta = (romByteAt (n.pc + 1) + n.x).toUInt16 := by
      rw [hs1, hs0, hm]; exact postFetch_addr_zxr_ta n hprg hpc (by simpa [hm] using hend)
    have hlt : s1.ta.toNat < 256 := by
      rw [hta, UInt8.toNat_toUInt16]; exact (romByteAt (n.pc + 1) + n.x).toNat_lt
    have hne := ne_4014_4015_of_lt_256 hlt
    exact ⟨Or.inl hne.1, Or.inl hne.2⟩
  · have hta : s1.ta = (romByteAt (n.pc + 1) + n.y).toUInt16 := by
      rw [hs1, hs0, hm]; exact postFetch_addr_zyw_ta n hprg hpc (by simpa [hm] using hend)
    have hlt : s1.ta.toNat < 256 := by
      rw [hta, UInt8.toNat_toUInt16]; exact (romByteAt (n.pc + 1) + n.y).toNat_lt
    have hne := ne_4014_4015_of_lt_256 hlt
    exact ⟨Or.inl hne.1, Or.inl hne.2⟩
  · have hta : s1.ta = romWordAt (n.pc + 1) := by
      rw [hs1, hs0, hm]; exact postFetch_addr_abw_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm] at hcert
    dsimp only at hcert
    split at hcert
    · simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
        decide_eq_true_eq] at hcert
      rcases hcert with ⟨hc14, hc15⟩
      constructor
      · rcases hc14 with hne | ⟨hpc80, hsta⟩
        · exact Or.inl (by rw [hta]; exact hne)
        · exact Or.inr ⟨mn_beq_eq hsta, hpc80, by rw [hs1_a]; exact hloc.2.2.1 hpc80⟩
      · rcases hc15 with hne | ⟨hmem, hmn2⟩
        · exact Or.inl (by rw [hta]; exact hne)
        · have hc_mem : n.pc ∈ ([0x803E, 0xF2E0, 0xF2FF, 0xF30A, 0xF335, 0xF732, 0xF737] : List UInt16) ∨
              n.pc ∈ ([0xF4AD, 0xF4B2, 0xF573, 0xF578] : List UInt16) ∨ n.pc = 0xF2D5 := by
            simp only [w4015DirectSites, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;>
              rw [hp] <;> decide
          right
          rcases hmn2 with hsta | hstx
          · left; refine ⟨mn_beq_eq hsta, ?_⟩
            rw [hs1_a]
            have ha0 : (n.a &&& 0x10) = 0 := by
              rcases hc_mem with h1 | h2 | h3
              · exact hloc.2.2.2.1 h1
              · exfalso
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                have hm_x : staticMn n.pc = .STX := by
                  rcases h2 with hp | hp | hp | hp <;> rw [hp] <;> exact mn_beq_eq (by decide)
                rw [mn_beq_eq hsta] at hm_x; cases hm_x
              · rw [hloc.2.2.2.2.2.2.1 h3]; decide
            simp [ha0]
          · right; refine ⟨mn_beq_eq hstx, ?_⟩
            rw [hs1_x]
            have hmemx : n.pc ∈ ([0xF4AD, 0xF4B2, 0xF573, 0xF578] : List UInt16) := by
              rcases hc_mem with h1 | h2 | h3
              · exfalso
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
                have hm_a : staticMn n.pc = .STA := by
                  rcases h1 with hp | hp | hp | hp | hp | hp | hp <;> rw [hp] <;> exact mn_beq_eq (by decide)
                rw [mn_beq_eq hstx] at hm_a; cases hm_a
              · exact h2
              · exfalso
                have hm_a : staticMn n.pc = .STA := by rw [h3]; exact mn_beq_eq (by decide)
                rw [mn_beq_eq hstx] at hm_a; cases hm_a
            have hx0 := hloc.2.2.2.2.1 hmemx
            simp [hx0]
    · simp only [Bool.and_eq_true, bne_iff_ne] at hcert
      exact ⟨Or.inl (by rw [hta]; exact hcert.1), Or.inl (by rw [hta]; exact hcert.2)⟩
  · have hta : s1.ta = romWordAt (n.pc + 1) := by
      rw [hs1, hs0, hm]; exact postFetch_addr_abr_ta n hprg hpc (by simpa [hm] using hend)
    rw [hm] at hcert
    dsimp only at hcert
    split at hcert
    · rename_i hstmn
      exfalso
      have hop_cert : (List.range 256).all (fun i =>
          let p := opTable[i]!; !(p.1 == .STA || p.1 == .STX || p.1 == .STY) || p.2 != .abr) = true := by
        native_decide
      have hi := List.all_eq_true.mp hop_cert (romByteAt n.pc).toNat
        (List.mem_range.mpr (romByteAt n.pc).toNat_lt)
      change (!(staticMn n.pc == .STA || staticMn n.pc == .STX || staticMn n.pc == .STY) ||
        staticMode n.pc != .abr) = true at hi
      rw [hstmn, hm] at hi
      exact absurd hi (by decide)
    · simp only [Bool.and_eq_true, bne_iff_ne] at hcert
      exact ⟨Or.inl (by rw [hta]; exact hcert.1), Or.inl (by rw [hta]; exact hcert.2)⟩
  · have hta : s1.ta = romWordAt (n.pc + 1) + n.x.toUInt16 := by
      rw [hs1, hs0, hm]
      exact postFetch_addr_absX_ta n .axw (Or.inl rfl) hprg hpc (by simpa [hm] using hend)
    rw [hm] at hcert; dsimp only at hcert
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with hrng | ⟨⟨hmem, _⟩, hlt8⟩
    · have hne := w_add_u8_ne_4014_4015 (romWordAt (n.pc + 1)) n.x hrng
      rw [← hta] at hne; exact ⟨Or.inl hne.1, Or.inl hne.2⟩
    · have hx := hloc.2.2.2.2.2.2.2.2.2.1 hmem
      have hxle : n.x.toNat ≤ 8 := by rcases hx with hx | hx | hx <;> rw [hx] <;> decide
      have hsum : s1.ta.toNat < 0x4014 := by
        rw [hta, UInt16.toNat_add, UInt8.toNat_toUInt16]
        have := (romWordAt (n.pc + 1)).toNat_lt
        change ((romWordAt (n.pc + 1)).toNat + n.x.toNat) % 65536 < 16404
        omega
      exact ⟨Or.inl (fun h => by rw [h] at hsum; cases (by decide : ¬ (0x4014 : UInt16).toNat < 0x4014) hsum),
             Or.inl (fun h => by rw [h] at hsum; cases (by decide : ¬ (0x4015 : UInt16).toNat < 0x4014) hsum)⟩
  · have hta : s1.ta = romWordAt (n.pc + 1) + n.x.toUInt16 := by
      rw [hs1, hs0, hm]
      exact postFetch_addr_absX_ta n .axm (Or.inr (Or.inr rfl)) hprg hpc (by simpa [hm] using hend)
    rw [hm] at hcert; dsimp only at hcert
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with hrng | ⟨⟨hmem, _⟩, hlt8⟩
    · have hne := w_add_u8_ne_4014_4015 (romWordAt (n.pc + 1)) n.x hrng
      rw [← hta] at hne; exact ⟨Or.inl hne.1, Or.inl hne.2⟩
    · have hx := hloc.2.2.2.2.2.2.2.2.2.1 hmem
      have hxle : n.x.toNat ≤ 8 := by rcases hx with hx | hx | hx <;> rw [hx] <;> decide
      have hsum : s1.ta.toNat < 0x4014 := by
        rw [hta, UInt16.toNat_add, UInt8.toNat_toUInt16]
        have := (romWordAt (n.pc + 1)).toNat_lt
        change ((romWordAt (n.pc + 1)).toNat + n.x.toNat) % 65536 < 16404
        omega
      exact ⟨Or.inl (fun h => by rw [h] at hsum; cases (by decide : ¬ (0x4014 : UInt16).toNat < 0x4014) hsum),
             Or.inl (fun h => by rw [h] at hsum; cases (by decide : ¬ (0x4015 : UInt16).toNat < 0x4014) hsum)⟩
  · have hta : s1.ta = romWordAt (n.pc + 1) + n.y.toUInt16 := by
      rw [hs1, hs0, hm]
      exact postFetch_addr_absY_ta n .ayw (Or.inl rfl) hprg hpc (by simpa [hm] using hend)
    rw [hm] at hcert; dsimp only at hcert
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hcert
    have hne := w_add_u8_ne_4014_4015 (romWordAt (n.pc + 1)) n.y hcert
    rw [← hta] at hne; exact ⟨Or.inl hne.1, Or.inl hne.2⟩
  · have hta : s1.ta = iyTarget n := by
      rw [hs1, hs0, hm]
      exact postFetch_addr_iy_ta n .iyw (Or.inl rfl) hprg hsz hpc (by simpa [hm] using hend)
    have hmem : n.pc ∈ highStackIywSites := by
      rw [← highStack_iyw_exact]
      exact List.mem_filter.mpr ⟨hnin, by simp [isIndirectWrite, hwm, hm]⟩
    have hres := hs.2.2.1.1 hmem
    rw [hta]
    exact ⟨Or.inl hres.2.1, Or.inl hres.2.2.1⟩
  · exfalso
    have hfilt := iyr_census_props.2.2.2.1
    have hmem : n.pc ∈ nonIrqShapePcs.filter (fun pc => staticMode pc == .ixr || staticMode pc == .ixw || staticMode pc == .iym) :=
      List.mem_filter.mpr ⟨hnin, by rw [hm]; decide⟩
    rw [hfilt] at hmem
    cases hmem

private theorem pcM_congr {α : Type} (δ : UInt16) {η : UInt16} {f : M α}
    (hδ : δ = η) (hf : PcM δ f) : PcM η f :=
  hδ ▸ hf

private theorem pcM_ite {α : Type} {c : Prop} [Decidable c] {δ : UInt16} {f g : M α}
    (hf : PcM δ f) (hg : PcM δ g) : PcM δ (if c then f else g) := by
  split <;> assumption

private theorem pcM_getRaw {α : Type} {δ : UInt16} (g : Nes → M α) (hg : ∀ s, PcM δ (g s)) :
    PcM δ (MonadState.get >>= g) :=
  pcM_congr (0 + δ) (UInt16.zero_add δ) (PcM.bind PcM.get hg)

private theorem mAbsIdx_pcM (i : UInt8) (fix : Bool) : PcM 2 (mAbsIdx i fix) := by
  unfold mAbsIdx
  exact pcM_congr _ (by decide)
    (PcM.bind fetch_pcM fun _ => PcM.bind fetch_pcM fun _ => PcM.bind (rdM_pcM _) fun _ =>
      pcM_ite (PcM.bind (setTa_pcM _) fun _ => pcM_ite (rdM_pcM _) (PcM.pure _)) (setTa_pcM _))

private theorem mIxw_pcM : PcM 1 mIxw := by
  unfold mIxw
  exact pcM_congr _ (by decide)
    (PcM.bind fetch_pcM fun _ => PcM.bind (rdM_pcM _) fun _ =>
      pcM_getRaw _ fun _ => PcM.bind (rd_pcM _) fun _ => PcM.bind (rd_pcM _) fun _ => setTa_pcM _)

private theorem mIy_pcM (fix : Bool) : PcM 1 (mIy fix) := by
  unfold mIy
  exact pcM_congr _ (by decide)
    (PcM.bind fetch_pcM fun _ => PcM.bind (rd_pcM _) fun _ =>
      pcM_getRaw _ fun _ => PcM.bind (rd_pcM _) fun _ => PcM.bind (rdM_pcM _) fun _ =>
        pcM_ite (PcM.bind (setTa_pcM _) fun _ => pcM_ite (rdM_pcM _) (PcM.pure _)) (setTa_pcM _))

private theorem mZi_pcM (i : UInt8) : PcM 1 (mZi i) := by
  unfold mZi
  exact pcM_congr _ (by decide)
    (PcM.bind fetch_pcM fun _ => PcM.bind (rdM_pcM _) fun _ => setTa_pcM _)

private theorem addr_pcM (md : Mode) : PcM (modeLength md - 1) (addr md) := by
  cases md <;> unfold addr
  · exact pcM_congr _ (by decide) (PcM.bind mAbw_pcM fun _ => PcM.bind getTa_pcM fun a => rdM_pcM a)
  · exact pcM_congr _ (by decide) mAbw_pcM
  · exact pcM_congr 0 (by decide) (pcM_getRaw _ fun _ => rdM_pcM _)
  · exact pcM_congr _ (by decide) (pcM_getRaw _ fun s => PcM.bind (mAbsIdx_pcM s.x false) fun _ =>
      PcM.bind getTa_pcM fun a => rdM_pcM a)
  · exact pcM_congr _ (by decide) (pcM_getRaw _ fun s => mAbsIdx_pcM s.x true)
  · exact pcM_congr _ (by decide) (pcM_getRaw _ fun s => mAbsIdx_pcM s.x false)
  · exact pcM_congr _ (by decide) (pcM_getRaw _ fun s => PcM.bind (mAbsIdx_pcM s.y false) fun _ =>
      PcM.bind getTa_pcM fun a => rdM_pcM a)
  · exact pcM_congr _ (by decide) (pcM_getRaw _ fun s => mAbsIdx_pcM s.y true)
  · exact pcM_congr _ (by decide) (pcM_getRaw _ fun s => mAbsIdx_pcM s.y false)
  · exact pcM_congr _ (by decide) (PcM.bind fetch_pcM fun v => setRm_pcM v)
  · exact pcM_congr 0 (by decide) (pcM_getRaw _ fun _ => rdM_pcM _)
  · exact pcM_congr _ (by decide) (PcM.bind fetch_pcM fun _ => PcM.bind fetch_pcM fun _ =>
      PcM.bind (rd_pcM _) fun _ => PcM.bind (rd_pcM _) fun _ => setTa_pcM _)
  · exact pcM_congr _ (by decide) (PcM.bind mIxw_pcM fun _ => PcM.bind getTa_pcM fun a => rdM_pcM a)
  · exact pcM_congr _ (by decide) mIxw_pcM
  · exact pcM_congr _ (by decide) (PcM.bind (mIy_pcM false) fun _ => PcM.bind getTa_pcM fun a => rdM_pcM a)
  · exact pcM_congr _ (by decide) (mIy_pcM true)
  · exact pcM_congr _ (by decide) (mIy_pcM false)
  · exact pcM_congr _ (by decide) (PcM.bind fetch_pcM fun b => setTa_pcM _)
  · exact pcM_congr _ (by decide) (PcM.bind fetch_pcM fun z => PcM.bind (setTa_pcM z.toUInt16) fun _ =>
      PcM.bind getTa_pcM fun a => rdM_pcM a)
  · exact pcM_congr _ (by decide) (PcM.bind fetch_pcM fun z => setTa_pcM z.toUInt16)
  · exact pcM_congr _ (by decide) (pcM_getRaw _ fun s => PcM.bind (mZi_pcM s.x) fun _ =>
      PcM.bind getTa_pcM fun a => rdM_pcM a)
  · exact pcM_congr _ (by decide) (pcM_getRaw _ fun s => mZi_pcM s.x)
  · exact pcM_congr _ (by decide) (pcM_getRaw _ fun s => PcM.bind (mZi_pcM s.y) fun _ =>
      PcM.bind getTa_pcM fun a => rdM_pcM a)
  · exact pcM_congr _ (by decide) (pcM_getRaw _ fun s => mZi_pcM s.y)

private theorem postFetch_addr_pc (md : Mode) (n : Nes) :
    ((addr md).run (fetch.run n).2).2.pc = n.pc + modeLength md := by
  rw [addr_pcM md, fetch_run_pc, UInt16.add_assoc]
  congr 1
  cases md <;> rfl

private def SpPres {α : Type} (f : M α) : Prop := ∀ s : Nes, (f.run s).2.s = s.s
private theorem spPres_pure {α : Type} (a : α) : SpPres (Pure.pure a : M α) := fun _ => rfl
private theorem spPres_get : SpPres (MonadState.get : M Nes) := fun _ => rfl
private theorem spPres_setTa (a : UInt16) : SpPres (setTa a) := fun _ => rfl
private theorem spPres_setRm (v : UInt8) : SpPres (setRm v) := fun _ => rfl
private theorem spPres_getTa : SpPres getTa := fun _ => rfl
private theorem spPres_bind {α β : Type} {f : M α} {g : α → M β}
    (hf : SpPres f) (hg : ∀ a, SpPres (g a)) : SpPres (f >>= g) := fun s =>
  (hg _ _).trans (hf s)
private theorem spPres_getRaw {α : Type} (g : Nes → M α) (hg : ∀ s, SpPres (g s)) :
    SpPres (MonadState.get >>= g) := spPres_bind spPres_get hg
private theorem spPres_ite {α : Type} {c : Prop} [Decidable c] {f g : M α}
    (hf : SpPres f) (hg : SpPres g) : SpPres (if c then f else g) := by
  split <;> assumption
private theorem spPres_rd (a : UInt16) : SpPres (rd a) := fun s => rd_run_s s a
private theorem spPres_rdM (a : UInt16) : SpPres (rdM a) := spPres_bind (spPres_rd a) fun _ => spPres_setRm _
private theorem spPres_fetch : SpPres fetch := fun s => fetch_run_s s
private theorem spPres_mAbw : SpPres mAbw :=
  spPres_bind spPres_fetch fun _ => spPres_bind spPres_fetch fun _ => spPres_setTa _
private theorem spPres_mAbsIdx (i : UInt8) (fix : Bool) : SpPres (mAbsIdx i fix) :=
  spPres_bind spPres_fetch fun _ => spPres_bind spPres_fetch fun _ =>
    spPres_bind (spPres_rdM _) fun _ =>
      spPres_ite (spPres_bind (spPres_setTa _) fun _ => spPres_ite (spPres_rdM _) (spPres_pure _)) (spPres_setTa _)
private theorem spPres_mIxw : SpPres mIxw :=
  spPres_bind spPres_fetch fun _ => spPres_bind (spPres_rdM _) fun _ =>
    spPres_getRaw _ fun _ => spPres_bind (spPres_rd _) fun _ => spPres_bind (spPres_rd _) fun _ => spPres_setTa _
private theorem spPres_mIy (fix : Bool) : SpPres (mIy fix) :=
  spPres_bind spPres_fetch fun _ => spPres_bind (spPres_rd _) fun _ =>
    spPres_getRaw _ fun _ => spPres_bind (spPres_rd _) fun _ => spPres_bind (spPres_rdM _) fun _ =>
      spPres_ite (spPres_bind (spPres_setTa _) fun _ => spPres_ite (spPres_rdM _) (spPres_pure _)) (spPres_setTa _)
private theorem spPres_mZi (i : UInt8) : SpPres (mZi i) :=
  spPres_bind spPres_fetch fun _ => spPres_bind (spPres_rdM _) fun _ => spPres_setTa _

private theorem addr_run_s (md : Mode) (s : Nes) : ((addr md).run s).2.s = s.s := by
  have hp : SpPres (addr md) := by
    cases md <;> unfold addr
    · exact spPres_bind spPres_mAbw fun _ => spPres_bind spPres_getTa spPres_rdM
    · exact spPres_mAbw
    · exact spPres_getRaw _ fun _ => spPres_rdM _
    · exact spPres_getRaw _ fun n => spPres_bind (spPres_mAbsIdx n.x false) fun _ =>
        spPres_bind spPres_getTa spPres_rdM
    · exact spPres_getRaw _ fun n => spPres_mAbsIdx n.x true
    · exact spPres_getRaw _ fun n => spPres_mAbsIdx n.x false
    · exact spPres_getRaw _ fun n => spPres_bind (spPres_mAbsIdx n.y false) fun _ =>
        spPres_bind spPres_getTa spPres_rdM
    · exact spPres_getRaw _ fun n => spPres_mAbsIdx n.y true
    · exact spPres_getRaw _ fun n => spPres_mAbsIdx n.y false
    · exact spPres_bind spPres_fetch spPres_setRm
    · exact spPres_getRaw _ fun _ => spPres_rdM _
    · exact spPres_bind spPres_fetch fun _ => spPres_bind spPres_fetch fun _ =>
        spPres_bind (spPres_rd _) fun _ => spPres_bind (spPres_rd _) fun _ => spPres_setTa _
    · exact spPres_bind spPres_mIxw fun _ => spPres_bind spPres_getTa spPres_rdM
    · exact spPres_mIxw
    · exact spPres_bind (spPres_mIy false) fun _ => spPres_bind spPres_getTa spPres_rdM
    · exact spPres_mIy true
    · exact spPres_mIy false
    · exact spPres_bind spPres_fetch fun _ => spPres_setTa _
    · exact spPres_bind spPres_fetch fun _ => spPres_bind (spPres_setTa _) fun _ =>
        spPres_bind spPres_getTa spPres_rdM
    · exact spPres_bind spPres_fetch fun _ => spPres_setTa _
    · exact spPres_getRaw _ fun n => spPres_bind (spPres_mZi n.x) fun _ =>
        spPres_bind spPres_getTa spPres_rdM
    · exact spPres_getRaw _ fun n => spPres_mZi n.x
    · exact spPres_getRaw _ fun n => spPres_bind (spPres_mZi n.y) fun _ =>
        spPres_bind spPres_getTa spPres_rdM
    · exact spPres_getRaw _ fun n => spPres_mZi n.y
  exact hp s

private def InvSPc (s : Nes) : Prop :=
  s.frozen = false ∧ DmaSafeInv s ∧ 0x8000 ≤ s.pc

private theorem invSPc_rd_pc (a : UInt16) (ha : 0x8000 ≤ a)
    (s : Nes) (hs : InvSPc s) : InvSPc ((rd a).run s).2 := by
  have h := invS_rd a (pc_ne_4015_of_ge_8000 ha) s ⟨hs.1, hs.2.1⟩
  exact ⟨h.1, h.2, by change (busRead s a).1.pc ≥ 0x8000; rw [busRead_pc]; exact hs.2.2⟩

private theorem invSPc_rd_stack (x : UInt8)
    (s : Nes) (hs : InvSPc s) : InvSPc ((rd (stackAddr x)).run s).2 := by
  have h := invS_rd (stackAddr x) (stackAddr_ne_4015 x) s ⟨hs.1, hs.2.1⟩
  exact ⟨h.1, h.2, by change (busRead s (stackAddr x)).1.pc ≥ 0x8000; rw [busRead_pc]; exact hs.2.2⟩

private theorem invSPc_push (v : UInt8)
    (s : Nes) (hs : InvSPc s) : InvSPc ((push v).run s).2 := by
  have h := invS_push v s ⟨hs.1, hs.2.1⟩
  refine ⟨h.1, h.2, ?_⟩
  rw [push_run, rawWrite_pc]
  exact hs.2.2

private theorem invSPc_modP (f : UInt8 → UInt8)
    (s : Nes) (hs : InvSPc s) : InvSPc ((modP f).run s).2 := hs

private theorem invSPc_bind {α β : Type} {f : M α} {g : α → M β}
    (hf : ∀ s, InvSPc s → InvSPc (f.run s).2)
    (hg : ∀ a s, InvSPc s → InvSPc ((g a).run s).2)
    (s : Nes) (hs : InvSPc s) : InvSPc ((f >>= g).run s).2 :=
  hg _ _ (hf s hs)

private theorem invSPc_get {α : Type} (g : Nes → M α)
    (hg : ∀ m, InvSPc m → ∀ s, InvSPc s → InvSPc ((g m).run s).2)
    (s : Nes) (hs : InvSPc s) : InvSPc ((MonadState.get >>= g).run s).2 :=
  hg s hs s hs

private theorem invSPc_pullS {α : Type} (g : UInt16 → M α)
    (hg : ∀ x : UInt8, ∀ s, InvSPc s → InvSPc ((g (stackAddr x)).run s).2)
    (s : Nes) (hs : InvSPc s) : InvSPc ((pullS >>= g).run s).2 :=
  hg (s.s + 1) _ hs

private theorem invSPc_ite {α : Type} {c : Prop} [Decidable c] {t e : M α}
    (ht : ∀ s, InvSPc s → InvSPc (t.run s).2)
    (he : ∀ s, InvSPc s → InvSPc (e.run s).2)
    (s : Nes) (hs : InvSPc s) : InvSPc ((if c then t else e).run s).2 := by
  split
  · exact ht s hs
  · exact he s hs

private theorem invS_bind_invSPc {α β : Type} {f : M α} {g : α → M β}
    (hf : ∀ s, InvSPc s → InvSPc (f.run s).2)
    (hg : ∀ a s, InvSPc s → InvS ((g a).run s).2)
    (s : Nes) (hs : InvSPc s) : InvS ((f >>= g).run s).2 :=
  hg _ _ (hf s hs)

private theorem run_get_bind {α : Type} (f : Nes → M α) (s : Nes) :
    ((get >>= f).run s) = (f s).run s := by
  rw [StateT.run_bind, bindId]; rfl

private theorem run_pullS_bind {α : Type} (f : UInt16 → M α) (s : Nes) :
    ((pullS >>= f).run s) = (f (stackAddr (s.s + 1))).run { s with s := s.s + 1 } := by
  rw [StateT.run_bind, bindId]; rfl

private theorem invS_pla (s : Nes) (hs : InvSPc s) :
    InvS ((exec .PLA).run s).2 := by
  unfold exec
  rw [run_get_bind, run_pullS_bind, run_get_bind]
  refine invS_bind_invSPc (invSPc_rd_pc _ hs.2.2) (fun _ m2 hm2 => ?_) _ hs
  refine invS_bind_invSPc (invSPc_rd_stack _) (fun _ m3 hm3 => ?_) _ hm2
  simp only [setA, setNZ, setFlag, StateT.run_modify]
  exact ⟨hm3.1, hm3.2.1⟩

private theorem invS_plp (s : Nes) (hs : InvSPc s) :
    InvS ((exec .PLP).run s).2 := by
  unfold exec
  rw [run_get_bind, run_pullS_bind, run_get_bind]
  refine invS_bind_invSPc (invSPc_rd_pc _ hs.2.2) (fun _ m2 hm2 => ?_) _ hs
  refine invS_bind_invSPc (invSPc_rd_stack _) (fun _ m3 hm3 => ?_) _ hm2
  simp only [modP, StateT.run_modify]
  exact ⟨hm3.1, hm3.2.1⟩

private theorem invS_rts (s : Nes) (hs : InvSPc s) :
    InvS ((exec .RTS).run s).2 := by
  unfold exec
  rw [run_get_bind, run_pullS_bind, run_get_bind]
  refine invS_bind_invSPc (invSPc_rd_pc _ hs.2.2) (fun _ m2 hm2 => ?_) _ hs
  rw [run_get_bind]
  refine invS_bind_invSPc (invSPc_rd_pc _ hm2.2.2) (fun _ m3 hm3 => ?_) _ hm2
  refine invS_bind_invSPc (invSPc_rd_stack _) (fun _ m4 hm4 => ?_) _ hm3
  rw [run_pullS_bind]
  refine invS_bind_invSPc (invSPc_rd_stack _) (fun _ m5 hm5 => ?_) _ hm4
  rw [StateT.run_modify]
  exact ⟨hm5.1, hm5.2.1⟩

private theorem invS_rti (s : Nes) (hs : InvSPc s) :
    InvS ((exec .RTI).run s).2 := by
  unfold exec
  rw [run_get_bind, run_pullS_bind, run_get_bind]
  refine invS_bind_invSPc (invSPc_rd_pc _ hs.2.2) (fun _ m2 hm2 => ?_) _ hs
  refine invS_bind_invSPc (invSPc_rd_stack _) (fun _ m3 hm3 => ?_) _ hm2
  rw [StateT.run_bind, bindId]
  have hm3' : InvSPc ((modP (fun _ => _)).run m3).2 := hm3
  rw [run_pullS_bind]
  refine invS_bind_invSPc (invSPc_rd_stack _) (fun _ m4 hm4 => ?_) _ hm3'
  rw [run_pullS_bind]
  refine invS_bind_invSPc (invSPc_rd_stack _) (fun _ m5 hm5 => ?_) _ hm4
  rw [StateT.run_modify]
  exact ⟨hm5.1, hm5.2.1⟩

private theorem exec_safe_step_rest (mn : Mn)
    (hoff : OfficialMn mn = true) (hnb : mn ≠ .BRK) (hnj : mn ≠ .JAM) (hnt : mn ≠ .TSX)
    (hnw : writesNonStackMemB mn = false) (hnbr : BranchMn mn = false)
    (s1 : Nes) (hs1 : InvSPc s1) :
    InvS ((exec mn).run s1).2 := by
  by_cases hpha : mn = .PHA
  · rw [hpha]; unfold exec
    rw [run_get_bind, run_get_bind]
    have hp := invSPc_push s1.a s1 hs1
    exact ⟨hp.1, hp.2.1⟩
  · by_cases hphp : mn = .PHP
    · rw [hphp]; unfold exec
      rw [run_get_bind, run_get_bind]
      have hp := invSPc_push (s1.p ||| Flag.B ||| Flag.U) s1 hs1
      exact ⟨hp.1, hp.2.1⟩
    · by_cases hjsr : mn = .JSR
      · rw [hjsr]; unfold exec
        rw [run_get_bind, run_get_bind]
        refine invS_bind_invSPc (invSPc_rd_pc _ hs1.2.2) (fun _ m2 hm2 => ?_) _ hs1
        rw [run_get_bind]
        refine invS_bind_invSPc (invSPc_push _) (fun _ m3 hm3 => ?_) _ hm2
        refine invS_bind_invSPc (invSPc_push _) (fun _ m4 hm4 => ?_) _ hm3
        rw [StateT.run_modify]
        exact ⟨hm4.1, hm4.2.1⟩
      · by_cases hpla : mn = .PLA
        · rw [hpla]; exact invS_pla s1 hs1
        · by_cases hplp : mn = .PLP
          · rw [hplp]; exact invS_plp s1 hs1
          · by_cases hrts : mn = .RTS
            · rw [hrts]; exact invS_rts s1 hs1
            · by_cases hrti : mn = .RTI
              · rw [hrti]; exact invS_rti s1 hs1
              · have hp := exec_pres_frozen_dma_pure mn hoff hnb hnj hnt hnw hnbr
                  hpha hphp hjsr hpla hplp hrts hrti s1
                refine ⟨hp.1.trans hs1.1, ?_⟩
                intro hdp
                rw [hp.2.1] at hdp
                rw [hp.2.2]
                exact hs1.2.1 hdp

private theorem exec_sta_run (s : Nes) : ((exec .STA).run s).2 = rawWrite s s.ta s.a := by
  simp only [exec, getTa, wr, StateT.run_bind, StateT.run_get, StateT.run_modify,
    StateT.run_pure, bindId, pureId]

private theorem exec_stx_run (s : Nes) : ((exec .STX).run s).2 = rawWrite s s.ta s.x := by
  simp only [exec, getTa, wr, StateT.run_bind, StateT.run_get, StateT.run_modify,
    StateT.run_pure, bindId, pureId]

private theorem exec_sty_run (s : Nes) : ((exec .STY).run s).2 = rawWrite s s.ta s.y := by
  simp only [exec, getTa, wr, StateT.run_bind, StateT.run_get, StateT.run_modify,
    StateT.run_pure, bindId, pureId]

private theorem exec_safe_step (n : Nes) (h : StackClosureInv n) (hs : ReducedStepSide n) :
    let s1 := ((addr (staticMode n.pc)).run (fetch.run n).2).2
    let s2 := ((exec (staticMn n.pc)).run s1).2
    s2.frozen = false ∧ DmaSafeInv s2 := by
  have had := addr_safe_step n h hs
  obtain ⟨s0, hs0⟩ : ∃ s0, (fetch.run n).2 = s0 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr (staticMode n.pc)).run s0).2 = s1 := ⟨_, rfl⟩
  dsimp only
  dsimp only at had
  rw [hs0, hs1] at had ⊢
  have hinvs1 : InvS s1 := ⟨had.1, fun hp => by rw [hp] at had; cases had.2⟩
  have hcopy := h
  rcases hcopy with ⟨hsi, _, _, k, d, ct, fs, hwf, _⟩
  have hst := nodeStaticOk_of_shape hwf.1 hwf.2.1
  have hs1_pc : s1.pc = n.pc + modeLength (staticMode n.pc) := by
    rw [← hs1, ← hs0]; exact postFetch_addr_pc (staticMode n.pc) n
  by_cases hw : writesNonStackMemB (staticMn n.pc) = true
  · have hwa := apu_write_safe_step n s0 s1 h hs hs0.symm hs1.symm hw
    cases hmn : staticMn n.pc with
    | STA =>
      rw [exec_sta_run]
      refine ⟨?_, ?_⟩
      · have hsafe15 : s1.ta ≠ 0x4015 ∨ (s1.a &&& 0x10 != 0) = false := by
          rcases hwa.2 with hne | ⟨_, ha⟩ | ⟨hbad, _⟩
          · exact Or.inl hne
          · exact Or.inr ha
          · rw [hmn] at hbad; cases hbad
        exact (rawWrite_frozen_safe s1 s1.ta s1.a hsafe15).trans hinvs1.1
      · refine rawWrite_dmaSafe s1 s1.ta s1.a hinvs1.2 ?_
        intro h14
        rcases hwa.1 with hne | ⟨_, _, ha⟩
        · exact absurd h14 hne
        · rw [ha]; decide
    | STX =>
      rw [exec_stx_run]
      refine ⟨?_, ?_⟩
      · have hsafe15 : s1.ta ≠ 0x4015 ∨ (s1.x &&& 0x10 != 0) = false := by
          rcases hwa.2 with hne | ⟨hbad, _⟩ | ⟨_, hx⟩
          · exact Or.inl hne
          · rw [hmn] at hbad; cases hbad
          · exact Or.inr hx
        exact (rawWrite_frozen_safe s1 s1.ta s1.x hsafe15).trans hinvs1.1
      · refine rawWrite_dmaSafe s1 s1.ta s1.x hinvs1.2 ?_
        intro h14
        rcases hwa.1 with hne | ⟨hbad, _⟩
        · exact absurd h14 hne
        · rw [hmn] at hbad; cases hbad
    | STY =>
      rw [exec_sty_run]
      have hne14 : s1.ta ≠ 0x4014 := by
        rcases hwa.1 with hne | ⟨hbad, _⟩
        · exact hne
        · rw [hmn] at hbad; cases hbad
      have hne15 : s1.ta ≠ 0x4015 := by
        rcases hwa.2 with hne | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact hne
        · rw [hmn] at hbad; cases hbad
        · rw [hmn] at hbad; cases hbad
      exact ⟨(rawWrite_frozen_safe s1 s1.ta s1.y (Or.inl hne15)).trans hinvs1.1,
             rawWrite_dmaSafe s1 s1.ta s1.y hinvs1.2 (fun h14 => absurd h14 hne14)⟩
    | ASL | LSR | ROL | ROR | INC | DEC =>
      have hne14 : s1.ta ≠ 0x4014 := by
        rcases hwa.1 with hne | ⟨hbad, _⟩
        · exact hne
        · rw [hmn] at hbad; cases hbad
      have hne15 : s1.ta ≠ 0x4015 := by
        rcases hwa.2 with hne | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact hne
        · rw [hmn] at hbad; cases hbad
        · rw [hmn] at hbad; cases hbad
      all_goals
        unfold exec
        rw [run_get_bind]
        exact invS_rmw _ s1 hinvs1 hne14 hne15
    | _ =>
      rw [hmn] at hw
      exact absurd hw (by decide)
  · have hnw : writesNonStackMemB (staticMn n.pc) = false := Bool.eq_false_iff.mpr hw
    have hpc1 : 0x8000 ≤ s1.pc := by
      rw [hs1_pc]
      have hlen : 0x8000 ≤ n.pc.toNat := UInt16.le_iff_toNat_le.mp hst.1
      have hlt : n.pc.toNat + (modeLength (staticMode n.pc)).toNat < 0x10000 := hst.2.1
      rw [UInt16.le_iff_toNat_le, UInt16.toNat_add]
      have hm1 := (modeLength (staticMode n.pc)).toNat_lt
      change 32768 ≤ (n.pc.toNat + (modeLength (staticMode n.pc)).toNat) % 65536
      omega
    by_cases hbr : BranchMn (staticMn n.pc) = true
    · rw [← hs1, ← hs0, exec_branch _ hbr, hs0, hs1]
      exact invS_branch _ s1 hinvs1 hpc1
    · have hnbr : BranchMn (staticMn n.pc) = false := Bool.eq_false_iff.mpr hbr
      exact exec_safe_step_rest (staticMn n.pc) hst.2.2.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1
        hst.2.2.2.2.2.2.2.1 hnw hnbr s1 ⟨hinvs1.1, hinvs1.2, hpc1⟩

private theorem rawDummy_nmiShould_true (n : Nes) (h : n.nmiShould = true) :
    (rawDummy n).nmiShould = true := by
  unfold rawDummy
  simp only [poll, ppu3pre, Ppu_tick_nmiShould, Bool.or_eq_true]
  left; exact h

private theorem rawRead_nmiShould_true (n : Nes) (a : UInt16) (h : n.nmiShould = true) :
    (rawRead n a).1.nmiShould = true := by
  unfold rawRead
  rcases hrc : readCpu (ppu3pre (apuTick n)) a with ⟨m, v⟩
  change (poll (Ppu.tick { m with openBus := v })).nmiShould = true
  simp only [poll, Ppu_tick_nmiShould, Bool.or_eq_true]
  left
  have hm : m = (readCpu (ppu3pre (apuTick n)) a).1 := by rw [hrc]
  change m.nmiShould = true
  rw [hm, readCpu_nmiShould, ppu3pre, Ppu_tick_nmiShould, Ppu_tick_nmiShould]
  exact h

private theorem rawWrite_nmiShould_true (n : Nes) (a : UInt16) (v : UInt8) (h : n.nmiShould = true) :
    (rawWrite n a v).nmiShould = true := by
  dsimp [rawWrite]
  simp only [poll, Ppu_tick_nmiShould, writeCpu_nmiShould, ppu3pre, Bool.or_eq_true]
  left; exact h

private theorem busRead_nmiShould_true (n : Nes) (a : UInt16) (h : n.nmiShould = true) :
    (busRead n a).1.nmiShould = true :=
  invM_busRead_of
    (invM_dma_of (fun _ hx => hx) rawDummy_nmiShould_true rawRead_nmiShould_true
      (fun m v hm => rawWrite_nmiShould_true m 0x2004 v hm))
    rawRead_nmiShould_true n a h

private def InvSNmi (s : Nes) : Prop :=
  InvSPc s ∧ s.nmiShould = true

private theorem invSNmi_rd_pc (a : UInt16) (ha : 0x8000 ≤ a) (s : Nes) (hs : InvSNmi s) :
    InvSNmi ((rd a).run s).2 :=
  ⟨invSPc_rd_pc a ha s hs.1, busRead_nmiShould_true s a hs.2⟩

private theorem invSNmi_push (v : UInt8) (s : Nes) (hs : InvSNmi s) :
    InvSNmi ((push v).run s).2 :=
  ⟨invSPc_push v s hs.1, by rw [push_run]; exact rawWrite_nmiShould_true _ _ v hs.2⟩

private theorem invS_bind_invSNmi {α β : Type} {f : M α} {g : α → M β}
    (hf : ∀ s, InvSNmi s → InvSNmi (f.run s).2)
    (hg : ∀ a s, InvSNmi s → InvS ((g a).run s).2)
    (s : Nes) (hs : InvSNmi s) : InvS ((f >>= g).run s).2 :=
  hg _ _ (hf s hs)

private theorem nmiDelayInv_to_s2 (n : Nes) (h : NmiDelayInv n) (md : Mode) (mn : Mn) :
    NmiDelayInv ((exec mn).run ((addr md).run (fetch.run n).2).2).2 := by
  have h0 : NmiDelayInv (fetch.run n).2 := by
    change NmiDelayInv (busRead { n with pc := n.pc + 1 } n.pc).1
    exact busRead_nmiDelayInv { n with pc := n.pc + 1 } n.pc h
  exact exec_nmiDelayInv mn _ (addr_nmiDelayInv md _ h0)

private theorem interrupt_safe_step (s2 : Nes) (hinv : InvS s2) (hpc : 0x8000 ≤ s2.pc)
    (hsh : s2.nmiShould = true) :
    InvS (interrupt.run s2).2 := by
  have hs : InvSNmi s2 := ⟨⟨hinv.1, hinv.2, hpc⟩, hsh⟩
  unfold interrupt
  rw [run_get_bind]
  refine invS_bind_invSNmi (invSNmi_rd_pc _ hs.1.2.2) (fun _ m1 hm1 => ?_) s2 hs
  rw [run_get_bind]
  refine invS_bind_invSNmi (invSNmi_rd_pc _ hm1.1.2.2) (fun _ m2 hm2 => ?_) _ hm1
  rw [run_get_bind]
  refine invS_bind_invSNmi (invSNmi_push _) (fun _ m3 hm3 => ?_) _ hm2
  refine invS_bind_invSNmi (invSNmi_push _) (fun _ m4 hm4 => ?_) _ hm3
  rw [run_get_bind]
  dsimp only
  simp only [hm4.2, ↓reduceIte]
  rw [run_modify_bind, run_get_bind]
  refine invS_bind_invSPc (invSPc_push _) (fun _ m6 hm6 => ?_) _ hm4.1
  rw [modP, run_modify_bind]
  refine invS_bind_invSPc (invSPc_rd_pc _ (by decide)) (fun _ m7 hm7 => ?_) _ hm6
  refine invS_bind_invSPc (invSPc_rd_pc _ (by decide)) (fun _ m8 hm8 => ?_) _ hm7
  rw [StateT.run_modify]
  exact ⟨hm8.1, hm8.2.1⟩

private theorem framesTailWF_k0_nil {d : UInt8} {ct : List UInt8} {fs : List Frame}
    (hw : FramesTailWF 0 d ct fs) : fs = [] := by
  cases fs with
  | nil => rfl
  | cons f _ => cases f <;> simp [FramesTailWF] at hw

private theorem inNmi_k0_nil : ¬ InNmi 0 [] := by simp [InNmi]
private theorem inNmi_k1_nil : ¬ InNmi 1 [] := by simp [InNmi]

private theorem inNmi_disp_1 (site : UInt16) (len idx rem : Nat) (rest : List Frame) :
    InNmi 1 (Frame.disp site len idx rem :: rest) = InNmi 1 rest := by
  simp [InNmi]

private theorem not_inNmi_of_shape0 {s2 : Nes} {d0 : UInt8}
    (hsh : shapeAt s2.pc = some (0, d0)) :
    inJumpEngine s2.pc = false ∧
    (∀ k d ts fs, FramesWF s2 s2.pc k d ts fs → ¬ InNmi k fs) := by
  have hnn := noNmi_of_shape hsh (by decide)
  have hnpc := hnn.1 rfl
  have hnje := (hnn.2 hnpc).1
  refine ⟨hnje, fun k d ts fs hwf => ?_⟩
  rcases hwf with ⟨hsh', _, hrest⟩
  rw [hsh] at hsh'
  injection hsh' with hkd
  have hk0 : k = 0 := (congrArg Prod.fst hkd).symm
  subst hk0
  simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hrest
  rw [framesTailWF_k0_nil hrest]
  exact inNmi_k0_nil

private theorem ite_bool_false {α : Type} {b : Bool} (h : b = false) (t e : α) :
    (if b = true then t else e) = e := by
  simp [h]

theorem stackClosureInv_boot : StackClosureInv smbBootState := by
  have hboot_pc : smbBootState.pc = 0x8000 := by rw [smb_boot_pc]; native_decide
  have hboot_s : smbBootState.s = 0xFC := by native_decide
  have hboot_dp : smbBootState.dmaPending = false := by native_decide
  have hsh : shapeAt 0x8000 = some (0, 2) := by native_decide
  have hnje : inJumpEngine 0x8000 = false := by decide
  refine ⟨stackInv_boot, (fun hp => by rw [hboot_dp] at hp; cases hp), ?_, ?_⟩
  · refine ⟨(by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      (by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      (by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      (by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      (by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      (by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      (by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      (by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      (by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      (by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      (by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      (by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      (by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      (by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      (by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      (by intro h; rw [hboot_pc] at h; exact absurd h (by decide)),
      fun k d ct fs hwf _ _ => ?_⟩
    rw [hboot_pc] at hwf
    rcases hwf with ⟨hsh', _, hrest⟩
    rw [hsh] at hsh'
    injection hsh' with hkd
    have hk0 : k = 0 := (congrArg Prod.fst hkd).symm
    subst hk0
    rw [ite_bool_false hnje] at hrest
    rw [framesTailWF_k0_nil hrest]
    intro _ _ _ hm; cases hm
  · refine ⟨0, 2, [], [], ?_, trivial, ?_, ?_, ?_, ?_⟩
    · refine ⟨by rw [hboot_pc]; exact hsh, by decide, ?_⟩
      rw [hboot_pc, ite_bool_false hnje]
      exact ⟨rfl, by decide⟩
    · rw [hboot_s]; decide
    · refine ⟨trivial, ?_⟩
      rw [hboot_pc, ite_bool_false hnje]
      exact ⟨by native_decide, fun _ => by native_decide, by native_decide⟩
    · intro _
      refine ⟨?_, fun _ => ⟨trivial, nmiQuiet_boot⟩⟩
      dsimp [NoNmiFrames]
      rw [hboot_pc]
      exact (noNmi_of_shape hsh (by decide)).1 rfl
    · rw [hboot_pc, hboot_s]
      simp [isBootPrefixPc]

private def SpPres2 {α : Type} (m : M α) : Prop :=
  ∀ s : Nes, (m.run s).2.s = s.s

private theorem spPres2_pure {α : Type} (a : α) : SpPres2 (pure a : M α) := fun _ => rfl
private theorem spPres2_get : SpPres2 (get : M Nes) := fun _ => rfl
private theorem spPres2_bind {α β : Type} {f : M α} {g : α → M β}
    (hf : SpPres2 f) (hg : ∀ a, SpPres2 (g a)) : SpPres2 (f >>= g) :=
  fun s => (hg _ _).trans (hf s)
private theorem spPres2_getTa : SpPres2 getTa := fun _ => rfl
private theorem spPres2_flag (b : UInt8) : SpPres2 (flag b) := fun _ => rfl
private theorem spPres2_modP (f : UInt8 → UInt8) : SpPres2 (modP f) := fun _ => rfl
private theorem spPres2_setA (v : UInt8) : SpPres2 (setA v) := fun _ => rfl
private theorem spPres2_setX (v : UInt8) : SpPres2 (setX v) := fun _ => rfl
private theorem spPres2_setY (v : UInt8) : SpPres2 (setY v) := fun _ => rfl
private theorem spPres2_setRm (v : UInt8) : SpPres2 (setRm v) := fun _ => rfl
private theorem spPres2_adc (m : UInt8) : SpPres2 (adc m) := fun _ => rfl
private theorem spPres2_cmp (r m : UInt8) : SpPres2 (cmp r m) := fun _ => rfl
private theorem spPres2_wr (a : UInt16) (v : UInt8) : SpPres2 (wr a v) :=
  fun s => rawWrite_s s a v
private theorem spPres2_rmw (f : UInt8 → Bool → UInt8 × Option Bool) : SpPres2 (rmw f) := by
  unfold rmw
  refine spPres2_bind spPres2_getTa fun ta =>
    spPres2_bind spPres2_get fun m =>
      spPres2_bind (spPres2_wr ta m.rm) fun _ =>
        spPres2_bind (spPres2_flag Flag.C) fun c => ?_
  cases f m.rm c with
  | mk r c' =>
    exact spPres2_bind (spPres2_modP _) fun _ =>
      spPres2_bind (spPres2_setRm r) fun _ => spPres2_wr ta r

private theorem spPres2_accOp (f : UInt8 → Bool → UInt8 × Bool) : SpPres2 (accOp f) := by
  intro s; unfold accOp
  rw [run_get_bind, StateT.run_bind, bindId]
  cases f s.a (s.p &&& Flag.C != 0) with
  | mk _ _ => rfl

private theorem exec_s_eq_of_other (mn : Mn)
    (hoff : OfficialMn mn = true) (hnb : mn ≠ .BRK) (hnj : mn ≠ .JAM) (hnt : mn ≠ .TSX)
    (htxs : mn ≠ .TXS) (hpha : mn ≠ .PHA) (hphp : mn ≠ .PHP) (hjsr : mn ≠ .JSR)
    (hpla : mn ≠ .PLA) (hplp : mn ≠ .PLP) (hrts : mn ≠ .RTS) (hrti : mn ≠ .RTI)
    (s : Nes) :
    ((exec mn).run s).2.s = s.s := by
  have hbr : ∀ c, SpPres2 (branch c) := by
    intro c m; unfold branch; cases c <;> try rfl
    simp only [↓reduceIte]
    rw [run_get_bind, StateT.run_bind, bindId, run_getTa_bind]
    split
    · rw [StateT.run_bind, bindId, StateT.run_modify]
      change (busRead (busRead m m.pc).1 m.pc).1.s = m.s; rw [busRead_s, busRead_s]
    · rw [StateT.run_modify]; change (busRead m m.pc).1.s = m.s; rw [busRead_s]
  unfold exec
  refine spPres2_bind spPres2_get (fun rm => ?_) s
  cases mn with
  | BRK => exact absurd rfl hnb
  | JAM => exact absurd rfl hnj
  | TSX => exact absurd rfl hnt
  | TXS => exact absurd rfl htxs
  | PHA => exact absurd rfl hpha
  | PHP => exact absurd rfl hphp
  | JSR => exact absurd rfl hjsr
  | PLA => exact absurd rfl hpla
  | PLP => exact absurd rfl hplp
  | RTS => exact absurd rfl hrts
  | RTI => exact absurd rfl hrti
  | BCC | BNE | BPL | BVC => exact spPres2_bind (spPres2_flag _) (fun c => hbr (!c))
  | BCS | BEQ | BMI | BVS => exact spPres2_bind (spPres2_flag _) (fun c => hbr c)
  | ASL | LSR | ROL | ROR | INC | DEC => exact spPres2_rmw _
  | AAL | LAR | RAL | RAR => exact spPres2_accOp _
  | LDA => exact spPres2_setA _
  | LDX => exact spPres2_setX _
  | LDY => exact spPres2_setY _
  | ADC | SBC => exact spPres2_adc _
  | CLC | SEC | CLI | SEI | CLD | SED | CLV => exact spPres2_modP _
  | NOP => exact spPres2_pure _
  | STA | STX | STY => exact spPres2_bind spPres2_getTa (fun _ => spPres2_bind spPres2_get fun _ => spPres2_wr _ _)
  | AND | ORA | EOR | TXA | TYA => exact spPres2_bind spPres2_get (fun _ => spPres2_setA _)
  | INX | DEX | TAX => exact spPres2_bind spPres2_get (fun _ => spPres2_setX _)
  | INY | DEY | TAY => exact spPres2_bind spPres2_get (fun _ => spPres2_setY _)
  | CMP | CPX | CPY => exact spPres2_bind spPres2_get (fun _ => spPres2_cmp _ _)
  | BIT | JMP => exact fun _ => by rw [StateT.run_modify]; rfl
  | _ => exact absurd hoff (by decide)

private theorem exec_jsr_s (s : Nes) : ((exec .JSR).run s).2.s = s.s - 2 := by
  unfold exec; rw [run_get_bind, run_get_bind, StateT.run_bind, bindId, run_get_bind]
  simp only [StateT.run_bind, StateT.run_modify, bindId, push_run, rawWrite_s, rd_run_s]
  exact (by decide : ∀ x : UInt8, (x - 1) - 1 = x - 2) s.s

private theorem exec_pla_s (s : Nes) : ((exec .PLA).run s).2.s = s.s + 1 := by
  unfold exec; rw [run_get_bind, run_pullS_bind, run_get_bind]
  simp only [StateT.run_bind, StateT.run_modify, bindId, rd_run_s, setA, setNZ, setFlag]; rfl

private theorem exec_plp_s (s : Nes) : ((exec .PLP).run s).2.s = s.s + 1 := by
  unfold exec; rw [run_get_bind, run_pullS_bind, run_get_bind]
  simp only [StateT.run_bind, StateT.run_modify, bindId, rd_run_s, modP]; rfl

private theorem exec_rts_s (s : Nes) : ((exec .RTS).run s).2.s = s.s + 2 := by
  unfold exec; rw [run_get_bind, run_pullS_bind, run_get_bind, StateT.run_bind, bindId,
    run_get_bind, StateT.run_bind, bindId, StateT.run_bind, bindId, run_pullS_bind]
  simp only [StateT.run_bind, StateT.run_modify, bindId, rd_run_s]
  exact (by decide : ∀ x : UInt8, (x + 1) + 1 = x + 2) _

private theorem exec_rti_s (s : Nes) : ((exec .RTI).run s).2.s = s.s + 3 := by
  unfold exec; rw [run_get_bind, run_pullS_bind, run_get_bind, StateT.run_bind, bindId,
    StateT.run_bind, bindId, modP, run_modify_bind, run_pullS_bind,
    StateT.run_bind, bindId, run_pullS_bind]
  simp only [StateT.run_bind, StateT.run_modify, bindId, rd_run_s]
  exact (by decide : ∀ x : UInt8, ((x + 1) + 1) + 1 = x + 3) _

private def stackKindPopCert : Bool :=
  nonIrqShapePcs.all (fun pc =>
    let mn := staticMn pc
    let k := (shapeAt pc).get!.1
    let d := (shapeAt pc).get!.2
    (!(mn == .PLA) || inJumpEngine pc || 2 < d) &&
    (!(mn == .PLP) || (!inJumpEngine pc && 2 < d)) &&
    (!(mn == .RTS) || (!inJumpEngine pc && k == 1)) &&
    (!(mn == .RTI) || (!inJumpEngine pc && k == 2)) &&
    (!(mn == .TXS) || pc == 0x8009))

private theorem stackKindPopCert_true : stackKindPopCert = true := by native_decide

private theorem stackKindPop_of_mem {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) (hk : k ≤ 2) :
    (staticMn pc = .PLA → inJumpEngine pc = false → 2 < d) ∧
    (staticMn pc = .PLP → inJumpEngine pc = false ∧ 2 < d) ∧
    (staticMn pc = .RTS → inJumpEngine pc = false ∧ k = 1) ∧
    (staticMn pc = .RTI → inJumpEngine pc = false ∧ k = 2) ∧
    (staticMn pc = .TXS → pc = 0x8009) := by
  have hnin := nonIrq_shape_mem_nonIrqShapePcs hsh hk
  have hc := List.all_eq_true.mp stackKindPopCert_true pc hnin
  dsimp only at hc
  rw [hsh] at hc
  dsimp only [Option.get!] at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ha hje
    have hbeq : (staticMn pc == .PLA) = true := by rw [ha]; rfl
    rcases hc.1.1.1.1 with (hno | hjj) | hd
    · rw [hbeq] at hno; cases hno
    · rw [hjj] at hje; cases hje
    · exact of_decide_eq_true hd
  · intro hp
    have hbeq : (staticMn pc == .PLP) = true := by rw [hp]; rfl
    rcases hc.1.1.1.2 with hno | ⟨hjj, hd⟩
    · rw [hbeq] at hno; cases hno
    · exact ⟨hjj, of_decide_eq_true hd⟩
  · intro hr
    have hbeq : (staticMn pc == .RTS) = true := by rw [hr]; rfl
    rcases hc.1.1.2 with hno | ⟨hje, hk1⟩
    · rw [hbeq] at hno; cases hno
    · exact ⟨hje, hk1⟩
  · intro hi
    have hbeq : (staticMn pc == .RTI) = true := by rw [hi]; rfl
    rcases hc.1.2 with hno | ⟨hje, hk2⟩
    · rw [hbeq] at hno; cases hno
    · exact ⟨hje, hk2⟩
  · intro ht
    have hbeq : (staticMn pc == .TXS) = true := by rw [ht]; rfl
    rcases hc.2 with hno | hpc
    · rw [hbeq] at hno; cases hno
    · exact hpc

private theorem framesTailWF_ct_len {k d : UInt8} (hk : k ≤ 2) {ct : List UInt8} {fs : List Frame}
    (h : FramesTailWF k d ct fs) : ct.length + 2 = d.toNat := by
  by_cases hk0 : k = 0
  · subst hk0
    cases fs with
    | nil => exact h.1
    | cons f rest => cases f <;> exact False.elim h
  · by_cases hk1 : k = 1
    · subst hk1
      cases fs with
      | nil => exact False.elim h
      | cons f rest =>
        cases f with
        | call _ _ _ _ => exact h.1
        | disp _ _ _ _ | nmi _ _ _ _ _ => exact False.elim h
    · have hk2 : k = 2 := (by decide : ∀ x : UInt8, x ≤ 2 → x ≠ 0 → x ≠ 1 → x = 2) k hk hk0 hk1
      subst hk2
      cases fs with
      | nil => exact False.elim h
      | cons f rest =>
        cases f with
        | nmi _ _ _ _ _ => exact h.1
        | call _ _ _ _ | disp _ _ _ _ => exact False.elim h

private theorem s2_sp_ge_da (n : Nes) (h : StackClosureInv n) :
    let s1 := ((addr (staticMode n.pc)).run (fetch.run n).2).2
    let s2 := ((exec (staticMn n.pc)).run s1).2
    0xDA ≤ s2.s.toNat ∧ 3 ≤ s2.s.toNat := by
  have hsp := stackClosureInv_sp_ge_dc n h
  rcases h with ⟨hsi, _, hloc, k, d, ct, fs, hwf, hsm, hlen, hbnd, hnon, hbot⟩
  have hst := nodeStaticOk_of_shape hwf.1 hwf.2.1
  have hpop := stackKindPop_of_mem hwf.1 hwf.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr (staticMode n.pc)).run (fetch.run n).2).2 = s1 := ⟨_, rfl⟩
  have hs1_s : s1.s = n.s := by
    rw [← hs1, addr_run_s, fetch_run_s]
  have hs1_x : s1.x = n.x := by
    rw [← hs1, addr_run_x, fetch_run_x]
  dsimp only
  rw [hs1]
  have hs2_ge : 0xDA ≤ ((exec (staticMn n.pc)).run s1).2.s.toNat := by
    by_cases hpha : staticMn n.pc = .PHA
    · rw [hpha]; simp only [exec, StateT.run_bind, StateT.run_get, bindId, pureId, push_run, rawWrite_s]
      have hlt : 1 ≤ s1.s.toNat := by rw [hs1_s]; omega
      have hsub : (s1.s - 1).toNat = s1.s.toNat - 1 :=
        (by decide : ∀ x : UInt8, 1 ≤ x.toNat → (x - 1).toNat = x.toNat - 1) s1.s hlt
      rw [hs1_s] at hsub ⊢; rw [hsub]; omega
    · by_cases hphp : staticMn n.pc = .PHP
      · rw [hphp]; simp only [exec, StateT.run_bind, StateT.run_get, bindId, pureId, push_run, rawWrite_s]
        have hlt : 1 ≤ s1.s.toNat := by rw [hs1_s]; omega
        have hsub : (s1.s - 1).toNat = s1.s.toNat - 1 :=
          (by decide : ∀ x : UInt8, 1 ≤ x.toNat → (x - 1).toNat = x.toNat - 1) s1.s hlt
        rw [hs1_s] at hsub ⊢; rw [hsub]; omega
      · by_cases hjsr : staticMn n.pc = .JSR
        · rw [hjsr, exec_jsr_s, hs1_s]
          have hsub : (n.s - 2).toNat = n.s.toNat - 2 :=
            (by decide : ∀ x : UInt8, 2 ≤ x.toNat → (x - 2).toNat = x.toNat - 2) n.s (by omega)
          rw [hsub]; omega
        · by_cases hpla : staticMn n.pc = .PLA
          · rw [hpla, exec_pla_s, hs1_s]
            have hle : n.s.toNat + 1 ≤ 0xFF := by
              have hlen_pos : 1 ≤ (ct ++ fs.flatMap Frame.bytes).length := by
                rcases hwf with ⟨hsh, hk2, hrest⟩
                by_cases hje : inJumpEngine n.pc = true
                · simp only [hje, ↓reduceIte] at hrest
                  rcases hrest with ⟨rfl, rfl, site, len, idx, rem, rest, hfs, _, _, htail, _⟩
                  rw [hfs]
                  cases rest with
                  | nil =>
                    exfalso
                    have hnin : ¬ InNmiNow 1 fs := by rw [hfs]; simp [InNmiNow, InNmi]
                    have hn := (hnon hnin).1
                    rw [hfs] at hn
                    exact hn
                  | cons f rest' =>
                    have hf_pos : 1 ≤ f.bytes.length := by
                      cases f with
                      | call _ _ _ _ => simp [Frame.bytes]
                      | nmi _ _ _ _ _ => simp [Frame.bytes]
                      | disp _ _ _ r => simp [FramesTailWF] at htail
                    simp [List.flatMap_cons]; omega
                · simp only [hje, Bool.false_eq_true, ↓reduceIte] at hrest
                  have hf2 : 2 < d := hpop.1 hpla (Bool.eq_false_iff.mpr hje)
                  have hct := framesTailWF_ct_len hk2 hrest
                  have hd2 : 3 ≤ d.toNat := UInt8.lt_iff_toNat_lt.mp hf2
                  simp [List.length_append]; omega
              omega
            rw [UInt8.toNat_add]; change (n.s.toNat + 1) % 256 ≥ _; omega
          · by_cases hplp : staticMn n.pc = .PLP
            · rw [hplp, exec_plp_s, hs1_s]
              have hle : n.s.toNat + 1 ≤ 0xFF := by
                rcases hwf with ⟨hsh, hk2, hrest⟩
                have hp := hpop.2.1 hplp
                have hje : inJumpEngine n.pc = false := hp.1
                have hf2 : 2 < d := hp.2
                simp only [hje, Bool.false_eq_true, ↓reduceIte] at hrest
                have hct := framesTailWF_ct_len hk2 hrest
                have hd2 : 3 ≤ d.toNat := UInt8.lt_iff_toNat_lt.mp hf2
                have hlen_pos : 1 ≤ (ct ++ fs.flatMap Frame.bytes).length := by
                  simp [List.length_append]; omega
                omega
              rw [UInt8.toNat_add]; change (n.s.toNat + 1) % 256 ≥ _; omega
            · by_cases hrts : staticMn n.pc = .RTS
              · rw [hrts, exec_rts_s, hs1_s]
                have hle : n.s.toNat + 2 ≤ 0xFF := by
                  rcases hwf with ⟨_, _, hrest⟩
                  have hp := hpop.2.2.1 hrts
                  have hje : inJumpEngine n.pc = false := hp.1
                  have hk1 : k = 1 := hp.2
                  subst hk1
                  simp [hje] at hrest
                  cases fs with
                  | nil => simp [FramesTailWF] at hrest
                  | cons f rest =>
                    cases f with
                    | disp _ _ _ _ | nmi _ _ _ _ _ => simp [FramesTailWF] at hrest
                    | call ret _ _ _ =>
                      simp [List.flatMap_cons, Frame.bytes] at hlen; omega
                rw [UInt8.toNat_add]; change (n.s.toNat + 2) % 256 ≥ _; omega
              · by_cases hrti : staticMn n.pc = .RTI
                · rw [hrti, exec_rti_s, hs1_s]
                  have hle : n.s.toNat + 3 ≤ 0xFF := by
                    rcases hwf with ⟨_, _, hrest⟩
                    have hp := hpop.2.2.2.1 hrti
                    have hje : inJumpEngine n.pc = false := hp.1
                    have hk2 : k = 2 := hp.2
                    subst hk2
                    simp [hje] at hrest
                    cases fs with
                    | nil => simp [FramesTailWF] at hrest
                    | cons f rest =>
                      cases f with
                      | disp _ _ _ _ | call _ _ _ _ => simp [FramesTailWF] at hrest
                      | nmi _ _ _ _ _ =>
                        simp [List.flatMap_cons, Frame.bytes] at hlen; omega
                  rw [UInt8.toNat_add]; change (n.s.toNat + 3) % 256 ≥ _; omega
                · by_cases htxs : staticMn n.pc = .TXS
                  · have hpc8009 : n.pc = 0x8009 := hpop.2.2.2.2 htxs
                    have hx : n.x = 0xFF := hloc.2.1 hpc8009
                    rw [htxs]
                    have hs_eq : ((exec .TXS).run s1).2.s = s1.x := by
                      unfold exec; rw [run_get_bind, StateT.run_modify]; rfl
                    rw [hs_eq, hs1_x, hx]; decide
                  · have hs_eq := exec_s_eq_of_other (staticMn n.pc) hst.2.2.2.2.1
                      hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1 hst.2.2.2.2.2.2.2.1
                      htxs hpha hphp hjsr hpla hplp hrts hrti s1
                    rw [hs_eq, hs1_s]; omega
  exact ⟨hs2_ge, by omega⟩

theorem stackStepSide_of_stackClosureInv (n : Nes) (h : StackClosureInv n) (hs : ReducedStepSide n) :
    StackStepSide n := by
  have hcopy := h
  rcases hcopy with ⟨hsi, hdma, _, k, d, ct, fs, hwf, _⟩
  have hst := nodeStaticOk_of_shape hwf.1 hwf.2.1
  have hsp := stackClosureInv_sp_ge_dc n h
  have hexec := exec_safe_step n h hs
  have hs2sp := s2_sp_ge_da n h
  refine ⟨?_, hs.1, ?_, ?_, ?_, ?_⟩
  · intro hw _ _ _
    exact notLiveStackAddr_of_highStack_safe_ge n hsi hsp hw hs.2.1 (fun hm => (hs.2.2.1.1 hm).1)
  · intro _; omega
  · intro _; omega
  · intro hdel
    rcases hs.2.2.2 hdel with ⟨d0, hsh0⟩
    have hnot := not_inNmi_of_shape0 hsh0
    exact ⟨hs2sp.2, hnot.1, hnot.2⟩
  · have hfz : n.frozen = false := hsi.2.2.1
    have hprg : n.prg = smbPrg := hsi.1
    have hopc : (fetch.run n).1 = romByteAt n.pc := fetch_eq_romByteAt n hst.1 hprg
    have hmn : (opTable[(fetch.run n).1.toNat]!).1 = staticMn n.pc := by rw [hopc]; rfl
    have hmd : (opTable[(fetch.run n).1.toNat]!).2 = staticMode n.pc := by rw [hopc]; rfl
    dsimp only at hexec
    by_cases hdel : (((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2).nmiDelay = true
    · have htick_eq : (cpuTick.run n).2 =
          (interrupt.run ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2).2 := by
        unfold cpuTick
        rw [run_get_bind]
        simp only [hfz, Bool.false_eq_true, ↓reduceIte]
        rw [StateT.run_bind, bindId, hmn, hmd, StateT.run_bind, bindId, StateT.run_bind, bindId]
        rw [run_get_bind]
        simp only [hdel, ↓reduceIte]
      rcases hs.2.2.2 hdel with ⟨d0, hsh0⟩
      have hst0 := nodeStaticOk_of_shape hsh0 (by decide)
      have hsh_s2 : (((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2).nmiShould = true :=
        nmiDelayInv_to_s2 n hsi.2.2.2.1 (staticMode n.pc) (staticMn n.pc) hdel
      rw [htick_eq]
      exact (interrupt_safe_step _ ⟨hexec.1, hexec.2⟩ hst0.1 hsh_s2).1
    · have hnd : (((do let _ ← fetch; addr (staticMode n.pc); exec (staticMn n.pc)).run n).2).nmiDelay = false := by
        simpa [StateT.run_bind, bindId] using Bool.eq_false_iff.mpr hdel
      have hcore := congrArg Prod.snd (cpuTick_run_core n (staticMn n.pc) (staticMode n.pc) hfz hmn hmd hnd)
      change (cpuTick.run n).2 = _ at hcore
      rw [hcore]
      exact hexec.1

/-! ### Part C (continued): `stackClosureInv_cpuTick` -/

private def mnByIdx : Array Mn := #[
  .AAL, .ADC, .ALR, .ANC, .AND, .ANE, .ARR, .ASL,
  .BCC, .BCS, .BEQ, .BIT, .BMI, .BNE, .BPL, .BRK,
  .BVC, .BVS, .CLC, .CLD, .CLI, .CLV, .CMP, .CPX,
  .CPY, .DCP, .DEC, .DEX, .DEY, .EOR, .INC, .INX,
  .INY, .ISC, .JAM, .JMP, .JSR, .LAR, .LAS, .LAX,
  .LDA, .LDX, .LDY, .LSR, .LXA, .NOP, .ORA, .PHA,
  .PHP, .PLA, .PLP, .RAL, .RAR, .RLA, .ROL, .ROR,
  .RRA, .RTI, .RTS, .SAX, .SBC, .SBX, .SEC, .SED,
  .SEI, .SHA, .SHX, .SHY, .SLO, .SRE, .STA, .STX,
  .STY, .TAS, .TAX, .TAY, .TSX, .TXA, .TXS, .TYA, .USB]

private theorem mnByIdx_ctorIdx (m : Mn) : mnByIdx[m.ctorIdx]?.getD .AAL = m := by
  cases m <;> rfl

local instance : LawfulBEq Mn where
  eq_of_beq {a b} h := by
    have hidx : a.ctorIdx = b.ctorIdx := beq_iff_eq.mp (by exact h)
    have ha := mnByIdx_ctorIdx a
    have hb := mnByIdx_ctorIdx b
    rw [hidx] at ha
    exact ha.symm.trans hb
  rfl {a} := Nat.beq_refl a.ctorIdx

local instance : DecidableEq Mn := fun a b =>
  if h : (a == b) = true then isTrue (beq_iff_eq.mp h)
  else isFalse fun he => h (he ▸ beq_self_eq_true a)

private def modeByIdx : Array Mode := #[
  .abr, .abw, .acc, .axm, .axr, .axw, .aym, .ayr,
  .ayw, .imm, .imp, .ind, .ixr, .ixw, .iym, .iyr,
  .iyw, .rel, .zpr, .zpw, .zxr, .zxw, .zyr, .zyw]

private theorem modeByIdx_ctorIdx (m : Mode) : modeByIdx[m.ctorIdx]?.getD .abr = m := by
  cases m <;> rfl

local instance : LawfulBEq Mode where
  eq_of_beq {a b} h := by
    have hidx : a.ctorIdx = b.ctorIdx := beq_iff_eq.mp (by exact h)
    have ha := modeByIdx_ctorIdx a
    have hb := modeByIdx_ctorIdx b
    rw [hidx] at ha
    exact ha.symm.trans hb
  rfl {a} := Nat.beq_refl a.ctorIdx

local instance : DecidableEq Mode := fun a b =>
  if h : (a == b) = true then isTrue (beq_iff_eq.mp h)
  else isFalse fun he => h (he ▸ beq_self_eq_true a)

private theorem array_all_mem' {α : Type} {as : Array α} {p : α → Bool}
    (hall : as.all p = true) {x : α} (hx : x ∈ as.toList) : p x = true := by
  have hx' : x ∈ as := Array.mem_toList_iff.mp hx
  rcases Array.mem_iff_getElem.mp hx' with ⟨i, hi, rfl⟩
  exact (Array.all_eq_true.mp hall) i hi

private theorem stackKind_extract {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) (hk : k ≤ 2) :
    ((staticMn pc = .PHA ∨ staticMn pc = .PHP) →
      staticMode pc = .imp ∧ inJumpEngine (pc + 1) = false ∧ isBootPrefixPc pc = false ∧
      isBootPrefixPc (pc + 1) = false ∧ shapeAt (pc + 1) = some (k, d + 1) ∧ d < 4) ∧
    ((staticMn pc = .PLA ∨ staticMn pc = .PLP) → inJumpEngine pc = false →
      staticMode pc = .imp ∧ inJumpEngine (pc + 1) = false ∧ isBootPrefixPc pc = false ∧
      isBootPrefixPc (pc + 1) = false ∧ shapeAt (pc + 1) = some (k, d - 1)) ∧
    (staticMn pc = .RTS → d = 2) ∧
    (staticMn pc = .RTI → d = 2) ∧
    (staticMn pc = .JSR →
      staticMode pc = .abw ∧ isBootPrefixPc (pc + 3) = false ∧
      isBootPrefixPc (romWordAt (pc + 1)) = false ∧
      (romWordAt (pc + 1) ≠ 0x8E04 → inJumpEngine (pc + 3) = false)) ∧
    (staticMn pc = .JMP → pc ≠ 0x8E16 → staticMode pc = .abw) ∧
    (BranchMn (staticMn pc) = true → staticMode pc = .rel) ∧
    (inJumpEngine pc = false → ∀ v ∈ liveIntraSuccs pc, inJumpEngine v = false) := by
  have hkk := stackKind_of_shape hsh hk
  dsimp [stackKindNodeOk] at hkk
  simp only [Bool.and_eq_true] at hkk
  rcases hkk with ⟨⟨⟨⟨⟨⟨h_main, _⟩, h_je⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rcases h with h | h <;> simp [h] at h_main
    all_goals
      rcases h_main with ⟨⟨⟨⟨⟨⟨⟨hmd, _⟩, _⟩, hnje1⟩, hbp0⟩, hbp1⟩, hsh1⟩, hd4⟩
      exact ⟨hmd, hnje1, hbp0, hbp1, hsh1, hd4⟩
  · intro h hnje
    rcases h with h | h <;> simp [h, hnje] at h_main
    · rcases h_main with ⟨⟨hmd, _⟩, ⟨⟨⟨⟨hnje1, _⟩, hsh1⟩, hbp0⟩, hbp1⟩⟩
      exact ⟨hmd, hnje1, hbp0, hbp1, hsh1⟩
    · rcases h_main with ⟨⟨⟨⟨⟨⟨hmd, _⟩, hnje1⟩, _⟩, hsh1⟩, hbp0⟩, hbp1⟩
      exact ⟨hmd, hnje1, hbp0, hbp1, hsh1⟩
  · intro h; simp [h] at h_main; exact h_main.1.1.2
  · intro h; simp [h] at h_main; exact h_main.1.1.2
  · intro h; simp [h] at h_main
    rcases h_main with ⟨⟨⟨⟨⟨⟨⟨hmd, _⟩, _⟩, _⟩, hbp3⟩, hbp_t⟩, _⟩, h8⟩
    refine ⟨hmd, hbp3, hbp_t, fun hne => ?_⟩
    simp [hne] at h8; exact h8.2
  · intro h h16; simp [h, h16] at h_main; exact h_main.1.1.1
  · intro hbr
    have hbr_no :
        (staticMn pc == .PHA || staticMn pc == .PHP) = false ∧
        (staticMn pc == .PLA) = false ∧ (staticMn pc == .PLP) = false ∧
        (staticMn pc == .RTS) = false ∧ (staticMn pc == .RTI) = false ∧
        (staticMn pc == .JSR) = false ∧ (staticMn pc == .JMP) = false := by
      cases hmn : staticMn pc <;> first | (simp only [hmn, BranchMn] at hbr; exact absurd hbr Bool.false_ne_true) | decide
    simp only [hbr_no.1, hbr_no.2.1, hbr_no.2.2.1, hbr_no.2.2.2.1, hbr_no.2.2.2.2.1,
      hbr_no.2.2.2.2.2.1, hbr_no.2.2.2.2.2.2, Bool.false_eq_true, ↓reduceIte, hbr,
      Bool.and_eq_true, beq_iff_eq] at h_main
    exact h_main.1.1
  · intro hnje v hv
    simp only [hnje, Bool.false_or] at h_je
    exact (by simpa [Bool.not_eq_true'] using List.all_eq_true.mp h_je v hv)

private theorem bootPrefix_of_shape {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) (hk : k ≤ 2) :
    isBootPrefixPc 0x8000 = true ∧
    (isBootPrefixPc pc = true →
      k = 0 ∧ d = 2 ∧ inJumpEngine pc = false ∧
      staticMn pc ≠ .JSR ∧ staticMn pc ≠ .PHA ∧ staticMn pc ≠ .PHP ∧
      staticMn pc ≠ .PLA ∧ staticMn pc ≠ .PLP ∧ staticMn pc ≠ .RTS ∧ staticMn pc ≠ .RTI ∧
      (staticMn pc = .TXS → pc = 0x8009) ∧
      (pc = 0x8009 → liveIntraSuccs pc = [0x800A] ∧ isBootPrefixPc 0x800A = false) ∧
      (pc ≠ 0x8009 → ∀ v ∈ liveIntraSuccs pc, isBootPrefixPc v = true)) ∧
    (isBootPrefixPc pc = false →
      staticMn pc ≠ .TXS ∧ ∀ v ∈ allShapeSuccs pc, isBootPrefixPc v = false) := by
  have hc := bootPrefixCert_true
  dsimp [bootPrefixCert] at hc
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hb0, _⟩, _⟩, _⟩, _⟩, _⟩, hall⟩
  have he := List.all_eq_true.mp hall (pc, k, d) (shapeAt_mem_shapeTable hsh)
  dsimp only at he
  simp only [hk, ↓reduceIte] at he
  refine ⟨hb0, fun hbt => ?_, fun hbf => ?_⟩
  · simp only [hbt, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      bne_iff_ne, ne_eq, beq_iff_eq] at he
    rcases he with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk0, hd2⟩, hnje⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, htx⟩, hsucc⟩
    refine ⟨hk0, hd2, hnje, h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_⟩
    · intro hm; rcases htx with hne | hpc; exact False.elim (hne hm); exact hpc
    · intro hpc
      simp only [hpc, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsucc
      rw [hpc]
      exact hsucc
    · intro hne v hv
      simp only [hne, ↓reduceIte] at hsucc
      exact List.all_eq_true.mp hsucc v hv
  · have hbf_b : isBootPrefixPc pc = false := hbf
    simp only [hbf_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      bne_iff_ne, ne_eq] at he
    refine ⟨he.1, fun v hv => by simpa [Bool.not_eq_true'] using List.all_eq_true.mp he.2 v hv⟩

private theorem pre8046_of_shape {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) (hk : k ≤ 2) :
    isPre8046Pc 0x8000 = true ∧
    (isNoNmiPc pc = true → isPre8046Pc pc = false →
      ∀ v ∈ allShapeSuccs pc, isPre8046Pc v = false) ∧
    (isPre8046Pc pc = true →
      (k = 0 ∨ k = 1) ∧ inJumpEngine pc = false ∧
      (staticMn pc = .JSR → pc = 0x802B ∧ romWordAt (pc + 1) = 0x90CC ∧ isPre8046Pc 0x802E = true) ∧
      (writesMemMn (staticMn pc) = true →
        (staticMn pc = .STA ∨ staticMn pc = .STX ∨ staticMn pc = .STY) ∧
        match staticMode pc with
        | .abw | .abr => isPpuCtrl (romWordAt (pc + 1)) = false ∨ pc = 0x8004
        | .zpw | .zxw | .zyw => True
        | .iyw => pc = 0x90DC
        | _ => False)) := by
  have hc := pre8046Cert_true
  dsimp [pre8046Cert] at hc
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨hp0, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hall⟩
  have he := List.all_eq_true.mp hall (pc, k, d) (shapeAt_mem_shapeTable hsh)
  dsimp only at he
  simp only [hk, ↓reduceIte, Bool.and_eq_true] at he
  refine ⟨hp0, fun hnn hnp v hv => ?_, fun hp => ?_⟩
  · have h1 := he.1
    simp only [hnn, hnp, Bool.not_false] at h1
    have hnv := List.all_eq_true.mp h1 v hv
    simpa [Bool.not_eq_true'] using hnv
  · have h2 := he.2
    simp only [hp, ↓reduceIte, Bool.and_eq_true] at h2
    rcases h2 with ⟨⟨⟨hk01, hnje⟩, hjsr⟩, hwr⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Bool.or_eq_true, beq_iff_eq] at hk01; exact hk01
    · simpa [Bool.not_eq_true'] using hnje
    · intro hmn
      simp only [hmn, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hjsr
      exact ⟨hjsr.1.1, hjsr.1.2, hjsr.2⟩
    · intro hw
      simp only [hw, ↓reduceIte, Bool.and_eq_true] at hwr
      refine ⟨?_, ?_⟩
      · rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hwr.1 :
            (staticMn pc = .STA ∨ staticMn pc = .STX) ∨ staticMn pc = .STY) with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · have hm := hwr.2
        cases hmd : staticMode pc <;> simp only [hmd] at hm
        all_goals first
          | exact trivial
          | exact False.elim (by cases hm)
          | exact (beq_iff_eq.mp hm)
          | exact (by simpa [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] using hm)

private theorem apuLocalStep_of_shape {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) (hk : k ≤ 2) :
    (isLocalAny pc = true → pc ≠ 0x8000 ∧ pc ≠ 0x8082 ∧ (k = 0 → isPre8046Pc pc = true)) ∧
    (isBootPrefixPc pc = true → isPre8046Pc pc = true) ∧
    (isPre8046Pc pc = true → k = 0 → 0x8000 ≤ pc ∧ pc ≤ 0x8045) ∧
    (isPre8046Pc pc = true → k ≠ 0 →
      k = 1 ∧ ∀ v ∈ allShapeSuccs pc,
        isPre8046Pc v = true ∧ ∃ vk vd, shapeAt v = some (vk, vd) ∧ vk ≠ 0) ∧
    (isPre8046Pc pc = false → ∀ v ∈ allShapeSuccs pc, ¬ (0x8000 ≤ v ∧ v ≤ 0x8045)) ∧
    f38dStepOk pc = true ∧
    joyLoopStepOk pc = true ∧
    jsrOkForLocal pc = true ∧
    (∀ v ∈ allShapeSuccs pc, edgeLocalOk pc v = true) := by
  have hc := apuLocalStepCert_true
  dsimp [apuLocalStepCert] at hc
  simp only [Bool.and_eq_true] at hc
  have he := List.all_eq_true.mp hc.1 (pc, k, d) (shapeAt_mem_shapeTable hsh)
  dsimp only at he
  simp only [hk, ↓reduceIte, Bool.and_eq_true] at he
  rcases he with ⟨⟨⟨⟨⟨⟨⟨⟨hloc, hbp⟩, hp0⟩, hp1⟩, hnp_ok⟩, hf38⟩, hjoy⟩, hjsr⟩, hedg⟩
  refine ⟨fun hl => ?_, fun hb => ?_, fun hp hk0 => ?_, fun hp hkne => ?_, fun hnp v hv => ?_, hf38, hjoy, hjsr, ?_⟩
  · simp only [hl, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hloc
    exact ⟨hloc.1.1, hloc.1.2, fun hk0 => hloc.2.resolve_left (fun h => h hk0)⟩
  · simpa [hb] using hbp
  · have hc0 : (isPre8046Pc pc && (k == 0)) = true := by simp [hp, hk0]
    simp only [hc0, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hp0
    exact hp0
  · have hkne_b : (k != 0) = true := bne_iff_ne.mpr hkne
    have hc1 : (isPre8046Pc pc && (k != 0)) = true := by simp [hp, hkne_b]
    simp only [hc1, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hp1
    refine ⟨hp1.1, fun v hv => ?_⟩
    have hv_ok := List.all_eq_true.mp hp1.2 v hv
    simp only [Bool.and_eq_true] at hv_ok
    refine ⟨hv_ok.1, ?_⟩
    have hshv := hv_ok.2
    cases hsv : shapeAt v with
    | none => simp [hsv] at hshv
    | some p =>
      rcases p with ⟨vk, vd⟩
      simp only [hsv, bne_iff_ne, ne_eq] at hshv
      exact ⟨vk, vd, rfl, hshv⟩
  · simp only [hnp, Bool.false_or] at hnp_ok
    have hv_ok := List.all_eq_true.mp hnp_ok v hv
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hv_ok
    intro ⟨h1, h2⟩
    exact hv_ok.elim (fun ha => ha h1) (fun hb => hb h2)
  · exact fun v hv => List.all_eq_true.mp hedg v hv

private theorem dispatchTarget_of_mem {site : UInt16} {len idx : Nat}
    (hmem : (site, len) ∈ dispatchSites.toList) (hidx : idx < len) :
    0x8000 ≤ site ∧ site.toNat + 4 + 2 * len < 0x10000 ∧ len ≤ 60 ∧
    shapeAt (siteTarget site idx) = some (1, 2) ∧
    inJumpEngine (siteTarget site idx) = false ∧
    isBootPrefixPc (siteTarget site idx) = false ∧
    isPre8046Pc (siteTarget site idx) = false ∧
    isLocalAny (siteTarget site idx) = false := by
  have hc := apuLocalStepCert_true
  dsimp [apuLocalStepCert] at hc
  simp only [Bool.and_eq_true] at hc
  have hd := List.all_eq_true.mp hc.2 (site, len) hmem
  dsimp only at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  rcases hd with ⟨⟨⟨hsite, hlen1⟩, hlen2⟩, hall⟩
  have hi := List.all_eq_true.mp hall idx (List.mem_range.mpr hidx)
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hi
  rcases hi with ⟨⟨⟨⟨hsh, hnje⟩, hbp⟩, hpre⟩, hloc⟩
  exact ⟨hsite, hlen1, hlen2, hsh, hnje, hbp, hpre, hloc⟩

private theorem nodeShape_of_shape {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) :
    nodeShapeOk pc k d = true := by
  have h := array_all_mem' shapeLocalCheck_true (shapeAt_mem_shapeTable hsh)
  exact h

private theorem nodeFlags_of_shape {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) :
    nodeFlagsOk pc = true := by
  have h := array_all_mem' flagLocalCheck_true (shapeAt_mem_shapeTable hsh)
  exact h

private theorem inNmi_call_iff {ret : UInt16} {ck cd : UInt8} {cts : List UInt8} {rest : List Frame}
    (ht : FramesTailWF ck cd cts rest) (hck : ck ≤ 2) :
    InNmi 1 (Frame.call ret ck cd cts :: rest) ↔ InNmi ck rest := by
  unfold InNmi
  have hmem : (∃ p r pk pd pts, Frame.nmi p r pk pd pts ∈ Frame.call ret ck cd cts :: rest) ↔
      (∃ p r pk pd pts, Frame.nmi p r pk pd pts ∈ rest) := by
    constructor
    · rintro ⟨p, r, pk, pd, pts, hp⟩
      rcases List.mem_cons.mp hp with hhead | hrest
      · cases hhead
      · exact ⟨p, r, pk, pd, pts, hrest⟩
    · rintro ⟨p, r, pk, pd, pts, hp⟩
      exact ⟨p, r, pk, pd, pts, List.mem_cons_of_mem _ hp⟩
  constructor
  · intro h
    rcases h with h12 | hrest
    · cases h12
    · exact Or.inr (hmem.mp hrest)
  · intro h
    rcases h with hck2 | hrest
    · subst hck2
      cases rest with
      | nil => exact False.elim ht
      | cons f rs =>
        cases f with
        | nmi p r pk pd pts =>
          exact Or.inr ⟨p, r, pk, pd, pts, List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl))⟩
        | call => exact False.elim ht
        | disp => exact False.elim ht
    · exact Or.inr (hmem.mpr hrest)

private theorem noNmi_call_head_in {pc ret : UInt16} {ck cd : UInt8} {cts : List UInt8} {rest : List Frame}
    (h : NoNmiFrames pc (Frame.call ret ck cd cts :: rest)) :
    isNoNmiPc pc = true ∧ isNoNmiPc ret = true ∧ NoNmiFrames ret rest ∧
    (isPre8046Pc pc = false → isPre8046Pc ret = false) := h

private theorem rem_of_jumpEnginePcInv {n : Nes} {pc site : UInt16} {idx rem : Nat}
    (h : JumpEnginePcInv n pc site idx rem) :
    rem = (if pc = 0x8E04 ∨ pc = 0x8E05 ∨ pc = 0x8E06 then 2
           else if pc = 0x8E07 ∨ pc = 0x8E09 then 1 else 0) := by
  rcases h with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ |
    ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ |
    ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;> subst h0 <;> simp [h1]

private theorem disp_bytes_len (site : UInt16) (len idx rem : Nat) :
    (Frame.disp site len idx rem).bytes.length = (if rem = 2 then 2 else if rem = 1 then 1 else 0) := by
  cases rem with
  | zero => rfl
  | succ r =>
    cases r with
    | zero => rfl
    | succ r2 =>
      cases r2 with
      | zero => rfl
      | succ r3 => rfl

private theorem framesWF_call8e69_transfer (n : Nes)
    {k1 d1 k2 d2 : UInt8} {ct1 ct2 : List UInt8} {fs1 fs2 : List Frame} :
    FramesWF n n.pc k1 d1 ct1 fs1 →
    StackMatches n.ram n.s (ct1 ++ fs1.flatMap Frame.bytes) →
    n.s.toNat + (ct1 ++ fs1.flatMap Frame.bytes).length ≤ 0xFF →
    FramesWF n n.pc k2 d2 ct2 fs2 →
    StackMatches n.ram n.s (ct2 ++ fs2.flatMap Frame.bytes) →
    n.s.toNat + (ct2 ++ fs2.flatMap Frame.bytes).length ≤ 0xFF →
    (match fs1 with
      | Frame.call 0x8E69 _ _ _ :: rest =>
          n.x = 0x00 ∧ 0x8E6A ≤ n.pc ∧ n.pc ≤ 0x8E91 ∧ ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ rest
      | _ => ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ fs1) →
    (match fs2 with
      | Frame.call 0x8E69 _ _ _ :: rest =>
          n.x = 0x00 ∧ 0x8E6A ≤ n.pc ∧ n.pc ≤ 0x8E91 ∧ ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ rest
      | _ => ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ fs2) := by
  intro hwf1 hsm1 hlen1 hwf2 hsm2 hlen2 hinv
  rcases hwf1 with ⟨hsh1, hk1, hbody1⟩
  rcases hwf2 with ⟨hsh2, hk2, hbody2⟩
  rw [hsh1] at hsh2
  injection hsh2 with hkd
  injection hkd with hk_eq hd_eq
  subst hk_eq hd_eq
  by_cases hje : inJumpEngine n.pc = true
  · simp only [hje, ↓reduceIte] at hbody1 hbody2
    rcases hbody1 with ⟨rfl, rfl, s1, l1, i1, rem1, rest1, rfl, _, _, ht1, hp1⟩
    rcases hbody2 with ⟨rfl, _, s2, l2, i2, rem2, rest2, rfl, _, _, ht2, hp2⟩
    have hrem1 := rem_of_jumpEnginePcInv hp1
    have hrem2 := rem_of_jumpEnginePcInv hp2
    have hrem_eq : rem1 = rem2 := hrem1.trans hrem2.symm
    subst hrem_eq
    have hrest_eq : rest1 = rest2 := by
      rcases hp1 with ⟨hpc, rfl, _⟩ | ⟨hpc, rfl, _⟩ | ⟨hpc, rfl, _⟩ | ⟨hpc, rfl, _⟩ | ⟨hpc, rfl, _⟩ |
        ⟨hpc, rfl, _⟩ | ⟨hpc, rfl, _⟩ | ⟨hpc, rfl, _⟩ | ⟨hpc, rfl, _⟩ | ⟨hpc, rfl, _⟩ |
        ⟨hpc, rfl, _⟩ | ⟨hpc, rfl, _⟩ | ⟨hpc, rfl, _⟩
      · simp only [List.nil_append, List.flatMap_cons] at hsm1 hsm2 hlen1 hlen2
        rcases stackMatches_pop1 hlen1 hsm1 with ⟨_, hm1', hl1'⟩
        rcases stackMatches_pop1 hl1' hm1' with ⟨_, hm1'', hl1''⟩
        rcases stackMatches_pop1 hlen2 hsm2 with ⟨_, hm2', hl2'⟩
        rcases stackMatches_pop1 hl2' hm2' with ⟨_, hm2'', hl2''⟩
        exact (framesTailWF_unique n.ram rest1 rest2 1 2 [] [] (n.s + 1 + 1)
          (by simpa using ht1) (by simpa using ht2)
          (by simpa using hm1'') (by simpa using hm2'')
          (by simpa using hl1'') (by simpa using hl2'')).2
      · simp only [List.nil_append, List.flatMap_cons] at hsm1 hsm2 hlen1 hlen2
        rcases stackMatches_pop1 hlen1 hsm1 with ⟨_, hm1', hl1'⟩
        rcases stackMatches_pop1 hl1' hm1' with ⟨_, hm1'', hl1''⟩
        rcases stackMatches_pop1 hlen2 hsm2 with ⟨_, hm2', hl2'⟩
        rcases stackMatches_pop1 hl2' hm2' with ⟨_, hm2'', hl2''⟩
        exact (framesTailWF_unique n.ram rest1 rest2 1 2 [] [] (n.s + 1 + 1)
          (by simpa using ht1) (by simpa using ht2)
          (by simpa using hm1'') (by simpa using hm2'')
          (by simpa using hl1'') (by simpa using hl2'')).2
      · simp only [List.nil_append, List.flatMap_cons] at hsm1 hsm2 hlen1 hlen2
        rcases stackMatches_pop1 hlen1 hsm1 with ⟨_, hm1', hl1'⟩
        rcases stackMatches_pop1 hl1' hm1' with ⟨_, hm1'', hl1''⟩
        rcases stackMatches_pop1 hlen2 hsm2 with ⟨_, hm2', hl2'⟩
        rcases stackMatches_pop1 hl2' hm2' with ⟨_, hm2'', hl2''⟩
        exact (framesTailWF_unique n.ram rest1 rest2 1 2 [] [] (n.s + 1 + 1)
          (by simpa using ht1) (by simpa using ht2)
          (by simpa using hm1'') (by simpa using hm2'')
          (by simpa using hl1'') (by simpa using hl2'')).2
      · simp only [List.nil_append, List.flatMap_cons] at hsm1 hsm2 hlen1 hlen2
        rcases stackMatches_pop1 hlen1 hsm1 with ⟨_, hm1', hl1'⟩
        rcases stackMatches_pop1 hlen2 hsm2 with ⟨_, hm2', hl2'⟩
        exact (framesTailWF_unique n.ram rest1 rest2 1 2 [] [] (n.s + 1)
          (by simpa using ht1) (by simpa using ht2)
          (by simpa using hm1') (by simpa using hm2')
          (by simpa using hl1') (by simpa using hl2')).2
      · simp only [List.nil_append, List.flatMap_cons] at hsm1 hsm2 hlen1 hlen2
        rcases stackMatches_pop1 hlen1 hsm1 with ⟨_, hm1', hl1'⟩
        rcases stackMatches_pop1 hlen2 hsm2 with ⟨_, hm2', hl2'⟩
        exact (framesTailWF_unique n.ram rest1 rest2 1 2 [] [] (n.s + 1)
          (by simpa using ht1) (by simpa using ht2)
          (by simpa using hm1') (by simpa using hm2')
          (by simpa using hl1') (by simpa using hl2')).2
      all_goals
        simp only [List.nil_append, List.flatMap_cons, Frame.bytes, List.nil_append] at hsm1 hsm2 hlen1 hlen2
        exact (framesTailWF_unique n.ram rest1 rest2 1 2 [] [] n.s
          (by simpa using ht1) (by simpa using ht2)
          (by simpa using hsm1) (by simpa using hsm2)
          (by simpa using hlen1) (by simpa using hlen2)).2
    dsimp only at hinv ⊢
    intro ck cd cts hmem
    have hmem' : Frame.call 0x8E69 ck cd cts ∈ rest2 := by
      rcases List.mem_cons.mp hmem with hhead | hr
      · cases hhead
      · exact hr
    rw [← hrest_eq] at hmem'
    exact hinv ck cd cts (List.mem_cons_of_mem _ hmem')
  · have hje_f : inJumpEngine n.pc = false := Bool.eq_false_iff.mpr hje
    simp only [hje_f, Bool.false_eq_true, ↓reduceIte] at hbody1 hbody2
    have heq := framesTailWF_unique n.ram fs1 fs2 k1 d1 ct1 ct2 n.s
      hbody1 hbody2 hsm1 hsm2 hlen1 hlen2
    rcases heq with ⟨_, rfl⟩
    cases fs1 with
    | nil => exact hinv
    | cons f rest =>
      cases f with
      | call ret ck cd cts =>
        by_cases h69 : ret = 0x8E69
        · subst h69; exact hinv
        · have hnot : ∀ ck' cd' cts', Frame.call 0x8E69 ck' cd' cts' ∉ Frame.call ret ck cd cts :: rest := by
            split at hinv
            · simp only [List.cons.injEq, Frame.call.injEq, h69, false_and] at *
            · exact hinv
          split
          · simp only [List.cons.injEq, Frame.call.injEq, h69, false_and] at *
          · exact hnot
      | disp _ _ _ _ => exact hinv
      | nmi _ _ _ _ _ => exact hinv

private theorem smbPrg_get_eq_romByteAt' (a : UInt16) (ha : a ≥ 0x8000) :
    smbPrg.get! (a - 0x8000).toNat = romByteAt a := by
  have hlt : ¬ (a < 0x8000) := UInt16.not_lt.mpr ha
  rw [← cfgPrg_eq_smbPrg]
  unfold romByteAt
  simp only [hlt, ↓reduceIte]

private theorem le_of_eq {a b : Nat} (h : a = b) : a ≤ b := Nat.le_of_eq h

private theorem u16_reconstruct (w : UInt16) :
    w.toUInt8.toUInt16 ||| ((w >>> 8).toUInt8.toUInt16 <<< 8) = w := by
  apply UInt16.toNat.inj
  rw [u16_lo_hi_toNat', UInt16.toNat_toUInt8, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight,
    show (8 : UInt16).toNat % 16 = 8 from rfl, Nat.shiftRight_eq_div_pow]
  have hw := UInt16.toNat_lt w
  omega

private theorem ui16_add3_sub1 (x : UInt16) (hx : x.toNat + 3 < 0x10000) : x + 3 - 1 = x + 2 := by
  apply UInt16.toNat.inj
  have h3 : (x + 3).toNat = x.toNat + 3 := by
    rw [UInt16.toNat_add]; change (x.toNat + 3) % 65536 = _; omega
  rw [UInt16.toNat_sub_of_le (x + 3) 1 (UInt16.le_iff_toNat_le.mpr (by rw [h3]; change 1 ≤ x.toNat + 3; omega)),
    h3, UInt16.toNat_add]
  change x.toNat + 3 - 1 = (x.toNat + 2) % 65536
  omega

private theorem ba_get!_set!_eq {ram : ByteArray} {i : Nat} {v : UInt8}
    (hi : i < ram.size) : (ram.set! i v).get! i = v := by
  have hi' : i < (ram.set! i v).size := by rw [ByteArray.size_set!]; exact hi
  change (ram.set! i v).data[i]! = v
  rw [getElem!_pos (ram.set! i v).data i hi']
  exact ByteArray.getElem_set!_self ram i v hi

private theorem ba_get!_set!_ne {ram : ByteArray} {i j : Nat} {v : UInt8}
    (hj : j < ram.size) (hne : i ≠ j) :
    (ram.set! i v).get! j = ram.get! j := by
  have hj' : j < (ram.set! i v).size := by rw [ByteArray.size_set!]; exact hj
  change (ram.set! i v).data[j]! = ram.data[j]!
  rw [getElem!_pos (ram.set! i v).data j hj', getElem!_pos ram.data j hj]
  exact ByteArray.getElem_set!_ne ram i j v hne hj

private theorem iyr_addr_math' (lo hi y : UInt8) :
    let tr : UInt16 := lo.toUInt16 + y.toUInt16
    let ta : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
    (if tr &&& (0xFF00 : UInt16) != 0 then ta + 0x100 else ta) =
      (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + y.toUInt16 := by
  dsimp only
  have hlo := lo.toNat_lt; have hhi := hi.toNat_lt; have hy := y.toNat_lt
  have htr : (lo.toUInt16 + y.toUInt16).toNat = lo.toNat + y.toNat := by
    rw [UInt16.toNat_add]; change (lo.toNat + y.toNat) % 65536 = _; omega
  have hlow : ((lo.toUInt16 + y.toUInt16) &&& 0xFF) = (lo + y).toUInt16 := by
    apply UInt16.toNat.inj
    rw [UInt16.toNat_and, htr]
    change (lo.toNat + y.toNat) &&& 255 = (lo.toNat + y.toNat) % 256
    rw [Nat.and_two_pow_sub_one_eq_mod _ 8]
  rw [hlow]
  have hta_nat : ((lo + y).toUInt16 ||| (hi.toUInt16 <<< 8)).toNat =
      (lo.toNat + y.toNat) % 256 + hi.toNat * 256 := by
    rw [u16_lo_hi_toNat']; rfl
  have hrhs_nat : ((lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + y.toUInt16).toNat =
      (lo.toNat + hi.toNat * 256 + y.toNat) % 65536 := by
    rw [UInt16.toNat_add, u16_lo_hi_toNat']; rfl
  by_cases hc : lo.toNat + y.toNat < 256
  · have hhi0 : ((lo.toUInt16 + y.toUInt16) &&& (0xFF00 : UInt16)) = 0 := by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi'
      simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]
      have hmask : ∀ j : Nat, j < 8 → ((0xFF00 : UInt16).toBitVec).getLsbD j = false := by decide
      by_cases h8 : i < 8
      · rw [hmask i h8]; simp
      · have hzero : (lo.toUInt16 + y.toUInt16).toBitVec.getLsbD i = false := by
          rw [BitVec.getLsbD, UInt16.toNat_toBitVec, htr]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show lo.toNat + y.toNat < 2 ^ 8 by omega)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ i by omega)))
        rw [hzero]; simp
    simp only [hhi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    apply UInt16.toNat.inj; rw [hta_nat, hrhs_nat]; omega
  · have hhi1 : ((lo.toUInt16 + y.toUInt16) &&& (0xFF00 : UInt16) != 0) = true := by
      have hne : ((lo.toUInt16 + y.toUInt16) &&& (0xFF00 : UInt16)) ≠ 0 := by
        intro h0
        have hb := congrArg (fun x : UInt16 => x.toBitVec.getLsbD 8) h0
        simp only [UInt16.toBitVec_and, BitVec.getLsbD_and] at hb
        have h1 : (0xFF00 : UInt16).toBitVec.getLsbD 8 = true := by decide
        have h2 : (lo.toUInt16 + y.toUInt16).toBitVec.getLsbD 8 = true := by
          rw [BitVec.getLsbD, UInt16.toNat_toBitVec, htr]
          have : (lo.toNat + y.toNat) / 256 = 1 := by omega
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, this]
        rw [h1, h2] at hb; cases hb
      exact bne_iff_ne.mpr hne
    simp only [hhi1, ↓reduceIte]
    apply UInt16.toNat.inj; rw [UInt16.toNat_add, hta_nat, hrhs_nat]
    change ((lo.toNat + y.toNat) % 256 + hi.toNat * 256 + 256) % 65536 = _
    omega

private theorem ui8_sub_sub_one' (s : UInt8) : s - 1 - 1 = s - 2 := by
  revert s; decide

private theorem push_ram' (n : Nes) (v : UInt8) :
    ((push v).run n).2.ram = n.ram.set! (stackAddr n.s &&& 0x7FF).toNat v := by
  rw [push_run, rawWrite_ram]
  have hlt : (0x100 ||| n.s.toUInt16) < 0x2000 := stackAddr_lt_2000 n.s
  simp only [hlt, ↓reduceIte]; rfl

private theorem exec_jsr_state' (s : Nes) :
    ((exec Mn.JSR).run s).2.pc = s.ta ∧
    ((exec Mn.JSR).run s).2.s = s.s - 2 ∧
    ((exec Mn.JSR).run s).2.a = s.a ∧
    ((exec Mn.JSR).run s).2.x = s.x ∧
    ((exec Mn.JSR).run s).2.prg = s.prg ∧
    ((exec Mn.JSR).run s).2.ram =
      ((s.ram.set! (stackAddr s.s &&& 0x7FF).toNat ((s.pc - 1) >>> 8).toUInt8).set!
        (stackAddr (s.s - 1) &&& 0x7FF).toNat (s.pc - 1).toUInt8) := by
  simp only [exec, StateT.run_bind, StateT.run_get, StateT.run_modify, bindId, pureId]
  obtain ⟨m1, hm1⟩ : ∃ m1, (rd s.pc).run s = m1 := ⟨_, rfl⟩
  have hm1_pc : m1.2.pc = s.pc := by rw [← hm1]; change (busRead s s.pc).1.pc = s.pc; rw [busRead_pc]
  have hm1_s : m1.2.s = s.s := by rw [← hm1]; change (busRead s s.pc).1.s = s.s; rw [busRead_s]
  have hm1_a : m1.2.a = s.a := by rw [← hm1]; change (busRead s s.pc).1.a = s.a; rw [busRead_a]
  have hm1_x : m1.2.x = s.x := by rw [← hm1]; change (busRead s s.pc).1.x = s.x; rw [busRead_x]
  have hm1_ta : m1.2.ta = s.ta := by rw [← hm1]; change (busRead s s.pc).1.ta = s.ta; rw [busRead_ta]
  have hm1_prg : m1.2.prg = s.prg := by rw [← hm1]; change (busRead s s.pc).1.prg = s.prg; rw [busRead_prg]
  have hm1_ram : m1.2.ram = s.ram := by rw [← hm1]; change (busRead s s.pc).1.ram = s.ram; rw [busRead_ram]
  rw [hm1, hm1_pc]
  obtain ⟨m2, hm2⟩ : ∃ m2, (push ((s.pc - 1) >>> 8).toUInt8).run m1.2 = m2 := ⟨_, rfl⟩
  have hm2_s : m2.2.s = s.s - 1 := by rw [← hm2, push_run, rawWrite_s]; simp [hm1_s]
  have hm2_a : m2.2.a = s.a := by rw [← hm2, push_run, rawWrite_a]; exact hm1_a
  have hm2_x : m2.2.x = s.x := by rw [← hm2, push_run, rawWrite_x]; exact hm1_x
  have hm2_ta : m2.2.ta = s.ta := by rw [← hm2, push_run, rawWrite_ta]; exact hm1_ta
  have hm2_prg : m2.2.prg = s.prg := by rw [← hm2, push_run, rawWrite_prg]; exact hm1_prg
  have hm2_ram : m2.2.ram = s.ram.set! (stackAddr s.s &&& 0x7FF).toNat ((s.pc - 1) >>> 8).toUInt8 := by
    rw [← hm2, push_ram', hm1_s, hm1_ram]
  rw [hm2]
  have hp2 : (push (s.pc - 1).toUInt8).run m2.2 =
      ((), rawWrite { m2.2 with s := m2.2.s - 1 } (stackAddr m2.2.s) (s.pc - 1).toUInt8) := push_run _ _
  have hr_ram : ((push (s.pc - 1).toUInt8).run m2.2).2.ram =
      (s.ram.set! (stackAddr s.s &&& 0x7FF).toNat ((s.pc - 1) >>> 8).toUInt8).set!
        (stackAddr (s.s - 1) &&& 0x7FF).toNat (s.pc - 1).toUInt8 := by
    rw [push_ram', hm2_ram, hm2_s]
  rw [hp2]
  refine ⟨by simp [rawWrite_ta, hm2_ta],
    by rw [rawWrite_s]; simp only [hm2_s, ui8_sub_sub_one'],
    by rw [rawWrite_a]; exact hm2_a,
    by rw [rawWrite_x]; exact hm2_x,
    by simp [rawWrite_prg, hm2_prg],
    by rw [← hp2]; exact hr_ram⟩

private theorem exec_pha_state' (s : Nes) :
    ((exec Mn.PHA).run s).2 = rawWrite { s with s := s.s - 1 } (stackAddr s.s) s.a := by
  dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
  rw [StateT.run_bind, StateT.run_get, pureId, bindId, push_run]; rfl

private theorem exec_php_state' (s : Nes) :
    ((exec Mn.PHP).run s).2 = rawWrite { s with s := s.s - 1 } (stackAddr s.s) (s.p ||| Flag.B ||| Flag.U) := by
  dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
  rw [StateT.run_bind, StateT.run_get, pureId, bindId, push_run]; rfl

private theorem je_lda_iyr04' (n : Nes) (hprg : n.prg = smbPrg)
    (hrom1 : n.pc + 1 ≥ 0x8000) (h04 : romByteAt (n.pc + 1) = 0x04)
    (lo hi : UInt8) (hram4 : n.ram.get! 4 = lo) (hram5 : n.ram.get! 5 = hi)
    (htgt : ((lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + n.y.toUInt16) ≥ 0x8000) :
    let a := (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + n.y.toUInt16
    let s2 := ((do let _ ← fetch; addr .iyr; exec .LDA).run n).2
    s2.pc = n.pc + 2 ∧ s2.s = n.s ∧ s2.y = n.y ∧ s2.ram = n.ram ∧ s2.prg = smbPrg ∧
    s2.a = romByteAt a := by
  obtain ⟨s1, hs1⟩ : ∃ s1, (fetch.run n).2 = s1 := ⟨_, rfl⟩
  have h1pc : s1.pc = n.pc + 1 := by rw [← hs1, fetch_run_pc]
  have h1prg : s1.prg = smbPrg := by rw [← hs1, fetch_run_prg, hprg]
  have h1ram : s1.ram = n.ram := by rw [← hs1, fetch_run_ram]
  have h1s : s1.s = n.s := by rw [← hs1, fetch_run_s]
  have h1y : s1.y = n.y := by rw [← hs1, fetch_run_y]
  have had_s : ((addr Mode.iyr).run s1).2.s = n.s := by rw [addr_run_s .iyr, h1s]
  have had_y : ((addr Mode.iyr).run s1).2.y = n.y := by rw [addr_run_y, h1y]
  have had_ram : ((addr Mode.iyr).run s1).2.ram = n.ram := by rw [addr_run_ram, h1ram]
  have had_prg : ((addr Mode.iyr).run s1).2.prg = smbPrg := by rw [addr_prg, h1prg]
  have had_pc : ((addr Mode.iyr).run s1).2.pc = n.pc + 2 := by
    rw [addr_pcM, h1pc, UInt16.add_assoc]; rfl
  have had_rm : ((addr Mode.iyr).run s1).2.rm = romByteAt ((lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + n.y.toUInt16) := by
    dsimp only [addr, mIy]
    rw [StateT.run_bind, bindId]
    have hp : (fetch.run s1).1 = 0x04 := by rw [fetch_eq_romByteAt s1 (by rw [h1pc]; exact hrom1) h1prg, h1pc, h04]
    obtain ⟨m1, hm1⟩ : ∃ m1, (fetch.run s1).2 = m1 := ⟨_, rfl⟩
    have hm1_ram : m1.ram = n.ram := by rw [← hm1, fetch_run_ram, h1ram]
    have hm1_y : m1.y = n.y := by rw [← hm1, fetch_run_y, h1y]
    have hm1_prg : m1.prg = smbPrg := by rw [← hm1, fetch_run_prg, h1prg]
    rw [hp, hm1, StateT.run_bind, bindId]
    have hlo_v : ((rd (0x04 : UInt8).toUInt16).run m1).1 = lo := by
      change ((rd 4).run m1).1 = lo
      rw [rd_ram_val m1 4 (by decide), hm1_ram]; exact hram4
    obtain ⟨m2, hm2⟩ : ∃ m2, (rd (0x04 : UInt8).toUInt16).run m1 = m2 := ⟨_, rfl⟩
    have hm2_v : m2.1 = lo := hm2 ▸ hlo_v
    have hm2_ram : m2.2.ram = n.ram := by rw [← hm2, rd_run_ram, hm1_ram]
    have hm2_y : m2.2.y = n.y := by rw [← hm2, rd_run_y, hm1_y]
    have hm2_prg : m2.2.prg = smbPrg := by rw [← hm2, rd_prg, hm1_prg]
    rw [hm2, StateT.run_bind, StateT.run_get, bindId, pureId, hm2_v, hm2_y]
    rw [StateT.run_bind, bindId]
    have hhi_v : ((rd ((0x04 : UInt8) + 1).toUInt16).run m2.2).1 = hi := by
      change ((rd 5).run m2.2).1 = hi
      rw [rd_ram_val m2.2 5 (by decide), hm2_ram]; exact hram5
    obtain ⟨m3, hm3⟩ : ∃ m3, (rd ((0x04 : UInt8) + 1).toUInt16).run m2.2 = m3 := ⟨_, rfl⟩
    have hm3_v : m3.1 = hi := hm3 ▸ hhi_v
    have hm3_prg : m3.2.prg = smbPrg := by rw [← hm3, rd_prg, hm2_prg]
    rw [hm3, hm3_v, StateT.run_bind, bindId]
    let tr : UInt16 := lo.toUInt16 + n.y.toUInt16
    let ta : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
    have hmath := iyr_addr_math' lo hi n.y
    dsimp only at hmath
    obtain ⟨m4, hm4⟩ : ∃ m4, (rdM ta).run m3.2 = m4 := ⟨_, rfl⟩
    have hm4_rm : m4.2.rm = (busRead m3.2 ta).2 := by rw [← hm4]; rfl
    have hm4_prg : m4.2.prg = smbPrg := by rw [← hm4]; exact (rd_prg ta m3.2).trans hm3_prg
    change ((if tr &&& (0xFF00 : UInt16) != 0 then do setTa (ta + 0x100); if true then rdM (ta + 0x100) else pure ()
                else setTa ta).run ((rdM ta).run m3.2).2).2.rm = _
    rw [hm4]
    have hrd_rm : ∀ m a, ((rdM a).run m).2.rm = (busRead m a).2 := fun _ _ => rfl
    have hsta_rm : ∀ m a, ((setTa a).run m).2.rm = m.rm := fun _ _ => rfl
    have hsta_prg : ∀ m a, ((setTa a).run m).2.prg = m.prg := fun _ _ => rfl
    by_cases hcr : (tr &&& (0xFF00 : UInt16) != 0) = true
    · simp only [hcr, ↓reduceIte, StateT.run_bind, bindId, hrd_rm]
      have hcr' : ((lo.toUInt16 + n.y.toUInt16) &&& (0xFF00 : UInt16) != 0) = true := hcr
      simp only [hcr', ↓reduceIte] at hmath
      dsimp only [tr, ta]
      rw [hmath, busRead_rom _ _ htgt, hsta_prg, hm4_prg]
      exact smbPrg_get_eq_romByteAt' _ htgt
    · have hcrf : ((lo.toUInt16 + n.y.toUInt16) &&& (0xFF00 : UInt16) != 0) = false := Bool.eq_false_iff.mpr hcr
      simp only [show (tr &&& (0xFF00 : UInt16) != 0) = false from hcrf, Bool.false_eq_true, ↓reduceIte,
        hsta_rm, hm4_rm]
      simp only [hcrf, Bool.false_eq_true, ↓reduceIte] at hmath
      dsimp only [tr, ta]
      rw [hmath, busRead_rom _ _ htgt, hm3_prg]
      exact smbPrg_get_eq_romByteAt' _ htgt
  dsimp only
  rw [StateT.run_bind, bindId, hs1, StateT.run_bind, bindId]
  have hexec : ∀ s : Nes, ((exec .LDA).run s).2 = { s with a := s.rm, p := setNZ s.p s.rm } := fun _ => rfl
  rw [hexec]
  exact ⟨had_pc, had_s, had_y, had_ram, had_prg, had_rm⟩

private theorem exec_ram_eq_of_other (mn : Mn)
    (hoff : OfficialMn mn = true) (hnb : mn ≠ .BRK) (hnj : mn ≠ .JAM)
    (hnw : writesNonStackMemB mn = false)
    (hpha : mn ≠ .PHA) (hphp : mn ≠ .PHP) (hjsr : mn ≠ .JSR) (s : Nes) :
    ((exec mn).run s).2.ram = s.ram := by
  have hbr' : ∀ mn', BranchMn mn' = true → ((exec mn').run s).2.ram = s.ram :=
    fun mn' hb => exec_ram_of_branch mn' hb s
  have pullS_ram : ∀ t : Nes, (pullS.run t).2.ram = t.ram := fun _ => rfl
  have setA_ram : ∀ (v : UInt8) (t : Nes), ((setA v).run t).2.ram = t.ram := fun _ _ => rfl
  have modP_ram : ∀ (f : UInt8 → UInt8) (t : Nes), ((modP f).run t).2.ram = t.ram := fun _ _ => rfl
  have hpla : ∀ t, ((exec .PLA).run t).2.ram = t.ram := fun t => by
    simp only [exec, StateT.run_bind, StateT.run_get, pureId, bindId, pullS_ram, rd_run_ram, setA_ram]
  have hplp : ∀ t, ((exec .PLP).run t).2.ram = t.ram := fun t => by
    simp only [exec, StateT.run_bind, StateT.run_get, pureId, bindId, pullS_ram, rd_run_ram, modP_ram]
  have hrts : ∀ t, ((exec .RTS).run t).2.ram = t.ram := fun t => by
    simp only [exec, StateT.run_bind, StateT.run_get, StateT.run_modify, pureId, bindId, pullS_ram, rd_run_ram]
  have hrti : ∀ t, ((exec .RTI).run t).2.ram = t.ram := fun t => by
    simp only [exec, StateT.run_bind, StateT.run_get, StateT.run_modify, pureId, bindId, pullS_ram, rd_run_ram, modP_ram]
  cases mn with
  | BRK => exact False.elim (hnb rfl)
  | JAM => exact False.elim (hnj rfl)
  | PHA => exact False.elim (hpha rfl)
  | PHP => exact False.elim (hphp rfl)
  | JSR => exact False.elim (hjsr rfl)
  | PLA => exact hpla s
  | PLP => exact hplp s
  | RTS => exact hrts s
  | RTI => exact hrti s
  | STA | STX | STY | ASL | LSR | ROL | ROR | INC | DEC => simp [writesNonStackMemB] at hnw
  | BCC => exact hbr' .BCC rfl
  | BCS => exact hbr' .BCS rfl
  | BEQ => exact hbr' .BEQ rfl
  | BMI => exact hbr' .BMI rfl
  | BNE => exact hbr' .BNE rfl
  | BPL => exact hbr' .BPL rfl
  | BVC => exact hbr' .BVC rfl
  | BVS => exact hbr' .BVS rfl
  | LDA | LDX | LDY | EOR | AND | ORA | ADC | SBC | CMP | CPX | CPY | BIT
  | INX | INY | DEX | DEY | TAX | TXA | TAY | TYA | TSX | TXS | AAL | LAR | RAL | RAR
  | JMP | CLC | SEC | CLI | SEI | CLV | CLD | SED | NOP => rfl
  | SLO | RLA | SRE | RRA | SAX | LAX | DCP | ISC | ANC | ALR | ARR | ANE | SBX | USB | SHY | SHX | TAS | SHA | LXA | LAS =>
      simp [OfficialMn] at hoff

private def AXPres {α : Type} (m : M α) : Prop :=
  ∀ s : Nes, (m.run s).2.a = s.a ∧ (m.run s).2.x = s.x
private theorem axPres_get : AXPres (get : M Nes) := fun _ => ⟨rfl, rfl⟩
private theorem axPres_getTa : AXPres getTa := fun _ => ⟨rfl, rfl⟩
private theorem axPres_bind {α β : Type} {f : M α} {g : α → M β}
    (hf : AXPres f) (hg : ∀ a, AXPres (g a)) : AXPres (f >>= g) := by
  intro s
  have h1 := hf s
  have h2 := hg (f.run s).1 (f.run s).2
  rw [StateT.run_bind]
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
private theorem axPres_rd (a : UInt16) : AXPres (rd a) :=
  fun s => ⟨busRead_a s a, busRead_x s a⟩
private theorem axPres_ite {α : Type} (c : Prop) [Decidable c] (f g : M α)
    (hf : AXPres f) (hg : AXPres g) : AXPres (if c then f else g) := by
  intro s; by_cases h : c <;> simp [h, hf s, hg s]
private theorem axPres_modify {f : Nes → Nes} (ha : ∀ s, (f s).a = s.a) (hx : ∀ s, (f s).x = s.x) :
    AXPres (modify f) := fun s => ⟨ha s, hx s⟩

private theorem branch_pres_ax (c : Bool) : AXPres (branch c) := by
  unfold branch
  cases c
  · exact fun _ => ⟨rfl, rfl⟩
  · simp only [↓reduceIte]
    refine axPres_bind axPres_get fun _ => axPres_bind (axPres_rd _) fun _ =>
      axPres_bind axPres_getTa fun _ =>
        axPres_ite _ _ _
          (axPres_bind (axPres_rd _) fun _ => axPres_modify (fun _ => rfl) (fun _ => rfl))
          (axPres_modify (fun _ => rfl) (fun _ => rfl))

private def XPres2 {α : Type} (m : M α) : Prop := ∀ s : Nes, (m.run s).2.x = s.x
private theorem xPres2_pure {α : Type} (a : α) : XPres2 (pure a : M α) := fun _ => rfl
private theorem xPres2_get : XPres2 (get : M Nes) := fun _ => rfl
private theorem xPres2_bind {α β : Type} {f : M α} {g : α → M β}
    (hf : XPres2 f) (hg : ∀ a, XPres2 (g a)) : XPres2 (f >>= g) := by
  intro s; change ((g (f.run s).1).run (f.run s).2).2.x = s.x; rw [hg, hf]
private theorem xPres2_getTa : XPres2 getTa := fun _ => rfl
private theorem xPres2_modP (f : UInt8 → UInt8) : XPres2 (modP f) := fun _ => rfl
private theorem xPres2_setA (v : UInt8) : XPres2 (setA v) := fun _ => rfl
private theorem xPres2_modify {f : Nes → Nes} (hf : ∀ s, (f s).x = s.x) : XPres2 (modify f) := hf
private theorem xPres2_wr (a : UInt16) (v : UInt8) : XPres2 (wr a v) :=
  fun s => rawWrite_x s a v
private theorem xPres2_rmw (f : UInt8 → Bool → UInt8 × Option Bool) : XPres2 (rmw f) := by
  intro s; unfold rmw
  rw [StateT.run_bind, bindId]; dsimp only [getTa]
  repeat rw [StateT.run_bind, bindId]
  have hw1 := rawWrite_x s s.ta s.rm
  exact (rawWrite_x _ _ _).trans hw1
private theorem xPres2_accOp (f : UInt8 → Bool → UInt8 × Bool) : XPres2 (accOp f) := by
  intro s; unfold accOp
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId]; rfl

private theorem exec_x_eq_of_other (mn : Mn)
    (hoff : OfficialMn mn = true) (hnb : mn ≠ .BRK) (hnj : mn ≠ .JAM)
    (hm : modifiesX mn = false) (s : Nes) :
    ((exec mn).run s).2.x = s.x := by
  have hbr : ∀ c, XPres2 (branch c) := fun c t => (branch_pres_ax c t).2
  have hpull : XPres2 pullS := fun _ => rfl
  have hrd : ∀ a, XPres2 (rd a) := fun a m => busRead_x m a
  have hpush : ∀ v, XPres2 (push v) := fun v m => by rw [push_run]; exact rawWrite_x _ _ v
  cases mn with
  | BRK => exact False.elim (hnb rfl)
  | JAM => exact False.elim (hnj rfl)
  | LDX | INX | DEX | TAX | TSX | LAX | LXA | LAS | SBX => simp [modifiesX] at hm
  | LDA => exact rfl
  | LDY => exact rfl
  | STA => exact xPres2_wr s.ta s.a s
  | STX => exact xPres2_wr s.ta s.x s
  | STY => exact xPres2_wr s.ta s.y s
  | EOR | AND | ORA =>
      dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
      exact xPres2_bind xPres2_get (fun _ => xPres2_setA _) s
  | ADC | SBC => exact rfl
  | CMP | CPX | CPY => exact rfl
  | BIT => exact rfl
  | INY | DEY | TAY => exact rfl
  | TXA | TYA | TXS => exact rfl
  | ASL | LSR | ROL | ROR | INC | DEC =>
      dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
      exact xPres2_rmw _ s
  | AAL | LAR | RAL | RAR =>
      dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
      exact xPres2_accOp _ s
  | BCC | BCS | BEQ | BMI | BNE | BPL | BVC | BVS => exact hbr _ s
  | JMP | CLC | SEC | CLI | SEI | CLV | CLD | SED | NOP => rfl
  | PHA | PHP =>
      dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
      exact (xPres2_bind xPres2_get fun _ => hpush _) s
  | PLA =>
      dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
      exact (xPres2_bind hpull fun a => xPres2_bind (xPres2_bind xPres2_get fun n => hrd n.pc) fun _ =>
        xPres2_bind (hrd a) fun v => xPres2_setA v) s
  | PLP =>
      dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
      exact (xPres2_bind hpull fun a => xPres2_bind (xPres2_bind xPres2_get fun n => hrd n.pc) fun _ =>
        xPres2_bind (hrd a) fun p => xPres2_modP (fun _ => p &&& 0xCF)) s
  | JSR =>
      dsimp only [exec]; simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, pureId, bindId, push_run]
      exact (rawWrite_x _ _ _).trans ((rawWrite_x _ _ _).trans (busRead_x _ _))
  | RTS =>
      dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
      exact (xPres2_bind hpull fun loA => xPres2_bind (xPres2_bind xPres2_get fun n => hrd n.pc) fun _ =>
        xPres2_bind (xPres2_bind xPres2_get fun n => hrd n.pc) fun _ =>
          xPres2_bind (hrd loA) fun _ => xPres2_bind hpull fun hiA =>
            xPres2_bind (hrd hiA) fun _ => xPres2_modify fun _ => rfl) s
  | RTI =>
      dsimp only [exec]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, pureId, bindId, pullS, modP]
      exact (busRead_x _ _).trans ((busRead_x _ _).trans ((busRead_x _ _).trans (busRead_x _ _)))
  | SLO | RLA | SRE | RRA | SAX | DCP | ISC | ANC | ALR | ARR | ANE | USB | SHY | SHX | TAS | SHA =>
      simp [OfficialMn] at hoff

private theorem exec_a_sta (s : Nes) : ((exec .STA).run s).2.a = s.a :=
  rawWrite_a s s.ta s.a

private theorem exec_a_branch (mn : Mn) (hbr : BranchMn mn = true) (s : Nes) :
    ((exec mn).run s).2.a = s.a := by
  cases mn <;> simp [BranchMn] at hbr
  all_goals
    simp only [exec, flag, StateT.run_bind, StateT.run_get, pureId, bindId]
    exact (branch_pres_ax _ s).1

private def PcPres {α : Type} (m : M α) : Prop := ∀ s : Nes, (m.run s).2.pc = s.pc
private theorem pcPres_get : PcPres (get : M Nes) := fun _ => rfl
private theorem pcPres_getTa : PcPres getTa := fun _ => rfl
private theorem pcPres_bind {α β : Type} {f : M α} {g : α → M β}
    (hf : PcPres f) (hg : ∀ a, PcPres (g a)) : PcPres (f >>= g) := by
  intro s; change ((g (f.run s).1).run (f.run s).2).2.pc = s.pc; rw [hg, hf]
private theorem pcPres_wr (a : UInt16) (v : UInt8) : PcPres (wr a v) := fun s => rawWrite_pc s a v
private theorem pcPres_rd (a : UInt16) : PcPres (rd a) := fun s => busRead_pc s a
private theorem pcPres_push (v : UInt8) : PcPres (push v) := fun s => by rw [push_run, rawWrite_pc]
private theorem pcPres_pullS : PcPres pullS := fun _ => rfl
private theorem pcPres_modP (f : UInt8 → UInt8) : PcPres (modP f) := fun _ => rfl
private theorem pcPres_setA (v : UInt8) : PcPres (setA v) := fun _ => rfl
private theorem pcPres_rmw (f : UInt8 → Bool → UInt8 × Option Bool) : PcPres (rmw f) := by
  intro s; unfold rmw
  rw [StateT.run_bind, bindId]; dsimp only [getTa]
  repeat rw [StateT.run_bind, bindId]
  have h1 := rawWrite_pc s s.ta s.rm
  exact (rawWrite_pc _ _ _).trans h1

private theorem exec_pc_eq_of_other (mn : Mn)
    (hoff : OfficialMn mn = true) (hnb : mn ≠ .BRK) (hnj : mn ≠ .JAM)
    (hbr : BranchMn mn = false) (hjmp : mn ≠ .JMP) (hjsr : mn ≠ .JSR)
    (hrts : mn ≠ .RTS) (hrti : mn ≠ .RTI) (s : Nes) :
    ((exec mn).run s).2.pc = s.pc := by
  cases mn with
  | BRK => exact False.elim (hnb rfl)
  | JAM => exact False.elim (hnj rfl)
  | JMP => exact False.elim (hjmp rfl)
  | JSR => exact False.elim (hjsr rfl)
  | RTS => exact False.elim (hrts rfl)
  | RTI => exact False.elim (hrti rfl)
  | BCC | BCS | BEQ | BMI | BNE | BPL | BVC | BVS => simp [BranchMn] at hbr
  | STA =>
      dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
      exact (pcPres_bind pcPres_getTa fun ta => pcPres_bind pcPres_get fun n => pcPres_wr ta n.a) s
  | STX =>
      dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
      exact (pcPres_bind pcPres_getTa fun ta => pcPres_bind pcPres_get fun n => pcPres_wr ta n.x) s
  | STY =>
      dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
      exact (pcPres_bind pcPres_getTa fun ta => pcPres_bind pcPres_get fun n => pcPres_wr ta n.y) s
  | ASL | LSR | ROL | ROR | INC | DEC =>
      dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
      exact pcPres_rmw _ s
  | PHA | PHP =>
      dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
      exact (pcPres_bind pcPres_get fun _ => pcPres_push _) s
  | PLA =>
      dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
      exact (pcPres_bind pcPres_pullS fun a => pcPres_bind (pcPres_bind pcPres_get fun n => pcPres_rd n.pc) fun _ =>
        pcPres_bind (pcPres_rd a) fun v => pcPres_setA v) s
  | PLP =>
      dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
      exact (pcPres_bind pcPres_pullS fun a => pcPres_bind (pcPres_bind pcPres_get fun n => pcPres_rd n.pc) fun _ =>
        pcPres_bind (pcPres_rd a) fun p => pcPres_modP (fun _ => p &&& 0xCF)) s
  | LDA | LDX | LDY | EOR | AND | ORA | ADC | SBC | CMP | CPX | CPY | BIT
  | INX | INY | DEX | DEY | TAX | TXA | TAY | TYA | TSX | TXS
  | AAL | LAR | RAL | RAR | CLC | SEC | CLI | SEI | CLV | CLD | SED | NOP => rfl
  | SLO | RLA | SRE | RRA | SAX | LAX | DCP | ISC | ANC | ALR | ARR | ANE | SBX | USB | SHY | SHX | TAS | SHA | LXA | LAS =>
      simp [OfficialMn] at hoff

private theorem exec_branch_pc_full (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hlt : n.pc.toNat + 2 < 0x10000) (hmd : staticMode n.pc = .rel) (hbr : BranchMn (staticMn n.pc) = true) :
    let s1 := ((addr (staticMode n.pc)).run (fetch.run n).2).2
    let s2 := ((exec (staticMn n.pc)).run s1).2
    s2.pc = if BranchCond (staticMn n.pc) n.p then
      n.pc + 2 + signExtend (romByteAt (n.pc + 1))
    else n.pc + 2 := by
  obtain ⟨s0, hs0⟩ : ∃ s0, (fetch.run n).2 = s0 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr (staticMode n.pc)).run s0).2 = s1 := ⟨_, rfl⟩
  have hs0_pc : s0.pc = n.pc + 1 := by rw [← hs0, fetch_run_pc]
  have hs0_prg : s0.prg = smbPrg := by rw [← hs0, fetch_run_prg, hprg]
  have hs1_pc : s1.pc = n.pc + 2 := by rw [← hs1, ← hs0, postFetch_addr_pc, hmd]; rfl
  have hs1_p : s1.p = n.p := by rw [← hs1, addr_run_p, ← hs0, fetch_run_p]
  have hpc1 : s0.pc ≥ 0x8000 := by
    rw [hs0_pc]
    exact UInt16.le_iff_toNat_le.mpr (by
      have hpc' : 32768 ≤ n.pc.toNat := UInt16.le_iff_toNat_le.mp hpc
      rw [UInt16.toNat_add]
      change 32768 ≤ (n.pc.toNat + 1) % 65536
      rw [Nat.mod_eq_of_lt (by omega)]
      omega)
  have hta : s1.ta = signExtend (romByteAt (n.pc + 1)) := by
    rw [← hs1, hmd, addr_rel_ta, fetch_eq_romByteAt s0 hpc1 hs0_prg, hs0_pc]
    rfl
  dsimp only
  rw [hs0, hs1, exec_branch _ hbr, branch_pc, hs1_p, hs1_pc, hta]

private theorem rmw_s_eq_local (f : UInt8 → Bool → UInt8 × Option Bool) (s : Nes) :
    ((rmw f).run s).2.s = s.s := by
  unfold rmw
  simp only [getTa, flag, modP, setRm, wr, StateT.run_bind, StateT.run_get,
    StateT.run_pure, modify, StateT.run_modifyGet, pureId, bindId]
  rw [rawWrite_s]; exact rawWrite_s s s.ta s.rm

private theorem rmw_ramSize_local (f : UInt8 → Bool → UInt8 × Option Bool) (s : Nes)
    (hsz : s.ram.size = 0x800) : ((rmw f).run s).2.ram.size = 0x800 := by
  rw [Bounds.rmw_ram_eq f s hsz]; split <;> simp [ByteArray.size_set!, hsz]

private theorem rmw_stackMatches_local (s1 : Nes) (hsz : s1.ram.size = 0x800)
    (bs : List UInt8) (hm : StackMatches s1.ram s1.s bs) (hlen : s1.s.toNat + bs.length ≤ 0xFF)
    (hnol : NotLiveStackAddr s1.s s1.ta) (f : UInt8 → Bool → UInt8 × Option Bool) :
    StackMatches ((rmw f).run s1).2.ram s1.s bs := by
  rw [Bounds.rmw_ram_eq f s1 hsz, ← rawWrite_ram s1 s1.ta _]
  exact stackMatches_rawWrite_of_not_live s1 s1.ta _ bs hsz hlen hnol hm

private theorem exec_asl_run (s : Nes) :
    (exec .ASL).run s = (rmw fun m c => match aslF m c with | (r, c') => (r, some c')).run s := by
  unfold exec; rw [StateT.run_bind, bindId, StateT.run_get]; rfl

private theorem exec_lsr_run (s : Nes) :
    (exec .LSR).run s = (rmw fun m c => match lsrF m c with | (r, c') => (r, some c')).run s := by
  unfold exec; rw [StateT.run_bind, bindId, StateT.run_get]; rfl

private theorem exec_rol_run (s : Nes) :
    (exec .ROL).run s = (rmw fun m c => match rolF m c with | (r, c') => (r, some c')).run s := by
  unfold exec; rw [StateT.run_bind, bindId, StateT.run_get]; rfl

private theorem exec_ror_run (s : Nes) :
    (exec .ROR).run s = (rmw fun m c => match rorF m c with | (r, c') => (r, some c')).run s := by
  unfold exec; rw [StateT.run_bind, bindId, StateT.run_get]; rfl

private theorem exec_inc_run (s : Nes) :
    (exec .INC).run s = (rmw fun m _ => (m + 1, none)).run s := by
  unfold exec; rw [StateT.run_bind, bindId, StateT.run_get]; rfl

private theorem exec_dec_run (s : Nes) :
    (exec .DEC).run s = (rmw fun m _ => (m - 1, none)).run s := by
  unfold exec; rw [StateT.run_bind, bindId, StateT.run_get]; rfl

private theorem stackMatches_exec_writesMem (n : Nes) (h : StackClosureInv n) (hs : ReducedStepSide n)
    (bs : List UInt8) (hm : StackMatches n.ram n.s bs) (hlen : n.s.toNat + bs.length ≤ 0xFF)
    (hw : writesMemMn (staticMn n.pc) = true) :
    let s1 := ((addr (staticMode n.pc)).run (fetch.run n).2).2
    let s2 := ((exec (staticMn n.pc)).run s1).2
    StackMatches s2.ram s1.s bs ∧ s2.s = n.s ∧ s2.ram.size = n.ram.size := by
  have hsp := stackClosureInv_sp_ge_dc n h
  rcases h with ⟨hsi, _, _, k, d, ct, fs, hwf, _⟩
  have hst := nodeStaticOk_of_shape hwf.1 hwf.2.1
  have hnol := notLiveStackAddr_of_highStack_safe_ge n hsi hsp hw hs.2.1 (fun hm => (hs.2.2.1.1 hm).1)
  obtain ⟨s0, hs0⟩ : ∃ s0, (fetch.run n).2 = s0 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr (staticMode n.pc)).run s0).2 = s1 := ⟨_, rfl⟩
  have hs1_ram : s1.ram = n.ram := by rw [← hs1, addr_run_ram, ← hs0, fetch_run_ram]
  have hs1_s : s1.s = n.s := by rw [← hs1, addr_run_s, ← hs0, fetch_run_s]
  have hs1_sz : s1.ram.size = 0x800 := by rw [hs1_ram, hsi.2.1]
  have hnol1 : NotLiveStackAddr s1.s s1.ta := by
    rw [hs1_s, ← hs1, ← hs0]; exact hnol
  have hm1 : StackMatches s1.ram s1.s bs := by rw [hs1_ram, hs1_s]; exact hm
  have hlen1 : s1.s.toNat + bs.length ≤ 0xFF := by rw [hs1_s]; exact hlen
  dsimp only
  rw [hs0, hs1]
  have hoff := hst.2.2.2.2.1
  cases hmn : staticMn n.pc <;> simp only [hmn] at hw hoff
  all_goals first
    | (dsimp [writesMemMn] at hw; exact absurd hw Bool.false_ne_true)
    | (dsimp [OfficialMn] at hoff; exact absurd hoff Bool.false_ne_true)
    | (rw [exec_sta_run]
       exact ⟨stackMatches_rawWrite_of_not_live s1 s1.ta s1.a bs hs1_sz hlen1 hnol1 hm1,
              (rawWrite_s s1 s1.ta s1.a).trans hs1_s,
              by rw [rawWrite_ram]; split <;> simp [ByteArray.size_set!, hs1_ram]⟩)
    | (rw [exec_stx_run]
       exact ⟨stackMatches_rawWrite_of_not_live s1 s1.ta s1.x bs hs1_sz hlen1 hnol1 hm1,
              (rawWrite_s s1 s1.ta s1.x).trans hs1_s,
              by rw [rawWrite_ram]; split <;> simp [ByteArray.size_set!, hs1_ram]⟩)
    | (rw [exec_sty_run]
       exact ⟨stackMatches_rawWrite_of_not_live s1 s1.ta s1.y bs hs1_sz hlen1 hnol1 hm1,
              (rawWrite_s s1 s1.ta s1.y).trans hs1_s,
              by rw [rawWrite_ram]; split <;> simp [ByteArray.size_set!, hs1_ram]⟩)
    | (
        have hrmw_steps : ∀ f : UInt8 → Bool → UInt8 × Option Bool,
            StackMatches ((rmw f).run s1).2.ram s1.s bs ∧
            ((rmw f).run s1).2.s = n.s ∧
            ((rmw f).run s1).2.ram.size = n.ram.size := fun f =>
          ⟨rmw_stackMatches_local s1 hs1_sz bs hm1 hlen1 hnol1 f,
           (rmw_s_eq_local f s1).trans hs1_s,
           by rw [rmw_ramSize_local f s1 hs1_sz, hsi.2.1]⟩
        first
          | (rw [exec_asl_run]; exact hrmw_steps _)
          | (rw [exec_lsr_run]; exact hrmw_steps _)
          | (rw [exec_rol_run]; exact hrmw_steps _)
          | (rw [exec_ror_run]; exact hrmw_steps _)
          | (rw [exec_inc_run]; exact hrmw_steps _)
          | (rw [exec_dec_run]; exact hrmw_steps _))

private theorem isPruned_branch_false (n : Nes) (hfl : FlagsHold n)
    (hsh : shapeAt n.pc = some (k, d)) (hk : k ≤ 2)
    {bit : UInt8} {cond : Bool} (hbf : branchFlag (staticMn n.pc) = some (bit, cond)) :
    let next := n.pc + modeLength (staticMode n.pc)
    let t := next + signExtend (romByteAt (n.pc + 1))
    isPruned n.pc (if BranchCond (staticMn n.pc) n.p then t else next) = false := by
  have hkk := stackKind_of_shape hsh hk
  have hbr : BranchMn (staticMn n.pc) = true := by
    cases hmn : staticMn n.pc <;> simp [hmn, branchFlag] at hbf <;> rfl
  have hmd : staticMode n.pc = .rel :=
    (stackKind_extract hsh hk).2.2.2.2.2.2.1 hbr
  cases hc : isPruned n.pc (if BranchCond (staticMn n.pc) n.p then
      n.pc + modeLength (staticMode n.pc) + signExtend (romByteAt (n.pc + 1))
    else n.pc + modeLength (staticMode n.pc)) with
  | false => exact hc
  | true =>
    exfalso
    have hmem : (n.pc, if BranchCond (staticMn n.pc) n.p then
        n.pc + modeLength (staticMode n.pc) + signExtend (romByteAt (n.pc + 1))
      else n.pc + modeLength (staticMode n.pc)) ∈ prunedEdges.toList := by
      unfold isPruned at hc; exact Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hc)
    have hchk := array_all_mem' prunedSoundCheck_true hmem
    dsimp only at hchk
    rw [hmd, hbf] at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hbit, hne⟩, hs_pr⟩
    have hfl_hold : (n.p &&& (flagsAt n.pc).1) = ((flagsAt n.pc).2 &&& (flagsAt n.pc).1) := hfl
    have hbit_eq : (n.p &&& bit) = ((flagsAt n.pc).2 &&& bit) := by
      have hmn_bits : bit = 0x01 ∨ bit = 0x02 ∨ bit = 0x40 ∨ bit = 0x80 := by
        cases hmn : staticMn n.pc <;> simp [hmn, branchFlag] at hbf <;>
          rcases hbf with ⟨rfl, _⟩ <;> simp
      have hmask_and : ∀ (p f m b : UInt8), (p &&& m) = (f &&& m) → (m &&& b) ≠ 0 →
          (b = 0x01 ∨ b = 0x02 ∨ b = 0x40 ∨ b = 0x80) → (p &&& b) = (f &&& b) := by
        intro p f m b hpf hmb hb
        have hmb_eq : m &&& b = b := by
          rcases hb with rfl | rfl | rfl | rfl
          · exact (by decide : ∀ x : UInt8, (x &&& 0x01) ≠ 0 → x &&& 0x01 = 0x01) m hmb
          · exact (by decide : ∀ x : UInt8, (x &&& 0x02) ≠ 0 → x &&& 0x02 = 0x02) m hmb
          · exact (by decide : ∀ x : UInt8, (x &&& 0x40) ≠ 0 → x &&& 0x40 = 0x40) m hmb
          · exact (by decide : ∀ x : UInt8, (x &&& 0x80) ≠ 0 → x &&& 0x80 = 0x80) m hmb
        calc p &&& b = p &&& (m &&& b) := by rw [hmb_eq]
          _ = (p &&& m) &&& b := by rw [UInt8.and_assoc]
          _ = (f &&& m) &&& b := by rw [hpf]
          _ = f &&& (m &&& b) := by rw [UInt8.and_assoc]
          _ = f &&& b := by rw [hmb_eq]
      exact hmask_and n.p (flagsAt n.pc).2 (flagsAt n.pc).1 bit hfl_hold hbit hmn_bits
    have hknown_eq : ((flagsAt n.pc).2 &&& bit != 0) = (n.p &&& bit != 0) := by
      rw [← hbit_eq]
    have hbc_eq : BranchCond (staticMn n.pc) n.p = (((flagsAt n.pc).2 &&& bit != 0) == cond) := by
      rw [hknown_eq]
      cases hmn : staticMn n.pc <;> simp [hmn, branchFlag] at hbf <;>
        rcases hbf with ⟨rfl, rfl⟩
      · cases hnp : (n.p &&& 0x01 != 0) <;> simp [BranchCond, Flag.C, hnp]
      · cases hnp : (n.p &&& 0x01 != 0) <;> simp [BranchCond, Flag.C, hnp]
      · cases hnp : (n.p &&& 0x02 != 0) <;> simp [BranchCond, Flag.Z, hnp]
      · cases hnp : (n.p &&& 0x80 != 0) <;> simp [BranchCond, Flag.N, hnp]
      · cases hnp : (n.p &&& 0x02 != 0) <;> simp [BranchCond, Flag.Z, hnp]
      · cases hnp : (n.p &&& 0x80 != 0) <;> simp [BranchCond, Flag.N, hnp]
      · cases hnp : (n.p &&& 0x40 != 0) <;> simp [BranchCond, Flag.V, hnp]
      · cases hnp : (n.p &&& 0x40 != 0) <;> simp [BranchCond, Flag.V, hnp]
    rw [hbc_eq] at hs_pr
    cases hkcond : ((flagsAt n.pc).2 &&& bit != 0) == cond
    · have hk' : ((flagsAt n.pc).2 &&& bit != 0) ≠ cond := by
        intro h; rw [h, beq_self_eq_true] at hkcond; cases hkcond
      simp only [hkcond, hk', Bool.false_eq_true, ↓reduceIte] at hs_pr
      exact hne (beq_iff_eq.mp hs_pr)
    · have hk' : ((flagsAt n.pc).2 &&& bit != 0) = cond := beq_iff_eq.mp hkcond
      rw [hk'] at hs_pr
      simp only [beq_self_eq_true, ↓reduceIte] at hs_pr
      exact hne (beq_iff_eq.mp hs_pr).symm

private theorem pre8046_nmiWriteSafe (n : Nes) (h : StackClosureInv n) (hs : ReducedStepSide n)
    (hpre : isPre8046Pc n.pc = true) :
    NmiWriteSafe ((addr (staticMode n.pc)).run (fetch.run n).2).2 (staticMn n.pc) := by
  intro hw
  rcases h with ⟨hsi, _, hapu, k, d, ct, fs, hwf, _⟩
  have hst := nodeStaticOk_of_shape hwf.1 hwf.2.1
  have hp := (pre8046_of_shape hwf.1 hwf.2.1).2.2 hpre
  rcases hp.2.2.2 hw with ⟨hmn, hmd⟩
  have hlt3 : n.pc.toNat + (modeLength (staticMode n.pc)).toNat < 0x10000 := hst.2.1
  have hs1_a : ((addr (staticMode n.pc)).run (fetch.run n).2).2.a = n.a := by
    rw [addr_run_a, fetch_run_a]
  have hmn_case : (staticMn n.pc = .STA ∧ (isPpuCtrl ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta = false ∨
      (((addr (staticMode n.pc)).run (fetch.run n).2).2.a &&& 0x80 != 0) = false)) ∨
      ((staticMn n.pc = .STX ∨ staticMn n.pc = .STY) ∧
        isPpuCtrl ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta = false) := by
    cases hsm : staticMode n.pc with
    | abw =>
      simp only [hsm] at hmd hlt3
      have hta : ((addr .abw).run (fetch.run n).2).2.ta = romWordAt (n.pc + 1) :=
        postFetch_addr_abw_ta n hsi.1 hst.1 hlt3
      rcases hmd with hppu | h8004
      · rcases hmn with ha | hx | hy
        · exact Or.inl ⟨ha, Or.inl (by rw [hta]; exact hppu)⟩
        · exact Or.inr ⟨Or.inl hx, by rw [hta]; exact hppu⟩
        · exact Or.inr ⟨Or.inr hy, by rw [hta]; exact hppu⟩
      · have ha10 : n.a = 0x10 := hapu.1 h8004
        refine Or.inl ⟨by rw [h8004]; decide, Or.inr ?_⟩
        rw [addr_run_a, fetch_run_a, ha10]; decide
    | abr =>
      simp only [hsm] at hmd hlt3
      have hta : ((addr .abr).run (fetch.run n).2).2.ta = romWordAt (n.pc + 1) :=
        postFetch_addr_abr_ta n hsi.1 hst.1 hlt3
      rcases hmd with hppu | h8004
      · rcases hmn with ha | hx | hy
        · exact Or.inl ⟨ha, Or.inl (by rw [hta]; exact hppu)⟩
        · exact Or.inr ⟨Or.inl hx, by rw [hta]; exact hppu⟩
        · exact Or.inr ⟨Or.inr hy, by rw [hta]; exact hppu⟩
      · have ha10 : n.a = 0x10 := hapu.1 h8004
        refine Or.inl ⟨by rw [h8004]; decide, Or.inr ?_⟩
        rw [addr_run_a, fetch_run_a, ha10]; decide
    | zpw =>
      simp only [hsm] at hmd hlt3
      have hta := postFetch_addr_zpw_ta n hsi.1 hst.1 hlt3
      have hu8 : ∀ v : UInt8, isPpuCtrl v.toUInt16 = false := by decide
      have hppu : isPpuCtrl ((addr .zpw).run (fetch.run n).2).2.ta = false := by rw [hta]; exact hu8 _
      rcases hmn with ha | hx | hy
      · exact Or.inl ⟨ha, Or.inl hppu⟩
      · exact Or.inr ⟨Or.inl hx, hppu⟩
      · exact Or.inr ⟨Or.inr hy, hppu⟩
    | zxw =>
      simp only [hsm] at hmd hlt3
      have hta := postFetch_addr_zxw_ta n hsi.1 hst.1 hlt3
      have hu8 : ∀ v : UInt8, isPpuCtrl v.toUInt16 = false := by decide
      have hppu : isPpuCtrl ((addr .zxw).run (fetch.run n).2).2.ta = false := by rw [hta]; exact hu8 _
      rcases hmn with ha | hx | hy
      · exact Or.inl ⟨ha, Or.inl hppu⟩
      · exact Or.inr ⟨Or.inl hx, hppu⟩
      · exact Or.inr ⟨Or.inr hy, hppu⟩
    | zyw =>
      simp only [hsm] at hmd hlt3
      have hta := postFetch_addr_zyw_ta n hsi.1 hst.1 hlt3
      have hu8 : ∀ v : UInt8, isPpuCtrl v.toUInt16 = false := by decide
      have hppu : isPpuCtrl ((addr .zyw).run (fetch.run n).2).2.ta = false := by rw [hta]; exact hu8 _
      rcases hmn with ha | hx | hy
      · exact Or.inl ⟨ha, Or.inl hppu⟩
      · exact Or.inr ⟨Or.inl hx, hppu⟩
      · exact Or.inr ⟨Or.inr hy, hppu⟩
    | iyw =>
      simp only [hsm] at hmd hlt3
      have h90dc : n.pc = 0x90DC := hmd
      have hmem : n.pc ∈ highStackIywSites := by rw [h90dc]; decide
      have hppu_iy := (hs.2.2.1.1 hmem).2.2.2.1
      have hta := postFetch_addr_iy_ta n .iyw (Or.inl rfl) hsi.1 hsi.2.1 hst.1 hlt3
      have hmn90dc : staticMn n.pc = .STA := by rw [h90dc]; decide
      exact Or.inl ⟨hmn90dc, Or.inl (by rw [hta]; exact hppu_iy)⟩
    | _ => simp only [hsm] at hmd
  rcases hmn_case with ⟨hsta, hsafe⟩ | ⟨hx_or_y, hppu⟩
  · exact Or.inl ⟨hsta, hsafe⟩
  · rcases hx_or_y with hx | hy
    · exact Or.inr (Or.inl ⟨hx, Or.inl hppu⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hy, Or.inl hppu⟩))

private theorem pre8046_nmiQuiet_step (n : Nes) (h : StackClosureInv n) (hs : ReducedStepSide n)
    (hq : NmiQuiet n) (hpre : isPre8046Pc n.pc = true) :
    NmiQuiet (cpuTick.run n).2 ∧
    (cpuTick.run n).2 =
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := by
  have hsi := h.1
  rcases h.2.2.2 with ⟨k, d, ct, fs, hwf, _⟩
  have hst := nodeStaticOk_of_shape hwf.1 hwf.2.1
  have hopc : (fetch.run n).1 = romByteAt n.pc := fetch_eq_romByteAt n hst.1 hsi.1
  have hsafe : match fetch.run n with
      | (opc, s1) =>
        match opTable[opc.toNat]! with
        | (mn, md) => NmiWriteSafe ((addr md).run s1).2 mn := by
    have hp : (fetch.run n) = (romByteAt n.pc, (fetch.run n).2) := Prod.ext hopc rfl
    rw [hp]; dsimp only
    exact pre8046_nmiWriteSafe n h hs hpre
  have hnq := cpuTick_nmiQuiet n hq hsafe
  refine ⟨hnq.1, ?_⟩
  have hstep := hnq.2 hsi.2.2.1
  have hp : (fetch.run n) = (romByteAt n.pc, (fetch.run n).2) := Prod.ext hopc rfl
  rw [hp] at hstep
  exact hstep

private theorem ui8_shiftLeft_twice_of_lt60 :
    ∀ x : UInt8, x.toNat < 60 → (x <<< 1) = UInt8.ofNat (2 * x.toNat) := by
  decide

private theorem romWordAt_lo_hi (w : UInt16) :
    (romWordAt w).toUInt8 = romByteAt w ∧ (romWordAt w >>> 8).toUInt8 = romByteAt (w + 1) := by
  unfold romWordAt
  have h1 : ∀ a b : UInt8, (a.toUInt16 ||| (b.toUInt16 <<< 8)).toUInt8 = a ∧
      ((a.toUInt16 ||| (b.toUInt16 <<< 8)) >>> 8).toUInt8 = b := by
    intro a b
    have ha := UInt8.toNat_lt a; have hb := UInt8.toNat_lt b
    have hcat := u16_lo_hi_toNat' a b
    constructor
    · apply UInt8.toNat.inj; rw [UInt16.toNat_toUInt8, hcat]; omega
    · apply UInt8.toNat.inj
      rw [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, hcat, show (8 : UInt16).toNat % 16 = 8 from rfl,
        Nat.shiftRight_eq_div_pow]
      change ((a.toNat + b.toNat * 256) / 256) % 256 = b.toNat
      omega
  exact h1 (romByteAt w) (romByteAt (w + 1))

private theorem notLiveStackAddr_of_lt_100 (sp : UInt8) (a : UInt16) (ha : a.toNat < 0x100) :
    NotLiveStackAddr sp a := by
  unfold NotLiveStackAddr
  have hand : (a &&& 0x7FF).toNat ≤ a.toNat := by rw [UInt16.toNat_and]; exact Nat.and_le_left
  omega

private theorem jumpEngine_next_step (n : Nes) (h : StackClosureInv n)
    (site : UInt16) (len idx rem : Nat) (rest : List Frame)
    (hsite : (site, len) ∈ dispatchSites.toList) (hidx : idx < len)
    (ht : FramesTailWF 1 2 [] rest) (hp : JumpEnginePcInv n n.pc site idx rem)
    (hne : n.pc ≠ 0x8E16)
    (hsm : StackMatches n.ram n.s ((Frame.disp site len idx rem :: rest).flatMap Frame.bytes))
    (hlen : n.s.toNat + ((Frame.disp site len idx rem :: rest).flatMap Frame.bytes).length = 0xFF) :
    let s2 := ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2
    inJumpEngine s2.pc = true ∧
    ∃ (d' : UInt8) (rem' : Nat),
      FramesWF s2 s2.pc 1 d' [] (Frame.disp site len idx rem' :: rest) ∧
      StackMatches s2.ram s2.s ((Frame.disp site len idx rem' :: rest).flatMap Frame.bytes) ∧
      s2.s.toNat + ((Frame.disp site len idx rem' :: rest).flatMap Frame.bytes).length = 0xFF := by
  have hsi := h.1
  have hprg := hsi.1
  have hsz := hsi.2.1
  have hdt := dispatchTarget_of_mem hsite hidx
  have hsite_ge : 0x8000 ≤ site := hdt.1
  have hsite_lt : site.toNat + 4 + 2 * len < 0x10000 := hdt.2.1
  have hlen60 : len ≤ 60 := hdt.2.2.1
  obtain ⟨s0, hs0⟩ : ∃ s0, (fetch.run n).2 = s0 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr (staticMode n.pc)).run s0).2 = s1 := ⟨_, rfl⟩
  dsimp only
  rw [hs0, hs1]
  have hs0_pc : s0.pc = n.pc + 1 := by rw [← hs0, fetch_run_pc]
  have hs0_prg : s0.prg = smbPrg := by rw [← hs0, fetch_run_prg, hprg]
  have hs0_ram : s0.ram = n.ram := by rw [← hs0, fetch_run_ram]
  have hs0_s : s0.s = n.s := by rw [← hs0, fetch_run_s]
  have hs0_a : s0.a = n.a := by rw [← hs0, fetch_run_a]
  have hs0_y : s0.y = n.y := by rw [← hs0, fetch_run_y]
  have hs1_pc : s1.pc = n.pc + modeLength (staticMode n.pc) := by
    rw [← hs1, ← hs0]; exact postFetch_addr_pc (staticMode n.pc) n
  have hs1_ram : s1.ram = n.ram := by rw [← hs1, addr_run_ram, hs0_ram]
  have hs1_s : s1.s = n.s := by rw [← hs1, addr_run_s, hs0_s]
  have hs1_a : s1.a = n.a := by rw [← hs1, addr_run_a, hs0_a]
  have hs1_y : s1.y = n.y := by rw [← hs1, addr_run_y, hs0_y]
  have hs1_sz : s1.ram.size = 0x800 := by rw [hs1_ram, hsz]
  have hbase : ((site + 2).toUInt8.toUInt16 ||| (((site + 2) >>> 8).toUInt8.toUInt16 <<< 8)) = site + 2 :=
    u16_reconstruct (site + 2)
  rcases hp with ⟨hpc, rfl, ha⟩ | ⟨hpc, rfl, ha⟩ | ⟨hpc, rfl, hy⟩ | ⟨hpc, rfl, hy, ha⟩ |
    ⟨hpc, rfl, hy, hr4⟩ | ⟨hpc, rfl, hy, hr4, ha⟩ | ⟨hpc, rfl, hy, hr4, hr5⟩ |
    ⟨hpc, rfl, hy, hr4, hr5⟩ | ⟨hpc, rfl, hy, hr4, hr5, ha⟩ | ⟨hpc, rfl, hy, hr4, hr5, hr6⟩ |
    ⟨hpc, rfl, hy, hr4, hr5, hr6⟩ | ⟨hpc, rfl, hr6, ha⟩ | ⟨hpc, _, _⟩
  · have hmn : staticMn n.pc = .AAL := by rw [hpc]; decide
    have hmd : staticMode n.pc = .acc := by rw [hpc]; decide
    have hspc : s1.pc = 0x8E05 := by rw [hs1_pc, hmd, hpc]; decide
    rw [hmn]
    have h2 : ((exec .AAL).run s1).2 =
        { s1 with a := s1.a <<< 1, p := setNZ (setFlag s1.p Flag.C (s1.a &&& 0x80 != 0)) (s1.a <<< 1) } := rfl
    refine ⟨by rw [h2]; dsimp; rw [hspc]; decide, 2, 2, ?_, ?_, ?_⟩
    · refine ⟨by rw [h2]; dsimp; rw [hspc]; decide, by decide, ?_⟩
      simp only [h2, hspc, show inJumpEngine 0x8E05 = true from by decide, ↓reduceIte]
      refine ⟨trivial, trivial, site, len, idx, 2, rest, rfl, hsite, hidx, ht, Or.inr (Or.inl ?_)⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [hs1_a]
      exact (ui8_shiftLeft_twice_of_lt60 n.a (ha.symm ▸ Nat.lt_of_lt_of_le hidx hlen60)).trans (by rw [ha])
    · rw [h2]; dsimp; rw [hs1_ram, hs1_s]; exact hsm
    · rw [h2]; dsimp; rw [hs1_s]; exact hlen
  · have hmn : staticMn n.pc = .TAY := by rw [hpc]; decide
    have hmd : staticMode n.pc = .imp := by rw [hpc]; decide
    have hspc : s1.pc = 0x8E06 := by rw [hs1_pc, hmd, hpc]; decide
    rw [hmn]
    have h2 : ((exec .TAY).run s1).2 = { s1 with y := s1.a, p := setNZ s1.p s1.a } := rfl
    refine ⟨by rw [h2]; dsimp; rw [hspc]; decide, 2, 2, ?_, ?_, ?_⟩
    · refine ⟨by rw [h2]; dsimp; rw [hspc]; decide, by decide, ?_⟩
      simp only [h2, hspc, show inJumpEngine 0x8E06 = true from by decide, ↓reduceIte]
      refine ⟨trivial, trivial, site, len, idx, 2, rest, rfl, hsite, hidx, ht, Or.inr (Or.inr (Or.inl ?_))⟩
      exact ⟨rfl, rfl, hs1_a.trans ha⟩
    · rw [h2]; dsimp; rw [hs1_ram, hs1_s]; exact hsm
    · rw [h2]; dsimp; rw [hs1_s]; exact hlen
  · have hmn : staticMn n.pc = .PLA := by rw [hpc]; decide
    have hmd : staticMode n.pc = .imp := by rw [hpc]; decide
    have hspc : s1.pc = 0x8E07 := by rw [hs1_pc, hmd, hpc]; decide
    rw [hmn]
    have hpop : StackMatches n.ram (n.s + 1) (((site + 2) >>> 8).toUInt8 :: rest.flatMap Frame.bytes) ∧
        n.ram.get! (stackAddr (n.s + 1) &&& 0x7FF).toNat = (site + 2).toUInt8 ∧
        (n.s + 1).toNat + (((site + 2) >>> 8).toUInt8 :: rest.flatMap Frame.bytes).length = 0xFF := by
      simp only [List.flatMap_cons, Frame.bytes, List.cons_append, List.nil_append] at hsm hlen
      rcases stackMatches_pop1 (le_of_eq hlen) hsm with ⟨hget, hm', _⟩
      refine ⟨hm', hget, ?_⟩
      have hn : n.s.toNat < 0xFF := by simp only [List.length_cons] at hlen; omega
      have hs1n : (n.s + 1).toNat = n.s.toNat + 1 := by
        rw [UInt8.toNat_add]; change (n.s.toNat + 1) % 256 = _; omega
      simp only [List.length_cons] at hlen ⊢; omega
    unfold exec
    rw [StateT.run_bind, bindId, StateT.run_get]; dsimp only [pureId]
    rw [StateT.run_bind, bindId, (show pullS.run s1 = (stackAddr (s1.s + 1), { s1 with s := s1.s + 1 }) from rfl), hs1_s]
    dsimp only [pureId]
    rw [StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_get]; dsimp only [pureId]
    rw [StateT.run_bind, bindId]
    dsimp only [rd, setA, stackAddr, modify, MonadStateOf.modifyGet]
    simp only [StateT.run_modifyGet, pureId]
    have hm1_pc : (busRead { s1 with s := n.s + 1 } s1.pc).1.pc = 0x8E07 := by rw [busRead_pc]; exact hspc
    have hm1_s : (busRead { s1 with s := n.s + 1 } s1.pc).1.s = n.s + 1 := by rw [busRead_s]
    have hm1_y : (busRead { s1 with s := n.s + 1 } s1.pc).1.y = UInt8.ofNat (2 * idx) := by
      rw [busRead_y, hs1_y, hy]
    have hm1_ram : (busRead { s1 with s := n.s + 1 } s1.pc).1.ram = n.ram := by
      rw [busRead_ram]; exact hs1_ram
    have hm2_ram : (busRead (busRead { s1 with s := n.s + 1 } s1.pc).1 (0x100 ||| (n.s + 1).toUInt16)).1.ram = n.ram := by
      rw [busRead_ram, hm1_ram]
    have hm2_s : (busRead (busRead { s1 with s := n.s + 1 } s1.pc).1 (0x100 ||| (n.s + 1).toUInt16)).1.s = n.s + 1 := by
      rw [busRead_s, hm1_s]
    have hm2_pc : (busRead (busRead { s1 with s := n.s + 1 } s1.pc).1 (0x100 ||| (n.s + 1).toUInt16)).1.pc = 0x8E07 := by
      rw [busRead_pc, hm1_pc]
    have hm2_y : (busRead (busRead { s1 with s := n.s + 1 } s1.pc).1 (0x100 ||| (n.s + 1).toUInt16)).1.y = UInt8.ofNat (2 * idx) := by
      rw [busRead_y, hm1_y]
    have hm2_v : (busRead (busRead { s1 with s := n.s + 1 } s1.pc).1 (0x100 ||| (n.s + 1).toUInt16)).2 = (site + 2).toUInt8 := by
      change (busRead (busRead { s1 with s := n.s + 1 } s1.pc).1 (stackAddr (n.s + 1))).2 = _
      rw [busRead_ram_val _ (stackAddr (n.s + 1)) (stackAddr_lt_2000 _), hm1_ram]
      exact hpop.2.1
    refine ⟨by rw [hm2_pc]; decide, 1, 1, ?_, ?_, ?_⟩
    · refine ⟨by rw [hm2_pc]; decide, by decide, ?_⟩
      simp only [hm2_pc, show inJumpEngine 0x8E07 = true from by decide, ↓reduceIte]
      refine ⟨trivial, trivial, site, len, idx, 1, rest, rfl, hsite, hidx, ht, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
      exact ⟨rfl, rfl, hm2_y, hm2_v⟩
    · rw [hm2_ram, hm2_s]
      simpa [List.flatMap_cons, Frame.bytes] using hpop.1
    · rw [hm2_s]
      simpa [List.flatMap_cons, Frame.bytes] using hpop.2.2
  · have hmn : staticMn n.pc = .STA := by rw [hpc]; decide
    have hmd : staticMode n.pc = .zpw := by rw [hpc]; decide
    have hspc : s1.pc = 0x8E09 := by rw [hs1_pc, hmd, hpc]; decide
    have hta : s1.ta = 4 := by
      have hz := postFetch_addr_zpw_ta n hprg (by rw [hpc]; decide) (by rw [hpc]; decide)
      rw [← hs1, ← hs0, hmd]
      rw [hz, show romByteAt (n.pc + 1) = 4 from by rw [hpc]; decide]; rfl
    rw [hmn, exec_sta_run, hta]
    have hsm_w := stackMatches_rawWrite_of_not_live s1 4 s1.a ((Frame.disp site len idx 1 :: rest).flatMap Frame.bytes)
      hs1_sz (by rw [hs1_s]; exact le_of_eq hlen) (notLiveStackAddr_of_lt_100 s1.s 4 (by decide))
      (by rw [hs1_ram, hs1_s]; exact hsm)
    have hr4 : (rawWrite s1 4 s1.a).ram.get! 4 = (site + 2).toUInt8 := by
      rw [rawWrite_ram]; simp only [show (4 : UInt16) < 0x2000 from by decide, ↓reduceIte]
      rw [show (4 &&& (0x7FF : UInt16)).toNat = 4 from by decide, ba_get!_set!_eq (by rw [hs1_sz]; decide), hs1_a, ha]
    refine ⟨by rw [rawWrite_pc, hspc]; decide, 1, 1, ?_, ?_, ?_⟩
    · refine ⟨by rw [rawWrite_pc, hspc]; decide, by decide, ?_⟩
      simp only [rawWrite_pc, hspc, show inJumpEngine 0x8E09 = true from by decide, ↓reduceIte]
      refine ⟨trivial, trivial, site, len, idx, 1, rest, rfl, hsite, hidx, ht,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
      exact ⟨rfl, rfl, by rw [rawWrite_y, hs1_y, hy], hr4⟩
    · rw [rawWrite_s]; exact hsm_w
    · rw [rawWrite_s, hs1_s]; exact hlen
  · have hmn : staticMn n.pc = .PLA := by rw [hpc]; decide
    have hmd : staticMode n.pc = .imp := by rw [hpc]; decide
    have hspc : s1.pc = 0x8E0A := by rw [hs1_pc, hmd, hpc]; decide
    rw [hmn]
    have hpop : StackMatches n.ram (n.s + 1) (rest.flatMap Frame.bytes) ∧
        n.ram.get! (stackAddr (n.s + 1) &&& 0x7FF).toNat = ((site + 2) >>> 8).toUInt8 ∧
        (n.s + 1).toNat + (rest.flatMap Frame.bytes).length = 0xFF := by
      simp only [List.flatMap_cons, Frame.bytes, List.cons_append, List.nil_append] at hsm hlen
      rcases stackMatches_pop1 (le_of_eq hlen) hsm with ⟨hget, hm', _⟩
      refine ⟨hm', hget, ?_⟩
      have hn : n.s.toNat < 0xFF := by simp only [List.length_cons] at hlen; omega
      have hs1n : (n.s + 1).toNat = n.s.toNat + 1 := by
        rw [UInt8.toNat_add]; change (n.s.toNat + 1) % 256 = _; omega
      simp only [List.length_cons] at hlen; omega
    unfold exec
    rw [StateT.run_bind, bindId, StateT.run_get]; dsimp only [pureId]
    rw [StateT.run_bind, bindId, (show pullS.run s1 = (stackAddr (s1.s + 1), { s1 with s := s1.s + 1 }) from rfl), hs1_s]
    dsimp only [pureId]
    rw [StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_get]; dsimp only [pureId]
    rw [StateT.run_bind, bindId]
    dsimp only [rd, setA, stackAddr, modify, MonadStateOf.modifyGet]
    simp only [StateT.run_modifyGet, pureId]
    have hm1_pc : (busRead { s1 with s := n.s + 1 } s1.pc).1.pc = 0x8E0A := by rw [busRead_pc]; exact hspc
    have hm1_s : (busRead { s1 with s := n.s + 1 } s1.pc).1.s = n.s + 1 := by rw [busRead_s]
    have hm1_y : (busRead { s1 with s := n.s + 1 } s1.pc).1.y = UInt8.ofNat (2 * idx) := by
      rw [busRead_y, hs1_y, hy]
    have hm1_ram : (busRead { s1 with s := n.s + 1 } s1.pc).1.ram = n.ram := by
      rw [busRead_ram]; exact hs1_ram
    have hm2_ram : (busRead (busRead { s1 with s := n.s + 1 } s1.pc).1 (0x100 ||| (n.s + 1).toUInt16)).1.ram = n.ram := by
      rw [busRead_ram, hm1_ram]
    have hm2_s : (busRead (busRead { s1 with s := n.s + 1 } s1.pc).1 (0x100 ||| (n.s + 1).toUInt16)).1.s = n.s + 1 := by
      rw [busRead_s, hm1_s]
    have hm2_pc : (busRead (busRead { s1 with s := n.s + 1 } s1.pc).1 (0x100 ||| (n.s + 1).toUInt16)).1.pc = 0x8E0A := by
      rw [busRead_pc, hm1_pc]
    have hm2_y : (busRead (busRead { s1 with s := n.s + 1 } s1.pc).1 (0x100 ||| (n.s + 1).toUInt16)).1.y = UInt8.ofNat (2 * idx) := by
      rw [busRead_y, hm1_y]
    have hm2_r4 : (busRead (busRead { s1 with s := n.s + 1 } s1.pc).1 (0x100 ||| (n.s + 1).toUInt16)).1.ram.get! 4 = (site + 2).toUInt8 := by
      rw [hm2_ram]; exact hr4
    have hm2_v : (busRead (busRead { s1 with s := n.s + 1 } s1.pc).1 (0x100 ||| (n.s + 1).toUInt16)).2 = ((site + 2) >>> 8).toUInt8 := by
      change (busRead (busRead { s1 with s := n.s + 1 } s1.pc).1 (stackAddr (n.s + 1))).2 = _
      rw [busRead_ram_val _ (stackAddr (n.s + 1)) (stackAddr_lt_2000 _), hm1_ram]
      exact hpop.2.1
    refine ⟨by rw [hm2_pc]; decide, 0, 0, ?_, ?_, ?_⟩
    · refine ⟨by rw [hm2_pc]; decide, by decide, ?_⟩
      simp only [hm2_pc, show inJumpEngine 0x8E0A = true from by decide, ↓reduceIte]
      refine ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hsite, hidx, ht,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩
      exact ⟨rfl, rfl, hm2_y, hm2_r4, hm2_v⟩
    · rw [hm2_ram, hm2_s]
      simpa [List.flatMap_cons, Frame.bytes] using hpop.1
    · rw [hm2_s]
      simpa [List.flatMap_cons, Frame.bytes] using hpop.2.2
  · have hmn : staticMn n.pc = .STA := by rw [hpc]; decide
    have hmd : staticMode n.pc = .zpw := by rw [hpc]; decide
    have hspc : s1.pc = 0x8E0C := by rw [hs1_pc, hmd, hpc]; decide
    have hta : s1.ta = 5 := by
      have hz := postFetch_addr_zpw_ta n hprg (by rw [hpc]; decide) (by rw [hpc]; decide)
      rw [← hs1, ← hs0, hmd]
      rw [hz, show romByteAt (n.pc + 1) = 5 from by rw [hpc]; decide]; rfl
    rw [hmn, exec_sta_run, hta]
    have hsm_w := stackMatches_rawWrite_of_not_live s1 5 s1.a ((Frame.disp site len idx 0 :: rest).flatMap Frame.bytes)
      hs1_sz (by rw [hs1_s]; exact le_of_eq hlen) (notLiveStackAddr_of_lt_100 s1.s 5 (by decide))
      (by rw [hs1_ram, hs1_s]; exact hsm)
    have hr4' : (rawWrite s1 5 s1.a).ram.get! 4 = (site + 2).toUInt8 := by
      rw [rawWrite_ram]; simp only [show (5 : UInt16) < 0x2000 from by decide, ↓reduceIte]
      rw [show (5 &&& (0x7FF : UInt16)).toNat = 5 from by decide, ba_get!_set!_ne (by rw [hs1_sz]; decide) (by decide), hs1_ram, hr4]
    have hr5' : (rawWrite s1 5 s1.a).ram.get! 5 = ((site + 2) >>> 8).toUInt8 := by
      rw [rawWrite_ram]; simp only [show (5 : UInt16) < 0x2000 from by decide, ↓reduceIte]
      rw [show (5 &&& (0x7FF : UInt16)).toNat = 5 from by decide, ba_get!_set!_eq (by rw [hs1_sz]; decide), hs1_a, ha]
    refine ⟨by rw [rawWrite_pc, hspc]; decide, 0, 0, ?_, ?_, ?_⟩
    · refine ⟨by rw [rawWrite_pc, hspc]; decide, by decide, ?_⟩
      simp only [rawWrite_pc, hspc, show inJumpEngine 0x8E0C = true from by decide, ↓reduceIte]
      refine ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hsite, hidx, ht,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))⟩
      exact ⟨rfl, rfl, by rw [rawWrite_y, hs1_y, hy], hr4', hr5'⟩
    · rw [rawWrite_s]; exact hsm_w
    · rw [rawWrite_s, hs1_s]; exact hlen
  · have hmn : staticMn n.pc = .INY := by rw [hpc]; decide
    have hmd : staticMode n.pc = .imp := by rw [hpc]; decide
    have hspc : s1.pc = 0x8E0D := by rw [hs1_pc, hmd, hpc]; decide
    rw [hmn]
    have h2 : ((exec .INY).run s1).2 = { s1 with y := s1.y + 1, p := setNZ s1.p (s1.y + 1) } := rfl
    refine ⟨by rw [h2]; dsimp; rw [hspc]; decide, 0, 0, ?_, ?_, ?_⟩
    · refine ⟨by rw [h2]; dsimp; rw [hspc]; decide, by decide, ?_⟩
      simp only [h2, hspc, show inJumpEngine 0x8E0D = true from by decide, ↓reduceIte]
      refine ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hsite, hidx, ht,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))⟩
      exact ⟨rfl, rfl, by rw [hs1_y, hy]; exact (UInt8.ofNat_add (2 * idx) 1).symm, by rw [hs1_ram]; exact hr4, by rw [hs1_ram]; exact hr5⟩
    · rw [h2]; dsimp; rw [hs1_ram, hs1_s]; exact hsm
    · rw [h2]; dsimp; rw [hs1_s]; exact hlen
  · have hmn : staticMn n.pc = .LDA := by rw [hpc]; decide
    have hmd : staticMode n.pc = .iyr := by rw [hpc]; decide
    have hy' : n.y = UInt8.ofNat (2 * idx + 1) := hy
    have h_s2 : (site + 2).toNat = site.toNat + 2 := by
      rw [UInt16.toNat_add, show (2 : UInt16).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    have h_s3 : (site + 3).toNat = site.toNat + 3 := by
      rw [UInt16.toNat_add, show (3 : UInt16).toNat = 3 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    have h_2i : ((2 * idx).toUInt16).toNat = 2 * idx := by
      change (2 * idx) % 65536 = 2 * idx; omega
    have hL : (site + 2 + (UInt8.ofNat (2 * idx + 1)).toUInt16).toNat = site.toNat + 2 + (2 * idx + 1) := by
      rw [UInt16.toNat_add, h_s2, UInt8.toNat_toUInt16]
      change (site.toNat + 2 + (2 * idx + 1) % 256) % 65536 = _; omega
    have hR : (site + 3 + (2 * idx).toUInt16).toNat = site.toNat + 3 + 2 * idx := by
      rw [UInt16.toNat_add, h_s3, h_2i]
      change (site.toNat + 3 + 2 * idx) % 65536 = _; omega
    have hmath_a : (((site + 2).toUInt8.toUInt16 ||| (((site + 2) >>> 8).toUInt8.toUInt16 <<< 8)) + n.y.toUInt16) =
        site + 3 + (2 * idx).toUInt16 := by
      rw [hbase, hy']; apply UInt16.toNat.inj; rw [hL, hR]; omega
    have htgt_ge : (((site + 2).toUInt8.toUInt16 ||| (((site + 2) >>> 8).toUInt8.toUInt16 <<< 8)) + n.y.toUInt16) ≥ 0x8000 := by
      rw [hmath_a]; apply UInt16.le_iff_toNat_le.mpr; rw [hR]
      have hge : 32768 ≤ site.toNat := UInt16.le_iff_toNat_le.mp hsite_ge
      change 32768 ≤ site.toNat + 3 + 2 * idx; omega
    have hje := je_lda_iyr04' n hprg (by rw [hpc]; decide) (by rw [hpc]; decide)
      ((site + 2).toUInt8) (((site + 2) >>> 8).toUInt8) hr4 hr5 htgt_ge
    dsimp only at hje
    rw [hmath_a] at hje
    have hrom_lo := (romWordAt_lo_hi (site + 3 + (2 * idx).toUInt16)).1
    have hha : ((do let _ ← fetch; addr .iyr; exec .LDA).run n).2 =
        ((exec (staticMn n.pc)).run s1).2 := by
      rw [← hs1, ← hs0, hmn, hmd, StateT.run_bind, bindId, StateT.run_bind, bindId]
    have h2pc : ((exec (staticMn n.pc)).run s1).2.pc = 0x8E0F := by rw [← hha, hje.1, hpc]; decide
    have h2s : ((exec (staticMn n.pc)).run s1).2.s = n.s := by rw [← hha]; exact hje.2.1
    have h2y : ((exec (staticMn n.pc)).run s1).2.y = UInt8.ofNat (2 * idx + 1) := by rw [← hha, hje.2.2.1, hy]
    have h2ram : ((exec (staticMn n.pc)).run s1).2.ram = n.ram := by rw [← hha]; exact hje.2.2.2.1
    have h2a : ((exec (staticMn n.pc)).run s1).2.a = (siteTarget site idx).toUInt8 := by
      rw [← hha, hje.2.2.2.2.2, ← hrom_lo]; rfl
    refine ⟨by rw [h2pc]; decide, 0, 0, ?_, ?_, ?_⟩
    · refine ⟨by rw [h2pc]; decide, by decide, ?_⟩
      simp only [h2pc, show inJumpEngine 0x8E0F = true from by decide, ↓reduceIte]
      refine ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hsite, hidx, ht,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))⟩
      exact ⟨rfl, rfl, h2y, by rw [h2ram]; exact hr4, by rw [h2ram]; exact hr5, h2a⟩
    · rw [h2ram, h2s]; exact hsm
    · rw [h2s]; exact hlen
  · have hmn : staticMn n.pc = .STA := by rw [hpc]; decide
    have hmd : staticMode n.pc = .zpw := by rw [hpc]; decide
    have hspc : s1.pc = 0x8E11 := by rw [hs1_pc, hmd, hpc]; decide
    have hta : s1.ta = 6 := by
      have hz := postFetch_addr_zpw_ta n hprg (by rw [hpc]; decide) (by rw [hpc]; decide)
      rw [← hs1, ← hs0, hmd]
      rw [hz, show romByteAt (n.pc + 1) = 6 from by rw [hpc]; decide]; rfl
    rw [hmn, exec_sta_run, hta]
    have hsm_w := stackMatches_rawWrite_of_not_live s1 6 s1.a ((Frame.disp site len idx 0 :: rest).flatMap Frame.bytes)
      hs1_sz (by rw [hs1_s]; exact le_of_eq hlen) (notLiveStackAddr_of_lt_100 s1.s 6 (by decide))
      (by rw [hs1_ram, hs1_s]; exact hsm)
    have hr4' : (rawWrite s1 6 s1.a).ram.get! 4 = (site + 2).toUInt8 := by
      rw [rawWrite_ram]; simp only [show (6 : UInt16) < 0x2000 from by decide, ↓reduceIte]
      rw [show (6 &&& (0x7FF : UInt16)).toNat = 6 from by decide, ba_get!_set!_ne (by rw [hs1_sz]; decide) (by decide), hs1_ram, hr4]
    have hr5' : (rawWrite s1 6 s1.a).ram.get! 5 = ((site + 2) >>> 8).toUInt8 := by
      rw [rawWrite_ram]; simp only [show (6 : UInt16) < 0x2000 from by decide, ↓reduceIte]
      rw [show (6 &&& (0x7FF : UInt16)).toNat = 6 from by decide, ba_get!_set!_ne (by rw [hs1_sz]; decide) (by decide), hs1_ram, hr5]
    have hr6' : (rawWrite s1 6 s1.a).ram.get! 6 = (siteTarget site idx).toUInt8 := by
      rw [rawWrite_ram]; simp only [show (6 : UInt16) < 0x2000 from by decide, ↓reduceIte]
      rw [show (6 &&& (0x7FF : UInt16)).toNat = 6 from by decide, ba_get!_set!_eq (by rw [hs1_sz]; decide), hs1_a, ha]
    refine ⟨by rw [rawWrite_pc, hspc]; decide, 0, 0, ?_, ?_, ?_⟩
    · refine ⟨by rw [rawWrite_pc, hspc]; decide, by decide, ?_⟩
      simp only [rawWrite_pc, hspc, show inJumpEngine 0x8E11 = true from by decide, ↓reduceIte]
      refine ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hsite, hidx, ht,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))⟩
      exact ⟨rfl, rfl, by rw [rawWrite_y, hs1_y, hy], hr4', hr5', hr6'⟩
    · rw [rawWrite_s]; exact hsm_w
    · rw [rawWrite_s, hs1_s]; exact hlen
  · have hmn : staticMn n.pc = .INY := by rw [hpc]; decide
    have hmd : staticMode n.pc = .imp := by rw [hpc]; decide
    have hspc : s1.pc = 0x8E12 := by rw [hs1_pc, hmd, hpc]; decide
    rw [hmn]
    have h2 : ((exec .INY).run s1).2 = { s1 with y := s1.y + 1, p := setNZ s1.p (s1.y + 1) } := rfl
    refine ⟨by rw [h2]; dsimp; rw [hspc]; decide, 0, 0, ?_, ?_, ?_⟩
    · refine ⟨by rw [h2]; dsimp; rw [hspc]; decide, by decide, ?_⟩
      simp only [h2, hspc, show inJumpEngine 0x8E12 = true from by decide, ↓reduceIte]
      refine ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hsite, hidx, ht,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))⟩
      refine ⟨rfl, rfl, ?_, by rw [hs1_ram]; exact hr4, by rw [hs1_ram]; exact hr5, by rw [hs1_ram]; exact hr6⟩
      rw [hs1_y, hy]; exact (UInt8.ofNat_add (2 * idx + 1) 1).symm
    · rw [h2]; dsimp; rw [hs1_ram, hs1_s]; exact hsm
    · rw [h2]; dsimp; rw [hs1_s]; exact hlen
  · have hmn : staticMn n.pc = .LDA := by rw [hpc]; decide
    have hmd : staticMode n.pc = .iyr := by rw [hpc]; decide
    have hy' : n.y = UInt8.ofNat (2 * idx + 2) := hy
    have h_s2 : (site + 2).toNat = site.toNat + 2 := by
      rw [UInt16.toNat_add, show (2 : UInt16).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    have h_s3 : (site + 3).toNat = site.toNat + 3 := by
      rw [UInt16.toNat_add, show (3 : UInt16).toNat = 3 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    have h_2i : ((2 * idx).toUInt16).toNat = 2 * idx := by
      change (2 * idx) % 65536 = 2 * idx; omega
    have h_s3i : (site + 3 + (2 * idx).toUInt16).toNat = site.toNat + 3 + 2 * idx := by
      rw [UInt16.toNat_add, h_s3, h_2i]
      change (site.toNat + 3 + 2 * idx) % 65536 = _; omega
    have hL : (site + 2 + (UInt8.ofNat (2 * idx + 2)).toUInt16).toNat = site.toNat + 2 + (2 * idx + 2) := by
      rw [UInt16.toNat_add, h_s2, UInt8.toNat_toUInt16]
      change (site.toNat + 2 + (2 * idx + 2) % 256) % 65536 = _; omega
    have hR : ((site + 3 + (2 * idx).toUInt16) + 1).toNat = site.toNat + 3 + 2 * idx + 1 := by
      rw [UInt16.toNat_add, h_s3i, show (1 : UInt16).toNat = 1 from rfl]
      change (site.toNat + 3 + 2 * idx + 1) % 65536 = _; omega
    have hmath_a : (((site + 2).toUInt8.toUInt16 ||| (((site + 2) >>> 8).toUInt8.toUInt16 <<< 8)) + n.y.toUInt16) =
        (site + 3 + (2 * idx).toUInt16) + 1 := by
      rw [hbase, hy']; apply UInt16.toNat.inj; rw [hL, hR]; omega
    have htgt_ge : (((site + 2).toUInt8.toUInt16 ||| (((site + 2) >>> 8).toUInt8.toUInt16 <<< 8)) + n.y.toUInt16) ≥ 0x8000 := by
      rw [hmath_a]; apply UInt16.le_iff_toNat_le.mpr; rw [hR]
      have hge : 32768 ≤ site.toNat := UInt16.le_iff_toNat_le.mp hsite_ge
      change 32768 ≤ site.toNat + 3 + 2 * idx + 1; omega
    have hje := je_lda_iyr04' n hprg (by rw [hpc]; decide) (by rw [hpc]; decide)
      ((site + 2).toUInt8) (((site + 2) >>> 8).toUInt8) hr4 hr5 htgt_ge
    dsimp only at hje
    rw [hmath_a] at hje
    have hrom_hi := (romWordAt_lo_hi (site + 3 + (2 * idx).toUInt16)).2
    have hha : ((do let _ ← fetch; addr .iyr; exec .LDA).run n).2 =
        ((exec (staticMn n.pc)).run s1).2 := by
      rw [← hs1, ← hs0, hmn, hmd, StateT.run_bind, bindId, StateT.run_bind, bindId]
    have h2pc : ((exec (staticMn n.pc)).run s1).2.pc = 0x8E14 := by rw [← hha, hje.1, hpc]; decide
    have h2s : ((exec (staticMn n.pc)).run s1).2.s = n.s := by rw [← hha]; exact hje.2.1
    have h2ram : ((exec (staticMn n.pc)).run s1).2.ram = n.ram := by rw [← hha]; exact hje.2.2.2.1
    have h2a : ((exec (staticMn n.pc)).run s1).2.a = (siteTarget site idx >>> 8).toUInt8 := by
      rw [← hha, hje.2.2.2.2.2, ← hrom_hi]; rfl
    refine ⟨by rw [h2pc]; decide, 0, 0, ?_, ?_, ?_⟩
    · refine ⟨by rw [h2pc]; decide, by decide, ?_⟩
      simp only [h2pc, show inJumpEngine 0x8E14 = true from by decide, ↓reduceIte]
      refine ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hsite, hidx, ht,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))⟩
      exact ⟨rfl, rfl, by rw [h2ram]; exact hr6, h2a⟩
    · rw [h2ram, h2s]; exact hsm
    · rw [h2s]; exact hlen
  · have hmn : staticMn n.pc = .STA := by rw [hpc]; decide
    have hmd : staticMode n.pc = .zpw := by rw [hpc]; decide
    have hspc : s1.pc = 0x8E16 := by rw [hs1_pc, hmd, hpc]; decide
    have hta : s1.ta = 7 := by
      have hz := postFetch_addr_zpw_ta n hprg (by rw [hpc]; decide) (by rw [hpc]; decide)
      rw [← hs1, ← hs0, hmd]
      rw [hz, show romByteAt (n.pc + 1) = 7 from by rw [hpc]; decide]; rfl
    rw [hmn, exec_sta_run, hta]
    have hsm_w := stackMatches_rawWrite_of_not_live s1 7 s1.a ((Frame.disp site len idx 0 :: rest).flatMap Frame.bytes)
      hs1_sz (by rw [hs1_s]; exact le_of_eq hlen) (notLiveStackAddr_of_lt_100 s1.s 7 (by decide))
      (by rw [hs1_ram, hs1_s]; exact hsm)
    have hr6' : (rawWrite s1 7 s1.a).ram.get! 6 = (siteTarget site idx).toUInt8 := by
      rw [rawWrite_ram]; simp only [show (7 : UInt16) < 0x2000 from by decide, ↓reduceIte]
      rw [show (7 &&& (0x7FF : UInt16)).toNat = 7 from by decide, ba_get!_set!_ne (by rw [hs1_sz]; decide) (by decide), hs1_ram, hr6]
    have hr7' : (rawWrite s1 7 s1.a).ram.get! 7 = (siteTarget site idx >>> 8).toUInt8 := by
      rw [rawWrite_ram]; simp only [show (7 : UInt16) < 0x2000 from by decide, ↓reduceIte]
      rw [show (7 &&& (0x7FF : UInt16)).toNat = 7 from by decide, ba_get!_set!_eq (by rw [hs1_sz]; decide), hs1_a, ha]
    refine ⟨by rw [rawWrite_pc, hspc]; decide, 0, 0, ?_, ?_, ?_⟩
    · refine ⟨by rw [rawWrite_pc, hspc]; decide, by decide, ?_⟩
      simp only [rawWrite_pc, hspc, show inJumpEngine 0x8E16 = true from by decide, ↓reduceIte]
      refine ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hsite, hidx, ht,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))))))⟩
      exact ⟨rfl, rfl, hr6', hr7'⟩
    · rw [rawWrite_s]; exact hsm_w
    · rw [rawWrite_s, hs1_s]; exact hlen
  · exact False.elim (hne hpc)

private theorem exec_rts_s1_state (s1 : Nes) (_ : s1.ram.size = 0x800) :
    ((exec .RTS).run s1).2.pc = ramWord s1.ram (stackAddr (s1.s + 1)) (stackAddr (s1.s + 2)) + 1 ∧
    ((exec .RTS).run s1).2.s = s1.s + 2 ∧
    ((exec .RTS).run s1).2.ram = s1.ram ∧
    ((exec .RTS).run s1).2.x = s1.x := by
  dsimp only [exec]
  rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
  rw [StateT.run_bind, bindId]
  obtain ⟨m1, hm1⟩ : ∃ m1, pullS.run s1 = m1 := ⟨_, rfl⟩
  have hm1_1 : m1.1 = stackAddr (s1.s + 1) := by rw [← hm1]; rfl
  have hm1_s : m1.2.s = s1.s + 1 := by rw [← hm1]; rfl
  have hm1_ram : m1.2.ram = s1.ram := by rw [← hm1]; rfl
  have hm1_pc : m1.2.pc = s1.pc := by rw [← hm1]; rfl
  have hm1_x : m1.2.x = s1.x := by rw [← hm1]; rfl
  rw [hm1, hm1_1]
  rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
  rw [StateT.run_bind, bindId]
  obtain ⟨m2, hm2⟩ : ∃ m2, (rd m1.2.pc).run m1.2 = m2 := ⟨_, rfl⟩
  have hm2_s : m2.2.s = s1.s + 1 := by rw [← hm2, rd_run_s, hm1_s]
  have hm2_ram : m2.2.ram = s1.ram := by rw [← hm2, rd_run_ram, hm1_ram]
  have hm2_x : m2.2.x = s1.x := by rw [← hm2]; change (busRead _ _).1.x = _; rw [busRead_x, hm1_x]
  rw [hm2]
  rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
  rw [StateT.run_bind, bindId]
  obtain ⟨m3, hm3⟩ : ∃ m3, (rd m2.2.pc).run m2.2 = m3 := ⟨_, rfl⟩
  have hm3_s : m3.2.s = s1.s + 1 := by rw [← hm3, rd_run_s, hm2_s]
  have hm3_ram : m3.2.ram = s1.ram := by rw [← hm3, rd_run_ram, hm2_ram]
  have hm3_x : m3.2.x = s1.x := by rw [← hm3]; change (busRead _ _).1.x = _; rw [busRead_x, hm2_x]
  rw [hm3]
  rw [StateT.run_bind, bindId]
  obtain ⟨m4, hm4⟩ : ∃ m4, (rd (stackAddr (s1.s + 1))).run m3.2 = m4 := ⟨_, rfl⟩
  have hm4_1 : m4.1 = s1.ram.get! (stackAddr (s1.s + 1) &&& 0x7FF).toNat := by
    rw [← hm4, rd_ram_val _ (stackAddr (s1.s + 1)) (stackAddr_lt_2000 _), hm3_ram]
  have hm4_s : m4.2.s = s1.s + 1 := by rw [← hm4, rd_run_s, hm3_s]
  have hm4_ram : m4.2.ram = s1.ram := by rw [← hm4, rd_run_ram, hm3_ram]
  have hm4_x : m4.2.x = s1.x := by rw [← hm4]; change (busRead _ _).1.x = _; rw [busRead_x, hm3_x]
  rw [hm4, hm4_1]
  rw [StateT.run_bind, bindId]
  obtain ⟨m5, hm5⟩ : ∃ m5, pullS.run m4.2 = m5 := ⟨_, rfl⟩
  have hm5_1 : m5.1 = stackAddr (s1.s + 2) := by
    rw [← hm5]; change stackAddr (m4.2.s + 1) = _; rw [hm4_s, UInt8.add_assoc]; rfl
  have hm5_s : m5.2.s = s1.s + 2 := by
    rw [← hm5]; change m4.2.s + 1 = _; rw [hm4_s, UInt8.add_assoc]; rfl
  have hm5_ram : m5.2.ram = s1.ram := by rw [← hm5]; exact hm4_ram
  have hm5_x : m5.2.x = s1.x := by rw [← hm5]; exact hm4_x
  rw [hm5, hm5_1]
  rw [StateT.run_bind, bindId, StateT.run_modify]
  obtain ⟨m6, hm6⟩ : ∃ m6, (rd (stackAddr (s1.s + 2))).run m5.2 = m6 := ⟨_, rfl⟩
  have hm6_1 : m6.1 = s1.ram.get! (stackAddr (s1.s + 2) &&& 0x7FF).toNat := by
    rw [← hm6, rd_ram_val _ (stackAddr (s1.s + 2)) (stackAddr_lt_2000 _), hm5_ram]
  have hm6_s : m6.2.s = s1.s + 2 := by rw [← hm6, rd_run_s, hm5_s]
  have hm6_ram : m6.2.ram = s1.ram := by rw [← hm6, rd_run_ram, hm5_ram]
  have hm6_x : m6.2.x = s1.x := by rw [← hm6]; change (busRead _ _).1.x = _; rw [busRead_x, hm5_x]
  rw [hm6]
  refine ⟨by rw [hm6_1]; rfl, hm6_s, hm6_ram, hm6_x⟩

private theorem exec_rti_s1_state (s1 : Nes) (_ : s1.ram.size = 0x800) :
    ((exec .RTI).run s1).2.pc = ramWord s1.ram (stackAddr (s1.s + 2)) (stackAddr (s1.s + 3)) ∧
    ((exec .RTI).run s1).2.s = s1.s + 3 ∧
    ((exec .RTI).run s1).2.ram = s1.ram := by
  dsimp only [exec]
  rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
  rw [StateT.run_bind, bindId]
  obtain ⟨m1, hm1⟩ : ∃ m1, pullS.run s1 = m1 := ⟨_, rfl⟩
  have hm1_1 : m1.1 = stackAddr (s1.s + 1) := by rw [← hm1]; rfl
  have hm1_s : m1.2.s = s1.s + 1 := by rw [← hm1]; rfl
  have hm1_ram : m1.2.ram = s1.ram := by rw [← hm1]; rfl
  rw [hm1, hm1_1]
  rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
  rw [StateT.run_bind, bindId]
  obtain ⟨m2, hm2⟩ : ∃ m2, (rd m1.2.pc).run m1.2 = m2 := ⟨_, rfl⟩
  have hm2_s : m2.2.s = s1.s + 1 := by rw [← hm2, rd_run_s, hm1_s]
  have hm2_ram : m2.2.ram = s1.ram := by rw [← hm2, rd_run_ram, hm1_ram]
  rw [hm2]
  rw [StateT.run_bind, bindId]
  obtain ⟨m3, hm3⟩ : ∃ m3, (rd (stackAddr (s1.s + 1))).run m2.2 = m3 := ⟨_, rfl⟩
  have hm3_s : m3.2.s = s1.s + 1 := by rw [← hm3, rd_run_s, hm2_s]
  have hm3_ram : m3.2.ram = s1.ram := by rw [← hm3, rd_run_ram, hm2_ram]
  rw [hm3]
  rw [StateT.run_bind, bindId]
  obtain ⟨m4, hm4⟩ : ∃ m4, (modP fun _ => m3.1 &&& 207).run m3.2 = m4 := ⟨_, rfl⟩
  have hm4_s : m4.2.s = s1.s + 1 := by rw [← hm4]; exact hm3_s
  have hm4_ram : m4.2.ram = s1.ram := by rw [← hm4]; exact hm3_ram
  rw [hm4]
  rw [StateT.run_bind, bindId]
  obtain ⟨m5, hm5⟩ : ∃ m5, pullS.run m4.2 = m5 := ⟨_, rfl⟩
  have hm5_1 : m5.1 = stackAddr (s1.s + 2) := by
    rw [← hm5]; change stackAddr (m4.2.s + 1) = _; rw [hm4_s, UInt8.add_assoc]; rfl
  have hm5_s : m5.2.s = s1.s + 2 := by
    rw [← hm5]; change m4.2.s + 1 = _; rw [hm4_s, UInt8.add_assoc]; rfl
  have hm5_ram : m5.2.ram = s1.ram := by rw [← hm5]; exact hm4_ram
  rw [hm5, hm5_1]
  rw [StateT.run_bind, bindId]
  obtain ⟨m6, hm6⟩ : ∃ m6, (rd (stackAddr (s1.s + 2))).run m5.2 = m6 := ⟨_, rfl⟩
  have hm6_1 : m6.1 = s1.ram.get! (stackAddr (s1.s + 2) &&& 0x7FF).toNat := by
    rw [← hm6, rd_ram_val _ (stackAddr (s1.s + 2)) (stackAddr_lt_2000 _), hm5_ram]
  have hm6_s : m6.2.s = s1.s + 2 := by rw [← hm6, rd_run_s, hm5_s]
  have hm6_ram : m6.2.ram = s1.ram := by rw [← hm6, rd_run_ram, hm5_ram]
  rw [hm6]
  rw [StateT.run_bind, bindId]
  obtain ⟨m7, hm7⟩ : ∃ m7, pullS.run m6.2 = m7 := ⟨_, rfl⟩
  have hm7_1 : m7.1 = stackAddr (s1.s + 3) := by
    rw [← hm7]; change stackAddr (m6.2.s + 1) = _; rw [hm6_s, UInt8.add_assoc]; rfl
  have hm7_s : m7.2.s = s1.s + 3 := by
    rw [← hm7]; change m6.2.s + 1 = _; rw [hm6_s, UInt8.add_assoc]; rfl
  have hm7_ram : m7.2.ram = s1.ram := by rw [← hm7]; exact hm6_ram
  rw [hm7, hm7_1]
  rw [StateT.run_bind, bindId, StateT.run_modify]
  obtain ⟨m8, hm8⟩ : ∃ m8, (rd (stackAddr (s1.s + 3))).run m7.2 = m8 := ⟨_, rfl⟩
  have hm8_1 : m8.1 = s1.ram.get! (stackAddr (s1.s + 3) &&& 0x7FF).toNat := by
    rw [← hm8, rd_ram_val _ (stackAddr (s1.s + 3)) (stackAddr_lt_2000 _), hm7_ram]
  have hm8_s : m8.2.s = s1.s + 3 := by rw [← hm8, rd_run_s, hm7_s]
  have hm8_ram : m8.2.ram = s1.ram := by rw [← hm8, rd_run_ram, hm7_ram]
  rw [hm8]
  refine ⟨by rw [hm6_1, hm8_1]; rfl, hm8_s, hm8_ram⟩

private theorem edgeLocalOk_of_8e6a (pc v : UInt16) (hla : 0x8E6A ≤ v) (hle : v ≤ 0x8E91)
    (h : edgeLocalOk pc v = true) :
    (pc = 0x8E66 ∧ staticMn pc = .JSR) ∨
    (pc = 0x8E69 ∧ staticMn pc = .INX) ∨
    (0x8E6A ≤ pc ∧ pc ≤ 0x8E91 ∧ modifiesX (staticMn pc) = false) := by
  have h1 : isLocalAny v = true := by simp [isLocalAny, hla, hle]
  have hk_lt : ∀ x : UInt16, decide (x < 0x8E6A) = true → (v == x) = false := fun x hx =>
    beq_false_of_ne fun he => by
      rw [he] at hla
      have hlt : x.toNat < (0x8E6A : UInt16).toNat := UInt16.lt_iff_toNat_lt.mp (of_decide_eq_true hx)
      have hle' : (0x8E6A : UInt16).toNat ≤ x.toNat := UInt16.le_iff_toNat_le.mp hla
      omega
  have hk_gt : ∀ x : UInt16, decide (0x8E91 < x) = true → (v == x) = false := fun x hx =>
    beq_false_of_ne fun he => by
      rw [he] at hle
      have hlt : (0x8E91 : UInt16).toNat < x.toNat := UInt16.lt_iff_toNat_lt.mp (of_decide_eq_true hx)
      have hle' : x.toNat ≤ (0x8E91 : UInt16).toNat := UInt16.le_iff_toNat_le.mp hle
      omega
  have hna : w4015ASites.contains v = false := by
    simp only [w4015ASites, List.contains_cons, List.contains_nil, Bool.or_eq_false_iff,
      hk_lt 0x803E rfl, hk_gt 0xF2E0 rfl, hk_gt 0xF2FF rfl, hk_gt 0xF30A rfl,
      hk_gt 0xF335 rfl, hk_gt 0xF732 rfl, hk_gt 0xF737 rfl]
    decide
  have hnx : w4015XSites.contains v = false := by
    simp only [w4015XSites, List.contains_cons, List.contains_nil, Bool.or_eq_false_iff,
      hk_gt 0xF4AD rfl, hk_gt 0xF4B2 rfl, hk_gt 0xF573 rfl, hk_gt 0xF578 rfl]
    decide
  have hnf : f38dSites.contains v = false := by
    simp only [f38dSites, List.contains_cons, List.contains_nil, Bool.or_eq_false_iff,
      hk_gt 0xF38D rfl, hk_gt 0xF38E rfl, hk_gt 0xF391 rfl, hk_gt 0xF393 rfl,
      hk_gt 0xF396 rfl, hk_gt 0xF399 rfl, hk_gt 0xF39B rfl]
    decide
  dsimp [edgeLocalOk] at h
  simp only [h1, hna, hnx, hnf,
    hk_lt 0x8004 rfl, hk_lt 0x8009 rfl, hk_lt 0x80B3 rfl,
    hk_gt 0xF2D3 rfl, hk_gt 0xF2D5 rfl, hk_gt 0xF3AB rfl, hk_gt 0xF3AF rfl, hk_gt 0xF38D rfl,
    hk_lt 0x8E5E rfl, hk_lt 0x8E61 rfl, hk_lt 0x8E62 rfl, hk_lt 0x8E63 rfl, hk_lt 0x8E66 rfl,
    hk_lt 0x8E69 rfl,
    Bool.not_true, Bool.false_and, Bool.false_or, Bool.or_false] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    bne_iff_ne, ne_eq] at h
  rcases h with (⟨⟨⟨_, hpc⟩, hmn⟩, _⟩ | ⟨⟨⟨_, hpc⟩, hmn⟩, _⟩) | ⟨⟨⟨⟨⟨_, _⟩, hlo⟩, hhi⟩, hmx⟩, _⟩
  · exact Or.inl ⟨hpc, hmn⟩
  · exact Or.inr (Or.inl ⟨hpc, hmn⟩)
  · exact Or.inr (Or.inr ⟨hlo, hhi, hmx⟩)

private theorem isLocalAny_false_guards (pc : UInt16) (hf : isLocalAny pc = false) :
    pc ≠ 0x8004 ∧ pc ≠ 0x8009 ∧ pc ≠ 0x80B3 ∧
    pc ∉ w4015ASites ∧ pc ∉ w4015XSites ∧
    pc ≠ 0xF2D3 ∧ pc ≠ 0xF2D5 ∧ pc ≠ 0xF3AB ∧ pc ≠ 0xF3AF ∧
    pc ∉ f38dSites ∧
    pc ≠ 0x8E5E ∧ pc ≠ 0x8E61 ∧ pc ≠ 0x8E62 ∧
    (pc ≠ 0x8E63 ∧ pc ≠ 0x8E66) ∧ pc ≠ 0x8E69 ∧
    ¬ (0x8E6A ≤ pc ∧ pc ≤ 0x8E91) := by
  dsimp [isLocalAny] at hf
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
  rcases hf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩
  refine ⟨h1, h2, h3, fun hm => ?_, fun hm => ?_, h6, h7, h8, h9, fun hm => ?_,
    h11, h12, h13, ⟨h14, h15⟩, h16, fun ⟨hla, hle⟩ => h17.elim (fun hn => hn hla) (fun hn => hn hle)⟩
  · rw [List.contains_iff_mem.mpr hm] at h4; cases h4
  · rw [List.contains_iff_mem.mpr hm] at h5; cases h5
  · rw [List.contains_iff_mem.mpr hm] at h10; cases h10

private theorem apuLocal_of_isLocalAny_false {s : Nes} (hf : isLocalAny s.pc = false)
    (hcall : ∀ k d ct fs, FramesWF s s.pc k d ct fs → StackMatches s.ram s.s (ct ++ fs.flatMap Frame.bytes) →
      s.s.toNat + (ct ++ fs.flatMap Frame.bytes).length ≤ 0xFF →
      match fs with
      | Frame.call 0x8E69 _ _ _ :: rest =>
          s.x = 0x00 ∧ 0x8E6A ≤ s.pc ∧ s.pc ≤ 0x8E91 ∧ ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ rest
      | _ => ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ fs) :
    ApuDmaLocalInv s := by
  rcases isLocalAny_false_guards s.pc hf with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ⟨h14, h15⟩, h16, h17⟩
  exact ⟨fun he => False.elim (h1 he), fun he => False.elim (h2 he), fun he => False.elim (h3 he),
    fun hm => False.elim (h4 hm), fun hm => False.elim (h5 hm),
    fun he => False.elim (h6 he), fun he => False.elim (h7 he),
    fun he => False.elim (h8 he), fun he => False.elim (h9 he),
    fun hm => False.elim (h10 hm),
    fun he => False.elim (h11 he), fun he => False.elim (h12 he),
    fun he => False.elim (h13 he),
    fun hor => hor.elim (fun he => False.elim (h14 he)) (fun he => False.elim (h15 he)),
    fun he => False.elim (h16 he), fun hla => False.elim (h17 hla), hcall⟩

private theorem s2_local_of_edge (n : Nes) (h : StackClosureInv n) (_hs : ReducedStepSide n)
    (hmem : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.pc ∈ allShapeSuccs n.pc)
    (_hk2 : inJumpEngine n.pc = false)
    (hnjsr : staticMn n.pc ≠ .JSR ∨ ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.pc ≠ 0x8E69) :
    let s2 := ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2
    (s2.pc = 0x8004 → s2.a = 0x10) ∧
    (s2.pc = 0x8009 → s2.x = 0xFF) ∧
    (s2.pc = 0x80B3 → s2.a = 0x02) ∧
    (s2.pc ∈ w4015ASites → (s2.a &&& 0x10) = 0) ∧
    (s2.pc ∈ w4015XSites → (s2.x &&& 0x10) = 0) ∧
    (s2.pc = 0xF2D3 → ((s2.p &&& Flag.Z != 0) → s2.a = 0)) ∧
    (s2.pc = 0xF2D5 → s2.a = 0) ∧
    (s2.pc = 0xF3AB → s2.x = 0x04) ∧
    (s2.pc = 0xF3AF → s2.x = 0x08) ∧
    (s2.pc ∈ f38dSites → (s2.x = 0x00 ∨ s2.x = 0x04 ∨ s2.x = 0x08)) ∧
    (s2.pc = 0x8E5E → s2.a = 0x01) ∧
    (s2.pc = 0x8E61 → s2.a = 0x01) ∧
    (s2.pc = 0x8E62 → s2.a = 0x00) ∧
    ((s2.pc = 0x8E63 ∨ s2.pc = 0x8E66) → s2.x = 0x00) ∧
    (s2.pc = 0x8E69 → s2.x = 0x00) ∧
    ((0x8E6A ≤ s2.pc ∧ s2.pc ≤ 0x8E91) → s2.x ≤ 1) := by
  have hsi := h.1
  have hapu := h.2.2.1
  rcases h.2.2.2 with ⟨k, d, ct, fs, hwf, _⟩
  have hst := nodeStaticOk_of_shape hwf.1 hwf.2.1
  have hloc := apuLocalStep_of_shape hwf.1 hwf.2.1
  have hedg := hloc.2.2.2.2.2.2.2.2 _ hmem
  obtain ⟨s0, hs0⟩ : ∃ s0, (fetch.run n).2 = s0 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr (staticMode n.pc)).run s0).2 = s1 := ⟨_, rfl⟩
  have hs0_pc : s0.pc = n.pc + 1 := by rw [← hs0, fetch_run_pc]
  have hs0_prg : s0.prg = smbPrg := by rw [← hs0, fetch_run_prg, hsi.1]
  have hs1_a : s1.a = n.a := by rw [← hs1, addr_run_a, ← hs0, fetch_run_a]
  have hs1_x : s1.x = n.x := by rw [← hs1, addr_run_x, ← hs0, fetch_run_x]
  have hs1_p : s1.p = n.p := by rw [← hs1, addr_run_p, ← hs0, fetch_run_p]
  have hs0_pc_ge : s0.pc ≥ 0x8000 := by
    rw [hs0_pc]
    exact UInt16.le_iff_toNat_le.mpr (by
      have h1 : 32768 ≤ n.pc.toNat := UInt16.le_iff_toNat_le.mp hst.1
      have h2 := hst.2.1
      have hm : 1 ≤ (modeLength (staticMode n.pc)).toNat := by cases staticMode n.pc <;> decide
      rw [UInt16.toNat_add]
      change 32768 ≤ (n.pc.toNat + 1) % 65536
      rw [Nat.mod_eq_of_lt (by omega)]
      omega)
  have hlda_imm : staticMn n.pc = .LDA → staticMode n.pc = .imm →
      ((exec (staticMn n.pc)).run s1).2.a = romByteAt (n.pc + 1) := by
    intro hmn hmd
    rw [hmn]
    have hrm : s1.rm = romByteAt (n.pc + 1) := by
      rw [← hs1, hmd, addr_imm_rm s0 hs0_prg hs0_pc_ge, hs0_pc]
    exact hrm
  have hldx_imm : staticMn n.pc = .LDX → staticMode n.pc = .imm →
      ((exec (staticMn n.pc)).run s1).2.x = romByteAt (n.pc + 1) := by
    intro hmn hmd
    rw [hmn]
    have hrm : s1.rm = romByteAt (n.pc + 1) := by
      rw [← hs1, hmd, addr_imm_rm s0 hs0_prg hs0_pc_ge, hs0_pc]
    exact hrm
  dsimp only at hmem hedg ⊢
  rw [hs0, hs1] at hmem hedg ⊢
  by_cases hnl : isLocalAny ((exec (staticMn n.pc)).run s1).2.pc = true
  · have hbr_f2d3 : n.pc = 0xF2D3 → staticMn n.pc = .BNE →
        ((exec (staticMn n.pc)).run s1).2.pc = 0xF2D5 →
        ((exec (staticMn n.pc)).run s1).2.a = 0 := by
      intro hpc hmn hv
      have hmd_rel : staticMode n.pc = .rel := by rw [hpc]; decide
      have hpc_eq := exec_branch_pc_full n hsi.1 hst.1 (by rw [hpc]; decide) hmd_rel (by rw [hmn]; rfl)
      dsimp only at hpc_eq
      rw [hs0, hs1] at hpc_eq
      rw [hv, hpc] at hpc_eq
      have hbn : BranchCond .BNE n.p = false := by
        cases hb : BranchCond (staticMn n.pc) n.p
        · rw [hmn] at hb; exact hb
        · rw [hpc] at hb; rw [hb] at hpc_eq; simp only [↓reduceIte] at hpc_eq
          have : romByteAt (0xF2D3 + 1) = 4 := by decide
          rw [this] at hpc_eq; cases (by revert hpc_eq; decide : False)
      have hz_n : (n.p &&& Flag.Z != 0) = true := by
        simp only [BranchCond] at hbn
        cases hz' : (n.p &&& Flag.Z != 0)
        · simp [hz'] at hbn
        · rfl
      have ha_n : n.a = 0 := hapu.2.2.2.2.2.1 hpc hz_n
      rw [hmn, exec_a_branch .BNE rfl s1, hs1_a, ha_n]
    have hneq_3 : staticMn n.pc = .JSR → ((exec (staticMn n.pc)).run s1).2.pc ≠ 0x8E69 := by
      intro hmn heq
      rcases hnjsr with hne | hne
      · exact hne hmn
      · rw [hs0, hs1] at hne; exact hne heq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hv; rw [hv] at hedg
      simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
      exact (hlda_imm hedg.1.1.2 hedg.1.2).trans hedg.2
    · intro hv; rw [hv] at hedg
      simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
      exact (hldx_imm hedg.1.1.2 hedg.1.2).trans hedg.2
    · intro hv; rw [hv] at hedg
      simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
      exact (hlda_imm hedg.1.1.2 hedg.1.2).trans hedg.2
    · intro hm
      simp only [w4015ASites, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h
      all_goals
        rw [h] at hedg
        simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
        rw [hlda_imm hedg.1.1.1 hedg.1.1.2]
        exact hedg.1.2
    · intro hm
      simp only [w4015XSites, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h
      all_goals
        rw [h] at hedg
        simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
        rw [hldx_imm hedg.1.1.1 hedg.1.1.2]
        exact hedg.1.2
    · intro hv; rw [hv] at hedg
      simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
      rw [hedg.1.2]
      change (setNZ s1.p s1.rm &&& Flag.Z != 0) = true → s1.rm = 0
      rw [setNZ_Z_test s1.p s1.rm]
      exact fun h => beq_iff_eq.mp h
    · intro hv; rw [hv] at hedg
      simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
      exact hbr_f2d3 hedg.1.1 hedg.1.2 hv
    · intro hv; rw [hv] at hedg
      simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
      exact (hldx_imm hedg.1.1.2 hedg.1.2).trans hedg.2
    · intro hv; rw [hv] at hedg
      simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
      exact (hldx_imm hedg.1.1.2 hedg.1.2).trans hedg.2
    · intro hm
      simp only [f38dSites, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hv | hv | hv | hv | hv | hv | hv
      · rw [hv] at hedg
        simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
        rcases hedg with ((⟨⟨⟨_, hmn⟩, hmd⟩, himm⟩ | ⟨hpc, hmn⟩) | ⟨hpc, hmn⟩) | ⟨⟨hpc, hmfx⟩, _⟩
        · exact Or.inl ((hldx_imm hmn hmd).trans himm)
        · rw [hmn, exec_x_eq_of_other .BNE (by decide) (by decide) (by decide) (by decide) s1, hs1_x]
          exact Or.inr (Or.inl (hapu.2.2.2.2.2.2.2.1 hpc))
        · rw [hmn, exec_x_eq_of_other .BNE (by decide) (by decide) (by decide) (by decide) s1, hs1_x]
          exact Or.inr (Or.inr (hapu.2.2.2.2.2.2.2.2.1 hpc))
        · have hpc_mem : n.pc ∈ f38dSites := by simpa [f38dSites] using hpc
          rw [exec_x_eq_of_other _ hst.2.2.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1 hmfx s1, hs1_x]
          exact hapu.2.2.2.2.2.2.2.2.2.1 hpc_mem
      all_goals
        rw [hv] at hedg
        simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
        have hpc_mem : n.pc ∈ f38dSites := by simpa [f38dSites] using hedg.1.1
        rw [exec_x_eq_of_other _ hst.2.2.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1 hedg.1.2 s1, hs1_x]
        exact hapu.2.2.2.2.2.2.2.2.2.1 hpc_mem
    · intro hv; rw [hv] at hedg
      simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
      exact (hlda_imm hedg.1.1.2 hedg.1.2).trans hedg.2
    · intro hv; rw [hv] at hedg
      simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
      rw [hedg.1.2, exec_a_sta s1, hs1_a]
      exact hapu.2.2.2.2.2.2.2.2.2.2.1 hedg.1.1
    · intro hv; rw [hv] at hedg
      simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
      rw [hedg.1.2]
      have ha1 : n.a = 0x01 := hapu.2.2.2.2.2.2.2.2.2.2.2.1 hedg.1.1
      change (lsrF s1.a (decide (s1.p &&& Flag.C != 0))).1 = 0x00
      rw [hs1_a, ha1]; cases (s1.p &&& Flag.C != 0) <;> rfl
    · intro hor
      rcases hor with hv | hv
      · rw [hv] at hedg
        simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
        rw [hedg.2]
        have ha0 : n.a = 0x00 := hapu.2.2.2.2.2.2.2.2.2.2.2.2.1 hedg.1
        change s1.a = 0x00; rw [hs1_a, ha0]
      · rw [hv] at hedg
        simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
        rw [hedg.1.2, exec_x_eq_of_other .STA (by decide) (by decide) (by decide) (by decide) s1, hs1_x]
        exact hapu.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inl hedg.1.1)
    · intro hv; rw [hv] at hedg
      simp [edgeLocalOk, isLocalAny, w4015ASites, w4015XSites, f38dSites] at hedg
      exact False.elim (hneq_3 hedg.1.2 hv)
    · intro ⟨hla, hle⟩
      rcases edgeLocalOk_of_8e6a n.pc _ hla hle hedg with ⟨hpc, hmn⟩ | ⟨hpc, hmn⟩ | ⟨hlo, hhi, hmfx⟩
      · rw [hmn, exec_x_eq_of_other .JSR (by decide) (by decide) (by decide) (by decide) s1, hs1_x,
          hapu.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inr hpc)]
        decide
      · rw [hmn]
        have hx0 : n.x = 0x00 := hapu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpc
        change s1.x + 1 ≤ 1
        rw [hs1_x, hx0]; decide
      · rw [exec_x_eq_of_other _ hst.2.2.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1 hmfx s1, hs1_x]
        exact hapu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hlo, hhi⟩
  · have hnlf : isLocalAny ((exec (staticMn n.pc)).run s1).2.pc = false := Bool.eq_false_iff.mpr hnl
    rcases isLocalAny_false_guards _ hnlf with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ⟨h14, h15⟩, h16, h17⟩
    refine ⟨fun he => False.elim (h1 he), fun he => False.elim (h2 he), fun he => False.elim (h3 he),
      fun hm => False.elim (h4 hm), fun hm => False.elim (h5 hm),
      fun he => False.elim (h6 he), fun he => False.elim (h7 he),
      fun he => False.elim (h8 he), fun he => False.elim (h9 he),
      fun hm => False.elim (h10 hm),
      fun he => False.elim (h11 he), fun he => False.elim (h12 he),
      fun he => False.elim (h13 he),
      fun hor => hor.elim (fun he => False.elim (h14 he)) (fun he => False.elim (h15 he)),
      fun he => False.elim (h16 he), fun hla => False.elim (h17 hla)⟩

private theorem s2_pc_mem_liveIntraSuccs (n : Nes) (h : StackClosureInv n)
    (hnje : inJumpEngine n.pc = false)
    (hnjsr : staticMn n.pc ≠ .JSR) (hnrts : staticMn n.pc ≠ .RTS) (hnrti : staticMn n.pc ≠ .RTI) :
    let s2 := ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2
    s2.pc ∈ liveIntraSuccs n.pc ∧ liveIntraSuccs n.pc ⊆ allShapeSuccs n.pc := by
  have hsi := h.1
  rcases h.2.2.2 with ⟨k, d, ct, fs, hwf, _⟩
  have hst := nodeStaticOk_of_shape hwf.1 hwf.2.1
  have hkk := stackKind_of_shape hwf.1 hwf.2.1
  have hns := nodeShape_of_shape hwf.1
  obtain ⟨s0, hs0⟩ : ∃ s0, (fetch.run n).2 = s0 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr (staticMode n.pc)).run s0).2 = s1 := ⟨_, rfl⟩
  have hs0_pc : s0.pc = n.pc + 1 := by rw [← hs0, fetch_run_pc]
  have hs0_prg : s0.prg = smbPrg := by rw [← hs0, fetch_run_prg, hsi.1]
  have hs1_pc : s1.pc = n.pc + modeLength (staticMode n.pc) := by
    rw [← hs1, ← hs0]; exact postFetch_addr_pc (staticMode n.pc) n
  have hsub : liveIntraSuccs n.pc ⊆ allShapeSuccs n.pc := by
    intro v hv
    dsimp [allShapeSuccs]
    rw [beq_false_of_ne hnjsr]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hv
  refine ⟨?_, hsub⟩
  rw [hs0, hs1]
  have hnot8e16 : n.pc ≠ 0x8E16 := fun he => by rw [he] at hnje; cases hnje
  cases hbf : branchFlag (staticMn n.pc) with
  | some p =>
    rcases p with ⟨bit, cond⟩
    have hbr : BranchMn (staticMn n.pc) = true := by
      cases hmn : staticMn n.pc <;> simp [hmn, branchFlag] at hbf <;> rfl
    have hmd : staticMode n.pc = .rel :=
      (stackKind_extract hwf.1 hwf.2.1).2.2.2.2.2.2.1 hbr
    have hpc_eq := exec_branch_pc_full n hsi.1 hst.1 (by have := hst.2.1; rw [hmd] at this; exact this) hmd hbr
    dsimp only at hpc_eq
    rw [hs0, hs1] at hpc_eq
    have hnotpr := isPruned_branch_false n hsi.2.2.2.2.1 hwf.1 hwf.2.1 hbf
    dsimp [liveIntraSuccs]
    rw [beq_false_of_ne hnot8e16]; simp only [Bool.false_eq_true, ↓reduceIte, hbf]
    rw [hpc_eq]
    dsimp only at hnotpr
    rw [hmd, show modeLength .rel = 2 from rfl] at hnotpr ⊢
    cases hb : BranchCond (staticMn n.pc) n.p <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hnotpr ⊢
    · simp [hnotpr]
    · simp [hnotpr]
  | none =>
    have hnbr : BranchMn (staticMn n.pc) = false := by
      cases hmn : staticMn n.pc <;> simp [hmn, branchFlag] at hbf <;> rfl
    dsimp [liveIntraSuccs]
    rw [beq_false_of_ne hnot8e16]; simp only [Bool.false_eq_true, ↓reduceIte, hbf]
    by_cases hjmp : staticMn n.pc = .JMP
    · have hmd : staticMode n.pc = .abw :=
        (stackKind_extract hwf.1 hwf.2.1).2.2.2.2.2.1 hjmp hnot8e16
      have hta : s1.ta = romWordAt (n.pc + 1) := by
        rw [← hs1, ← hs0, hmd]
        exact postFetch_addr_abw_ta n hsi.1 hst.1 (by have := hst.2.1; rw [hmd] at this; exact this)
      have hex_jmp : ((exec .JMP).run s1).2.pc = s1.ta := rfl
      rw [hjmp, hex_jmp, hta, hmd]
      simp
    · have hspc : ((exec (staticMn n.pc)).run s1).2.pc = n.pc + modeLength (staticMode n.pc) := by
        rw [exec_pc_eq_of_other _ hst.2.2.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1 hnbr hjmp hnjsr hnrts hnrti s1]
        exact hs1_pc
      rw [hspc]
      have hoff := hst.2.2.2.2.1
      cases hmn : staticMn n.pc <;> simp only [hmn] at hnjsr hnrts hnrti hjmp hnbr hst hoff ⊢
      all_goals first
        | contradiction
        | exact False.elim (hnjsr rfl)
        | exact False.elim (hnrts rfl)
        | exact False.elim (hnrti rfl)
        | exact False.elim (hjmp rfl)
        | (dsimp [OfficialMn] at hoff; exact absurd hoff Bool.false_ne_true)
        | exact False.elim (hst.2.2.2.2.2.1 rfl)
        | exact False.elim (hst.2.2.2.2.2.2.1 rfl)
        | exact False.elim (hst.2.2.2.2.2.2.2.1 rfl)
        | (dsimp [BranchMn] at hnbr; exact absurd hnbr Bool.false_ne_true)
        | exact List.mem_singleton.mpr rfl

private theorem framesTailWF_d2_nil {k : UInt8} {ct : List UInt8} {fs : List Frame}
    (hk : k ≤ 2) (ht : FramesTailWF k 2 ct fs) : ct = [] := by
  have hct := framesTailWF_ct_len hk ht
  change ct.length + 2 = 2 at hct
  have : ct.length = 0 := by omega
  exact List.eq_nil_of_length_eq_zero this

private theorem isNoNmiPc_of_noNmiFrames {pc : UInt16} {fs : List Frame}
    (h : NoNmiFrames pc fs) : isNoNmiPc pc = true := by
  cases fs with
  | nil => exact h
  | cons f _ =>
    cases f with
    | call _ _ _ _ => exact h.1
    | disp _ _ _ _ => exact False.elim h
    | nmi _ _ _ _ _ => exact False.elim h

private theorem call8e69_tail_of_not_head (s : Nes) (rest : List Frame) :
    (∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ rest) →
    match rest with
    | Frame.call 0x8E69 _ _ _ :: rest' =>
        s.x = 0x00 ∧ 0x8E6A ≤ s.pc ∧ s.pc ≤ 0x8E91 ∧ ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ rest'
    | _ => ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ rest := by
  cases rest with
  | nil => exact fun h => h
  | cons f rs =>
    cases f with
    | disp => exact fun h => h
    | nmi => exact fun h => h
    | call ret ck cd cts =>
      by_cases h69 : ret = 0x8E69
      · subst h69; exact fun h => False.elim (h _ _ _ (List.mem_cons.mpr (Or.inl rfl)))
      · split
        · next heq => cases heq; exact fun _ => False.elim (h69 rfl)
        · exact fun h => h

private theorem match_call8e69_ne_elim {s : Nes} {ret : UInt16} {k d : UInt8} {ct : List UInt8}
    {fs : List Frame} (hne : ret ≠ 0x8E69) :
    (match (Frame.call ret k d ct :: fs) with
     | Frame.call 0x8E69 _ _ _ :: rest =>
         s.x = 0x00 ∧ 0x8E6A ≤ s.pc ∧ s.pc ≤ 0x8E91 ∧ ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ rest
     | _ => ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ (Frame.call ret k d ct :: fs)) ↔
    (∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ (Frame.call ret k d ct :: fs)) := by
  split
  · next heq => cases heq; exact absurd rfl hne
  · exact Iff.rfl

private theorem call8e69_match_cons {s2 : Nes} {ret : UInt16} {k d : UInt8}
    {ct : List UInt8} (fs : List Frame) :
    (ret = 0x8E69 → s2.x = 0x00 ∧ 0x8E6A ≤ s2.pc ∧ s2.pc ≤ 0x8E91) →
    (∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ fs) →
    match (Frame.call ret k d ct :: fs) with
    | Frame.call 0x8E69 _ _ _ :: rest =>
        s2.x = 0x00 ∧ 0x8E6A ≤ s2.pc ∧ s2.pc ≤ 0x8E91 ∧ ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ rest
    | _ => ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ (Frame.call ret k d ct :: fs) := by
  by_cases h : ret = 0x8E69
  · subst h
    exact fun ht hnr => ⟨(ht rfl).1, (ht rfl).2.1, (ht rfl).2.2, hnr⟩
  · rw [match_call8e69_ne_elim h]
    intro _ hnr ck cd cts hm
    rcases List.mem_cons.mp hm with hh | hr
    · cases hh; exact absurd rfl h
    · exact hnr ck cd cts hr

private theorem call8e69_match_step {n s2 : Nes}
    (hj_in : joyLoopStepOk n.pc = true)
    (hrts : staticMn n.pc ≠ .RTS)
    (hmem_succ : s2.pc ∈ allShapeSuccs n.pc)
    (hx_eq : modifiesX (staticMn n.pc) = false → s2.x = n.x) :
    ∀ fs : List Frame,
      (match fs with
       | Frame.call 0x8E69 _ _ _ :: rest =>
           n.x = 0x00 ∧ 0x8E6A ≤ n.pc ∧ n.pc ≤ 0x8E91 ∧ ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ rest
       | _ => ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ fs) →
      (match fs with
       | Frame.call 0x8E69 _ _ _ :: rest =>
           s2.x = 0x00 ∧ 0x8E6A ≤ s2.pc ∧ s2.pc ≤ 0x8E91 ∧ ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ rest
       | _ => ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ fs) := by
  intro fs
  cases fs with
  | nil => exact fun h => h
  | cons f rs =>
    cases f with
    | disp => exact fun h => h
    | nmi => exact fun h => h
    | call ret ck cd cts =>
      by_cases hr69 : ret = 0x8E69
      · subst hr69
        rintro ⟨hx0, hlo, hhi, hnr⟩
        have hj := hj_in
        dsimp [joyLoopStepOk] at hj
        simp only [hlo, hhi, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
          Bool.and_eq_true] at hj
        have hmfx : modifiesX (staticMn n.pc) = false := by
          simpa [Bool.not_eq_true'] using hj.1.1.1.1.1
        have hx2 : s2.x = 0x00 := (hx_eq hmfx).trans hx0
        have hjl_s := hj.2
        have hnrts_j : (staticMn n.pc == .RTS) = false := beq_false_of_ne hrts
        simp only [hnrts_j, Bool.false_or] at hjl_s
        have hpc_in := List.all_eq_true.mp hjl_s s2.pc hmem_succ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc_in
        exact ⟨hx2, hpc_in.1, hpc_in.2, hnr⟩
      · rw [match_call8e69_ne_elim hr69, match_call8e69_ne_elim hr69]
        exact fun h => h

private theorem s2_closure_inv (n : Nes) (h : StackClosureInv n) (hs : ReducedStepSide n) :
    let s2 := ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2
    s2.prg = smbPrg ∧ s2.ram.size = 0x800 ∧ s2.frozen = false ∧ DmaSafeInv s2 ∧
    ApuDmaLocalInv s2 ∧
    ∃ (k2 d2 : UInt8) (ct2 : List UInt8) (fs2 : List Frame),
      FramesWF s2 s2.pc k2 d2 ct2 fs2 ∧
      StackMatches s2.ram s2.s (ct2 ++ fs2.flatMap Frame.bytes) ∧
      s2.s.toNat + (ct2 ++ fs2.flatMap Frame.bytes).length ≤ 0xFF ∧
      BoundedFrames s2.pc k2 d2 fs2 ∧
      (¬ InNmiNow k2 fs2 → NoNmiFrames s2.pc fs2 ∧ (isPre8046Pc s2.pc = true → Pre8046Frames fs2 ∧ NmiQuiet s2)) ∧
      (if isBootPrefixPc s2.pc then s2.s = 0xFC else s2.s.toNat + (ct2 ++ fs2.flatMap Frame.bytes).length = 0xFF) := by
  have hexec_safe := exec_safe_step n h hs
  have hsp := stackClosureInv_sp_ge_dc n h
  have hs2_sp := s2_sp_ge_da n h
  have hside := stackStepSide_of_stackClosureInv n h hs
  have hs_n := h
  rcases h with ⟨hsi, hdma, hapu, k, d, ct, fs, hwf, hsm, hlen, hbnd, hnon, hbot⟩
  have hst := nodeStaticOk_of_shape hwf.1 hwf.2.1
  have hkk := stackKind_of_shape hwf.1 hwf.2.1
  have hpop := stackKindPop_of_mem hwf.1 hwf.2.1
  have hns := nodeShape_of_shape hwf.1
  have hnf := nodeFlags_of_shape hwf.1
  have hloc := apuLocalStep_of_shape hwf.1 hwf.2.1
  have hbp := bootPrefix_of_shape hwf.1 hwf.2.1
  have hpre := pre8046_of_shape hwf.1 hwf.2.1
  have hnn := noNmi_of_shape hwf.1 hwf.2.1
  obtain ⟨s0, hs0⟩ : ∃ s0, (fetch.run n).2 = s0 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr (staticMode n.pc)).run s0).2 = s1 := ⟨_, rfl⟩
  have hs1_prg : s1.prg = smbPrg := by rw [← hs1, addr_prg, ← hs0, fetch_run_prg, hsi.1]
  have hs1_ram : s1.ram = n.ram := by rw [← hs1, addr_run_ram, ← hs0, fetch_run_ram]
  have hs1_s : s1.s = n.s := by rw [← hs1, addr_run_s, ← hs0, fetch_run_s]
  have hs1_a : s1.a = n.a := by rw [← hs1, addr_run_a, ← hs0, fetch_run_a]
  have hs1_x : s1.x = n.x := by rw [← hs1, addr_run_x, ← hs0, fetch_run_x]
  have hs1_p : s1.p = n.p := by rw [← hs1, addr_run_p, ← hs0, fetch_run_p]
  have hs1_pc : s1.pc = n.pc + modeLength (staticMode n.pc) := by
    rw [← hs1, ← hs0]; exact postFetch_addr_pc (staticMode n.pc) n
  have hs2_prg : ((exec (staticMn n.pc)).run s1).2.prg = smbPrg := by
    rw [exec_prg, hs1_prg]
  have hs2_sz_other : writesNonStackMemB (staticMn n.pc) = false →
      OfficialMn (staticMn n.pc) = true → staticMn n.pc ≠ .PHA → staticMn n.pc ≠ .PHP →
      staticMn n.pc ≠ .JSR → ((exec (staticMn n.pc)).run s1).2.ram = n.ram := by
    intro hnw hoff h1 h2 h3
    rw [exec_ram_eq_of_other _ hoff hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1 hnw h1 h2 h3 s1, hs1_ram]
  -- Split by: 1) JumpEngine vs non-JumpEngine
  by_cases hje : inJumpEngine n.pc = true
  · have hnot8e69' := hapu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k d ct fs hwf hsm hlen
    rcases hwf with ⟨hsh, hk, hje_body⟩
    simp only [hje, ↓reduceIte] at hje_body
    rcases hje_body with ⟨rfl, rfl, site, len, idx, rem, rest, rfl, hsite, hidx, ht, hp⟩
    have hdt := dispatchTarget_of_mem hsite hidx
    have hnot8e69 : ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ (Frame.disp site len idx rem :: rest) :=
      hnot8e69'
    have hin_nmi : InNmiNow 1 (Frame.disp site len idx rem :: rest) :=
      Classical.byContradiction fun hni => (hnon hni).1
    rw [InNmiNow, inNmi_disp_1] at hin_nmi
    rcases hbnd with ⟨hfb, _⟩
    rcases hfb with ⟨_, _, hbud_tgt, h24, hfb_rest⟩
    by_cases h8e16 : n.pc = 0x8E16
    · -- 0x8E16: JMP ($0006) -> siteTarget site idx
      have hmn : staticMn n.pc = .JMP := by rw [h8e16]; decide
      have hmd : staticMode n.pc = .ind := by rw [h8e16]; decide
      have hrem0 : rem = 0 := by
        have hr := rem_of_jumpEnginePcInv hp
        rw [h8e16] at hr; exact hr
      subst hrem0
      have hsm_rest : StackMatches n.ram n.s (rest.flatMap Frame.bytes) := by
        simpa [Frame.bytes] using hsm
      have hlen_rest : n.s.toNat + (rest.flatMap Frame.bytes).length = 0xFF := by
        have hb : isBootPrefixPc n.pc = false := by rw [h8e16]; decide
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbot
        simpa [Frame.bytes] using hbot
      have hta : s1.ta = siteTarget site idx := by
        have h17 : romWordAt 0x8E17 = 6 := by decide
        have hram67 : n.ram.get! 6 = (siteTarget site idx).toUInt8 ∧
            n.ram.get! 7 = (siteTarget site idx >>> 8).toUInt8 := by
          rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
            ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, h6, h7⟩
          all_goals try (rw [h8e16] at h0; cases (by revert h0; decide : False))
          exact ⟨h6, h7⟩
        have hta_ind := addr_ind_ta_ram (fetch.run n).2 (by rw [fetch_run_prg, hsi.1])
          (by rw [fetch_run_pc, h8e16]; decide) (by rw [fetch_run_pc, h8e16]; decide)
          (by rw [fetch_run_pc, h8e16]; change romWordAt 0x8E17 < 0x2000; rw [h17]; decide)
          (by rw [fetch_run_pc, h8e16]; change romWordAt 0x8E17 + 1 < 0x2000; rw [h17]; decide)
          (by rw [fetch_run_pc, h8e16]; change (romWordAt 0x8E17 &&& 0xFF == 0xFF) = false; rw [h17]; decide)
        rw [← hs1, hmd, ← hs0]
        rw [hta_ind, fetch_run_pc, h8e16, fetch_run_ram, show (0x8E16 : UInt16) + 1 = 0x8E17 from rfl, h17]
        unfold ramWord
        simp only [show (6 : UInt16) + 1 = 7 from rfl,
          show (6 &&& (2047 : UInt16)).toNat = 6 from by decide,
          show (7 &&& (2047 : UInt16)).toNat = 7 from by decide,
          hram67.1, hram67.2]
        exact u16_reconstruct (siteTarget site idx)
      have hex_jmp : ((exec .JMP).run s1).2.pc = siteTarget site idx := by
        change s1.ta = _; exact hta
      have h2ram : ((exec (staticMn n.pc)).run s1).2.ram = n.ram := by
        rw [hmn]; exact hs1_ram
      have h2s : ((exec (staticMn n.pc)).run s1).2.s = n.s := by
        rw [hmn]; exact hs1_s
      have h2pc : ((exec (staticMn n.pc)).run s1).2.pc = siteTarget site idx := by
        rw [hmn]; exact hex_jmp
      dsimp only
      rw [hs0, hs1]
      dsimp only at hexec_safe
      rw [hs0, hs1] at hexec_safe
      have hsh_t := hdt.2.2.2.1
      have hnje_t := hdt.2.2.2.2.1
      have hbp_t := hdt.2.2.2.2.2.1
      have hpre_t := hdt.2.2.2.2.2.2.1
      have hloc_t := hdt.2.2.2.2.2.2.2
      have hwf2 : FramesWF ((exec (staticMn n.pc)).run s1).2 ((exec (staticMn n.pc)).run s1).2.pc 1 2 [] rest := by
        refine ⟨by rw [h2pc]; exact hsh_t, by decide, ?_⟩
        rw [h2pc, hnje_t]; exact ht
      have hsm2 : StackMatches ((exec (staticMn n.pc)).run s1).2.ram ((exec (staticMn n.pc)).run s1).2.s
          ([] ++ rest.flatMap Frame.bytes) := by
        rw [h2ram, h2s]; simpa using hsm_rest
      have hlen2 : ((exec (staticMn n.pc)).run s1).2.s.toNat + ([] ++ rest.flatMap Frame.bytes).length ≤ 0xFF := by
        rw [h2s]; simpa using le_of_eq hlen_rest
      have hnot8e69_rest : ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ rest :=
        fun ck cd cts hm => hnot8e69 ck cd cts (List.mem_cons_of_mem _ hm)
      have hapu2 : ApuDmaLocalInv ((exec (staticMn n.pc)).run s1).2 := by
        refine apuLocal_of_isLocalAny_false (by rw [h2pc]; exact hloc_t) fun k' d' ct' fs' hwf' hsm' hlen' => ?_
        refine framesWF_call8e69_transfer _ hwf2 hsm2 hlen2 hwf' hsm' hlen' ?_
        exact call8e69_tail_of_not_head _ rest hnot8e69_rest
      refine ⟨hs2_prg, by rw [h2ram, hsi.2.1], hexec_safe.1, hexec_safe.2, hapu2, 1, 2, [], rest, hwf2, hsm2, hlen2, ?_, ?_, ?_⟩
      · refine ⟨hfb_rest, ?_⟩
        rw [h2pc, hnje_t]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hbud_tgt, fun hni => False.elim (hni hin_nmi), by simpa using Nat.le_trans (Nat.add_le_add_left h24 0) (by decide)⟩
      · intro hni; exact False.elim (hni hin_nmi)
      · rw [h2pc, hbp_t]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h2s]; simpa using hlen_rest
    · -- 0x8E04..0x8E14
      have hjstep := jumpEngine_next_step n hs_n site len idx rem rest hsite hidx ht hp h8e16 hsm
        (by have hb : isBootPrefixPc n.pc = false := by
              cases hbn : isBootPrefixPc n.pc
              · rfl
              · have := (hbp.2.1 hbn).2.2.1; rw [hje] at this; cases this
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbot; exact hbot)
      dsimp only at hjstep
      rcases hjstep with ⟨hje2, d', rem', hwf2, hsm2, hlen2⟩
      have hlen2_le : ((exec (staticMn n.pc)).run s1).2.s.toNat +
          ((Frame.disp site len idx rem' :: rest).flatMap Frame.bytes).length ≤ 0xFF := by
        rw [← hs1, ← hs0]; exact le_of_eq hlen2
      have hnot8e69' : ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ (Frame.disp site len idx rem' :: rest) := by
        intro ck cd cts hm
        rcases List.mem_cons.mp hm with hhd | htl
        · cases hhd
        · exact hnot8e69 ck cd cts (List.mem_cons_of_mem _ htl)
      have hnot_loc2 : isLocalAny ((exec (staticMn n.pc)).run s1).2.pc = false := by
        have hje2' : inJumpEngine ((exec (staticMn n.pc)).run s1).2.pc = true := by
          rw [← hs1, ← hs0]; exact hje2
        simp only [inJumpEngine, Bool.and_eq_true, decide_eq_true_eq] at hje2'
        exact (by decide : ∀ pc : UInt16, 0x8E04 ≤ pc → pc ≤ 0x8E16 → isLocalAny pc = false)
          _ hje2'.1 hje2'.2
      dsimp only
      rw [hs0, hs1]
      dsimp only at hexec_safe
      rw [hs0, hs1] at hexec_safe
      have hapu2 : ApuDmaLocalInv ((exec (staticMn n.pc)).run s1).2 := by
        refine apuLocal_of_isLocalAny_false hnot_loc2 fun k' d' ct' fs' hwf' hsm' hlen' => ?_
        rw [hs0, hs1] at hwf2 hsm2
        exact framesWF_call8e69_transfer _ hwf2 hsm2 hlen2_le hwf' hsm' hlen' hnot8e69'
      have hs2_sz : ((exec (staticMn n.pc)).run s1).2.ram.size = 0x800 := by
        rw [exec_ramSize, hs1_ram, hsi.2.1]
      refine ⟨hs2_prg, hs2_sz, hexec_safe.1, hexec_safe.2, hapu2, 1, d', [], Frame.disp site len idx rem' :: rest,
        by rw [← hs1, ← hs0]; exact hwf2, by rw [← hs1, ← hs0]; exact hsm2, hlen2_le, ?_, ?_, ?_⟩
      · refine ⟨⟨hsite, hidx, hbud_tgt, h24, hfb_rest⟩, ?_⟩
        rw [← hs1, ← hs0, hje2]
        exact trivial
      · intro hni
        rw [InNmiNow, inNmi_disp_1] at hni
        exact False.elim (hni hin_nmi)
      · have hbp2 : isBootPrefixPc ((exec (staticMn n.pc)).run s1).2.pc = false := by
          have hje2' : inJumpEngine ((exec (staticMn n.pc)).run s1).2.pc = true := by
            rw [← hs1, ← hs0]; exact hje2
          simp only [inJumpEngine, Bool.and_eq_true, decide_eq_true_eq] at hje2'
          exact (by decide : ∀ pc : UInt16, 0x8E04 ≤ pc → pc ≤ 0x8E16 → isBootPrefixPc pc = false)
            _ hje2'.1 hje2'.2
        simp only [hbp2, Bool.false_eq_true, ↓reduceIte]
        rw [← hs1, ← hs0]; exact hlen2
  · have hnje : inJumpEngine n.pc = false := Bool.eq_false_iff.mpr hje
    rcases hwf with ⟨hsh, hk, htail⟩
    simp only [hnje, Bool.false_eq_true, ↓reduceIte] at htail
    have hbp_none : ∀ {s : Nes}, isLocalAny s.pc = false →
        (∀ k d ct fs, FramesWF s s.pc k d ct fs → StackMatches s.ram s.s (ct ++ fs.flatMap Frame.bytes) →
          s.s.toNat + (ct ++ fs.flatMap Frame.bytes).length ≤ 0xFF →
          match fs with
          | Frame.call 0x8E69 _ _ _ :: rest =>
              s.x = 0x00 ∧ 0x8E6A ≤ s.pc ∧ s.pc ≤ 0x8E91 ∧ ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ rest
          | _ => ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ fs) →
        ApuDmaLocalInv s := fun hf hcall => apuLocal_of_isLocalAny_false hf hcall
    have hapu_edge_of : ∀ {k2 d2 : UInt8} {ct2 : List UInt8} {fs2 : List Frame},
        let s2 := ((exec (staticMn n.pc)).run s1).2
        s2.pc ∈ allShapeSuccs n.pc → (staticMn n.pc = .JSR → s2.pc ≠ 0x8E69) →
        FramesWF s2 s2.pc k2 d2 ct2 fs2 →
        StackMatches s2.ram s2.s (ct2 ++ fs2.flatMap Frame.bytes) →
        s2.s.toNat + (ct2 ++ fs2.flatMap Frame.bytes).length ≤ 0xFF →
        (match fs2 with
         | Frame.call 0x8E69 _ _ _ :: rest =>
             s2.x = 0x00 ∧ 0x8E6A ≤ s2.pc ∧ s2.pc ≤ 0x8E91 ∧ ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ rest
         | _ => ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ fs2) →
        ApuDmaLocalInv s2 := by
      intro k2 d2 ct2 fs2 s2 hmem hnj hwf2 hsm2 hlen2 hmatch2
      have hloc_edge := s2_local_of_edge n hs_n hs (by rw [hs0, hs1]; exact hmem) hnje
        (by by_cases hm : staticMn n.pc = .JSR
            · exact Or.inr (by rw [hs0, hs1]; exact hnj hm)
            · exact Or.inl hm)
      dsimp only at hloc_edge
      rw [hs0, hs1] at hloc_edge
      refine ⟨hloc_edge.1, hloc_edge.2.1, hloc_edge.2.2.1, hloc_edge.2.2.2.1, hloc_edge.2.2.2.2.1,
        hloc_edge.2.2.2.2.2.1, hloc_edge.2.2.2.2.2.2.1, hloc_edge.2.2.2.2.2.2.2.1, hloc_edge.2.2.2.2.2.2.2.2.1,
        hloc_edge.2.2.2.2.2.2.2.2.2.1, hloc_edge.2.2.2.2.2.2.2.2.2.2.1, hloc_edge.2.2.2.2.2.2.2.2.2.2.2.1,
        hloc_edge.2.2.2.2.2.2.2.2.2.2.2.2.1, hloc_edge.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hloc_edge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hloc_edge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        fun k' d' ct' fs' hwf' hsm' hlen' => ?_⟩
      exact framesWF_call8e69_transfer s2 hwf2 hsm2 hlen2 hwf' hsm' hlen' hmatch2
    -- Subcase by mnemonic class: JSR, RTS, RTI, PHA/PHP, PLA/PLP, TXS, other
    by_cases hjsr : staticMn n.pc = .JSR
    · -- JSR
      have hsk_j := (stackKind_extract hsh hk).2.2.2.2.1 hjsr
      have hmd : staticMode n.pc = .abw := hsk_j.1
      have hbp_f : isBootPrefixPc n.pc = false := by
        cases hb : isBootPrefixPc n.pc
        · rfl
        · exact False.elim ((hbp.2.1 hb).2.2.2.1 hjsr)
      have hlen_exact : n.s.toNat + (ct ++ fs.flatMap Frame.bytes).length = 0xFF := by
        simp only [hbp_f, Bool.false_eq_true, ↓reduceIte] at hbot; exact hbot
      have hta : s1.ta = romWordAt (n.pc + 1) := by
        rw [← hs1, ← hs0, hmd]
        exact postFetch_addr_abw_ta n hsi.1 hst.1 (by have := hst.2.1; rw [hmd] at this; exact this)
      have hspc1 : s1.pc = n.pc + 3 := by
        rw [hs1_pc, hmd]; rfl
      have hnot8e69_pc : ¬ (0x8E6A ≤ n.pc ∧ n.pc ≤ 0x8E91) := by
        intro ⟨hlo, hhi⟩
        have hj := hloc.2.2.2.2.2.2.1
        dsimp [joyLoopStepOk] at hj
        simp only [hlo, hhi, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          bne_iff_ne, ne_eq] at hj
        exact hj.1.1.1.1.2 hjsr
      have hnot8e69_fs : ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ fs := by
        have hm := hapu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k d ct fs ⟨hsh, hk, by simp [hnje, htail]⟩ hsm hlen
        cases fs with
        | nil => exact hm
        | cons f rs =>
          cases f with
          | disp => exact False.elim htail
          | nmi => exact hm
          | call ret ck cd cts =>
            by_cases h69 : ret = 0x8E69
            · subst h69; exfalso; exact hnot8e69_pc ⟨hm.2.1, hm.2.2.1⟩
            · split at hm
              · simp only [List.cons.injEq, Frame.call.injEq, h69, false_and] at *
              · exact hm
      have hex_j := exec_jsr_state' s1
      rw [hjsr] at hs2_prg hexec_safe hapu_edge_of
      rw [hjsr]
      rw [hs0, hs1]
      dsimp only at hexec_safe
      rw [hs0, hs1] at hexec_safe
      have h2sz : ((exec .JSR).run s1).2.ram.size = 0x800 := by
        rw [exec_ramSize, hs1_ram, hsi.2.1]
      have h2pc : ((exec .JSR).run s1).2.pc = romWordAt (n.pc + 1) := by rw [hex_j.1, hta]
      have h2s : ((exec .JSR).run s1).2.s = n.s - 2 := by rw [hex_j.2.1, hs1_s]
      have h2a : ((exec .JSR).run s1).2.a = n.a := by rw [hex_j.2.2.1, hs1_a]
      have h2x : ((exec .JSR).run s1).2.x = n.x := by rw [hex_j.2.2.2.1, hs1_x]
      have h2ram : ((exec .JSR).run s1).2.ram =
          ((n.ram.set! (stackAddr n.s &&& 0x7FF).toNat ((n.pc + 2) >>> 8).toUInt8).set!
            (stackAddr (n.s - 1) &&& 0x7FF).toNat (n.pc + 2).toUInt8) := by
        rw [hex_j.2.2.2.2.2, hs1_ram, hs1_s, hspc1, ui16_add3_sub1 n.pc (by have := hst.2.1; rw [hmd] at this; exact this)]
      have hpush_sm := stackMatches_push2 n.ram n.s ((n.pc + 2) >>> 8).toUInt8 (n.pc + 2).toUInt8
        (ct ++ fs.flatMap Frame.bytes) hsi.2.1 (by omega) hlen hsm
      dsimp only at hpush_sm
      have hlen_sub : (n.s - 2).toNat + ((n.pc + 2).toUInt8 :: ((n.pc + 2) >>> 8).toUInt8 :: (ct ++ fs.flatMap Frame.bytes)).length = 0xFF := by
        have hns : (n.s - 2).toNat = n.s.toNat - 2 := by
          rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by change 2 ≤ n.s.toNat; omega))]; rfl
        simp only [List.length_cons] at hlen_exact ⊢; omega
      have hjs_loc := hloc.2.2.2.2.2.2.2.1
      dsimp [jsrOkForLocal] at hjs_loc
      simp only [hjsr, bne_self_eq_false, Bool.false_or] at hjs_loc
      by_cases h8e04 : romWordAt (n.pc + 1) = 0x8E04
      · -- JSR 0x8E04
        simp only [h8e04, beq_self_eq_true, ↓reduceIte] at hjs_loc
        have hdsp : dispatchSites.toList.any (fun s => s.1 == n.pc) = true := by
          cases hd : dispatchSites.toList.any (fun s => s.1 == n.pc) <;>
            simp only [hd] at hjs_loc
          · exact absurd hjs_loc Bool.false_ne_true
          · rfl
        have hsh12 : (shapeAt n.pc == some (1, 2)) = true := by
          cases hs12 : (shapeAt n.pc == some (1, 2)) <;>
            simp only [hdsp, hs12, Bool.true_and] at hjs_loc
          · cases hjs_loc
          · rfl
        have hmem_dsp : ∃ len, (n.pc, len) ∈ dispatchSites.toList := by
          rcases List.any_eq_true.mp hdsp with ⟨⟨s, l⟩, hmem_l, heq_s⟩
          have : s = n.pc := beq_iff_eq.mp heq_s
          subst this
          exact ⟨l, hmem_l⟩
        rcases hmem_dsp with ⟨len, hmem_dsp⟩
        have hidx : n.a.toNat < len := hs.1 len hmem_dsp
        have hdt := dispatchTarget_of_mem hmem_dsp hidx
        have hkd12 : k = 1 ∧ d = 2 := by
          rw [hsh] at hsh12
          simp only [beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at hsh12
          exact hsh12
        rcases hkd12 with ⟨rfl, rfl⟩
        have hct_nil : ct = [] := framesTailWF_d2_nil (by decide) htail
        subst hct_nil
        have hnpc_false : isNoNmiPc n.pc = false := by
          cases hnp : isNoNmiPc n.pc
          · rfl
          · exact False.elim (((hnn.2 hnp).2.2.2.2 hjsr).1 h8e04)
        have hin_nmi' : InNmi 1 fs := Classical.byContradiction fun hni => by
          have hnn_f := (hnon hni).1
          have ht_n : isNoNmiPc n.pc = true := isNoNmiPc_of_noNmiFrames hnn_f
          rw [hnpc_false] at ht_n; cases ht_n
        have hbud_n : (fs.flatMap Frame.bytes).length ≤ callerBudget n.pc := by
          rcases hbnd with ⟨_, hb2⟩
          simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hb2
          exact hb2.1
        have hbd_site := dispatchBudget_of_mem hmem_dsp
        have hbud_24 : (fs.flatMap Frame.bytes).length ≤ 24 := by
          have := hbd_site.2.1; omega
        have hbud_tgt : (fs.flatMap Frame.bytes).length ≤ callerBudget (siteTarget n.pc n.a.toNat) :=
          Nat.le_trans hbud_n (hbd_site.2.2 n.a.toNat hidx)
        have h2sh : shapeAt 0x8E04 = some (1, 2) := by decide
        have hwf2 : FramesWF ((exec .JSR).run s1).2 ((exec .JSR).run s1).2.pc 1 2 []
            (Frame.disp n.pc len n.a.toNat 2 :: fs) := by
          refine ⟨by rw [h2pc, h8e04]; exact h2sh, by decide, ?_⟩
          rw [h2pc, h8e04, show inJumpEngine 0x8E04 = true from by decide]
          simp only [↓reduceIte]
          refine ⟨trivial, trivial, n.pc, len, n.a.toNat, 2, fs, rfl, hmem_dsp, hidx, htail, Or.inl ?_⟩
          exact ⟨rfl, rfl, by rw [h2a]⟩
        have hsm2 : StackMatches ((exec .JSR).run s1).2.ram ((exec .JSR).run s1).2.s
            ([] ++ (Frame.disp n.pc len n.a.toNat 2 :: fs).flatMap Frame.bytes) := by
          rw [h2ram, h2s]
          simpa [List.flatMap_cons, Frame.bytes] using hpush_sm.1
        have hlen2 : ((exec .JSR).run s1).2.s.toNat +
            ([] ++ (Frame.disp n.pc len n.a.toNat 2 :: fs).flatMap Frame.bytes).length ≤ 0xFF := by
          rw [h2s]; simpa [List.flatMap_cons, Frame.bytes] using le_of_eq hlen_sub
        have hnot8e69_2 : ∀ ck cd cts, Frame.call 0x8E69 ck cd cts ∉ (Frame.disp n.pc len n.a.toNat 2 :: fs) := by
          intro ck cd cts hm
          rcases List.mem_cons.mp hm with hh | hr
          · cases hh
          · exact hnot8e69_fs ck cd cts hr
        have hloc2 : isLocalAny ((exec .JSR).run s1).2.pc = false := by
          rw [h2pc, h8e04]; decide
        have hapu2 : ApuDmaLocalInv ((exec .JSR).run s1).2 := by
          refine apuLocal_of_isLocalAny_false hloc2 fun k' d' ct' fs' hwf' hsm' hlen' => ?_
          exact framesWF_call8e69_transfer _ hwf2 hsm2 hlen2 hwf' hsm' hlen' hnot8e69_2
        refine ⟨hs2_prg, h2sz, hexec_safe.1, hexec_safe.2, hapu2, 1, 2, [], Frame.disp n.pc len n.a.toNat 2 :: fs,
          hwf2, hsm2, hlen2, ?_, ?_, ?_⟩
        · refine ⟨⟨hmem_dsp, hidx, hbud_tgt, hbud_24, hbnd.1⟩, ?_⟩
          rw [h2pc, h8e04, show inJumpEngine 0x8E04 = true from by decide]; exact trivial
        · intro hni
          rw [InNmiNow, inNmi_disp_1] at hni
          exact False.elim (hni hin_nmi')
        · rw [h2pc, h8e04, show isBootPrefixPc 0x8E04 = false from by decide]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [h2s]; simpa [List.flatMap_cons, Frame.bytes] using hlen_sub
      · -- JSR callee ≠ 0x8E04
        have h8e04_b : (romWordAt (n.pc + 1) == 0x8E04) = false := beq_false_of_ne h8e04
        simp only [h8e04_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', bne_iff_ne, ne_eq, beq_iff_eq] at hjs_loc
        rcases hjs_loc with ⟨⟨hret_loc, h8e66⟩, hcal_loc⟩
        have hshapeIs : ∀ pc a b, shapeIs pc a b = true → shapeAt pc = some (a, b) := by
          intro pc a b hs_b
          unfold shapeIs at hs_b
          cases hst_pc : shapeAt pc with
          | none => simp [hst_pc] at hs_b
          | some p =>
            rcases p with ⟨pa, pb⟩
            simp only [hst_pc, beq_iff_eq, Option.some.injEq] at hs_b
            exact congrArg some hs_b
        have hsh_succ : shapeAt (romWordAt (n.pc + 1)) = some (1, 2) ∧ shapeAt (n.pc + 3) = some (k, d) := by
          dsimp only [nodeShapeOk] at hns
          rw [hjsr, hmd, show modeLength .abw = 3 from rfl] at hns
          have hpc_ne16 : (n.pc == 0x8E16) = false :=
            beq_false_of_ne (fun h => by rw [h] at hnje; exact absurd hnje (by decide))
          change (if (n.pc == 0x8E16) = true then true else _) = true at hns
          rw [hpc_ne16] at hns
          simp only [Bool.false_eq_true, ↓reduceIte, branchFlag, h8e04_b, Bool.and_eq_true] at hns
          exact ⟨hshapeIs _ 1 2 hns.1, hshapeIs _ k d hns.2⟩
        have hfl_ret : flagsAt (n.pc + 3) = (0, 0) := by
          dsimp only [nodeFlagsOk] at hnf
          rw [hjsr, hmd, show modeLength .abw = 3 from rfl] at hnf
          have hpc_ne16 : (n.pc == 0x8E16) = false :=
            beq_false_of_ne (fun h => by rw [h] at hnje; exact absurd hnje (by decide))
          change (if (n.pc == 0x8E16) = true then true else _) = true at hnf
          rw [hpc_ne16] at hnf
          simp only [Bool.false_eq_true, ↓reduceIte, branchFlag, h8e04_b, Bool.and_eq_true, beq_iff_eq] at hnf
          exact hnf.2
        have hbd_j := (budget_of_shape hsh hk hnje).2.2.2.2.2 hjsr h8e04
        have hnje_cal : inJumpEngine (romWordAt (n.pc + 1)) = false := hbd_j.1
        have hnje_ret : inJumpEngine (n.pc + 3) = false := hsk_j.2.2.2 h8e04
        have hbp_ret : isBootPrefixPc (n.pc + 3) = false := hsk_j.2.1
        have hbp_cal : isBootPrefixPc (romWordAt (n.pc + 1)) = false := hsk_j.2.2.1
        let fs2 := Frame.call (n.pc + 3) k d ct :: fs
        have hwf2 : FramesWF ((exec .JSR).run s1).2 ((exec .JSR).run s1).2.pc 1 2 [] fs2 := by
          refine ⟨by rw [h2pc]; exact hsh_succ.1, by decide, ?_⟩
          rw [h2pc, hnje_cal]
          simp only [fs2, Bool.false_eq_true, ↓reduceIte, FramesTailWF, beq_self_eq_true, List.length_nil,
            Nat.zero_add, hsh_succ.2, hnje_ret, hk, hfl_ret, true_and]
          exact ⟨by decide, by decide, htail⟩
        have hsm2 : StackMatches ((exec .JSR).run s1).2.ram ((exec .JSR).run s1).2.s ([] ++ fs2.flatMap Frame.bytes) := by
          rw [h2ram, h2s]
          have hsub1 := ui16_add3_sub1 n.pc (by have := hst.2.1; rw [hmd] at this; exact this)
          simpa [fs2, List.flatMap_cons, Frame.bytes, hsub1] using hpush_sm.1
        have hlen2_exact : ((exec .JSR).run s1).2.s.toNat + ([] ++ fs2.flatMap Frame.bytes).length = 0xFF := by
          rw [h2s]
          have hsub1 := ui16_add3_sub1 n.pc (by have := hst.2.1; rw [hmd] at this; exact this)
          simpa [fs2, List.flatMap_cons, Frame.bytes, hsub1] using hlen_sub
        have hlen2 : ((exec .JSR).run s1).2.s.toNat + ([] ++ fs2.flatMap Frame.bytes).length ≤ 0xFF :=
          le_of_eq hlen2_exact
        have hct_d : ct.length + 2 = d.toNat := framesTailWF_ct_len hk htail
        have hd_ge2 : 2 ≤ d.toNat := by omega
        have hfs2_len : (fs2.flatMap Frame.bytes).length = d.toNat + (fs.flatMap Frame.bytes).length := by
          simp only [fs2, List.flatMap_cons, Frame.bytes, List.length_append, List.length_cons,
            List.length_nil]
          omega
        have hbud_n : (fs.flatMap Frame.bytes).length ≤ callerBudget n.pc ∧
            (¬ InNmi k fs → (fs.flatMap Frame.bytes).length ≤ noNmiBudget n.pc) := by
          rcases hbnd with ⟨_, hb2⟩
          simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hb2
          exact ⟨hb2.1, hb2.2.1⟩
        have hbnd2 : BoundedFrames ((exec .JSR).run s1).2.pc 1 2 fs2 := by
          refine ⟨⟨Nat.le_trans hbud_n.1 hbd_j.2.2.2.2.1, fun hni => Nat.le_trans (hbud_n.2 hni) ?_,
            hbnd.1, hbp_ret, hret_loc⟩, ?_⟩
          · have hnn_f := (hnon hni).1
            have hnpc : isNoNmiPc n.pc = true := isNoNmiPc_of_noNmiFrames hnn_f
            exact (hbd_j.2.2.2.2.2 hnpc).2
          · rw [h2pc, hnje_cal]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hlen_cal : (fs2.flatMap Frame.bytes).length ≤ callerBudget (romWordAt (n.pc + 1)) := by
              rw [hfs2_len]; have := hbud_n.1; have := hbd_j.2.2.2.1; omega
            have hbd_cal := budget_of_shape hsh_succ.1 (by decide) hnje_cal
            refine ⟨hlen_cal, fun hni => ?_, by
              have := hbd_cal.2.2.1
              change (2 : UInt8).toNat - 2 + (fs2.flatMap Frame.bytes).length ≤ 35
              rw [show (2 : UInt8).toNat = 2 from rfl] at this ⊢
              omega⟩
            have hni_k : ¬ InNmi k fs := by rwa [← inNmi_call_iff htail hk]
            have hnn_f := (hnon hni_k).1
            have hnpc : isNoNmiPc n.pc = true := isNoNmiPc_of_noNmiFrames hnn_f
            rw [hfs2_len]
            have := hbud_n.2 hni_k; have := (hbd_j.2.2.2.2.2 hnpc).1; omega
        have hmem_cal : ((exec .JSR).run s1).2.pc ∈ allShapeSuccs n.pc := by
          rw [h2pc]; dsimp [allShapeSuccs]
          rw [beq_iff_eq.mpr hjsr, bne_iff_ne.mpr h8e04]; simp
        have hmem_ret : n.pc + 3 ∈ allShapeSuccs n.pc := by
          dsimp [allShapeSuccs]
          rw [beq_iff_eq.mpr hjsr, bne_iff_ne.mpr h8e04]; simp
        have hnj_69 : ((exec .JSR).run s1).2.pc ≠ 0x8E69 := by
          rw [h2pc]
          rcases hcal_loc with hc | hc
          · intro h; rw [h] at hc; revert hc; decide
          · rw [hc]; decide
        have hmatch2 :=
          call8e69_match_cons (s2 := ((exec .JSR).run s1).2) (ret := n.pc + 3) (k := k) (d := d) (ct := ct) fs
            (fun hr69 => by
            have hpc8e66 : n.pc = 0x8E66 := by
              apply UInt16.toNat.inj
              have hlt3 : n.pc.toNat + 3 < 0x10000 := by
                have := hst.2.1; rw [hmd] at this
                change n.pc.toNat + (modeLength .abw).toNat < 0x10000 at this
                rw [show (modeLength .abw).toNat = 3 from rfl] at this; exact this
              have ht := congrArg UInt16.toNat hr69
              rw [UInt16.toNat_add] at ht
              have h3 : (3 : UInt16).toNat = 3 := rfl
              rw [h3] at ht
              change (n.pc.toNat + 3) % 65536 = 0x8E69 at ht
              rw [Nat.mod_eq_of_lt hlt3] at ht
              change n.pc.toNat = 0x8E66
              omega
            rcases h8e66 with hne66 | ⟨hcal6a, _⟩
            · exact False.elim (hne66 hpc8e66)
            · exact ⟨by rw [h2x]; exact hapu.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inr hpc8e66),
                by rw [h2pc, hcal6a]; decide, by rw [h2pc, hcal6a]; decide⟩) hnot8e69_fs
        have hapu2 := hapu_edge_of hmem_cal (fun _ => hnj_69) hwf2 hsm2 hlen2 hmatch2
        refine ⟨hs2_prg, h2sz, hexec_safe.1, hexec_safe.2, hapu2, 1, 2, [], fs2, hwf2, hsm2, hlen2, hbnd2, ?_, ?_⟩
        · intro hni
          rw [InNmiNow, inNmi_call_iff htail hk] at hni
          rcases hnon hni with ⟨hnn_n, hpre_n⟩
          have hnpc : isNoNmiPc n.pc = true := isNoNmiPc_of_noNmiFrames hnn_n
          have hnn_cal : isNoNmiPc (romWordAt (n.pc + 1)) = true := (hnn.2 hnpc).2.2.2.2 hjsr |>.2.1
          have hnn_ret : isNoNmiPc (n.pc + 3) = true := (hnn.2 hnpc).2.2.2.2 hjsr |>.2.2
          have himp_pre : isPre8046Pc ((exec .JSR).run s1).2.pc = false → isPre8046Pc (n.pc + 3) = false := by
            intro hcal_f
            rw [h2pc] at hcal_f
            have hnp_n : isPre8046Pc n.pc = false := by
              cases hpn : isPre8046Pc n.pc
              · rfl
              · have := (hpre.2.2 hpn).2.2.1 hjsr
                rw [this.2.1] at hcal_f
                have : isPre8046Pc 0x90CC = true := by decide
                rw [this] at hcal_f; cases hcal_f
            exact hpre.2.1 hnpc hnp_n _ hmem_ret
          have hnn_ret_fs : NoNmiFrames (n.pc + 3) fs := by
            cases fs with
            | nil => exact hnn_ret
            | cons f rs =>
              cases f with
              | disp => exact False.elim hnn_n
              | nmi => exact False.elim hnn_n
              | call r' ck' cd' cts' =>
                refine ⟨hnn_ret, hnn_n.2.1, hnn_n.2.2.1, fun hpre_ret => ?_⟩
                have hnp_n : isPre8046Pc n.pc = false := by
                  cases hpn : isPre8046Pc n.pc
                  · rfl
                  · have h802b := (hpre.2.2 hpn).2.2.1 hjsr
                    rw [h802b.1, show (0x802B : UInt16) + 3 = 0x802E from rfl, h802b.2.2] at hpre_ret
                    cases hpre_ret
                exact hnn_n.2.2.2 hnp_n
          refine ⟨⟨by rw [h2pc]; exact hnn_cal, hnn_ret, hnn_ret_fs, himp_pre⟩, fun hcal_t => ?_⟩
          rw [h2pc] at hcal_t
          have hp_n : isPre8046Pc n.pc = true := by
            cases hpn : isPre8046Pc n.pc
            · exfalso
              have hmem_c : romWordAt (n.pc + 1) ∈ allShapeSuccs n.pc := by rw [← h2pc]; exact hmem_cal
              have := hpre.2.1 hnpc hpn _ hmem_c
              rw [this] at hcal_t; cases hcal_t
            · rfl
          have h802b := (hpre.2.2 hp_n).2.2.1 hjsr
          have hp_f := hpre_n hp_n
          refine ⟨⟨by rw [h802b.1]; exact h802b.2.2, hp_f.1⟩, ?_⟩
          have hnq := (pre8046_nmiQuiet_step n hs_n hs hp_f.2 hp_n).1
          have hstep := (pre8046_nmiQuiet_step n hs_n hs hp_f.2 hp_n).2
          rw [hs0, hs1, hjsr] at hstep; rw [← hstep]; exact hnq
        · rw [h2pc, hbp_cal]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hlen2_exact
    · -- non-JSR (inJumpEngine n.pc = false)
      have hnot_js_succ : staticMn n.pc = .JSR → ((exec (staticMn n.pc)).run s1).2.pc ≠ 0x8E69 := fun h => False.elim (hjsr h)
      by_cases hrts : staticMn n.pc = .RTS
      · -- RTS
        have hpop_r := hpop.2.2.1 hrts
        have hk1 : k = 1 := hpop_r.2
        subst hk1
        have hd2 : d = 2 := (stackKind_extract hsh hk).2.2.1 hrts
        subst hd2
        have hct_nil : ct = [] := framesTailWF_d2_nil (by decide) htail
        subst hct_nil
        cases fs with
        | nil => exact False.elim htail
        | cons f rest =>
          cases f with
          | disp => exact False.elim htail
          | nmi => exact False.elim htail
          | call ret ck cd cts =>
            have ⟨_, _, hsh_r, hnje_r, hck_r, hfl_r, htail_r⟩ := htail
            have hbp_n : isBootPrefixPc n.pc = false := by
              cases hb : isBootPrefixPc n.pc
              · rfl
              · exact False.elim ((hbp.2.1 hb).2.2.2.2.2.2.2.2.1 hrts)
            have hlen_exact : n.s.toNat + ([] ++ (Frame.call ret ck cd cts :: rest).flatMap Frame.bytes).length = 0xFF := by
              simp only [hbp_n, Bool.false_eq_true, ↓reduceIte] at hbot; exact hbot
            have hr_sm : ramWord n.ram (stackAddr (n.s + 1)) (stackAddr (n.s + 2)) + 1 = ret ∧
                StackMatches n.ram (n.s + 2) (cts ++ rest.flatMap Frame.bytes) ∧
                (n.s + 2).toNat + (cts ++ rest.flatMap Frame.bytes).length ≤ 0xFF := by
              apply ramWord_of_stackMatches_rts
              · simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using le_of_eq hlen_exact
              · simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using hsm
            have hlen_sub : (n.s + 2).toNat + (cts ++ rest.flatMap Frame.bytes).length = 0xFF := by
              simp only [List.nil_append, List.flatMap_cons, Frame.bytes, List.append_assoc,
                List.length_append, List.length_cons, List.length_nil] at hlen_exact
              have hn : n.s.toNat + 2 < 256 := by omega
              have h2 : (n.s + 2).toNat = n.s.toNat + 2 := by
                rw [UInt8.toNat_add, show (2 : UInt8).toNat = 2 from rfl, Nat.mod_eq_of_lt hn]
              simp only [List.length_append]
              omega
            have hrts_exec := exec_rts_s1_state s1 (by rw [hs1_ram, hsi.2.1])
            rw [hrts] at hs2_prg hexec_safe hapu_edge_of
            rw [hrts, hs0, hs1]
            dsimp only at hexec_safe; rw [hs0, hs1] at hexec_safe
            have h2pc : ((exec .RTS).run s1).2.pc = ret := by
              rw [hrts_exec.1, hs1_ram, hs1_s]; exact hr_sm.1
            have h2s : ((exec .RTS).run s1).2.s = n.s + 2 := by rw [hrts_exec.2.1, hs1_s]
            have h2ram : ((exec .RTS).run s1).2.ram = n.ram := by rw [hrts_exec.2.2.1, hs1_ram]
            have h2x : ((exec .RTS).run s1).2.x = n.x := by rw [hrts_exec.2.2.2, hs1_x]
            have h2sz : ((exec .RTS).run s1).2.ram.size = 0x800 := by rw [h2ram, hsi.2.1]
            have hwf2 : FramesWF ((exec .RTS).run s1).2 ((exec .RTS).run s1).2.pc ck cd cts rest := by
              refine ⟨by rw [h2pc]; exact hsh_r, hck_r, ?_⟩
              rw [h2pc, hnje_r]; exact htail_r
            have hsm2 : StackMatches ((exec .RTS).run s1).2.ram ((exec .RTS).run s1).2.s (cts ++ rest.flatMap Frame.bytes) := by
              rw [h2ram, h2s]; exact hr_sm.2.1
            have hlen2 : ((exec .RTS).run s1).2.s.toNat + (cts ++ rest.flatMap Frame.bytes).length ≤ 0xFF := by
              rw [h2s]; exact le_of_eq hlen_sub
            rcases hbnd with ⟨hfb, _⟩
            rcases hfb with ⟨hbud_cal, hbud_nn, hfb_rest, hbp_r, hloc_r⟩
            have hmatch_n := hapu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 1 2 [] (Frame.call ret ck cd cts :: rest)
              ⟨hsh, by decide, by rw [hnje]; exact htail⟩ hsm hlen
            have hapu2 : ApuDmaLocalInv ((exec .RTS).run s1).2 := by
              rcases hloc_r with hloc_f | hret69
              · apply hbp_none (by rw [h2pc]; exact hloc_f)
                intro k' d' ct' fs' hwf' hsm' hlen'
                refine framesWF_call8e69_transfer _ hwf2 hsm2 hlen2 hwf' hsm' hlen' ?_
                have hne69 : ret ≠ 0x8E69 := fun h => by rw [h] at hloc_f; cases hloc_f
                have hnr : ∀ ck' cd' cts', Frame.call 0x8E69 ck' cd' cts' ∉ rest := by
                  split at hmatch_n
                  · next heq => cases heq; exact absurd rfl hne69
                  · exact fun a b c hm => hmatch_n a b c (List.mem_cons_of_mem _ hm)
                exact call8e69_tail_of_not_head _ rest hnr
              · rw [hret69] at hmatch_n h2pc
                rcases hmatch_n with ⟨hnx0, _, _, hnr⟩
                have hloc69 : ∀ s : Nes, s.pc = 0x8E69 → s.x = 0x00 →
                    (∀ k' d' ct' fs', FramesWF s s.pc k' d' ct' fs' →
                      StackMatches s.ram s.s (ct' ++ fs'.flatMap Frame.bytes) →
                      s.s.toNat + (ct' ++ fs'.flatMap Frame.bytes).length ≤ 0xFF →
                      match fs' with
                      | Frame.call 0x8E69 _ _ _ :: rest' =>
                          s.x = 0x00 ∧ 0x8E6A ≤ s.pc ∧ s.pc ≤ 0x8E91 ∧ ∀ ck' cd' cts', Frame.call 0x8E69 ck' cd' cts' ∉ rest'
                      | _ => ∀ ck' cd' cts', Frame.call 0x8E69 ck' cd' cts' ∉ fs') →
                    ApuDmaLocalInv s := by
                  intro s hpc69 hsx hc
                  refine ⟨(fun h => by rw [hpc69] at h; cases h), (fun h => by rw [hpc69] at h; cases h),
                    (fun h => by rw [hpc69] at h; cases h),
                    (fun hm => by rw [hpc69] at hm; exact absurd hm (by decide)),
                    (fun hm => by rw [hpc69] at hm; exact absurd hm (by decide)),
                    (fun h => by rw [hpc69] at h; cases h), (fun h => by rw [hpc69] at h; cases h),
                    (fun h => by rw [hpc69] at h; cases h), (fun h => by rw [hpc69] at h; cases h),
                    (fun hm => by rw [hpc69] at hm; exact absurd hm (by decide)),
                    (fun h => by rw [hpc69] at h; cases h), (fun h => by rw [hpc69] at h; cases h),
                    (fun h => by rw [hpc69] at h; cases h),
                    (fun hor => hor.elim (fun h => by rw [hpc69] at h; cases h) (fun h => by rw [hpc69] at h; cases h)),
                    (fun _ => hsx), (fun ⟨hla, _⟩ => by rw [hpc69] at hla; exact absurd hla (by decide)), hc⟩
                refine hloc69 _ h2pc (h2x.trans hnx0) ?_
                intro k' d' ct' fs' hwf' hsm' hlen'
                refine framesWF_call8e69_transfer _ hwf2 hsm2 hlen2 hwf' hsm' hlen' ?_
                exact call8e69_tail_of_not_head _ rest hnr
            have hbd_r := budget_of_shape hsh_r hck_r hnje_r
            refine ⟨hs2_prg, h2sz, hexec_safe.1, hexec_safe.2, hapu2, ck, cd, cts, rest, hwf2, hsm2, hlen2, ?_, ?_, ?_⟩
            · refine ⟨hfb_rest, ?_⟩
              rw [h2pc, hnje_r]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨hbud_cal, hbud_nn, by have := hbd_r.2.2.1; have := hbud_cal; omega⟩
            · intro hni
              rw [InNmiNow, ← inNmi_call_iff htail_r hck_r] at hni
              rcases hnon hni with ⟨hnn_f, hpre_f⟩
              have hnn_c := noNmi_call_head_in hnn_f
              refine ⟨by rw [h2pc]; exact hnn_c.2.2.1, fun hpre2 => ?_⟩
              rw [h2pc] at hpre2
              have hp_n : isPre8046Pc n.pc = true := by
                cases hpn : isPre8046Pc n.pc
                · rw [hnn_c.2.2.2 hpn] at hpre2; cases hpre2
                · rfl
              have hp_f := hpre_f hp_n
              have hnq := (pre8046_nmiQuiet_step n hs_n hs hp_f.2 hp_n).1
              have hstep := (pre8046_nmiQuiet_step n hs_n hs hp_f.2 hp_n).2
              rw [hs0, hs1, hrts] at hstep
              exact ⟨hp_f.1.2, by rw [← hstep]; exact hnq⟩
            · rw [h2pc, hbp_r]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [h2s]; exact hlen_sub
      · by_cases hrti : staticMn n.pc = .RTI
        · -- RTI
          have hk2 : k = 2 := (hpop.2.2.2.1 hrti).2
          subst hk2
          have hd2 : d = 2 := (stackKind_extract hsh hk).2.2.2.1 hrti
          subst hd2
          have hct_nil : ct = [] := framesTailWF_d2_nil (by decide) htail
          subst hct_nil
          cases fs with
          | nil => exact False.elim htail
          | cons f rest =>
            cases f with
            | disp => exact False.elim htail
            | call => exact False.elim htail
            | nmi p ret pk pd pts =>
              rcases htail with ⟨_, _, hsh_r, hnje_r, hpk_r, _, _, htail_r⟩
              rcases hbnd with ⟨hfb, _⟩
              rcases hfb with ⟨rfl, rfl, hnn_r, hpre_r, hbp_r⟩
              have hbp_n : isBootPrefixPc n.pc = false := by
                cases hb : isBootPrefixPc n.pc
                · rfl
                · exact False.elim ((hbp.2.1 hb).2.2.2.2.2.2.2.2.2.1 hrti)
              have hlen_exact : n.s.toNat + ([] ++ [Frame.nmi p ret 0 pd pts].flatMap Frame.bytes).length = 0xFF := by
                simp only [hbp_n, Bool.false_eq_true, ↓reduceIte] at hbot; exact hbot
              have hr_sm := ramWord_of_stackMatches_rti
                (by simpa [List.flatMap_cons, Frame.bytes] using le_of_eq hlen_exact)
                (by simpa [List.flatMap_cons, Frame.bytes] using hsm)
              have hlen_sub : (n.s + 3).toNat + pts.length = 0xFF := by
                simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, Frame.bytes, List.append_nil,
                  List.length_append, List.length_cons, List.length_nil] at hlen_exact
                have hn : n.s.toNat + 3 < 256 := by omega
                have h3 : (n.s + 3).toNat = n.s.toNat + 3 := by
                  rw [UInt8.toNat_add, show (3 : UInt8).toNat = 3 from rfl, Nat.mod_eq_of_lt hn]
                omega
              have hrti_exec := exec_rti_s1_state s1 (by rw [hs1_ram, hsi.2.1])
              rw [hrti] at hs2_prg hexec_safe hapu_edge_of
              rw [hrti, hs0, hs1]
              dsimp only at hexec_safe; rw [hs0, hs1] at hexec_safe
              have h2pc : ((exec .RTI).run s1).2.pc = ret := by
                rw [hrti_exec.1, hs1_ram, hs1_s]; exact hr_sm.2.1
              have h2s : ((exec .RTI).run s1).2.s = n.s + 3 := by rw [hrti_exec.2.1, hs1_s]
              have h2ram : ((exec .RTI).run s1).2.ram = n.ram := by rw [hrti_exec.2.2, hs1_ram]
              have h2sz : ((exec .RTI).run s1).2.ram.size = 0x800 := by rw [h2ram, hsi.2.1]
              have hwf2 : FramesWF ((exec .RTI).run s1).2 ((exec .RTI).run s1).2.pc 0 pd pts [] :=
                ⟨by rw [h2pc]; exact hsh_r, by decide, by rw [h2pc, hnje_r]; exact htail_r⟩
              have hsm2 : StackMatches ((exec .RTI).run s1).2.ram ((exec .RTI).run s1).2.s (pts ++ [].flatMap Frame.bytes) := by
                rw [h2ram, h2s]; simpa using hr_sm.2.2.1
              have hlen2 : ((exec .RTI).run s1).2.s.toNat + (pts ++ [].flatMap Frame.bytes).length ≤ 0xFF := by
                rw [h2s]; simpa using le_of_eq hlen_sub
              have hloc_ret : isLocalAny ret = false := by
                cases hl : isLocalAny ret
                · rfl
                · exfalso
                  have hpre_t := (apuLocalStep_of_shape hsh_r (by decide)).1 hl |>.2.2 rfl
                  rw [hpre_t] at hpre_r; cases hpre_r
              have hapu2 := hbp_none (by rw [h2pc]; exact hloc_ret) (fun k' d' ct' fs' hwf' hsm' hlen' => by
                refine framesWF_call8e69_transfer _ hwf2 hsm2 hlen2 hwf' hsm' hlen' ?_
                intro a b c hm; cases hm)
              have hbd_r := budget_of_shape hsh_r (by decide) hnje_r
              refine ⟨hs2_prg, h2sz, hexec_safe.1, hexec_safe.2, hapu2, 0, pd, pts, [], hwf2, hsm2, hlen2, ?_, ?_, ?_⟩
              · refine ⟨trivial, ?_⟩
                rw [h2pc, hnje_r]; simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.length_nil]
                exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _, by have := hbd_r.2.2.1; omega⟩
              · intro _
                refine ⟨by rw [h2pc]; exact hnn_r, fun hp => by rw [h2pc, hpre_r] at hp; cases hp⟩
              · rw [h2pc, hbp_r]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [h2s]; simpa using hlen_sub
        · by_cases hph : staticMn n.pc = .PHA ∨ staticMn n.pc = .PHP
          · -- PHA / PHP
            have hsk_p := (stackKind_extract hsh hk).1 hph
            have hmd : staticMode n.pc = .imp := hsk_p.1
            have hkk_p : inJumpEngine (n.pc + 1) = false ∧ isBootPrefixPc n.pc = false ∧
                isBootPrefixPc (n.pc + 1) = false ∧ shapeAt (n.pc + 1) = some (k, d + 1) ∧ d < 4 := hsk_p.2
            have hmem_succ : ((exec (staticMn n.pc)).run s1).2.pc ∈ allShapeSuccs n.pc := by
              have hm := s2_pc_mem_liveIntraSuccs n hs_n hnje hjsr hrts hrti
              dsimp only at hm; rw [hs0, hs1] at hm
              exact hm.2 hm.1
            have h2pc : ((exec (staticMn n.pc)).run s1).2.pc = n.pc + 1 := by
              have hbr : BranchMn (staticMn n.pc) = false := by rcases hph with h | h <;> rw [h] <;> rfl
              rw [exec_pc_eq_of_other _ hst.2.2.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1 hbr (by rcases hph with h | h <;> rw [h] <;> decide)
                hjsr hrts hrti s1, hs1_pc, hmd]
              rfl
            have hlen_exact : n.s.toNat + (ct ++ fs.flatMap Frame.bytes).length = 0xFF := by
              simp only [hkk_p.2.1, Bool.false_eq_true, ↓reduceIte] at hbot; exact hbot
            let pushed := if staticMn n.pc = .PHA then n.a else n.p ||| Flag.B ||| Flag.U
            have hex_push : ((exec (staticMn n.pc)).run s1).2.s = n.s - 1 ∧
                ((exec (staticMn n.pc)).run s1).2.ram = n.ram.set! (stackAddr n.s &&& 0x7FF).toNat pushed := by
              rcases hph with h | h
              · rw [h, exec_pha_state']
                have hp_t : pushed = n.a := by simp [pushed, h]
                refine ⟨by rw [rawWrite_s]; exact congrArg (· - 1) hs1_s, ?_⟩
                rw [rawWrite_ram]; dsimp only
                rw [hs1_s, hs1_ram, hs1_a, hp_t]
                split
                · rfl
                · next hn => exact absurd (stackAddr_lt_2000 n.s) hn
              · rw [h, exec_php_state']
                have hp_t : pushed = n.p ||| Flag.B ||| Flag.U := by simp [pushed, h]
                refine ⟨by rw [rawWrite_s]; exact congrArg (· - 1) hs1_s, ?_⟩
                rw [rawWrite_ram]; dsimp only
                rw [hs1_s, hs1_ram, hs1_p, hp_t]
                split
                · rfl
                · next hn => exact absurd (stackAddr_lt_2000 n.s) hn
            have hpush1 := stackMatches_push1 n.ram n.s pushed (ct ++ fs.flatMap Frame.bytes) hsi.2.1 (by omega) hlen hsm
            dsimp only at hpush1
            have hlen_sub : (n.s - 1).toNat + (pushed :: (ct ++ fs.flatMap Frame.bytes)).length = 0xFF := by
              have hs1n : (n.s - 1).toNat = n.s.toNat - 1 := by
                rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by change 1 ≤ n.s.toNat; omega))]; rfl
              simp only [List.length_cons] at hlen_exact ⊢; omega
            have htail2 : FramesTailWF k (d + 1) (pushed :: ct) fs := by
              have hlen_ct : ct.length + 2 = d.toNat := framesTailWF_ct_len hk htail
              have hd4 : d.toNat < 4 := UInt8.lt_iff_toNat_lt.mp hkk_p.2.2.2.2
              have hlen_ct' : (pushed :: ct).length + 2 = (d + 1).toNat := by
                simp only [List.length_cons, UInt8.toNat_add, show (1 : UInt8).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega : d.toNat + 1 < 256)]
                omega
              have hd_le : d + 1 ≤ 4 := by
                refine UInt8.le_iff_toNat_le.mpr ?_
                change (d + 1).toNat ≤ 4
                rw [UInt8.toNat_add, show (1 : UInt8).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega : d.toNat + 1 < 256)]
                omega
              cases fs with
              | nil =>
                have hk0 : k = 0 := by cases hk0 : k <;> simp_all [FramesTailWF]
                subst hk0; exact ⟨hlen_ct', hd_le⟩
              | cons f rs =>
                cases f with
                | disp => exact False.elim htail
                | call ret ck cd cts =>
                  have hk1 : k = 1 := by
                    have := htail; cases hk1 : k == 1 <;> simp_all [FramesTailWF]
                  subst hk1
                  exact ⟨hlen_ct', hd_le, htail.2.2⟩
                | nmi p ret pk pd pts =>
                  have hk2 : k = 2 := by
                    have := htail; cases hk2 : k == 2 <;> simp_all [FramesTailWF]
                  subst hk2
                  exact ⟨hlen_ct', hd_le, htail.2.2⟩
            have hwf2 : FramesWF ((exec (staticMn n.pc)).run s1).2 ((exec (staticMn n.pc)).run s1).2.pc k (d + 1) (pushed :: ct) fs :=
              ⟨by rw [h2pc]; exact hkk_p.2.2.2.1, hk, by rw [h2pc, hkk_p.1]; exact htail2⟩
            have hsm2 : StackMatches ((exec (staticMn n.pc)).run s1).2.ram ((exec (staticMn n.pc)).run s1).2.s
                ((pushed :: ct) ++ fs.flatMap Frame.bytes) := by
              rw [hex_push.2, hex_push.1]; exact hpush1.1
            have hlen2 : ((exec (staticMn n.pc)).run s1).2.s.toNat + ((pushed :: ct) ++ fs.flatMap Frame.bytes).length ≤ 0xFF := by
              rw [hex_push.1]; exact le_of_eq hlen_sub
            have h2sz : ((exec (staticMn n.pc)).run s1).2.ram.size = 0x800 := by
              rw [exec_ramSize, hs1_ram, hsi.2.1]
            have hmatch_n := hapu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k d ct fs ⟨hsh, hk, by simp [hnje, htail]⟩ hsm hlen
            have hmatch2 := call8e69_match_step hloc.2.2.2.2.2.2.1 hrts hmem_succ (fun hmfx => by
              rw [exec_x_eq_of_other _ hst.2.2.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1 hmfx s1, hs1_x]) fs hmatch_n
            have hapu2 := hapu_edge_of hmem_succ hnot_js_succ hwf2 hsm2 hlen2 hmatch2
            have hbd_n := budget_of_shape hsh hk hnje
            have hbd_2 := budget_of_shape hkk_p.2.2.2.1 hk hkk_p.1
            have hmem_intra : n.pc + 1 ∈ liveIntraSuccs n.pc := by
              rw [← h2pc]
              have := s2_pc_mem_liveIntraSuccs n hs_n hnje hjsr hrts hrti
              dsimp only at this; rw [hs0, hs1] at this; exact this.1
            have hbud_succ := hbd_n.2.2.2.2.1 (n.pc + 1) hmem_intra hkk_p.1
            rcases hbnd with ⟨hfb, hb_rest⟩
            simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hb_rest
            rw [hs0, hs1]; dsimp only at hexec_safe; rw [hs0, hs1] at hexec_safe
            refine ⟨hs2_prg, h2sz, hexec_safe.1, hexec_safe.2, hapu2, k, d + 1, pushed :: ct, fs, hwf2, hsm2, hlen2, ?_, ?_, ?_⟩
            · refine ⟨hfb, ?_⟩
              rw [h2pc, hkk_p.1]; simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨Nat.le_trans hb_rest.1 hbud_succ.1, fun hni => ?_, ?_⟩
              · have hnn_n := (hnon hni).1
                have hnpc : isNoNmiPc n.pc = true := isNoNmiPc_of_noNmiFrames hnn_n
                exact Nat.le_trans (hb_rest.2.1 hni) (hbud_succ.2 hnpc)
              · exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hb_rest.1 hbud_succ.1) _) (by
                  have := hbd_2.2.2.1; omega)
            · intro hni
              rcases hnon hni with ⟨hnn_n, hpre_n⟩
              have hnpc : isNoNmiPc n.pc = true := isNoNmiPc_of_noNmiFrames hnn_n
              have hnn2 : isNoNmiPc (n.pc + 1) = true := (hnn.2 hnpc).2.2.2.1 _ hmem_intra
              have hnn_f2 : NoNmiFrames (n.pc + 1) fs := by
                cases fs with
                | nil => exact hnn2
                | cons f rs =>
                  cases f with
                  | disp => exact hnn_n
                  | nmi => exact hnn_n
                  | call ret ck cd cts =>
                    refine ⟨hnn2, hnn_n.2.1, hnn_n.2.2.1, fun hnp2 => ?_⟩
                    have hnp_n : isPre8046Pc n.pc = false := by
                      cases hpn : isPre8046Pc n.pc
                      · rfl
                      · exfalso
                        have hkne : k ≠ 0 := by intro h; subst h; exact False.elim htail
                        have ht := (hloc.2.2.2.1 hpn hkne).2 _ hmem_succ
                        rw [h2pc] at ht; rw [ht.1] at hnp2; cases hnp2
                    exact hnn_n.2.2.2 hnp_n
              refine ⟨by rw [h2pc]; exact hnn_f2, fun hp2 => ?_⟩
              rw [h2pc] at hp2
              have hp_n : isPre8046Pc n.pc = true := by
                cases hpn : isPre8046Pc n.pc
                · have hp_s := hpre.2.1 hnpc hpn _ hmem_succ
                  rw [h2pc] at hp_s; rw [hp_s] at hp2; cases hp2
                · rfl
              have hp_f := hpre_n hp_n
              have hnq := (pre8046_nmiQuiet_step n hs_n hs hp_f.2 hp_n).1
              have hstep := (pre8046_nmiQuiet_step n hs_n hs hp_f.2 hp_n).2
              rw [hs0, hs1] at hstep
              exact ⟨hp_f.1, by rw [← hstep]; exact hnq⟩
            · rw [h2pc, hkk_p.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hex_push.1]; exact hlen_sub
          · by_cases hpl : staticMn n.pc = .PLA ∨ staticMn n.pc = .PLP
            · -- PLA / PLP
              have hsk_p := (stackKind_extract hsh hk).2.1 hpl hnje
              have hmd : staticMode n.pc = .imp := hsk_p.1
              have hd2_gt : 2 < d := by
                rcases hpl with h | h
                · exact hpop.1 h hnje
                · exact (hpop.2.1 h).2
              have hkk_p : inJumpEngine (n.pc + 1) = false ∧ isBootPrefixPc n.pc = false ∧
                  isBootPrefixPc (n.pc + 1) = false ∧ shapeAt (n.pc + 1) = some (k, d - 1) := hsk_p.2
              have hlen_ct : ct.length + 2 = d.toNat := framesTailWF_ct_len hk htail
              cases hct : ct with
              | nil =>
                rw [hct] at hlen_ct
                simp only [List.length_nil] at hlen_ct
                have hd2_nat : 2 < d.toNat := UInt8.lt_iff_toNat_lt.mp hd2_gt
                omega
              | cons b ct' =>
                subst hct
                have hlen_exact : n.s.toNat + ((b :: ct') ++ fs.flatMap Frame.bytes).length = 0xFF := by
                  simp only [hkk_p.2.1, Bool.false_eq_true, ↓reduceIte] at hbot; exact hbot
                have hpop1 := stackMatches_pop1 hlen hsm
                have hlen_sub : (n.s + 1).toNat + (ct' ++ fs.flatMap Frame.bytes).length = 0xFF := by
                  simp only [List.cons_append, List.length_cons] at hlen_exact
                  have hn : n.s.toNat + 1 < 256 := by omega
                  have h1 : (n.s + 1).toNat = n.s.toNat + 1 := by
                    rw [UInt8.toNat_add, show (1 : UInt8).toNat = 1 from rfl, Nat.mod_eq_of_lt hn]
                  omega
                have h2pc : ((exec (staticMn n.pc)).run s1).2.pc = n.pc + 1 := by
                  have hbr : BranchMn (staticMn n.pc) = false := by rcases hpl with h | h <;> rw [h] <;> rfl
                  rw [exec_pc_eq_of_other _ hst.2.2.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1 hbr (by rcases hpl with h | h <;> rw [h] <;> decide)
                    hjsr hrts hrti s1, hs1_pc, hmd]; rfl
                have h2s : ((exec (staticMn n.pc)).run s1).2.s = n.s + 1 := by
                  rcases hpl with h | h <;> rw [h]
                  · rw [exec_pla_s, hs1_s]
                  · rw [exec_plp_s, hs1_s]
                have h2ram : ((exec (staticMn n.pc)).run s1).2.ram = n.ram := by
                  refine hs2_sz_other (by rcases hpl with h | h <;> simp [h, writesNonStackMemB])
                    hst.2.2.2.2.1 (by rcases hpl with h | h <;> simp [h])
                    (by rcases hpl with h | h <;> simp [h]) hjsr
                have h2sz : ((exec (staticMn n.pc)).run s1).2.ram.size = 0x800 := by
                  rw [h2ram, hsi.2.1]
                have htail2 : FramesTailWF k (d - 1) ct' fs := by
                  have h2 : 2 < d.toNat := UInt8.lt_iff_toNat_lt.mp hd2_gt
                  have h4 : d.toNat ≤ 4 := UInt8.le_iff_toNat_le.mp hst.2.2.1
                  have hd_sub : (d - 1).toNat = d.toNat - 1 := by
                    rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by change 1 ≤ d.toNat; omega))]
                    rfl
                  have hlen_ct' : ct'.length + 2 = (d - 1).toNat := by
                    simp only [List.length_cons] at hlen_ct; omega
                  have hd_le : d - 1 ≤ 4 := UInt8.le_iff_toNat_le.mpr (by change (d - 1).toNat ≤ 4; omega)
                  cases fs with
                  | nil =>
                    have hk0 : k = 0 := by cases hk0 : k <;> simp_all [FramesTailWF]
                    subst hk0; exact ⟨hlen_ct', hd_le⟩
                  | cons f rs =>
                    cases f with
                    | disp => exact False.elim htail
                    | call ret ck cd cts =>
                      have hk1 : k = 1 := by cases hk1 : k == 1 <;> simp_all [FramesTailWF]
                      subst hk1; exact ⟨hlen_ct', hd_le, htail.2.2⟩
                    | nmi p ret pk pd pts =>
                      have hk2 : k = 2 := by cases hk2 : k == 2 <;> simp_all [FramesTailWF]
                      subst hk2; exact ⟨hlen_ct', hd_le, htail.2.2⟩
                have hwf2 : FramesWF ((exec (staticMn n.pc)).run s1).2 ((exec (staticMn n.pc)).run s1).2.pc k (d - 1) ct' fs :=
                  ⟨by rw [h2pc]; exact hkk_p.2.2.2, hk, by rw [h2pc, hkk_p.1]; exact htail2⟩
                have hsm2 : StackMatches ((exec (staticMn n.pc)).run s1).2.ram ((exec (staticMn n.pc)).run s1).2.s (ct' ++ fs.flatMap Frame.bytes) := by
                  rw [h2ram, h2s]; exact hpop1.2.1
                have hlen2 : ((exec (staticMn n.pc)).run s1).2.s.toNat + (ct' ++ fs.flatMap Frame.bytes).length ≤ 0xFF := by
                  rw [h2s]; exact le_of_eq hlen_sub
                have hmem_succ : ((exec (staticMn n.pc)).run s1).2.pc ∈ allShapeSuccs n.pc := by
                  have hm := s2_pc_mem_liveIntraSuccs n hs_n hnje hjsr hrts hrti
                  dsimp only at hm; rw [hs0, hs1] at hm; exact hm.2 hm.1
                have hmatch_n := hapu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k d (b :: ct') fs ⟨hsh, hk, by simp [hnje, htail]⟩ hsm hlen
                have hmatch2 := call8e69_match_step hloc.2.2.2.2.2.2.1 hrts hmem_succ (fun hmfx => by
                  rw [exec_x_eq_of_other _ hst.2.2.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1 hmfx s1, hs1_x]) fs hmatch_n
                have hapu2 := hapu_edge_of hmem_succ hnot_js_succ hwf2 hsm2 hlen2 hmatch2
                have hbd_n := budget_of_shape hsh hk hnje
                have hbd_2 := budget_of_shape hkk_p.2.2.2 hk hkk_p.1
                have hmem_intra : n.pc + 1 ∈ liveIntraSuccs n.pc := by
                  rw [← h2pc]
                  have := s2_pc_mem_liveIntraSuccs n hs_n hnje hjsr hrts hrti
                  dsimp only at this; rw [hs0, hs1] at this; exact this.1
                have hbud_succ := hbd_n.2.2.2.2.1 (n.pc + 1) hmem_intra hkk_p.1
                rcases hbnd with ⟨hfb, hb_rest⟩
                simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hb_rest
                rw [hs0, hs1]; dsimp only at hexec_safe; rw [hs0, hs1] at hexec_safe
                refine ⟨hs2_prg, h2sz, hexec_safe.1, hexec_safe.2, hapu2, k, d - 1, ct', fs, hwf2, hsm2, hlen2, ?_, ?_, ?_⟩
                · refine ⟨hfb, ?_⟩
                  rw [h2pc, hkk_p.1]; simp only [Bool.false_eq_true, ↓reduceIte]
                  refine ⟨Nat.le_trans hb_rest.1 hbud_succ.1, fun hni => ?_, ?_⟩
                  · have hnn_n := (hnon hni).1
                    have hnpc : isNoNmiPc n.pc = true := isNoNmiPc_of_noNmiFrames hnn_n
                    exact Nat.le_trans (hb_rest.2.1 hni) (hbud_succ.2 hnpc)
                  · exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hb_rest.1 hbud_succ.1) _) (by
                      have := hbd_2.2.2.1; omega)
                · intro hni
                  rcases hnon hni with ⟨hnn_n, hpre_n⟩
                  have hnpc : isNoNmiPc n.pc = true := isNoNmiPc_of_noNmiFrames hnn_n
                  have hnn2 : isNoNmiPc (n.pc + 1) = true := (hnn.2 hnpc).2.2.2.1 _ hmem_intra
                  have hnn_f2 : NoNmiFrames (n.pc + 1) fs := by
                    cases fs with
                    | nil => exact hnn2
                    | cons f rs =>
                      cases f with
                      | disp => exact hnn_n
                      | nmi => exact hnn_n
                      | call ret ck cd cts =>
                        refine ⟨hnn2, hnn_n.2.1, hnn_n.2.2.1, fun hnp2 => ?_⟩
                        have hnp_n : isPre8046Pc n.pc = false := by
                          cases hpn : isPre8046Pc n.pc
                          · rfl
                          · exfalso
                            have hkne : k ≠ 0 := by intro h; subst h; exact False.elim htail
                            have ht := (hloc.2.2.2.1 hpn hkne).2 _ hmem_succ
                            rw [h2pc] at ht; rw [ht.1] at hnp2; cases hnp2
                        exact hnn_n.2.2.2 hnp_n
                  refine ⟨by rw [h2pc]; exact hnn_f2, fun hp2 => ?_⟩
                  rw [h2pc] at hp2
                  have hp_n : isPre8046Pc n.pc = true := by
                    cases hpn : isPre8046Pc n.pc
                    · have hp_s := hpre.2.1 hnpc hpn _ hmem_succ
                      rw [h2pc] at hp_s; rw [hp_s] at hp2; cases hp2
                    · rfl
                  have hp_f := hpre_n hp_n
                  have hnq := (pre8046_nmiQuiet_step n hs_n hs hp_f.2 hp_n).1
                  have hstep := (pre8046_nmiQuiet_step n hs_n hs hp_f.2 hp_n).2
                  rw [hs0, hs1] at hstep
                  exact ⟨hp_f.1, by rw [← hstep]; exact hnq⟩
                · rw [h2pc, hkk_p.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [h2s]; exact hlen_sub
            · by_cases htxs : staticMn n.pc = .TXS
              · -- TXS -> pc = 0x8009 -> 0x800A
                have h8009 : n.pc = 0x8009 := hpop.2.2.2.2 htxs
                have hmd : staticMode n.pc = .imp := by rw [h8009]; decide
                have hx_ff : n.x = 0xFF := hapu.2.1 h8009
                have hbp_t : isBootPrefixPc n.pc = true := by rw [h8009]; decide
                have hbp_s := hbp.2.1 hbp_t
                rcases hbp_s with ⟨rfl, rfl, _, _⟩
                have hct_nil : ct = [] := framesTailWF_d2_nil (by decide) htail
                subst hct_nil
                have hfs_nil : fs = [] := framesTailWF_k0_nil htail
                subst hfs_nil
                have hsucc_a := (hbp.2.1 hbp_t).2.2.2.2.2.2.2.2.2.2.2.1 h8009
                have h2pc : ((exec .TXS).run s1).2.pc = 0x800A := by
                  change s1.pc = 0x800A; rw [hs1_pc, hmd, h8009]; decide
                have h2s : ((exec .TXS).run s1).2.s = 0xFF := by
                  change s1.x = 0xFF; rw [hs1_x, hx_ff]
                have h2ram : ((exec .TXS).run s1).2.ram = n.ram := by
                  change s1.ram = n.ram; exact hs1_ram
                have h2sz : ((exec .TXS).run s1).2.ram.size = 0x800 := by rw [h2ram, hsi.2.1]
                have hsh_a : shapeAt 0x800A = some (0, 2) := by decide
                have hnje_a : inJumpEngine 0x800A = false := by decide
                have hwf2 : FramesWF ((exec (staticMn n.pc)).run s1).2 ((exec (staticMn n.pc)).run s1).2.pc 0 2 [] [] := by
                  rw [htxs]
                  exact ⟨by rw [h2pc]; exact hsh_a, by decide, by rw [h2pc, hnje_a]; exact ⟨rfl, by decide⟩⟩
                have hsm2 : StackMatches ((exec (staticMn n.pc)).run s1).2.ram ((exec (staticMn n.pc)).run s1).2.s ([] ++ [].flatMap Frame.bytes) := by
                  rw [htxs, h2s]; trivial
                have hlen2 : ((exec (staticMn n.pc)).run s1).2.s.toNat + ([] ++ [].flatMap Frame.bytes).length ≤ 0xFF := by
                  rw [htxs, h2s]; decide
                have hmem_succ : ((exec (staticMn n.pc)).run s1).2.pc ∈ allShapeSuccs n.pc := by
                  rw [htxs, h2pc]; dsimp [allShapeSuccs]; rw [htxs, hsucc_a.1]; simp
                have hapu2 := hapu_edge_of hmem_succ hnot_js_succ hwf2 hsm2 hlen2 (by
                  intro ck cd cts hm; cases hm)
                have hnn_n : isNoNmiPc n.pc = true := (hnon (by simp [InNmiNow, InNmi])).1
                have hnn_a : isNoNmiPc 0x800A = true := (hnn.2 hnn_n).2.2.2.1 0x800A (by rw [hsucc_a.1]; simp)
                have hbd_a := budget_of_shape hsh_a (by decide) hnje_a
                have hpre_n : isPre8046Pc n.pc = true := by rw [h8009]; decide
                have hnq := (pre8046_nmiQuiet_step n hs_n hs ((hnon (by simp [InNmiNow, InNmi])).2 hpre_n).2 hpre_n).1
                have hstep := (pre8046_nmiQuiet_step n hs_n hs ((hnon (by simp [InNmiNow, InNmi])).2 hpre_n).2 hpre_n).2
                rw [hs0, hs1] at hstep
                rw [htxs] at hstep hs2_prg hapu2 hwf2 hsm2 hlen2
                rw [hs0, hs1]; dsimp only at hexec_safe; rw [hs0, hs1, htxs] at hexec_safe
                rw [htxs]
                refine ⟨hs2_prg, h2sz, hexec_safe.1, hexec_safe.2, hapu2, 0, 2, [], [], hwf2, hsm2, hlen2, ?_, ?_, ?_⟩
                · refine ⟨trivial, ?_⟩
                  rw [h2pc, hnje_a]; simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.length_nil]
                  exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _, by decide⟩
                · intro _; refine ⟨by rw [h2pc]; exact hnn_a, fun _ => ⟨trivial, by rw [← hstep]; exact hnq⟩⟩
                · rw [h2pc, hsucc_a.2]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [h2s]; decide
              · -- All remaining official non-control/non-stack instructions
                have hm_pc := s2_pc_mem_liveIntraSuccs n hs_n hnje hjsr hrts hrti
                dsimp only at hm_pc; rw [hs0, hs1] at hm_pc
                have hmem_intra := hm_pc.1
                have hmem_succ := hm_pc.2 hmem_intra
                have hsh2 : shapeAt ((exec (staticMn n.pc)).run s1).2.pc = some (k, d) := by
                  have hshapeIs : ∀ pc a b, shapeIs pc a b = true → shapeAt pc = some (a, b) := by
                    intro pc a b hs_b; unfold shapeIs at hs_b
                    cases hsp : shapeAt pc with
                    | none => simp [hsp] at hs_b
                    | some p => rcases p with ⟨pa, pb⟩; simp only [hsp, beq_iff_eq, Option.some.injEq] at hs_b; exact congrArg some hs_b
                  dsimp [nodeShapeOk] at hns
                  have hne16 : (n.pc == 0x8E16) = false := beq_false_of_ne (fun h => by rw [h] at hnje; cases hnje)
                  simp only [hne16, Bool.false_eq_true, ↓reduceIte] at hns
                  cases hbf : branchFlag (staticMn n.pc) with
                  | some p =>
                    rcases p with ⟨bit, cond⟩
                    have hbr : BranchMn (staticMn n.pc) = true := by
                      cases hmn : staticMn n.pc <;> simp [hmn, branchFlag] at hbf <;> rfl
                    have hmd : staticMode n.pc = .rel :=
                      (stackKind_extract hsh hk).2.2.2.2.2.2.1 hbr
                    have hpc_eq := exec_branch_pc_full n hsi.1 hst.1 (by have := hst.2.1; rw [hmd] at this; exact this) hmd hbr
                    dsimp only at hpc_eq; rw [hs0, hs1] at hpc_eq
                    have hnotpr := isPruned_branch_false n hsi.2.2.2.2.1 hsh hk hbf
                    simp only [hbf, Bool.and_eq_true, Bool.or_eq_true] at hns
                    rw [hpc_eq]
                    cases hb : BranchCond (staticMn n.pc) n.p <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hnotpr ⊢
                    · rcases hns.1 with hpr | hsi_n
                      · rw [hmd] at hpr hnotpr; rw [hpr] at hnotpr; cases hnotpr
                      · rw [hmd, show modeLength .rel = 2 from rfl] at hsi_n; exact hshapeIs _ k d hsi_n
                    · rcases hns.2 with hpr | hsi_t
                      · rw [hmd] at hpr hnotpr; rw [hpr] at hnotpr; cases hnotpr
                      · rw [hmd, show modeLength .rel = 2 from rfl] at hsi_t; exact hshapeIs _ k d hsi_t
                  | none =>
                    have hnbr : BranchMn (staticMn n.pc) = false := by
                      cases hmn : staticMn n.pc <;> simp [hmn, branchFlag] at hbf <;> rfl
                    simp only [hbf] at hns
                    by_cases hjmp : staticMn n.pc = .JMP
                    · have hmd : staticMode n.pc = .abw :=
                        (stackKind_extract hsh hk).2.2.2.2.2.1 hjmp (fun h => by rw [h] at hnje; cases hnje)
                      have hta : s1.ta = romWordAt (n.pc + 1) := by
                        rw [← hs1, ← hs0, hmd]
                        exact postFetch_addr_abw_ta n hsi.1 hst.1 (by have := hst.2.1; rw [hmd] at this; exact this)
                      have h2pc : ((exec (staticMn n.pc)).run s1).2.pc = romWordAt (n.pc + 1) := by
                        rw [hjmp]; change s1.ta = _; exact hta
                      simp only [hjmp, Bool.and_eq_true] at hns
                      rw [h2pc]; exact hshapeIs _ k d hns.2
                    · have h2pc : ((exec (staticMn n.pc)).run s1).2.pc = n.pc + modeLength (staticMode n.pc) := by
                        rw [exec_pc_eq_of_other _ hst.2.2.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1 hnbr hjmp hjsr hrts hrti s1]
                        exact hs1_pc
                      rw [h2pc]
                      have hoff := hst.2.2.2.2.1
                      have hpha : staticMn n.pc ≠ .PHA := fun h => hph (Or.inl h)
                      have hphp : staticMn n.pc ≠ .PHP := fun h => hph (Or.inr h)
                      have hpla : staticMn n.pc ≠ .PLA := fun h => hpl (Or.inl h)
                      have hplp : staticMn n.pc ≠ .PLP := fun h => hpl (Or.inr h)
                      cases hmn : staticMn n.pc <;> simp only [hmn] at hns hjsr hjmp hnbr hpha hphp hpla hplp htxs hrts hrti hoff hst ⊢
                      all_goals first
                        | exact False.elim (hst.2.2.2.2.2.1 rfl)
                        | exact False.elim (hst.2.2.2.2.2.2.1 rfl)
                        | exact False.elim (hst.2.2.2.2.2.2.2.1 rfl)
                        | exact False.elim (hjsr trivial)
                        | exact False.elim (hjmp trivial)
                        | exact False.elim (hrts trivial)
                        | exact False.elim (hrti trivial)
                        | exact False.elim (hpha rfl)
                        | exact False.elim (hphp rfl)
                        | exact False.elim (hpla rfl)
                        | exact False.elim (hplp rfl)
                        | exact False.elim (htxs trivial)
                        | (dsimp [OfficialMn] at hoff; exact absurd hoff Bool.false_ne_true)
                        | (dsimp [BranchMn] at hnbr; exact absurd hnbr Bool.false_ne_true)
                        | exact hshapeIs _ k d hns
                have hnje2 : inJumpEngine ((exec (staticMn n.pc)).run s1).2.pc = false :=
                  (stackKind_extract hsh hk).2.2.2.2.2.2.2 hnje _ hmem_intra
                have hsm_s : StackMatches ((exec (staticMn n.pc)).run s1).2.ram ((exec (staticMn n.pc)).run s1).2.s
                    (ct ++ fs.flatMap Frame.bytes) ∧ ((exec (staticMn n.pc)).run s1).2.s = n.s ∧
                    ((exec (staticMn n.pc)).run s1).2.ram.size = 0x800 := by
                  by_cases hw : writesMemMn (staticMn n.pc) = true
                  · have hm_w := stackMatches_exec_writesMem n hs_n hs (ct ++ fs.flatMap Frame.bytes) hsm hlen hw
                    dsimp only at hm_w; rw [hs0, hs1] at hm_w
                    refine ⟨by rw [hm_w.2.1, ← hs1_s]; exact hm_w.1, hm_w.2.1, by rw [hm_w.2.2, hsi.2.1]⟩
                  · have hwf_f : writesMemMn (staticMn n.pc) = false := Bool.eq_false_iff.mpr hw
                    have hnw_f : writesNonStackMemB (staticMn n.pc) = false := by
                      rwa [writesMemMn_iff_writesNonStackMemB _ hst.2.2.2.2.1] at hwf_f
                    have hpha : staticMn n.pc ≠ .PHA := fun h => hph (Or.inl h)
                    have hphp : staticMn n.pc ≠ .PHP := fun h => hph (Or.inr h)
                    have hpla : staticMn n.pc ≠ .PLA := fun h => hpl (Or.inl h)
                    have hplp : staticMn n.pc ≠ .PLP := fun h => hpl (Or.inr h)
                    have h2ram := hs2_sz_other hnw_f hst.2.2.2.2.1 hpha hphp hjsr
                    have h2s : ((exec (staticMn n.pc)).run s1).2.s = n.s := by
                      rw [exec_s_eq_of_other _ hst.2.2.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1
                        hst.2.2.2.2.2.2.2.1 htxs hpha hphp hjsr hpla hplp hrts hrti s1, hs1_s]
                    exact ⟨by rw [h2ram, h2s]; exact hsm, h2s, by rw [h2ram, hsi.2.1]⟩
                have hwf2 : FramesWF ((exec (staticMn n.pc)).run s1).2 ((exec (staticMn n.pc)).run s1).2.pc k d ct fs :=
                  ⟨hsh2, hk, by rw [hnje2]; exact htail⟩
                have hlen2 : ((exec (staticMn n.pc)).run s1).2.s.toNat + (ct ++ fs.flatMap Frame.bytes).length ≤ 0xFF := by
                  rw [hsm_s.2.1]; exact hlen
                have hmatch_n := hapu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k d ct fs ⟨hsh, hk, by simp [hnje, htail]⟩ hsm hlen
                have hmatch2 := call8e69_match_step hloc.2.2.2.2.2.2.1 hrts hmem_succ (fun hmfx => by
                  rw [exec_x_eq_of_other _ hst.2.2.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1 hmfx s1, hs1_x]) fs hmatch_n
                have hapu2 := hapu_edge_of hmem_succ hnot_js_succ hwf2 hsm_s.1 hlen2 hmatch2
                have hbd_n := budget_of_shape hsh hk hnje
                have hbd_2 := budget_of_shape hsh2 hk hnje2
                have hbud_succ := hbd_n.2.2.2.2.1 _ hmem_intra hnje2
                rcases hbnd with ⟨hfb, hb_rest⟩
                simp only [hnje, Bool.false_eq_true, ↓reduceIte] at hb_rest
                rw [hs0, hs1]; dsimp only at hexec_safe; rw [hs0, hs1] at hexec_safe
                refine ⟨hs2_prg, hsm_s.2.2, hexec_safe.1, hexec_safe.2, hapu2, k, d, ct, fs, hwf2, hsm_s.1, hlen2, ?_, ?_, ?_⟩
                · refine ⟨hfb, ?_⟩
                  rw [hnje2]; simp only [Bool.false_eq_true, ↓reduceIte]
                  refine ⟨Nat.le_trans hb_rest.1 hbud_succ.1, fun hni => ?_, ?_⟩
                  · have hnn_n := (hnon hni).1
                    have hnpc : isNoNmiPc n.pc = true := isNoNmiPc_of_noNmiFrames hnn_n
                    exact Nat.le_trans (hb_rest.2.1 hni) (hbud_succ.2 hnpc)
                  · exact by have := hbd_2.2.2.1; have := hb_rest.1; have := hbud_succ.1; omega
                · intro hni
                  rcases hnon hni with ⟨hnn_n, hpre_n⟩
                  have hnpc : isNoNmiPc n.pc = true := isNoNmiPc_of_noNmiFrames hnn_n
                  have hnn2 : isNoNmiPc ((exec (staticMn n.pc)).run s1).2.pc = true :=
                    (hnn.2 hnpc).2.2.2.1 _ hmem_intra
                  have hnn_f2 : NoNmiFrames ((exec (staticMn n.pc)).run s1).2.pc fs := by
                    cases fs with
                    | nil => exact hnn2
                    | cons f rs =>
                      cases f with
                      | disp => exact hnn_n
                      | nmi => exact hnn_n
                      | call ret ck cd cts =>
                        refine ⟨hnn2, hnn_n.2.1, hnn_n.2.2.1, fun hnp2 => ?_⟩
                        have hnp_n : isPre8046Pc n.pc = false := by
                          cases hpn : isPre8046Pc n.pc
                          · rfl
                          · exfalso
                            have hkne : k ≠ 0 := by intro h; subst h; exact False.elim htail
                            have := (hloc.2.2.2.1 hpn hkne).2 _ hmem_succ
                            rw [this.1] at hnp2; cases hnp2
                        exact hnn_n.2.2.2 hnp_n
                  refine ⟨hnn_f2, fun hp2 => ?_⟩
                  have hp_n : isPre8046Pc n.pc = true := by
                    cases hpn : isPre8046Pc n.pc
                    · rw [hpre.2.1 hnpc hpn _ hmem_succ] at hp2; cases hp2
                    · rfl
                  have hp_f := hpre_n hp_n
                  have hnq := (pre8046_nmiQuiet_step n hs_n hs hp_f.2 hp_n).1
                  have hstep := (pre8046_nmiQuiet_step n hs_n hs hp_f.2 hp_n).2
                  rw [hs0, hs1] at hstep
                  exact ⟨hp_f.1, by rw [← hstep]; exact hnq⟩
                · cases hbpn : isBootPrefixPc n.pc with
                  | true =>
                    have hne8009 : n.pc ≠ 0x8009 := fun h => by
                      have : staticMn n.pc = .TXS := by rw [h]; decide
                      exact htxs this
                    have hbp2 := (hbp.2.1 hbpn).2.2.2.2.2.2.2.2.2.2.2.2 hne8009 _ hmem_intra
                    simp only [hbp2, ↓reduceIte]
                    simp only [hbpn, ↓reduceIte] at hbot
                    rw [hsm_s.2.1, hbot]
                  | false =>
                    have hbp2 := (hbp.2.2 hbpn).2 _ hmem_succ
                    simp only [hbp2, Bool.false_eq_true, ↓reduceIte]
                    simp only [hbpn, Bool.false_eq_true, ↓reduceIte] at hbot
                    rw [hsm_s.2.1, hbot]

private theorem interrupt_state (s2 : Nes) (hprg : s2.prg = smbPrg) (hsz : s2.ram.size = 0x800)
    (hsh : s2.nmiShould = true) :
    let n' := (interrupt.run s2).2
    n'.pc = 0x8082 ∧ n'.s = s2.s - 3 ∧ n'.ram.size = 0x800 ∧
    ramWord n'.ram (stackAddr (n'.s + 2)) (stackAddr (n'.s + 3)) = s2.pc := by
  unfold interrupt
  rw [run_get_bind]
  obtain ⟨m1, hm1⟩ : ∃ m1, (rd s2.pc).run s2 = m1 := ⟨_, rfl⟩
  have hm1_pc : m1.2.pc = s2.pc := by rw [← hm1]; change (busRead s2 s2.pc).1.pc = s2.pc; rw [busRead_pc]
  have hm1_s : m1.2.s = s2.s := by rw [← hm1]; change (busRead s2 s2.pc).1.s = s2.s; rw [busRead_s]
  have hm1_ram : m1.2.ram = s2.ram := by rw [← hm1]; change (busRead s2 s2.pc).1.ram = s2.ram; rw [busRead_ram]
  have hm1_prg : m1.2.prg = smbPrg := by rw [← hm1]; change (busRead s2 s2.pc).1.prg = smbPrg; rw [busRead_prg, hprg]
  have hm1_sh : m1.2.nmiShould = true := by rw [← hm1]; change (busRead s2 s2.pc).1.nmiShould = true; exact busRead_nmiShould_true s2 s2.pc hsh
  rw [StateT.run_bind, bindId, hm1]
  rw [run_get_bind, hm1_pc]
  obtain ⟨m2, hm2⟩ : ∃ m2, (rd s2.pc).run m1.2 = m2 := ⟨_, rfl⟩
  have hm2_pc : m2.2.pc = s2.pc := by rw [← hm2]; change (busRead m1.2 s2.pc).1.pc = s2.pc; rw [busRead_pc, hm1_pc]
  have hm2_s : m2.2.s = s2.s := by rw [← hm2]; change (busRead m1.2 s2.pc).1.s = s2.s; rw [busRead_s, hm1_s]
  have hm2_ram : m2.2.ram = s2.ram := by rw [← hm2]; change (busRead m1.2 s2.pc).1.ram = s2.ram; rw [busRead_ram, hm1_ram]
  have hm2_prg : m2.2.prg = smbPrg := by rw [← hm2]; change (busRead m1.2 s2.pc).1.prg = smbPrg; rw [busRead_prg, hm1_prg]
  have hm2_sh : m2.2.nmiShould = true := by rw [← hm2]; change (busRead m1.2 s2.pc).1.nmiShould = true; exact busRead_nmiShould_true m1.2 s2.pc hm1_sh
  rw [StateT.run_bind, bindId, hm2]
  rw [run_get_bind, hm2_pc, StateT.run_bind, bindId]
  obtain ⟨m3, hm3⟩ : ∃ m3, (push (s2.pc >>> 8).toUInt8).run m2.2 = m3 := ⟨_, rfl⟩
  have hm3_s : m3.2.s = s2.s - 1 := by rw [← hm3, push_run, rawWrite_s]; simp [hm2_s]
  have hm3_prg : m3.2.prg = smbPrg := by rw [← hm3, push_run, rawWrite_prg]; exact hm2_prg
  have hm3_ram : m3.2.ram = s2.ram.set! (stackAddr s2.s &&& 0x7FF).toNat (s2.pc >>> 8).toUInt8 := by
    rw [← hm3, push_ram', hm2_ram, hm2_s]
  have hm3_sz : m3.2.ram.size = 0x800 := by rw [hm3_ram, ByteArray.size_set!, hsz]
  have hm3_sh : m3.2.nmiShould = true := by
    rw [← hm3, push_run]
    exact rawWrite_nmiShould_true { m2.2 with s := m2.2.s - 1 } (stackAddr m2.2.s) (s2.pc >>> 8).toUInt8 hm2_sh
  rw [hm3, StateT.run_bind, bindId]
  obtain ⟨m4, hm4⟩ : ∃ m4, (push s2.pc.toUInt8).run m3.2 = m4 := ⟨_, rfl⟩
  have hm4_s : m4.2.s = s2.s - 2 := by
    rw [← hm4, push_run, rawWrite_s]; simp only [hm3_s]; exact ui8_sub_sub_one' s2.s
  have hm4_prg : m4.2.prg = smbPrg := by rw [← hm4, push_run, rawWrite_prg]; exact hm3_prg
  have hm4_ram : m4.2.ram = (s2.ram.set! (stackAddr s2.s &&& 0x7FF).toNat (s2.pc >>> 8).toUInt8).set!
      (stackAddr (s2.s - 1) &&& 0x7FF).toNat s2.pc.toUInt8 := by
    rw [← hm4, push_ram', hm3_ram, hm3_s]
  have hm4_sz : m4.2.ram.size = 0x800 := by rw [hm4_ram, ByteArray.size_set!, ByteArray.size_set!, hsz]
  have hm4_sh : m4.2.nmiShould = true := by
    rw [← hm4, push_run]
    exact rawWrite_nmiShould_true { m3.2 with s := m3.2.s - 1 } (stackAddr m3.2.s) s2.pc.toUInt8 hm3_sh
  rw [hm4, StateT.run_bind, bindId]
  rw [StateT.run_get]; dsimp only [pureId]; rw [hm4_sh]; simp only [↓reduceIte, UInt16.reduceAdd]
  rw [StateT.run_bind, bindId]
  dsimp only [modify, MonadStateOf.modifyGet]; rw [StateT.run_modifyGet]; dsimp only [pureId]
  rw [StateT.run_bind, bindId, StateT.run_get]; dsimp only [pureId]
  rw [StateT.run_bind, bindId]
  let m5 := { m4.2 with nmiShould := false }
  obtain ⟨m6, hm6⟩ : ∃ m6, (push (m5.p ||| Flag.U)).run m5 = m6 := ⟨_, rfl⟩
  have hm6_s : m6.2.s = s2.s - 3 := by
    rw [← hm6, push_run, rawWrite_s]; dsimp only [m5]; rw [hm4_s]; exact (by decide : ∀ sp : UInt8, sp - 2 - 1 = sp - 3) s2.s
  have hm6_prg : m6.2.prg = smbPrg := by rw [← hm6, push_run, rawWrite_prg]; exact hm4_prg
  have hm6_ram : m6.2.ram = m4.2.ram.set! (stackAddr (s2.s - 2) &&& 0x7FF).toNat (m5.p ||| Flag.U) := by
    rw [← hm6, push_ram']; simp [m5, hm4_s, hm4_ram]
  have hm6_sz : m6.2.ram.size = 0x800 := by rw [hm6_ram, ByteArray.size_set!, hm4_sz]
  rw [hm6, StateT.run_bind, bindId]
  rw [StateT.run_bind, bindId]
  rw [show (modP fun x => x ||| Flag.I).run m6.2 = ((), { m6.2 with p := m6.2.p ||| Flag.I }) from rfl]
  dsimp only
  rw [StateT.run_bind, bindId]; dsimp only [rd]
  rw [StateT.run_modifyGet]; dsimp only [pureId]
  have hlo_v : (busRead { m6.2 with p := m6.2.p ||| Flag.I } 0xFFFA).2 = romByteAt 0xFFFA := by
    rw [busRead_rom _ 0xFFFA (by decide)]
    change m6.2.prg.get! ((0xFFFA : UInt16) &&& 0x7FFF).toNat = romByteAt 0xFFFA
    rw [hm6_prg]
    exact smbPrg_get_eq_romByteAt' 0xFFFA (by decide)
  have h6s : (busRead { m6.2 with p := m6.2.p ||| Flag.I } 0xFFFA).1.s = s2.s - 3 := by rw [busRead_s, hm6_s]
  have h6ram : (busRead { m6.2 with p := m6.2.p ||| Flag.I } 0xFFFA).1.ram = m6.2.ram := by rw [busRead_ram]
  have h6prg : (busRead { m6.2 with p := m6.2.p ||| Flag.I } 0xFFFA).1.prg = smbPrg := by rw [busRead_prg, hm6_prg]
  rw [StateT.run_modifyGet]; dsimp only [pureId]
  have hhi_v : (busRead (busRead { m6.2 with p := m6.2.p ||| Flag.I } 0xFFFA).1 0xFFFB).2 = romByteAt 0xFFFB := by
    rw [busRead_rom _ 0xFFFB (by decide), h6prg]; exact smbPrg_get_eq_romByteAt' 0xFFFB (by decide)
  have h7s : (busRead (busRead { m6.2 with p := m6.2.p ||| Flag.I } 0xFFFA).1 0xFFFB).1.s = s2.s - 3 := by
    rw [busRead_s, h6s]
  have h7ram : (busRead (busRead { m6.2 with p := m6.2.p ||| Flag.I } 0xFFFA).1 0xFFFB).1.ram = m6.2.ram := by
    rw [busRead_ram, h6ram]
  rw [StateT.run_modifyGet]; dsimp only [pureId]
  have h8082 : (romByteAt 0xFFFA).toUInt16 ||| ((romByteAt 0xFFFB).toUInt16 <<< 8) = 0x8082 := by decide
  have ha_ne : ∀ sp : UInt8,
      (stackAddr sp &&& 0x7FF).toNat ≠ (stackAddr (sp - 1) &&& 0x7FF).toNat ∧
      (stackAddr sp &&& 0x7FF).toNat ≠ (stackAddr (sp - 2) &&& 0x7FF).toNat ∧
      (stackAddr (sp - 1) &&& 0x7FF).toNat ≠ (stackAddr (sp - 2) &&& 0x7FF).toNat := by
    decide
  have hne := ha_ne s2.s
  have h_lo_ram : m6.2.ram.get! (stackAddr (s2.s - 1) &&& 0x7FF).toNat = s2.pc.toUInt8 := by
    have hlt1 : (stackAddr (s2.s - 1) &&& 0x7FF).toNat < 0x800 :=
      (by decide : ∀ sp : UInt8, (stackAddr (sp - 1) &&& 0x7FF).toNat < 0x800) s2.s
    rw [hm6_ram, ba_get!_set!_ne (by rw [hm4_sz]; exact hlt1) hne.2.2.symm, hm4_ram,
      ba_get!_set!_eq (by rw [ByteArray.size_set!, hsz]; exact hlt1)]
  have h_hi_ram : m6.2.ram.get! (stackAddr s2.s &&& 0x7FF).toNat = (s2.pc >>> 8).toUInt8 := by
    have hlt0 : (stackAddr s2.s &&& 0x7FF).toNat < 0x800 :=
      (by decide : ∀ sp : UInt8, (stackAddr sp &&& 0x7FF).toNat < 0x800) s2.s
    rw [hm6_ram, ba_get!_set!_ne (by rw [hm4_sz]; exact hlt0) hne.2.1.symm, hm4_ram,
      ba_get!_set!_ne (by rw [ByteArray.size_set!, hsz]; exact hlt0) hne.1.symm,
      ba_get!_set!_eq (by rw [hsz]; exact hlt0)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (busRead _ 0xFFFA).2.toUInt16 ||| ((busRead _ 0xFFFB).2.toUInt16 <<< 8) = 0x8082
    rw [hlo_v, hhi_v, h8082]
  · change (busRead _ 0xFFFB).1.s = s2.s - 3; exact h7s
  · change (busRead _ 0xFFFB).1.ram.size = 0x800; rw [h7ram, hm6_sz]
  · change ramWord (busRead _ 0xFFFB).1.ram (stackAddr ((busRead _ 0xFFFB).1.s + 2)) (stackAddr ((busRead _ 0xFFFB).1.s + 3)) = s2.pc
    rw [h7ram, h7s, (by decide : ∀ sp : UInt8, sp - 3 + 2 = sp - 1) s2.s,
      (by decide : ∀ sp : UInt8, sp - 3 + 3 = sp) s2.s]
    unfold ramWord
    rw [h_lo_ram, h_hi_ram]
    exact u16_reconstruct s2.pc

private theorem s2_not_pre8046_of_nmiDelay (n : Nes) (h : StackClosureInv n) (hs : ReducedStepSide n)
    (hdel : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.nmiDelay = true) :
    let s2 := ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2
    isPre8046Pc s2.pc = false := by
  rcases hs.2.2.2 hdel with ⟨d0, hsh0⟩
  have hclo := s2_closure_inv n h hs
  have hs_n := h
  rcases h with ⟨hsi, _, _, k, d, ct, fs, hwf, hsm, hlen, hbnd, hnon, hbot⟩
  have hsh_n := hwf.1
  have hk_n := hwf.2.1
  have hst := nodeStaticOk_of_shape hsh_n hk_n
  have hloc := apuLocalStep_of_shape hsh_n hk_n
  have hpop := stackKindPop_of_mem hsh_n hk_n
  have hkk := stackKind_of_shape hsh_n hk_n
  obtain ⟨s0, hs0⟩ : ∃ s0, (fetch.run n).2 = s0 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr (staticMode n.pc)).run s0).2 = s1 := ⟨_, rfl⟩
  have hs1_ram : s1.ram = n.ram := by rw [← hs1, addr_run_ram, ← hs0, fetch_run_ram]
  have hs1_s : s1.s = n.s := by rw [← hs1, addr_run_s, ← hs0, fetch_run_s]
  have hs1_sz : s1.ram.size = 0x800 := by rw [hs1_ram, hsi.2.1]
  dsimp only at hdel hsh0 hclo ⊢
  rw [hs0, hs1] at hdel hsh0 hclo ⊢
  cases hpre2 : isPre8046Pc ((exec (staticMn n.pc)).run s1).2.pc
  · rfl
  · exfalso
    have h8045 : 0x8000 ≤ ((exec (staticMn n.pc)).run s1).2.pc ∧ ((exec (staticMn n.pc)).run s1).2.pc ≤ 0x8045 :=
      (apuLocalStep_of_shape hsh0 (by decide)).2.2.1 hpre2 rfl
    cases hpre_n : isPre8046Pc n.pc with
    | true =>
      have hnje := (pre8046_of_shape hwf.1 hwf.2.1).2.2 hpre_n |>.2.1
      by_cases hni : InNmiNow k fs
      · have hkne : k ≠ 0 := by
          intro hk0; subst hk0
          have htail0 := hwf.2.2
          simp only [hnje, Bool.false_eq_true, ↓reduceIte] at htail0
          rw [InNmiNow, framesTailWF_k0_nil htail0] at hni
          exact inNmi_k0_nil hni
        have hk1 : k = 1 := (hloc.2.2.2.1 hpre_n hkne).1
        have hnrts : staticMn n.pc ≠ .RTS := by
          intro hrts
          rcases hwf with ⟨_, _, htail⟩
          simp only [hnje, Bool.false_eq_true, ↓reduceIte] at htail
          subst hk1
          have hd2 : d = 2 := (stackKind_extract hsh_n hk_n).2.2.1 hrts
          subst hd2
          have hct_nil : ct = [] := by
            have hct_l := framesTailWF_ct_len (by decide : (1 : UInt8) ≤ 2) htail
            change ct.length + 2 = 2 at hct_l
            have : ct.length = 0 := by omega
            exact List.eq_nil_of_length_eq_zero this
          subst hct_nil
          cases fs with
          | nil => exact False.elim htail
          | cons f rs =>
            cases f with
            | disp => exact False.elim htail
            | nmi => exact False.elim htail
            | call ret ck cd cts =>
              rcases htail with ⟨_, _, hsh_r, _, hck_r, _, htail_r⟩
              have hr_eq : ((exec (staticMn n.pc)).run s1).2.pc = ret := by
                rw [hrts, (exec_rts_s1_state s1 hs1_sz).1, hs1_ram, hs1_s]
                exact (ramWord_of_stackMatches_rts (rest := cts ++ rs.flatMap Frame.bytes)
                  (by simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using hlen)
                  (by simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using hsm)).1
              rw [← hr_eq, hsh0] at hsh_r; injection hsh_r with h1; injection h1 with hck0 _
              subst hck0
              have hrs_nil : rs = [] := framesTailWF_k0_nil htail_r
              subst hrs_nil
              have hnot_in : ¬ InNmi 1 [Frame.call ret 0 cd cts] := by
                rw [inNmi_call_iff htail_r (by decide)]; exact inNmi_k0_nil
              exact hnot_in hni
        have hnrti : staticMn n.pc ≠ .RTI := fun h => by have := (hpop.2.2.2.1 h).2; rw [hk1] at this; cases this
        have hmem_s : ((exec (staticMn n.pc)).run s1).2.pc ∈ allShapeSuccs n.pc := by
          by_cases hjsr : staticMn n.pc = .JSR
          · have h802b := (pre8046_of_shape hwf.1 hwf.2.1).2.2 hpre_n |>.2.2.1 hjsr
            have hmd : staticMode n.pc = .abw := by rw [h802b.1]; decide
            have hta : s1.ta = 0x90CC := by
              rw [← hs1, ← hs0, hmd]
              exact (postFetch_addr_abw_ta n hsi.1 hst.1 (by rw [h802b.1]; decide)).trans h802b.2.1
            have h2pc : ((exec (staticMn n.pc)).run s1).2.pc = 0x90CC := by
              rw [hjsr, (exec_jsr_state' s1).1, hta]
            rw [h2pc]
            dsimp [allShapeSuccs]; rw [hjsr, h802b.2.1]
            rw [show (Mn.JSR == Mn.JSR) = true from rfl, show ((0x90CC : UInt16) != 0x8E04) = true from rfl]
            simp
          · have hm := s2_pc_mem_liveIntraSuccs n hs_n hnje hjsr hnrts hnrti
            dsimp only at hm; rw [hs0, hs1] at hm; exact hm.2 hm.1
        rcases (hloc.2.2.2.1 hpre_n hkne).2 _ hmem_s with ⟨_, vk, vd, hsh_v, hvk_ne⟩
        rw [hsh0] at hsh_v; injection hsh_v with hv; injection hv with hvk0
        exact hvk_ne hvk0.symm
      · have hnq := (hnon hni).2 hpre_n |>.2
        have hstep := pre8046_nmiQuiet_step n hs_n hs hnq hpre_n
        have hdel_f := hstep.1.2.2.2
        rw [hstep.2, hs0, hs1] at hdel_f
        rw [hdel_f] at hdel; cases hdel
    | false =>
      by_cases hje : inJumpEngine n.pc = true
      · rcases hclo with ⟨_, _, _, _, _, k2, d2, ct2, fs2, hwf2, _⟩
        have hk2_1 : k2 = 1 := by
          rcases hwf with ⟨_, _, hjb⟩
          simp only [hje, ↓reduceIte] at hjb
          rcases hjb with ⟨rfl, rfl, site, len, idx, rem, rest, rfl, hsite, hidx, ht, hp⟩
          by_cases h8e16 : n.pc = 0x8E16
          · have hdt := dispatchTarget_of_mem hsite hidx
            have hta : s1.ta = siteTarget site idx := by
              have h17 : romWordAt 0x8E17 = 6 := by decide
              have hram67 : n.ram.get! 6 = (siteTarget site idx).toUInt8 ∧
                  n.ram.get! 7 = (siteTarget site idx >>> 8).toUInt8 := by
                rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
                  ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, h6, h7⟩
                all_goals try (rw [h8e16] at h0; cases (by revert h0; decide : False))
                exact ⟨h6, h7⟩
              have hta_ind := addr_ind_ta_ram (fetch.run n).2 (by rw [fetch_run_prg, hsi.1])
                (by rw [fetch_run_pc, h8e16]; decide) (by rw [fetch_run_pc, h8e16]; decide)
                (by rw [fetch_run_pc, h8e16]; change romWordAt 0x8E17 < 0x2000; rw [h17]; decide)
                (by rw [fetch_run_pc, h8e16]; change romWordAt 0x8E17 + 1 < 0x2000; rw [h17]; decide)
                (by rw [fetch_run_pc, h8e16]; change (romWordAt 0x8E17 &&& 0xFF == 0xFF) = false; rw [h17]; decide)
              rw [← hs1, show staticMode n.pc = .ind from by rw [h8e16]; decide, ← hs0]
              rw [hta_ind, fetch_run_pc, h8e16, fetch_run_ram, show (0x8E16 : UInt16) + 1 = 0x8E17 from rfl, h17]
              unfold ramWord
              simp only [show (6 : UInt16) + 1 = 7 from rfl,
                show (6 &&& (2047 : UInt16)).toNat = 6 from by decide,
                show (7 &&& (2047 : UInt16)).toNat = 7 from by decide,
                hram67.1, hram67.2]
              exact u16_reconstruct (siteTarget site idx)
            have h2pc : ((exec (staticMn n.pc)).run s1).2.pc = siteTarget site idx := by
              rw [show staticMn n.pc = .JMP from by rw [h8e16]; decide]; exact hta
            rw [h2pc, hdt.2.2.2.2.2.2.1] at hpre2; cases hpre2
          · have hbp_n : isBootPrefixPc n.pc = false := by
              cases hb : isBootPrefixPc n.pc
              · rfl
              · have := (bootPrefix_of_shape hsh_n hk_n).2.1 hb; rw [hje] at this; cases this.2.2.1
            have hjstep := jumpEngine_next_step n hs_n site len idx rem rest hsite hidx ht hp h8e16 hsm
              (by simp only [hbp_n, Bool.false_eq_true, ↓reduceIte] at hbot; exact hbot)
            dsimp only at hjstep; rw [hs0, hs1] at hjstep
            rcases hjstep with ⟨_, d', rem', hwf2, _⟩
            have h2sh := hwf2.1
            rw [hsh0] at h2sh; cases h2sh
        cases hk2_1
        have hsh2 := hwf2.1; rw [hsh0] at hsh2; cases hsh2
      · have hnje : inJumpEngine n.pc = false := Bool.eq_false_iff.mpr hje
        by_cases hrts : staticMn n.pc = .RTS
        · have hk1 : k = 1 := (hpop.2.2.1 hrts).2
          have hd2 : d = 2 := (stackKind_extract hwf.1 hwf.2.1).2.2.1 hrts
          rcases hwf with ⟨_, _, htail⟩; simp only [hnje, Bool.false_eq_true, ↓reduceIte] at htail
          subst hk1 hd2
          have hct_nil : ct = [] := by
            have hct_l := framesTailWF_ct_len (by decide : (1 : UInt8) ≤ 2) htail
            change ct.length + 2 = 2 at hct_l
            have : ct.length = 0 := by omega
            exact List.eq_nil_of_length_eq_zero this
          subst hct_nil
          cases fs with
          | nil => exact False.elim htail
          | cons f rs =>
            cases f with
            | disp => exact False.elim htail
            | nmi => exact False.elim htail
            | call ret ck cd cts =>
              rcases htail with ⟨_, _, hsh_r, _, _, _, htail_r⟩
              have hr_eq : ((exec (staticMn n.pc)).run s1).2.pc = ret := by
                rw [hrts, (exec_rts_s1_state s1 hs1_sz).1, hs1_ram, hs1_s]
                exact (ramWord_of_stackMatches_rts (rest := cts ++ rs.flatMap Frame.bytes)
                  (by simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using hlen)
                  (by simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using hsm)).1
              rw [← hr_eq, hsh0] at hsh_r; injection hsh_r with h1; injection h1 with hck0 _
              subst hck0
              have hrs_nil : rs = [] := framesTailWF_k0_nil htail_r
              subst hrs_nil
              have hnot_in : ¬ InNmi 1 [Frame.call ret 0 cd cts] := by
                rw [inNmi_call_iff htail_r (by decide)]; exact inNmi_k0_nil
              have hpre_r := (hnon hnot_in).1.2.2.2 hpre_n
              rw [← hr_eq, hpre2] at hpre_r; cases hpre_r
        · by_cases hrti : staticMn n.pc = .RTI
          · have hk2 : k = 2 := (hpop.2.2.2.1 hrti).2
            have hd2 : d = 2 := (stackKind_extract hsh_n hk_n).2.2.2.1 hrti
            rcases hwf with ⟨_, _, htail⟩; simp only [hnje, Bool.false_eq_true, ↓reduceIte] at htail
            subst hk2 hd2
            have hct_nil : ct = [] := by
              have hct_l := framesTailWF_ct_len (by decide : (2 : UInt8) ≤ 2) htail
              change ct.length + 2 = 2 at hct_l
              have : ct.length = 0 := by omega
              exact List.eq_nil_of_length_eq_zero this
            subst hct_nil
            cases fs with
            | nil => exact False.elim htail
            | cons f rs =>
              cases f with
              | disp => exact False.elim htail
              | call => exact False.elim htail
              | nmi p ret pk pd pts =>
                rcases hbnd with ⟨hfb, _⟩
                have hr_eq : ((exec (staticMn n.pc)).run s1).2.pc = ret := by
                  rw [hrti, (exec_rti_s1_state s1 hs1_sz).1, hs1_ram, hs1_s]
                  exact (ramWord_of_stackMatches_rti (rest := pts ++ rs.flatMap Frame.bytes)
                    (by simpa [List.flatMap_cons, Frame.bytes, hfb.2.1] using hlen)
                    (by simpa [List.flatMap_cons, Frame.bytes, hfb.2.1] using hsm)).2.1
                have hpre_r := hfb.2.2.2.1
                rw [← hr_eq, hpre2] at hpre_r; cases hpre_r
          · have hmem_s : ((exec (staticMn n.pc)).run s1).2.pc ∈ allShapeSuccs n.pc := by
              by_cases hjsr : staticMn n.pc = .JSR
              · have hmd : staticMode n.pc = .abw :=
                  ((stackKind_extract hsh_n hk_n).2.2.2.2.1 hjsr).1
                have hta : s1.ta = romWordAt (n.pc + 1) := by
                  rw [← hs1, ← hs0, hmd]
                  exact postFetch_addr_abw_ta n hsi.1 hst.1 (by have := hst.2.1; rw [hmd] at this; exact this)
                have h2pc : ((exec (staticMn n.pc)).run s1).2.pc = romWordAt (n.pc + 1) := by
                  rw [hjsr, (exec_jsr_state' s1).1, hta]
                by_cases h8e04 : romWordAt (n.pc + 1) = 0x8E04
                · rw [h2pc, h8e04] at hpre2; cases (by revert hpre2; decide : False)
                · rw [h2pc]; dsimp [allShapeSuccs]
                  rw [hjsr, show (Mn.JSR == Mn.JSR) = true from rfl]
                  simp [bne, beq_false_of_ne h8e04]
              · have hm := s2_pc_mem_liveIntraSuccs n hs_n hnje hjsr hrts hrti
                dsimp only at hm; rw [hs0, hs1] at hm; exact hm.2 hm.1
            exact hloc.2.2.2.2.1 hpre_n _ hmem_s h8045

theorem stackClosureInv_cpuTick (n : Nes) (h : StackClosureInv n) (hs : ReducedStepSide n) :
    StackClosureInv (cpuTick.run n).2 := by
  have hsp := stackClosureInv_sp_ge_dc n h
  have hsi := h.1
  have hfz : n.frozen = false := hsi.2.2.1
  have hside := stackStepSide_of_stackClosureInv n h hs
  have hstk := stackInv_cpuTick n hsi hside
  have hclo := s2_closure_inv n h hs
  obtain ⟨s0, hs0⟩ : ∃ s0, (fetch.run n).2 = s0 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, ((addr (staticMode n.pc)).run s0).2 = s1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, ((exec (staticMn n.pc)).run s1).2 = s2 := ⟨_, rfl⟩
  rcases h.2.2.2 with ⟨k, d, ct, fs, hwf, _⟩
  have hst := nodeStaticOk_of_shape hwf.1 hwf.2.1
  have hopc : (fetch.run n).1 = romByteAt n.pc := fetch_eq_romByteAt n hst.1 hsi.1
  have hmn : opTable[(fetch.run n).1.toNat]!.1 = staticMn n.pc := by rw [hopc]; rfl
  have hmd : opTable[(fetch.run n).1.toNat]!.2 = staticMode n.pc := by rw [hopc]; rfl
  by_cases hdel : s2.nmiDelay = true
  · have hdel' : (((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2).nmiDelay = true := by
      rw [hs0, hs1, hs2]; exact hdel
    have htick_eq : (cpuTick.run n).2 = (interrupt.run s2).2 := by
      unfold cpuTick
      rw [run_get_bind]
      simp only [hfz, Bool.false_eq_true, ↓reduceIte]
      rw [StateT.run_bind, bindId, hmn, hmd, StateT.run_bind, bindId, StateT.run_bind, bindId]
      rw [run_get_bind, hs0, hs1, hs2]
      simp only [hdel, ↓reduceIte]
    rcases hs.2.2.2 hdel' with ⟨d0, hsh0⟩
    rw [hs0, hs1, hs2] at hsh0
    have hnotpre := s2_not_pre8046_of_nmiDelay n h hs hdel'
    dsimp only at hnotpre; rw [hs0, hs1, hs2] at hnotpre
    dsimp only at hclo
    rw [hs0, hs1, hs2] at hclo
    rcases hclo with ⟨hs2_prg, hs2_sz, hs2_fz, hs2_dma, hs2_apu, k2, d2, ct2, fs2, hwf2, hsm2, hlen2, _, _, hbot2⟩
    have hkd2 : k2 = 0 ∧ d2 = d0 ∧ fs2 = [] := by
      rcases hwf2 with ⟨hsh2, _, hbody2⟩
      rw [hsh0] at hsh2; injection hsh2 with h1; injection h1 with hk_eq hd_eq
      rw [← hk_eq, k0_implies_inJumpEngine_false hsh0] at hbody2
      simp only [Bool.false_eq_true, ↓reduceIte] at hbody2
      exact ⟨hk_eq.symm, hd_eq.symm, framesTailWF_k0_nil hbody2⟩
    rcases hkd2 with ⟨hk2_0, hd2_0, rfl⟩
    have hst0 := nodeStaticOk_of_shape hsh0 (by decide)
    have hnn0 := (noNmi_of_shape hsh0 (by decide)).1 rfl
    have hbd0 := budget_of_shape hsh0 (by decide) (k0_implies_inJumpEngine_false hsh0)
    have hd0_le : d0 ≤ 4 := hbd0.1 rfl |>.2
    have hbp0 : isBootPrefixPc s2.pc = false := by
      cases hb : isBootPrefixPc s2.pc
      · rfl
      · rw [(apuLocalStep_of_shape hsh0 (by decide)).2.1 hb] at hnotpre; cases hnotpre
    have hloc0 : isLocalAny s2.pc = false := by
      cases hl : isLocalAny s2.pc
      · rfl
      · rw [(apuLocalStep_of_shape hsh0 (by decide)).1 hl |>.2.2 rfl] at hnotpre; cases hnotpre
    have hlen_ct2 : s2.s.toNat + ct2.length = 0xFF := by
      simp only [hbp0, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.append_nil] at hbot2; exact hbot2
    have hct2_len : ct2.length + 2 = d0.toNat := framesTailWF_ct_len (by decide : (0 : UInt8) ≤ 2) (by
      rcases hwf2 with ⟨_, _, hbody2⟩; rw [hk2_0, hd2_0, k0_implies_inJumpEngine_false hsh0] at hbody2; exact hbody2)
    have hsp2 := s2_sp_ge_da n h
    dsimp only at hsp2; rw [hs0, hs1, hs2] at hsp2
    have hsh_nmi : s2.nmiShould = true := by
      rw [← hs2, ← hs1, ← hs0]
      exact nmiDelayInv_to_s2 n hsi.2.2.2.1 (staticMode n.pc) (staticMn n.pc) hdel'
    have his := interrupt_safe_step s2 ⟨hs2_fz, hs2_dma⟩ hst0.1 hsh_nmi
    have hist := interrupt_state s2 hs2_prg hs2_sz hsh_nmi
    dsimp only at hist
    rw [htick_eq] at hstk ⊢
    have hstk_copy := hstk
    rcases hstk_copy with ⟨_, _, _, _, _, k', d', ct', fs', hwf', hsm', hlen'⟩
    have h8082_sh : shapeAt 0x8082 = some (2, 2) := by decide
    have hkd' : k' = 2 ∧ d' = 2 := by
      rcases hwf' with ⟨hsh', _⟩
      rw [hist.1, h8082_sh] at hsh'; injection hsh' with h1; injection h1 with ha hb; exact ⟨ha.symm, hb.symm⟩
    rcases hkd' with ⟨rfl, rfl⟩
    have hnje' : inJumpEngine (interrupt.run s2).2.pc = false := by rw [hist.1]; decide
    have htail' : FramesTailWF 2 2 ct' fs' := by
      rcases hwf' with ⟨_, _, hb'⟩; rw [hnje'] at hb'; exact hb'
    have hct'_nil : ct' = [] := by
      have hct'_l := framesTailWF_ct_len (by decide : (2 : UInt8) ≤ 2) htail'
      change ct'.length + 2 = 2 at hct'_l
      have : ct'.length = 0 := by omega
      exact List.eq_nil_of_length_eq_zero this
    subst hct'_nil
    cases fs' with
    | nil => exact False.elim htail'
    | cons f' rest' =>
      cases f' with
      | disp => exact False.elim htail'
      | call => exact False.elim htail'
      | nmi p' ret' pk' pd' pts' =>
        rcases htail' with ⟨_, _, hsh_r', hnje_r', hpk_r', hfl_r', _, htail_r'⟩
        have hret_eq : ret' = s2.pc := by
          have hr_rti := ramWord_of_stackMatches_rti (rest := pts' ++ rest'.flatMap Frame.bytes)
            (by simpa [List.flatMap_cons, Frame.bytes] using hlen')
            (by simpa [List.flatMap_cons, Frame.bytes] using hsm')
          rw [hist.2.2.2] at hr_rti
          exact hr_rti.2.1.symm
        subst hret_eq
        rw [hsh0] at hsh_r'; injection hsh_r' with h1; injection h1 with hpk0 hpd0
        have hpk_e : pk' = 0 := hpk0.symm
        subst hpk_e
        rw [← hpd0] at htail_r' hwf' hsm' hlen'
        have hrest_nil : rest' = [] := framesTailWF_k0_nil htail_r'
        subst hrest_nil
        have hpts_len : pts'.length + 2 = d0.toNat := framesTailWF_ct_len (by decide : (0 : UInt8) ≤ 2) htail_r'
        have hs'_nat : (interrupt.run s2).2.s.toNat = s2.s.toNat - 3 := by
          rw [hist.2.1, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by change 3 ≤ s2.s.toNat; omega))]; rfl
        have hlen_tot : (interrupt.run s2).2.s.toNat + ([] ++ [Frame.nmi p' s2.pc 0 d0 pts'].flatMap Frame.bytes).length = 0xFF := by
          simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, Frame.bytes, List.append_nil,
            List.length_append, List.length_cons, List.length_nil]
          omega
        have hloc_8082 : isLocalAny (interrupt.run s2).2.pc = false := by rw [hist.1]; decide
        have hapu' : ApuDmaLocalInv (interrupt.run s2).2 := by
          refine apuLocal_of_isLocalAny_false hloc_8082 fun k'' d'' ct'' fs'' hwf'' hsm'' hlen'' => ?_
          refine framesWF_call8e69_transfer _ hwf' hsm' hlen' hwf'' hsm'' hlen'' ?_
          intro a b c hm
          rcases List.mem_cons.mp hm with hh | hr
          · cases hh
          · cases hr
        have hbud_8082 : callerBudget 0x8082 = 7 := by
          have hc := budgetCert_true; dsimp [budgetCert] at hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1.2
        refine ⟨hstk, his.2, hapu', 2, 2, [], [Frame.nmi p' s2.pc 0 d0 pts'], hwf', hsm', hlen', ?_, ?_, ?_⟩
        · refine ⟨⟨rfl, rfl, hnn0, hnotpre, hbp0⟩, ?_⟩
          rw [hist.1, show inJumpEngine 0x8082 = false from by decide, hbud_8082]
          simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, Frame.bytes,
            List.append_nil, List.length_append, List.length_cons, List.length_nil]
          have hd0_n : d0.toNat ≤ 4 := UInt8.le_iff_toNat_le.mp hd0_le
          refine ⟨by omega, fun hni => False.elim (hni (Or.inl rfl)),
            by rw [show ((2 : UInt8).toNat - 2) = 0 from rfl]; omega⟩
        · intro hni; exact False.elim (hni (Or.inl rfl))
        · rw [hist.1, show isBootPrefixPc 0x8082 = false from by decide]
          simp only [Bool.false_eq_true, ↓reduceIte]; exact hlen_tot
  · have hnd : (((do let _ ← fetch; addr (staticMode n.pc); exec (staticMn n.pc)).run n).2).nmiDelay = false := by
      rw [StateT.run_bind, bindId, StateT.run_bind, bindId, hs0, hs1, hs2]
      exact Bool.eq_false_iff.mpr hdel
    have hcore := congrArg Prod.snd (cpuTick_run_core n (staticMn n.pc) (staticMode n.pc) hfz hmn hmd hnd)
    rw [hs0, hs1, hs2] at hcore
    dsimp only at hclo
    rw [hs0, hs1, hs2] at hclo
    rw [hcore]
    exact ⟨by rw [← hcore]; exact hstk, hclo.2.2.2.1, hclo.2.2.2.2.1, hclo.2.2.2.2.2⟩

/-! ## Part D: Global Watched-Byte Preservation & `RouteOnePlayer` Bridge -/

theorem stackClosureInv_pad1 (n : Nes) (pad : UInt8) (h : StackClosureInv n) :
    StackClosureInv { n with pad1 := pad } := by
  rcases h with ⟨⟨hp, hsz, hfz, hnd, hfl, k, d, ct, fs, hwf, hsm, hlen⟩, hdma, hapu,
    k', d', ct', fs', hwf', hsm', hlen', hbf, hnn, hsp⟩
  exact ⟨⟨hp, hsz, hfz, hnd, hfl, k, d, ct, fs, hwf, hsm, hlen⟩, hdma, hapu,
    k', d', ct', fs', hwf', hsm', hlen', hbf, hnn, hsp⟩

private theorem watchedEq_of_eq' {r1 r2 : ByteArray} (h1 : r1.size = 2048) (heq : r2 = r1) :
    WatchedEq r1 r2 := by
  subst heq; exact ⟨h1, h1, rfl, rfl, rfl, rfl⟩

private theorem watchedEq_trans' {r1 r2 r3 : ByteArray} (h12 : WatchedEq r1 r2) (h23 : WatchedEq r2 r3) :
    WatchedEq r1 r3 :=
  ⟨h12.1, h23.2.1,
   h23.2.2.1.trans h12.2.2.1,
   h23.2.2.2.1.trans h12.2.2.2.1,
   h23.2.2.2.2.1.trans h12.2.2.2.2.1,
   h23.2.2.2.2.2.trans h12.2.2.2.2.2⟩

private theorem watchedAddr_false_ne_indices' (a : UInt16) (ha : a < 0x2000) (hf : watchedAddr a = false) :
    (a &&& 0x7FF).toNat < 2048 ∧
    (a &&& 0x7FF).toNat ≠ 0x75C ∧ (a &&& 0x7FF).toNat ≠ 0x75F ∧
    (a &&& 0x7FF).toNat ≠ 0x760 ∧ (a &&& 0x7FF).toNat ≠ 0x77A := by
  have hlt : (a &&& 0x7FF).toNat < 2048 := by
    rw [UInt16.toNat_and]
    change (a.toNat &&& (2 ^ 11 - 1)) < 2048
    rw [Nat.and_two_pow_sub_one_eq_mod _ 11]
    exact Nat.mod_lt _ (by omega)
  have hdec : decide (a < 8192) = true := decide_eq_true ha
  simp only [watchedAddr, hdec, Bool.true_and, Bool.or_eq_false_iff] at hf
  refine ⟨hlt, ?_, ?_, ?_, ?_⟩
  · intro heq; have : (a &&& 2047 == 1884) = true := beq_iff_eq.mpr (UInt16.toNat.inj heq); rw [this] at hf; simp at hf
  · intro heq; have : (a &&& 2047 == 1887) = true := beq_iff_eq.mpr (UInt16.toNat.inj heq); rw [this] at hf; simp at hf
  · intro heq; have : (a &&& 2047 == 1888) = true := beq_iff_eq.mpr (UInt16.toNat.inj heq); rw [this] at hf; simp at hf
  · intro heq; have : (a &&& 2047 == 1914) = true := beq_iff_eq.mpr (UInt16.toNat.inj heq); rw [this] at hf; simp at hf

private theorem set!_watchedEq' (ram : ByteArray) (hsz : ram.size = 2048) (a : UInt16)
    (v : UInt8) (ha : a < 0x2000) (hf : watchedAddr a = false) :
    WatchedEq ram (ram.set! (a &&& 0x7FF).toNat v) := by
  obtain ⟨_, h0, h1, h2, h3⟩ := watchedAddr_false_ne_indices' a ha hf
  have hsz' : (ram.set! (a &&& 0x7FF).toNat v).size = 2048 := by rw [ByteArray.size_set!, hsz]
  have g! : ∀ j : Nat, j < 2048 → (a &&& 0x7FF).toNat ≠ j →
      (ram.set! (a &&& 0x7FF).toNat v).get! j = ram.get! j := fun j hj hne => by
    have hj_sz : j < ram.size := by rw [hsz]; exact hj
    have hj' : j < (ram.set! (a &&& 0x7FF).toNat v).size := by rw [hsz']; exact hj
    change (ram.set! (a &&& 0x7FF).toNat v).data[j]! = ram.data[j]!
    rw [getElem!_pos (ram.set! (a &&& 0x7FF).toNat v).data j hj',
        getElem!_pos ram.data j hj_sz]
    exact ByteArray.getElem_set!_ne ram (a &&& 0x7FF).toNat j v hne hj_sz
  exact ⟨hsz, hsz', g! 0x75C (by omega) h0, g! 0x75F (by omega) h1,
    g! 0x760 (by omega) h2, g! 0x77A (by omega) h3⟩

private theorem rawWrite_watchedEq' (s : Nes) (hsz : s.ram.size = 2048) (a : UInt16) (v : UInt8)
    (hf : watchedAddr a = false) : WatchedEq s.ram (rawWrite s a v).ram := by
  rw [rawWrite_ram]
  split
  · exact set!_watchedEq' s.ram hsz a v ‹_› hf
  · exact watchedEq_of_eq' hsz rfl

private theorem stackSlot_lt_512' (sp : UInt8) : ((256 : UInt16) ||| sp.toUInt16).toNat < 512 := by
  have h256 : (256 : UInt16) = (1 : UInt8).toUInt16 <<< 8 := rfl
  have hcomm : ((256 : UInt16) ||| sp.toUInt16) = (sp.toUInt16 ||| ((1 : UInt8).toUInt16 <<< 8)) := by
    apply UInt16.eq_of_toBitVec_eq
    rw [h256, UInt16.toBitVec_or, UInt16.toBitVec_or, BitVec.or_comm]
  rw [hcomm, u16_lo_hi_toNat']
  have h1 : (1 : UInt8).toNat = 1 := rfl
  rw [h1]
  have := sp.toNat_lt
  omega

private theorem watchedAddr_lt_1884_false' (a : UInt16) (hlt : a.toNat < 1884) :
    watchedAddr a = false := by
  have hand_le : (a &&& 2047).toNat ≤ a.toNat := by
    rw [UInt16.toNat_and]; exact Nat.and_le_left
  have hne : ∀ k : UInt16, 1884 ≤ k.toNat → (a &&& 2047 == k) = false := fun k hk => by
    apply beq_false_of_ne; intro heq
    have h1 := congrArg UInt16.toNat heq; omega
  simp only [watchedAddr, Bool.and_eq_false_iff, Bool.or_eq_false_iff]
  refine Or.inr ⟨⟨⟨hne 1884 (by decide), hne 1887 (by decide)⟩, hne 1888 (by decide)⟩, hne 1914 (by decide)⟩

private def InvW' {α} (m : M α) : Prop :=
  ∀ s : Nes, s.ram.size = 2048 → WatchedEq s.ram (m.run s).2.ram
private theorem invW_of_ram_eq' {α} {m : M α} (h : ∀ s : Nes, (m.run s).2.ram = s.ram) : InvW' m :=
  fun s hsz => watchedEq_of_eq' hsz (h s)
private theorem invW_get' : InvW' (get : M Nes) := invW_of_ram_eq' (fun _ => rfl)
private theorem invW_bind' {α β} {m1 : M α} {m2 : α → M β} (h1 : InvW' m1) (h2 : ∀ a, InvW' (m2 a)) :
    InvW' (m1 >>= m2) := fun s hsz => by
  rw [StateT.run_bind]
  have w1 := h1 s hsz
  have w2 := h2 (m1.run s).1 (m1.run s).2 w1.2.1
  exact watchedEq_trans' w1 w2
private theorem invW_rd' (a : UInt16) : InvW' (rd a) := invW_of_ram_eq' (fun s => rd_run_ram s a)
private theorem invW_modP' (f : UInt8 → UInt8) : InvW' (modP f) := invW_of_ram_eq' (fun _ => rfl)
private theorem invW_fault' (msg : String) : InvW' (fault msg) := invW_of_ram_eq' (fun _ => rfl)
private theorem invW_push' (v : UInt8) : InvW' (push v) := fun s hsz => by
  have hpush : ((push v).run s).2.ram = (rawWrite { s with s := s.s - 1 } (256 ||| s.s.toUInt16) v).ram := rfl
  rw [hpush]
  exact rawWrite_watchedEq' { s with s := s.s - 1 } hsz _ v
    (watchedAddr_lt_1884_false' _ (by have := stackSlot_lt_512' s.s; omega))
private theorem invW_interrupt' : InvW' interrupt := by
  dsimp [interrupt]
  refine invW_bind' invW_get' fun _ => invW_bind' (invW_rd' _) fun _ => invW_bind' invW_get' fun _ => ?_
  refine invW_bind' (invW_rd' _) fun _ => invW_bind' invW_get' fun _ => invW_bind' (invW_push' _) fun _ => ?_
  refine invW_bind' (invW_push' _) fun _ => invW_bind' invW_get' fun _ => ?_
  split
  · refine invW_bind' (invW_of_ram_eq' (fun _ => rfl)) fun _ => invW_bind' invW_get' fun _ => ?_
    refine invW_bind' (invW_push' _) fun _ => invW_bind' (invW_modP' _) fun _ => invW_bind' (invW_rd' _) fun _ => ?_
    exact invW_bind' (invW_rd' _) fun _ => invW_of_ram_eq' (fun _ => rfl)
  · refine invW_bind' (invW_fault' _) fun _ => invW_bind' (invW_of_ram_eq' (fun _ => rfl)) fun _ => invW_bind' invW_get' fun _ => ?_
    refine invW_bind' (invW_push' _) fun _ => invW_bind' (invW_modP' _) fun _ => invW_bind' (invW_rd' _) fun _ => ?_
    exact invW_bind' (invW_rd' _) fun _ => invW_of_ram_eq' (fun _ => rfl)
private theorem invW_jsr' : InvW' (exec .JSR) := by
  dsimp [exec]
  refine invW_bind' invW_get' fun _ => invW_bind' invW_get' fun _ => invW_bind' (invW_rd' _) fun _ => ?_
  refine invW_bind' invW_get' fun _ => invW_bind' (invW_push' _) fun _ => invW_bind' (invW_push' _) fun _ => ?_
  exact invW_of_ram_eq' (fun _ => rfl)
private theorem invW_brk' : InvW' (exec .BRK) := by
  dsimp [exec]
  refine invW_bind' invW_get' fun _ => invW_bind' (invW_of_ram_eq' (fun _ => rfl)) fun _ => invW_bind' invW_get' fun _ => ?_
  refine invW_bind' (invW_push' _) fun _ => invW_bind' (invW_push' _) fun _ => invW_bind' invW_get' fun _ => ?_
  refine invW_bind' (invW_of_ram_eq' (fun _ => rfl)) fun _ => invW_bind' invW_get' fun _ => ?_
  refine invW_bind' (invW_push' _) fun _ => invW_bind' (invW_modP' _) fun _ => invW_bind' (invW_rd' _) fun _ => ?_
  exact invW_bind' (invW_rd' _) fun _ => invW_of_ram_eq' (fun _ => rfl)
private theorem rmw_watchedEq' (s : Nes) (hsz : s.ram.size = 2048) (f : UInt8 → Bool → UInt8 × Option Bool)
    (hf : watchedAddr s.ta = false) : WatchedEq s.ram ((rmw f).run s).2.ram := by
  rw [Bounds.rmw_ram_eq f s hsz]
  split
  · exact set!_watchedEq' s.ram hsz s.ta _ ‹_› hf
  · exact watchedEq_of_eq' hsz rfl
private theorem exec_watchedEq_of_safe' (mn : Mn) (hoff : OfficialMn mn = true)
    (hs : Nes) (hsz : hs.ram.size = 2048)
    (hwr : writesMemMn mn = true → watchedAddr hs.ta = false) :
    WatchedEq hs.ram ((exec mn).run hs).2.ram := by
  cases mn with
  | STA | STX | STY =>
      dsimp only [exec, getTa]
      simp only [StateT.run_bind, StateT.run_get, pureId, bindId]
      exact rawWrite_watchedEq' hs hsz _ _ (hwr rfl)
  | ASL | LSR | ROL | ROR | INC | DEC =>
      dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
      exact rmw_watchedEq' hs hsz _ (hwr rfl)
  | PHA =>
      have hpha : ((exec .PHA).run hs).2.ram = ((push hs.a).run hs).2.ram := by
        dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
        rw [StateT.run_bind, StateT.run_get, pureId, bindId]
      rw [hpha]; exact invW_push' hs.a hs hsz
  | PHP =>
      have hphp : ((exec .PHP).run hs).2.ram = ((push (hs.p ||| Flag.B ||| Flag.U)).run hs).2.ram := by
        dsimp only [exec]; rw [StateT.run_bind, StateT.run_get, pureId, bindId]; dsimp only
        rw [StateT.run_bind, StateT.run_get, pureId, bindId]
      rw [hphp]; exact invW_push' _ hs hsz
  | JSR => exact invW_jsr' hs hsz
  | BRK => exact invW_brk' hs hsz
  | JAM => exact watchedEq_of_eq' hsz rfl
  | SLO | RLA | SRE | RRA | SAX | LAX | DCP | ISC | ANC | ALR | ARR | ANE | SBX | USB | SHY | SHX | TAS | SHA | LXA | LAS =>
      simp [OfficialMn] at hoff
  | LDA | LDX | LDY | ADC | SBC | AND | ORA | EOR | CMP | CPX | CPY | BIT
  | AAL | LAR | RAL | RAR | INX | INY | DEX | DEY | TAX | TAY | TXA | TYA | TSX | TXS
  | CLC | SEC | CLI | SEI | CLD | SED | CLV | NOP
  | BCC | BCS | BEQ | BNE | BMI | BPL | BVC | BVS | JMP | RTS | RTI | PLA | PLP =>
      exact watchedEq_of_eq' hsz (exec_ram_eq_of_other _ hoff (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs)

private theorem ramRouteKey_of_watchedEq' {r1 r2 : ByteArray} (h : WatchedEq r1 r2) :
    ramRouteKey r2 = ramRouteKey r1 := by
  have gr : ∀ a : Nat, a < 2048 → r2.get! a = r1.get! a → Smb.r8 r2 a = Smb.r8 r1 a := by
    intro a ha hget
    have ha1 : a < r1.size := by rw [h.1]; exact ha
    have ha2 : a < r2.size := by rw [h.2.1]; exact ha
    simp only [Smb.r8, ha1, ha2, ↓reduceDIte]
    have e1 : r1[a] = r1.get! a := (getElem!_pos r1.data a ha1).symm
    have e2 : r2[a] = r2.get! a := (getElem!_pos r2.data a ha2).symm
    rw [e1, e2, hget]
  dsimp [ramRouteKey, Smb.worldNumber, Smb.levelNumber, Smb.areaNumber]
  rw [gr 1887 (by omega) h.2.2.2.1, gr 1884 (by omega) h.2.2.1, gr 1888 (by omega) h.2.2.2.2.1]

private theorem numPlayers_of_watchedEq' {r1 r2 : ByteArray} (h : WatchedEq r1 r2) :
    numPlayers r2 = numPlayers r1 := by
  have ha1 : 1914 < r1.size := by rw [h.1]; omega
  have ha2 : 1914 < r2.size := by rw [h.2.1]; omega
  simp only [numPlayers, Smb.r8, ha1, ha2, ↓reduceDIte]
  have e1 : r1[1914] = r1.get! 1914 := (getElem!_pos r1.data 1914 ha1).symm
  have e2 : r2[1914] = r2.get! 1914 := (getElem!_pos r2.data 1914 ha2).symm
  rw [e1, e2]; exact congrArg UInt8.toNat h.2.2.2.2.2

theorem stackClosureInv_watched_step (n : Nes) (h : StackClosureInv n) (hs : ReducedStepSide n)
    (hsafe : n.pc ∉ routeStoreSites ∨
      (writesMemMn (staticMn n.pc) = true →
        watchedAddr (((addr (staticMode n.pc)).run (fetch.run n).2).2.ta) = false)) :
    StackClosureInv (cpuTick.run n).2 ∧
    (cpuTick.run n).2.ram.size = 0x800 ∧
    machineRouteKey (cpuTick.run n).2 = machineRouteKey n ∧
    numPlayers (cpuTick.run n).2.ram = numPlayers n.ram ∧
    (IsOnePlayer (cpuTick.run n).2 ↔ IsOnePlayer n) := by
  have hnext := stackClosureInv_cpuTick n h hs
  rcases hsafe with hnot | hwr
  · have hw := cpuTick_watched_preserved_of_not_routeStoreSite n h.1 hnot
    have h1p := cpuTick_isOnePlayer_iff_of_not_routeStoreSite n h.1 hnot
    exact ⟨hnext, hw.1, hw.2.1, hw.2.2, h1p⟩
  · have hsi := h.1
    have hfz : n.frozen = false := hsi.2.2.1
    have hsz : n.ram.size = 2048 := hsi.2.1
    have hprg : n.prg = smbPrg := hsi.1
    have hpc : n.pc ≥ 0x8000 := stackInv_pc_rom n hsi
    have hopc : (fetch.run n).1 = romByteAt n.pc := fetch_eq_romByteAt n hpc hprg
    have hmn : (opTable[(fetch.run n).1.toNat]!).1 = staticMn n.pc := by rw [hopc]; rfl
    have hmd : (opTable[(fetch.run n).1.toNat]!).2 = staticMode n.pc := by rw [hopc]; rfl
    have hoff : OfficialMn (staticMn n.pc) = true := by rw [← hmn]; exact stackInv_official n hsi
    let s0 := (fetch.run n).2
    let s1 := ((addr (staticMode n.pc)).run s0).2
    let s2 := ((exec (staticMn n.pc)).run s1).2
    have hs1_ram : s1.ram = n.ram := (addr_run_ram _ _).trans (fetch_run_ram n)
    have hs1_sz : s1.ram.size = 2048 := by rw [hs1_ram, hsz]
    have hexec_weq : WatchedEq n.ram s2.ram := by
      simpa [hs1_ram] using exec_watchedEq_of_safe' (staticMn n.pc) hoff s1 hs1_sz hwr
    have htick_weq : WatchedEq n.ram (cpuTick.run n).2.ram := by
      by_cases hdel : s2.nmiDelay = true
      · have htick_eq : (cpuTick.run n).2 = (interrupt.run s2).2 := by
          unfold cpuTick
          rw [run_get_bind]
          simp only [hfz, Bool.false_eq_true, ↓reduceIte]
          rw [StateT.run_bind, bindId, hmn, hmd, StateT.run_bind, bindId, StateT.run_bind, bindId]
          rw [run_get_bind]
          have hs2_del : (((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.nmiDelay) = true := hdel
          simp only [hs2_del, ↓reduceIte]
          rfl
        rw [htick_eq]
        exact watchedEq_trans' hexec_weq (invW_interrupt' s2 hexec_weq.2.1)
      · have hnd : (((do let _ ← fetch; addr (staticMode n.pc); exec (staticMn n.pc)).run n).2).nmiDelay = false := by
          simpa [StateT.run_bind, bindId] using Bool.eq_false_iff.mpr hdel
        have hcore := congrArg Prod.snd (cpuTick_run_core n (staticMn n.pc) (staticMode n.pc) hfz hmn hmd hnd)
        change (cpuTick.run n).2 = s2 at hcore
        rw [hcore]
        exact hexec_weq
    have hnp := numPlayers_of_watchedEq' htick_weq
    exact ⟨hnext, htick_weq.2.1, ramRouteKey_of_watchedEq' htick_weq, hnp, by simp only [IsOnePlayer, hnp]⟩

theorem onePlayerFrameCase_of_routeQuietInv (n : Nes) (pad : UInt8)
    (P : Nes → Prop)
    (h0 : P { n with pad1 := pad })
    (hpres : ∀ s, P s → P (cpuTick.run s).2)
    (hclosure : ∀ s, P s → StackClosureInv s)
    (hside : ∀ s, P s → ReducedStepSide s)
    (hsafe : ∀ s, P s →
      s.pc ∉ routeStoreSites ∨
      (writesMemMn (staticMn s.pc) = true →
        watchedAddr (((addr (staticMode s.pc)).run (fetch.run s).2).2.ta) = false)) :
    OnePlayerFrameCase n pad :=
  Or.inl ⟨P, h0, hpres, fun s hs =>
    (stackClosureInv_watched_step s (hclosure s hs) (hside s hs) (hsafe s hs)).2.2.1⟩

end NesMario.Proofs

#print axioms NesMario.Proofs.stackClosureCert_true
#print axioms NesMario.Proofs.stackClosureInv_boot
#print axioms NesMario.Proofs.stackClosureInv_sp_ge_dc
#print axioms NesMario.Proofs.stackStepSide_of_stackClosureInv
#print axioms NesMario.Proofs.stackClosureInv_cpuTick
#print axioms NesMario.Proofs.stackClosureInv_watched_step
#print axioms NesMario.Proofs.onePlayerFrameCase_of_routeQuietInv



