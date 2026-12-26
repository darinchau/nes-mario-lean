import NesMario.Proofs.FrameHaltsBound

/-!
# Global Residual Shrinkage V3 (`GlobalResidualV3`)

Strictly shrinks `GlobalResidualShrink.GlobalResidualV2` (**8 fields → 7 fields**, completely
deleting `eightAgree` and folding 4 additional families into the boot-true invariant
`GlobalSafeInvV3`), and connects pure per-tick `GlobalResidualV3` straight to the unconditional
`≤ 29,782`-tick (`< 200,000`) frame termination theorem from `FrameHaltsBound`:

| Field | `GlobalResidual` (V1, 10) | `GlobalResidualV2` (V2, 8) | `GlobalResidualV3` (V3, 7) | Folded into `GlobalSafeInvV3` |
|---|---|---|---|---|
| `tenDispatch` → `sevenDispatch` | 10 sites | 10 sites | **7 sites** | `$92C8` (len 8), `$BDBD` (len 9), `$D2E5` (len 5) |
| `eightAgree` | 8 sites | 8 sites | **DELETED (0)** | All 8 `eightModeDispatchSites` + `$8215→$8E04..$8E16` `JumpEngine` bijection |
| `absXWeak` → `absXObjOfsOnly` | 20 sites | `DigitsMathLoopSafe` + 3 + 15 | **15 `objOfs` sites** | `$84FA`, `$8F80`, `$B8A2`, `DigitsMathLoopSafeV3` (`$8F87`, `$8F91`; fixes `$8F7A` exit!) |
| `iywWeak` | 9 sites | 9 sites | 9 sites | — |
| `iyrRomLoaded` | 39 sites | 39 sites | 39 sites | — |
| `rootNmi` | hardware timing | hardware timing | hardware timing | — |
| `step071F` + `stepModeState` + `stepFlagpole` → `stepMemGuardsV3` | 3 fields incl. `$92B7`, `$92BF`, `$DE70`, `sp_ge_13` | `$92B7`, `$92BF`, `$DE70`, 51 mode + aliasing | **0 of `{$92B7,$92BF,$DE70}`**; 51 mode + aliasing | `$92B7` (`LDY #$08`), `$92BF` (`$92C8` call-closure disjointness), `$DE70` (`$DE61..$DE70` loop `X ≤ 4`) |
| `stepPtrHi` → `stepPtrHiV2` | blanket `∉ 68` | `PtrHiDirectSafeV2` + aliasing | `PtrHiDirectSafeV2` + aliasing | — |

Note on `$9743` (`AreaStyle`, len 3): `halts_and_residual_v3_check.py` confirms `$9CA3` is the sole
direct writer of `$0733` (`< 3`), but folding `$0733 < 3` without adding an `$0733` indexed-write
exclusion to `stepMemGuardsV3` is unsound; hence `$9743` stays in `checkedDispatchSitesV3`.

Note on `DigitsMathLoopSafe` and `{$92B7, $92BF, $DE70}`:
- `GlobalResidualV2.stepMemGuards` literally excludes `n.pc ≠ 0x92B7 ∧ n.pc ≠ 0x92BF ∧ n.pc ≠ 0xDE70`,
  and `PointerAndIndexInv.DigitsMathLoopSafe` over-constrains `$8F7A` (`X ≤ 5` fails on the loop-exit
  iteration when `DEX` wraps `0 → 0xFF` with `N = 1`).
- `GlobalSafeInvV3` fixes `$8F7A` via `DigitsMathLoopSafeV3` (`X ≤ 5 ∨ N = 1`) and handles `$92B7`,
  `$92BF`, and `$DE70` directly, so **`smb_runFrames_globalSafeInvV3_of_residualV3`** reaches
  `GameState.next` exactness, `frameBoundary smbRom`, `StackClosureInv`, and `GlobalSafeInvV3` with
  **zero** fuel hypothesis, **zero** termination hypothesis, and **zero** `hnot68`/`hne3`/`h8f7a`.
- For strict API compatibility with `HeadlineExact17671.TraceHaltsReadyV2`,
  `haltsReadyV2_of_residualV3` and `traceHaltsReadyV2_of_residualV3` additionally take only the
  syntactic V2 exclusions (`hne3`, `h8f7a`) and still require **zero** fuel or termination bound.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 1200000
set_option Elab.async false

namespace NesMario.Proofs

open NesMario NesMario.Static NesMario.Bounds NesMario.Bounds.HeadlineExact17671

/-! ## Section 1: Static ROM, `shapeTable`, & Call-Closure Certificates -/

/-- The 7 remaining `checkedDispatchSites` after folding `$92C8`, `$BDBD`, and `$D2E5` into
`GlobalSafeInvV3`. -/
def checkedDispatchSitesV3 : List (UInt16 × Nat) :=
  [(0x9664, 47), (0x9743, 3), (0xC27F, 55), (0xC7A8, 6), (0xC88F, 34), (0xC907, 21), (0xC987, 7)]

theorem checkedDispatchSites_v3_partition :
    (checkedDispatchSites.all (fun p =>
      checkedDispatchSitesV3.contains p || p == (0x92C8, 8) || p == (0xBDBD, 9) || p == (0xD2E5, 5)) &&
     checkedDispatchSitesV3.length == 7 &&
     checkedDispatchSites.length == 10) = true := by
  native_decide

/-- All 4 `OperMode` dispatch target entry PCs of `$8215` (`JumpEngine`). -/
def operModeTargetsV3 : List UInt16 := [0x8231, 0xAEDC, 0x838B, 0x9218]

/-- All 7 PCs in the closed leaf subroutine `BlockBumpedChk` (`$BDF6..$BE01`). -/
def bdf6ClosurePcs : List UInt16 := [0xBDF6, 0xBDF8, 0xBDFB, 0xBDFD, 0xBDFE, 0xBE00, 0xBE01]

/-- All 13 PCs of `JumpEngine` (`$8E04..$8E16`). -/
def jumpEnginePcsV3 : List UInt16 :=
  [0x8E04, 0x8E05, 0x8E06, 0x8E07, 0x8E09, 0x8E0A, 0x8E0C, 0x8E0D, 0x8E0F, 0x8E11, 0x8E12, 0x8E14, 0x8E16]

/-- All 16 non-`$8F7A` PCs in `DigitsMathRoutine`'s add-modifier loop (`$8F68..$8F94`). -/
def digitsMathLoopCorePcs : List UInt16 :=
  [0x8F68, 0x8F6B, 0x8F6C, 0x8F6F, 0x8F71, 0x8F73, 0x8F75, 0x8F78, 0x8F79,
   0x8F87, 0x8F8A, 0x8F8C, 0x8F8E, 0x8F8F, 0x8F91, 0x8F94]

/-- All PCs guarded directly by `GlobalSafeInvV3` (all at `k = 1`, `isNoNmiPc = false`). -/
def allFoldedPcsV3 : List UInt16 :=
  [0x8212, 0x8215, 0x8231, 0x8234, 0x838B, 0x83A0, 0x83A3, 0x8567, 0x856A, 0x9218, 0x921B,
   0xAEDC, 0xAEDF, 0xB04A, 0xB04C, 0xB343, 0xB345, 0xB347, 0xB349, 0xB34B, 0xB34E]
  ++ jumpEnginePcsV3
  ++ digitsMathLoopPcs
  ++ [0x8F66, 0x8F7C, 0x8F7E, 0x8F80, 0x8F83, 0x8F84]
  ++ [0x84F0, 0x84F1, 0x84F2, 0x84F3, 0x84F4, 0x84F5, 0x84F8, 0x84FA]
  ++ [0xB899, 0xB89C, 0xB89F, 0xB8A2]
  ++ [0xDE61, 0xDE63, 0xDE65, 0xDE68, 0xDE6B, 0xDE6D, 0xDE6E, 0xDE70]
  ++ [0x92B0, 0x92B3, 0x92B5, 0x92B7, 0x92BA, 0x92BB, 0x92BC, 0x92BF, 0x92C8]
  ++ [0xD2E1, 0xD2E3, 0xD2E5]
  ++ [0xBDB1, 0xBDB4, 0xBDB6, 0xBDB7, 0xBDB9, 0xBDBB, 0xBDBD]
  ++ bdf6ClosurePcs

/-- Static successor list (including `JSR` target, not return) for a `shapeTable` node. -/
def directStaticSuccs (pc : UInt16) : List UInt16 :=
  let mn := staticMn pc
  let md := staticMode pc
  let next := pc + modeLength md
  match branchFlag mn with
  | some _ => [next, next + signExtend (romByteAt (pc + 1))]
  | none =>
    match mn with
    | .JMP => if md == .ind then [] else [romWordAt (pc + 1)]
    | .JSR => [romWordAt (pc + 1)]
    | .RTS | .RTI | .BRK | .JAM => []
    | _ => [next]

private def setBit32k (arr : ByteArray) (pc : UInt16) : ByteArray :=
  if pc < 0x8000 then arr else arr.set! (pc - 0x8000).toNat 1

private def getBit32k (arr : ByteArray) (pc : UInt16) : Bool :=
  if pc < 0x8000 then false else arr.get! (pc - 0x8000).toNat == 1

private def c92c8Step (arr : ByteArray) : ByteArray :=
  shapeTable.foldl (fun a e =>
    let pc := e.1
    if e.2.1 ≤ (2 : UInt8) && getBit32k a pc then
      if staticMn pc == .JSR then
        let t := romWordAt (pc + 1)
        if t == 0x8E04 then
          match siteLength pc with
          | none => a
          | some len => (List.range len).foldl (fun acc i => setBit32k acc (siteTarget pc i)) a
        else
          setBit32k (setBit32k a t) (pc + 3)
      else (directStaticSuccs pc).foldl setBit32k a
    else a) arr

private def iterC92c8 : Nat → ByteArray → ByteArray
  | 0, a => a
  | n + 1, a => iterC92c8 n (c92c8Step a)

private def c92c8Mask : ByteArray :=
  let init := setBit32k (ByteArray.mk (Array.replicate 0x8000 0)) 0x92C8
  iterC92c8 20 init

/-- Membership in the `1,070`-PC transitive call closure of `AreaParserTasks` (`$92C8`). -/
def isInC92c8 (pc : UInt16) : Bool := getBit32k c92c8Mask pc

private def checkC92c8Closure : Bool :=
  isInC92c8 0x92C8 &&
  !isInC92c8 0x92B0 && !isInC92c8 0x92B5 && !isInC92c8 0x92B7 &&
  !isInC92c8 0x92BA && !isInC92c8 0x92BB && !isInC92c8 0x92BC &&
  !isInC92c8 0x92BF && !isInC92c8 0x8082 &&
  shapeTable.toList.all fun e =>
    let pc := e.1; let k := e.2.1
    if k ≤ 2 then
      (if staticMn pc == .JSR && romWordAt (pc + 1) == 0x92C8 then pc == 0x92BC else true) &&
      (if staticMn pc == .JSR && pc + 3 == 0x92BF then pc == 0x92BC else true) &&
      (if isInC92c8 pc then
        k == 1 && !inJumpEngine pc &&
        staticMn pc != .RTI && staticMn pc != .BRK && staticMn pc != .JAM &&
        !(staticMn pc == .JMP && staticMode pc == .ind) &&
        pc != 0x92B7 && pc != 0x92BF && pc != 0x92BC &&
        (directStaticSuccs pc).all (fun v => if staticMn pc == .JSR && romWordAt (pc + 1) == 0x8E04 then true else isInC92c8 v) &&
        (if staticMn pc == .JSR then
          if romWordAt (pc + 1) == 0x8E04 then
            match siteLength pc with
            | none => false
            | some len => (List.range len).all (fun i => isInC92c8 (siteTarget pc i))
          else isInC92c8 (romWordAt (pc + 1)) && isInC92c8 (pc + 3)
        else true)
      else true)
    else true

theorem c92c8ClosureCert_true : checkC92c8Closure = true := by
  native_decide

private def checkBdf6Closure : Bool :=
  bdf6ClosurePcs.all (fun pc =>
    shapeAt pc == some (1, 2) && !inJumpEngine pc &&
    staticMn pc != .JSR && staticMn pc != .RTI && staticMn pc != .BRK && staticMn pc != .JAM &&
    !(staticMn pc == .JMP && staticMode pc == .ind) &&
    (directStaticSuccs pc).all (fun v => bdf6ClosurePcs.contains v)) &&
  shapeTable.toList.all fun e =>
    let pc := e.1
    if e.2.1 ≤ (2 : UInt8) then
      (if staticMn pc == .JSR && romWordAt (pc + 1) == 0xBDF6 then pc == 0xBDB1 || pc == 0xBD0F else true) &&
      (if staticMn pc == .JSR && pc + 3 == 0xBDB4 then pc == 0xBDB1 else true) &&
      (if staticMn pc == .RTS then shapeAt pc == some (1, 2) else true)
    else true

theorem bdf6ClosureCert_true : checkBdf6Closure = true := by
  native_decide

private def checkGlobalCfgV3 : Bool :=
  romWordAt 0xFFFA == 0x8082 &&
  !allFoldedPcsV3.contains 0x8082 &&
  !allFoldedPcsV3.contains 0x8000 &&
  allFoldedPcsV3.all (fun pc => (shapeAt pc).map (·.1) == some (1 : UInt8) && !isNoNmiPc pc) &&
  -- Unique structural instructions over all shaped k ≤ 2 nodes
  shapeTable.toList.all (fun e =>
    let pc := e.1
    if e.2.1 ≤ 2 then
      staticMn pc != .BRK &&
      (if staticMn pc == .JMP && staticMode pc == .ind then pc == 0x8E16 else true) &&
      (if staticMn pc == .RTI then pc == 0x8181 else true) &&
      (if staticMn pc == .RTS then shapeAt pc == some (1, 2) else true) &&
      -- No non-RTS direct edge lands on any folded target outside its exact allowed predecessor(s)
      (directStaticSuccs pc).all (fun v =>
        (if v == 0x8215 then pc == 0x8212 else true) &&
        (if v == 0x8231 || v == 0xAEDC || v == 0x838B || v == 0x9218 then false else true) &&
        (if v == 0x8234 then pc == 0x8231 else true) &&
        (if v == 0x83A0 then pc == 0x838B else true) &&
        (if v == 0x83A3 then pc == 0x83A0 else true) &&
        (if v == 0x856A then pc == 0x8567 else true) &&
        (if v == 0x921B then pc == 0x9218 else true) &&
        (if v == 0xAEDF then pc == 0xAEDC else true) &&
        (if v == 0xB04C then pc == 0xB04A else true) &&
        (if v == 0xB345 then pc == 0xB343 else true) &&
        (if v == 0xB347 then pc == 0xB345 else true) &&
        (if v == 0xB349 then pc == 0xB347 else true) &&
        (if v == 0xB34B then pc == 0xB349 else true) &&
        (if v == 0xB34E then pc == 0xB347 || pc == 0xB34B else true) &&
        (if v == 0x8E05 then pc == 0x8E04 else true) &&
        (if v == 0x8E06 then pc == 0x8E05 else true) &&
        (if v == 0x8E07 then pc == 0x8E06 else true) &&
        (if v == 0x8E09 then pc == 0x8E07 else true) &&
        (if v == 0x8E0A then pc == 0x8E09 else true) &&
        (if v == 0x8E0C then pc == 0x8E0A else true) &&
        (if v == 0x8E0D then pc == 0x8E0C else true) &&
        (if v == 0x8E0F then pc == 0x8E0D else true) &&
        (if v == 0x8E11 then pc == 0x8E0F else true) &&
        (if v == 0x8E12 then pc == 0x8E11 else true) &&
        (if v == 0x8E14 then pc == 0x8E12 else true) &&
        (if v == 0x8E16 then pc == 0x8E14 else true) &&
        (if v == 0x8E04 then staticMn pc == .JSR && romWordAt (pc + 1) == 0x8E04 && (dispatchSites.toList.any fun s => s.1 == pc) else true) &&
        (if v == 0x8F68 then pc == 0x8F66 || pc == 0x8F7A else true) &&
        (if v == 0x8F7A then pc == 0x8F79 else true) &&
        (if digitsMathLoopCorePcs.contains v && v != 0x8F68 then digitsMathLoopCorePcs.contains pc else true) &&
        (if v == 0x8F80 then pc == 0x8F7E || pc == 0x8F84 else true) &&
        (if v == 0x8F83 then pc == 0x8F80 else true) &&
        (if v == 0x8F84 then pc == 0x8F83 else true) &&
        (if v == 0x84F1 then pc == 0x84F0 else true) &&
        (if v == 0x84F2 then pc == 0x84F1 else true) &&
        (if v == 0x84F3 then pc == 0x84F2 else true) &&
        (if v == 0x84F4 then pc == 0x84F3 else true) &&
        (if v == 0x84F5 then pc == 0x84F4 else true) &&
        (if v == 0x84F8 then pc == 0x84F5 else true) &&
        (if v == 0x84FA then pc == 0x84F8 else true) &&
        (if v == 0xB89C then pc == 0xB899 else true) &&
        (if v == 0xB89F then pc == 0xB89C else true) &&
        (if v == 0xB8A2 then pc == 0xB89F else true) &&
        (if v == 0xDE63 then pc == 0xDE61 else true) &&
        (if v == 0xDE65 then pc == 0xDE63 else true) &&
        (if v == 0xDE68 then pc == 0xDE65 || pc == 0xDE6E else true) &&
        (if v == 0xDE6B then pc == 0xDE68 else true) &&
        (if v == 0xDE6D then pc == 0xDE6B else true) &&
        (if v == 0xDE6E then pc == 0xDE6D else true) &&
        (if v == 0xDE70 then pc == 0xDE6B || pc == 0xDE6E else true) &&
        (if v == 0x92B3 then pc == 0x92B0 else true) &&
        (if v == 0x92B7 then pc == 0x92B5 else true) &&
        (if v == 0x92BA then pc == 0x92B3 || pc == 0x92B7 else true) &&
        (if v == 0x92BB then pc == 0x92BA else true) &&
        (if v == 0x92BC then pc == 0x92BB else true) &&
        (if v == 0x92BF then false else true) &&
        (if v == 0x92C8 then pc == 0x92BC else true) &&
        (if v == 0xD2E3 then pc == 0xD2E1 else true) &&
        (if v == 0xD2E5 then pc == 0xD2E3 else true) &&
        (if v == 0xBDB4 then false else true) &&
        (if v == 0xBDB6 then pc == 0xBDB4 else true) &&
        (if v == 0xBDB7 then pc == 0xBDB6 else true) &&
        (if v == 0xBDB9 then pc == 0xBDB7 else true) &&
        (if v == 0xBDBB then pc == 0xBDB9 else true) &&
        (if v == 0xBDBD then pc == 0xBDB9 || pc == 0xBDBB else true) &&
        (if v == 0xBDF8 then pc == 0xBDF6 || pc == 0xBDFE else true) &&
        (if v == 0xBDFB then pc == 0xBDF8 else true) &&
        (if v == 0xBDFD then pc == 0xBDFB else true) &&
        (if v == 0xBDFE then pc == 0xBDFD else true) &&
        (if v == 0xBE00 then pc == 0xBDFE else true) &&
        (if v == 0xBE01 then pc == 0xBDFB || pc == 0xBE00 else true)) &&
      -- No JSR return target hits any folded PC except $92BF (solely $92BC) and $BDB4 (solely $BDB1)
      (if staticMn pc == .JSR then
        let r := pc + 3
        (!allFoldedPcsV3.contains r) || (r == 0x92BF && pc == 0x92BC) || (r == 0xBDB4 && pc == 0xBDB1)
      else true)
    else true) &&
  -- Exact bijection for $8215 OperMode JumpEngine targets across all 18 dispatchSites
  dispatchSites.toList.all (fun (site, len) =>
    len ≤ 100 &&
    (site + 2).toNat + 2 * len + 2 < 0x10000 &&
    site + 2 ≥ 0x8000 &&
    (List.range len).all (fun i =>
      !inJumpEngine (siteTarget site i) &&
      shapeAt (siteTarget site i) == some (1, 2)) &&
    (if site == 0x8215 then
      len == 4 &&
      siteTarget 0x8215 0 == 0x8231 &&
      siteTarget 0x8215 1 == 0xAEDC &&
      siteTarget 0x8215 2 == 0x838B &&
      siteTarget 0x8215 3 == 0x9218
    else
      site + 2 != 0x8217 &&
      (List.range len).all (fun i => !operModeTargetsV3.contains (siteTarget site i)))) &&
  -- Exact JSR callee/return shapes for all shaped k ≤ 2 nodes
  shapeTable.toList.all (fun e =>
    let pc := e.1; let k := e.2.1; let d := e.2.2
    if k ≤ 2 && staticMn pc == .JSR then
      if romWordAt (pc + 1) == 0x8E04 then
        (dispatchSites.toList.any fun s => s.1 == pc) && k == 1 && d == 2
      else
        shapeAt (romWordAt (pc + 1)) == some (1, 2) &&
        shapeAt (pc + 3) == some (k, d) &&
        !inJumpEngine (pc + 3) &&
        flagsAt (pc + 3) == (0, 0)
    else true) &&
  -- `isInC92c8 0x92BC` is false; `0x8181` has no call; `txs` only at `0x8009`
  shapeTable.toList.all (fun e =>
    let pc := e.1
    if e.2.1 ≤ 2 then
      (if staticMn pc == .TXS then pc == 0x8009 else true) &&
      (if bdf6ClosurePcs.contains pc then
        staticMn pc != .PHA && staticMn pc != .PHP && staticMn pc != .PLA && staticMn pc != .PLP
      else true)
    else true) &&
  -- Exact ROM bytes for all folded blocks
  ModeStep.romSliceEq 0x8212 [0xAD, 0x70, 0x07, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0x8231 [0xAD, 0x72, 0x07, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0x838B [0x20, 0xA0, 0x83] &&
  ModeStep.romSliceEq 0x83A0 [0xAD, 0x72, 0x07, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0x8567 [0xAD, 0x3C, 0x07, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0x9218 [0xAD, 0x72, 0x07, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0xAEDC [0xAD, 0x72, 0x07, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0xB04A [0xA5, 0x0E, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0xB343 [0xA5, 0x1D, 0xC9, 0x03, 0xF0, 0x05, 0xA0, 0x18, 0x8C, 0x89, 0x07, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0x8E04 [0x0A, 0xA8, 0x68, 0x85, 0x04, 0x68, 0x85, 0x05, 0xC8, 0xB1, 0x04, 0x85, 0x06, 0xC8, 0xB1, 0x04, 0x85, 0x07, 0x6C, 0x06, 0x00] &&
  ModeStep.romSliceEq 0x8F66 [0xA2, 0x05] &&
  ModeStep.romSliceEq 0x8F79 [0xCA, 0x10, 0xEC] &&
  ModeStep.romSliceEq 0x8F7E [0xA2, 0x06, 0x9D, 0x33, 0x01, 0xCA, 0x10, 0xFA] &&
  ModeStep.romSliceEq 0x84F0 [0x4A, 0x4A, 0x4A, 0x4A, 0xAA, 0xB9, 0xB7, 0x84, 0x29, 0x0F, 0x9D, 0x34, 0x01] &&
  ModeStep.romSliceEq 0xB899 [0xAC, 0x0F, 0x01, 0xB9, 0x4B, 0xB8, 0xBE, 0x50, 0xB8, 0x9D, 0x34, 0x01] &&
  ModeStep.romSliceEq 0xB850 [3, 3, 4, 4, 4] &&
  ModeStep.romSliceEq 0xDE61 [0xA2, 0x04, 0xA5, 0xCE, 0x8D, 0x0F, 0x07, 0xDD, 0x29, 0xDE, 0xB0, 0x03, 0xCA, 0xD0, 0xF8, 0x8E, 0x0F, 0x01] &&
  ModeStep.romSliceEq 0x92B0 [0xAC, 0x1F, 0x07, 0xD0, 0x05, 0xA0, 0x08, 0x8C, 0x1F, 0x07, 0x88, 0x98, 0x20, 0xC8, 0x92, 0xCE, 0x1F, 0x07] &&
  ModeStep.romSliceEq 0xD2E1 [0xC9, 0x05, 0xB0, 0x2C, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0xBDB1 [0x20, 0xF6, 0xBD, 0x90, 0x31, 0x98, 0xC9, 0x09, 0x90, 0x02, 0xE9, 0x05, 0x20, 0x04, 0x8E] &&
  ModeStep.romSliceEq 0xBDF6 [0xA0, 0x0D, 0xD9, 0xE8, 0xBD, 0xF0, 0x04, 0x88, 0x10, 0xF8, 0x18, 0x60]

theorem globalCfgV3Cert_true : checkGlobalCfgV3 = true := by
  native_decide

private def checkDigitsMathCoreV3 : Bool :=
  digitsMathLoopCorePcs.all fun pc =>
    let mn := staticMn pc
    (pc == 0x8F79 && mn == .DEX) ||
    (mn != .DEX && mn != .LDX && mn != .TAX && mn != .TSX && mn != .INX &&
     mn != .BRK && mn != .RTS && mn != .RTI && mn != .JSR && mn != .JAM &&
     !(mn == .JMP && staticMode pc == .ind) && OfficialMn mn)

theorem digitsMathCoreV3Cert_true : checkDigitsMathCoreV3 = true := by
  native_decide

/-! ## Section 2: `GlobalSafeInvV3` & `GlobalResidualV3` Definitions -/

/-- Read a 16-bit little-endian word from RAM at `(addr, addr + 1)`. -/
def ramWordAt (ram : ByteArray) (addr : Nat) : UInt16 :=
  (ram.get! addr).toUInt16 ||| ((ram.get! (addr + 1)).toUInt16 <<< 8)

/-- Read the 16-bit little-endian word on the stack at `(sp, sp + 1)`. -/
def stackWord (ram : ByteArray) (sp : UInt8) : UInt16 :=
  (ram.get! (stackAddr sp &&& 0x7FF).toNat).toUInt16 |||
    ((ram.get! (stackAddr (sp + 1) &&& 0x7FF).toNat).toUInt16 <<< 8)

/-- Concrete, `FramesWF`-free invariant tracking `OperMode` (`$0770`) across all 8 dispatch blocks
and all 13 PCs of `JumpEngine` (`$8E04..$8E16`). Completely eliminates `eightAgree`! -/
def EightModeEntryAgreeV3 (n : Nes) : Prop :=
  (n.pc = 0x8215 → n.a = n.ram.get! 0x770) ∧
  (n.pc = 0x8231 → n.ram.get! 0x770 = 0) ∧
  (n.pc = 0x8234 → n.ram.get! 0x770 = 0 ∧ n.a = n.ram.get! 0x772) ∧
  (n.pc = 0xAEDC → n.ram.get! 0x770 = 1) ∧
  (n.pc = 0xAEDF → n.ram.get! 0x770 = 1 ∧ n.a = n.ram.get! 0x772) ∧
  (n.pc = 0x838B → n.ram.get! 0x770 = 2) ∧
  (n.pc = 0x83A0 → n.ram.get! 0x770 = 2) ∧
  (n.pc = 0x83A3 → n.ram.get! 0x770 = 2 ∧ n.a = n.ram.get! 0x772) ∧
  (n.pc = 0x9218 → n.ram.get! 0x770 = 3) ∧
  (n.pc = 0x921B → n.ram.get! 0x770 = 3 ∧ n.a = n.ram.get! 0x772) ∧
  (n.pc = 0x856A → n.a = n.ram.get! 0x73C) ∧
  (n.pc = 0xB04C → n.a = n.ram.get! 0x00E) ∧
  ((n.pc = 0xB345 ∨ n.pc = 0xB347 ∨ n.pc = 0xB349 ∨ n.pc = 0xB34B ∨ n.pc = 0xB34E) →
    n.a = n.ram.get! 0x01D) ∧
  -- `JumpEngine` (`$8E04..$8E16`) exact uniform dispatch tracking for all 18 sites
  ((n.pc = 0x8E04 →
     let s := stackWord n.ram (n.s + 1) - 2
     ∃ len, (s, len) ∈ dispatchSites.toList ∧ n.a.toNat < len ∧
       (s = 0x8215 → n.a = n.ram.get! 0x770)) ∧
   (n.pc = 0x8E05 →
     let s := stackWord n.ram (n.s + 1) - 2
     ∃ len idx, (s, len) ∈ dispatchSites.toList ∧ idx < len ∧
       n.a = UInt8.ofNat (2 * idx) ∧ (s = 0x8215 → idx = (n.ram.get! 0x770).toNat)) ∧
   (n.pc = 0x8E06 →
     let s := stackWord n.ram (n.s + 1) - 2
     ∃ len idx, (s, len) ∈ dispatchSites.toList ∧ idx < len ∧
       n.y = UInt8.ofNat (2 * idx) ∧ (s = 0x8215 → idx = (n.ram.get! 0x770).toNat)) ∧
   (n.pc = 0x8E07 →
     let s := (n.a.toUInt16 ||| ((n.ram.get! (stackAddr (n.s + 1) &&& 0x7FF).toNat).toUInt16 <<< 8)) - 2
     ∃ len idx, (s, len) ∈ dispatchSites.toList ∧ idx < len ∧
       n.y = UInt8.ofNat (2 * idx) ∧ (s = 0x8215 → idx = (n.ram.get! 0x770).toNat)) ∧
   (n.pc = 0x8E09 →
     let s := ((n.ram.get! 4).toUInt16 ||| ((n.ram.get! (stackAddr (n.s + 1) &&& 0x7FF).toNat).toUInt16 <<< 8)) - 2
     ∃ len idx, (s, len) ∈ dispatchSites.toList ∧ idx < len ∧
       n.y = UInt8.ofNat (2 * idx) ∧ (s = 0x8215 → idx = (n.ram.get! 0x770).toNat)) ∧
   (n.pc = 0x8E0A →
     let s := ((n.ram.get! 4).toUInt16 ||| (n.a.toUInt16 <<< 8)) - 2
     ∃ len idx, (s, len) ∈ dispatchSites.toList ∧ idx < len ∧
       n.y = UInt8.ofNat (2 * idx) ∧ (s = 0x8215 → idx = (n.ram.get! 0x770).toNat)) ∧
   (n.pc = 0x8E0C →
     let s := ramWordAt n.ram 4 - 2
     ∃ len idx, (s, len) ∈ dispatchSites.toList ∧ idx < len ∧
       n.y = UInt8.ofNat (2 * idx) ∧ (s = 0x8215 → idx = (n.ram.get! 0x770).toNat)) ∧
   (n.pc = 0x8E0D →
     let s := ramWordAt n.ram 4 - 2
     ∃ len idx, (s, len) ∈ dispatchSites.toList ∧ idx < len ∧
       n.y = UInt8.ofNat (2 * idx + 1) ∧ (s = 0x8215 → idx = (n.ram.get! 0x770).toNat)) ∧
   (n.pc = 0x8E0F →
     let s := ramWordAt n.ram 4 - 2
     ∃ len idx, (s, len) ∈ dispatchSites.toList ∧ idx < len ∧
       n.y = UInt8.ofNat (2 * idx + 1) ∧ n.a = (siteTarget s idx).toUInt8 ∧
       (s = 0x8215 → idx = (n.ram.get! 0x770).toNat)) ∧
   (n.pc = 0x8E11 →
     let s := ramWordAt n.ram 4 - 2
     ∃ len idx, (s, len) ∈ dispatchSites.toList ∧ idx < len ∧
       n.y = UInt8.ofNat (2 * idx + 1) ∧ n.ram.get! 6 = (siteTarget s idx).toUInt8 ∧
       (s = 0x8215 → idx = (n.ram.get! 0x770).toNat)) ∧
   (n.pc = 0x8E12 →
     let s := ramWordAt n.ram 4 - 2
     ∃ len idx, (s, len) ∈ dispatchSites.toList ∧ idx < len ∧
       n.y = UInt8.ofNat (2 * idx + 2) ∧ n.ram.get! 6 = (siteTarget s idx).toUInt8 ∧
       (s = 0x8215 → idx = (n.ram.get! 0x770).toNat)) ∧
   (n.pc = 0x8E14 →
     ∃ s len idx, (s, len) ∈ dispatchSites.toList ∧ idx < len ∧
       n.ram.get! 6 = (siteTarget s idx).toUInt8 ∧ n.a = (siteTarget s idx >>> 8).toUInt8 ∧
       (s = 0x8215 → idx = (n.ram.get! 0x770).toNat)) ∧
   (n.pc = 0x8E16 →
     (ramWordAt n.ram 6 = 0x8231 → n.ram.get! 0x770 = 0) ∧
     (ramWordAt n.ram 6 = 0xAEDC → n.ram.get! 0x770 = 1) ∧
     (ramWordAt n.ram 6 = 0x838B → n.ram.get! 0x770 = 2) ∧
     (ramWordAt n.ram 6 = 0x9218 → n.ram.get! 0x770 = 3)))

theorem eightModeEntryAgree_of_v3 (n : Nes) (h : EightModeEntryAgreeV3 n) :
    EightModeEntryAgree n :=
  ⟨h.1, fun hp => ⟨h.2.2.1 hp |>.1, (h.2.2.1 hp).2⟩,
   fun hp => ⟨(h.2.2.2.2.2.2.2.1 hp).1, (h.2.2.2.2.2.2.2.1 hp).2⟩,
   h.2.2.2.2.2.2.2.2.2.2.1,
   fun hp => ⟨(h.2.2.2.2.2.2.2.2.2.1 hp).1, (h.2.2.2.2.2.2.2.2.2.1 hp).2⟩,
   fun hp => ⟨(h.2.2.2.2.1 hp).1, (h.2.2.2.2.1 hp).2⟩,
   h.2.2.2.2.2.2.2.2.2.2.2.1,
   fun hp => h.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr hp))))⟩

/-- Sound loop-inductive invariant for `DigitsMathRoutine` (`$8F68..$8F94`):
fixes the `$8F7A` exit-iteration edge case (`DEX` wraps `0 → 0xFF` with `N = 1`, so `BPL` exits). -/
def DigitsMathLoopSafeV3 (n : Nes) : Prop :=
  (n.pc ∈ digitsMathLoopCorePcs → n.x.toNat ≤ 5) ∧
  (n.pc = 0x8F7A → n.x.toNat ≤ 5 ∨ (n.p &&& Flag.N ≠ 0))

theorem addToScoreLoop_safe_of_digitsMathV3 (n : Nes) (hd : DigitsMathLoopSafeV3 n)
    (hmem : n.pc ∈ absXAddToScoreLoopSites) : n.x.toNat ≤ 5 := by
  simp only [absXAddToScoreLoopSites, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h1 | h2
  · exact hd.1 (by rw [h1]; decide)
  · exact hd.1 (by rw [h2]; decide)

/-- Boot-true inductive bounds for `$84FA` (`X ≤ 0x0F`), `$8F80` (`X ≤ 6`), and `$B8A2` (`X ≤ 4`). -/
def LocalAbsXSafeV3 (n : Nes) : Prop :=
  (n.pc = 0x84F1 → n.a.toNat ≤ 0x7F) ∧
  (n.pc = 0x84F2 → n.a.toNat ≤ 0x3F) ∧
  (n.pc = 0x84F3 → n.a.toNat ≤ 0x1F) ∧
  (n.pc = 0x84F4 → n.a.toNat ≤ 0x0F) ∧
  ((n.pc = 0x84F5 ∨ n.pc = 0x84F8 ∨ n.pc = 0x84FA) → n.x.toNat ≤ 0x0F) ∧
  ((n.pc = 0x8F80 ∨ n.pc = 0x8F83) → n.x.toNat ≤ 6) ∧
  (n.pc = 0x8F84 → n.x.toNat ≤ 6 ∨ (n.p &&& Flag.N ≠ 0)) ∧
  ((n.pc = 0xB89C ∨ n.pc = 0xB89F) → n.y.toNat < 5) ∧
  (n.pc = 0xB8A2 → n.x.toNat ≤ 4)

/-- Boot-true inductive bound for `$DE70` (`STX $010F`), the sole direct `FlagpoleScore` writer. -/
def FlagpoleWriterSafeV3 (n : Nes) : Prop :=
  ((n.pc = 0xDE63 ∨ n.pc = 0xDE65 ∨ n.pc = 0xDE68 ∨ n.pc = 0xDE6B ∨ n.pc = 0xDE6D) →
    1 ≤ n.x.toNat ∧ n.x.toNat ≤ 4) ∧
  (n.pc = 0xDE6E → (1 ≤ n.x.toNat ∧ n.x.toNat ≤ 4) ∨ (n.x = 0 ∧ n.p &&& Flag.Z ≠ 0)) ∧
  (n.pc = 0xDE70 → n.x.toNat ≤ 4)

/-- Frame-stack predicate asserting that whenever `Frame.call target` lies in `fs`,
every active return/dispatch frame strictly above it stays inside `cl`. -/
def FramesAboveInClosure (target : UInt16) (cl : UInt16 → Bool) : List Frame → Prop
  | [] => True
  | Frame.call ret _ _ _ :: rest =>
      if ret = target then ¬ (∃ ck cd cts, Frame.call target ck cd cts ∈ rest)
      else
        ((∃ ck cd cts, Frame.call target ck cd cts ∈ rest) → cl ret = true) ∧
        FramesAboveInClosure target cl rest
  | Frame.disp site len _ _ :: rest =>
      ((∃ ck cd cts, Frame.call target ck cd cts ∈ rest) →
        (List.range len).all (fun i => cl (siteTarget site i)) = true) ∧
      FramesAboveInClosure target cl rest
  | Frame.nmi _ _ _ _ _ :: rest =>
      ¬ (∃ ck cd cts, Frame.call target ck cd cts ∈ rest)

/-- Boot-true inductive invariant closing `$92B7` (`LDY #$08`), `$92BF` (`DEC $071F` via `$92C8`
call-closure disjointness), and `$92C8` (`JumpEngine` len 8). -/
def AreaParserTaskSafeV3 (n : Nes) : Prop :=
  (n.pc = 0x92B3 → n.y.toNat ≤ 8 ∧ n.y = n.ram.get! 0x71F ∧ (n.p &&& Flag.Z = 0 → n.y ≠ 0)) ∧
  (n.pc = 0x92B7 → n.y = 8) ∧
  (n.pc = 0x92BA → 1 ≤ n.y.toNat ∧ n.y.toNat ≤ 8 ∧ 1 ≤ (n.ram.get! 0x71F).toNat) ∧
  (n.pc = 0x92BB → n.y.toNat ≤ 7 ∧ 1 ≤ (n.ram.get! 0x71F).toNat) ∧
  (n.pc = 0x92BC → n.a.toNat ≤ 7 ∧ 1 ≤ (n.ram.get! 0x71F).toNat) ∧
  (n.pc = 0x92C8 → n.a.toNat < 8) ∧
  (n.pc = 0x92BF → 1 ≤ (n.ram.get! 0x71F).toNat)

/-- Boot-true inductive invariant closing `$D2E5` (len 5) and `$BDBD` (len 9, incl. `$BDF6..$BE01`). -/
def LocalDispatchGuardsV3 (n : Nes) : Prop :=
  (n.pc = 0xD2E3 → (n.p &&& Flag.C = 0 → n.a.toNat < 5)) ∧
  (n.pc = 0xD2E5 → n.a.toNat < 5) ∧
  (n.pc = 0xBDF8 → n.y.toNat ≤ 13) ∧
  (n.pc = 0xBDFB → n.y.toNat ≤ 13 ∧ (n.p &&& Flag.Z ≠ 0 → n.p &&& Flag.C ≠ 0)) ∧
  (n.pc = 0xBDFD → n.y.toNat ≤ 13) ∧
  (n.pc = 0xBDFE → n.y.toNat ≤ 13 ∨ n.p &&& Flag.N ≠ 0) ∧
  (n.pc = 0xBE01 → (n.p &&& Flag.C ≠ 0 → n.y.toNat ≤ 13)) ∧
  (n.pc = 0xBDB4 → (n.p &&& Flag.C ≠ 0 → n.y.toNat ≤ 13)) ∧
  (n.pc = 0xBDB6 → n.y.toNat ≤ 13) ∧
  (n.pc = 0xBDB7 → n.a.toNat ≤ 13) ∧
  (n.pc = 0xBDB9 → n.a.toNat ≤ 13 ∧ (n.p &&& Flag.C = 0 → n.a.toNat < 9) ∧ (n.p &&& Flag.C ≠ 0 → 9 ≤ n.a.toNat)) ∧
  (n.pc = 0xBDBB → 9 ≤ n.a.toNat ∧ n.a.toNat ≤ 13 ∧ n.p &&& Flag.C ≠ 0) ∧
  (n.pc = 0xBDBD → n.a.toNat < 9)

/-- Existential call-stack meta-invariant bundling valid `JSR` return addresses, `$92C8` closure
disjointness for `$92BF` (`DEC $071F`), and `$BDF6` leaf closure for `$BDB4` (`BlockBumpedChk`).
Using `∃` aligns cleanly with `JumpEngine`'s `Frame.disp` witness at `0x8E14..0x8E16`. -/
def StackMetaInvV3 (n : Nes) : Prop :=
  ∃ k d ct fs,
    FramesWF n n.pc k d ct fs ∧
    StackMatches n.ram n.s (ct ++ fs.flatMap Frame.bytes) ∧
    n.s.toNat + (ct ++ fs.flatMap Frame.bytes).length ≤ 0xFF ∧
    (∀ ret ck cd cts, Frame.call ret ck cd cts ∈ fs →
      ∃ p kp dp, shapeAt p = some (kp, dp) ∧ kp ≤ 2 ∧ staticMn p = .JSR ∧ p + 3 = ret) ∧
    ((∃ ck cd cts, Frame.call 0x92BF ck cd cts ∈ fs) →
      1 ≤ (n.ram.get! 0x71F).toNat ∧
      FramesAboveInClosure 0x92BF isInC92c8 fs ∧
      (match fs with
       | Frame.disp site _ _ _ :: _ => isInC92c8 site = true
       | _ => isInC92c8 n.pc = true)) ∧
    ((∃ ck cd cts, Frame.call 0xBDB4 ck cd cts ∈ fs) →
      n.pc ∈ bdf6ClosurePcs ∧
      match fs with
      | Frame.call 0xBDB4 _ _ _ :: rest => ∀ ck cd cts, Frame.call 0xBDB4 ck cd cts ∉ rest
      | _ => False)

/-- Unified boot-true global safety invariant for Campaign 3 (`GlobalSafeInv` + all folded
inductive predicates). -/
structure GlobalSafeInvV3 (n : Nes) : Prop where
  base : GlobalSafeInv n
  eightAgreeV3 : EightModeEntryAgreeV3 n
  digitsMathV3 : DigitsMathLoopSafeV3 n
  localAbsXV3 : LocalAbsXSafeV3 n
  flagpoleWriterV3 : FlagpoleWriterSafeV3 n
  areaParserV3 : AreaParserTaskSafeV3 n
  localDispatchV3 : LocalDispatchGuardsV3 n
  stackMetaV3 : StackMetaInvV3 n

/-- Strictly shrunk replacement for `GlobalResidualV2` (**7 fields**, down from **8** in V2 and
**10** in V1): deletes `eightAgree` entirely, shrinks `tenDispatch` `10 → 7` (`$92C8`, `$BDBD`,
`$D2E5` eliminated), shrinks `absXWeakV2` `20 → 15` (`$84FA`, `$8F80`, `$B8A2`, `DigitsMathLoopSafe`
eliminated), and eliminates `$92B7`, `$92BF`, and `$DE70` from `stepMemGuardsV3`. -/
structure GlobalResidualV3 (n : Nes) : Prop where
  sevenDispatch : ∀ site len, (site, len) ∈ checkedDispatchSitesV3 → n.pc = site → n.a.toNat < len
  absXObjOfsOnly : n.pc ∈ absXObjOffsetSites → n.x.toNat ≤ 6
  iywWeak : IywPtrSafeWeak n
  iyrRomLoaded : IyrRomPtrInv n
  rootNmi : RootNmiOnly n
  stepMemGuardsV3 :
    ((n.pc ∈ w071fIndexedSites ∨ n.pc ∈ highStackIywSites) →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → (ta &&& 0x7FF).toNat ≠ 0x71F) ∧
    (n.pc ∉ wModeStateDirectSites ∧ ModeStateResidualIdxSafe n) ∧
    ((n.pc ∈ ptrZpIndexedSites ∨ n.pc ∈ flagpoleAbsIndexedSites ∨ n.pc ∈ highStackIywSites) →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → (ta &&& 0x7FF).toNat ≠ 0x10F)
  stepPtrHiV2 : PtrHiDirectSafeV2 n ∧
    ((n.pc ∈ ptrZpIndexedSites ∨ n.pc ∈ ptrAbsIndexedSites ∨ n.pc ∈ highStackIywSites) →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ ptrIdxAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat)

/-! ## Section 3: Uniqueness Helper, Cold-Boot Theorem, & `ReducedStepSide` Bridge -/

private theorem stackMatches_drop_prefix (ram : ByteArray) :
    ∀ (xs ys : List UInt8) (sp : UInt8),
      StackMatches ram sp (xs ++ ys) →
      StackMatches ram (sp + UInt8.ofNat xs.length) ys
  | [], _, sp, hm => by simpa using hm
  | _ :: xs, ys, sp, ⟨_, htail⟩ => by
    have ih := stackMatches_drop_prefix ram xs ys (sp + 1) htail
    have hadd : (sp + 1) + UInt8.ofNat xs.length = sp + UInt8.ofNat (xs.length + 1) := by
      apply UInt8.toNat.inj
      rw [UInt8.toNat_add, UInt8.toNat_add, UInt8.toNat_add]
      change (((sp.toNat + 1) % 256 + xs.length % 256) % 256) = (sp.toNat + (xs.length + 1) % 256) % 256
      omega
    exact hadd ▸ ih

private theorem jumpEngine_rem_det {n : Nes} {pc s1 s2 : UInt16} {i1 i2 r1 r2 : Nat}
    (h1 : JumpEnginePcInv n pc s1 i1 r1) (h2 : JumpEnginePcInv n pc s2 i2 r2) : r1 = r2 := by
  have hval : ∀ {s : UInt16} {i r : Nat}, JumpEnginePcInv n pc s i r →
      r = if pc = 0x8E04 ∨ pc = 0x8E05 ∨ pc = 0x8E06 then 2
          else if pc = 0x8E07 ∨ pc = 0x8E09 then 1 else 0 := by
    intro s i r h
    rcases h with ⟨hp, hr, _⟩ | ⟨hp, hr, _⟩ | ⟨hp, hr, _⟩ | ⟨hp, hr, _⟩ | ⟨hp, hr, _⟩ |
      ⟨hp, hr, _⟩ | ⟨hp, hr, _⟩ | ⟨hp, hr, _⟩ | ⟨hp, hr, _⟩ | ⟨hp, hr, _⟩ | ⟨hp, hr, _⟩ |
      ⟨hp, hr, _⟩ | ⟨hp, hr, _⟩
    all_goals subst hp; subst hr; decide
  exact (hval h1).trans (hval h2).symm

/-- Uniqueness of the call/NMI frame stack under `FramesWF` + `StackMatches` (both outside and
inside `JumpEngine`, where the tail `rest` below `Frame.disp` is uniquely determined). -/
theorem framesWF_rest_unique {n : Nes} {k1 d1 k2 d2 : UInt8} {ct1 ct2 : List UInt8}
    {fs1 fs2 : List Frame}
    (hw1 : FramesWF n n.pc k1 d1 ct1 fs1) (hw2 : FramesWF n n.pc k2 d2 ct2 fs2)
    (hm1 : StackMatches n.ram n.s (ct1 ++ fs1.flatMap Frame.bytes))
    (hm2 : StackMatches n.ram n.s (ct2 ++ fs2.flatMap Frame.bytes))
    (hb1 : n.s.toNat + (ct1 ++ fs1.flatMap Frame.bytes).length ≤ 0xFF)
    (hb2 : n.s.toNat + (ct2 ++ fs2.flatMap Frame.bytes).length ≤ 0xFF) :
    (inJumpEngine n.pc = false → ct1 = ct2 ∧ fs1 = fs2) ∧
    (inJumpEngine n.pc = true →
      ∃ s1 l1 i1 r s2 l2 i2 rest,
        fs1 = Frame.disp s1 l1 i1 r :: rest ∧ fs2 = Frame.disp s2 l2 i2 r :: rest) := by
  have hk_eq : k1 = k2 ∧ d1 = d2 := by
    have h := hw1.1.symm.trans hw2.1
    exact Prod.mk.inj (Option.some.inj h)
  rcases hk_eq with ⟨rfl, rfl⟩
  refine ⟨fun hnje => ?_, fun hje => ?_⟩
  · have ht1 := hw1.2.2; have ht2 := hw2.2.2
    rw [hnje] at ht1 ht2; simp only [Bool.false_eq_true, ite_false] at ht1 ht2
    exact framesTailWF_unique n.ram fs1 fs2 k1 d1 ct1 ct2 n.s ht1 ht2 hm1 hm2 hb1 hb2
  · have ht1 := hw1.2.2; have ht2 := hw2.2.2
    rw [hje] at ht1 ht2; simp only [ite_true] at ht1 ht2
    rcases ht1 with ⟨rfl, _, s1, l1, i1, r1, rest1, rfl, _, _, htw1, hjp1⟩
    rcases ht2 with ⟨rfl, _, s2, l2, i2, r2, rest2, rfl, _, _, htw2, hjp2⟩
    have hr : r1 = r2 := jumpEngine_rem_det hjp1 hjp2
    subst hr
    simp only [List.nil_append, List.flatMap_cons, Frame.bytes] at hm1 hm2 hb1 hb2
    have hstep_m : ∀ (s : UInt16) (l i : Nat) (rest : List Frame),
        JumpEnginePcInv n n.pc s i r1 →
        StackMatches n.ram n.s (Frame.bytes (Frame.disp s l i r1) ++ rest.flatMap Frame.bytes) →
        n.s.toNat + (Frame.bytes (Frame.disp s l i r1) ++ rest.flatMap Frame.bytes).length ≤ 0xFF →
        StackMatches n.ram (n.s + UInt8.ofNat r1) ([] ++ rest.flatMap Frame.bytes) ∧
        (n.s + UInt8.ofNat r1).toNat + ([] ++ rest.flatMap Frame.bytes).length ≤ 0xFF := by
      intro s l i rest hjp hm hb
      have hrle : r1 = 0 ∨ r1 = 1 ∨ r1 = 2 := by
        rcases hjp with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ |
          ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ |
          ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
      rcases hrle with rfl | rfl | rfl
      · exact ⟨by simpa [Frame.bytes] using hm, by simpa [Frame.bytes] using hb⟩
      · have hlen : (Frame.bytes (Frame.disp s l i 1)).length = 1 := rfl
        have hm' := stackMatches_drop_prefix n.ram (Frame.bytes (Frame.disp s l i 1)) (rest.flatMap Frame.bytes) n.s hm
        rw [hlen] at hm'
        simp only [List.length_append, hlen] at hb
        refine ⟨by simpa using hm', ?_⟩
        rw [List.nil_append, UInt8.toNat_add]; change (n.s.toNat + 1) % 256 + _ ≤ 0xFF; omega
      · have hlen : (Frame.bytes (Frame.disp s l i 2)).length = 2 := rfl
        have hm' := stackMatches_drop_prefix n.ram (Frame.bytes (Frame.disp s l i 2)) (rest.flatMap Frame.bytes) n.s hm
        rw [hlen] at hm'
        simp only [List.length_append, hlen] at hb
        refine ⟨by simpa using hm', ?_⟩
        rw [List.nil_append, UInt8.toNat_add]; change (n.s.toNat + 2) % 256 + _ ≤ 0xFF; omega
    obtain ⟨hm1', hb1'⟩ := hstep_m s1 l1 i1 rest1 hjp1 hm1 hb1
    obtain ⟨hm2', hb2'⟩ := hstep_m s2 l2 i2 rest2 hjp2 hm2 hb2
    have hrest := (framesTailWF_unique n.ram rest1 rest2 1 2 [] [] (n.s + UInt8.ofNat r1) htw1 htw2 hm1' hm2' hb1' hb2').2
    subst hrest
    exact ⟨s1, l1, i1, r1, s2, l2, i2, rest1, rfl, rfl⟩

private theorem globalSafeInvV3_of_pc_8000 (n : Nes) (hboot : GlobalSafeInv n) (hpc : n.pc = 0x8000) :
    GlobalSafeInvV3 n := by
  have hboot_wf : FramesWF n n.pc 0 2 [] [] := by
    refine ⟨by rw [hpc]; exact smbBootState_frozen_and_flags.2.1, by decide, ?_⟩
    have hnje : inJumpEngine n.pc = false := by rw [hpc]; decide
    simp [hnje, FramesTailWF]
  have hboot_sm : StackMatches n.ram n.s ([] ++ ([] : List Frame).flatMap Frame.bytes) := by
    simp [StackMatches]
  have hboot_len : n.s.toNat + ([] ++ ([] : List Frame).flatMap Frame.bytes).length ≤ 0xFF := by
    simp only [List.nil_append, List.flatMap_nil, List.length_nil, Nat.add_zero]
    have := n.s.toNat_lt; omega
  refine ⟨hboot, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro h; rw [hpc] at h; try rcases h with h | h | h | h | h
    all_goals exact absurd h (by decide)
  · exact ⟨fun h => by rw [hpc] at h; exact absurd h (by decide),
           fun h => by rw [hpc] at h; exact absurd h (by decide)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro h; rw [hpc] at h; try rcases h with h | h | h
    all_goals exact absurd h (by decide)
  · refine ⟨?_, ?_, ?_⟩
    all_goals intro h; rw [hpc] at h; try rcases h with h | h | h | h | h
    all_goals exact absurd h (by decide)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro h; rw [hpc] at h; exact absurd h (by decide)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro h; rw [hpc] at h; exact absurd h (by decide)
  · exact ⟨0, 2, [], [], hboot_wf, hboot_sm, hboot_len,
      (fun _ _ _ _ hm => by cases hm),
      (fun ⟨_, _, _, hm⟩ => by cases hm),
      (fun ⟨_, _, _, hm⟩ => by cases hm)⟩

/-- Unconditional cold-boot theorem for `GlobalSafeInvV3` (every clause holds vacuously at
`smbBootState.pc = 0x8000` with empty call stack `fs = []`). -/
theorem globalSafeInvV3_boot : GlobalSafeInvV3 smbBootState :=
  globalSafeInvV3_of_pc_8000 smbBootState globalSafeInv_boot smb_boot_pc_value

/-- Derives full `tenDispatch` (all 10 `checkedDispatchSites`) from `GlobalSafeInvV3` + `GlobalResidualV3`. -/
theorem tenDispatch_of_v3 (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n) :
    ∀ site len, (site, len) ∈ checkedDispatchSites → n.pc = site → n.a.toNat < len := by
  intro site len hmem hpc
  have hp := checkedDispatchSites_v3_partition
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have hh := List.all_eq_true.mp hp.1.1 (site, len) hmem
  simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at hh
  rcases hh with ((hv3 | h92) | hbd) | hd2
  · exact hr.sevenDispatch site len hv3 hpc
  · rcases Prod.mk.inj h92 with ⟨rfl, rfl⟩; exact hg.areaParserV3.2.2.2.2.2.1 hpc
  · rcases Prod.mk.inj hbd with ⟨rfl, rfl⟩; exact hg.localDispatchV3.2.2.2.2.2.2.2.2.2.2.2.2 hpc
  · rcases Prod.mk.inj hd2 with ⟨rfl, rfl⟩; exact hg.localDispatchV3.2.1 hpc

/-- Derives full `AbsXSafeWeakV2` (all 20 sites) from `GlobalSafeInvV3` + `GlobalResidualV3`. -/
theorem absXSafeWeak_of_v3 (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n) :
    AbsXSafeWeak n :=
  ⟨fun h => hg.localAbsXV3.2.2.2.2.1 (Or.inr (Or.inr h)),
   fun h => hg.localAbsXV3.2.2.2.2.2.1 (Or.inl h),
   addToScoreLoop_safe_of_digitsMathV3 n hg.digitsMathV3,
   hg.localAbsXV3.2.2.2.2.2.2.2.2,
   hr.absXObjOfsOnly⟩

/-- Derives `ReducedStepSide` directly from `GlobalSafeInvV3` + `GlobalResidualV3`
(zero `eightAgree`, zero `$92C8/$BDBD/$D2E5`, zero `$84FA/$8F80/$B8A2/DigitsMath`, zero `hnot68`). -/
theorem reducedStepSide_of_globalSafeInvV3 (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n) :
    ReducedStepSide n :=
  reducedStepSide_of_modeStateInv_and_weak n
    (tenDispatch_of_v3 n hg hr)
    hg.base.2.2.1
    (eightModeEntryAgree_of_v3 n hg.eightAgreeV3)
    (absXSafeWeak_of_v3 n hg hr)
    hr.iywWeak
    (iyrPtrHiSafeWeak_of_zpPtrHiSafe n ⟨hg.base.2.2.2.2.2.1, hg.base.2.2.2.2.2.2.1,
      hg.base.2.2.2.2.2.2.2.1, hg.base.2.2.2.2.2.2.2.2, hr.iyrRomLoaded⟩)
    hr.rootNmi

/-! ## Section 4: Compact `cpuTick` / `s2` Transition Engine -/

private theorem cpuTick_eq_split_v3 (n : Nes) (hf : n.frozen = false) :
    (NesMario.cpuTick.run n).2 =
      let s0 := (fetch.run n).2
      let p := opTable[(fetch.run n).1.toNat]!
      let s2 := ((exec p.1).run ((addr p.2).run s0).2).2
      if s2.nmiDelay = true then (interrupt.run s2).2 else s2 := by
  dsimp [NesMario.cpuTick]; rw [hf]; simp only [Bool.false_eq_true, ite_false]
  rw [StateT.run_bind, bindId]
  change (StateT.run (do
    let p := opTable[(fetch.run n).1.toNat]!
    addr p.2; exec p.1; let x ← get; if x.nmiDelay = true then interrupt else pure ()) (fetch.run n).2).2 = _
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_get, pureId]
  dsimp only; split; rfl; rw [StateT.run_pure, pureId]

private theorem readCpu_frozen_mono (n : Nes) (a : UInt16) (h : n.frozen = true) :
    (readCpu n a).1.frozen = true := by
  unfold readCpu
  split
  · exact h
  · split
    · rw [Ppu_regRead_frozen]; exact h
    · split
      · exact h
      · split
        · exact h
        · split
          · simp [Nes.setFault]
          · split
            · exact h
            · split <;> exact h

private theorem writeCpu_frozen_mono (n : Nes) (a : UInt16) (v : UInt8) (h : n.frozen = true) :
    (writeCpu n a v).frozen = true := by
  unfold writeCpu; dsimp only
  split
  · exact h
  · split
    · rw [Ppu_regWrite_frozen]; exact h
    · split
      · split <;> exact h
      · split
        · exact h
        · split
          · split
            · simp [Nes.setFault]
            · exact h
          · split <;> exact h

private theorem rawRead_frozen_mono (n : Nes) (a : UInt16) (h : n.frozen = true) :
    (rawRead n a).1.frozen = true := by
  dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    have hm := readCpu_frozen_mono (ppu3pre (apuTick n)) a (by rw [ppu3pre, Ppu_tick_frozen, Ppu_tick_frozen]; exact h)
    rw [hrc] at hm; dsimp [poll]; rw [Ppu_tick_frozen]; exact hm

private theorem rawWrite_frozen_mono (n : Nes) (a : UInt16) (v : UInt8) (h : n.frozen = true) :
    (rawWrite n a v).frozen = true := by
  dsimp [rawWrite, poll]; rw [Ppu_tick_frozen]
  exact writeCpu_frozen_mono _ a v (by rw [ppu3pre, Ppu_tick_frozen, Ppu_tick_frozen]; exact h)

private theorem rawDummy_frozen_mono (n : Nes) (h : n.frozen = true) :
    (rawDummy n).frozen = true := by
  dsimp [rawDummy, poll]; rw [Ppu_tick_frozen, ppu3pre, Ppu_tick_frozen, Ppu_tick_frozen]; exact h

private theorem dmaLoop_frozen_mono (base : UInt16) (i fuel : Nat) (n : Nes) (h : n.frozen = true) :
    (dmaLoop base i fuel n).frozen = true := by
  induction fuel generalizing i n with
  | zero => exact h
  | succ fuel ih =>
    dsimp [dmaLoop]
    cases hr : rawRead n (base + i.toUInt16) with
    | mk n1 v =>
      have h1 := rawRead_frozen_mono n (base + i.toUInt16) h; rw [hr] at h1
      exact ih (i + 1) _ (rawWrite_frozen_mono n1 0x2004 v h1)

private theorem busRead_frozen_mono (n : Nes) (a : UInt16) (h : n.frozen = true) :
    (busRead n a).1.frozen = true := by
  dsimp [busRead]
  split
  · apply rawRead_frozen_mono
    dsimp [dma]
    apply dmaLoop_frozen_mono
    apply rawDummy_frozen_mono
    split
    · exact rawDummy_frozen_mono _ h
    · exact h
  · exact rawRead_frozen_mono n a h

private theorem mn_beq_BRK {a : Mn} : (a == .BRK) = true ↔ a = .BRK := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mn_beq_JMP {a : Mn} : (a == .JMP) = true ↔ a = .JMP := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mn_beq_RTI {a : Mn} : (a == .RTI) = true ↔ a = .RTI := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mn_beq_RTS {a : Mn} : (a == .RTS) = true ↔ a = .RTS := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mn_beq_JSR {a : Mn} : (a == .JSR) = true ↔ a = .JSR := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mn_beq_TXS {a : Mn} : (a == .TXS) = true ↔ a = .TXS := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mn_beq_PHA {a : Mn} : (a == .PHA) = true ↔ a = .PHA := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mn_beq_PHP {a : Mn} : (a == .PHP) = true ↔ a = .PHP := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mn_beq_PLA {a : Mn} : (a == .PLA) = true ↔ a = .PLA := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mn_beq_PLP {a : Mn} : (a == .PLP) = true ↔ a = .PLP := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mn_beq_DEX {a : Mn} : (a == .DEX) = true ↔ a = .DEX := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mn_beq_LDX {a : Mn} : (a == .LDX) = true ↔ a = .LDX := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mn_beq_TAX {a : Mn} : (a == .TAX) = true ↔ a = .TAX := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mn_beq_TSX {a : Mn} : (a == .TSX) = true ↔ a = .TSX := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mn_beq_INX {a : Mn} : (a == .INX) = true ↔ a = .INX := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mn_beq_JAM {a : Mn} : (a == .JAM) = true ↔ a = .JAM := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem mode_beq_ind {a : Mode} : (a == .ind) = true ↔ a = .ind := Iff.intro (fun h => by cases a <;> first | rfl | cases h) (fun h => by rw [h]; rfl)
private theorem bne_of_beq_iff {α : Type} [BEq α] {a b : α} (hiff : (a == b) = true ↔ a = b) :
    (a != b) = true ↔ a ≠ b := by
  dsimp [bne]; cases h : (a == b)
  · exact Iff.intro (fun _ he => by rw [hiff.mpr he] at h; cases h) (fun _ => rfl)
  · exact Iff.intro (fun hf => by cases hf) (fun hne => absurd (hiff.mp h) hne)

private theorem cfgV3_parts :
    romWordAt 0xFFFA = 0x8082 ∧
    (0x8082 : UInt16) ∉ allFoldedPcsV3 ∧
    (∀ pc ∈ allFoldedPcsV3, (∃ d, shapeAt pc = some (1, d)) ∧ isNoNmiPc pc = false) ∧
    (∀ pc k d, shapeAt pc = some (k, d) → k ≤ 2 →
      staticMn pc ≠ .BRK ∧
      (staticMn pc = .JMP → staticMode pc = .ind → pc = 0x8E16) ∧
      (staticMn pc = .RTI → pc = 0x8181) ∧
      (staticMn pc = .RTS → shapeAt pc = some (1, 2)) ∧
      (∀ v ∈ directStaticSuccs pc,
        (v = 0x8215 → pc = 0x8212) ∧
        v ≠ 0x8231 ∧ v ≠ 0xAEDC ∧ v ≠ 0x838B ∧ v ≠ 0x9218 ∧
        (v = 0x8234 → pc = 0x8231) ∧
        (v = 0x83A0 → pc = 0x838B) ∧
        (v = 0x83A3 → pc = 0x83A0) ∧
        (v = 0x856A → pc = 0x8567) ∧
        (v = 0x921B → pc = 0x9218) ∧
        (v = 0xAEDF → pc = 0xAEDC) ∧
        (v = 0xB04C → pc = 0xB04A) ∧
        (v = 0xB345 → pc = 0xB343) ∧
        (v = 0xB347 → pc = 0xB345) ∧
        (v = 0xB349 → pc = 0xB347) ∧
        (v = 0xB34B → pc = 0xB349) ∧
        (v = 0xB34E → pc = 0xB347 ∨ pc = 0xB34B) ∧
        (v = 0x8E05 → pc = 0x8E04) ∧
        (v = 0x8E06 → pc = 0x8E05) ∧
        (v = 0x8E07 → pc = 0x8E06) ∧
        (v = 0x8E09 → pc = 0x8E07) ∧
        (v = 0x8E0A → pc = 0x8E09) ∧
        (v = 0x8E0C → pc = 0x8E0A) ∧
        (v = 0x8E0D → pc = 0x8E0C) ∧
        (v = 0x8E0F → pc = 0x8E0D) ∧
        (v = 0x8E11 → pc = 0x8E0F) ∧
        (v = 0x8E12 → pc = 0x8E11) ∧
        (v = 0x8E14 → pc = 0x8E12) ∧
        (v = 0x8E16 → pc = 0x8E14) ∧
        (v = 0x8E04 → staticMn pc = .JSR ∧ romWordAt (pc + 1) = 0x8E04 ∧ ∃ len, (pc, len) ∈ dispatchSites.toList) ∧
        (v = 0x8F68 → pc = 0x8F66 ∨ pc = 0x8F7A) ∧
        (v = 0x8F7A → pc = 0x8F79) ∧
        (v ∈ digitsMathLoopCorePcs → v ≠ 0x8F68 → pc ∈ digitsMathLoopCorePcs) ∧
        (v = 0x8F80 → pc = 0x8F7E ∨ pc = 0x8F84) ∧
        (v = 0x8F83 → pc = 0x8F80) ∧
        (v = 0x8F84 → pc = 0x8F83) ∧
        (v = 0x84F1 → pc = 0x84F0) ∧
        (v = 0x84F2 → pc = 0x84F1) ∧
        (v = 0x84F3 → pc = 0x84F2) ∧
        (v = 0x84F4 → pc = 0x84F3) ∧
        (v = 0x84F5 → pc = 0x84F4) ∧
        (v = 0x84F8 → pc = 0x84F5) ∧
        (v = 0x84FA → pc = 0x84F8) ∧
        (v = 0xB89C → pc = 0xB899) ∧
        (v = 0xB89F → pc = 0xB89C) ∧
        (v = 0xB8A2 → pc = 0xB89F) ∧
        (v = 0xDE63 → pc = 0xDE61) ∧
        (v = 0xDE65 → pc = 0xDE63) ∧
        (v = 0xDE68 → pc = 0xDE65 ∨ pc = 0xDE6E) ∧
        (v = 0xDE6B → pc = 0xDE68) ∧
        (v = 0xDE6D → pc = 0xDE6B) ∧
        (v = 0xDE6E → pc = 0xDE6D) ∧
        (v = 0xDE70 → pc = 0xDE6B ∨ pc = 0xDE6E) ∧
        (v = 0x92B3 → pc = 0x92B0) ∧
        (v = 0x92B7 → pc = 0x92B5) ∧
        (v = 0x92BA → pc = 0x92B3 ∨ pc = 0x92B7) ∧
        (v = 0x92BB → pc = 0x92BA) ∧
        (v = 0x92BC → pc = 0x92BB) ∧
        v ≠ 0x92BF ∧
        (v = 0x92C8 → pc = 0x92BC) ∧
        (v = 0xD2E3 → pc = 0xD2E1) ∧
        (v = 0xD2E5 → pc = 0xD2E3) ∧
        v ≠ 0xBDB4 ∧
        (v = 0xBDB6 → pc = 0xBDB4) ∧
        (v = 0xBDB7 → pc = 0xBDB6) ∧
        (v = 0xBDB9 → pc = 0xBDB7) ∧
        (v = 0xBDBB → pc = 0xBDB9) ∧
        (v = 0xBDBD → pc = 0xBDB9 ∨ pc = 0xBDBB) ∧
        (v = 0xBDF8 → pc = 0xBDF6 ∨ pc = 0xBDFE) ∧
        (v = 0xBDFB → pc = 0xBDF8) ∧
        (v = 0xBDFD → pc = 0xBDFB) ∧
        (v = 0xBDFE → pc = 0xBDFD) ∧
        (v = 0xBE00 → pc = 0xBDFE) ∧
        (v = 0xBE01 → pc = 0xBDFB ∨ pc = 0xBE00)) ∧
      (staticMn pc = .JSR →
        pc + 3 ∉ allFoldedPcsV3 ∨ (pc + 3 = 0x92BF ∧ pc = 0x92BC) ∨ (pc + 3 = 0xBDB4 ∧ pc = 0xBDB1))) ∧
    (∀ site len, (site, len) ∈ dispatchSites.toList →
      len ≤ 100 ∧
      (site + 2).toNat + 2 * len + 2 < 0x10000 ∧
      site + 2 ≥ 0x8000 ∧
      (∀ i < len, inJumpEngine (siteTarget site i) = false ∧ shapeAt (siteTarget site i) = some (1, 2)) ∧
      (site = 0x8215 →
        len = 4 ∧ siteTarget 0x8215 0 = 0x8231 ∧ siteTarget 0x8215 1 = 0xAEDC ∧
        siteTarget 0x8215 2 = 0x838B ∧ siteTarget 0x8215 3 = 0x9218) ∧
      (site ≠ 0x8215 → ∀ i < len, siteTarget site i ∉ operModeTargetsV3)) ∧
    (∀ pc k d, shapeAt pc = some (k, d) → k ≤ 2 → staticMn pc = .JSR →
      if romWordAt (pc + 1) = 0x8E04 then
        (∃ len, (pc, len) ∈ dispatchSites.toList) ∧ k = 1 ∧ d = 2
      else
        shapeAt (romWordAt (pc + 1)) = some (1, 2) ∧
        shapeAt (pc + 3) = some (k, d) ∧
        inJumpEngine (pc + 3) = false ∧
        flagsAt (pc + 3) = (0, 0)) ∧
    (∀ pc k d, shapeAt pc = some (k, d) → k ≤ 2 →
      (staticMn pc = .TXS → pc = 0x8009) ∧
      (pc ∈ bdf6ClosurePcs →
        staticMn pc ≠ .PHA ∧ staticMn pc ≠ .PHP ∧ staticMn pc ≠ .PLA ∧ staticMn pc ≠ .PLP)) := by
  have h := globalCfgV3Cert_true
  dsimp only [checkGlobalCfgV3] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hVec, hNo82⟩, _⟩, hAllF⟩, hShape⟩, hDisp⟩, hJsr⟩, hMisc⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨beq_iff_eq.mp hVec,
    (fun hm => by rw [List.contains_iff_mem.mpr hm] at hNo82; cases hNo82),
    (fun pc hm => by
      have hh := List.all_eq_true.mp hAllF pc hm
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hh
      cases hs : shapeAt pc with
      | none => rw [hs] at hh; simp at hh
      | some kd =>
        rw [hs] at hh; dsimp only [Option.map] at hh
        have hk1 : kd.1 = 1 := Option.some.inj hh.1
        exact ⟨⟨kd.2, by rw [← hk1]⟩, hh.2⟩),
    (fun pc k d hsh hk => by
      have hh := List.all_eq_true.mp hShape (pc, k, d) (shapeAt_mem_shapeTable hsh)
      dsimp only at hh; rw [ite_eq_left hk] at hh
      simp only [Bool.and_eq_true, bne_of_beq_iff mn_beq_BRK, mn_beq_JMP, mn_beq_RTI, mn_beq_RTS, mn_beq_JSR, mode_beq_ind, beq_iff_eq] at hh
      rcases hh with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      refine ⟨h1,
        fun hj hi => by rw [hj, hi, ite_eq_left ⟨mn_beq_JMP.mpr rfl, mode_beq_ind.mpr rfl⟩] at h2; exact beq_iff_eq.mp h2,
        fun hr => by rw [hr, ite_eq_left (mn_beq_RTI.mpr rfl)] at h3; exact beq_iff_eq.mp h3,
        fun hr => by rw [hr, ite_eq_left (mn_beq_RTS.mpr rfl)] at h4; exact beq_iff_eq.mp h4,
        fun v hv => by
          have hv' := List.all_eq_true.mp h5 v hv
          simp only [Bool.and_eq_true] at hv'
          have bImpEq : ∀ {v t pc x : UInt16}, (if v = t then pc == x else true) = true → v = t → pc = x := by
            intro v t pc x h hv; rw [hv] at h; simp only [ite_true] at h; exact beq_iff_eq.mp h
          have bImpOr : ∀ {v t pc x y : UInt16}, (if v = t then pc == x || pc == y else true) = true → v = t → pc = x ∨ pc = y := by
            intro v t pc x y h hv; rw [hv] at h; simp only [ite_true] at h
            rcases (Bool.or_eq_true _ _).mp h with h1 | h2
            · exact Or.inl (beq_iff_eq.mp h1)
            · exact Or.inr (beq_iff_eq.mp h2)
          have bImpFalse : ∀ {v t : UInt16}, (if v = t then false else true) = true → v ≠ t := by
            intro v t h hv; rw [hv] at h; simp only [ite_true] at h; cases h
          have bImpOr4 : ∀ {t : UInt16}, (if (v = 0x8231 ∨ v = 0xAEDC ∨ v = 0x838B ∨ v = 0x9218) then false else true) = true →
              (t = 0x8231 ∨ t = 0xAEDC ∨ t = 0x838B ∨ t = 0x9218) → v ≠ t := by
            intro t h ht hv; rw [hv] at h
            have hcond : (t = 0x8231 ∨ t = 0xAEDC ∨ t = 0x838B ∨ t = 0x9218) := ht
            rw [ite_eq_left hcond] at h; cases h
          rcases hv' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
            e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩, e10⟩, e11⟩, e12⟩, e13⟩, e14⟩, e15⟩, e16⟩, e17⟩, e18⟩, e19⟩, e20⟩,
            e21⟩, e22⟩, e23⟩, e24⟩, e25⟩, e26⟩, e27⟩, e28⟩, e29⟩, e30⟩, e31⟩, e32⟩, e33⟩, e34⟩, e35⟩, e36⟩, e37⟩, e38⟩, e39⟩, e40⟩,
            e41⟩, e42⟩, e43⟩, e44⟩, e45⟩, e46⟩, e47⟩, e48⟩, e49⟩, e50⟩, e51⟩, e52⟩, e53⟩, e54⟩, e55⟩, e56⟩, e57⟩, e58⟩, e59⟩, e60⟩,
            e61⟩, e62⟩, e63⟩, e64⟩, e65⟩, e66⟩, e67⟩, e68⟩, e69⟩, e70⟩, e71⟩
          refine ⟨bImpEq e1,
            bImpOr4 (by simpa only [Bool.or_eq_true, beq_iff_eq, or_assoc] using e2) (Or.inl rfl),
            bImpOr4 (by simpa only [Bool.or_eq_true, beq_iff_eq, or_assoc] using e2) (Or.inr (Or.inl rfl)),
            bImpOr4 (by simpa only [Bool.or_eq_true, beq_iff_eq, or_assoc] using e2) (Or.inr (Or.inr (Or.inl rfl))),
            bImpOr4 (by simpa only [Bool.or_eq_true, beq_iff_eq, or_assoc] using e2) (Or.inr (Or.inr (Or.inr rfl))),
            bImpEq e3, bImpEq e4, bImpEq e5, bImpEq e6, bImpEq e7, bImpEq e8, bImpEq e9,
            bImpEq e10, bImpEq e11, bImpEq e12, bImpEq e13, bImpOr e14,
            bImpEq e15, bImpEq e16, bImpEq e17, bImpEq e18, bImpEq e19, bImpEq e20,
            bImpEq e21, bImpEq e22, bImpEq e23, bImpEq e24, bImpEq e25, bImpEq e26,
            fun h => by
              rw [h] at e27; simp only [ite_true] at e27
              rcases (Bool.and_eq_true _ _).mp e27 with ⟨h12, hany⟩
              rcases (Bool.and_eq_true _ _).mp h12 with ⟨hj, hw⟩
              rcases List.any_eq_true.mp hany with ⟨s, hs, hseq⟩
              exact ⟨mn_beq_JSR.mp hj, beq_iff_eq.mp hw, s.2,
                by rcases s with ⟨a, b⟩; dsimp only at hseq; rw [beq_iff_eq.mp hseq] at hs; exact hs⟩,
            bImpOr e28, bImpEq e29,
            fun hm hne => by
              rw [ite_eq_left ⟨List.contains_iff_mem.mpr hm, bne_iff_ne.mpr hne⟩] at e30
              exact List.contains_iff_mem.mp e30,
            bImpOr e31, bImpEq e32, bImpEq e33,
            bImpEq e34, bImpEq e35, bImpEq e36, bImpEq e37, bImpEq e38, bImpEq e39, bImpEq e40,
            bImpEq e41, bImpEq e42, bImpEq e43,
            bImpEq e44, bImpEq e45, bImpOr e46, bImpEq e47, bImpEq e48, bImpEq e49, bImpOr e50,
            bImpEq e51, bImpEq e52, bImpOr e53, bImpEq e54, bImpEq e55,
            bImpFalse e56, bImpEq e57,
            bImpEq e58, bImpEq e59,
            bImpFalse e60, bImpEq e61, bImpEq e62, bImpEq e63, bImpEq e64, bImpOr e65,
            bImpOr e66, bImpEq e67, bImpEq e68, bImpEq e69, bImpEq e70, bImpOr e71⟩,
        fun hj => by
          rw [ite_eq_left (mn_beq_JSR.mpr hj)] at h6
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h6
          rcases h6 with (hnot | ⟨ha, hb⟩) | ⟨ha, hb⟩
          · exact Or.inl (fun hm => by rw [List.contains_iff_mem.mpr hm] at hnot; cases hnot)
          · exact Or.inr (Or.inl ⟨ha, hb⟩)
          · exact Or.inr (Or.inr ⟨ha, hb⟩)⟩),
    fun site len hmem => by
      have hh := List.all_eq_true.mp hDisp (site, len) hmem
      dsimp only at hh
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, beq_iff_eq] at hh
      rcases hh with ⟨⟨⟨⟨hlen, hadd⟩, hge⟩, hall⟩, hite⟩
      refine ⟨hlen, hadd, hge, fun i hi => by
        have h' := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h'; exact h',
        fun hs => by
          subst hs; simp only [ite_true, Bool.and_eq_true, beq_iff_eq] at hite
          exact ⟨hite.1.1.1.1, hite.1.1.1.2, hite.1.1.2, hite.1.2, hite.2⟩,
        fun hne i hi => by
          rw [ite_eq_right hne] at hite
          simp only [Bool.and_eq_true, bne_iff_ne] at hite
          have h' := List.all_eq_true.mp hite.2 i (List.mem_range.mpr hi)
          intro hm; rw [List.contains_iff_mem.mpr hm] at h'; cases h'⟩,
    fun pc k d hsh hk hj => by
      have hh := List.all_eq_true.mp hJsr (pc, k, d) (shapeAt_mem_shapeTable hsh)
      dsimp only at hh
      rw [ite_eq_left (by simp only [decide_eq_true_eq, mn_beq_JSR]; exact ⟨hk, hj⟩)] at hh
      by_cases h8 : romWordAt (pc + 1) = 0x8E04
      · rw [ite_eq_left h8] at ⊢
        rw [ite_eq_left (beq_iff_eq.mpr h8)] at hh
        simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hh
        rcases hh with ⟨⟨⟨s, hs, hseq⟩, hk1⟩, hd2⟩
        exact ⟨⟨s.2, by rcases s with ⟨a, b⟩; dsimp only at hseq; subst hseq; exact hs⟩, hk1, hd2⟩
      · rw [ite_eq_right h8] at ⊢
        rw [ite_eq_right (by intro hc; exact h8 (beq_iff_eq.mp hc))] at hh
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hh
        exact ⟨hh.1.1.1, hh.1.1.2, hh.1.2, hh.2⟩,
    fun pc k d hsh hk => by
      have hh := List.all_eq_true.mp hMisc (pc, k, d) (shapeAt_mem_shapeTable hsh)
      dsimp only at hh; rw [ite_eq_left hk] at hh
      simp only [Bool.and_eq_true] at hh
      exact ⟨fun ht => by
          have h1 := hh.1; rw [ite_eq_left (mn_beq_TXS.mpr ht)] at h1; exact beq_iff_eq.mp h1,
        fun hb => by
          have h2 := hh.2; rw [ite_eq_left (List.contains_iff_mem.mpr hb)] at h2
          simp only [Bool.and_eq_true, bne_of_beq_iff mn_beq_PHA, bne_of_beq_iff mn_beq_PHP,
            bne_of_beq_iff mn_beq_PLA, bne_of_beq_iff mn_beq_PLP] at h2
          exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩⟩⟩

private abbrev busRead_rom_val := busRead_rom

private theorem romByteAt_ge (a : UInt16) (ha : a ≥ 0x8000) :
    cfgPrg.get! (a - 0x8000).toNat = romByteAt a := by
  dsimp only [romByteAt]
  rw [ite_eq_right (fun hlt => by
    have h1 := UInt16.le_iff_toNat_le.mp ha
    have h2 := UInt16.lt_iff_toNat_lt.mp hlt
    omega)]

private theorem interrupt_pc_of_not_frozen (s : Nes) (hprg : s.prg = smbPrg)
    (hfz : (interrupt.run s).2.frozen = false) :
    (interrupt.run s).2.pc = 0x8082 := by
  have hvec : romWordAt 0xFFFA = 0x8082 := cfgV3_parts.1
  have hpush_prg : ∀ v (x : Nes), ((push v).run x).2.prg = x.prg := fun v x => by
    change (rawWrite { x with s := x.s - 1 } (0x100 ||| x.s.toUInt16) v).prg = x.prg
    exact rawWrite_prg _ _ _
  have hpush_fz : ∀ v (x : Nes), x.frozen = true → ((push v).run x).2.frozen = true := fun v x hx => by
    change (rawWrite { x with s := x.s - 1 } (0x100 ||| x.s.toUInt16) v).frozen = true
    exact rawWrite_frozen_mono _ _ _ hx
  let fp : ∀ {α}, M α → Prop := fun m => ∀ x : Nes, x.prg = smbPrg → (m.run x).2.prg = smbPrg
  let P : ∀ {α}, M α → Prop := fun m => ∀ x : Nes, x.prg = smbPrg → (m.run x).2.frozen = false → (m.run x).2.pc = 0x8082
  let F : ∀ {α}, M α → Prop := fun m => ∀ x : Nes, x.frozen = true → (m.run x).2.frozen = true
  have hgo : ∀ {α β} {m1 : M α} {m2 : α → M β}, fp m1 → (∀ a, P (m2 a)) → P (m1 >>= m2) := by
    intro α β m1 m2 h1 h2 x hx hf
    rw [StateT.run_bind] at hf ⊢; exact h2 _ _ (h1 x hx) hf
  have hfgo : ∀ {α β} {m1 : M α} {m2 : α → M β}, F m1 → (∀ a, F (m2 a)) → F (m1 >>= m2) := by
    intro α β m1 m2 h1 h2 x hx
    rw [StateT.run_bind]; exact h2 _ _ (h1 x hx)
  have hfault_fz : ∀ msg (x : Nes), ((fault msg).run x).2.frozen = true := fun msg x => by
    change (x.setFault msg).frozen = true; simp [Nes.setFault]
  have hrd_fp : ∀ a, fp (rd a) := fun a x hx => by change (busRead x a).1.prg = _; rw [busRead_prg]; exact hx
  have hrd_fz : ∀ a, F (rd a) := fun a x hx => by change (busRead x a).1.frozen = true; exact busRead_frozen_mono x a hx
  have hpu_fp : ∀ v, fp (push v) := fun v x hx => by rw [hpush_prg]; exact hx
  have hrd_pair : P (rd 0xFFFA >>= fun lo => rd (0xFFFA + 1) >>= fun hi =>
      modify (fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) })) := by
    intro w hw _
    rw [StateT.run_bind, bindId, StateT.run_bind, bindId, StateT.run_modify]
    change ((rd 0xFFFA).run w).1.toUInt16 ||| (((rd (0xFFFA + 1)).run ((rd 0xFFFA).run w).2).1.toUInt16 <<< 8) = 0x8082
    rw [rd_rom_val w 0xFFFA (by decide), rd_rom_val _ _ (by decide),
        show ((rd 0xFFFA).run w).2.prg = smbPrg from hrd_fp 0xFFFA w hw, hw, ← cfgPrg_eq_smbPrg,
        romByteAt_ge 0xFFFA (by decide), romByteAt_ge (0xFFFA + 1) (by decide)]
    exact hvec
  have hinter : P interrupt := by
    dsimp [interrupt]
    refine hgo (fun _ hx => hx) fun _ => hgo (hrd_fp _) fun _ => ?_
    refine hgo (fun _ hx => hx) fun _ => hgo (hrd_fp _) fun _ => ?_
    refine hgo (fun _ hx => hx) fun _ => hgo (hpu_fp _) fun _ => hgo (hpu_fp _) fun _ => ?_
    refine hgo (fun _ hx => hx) fun _ => ?_
    split
    · refine hgo (fun _ hx => hx) fun _ => hgo (fun _ hx => hx) fun _ =>
        hgo (hpu_fp _) fun _ => hgo (fun _ hx => hx) fun _ => hrd_pair
    · intro u _ hf; exfalso
      have hbad : F (modify (fun n : Nes => { n with nmiShould := false }) >>= fun _ =>
          get >>= fun st => push (st.p ||| Flag.U) >>= fun _ =>
          modP (· ||| Flag.I) >>= fun _ =>
          rd 0xFFFE >>= fun lo => rd (0xFFFE + 1) >>= fun hi =>
          modify (fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) })) :=
        hfgo (fun _ hx => hx) fun _ =>
        hfgo (fun _ hx => hx) fun _ =>
        hfgo (fun x hx => hpush_fz _ _ hx) fun _ =>
        hfgo (fun _ hx => hx) fun _ =>
        hfgo (hrd_fz _) fun _ =>
        hfgo (hrd_fz _) fun _ _ hx => hx
      rw [StateT.run_bind, bindId] at hf
      have ht := hbad _ (hfault_fz "IRQ sequence (not modelled)" u)
      rw [ht] at hf; cases hf
  exact hinter s hprg hfz

private theorem s2_nmiDelay_false_of_k1 (n : Nes) (hr : RootNmiOnly n)
    {d : UInt8}
    (hk1 : shapeAt ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.pc = some (1, d)) :
    ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.nmiDelay = false := by
  cases hd : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.nmiDelay
  · rfl
  · obtain ⟨d0, h0⟩ := hr hd
    rw [hk1] at h0
    have := (Prod.mk.inj (Option.some.inj h0)).1
    cases this

private theorem cpuTick_eq_s2_of_k1 (n : Nes) (h : StackInv n) (hr : RootNmiOnly n)
    {d : UInt8}
    (hk1 : shapeAt ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.pc = some (1, d)) :
    (NesMario.cpuTick.run n).2 =
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := by
  have hpc_rom := stackInv_pc_rom n h
  have hf_eq : (fetch.run n).1 = romByteAt n.pc := fetch_eq_romByteAt n hpc_rom h.1
  have hpair : opTable[(fetch.run n).1.toNat]! = (staticMn n.pc, staticMode n.pc) := by
    rw [hf_eq]; rfl
  rw [cpuTick_eq_split_v3 n h.2.2.1]; dsimp only; rw [hpair]
  have hnd := s2_nmiDelay_false_of_k1 n hr hk1
  rw [hnd, ite_eq_right Bool.false_ne_true]

private abbrev s2_cfg_props := cfgV3_parts.2.2.2.1

private theorem allFolded_k1 (pc : UInt16) (hm : pc ∈ allFoldedPcsV3) :
    (∃ d, shapeAt pc = some (1, d)) ∧ isNoNmiPc pc = false :=
  cfgV3_parts.2.2.1 pc hm

private theorem rd_run_pc (t : Nes) (a : UInt16) : ((rd a).run t).2.pc = t.pc := by
  rw [rd, StateT.run_modifyGet]; exact busRead_pc t a
private theorem rd_run_prg (t : Nes) (a : UInt16) : ((rd a).run t).2.prg = t.prg := by
  rw [rd, StateT.run_modifyGet]; exact busRead_prg t a
private theorem rd_run_ta (t : Nes) (a : UInt16) : ((rd a).run t).2.ta = t.ta := by
  rw [rd, StateT.run_modifyGet]; exact busRead_ta t a

private theorem addr_preserves {α : Type} (f : Nes → α)
    (hrd : ∀ u a, f ((rd a).run u).2 = f u)
    (hfetch : ∀ u, f (fetch.run u).2 = f u)
    (hta : ∀ v u, f ((setTa v).run u).2 = f u)
    (hrm : ∀ v u, f ((setRm v).run u).2 = f u)
    (md : Mode) (t : Nes) : f ((addr md).run t).2 = f t := by
  let P : ∀ {β}, M β → Prop := fun m => ∀ u, f (m.run u).2 = f u
  have hb : ∀ {β γ} {m : M β} {g : β → M γ}, P m → (∀ x, P (g x)) → P (m >>= g) :=
    fun hm hg u => (hg _ _).trans (hm u)
  have hgt : P getTa := fun _ => rfl
  have hget : P get := fun _ => rfl
  have hp : ∀ {β} (x : β), P (pure x) := fun _ _ => rfl
  have hrd' : ∀ a, P (rd a) := fun a u => hrd u a
  have hrm' : ∀ v, P (setRm v) := fun v u => hrm v u
  have hta' : ∀ v, P (setTa v) := fun v u => hta v u
  have hf' : P fetch := hfetch
  have hrdM : ∀ a, P (rdM a) := fun a => hb (hrd' a) hrm'
  have hmAbw : P mAbw := hb hf' fun _ => hb hf' fun _ => hta' _
  have hmAbs : ∀ i fix, P (mAbsIdx i fix) := fun i fix =>
    hb hf' fun lo => hb hf' fun hi => hb (hrdM _) fun _ => by
      by_cases h1 : ((lo.toUInt16 + i.toUInt16) &&& 0xFF00 != 0) = true
      · rw [ite_eq_left h1]; exact hb (hta' _) fun _ => by
          cases fix
          · exact hp ()
          · exact hrdM _
      · rw [ite_eq_right h1]; exact hta' _
  have hmIxw : P mIxw :=
    hb hf' fun _ => hb (hrdM _) fun _ => hb hget fun _ => hb (hrd' _) fun _ => hb (hrd' _) fun _ => hta' _
  have hmIy : ∀ fix, P (mIy fix) := fun fix =>
    hb hf' fun _ => hb (hrd' _) fun lo => hb hget fun st => hb (hrd' _) fun _ => hb (hrdM _) fun _ => by
      by_cases h1 : ((lo.toUInt16 + st.y.toUInt16) &&& 0xFF00 != 0) = true
      · rw [ite_eq_left h1]; exact hb (hta' _) fun _ => by
          cases fix
          · exact hp ()
          · exact hrdM _
      · rw [ite_eq_right h1]; exact hta' _
  have hmZi : ∀ i, P (mZi i) := fun i => hb hf' fun _ => hb (hrdM _) fun _ => hta' _
  have hall : P (addr md) := by
    cases md
    case imp => exact hb hget fun _ => hrdM _
    case acc => exact hb hget fun _ => hrdM _
    case imm => exact hb hf' hrm'
    case abw => exact hmAbw
    case abr => exact hb hmAbw fun _ => hb hgt hrdM
    case axr => exact hb hget fun _ => hmAbs _ _
    case axw => exact hb hget fun _ => hmAbs _ _
    case axm => exact hb hget fun _ => hb (hmAbs _ _) fun _ => hb hgt hrdM
    case ayr => exact hb hget fun _ => hmAbs _ _
    case ayw => exact hb hget fun _ => hmAbs _ _
    case aym => exact hb hget fun _ => hb (hmAbs _ _) fun _ => hb hgt hrdM
    case ixw => exact hmIxw
    case ixr => exact hb hmIxw fun _ => hb hgt hrdM
    case iyr => exact hmIy _
    case iyw => exact hmIy _
    case iym => exact hb (hmIy _) fun _ => hb hgt hrdM
    case zpw => exact hb hf' fun _ => hta' _
    case zpr => exact hb hf' fun _ => hb (hta' _) fun _ => hb hgt hrdM
    case zxw => exact hb hget fun _ => hmZi _
    case zxr => exact hb hget fun _ => hb (hmZi _) fun _ => hb hgt hrdM
    case zyw => exact hb hget fun _ => hmZi _
    case zyr => exact hb hget fun _ => hb (hmZi _) fun _ => hb hgt hrdM
    case rel => exact hb hf' fun _ => hta' _
    case ind => exact hb hf' fun _ => hb hf' fun _ => hb (hrd' _) fun _ => hb (hrd' _) fun _ => hta' _
  exact hall t

private theorem addr_run_s (md : Mode) (t : Nes) : ((addr md).run t).2.s = t.s :=
  addr_preserves Nes.s rd_run_s fetch_run_s (fun _ _ => rfl) (fun _ _ => rfl) md t

private theorem addr_run_prg (md : Mode) (t : Nes) : ((addr md).run t).2.prg = t.prg :=
  addr_preserves Nes.prg rd_run_prg fetch_run_prg (fun _ _ => rfl) (fun _ _ => rfl) md t

private theorem s2_addr_fetch_regs (n : Nes) :
    let s1 := ((addr (staticMode n.pc)).run (fetch.run n).2).2
    s1.ram = n.ram ∧ s1.a = n.a ∧ s1.x = n.x ∧ s1.y = n.y ∧ s1.p = n.p ∧ s1.s = n.s ∧ s1.prg = n.prg :=
  ⟨by rw [addr_run_ram, fetch_run_ram],
   by rw [addr_run_a, fetch_run_a],
   by rw [addr_run_x, fetch_run_x],
   by rw [addr_run_y, fetch_run_y],
   by rw [addr_run_p, fetch_run_p],
   by rw [addr_run_s, fetch_run_s],
   by rw [addr_run_prg, fetch_run_prg]⟩

private theorem branch_preserves {α : Type} (f : Nes → α)
    (hrd : ∀ u a, f ((rd a).run u).2 = f u)
    (hmodpc : ∀ v u, f { u with pc := v } = f u)
    (c : Bool) (t : Nes) : f ((branch c).run t).2 = f t := by
  let P : ∀ {β}, M β → Prop := fun m => ∀ u, f (m.run u).2 = f u
  have hb : ∀ {β γ} {m : M β} {g : β → M γ}, P m → (∀ x, P (g x)) → P (m >>= g) :=
    fun hm hg u => (hg _ _).trans (hm u)
  have hgt : P getTa := fun _ => rfl
  have hget : P get := fun _ => rfl
  have hrd' : ∀ a, P (rd a) := fun a u => hrd u a
  have hmod : ∀ v, P (modify fun n : Nes => { n with pc := v }) := fun v u => hmodpc v u
  have hp : P (pure ()) := fun _ => rfl
  have hall : P (branch c) := by
    dsimp only [branch]; cases c
    · exact hp
    · exact hb hget fun _ => hb (hrd' _) fun _ => hb hgt fun _ => by
        split
        · exact hb (hrd' _) fun _ => hmod _
        · exact hmod _
  exact hall t

private theorem exec_ram_eq_of_nowr (mn : Mn) (hoff : OfficialMn mn = true)
    (hnw : writesMemMn mn = false)
    (hns : mn ≠ .JSR ∧ mn ≠ .PHA ∧ mn ≠ .PHP ∧ mn ≠ .BRK) (s : Nes) :
    ((exec mn).run s).2.ram = s.ram := by
  have hbr : ∀ c t, ((branch c).run t).2.ram = t.ram := branch_preserves Nes.ram rd_run_ram (fun _ _ => rfl)
  have hpull : ∀ t, (pullS.run t).2.ram = t.ram := fun _ => rfl
  cases mn <;> simp only [OfficialMn] at hoff <;> try exact absurd hoff (by decide)
  all_goals simp only [writesMemMn] at hnw
  all_goals try exact absurd hnw (by decide)
  all_goals try (rcases hns with ⟨h1, h2, h3, h4⟩; first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4)
  all_goals
    simp only [exec, adc, cmp, accOp, setA, setX, setY, modP, flag,
      StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
      bindId, pureId, rd_run_ram, hbr, hpull]

private theorem exec_x_eq_of_nomodX (mn : Mn) (hoff : OfficialMn mn = true)
    (hnx : mn ≠ .DEX ∧ mn ≠ .LDX ∧ mn ≠ .TAX ∧ mn ≠ .TSX ∧ mn ≠ .INX ∧ mn ≠ .BRK) (s : Nes) :
    ((exec mn).run s).2.x = s.x := by
  have hpull : ∀ t, (pullS.run t).2.x = t.x := fun _ => rfl
  have hbr : ∀ c t, ((branch c).run t).2.x = t.x := branch_preserves Nes.x rd_run_x (fun _ _ => rfl)
  have hrmw : ∀ f t, ((rmw f).run t).2.x = t.x := fun f t => by
    rw [rmw]
    simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
      getTa, wr, flag, bindId, pureId, rawWrite_x]
    cases f t.rm _ with
    | mk r cf =>
      cases cf <;> simp only [StateT.run_modify, modP, setRm, pureId, rawWrite_x]
  have hpush : ∀ v t, ((push v).run t).2.x = t.x := fun v t => by
    change (rawWrite { t with s := t.s - 1 } (stackAddr t.s) v).x = t.x; exact rawWrite_x _ _ _
  cases mn <;> simp only [OfficialMn] at hoff <;> try exact absurd hoff (by decide)
  all_goals try (rcases hnx with ⟨h1, h2, h3, h4, h5, h6⟩; first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl h6)
  all_goals
    simp only [exec, adc, cmp, accOp, setA, setY, modP, wr, flag, getTa,
      StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
      bindId, pureId, rd_run_x, rawWrite_x, hpush, hpull, hbr, hrmw]

private theorem exec_pc_eq_of_nonctrl (mn : Mn) (hoff : OfficialMn mn = true)
    (hnc : branchFlag mn = none ∧ mn ≠ .JSR ∧ mn ≠ .JMP ∧ mn ≠ .RTS ∧ mn ≠ .RTI ∧ mn ≠ .BRK ∧ mn ≠ .JAM)
    (s : Nes) : ((exec mn).run s).2.pc = s.pc := by
  have hpull : ∀ t, (pullS.run t).2.pc = t.pc := fun _ => rfl
  have hrmw : ∀ f t, ((rmw f).run t).2.pc = t.pc := fun f t => by
    rw [rmw]
    simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
      getTa, wr, flag, bindId, pureId, rawWrite_pc]
    cases f t.rm _ with
    | mk r cf =>
      cases cf <;> simp only [StateT.run_modify, modP, setRm, pureId, rawWrite_pc]
  have hpush : ∀ v t, ((push v).run t).2.pc = t.pc := fun v t => by
    change (rawWrite { t with s := t.s - 1 } (stackAddr t.s) v).pc = t.pc; rw [rawWrite_pc]
  cases mn <;> simp only [OfficialMn] at hoff <;> try exact absurd hoff (by decide)
  all_goals try (simp only [branchFlag] at hnc; exact absurd hnc.1 (by decide))
  all_goals try (rcases hnc with ⟨_, h1, h2, h3, h4, h5, h6⟩; first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl h6)
  all_goals
    simp only [exec, adc, cmp, accOp, setA, setX, setY, modP, wr, flag, getTa,
      StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
      bindId, pureId, rd_run_pc, rawWrite_pc, hpush, hpull, hrmw]

private theorem postFetch_addr_pc_v3 (md : Mode) (n : Nes) :
    ((addr md).run (fetch.run n).2).2.pc = n.pc + modeLength md := by
  let P : ∀ {β}, Nat → M β → Prop := fun k m => ∀ u, (m.run u).2.pc = u.pc + UInt16.ofNat k
  have hb : ∀ {β γ} {k1 k2} {m : M β} {g : β → M γ}, P k1 m → (∀ x, P k2 (g x)) → P (k1 + k2) (m >>= g) := by
    intro β γ k1 k2 m g hm hg u
    have hstep := (hg (m.run u).1 (m.run u).2).trans (congrArg (· + UInt16.ofNat k2) (hm u))
    change ((g (m.run u).1).run (m.run u).2).2.pc = _
    rw [hstep, UInt16.add_assoc]; congr 1
    apply UInt16.toNat.inj; rw [UInt16.toNat_add]; change ((k1 % 65536) + (k2 % 65536)) % 65536 = (k1 + k2) % 65536; omega
  have hb0 : ∀ {β γ} {k} {m : M β} {g : β → M γ}, P k m → (∀ x, P 0 (g x)) → P k (m >>= g) :=
    fun hm hg => by simpa only [Nat.add_zero] using hb hm hg
  have hbL : ∀ {β γ} {k} {m : M β} {g : β → M γ}, P 0 m → (∀ x, P k (g x)) → P k (m >>= g) :=
    fun hm hg => by simpa only [Nat.zero_add] using hb hm hg
  have hp0 : ∀ {β} (x : β), P 0 (pure x) := fun _ u => (UInt16.add_zero u.pc).symm
  have hgt : P 0 getTa := fun u => (UInt16.add_zero u.pc).symm
  have hget : P 0 get := fun u => (UInt16.add_zero u.pc).symm
  have hrd' : ∀ a, P 0 (rd a) := fun a u => (rd_run_pc u a).trans (UInt16.add_zero u.pc).symm
  have hrm' : ∀ v, P 0 (setRm v) := fun _ u => (UInt16.add_zero u.pc).symm
  have hta' : ∀ v, P 0 (setTa v) := fun _ u => (UInt16.add_zero u.pc).symm
  have hf' : P 1 fetch := fun u => by rw [fetch_run_pc]; rfl
  have hrdM : ∀ a, P 0 (rdM a) := fun a => hb0 (hrd' a) hrm'
  have hmAbw : P 2 mAbw := hb hf' fun _ => hb hf' fun _ => hta' _
  have hmAbs : ∀ i fix, P 2 (mAbsIdx i fix) := fun i fix =>
    hb hf' fun lo => hb0 hf' fun hi => hbL (hrdM _) fun _ => by
      by_cases h1 : ((lo.toUInt16 + i.toUInt16) &&& 0xFF00 != 0) = true
      · rw [ite_eq_left h1]; exact hb0 (hta' _) fun _ => by
          cases fix
          · exact hp0 ()
          · exact hrdM _
      · rw [ite_eq_right h1]; exact hta' _
  have hmIxw : P 1 mIxw :=
    hb0 hf' fun _ => hbL (hrdM _) fun _ => hbL hget fun _ => hbL (hrd' _) fun _ => hbL (hrd' _) fun _ => hta' _
  have hmIy : ∀ fix, P 1 (mIy fix) := fun fix =>
    hb0 hf' fun _ => hbL (hrd' _) fun lo => hbL hget fun st => hbL (hrd' _) fun _ => hbL (hrdM _) fun _ => by
      by_cases h1 : ((lo.toUInt16 + st.y.toUInt16) &&& 0xFF00 != 0) = true
      · rw [ite_eq_left h1]; exact hb0 (hta' _) fun _ => by
          cases fix
          · exact hp0 ()
          · exact hrdM _
      · rw [ite_eq_right h1]; exact hta' _
  have hmZi : ∀ i, P 1 (mZi i) := fun i => hb0 hf' fun _ => hbL (hrdM _) fun _ => hta' _
  have hpc_step : ∀ {β} (m : M β) (k : Nat), P k m → ∀ u, (m.run u).2.pc = u.pc + UInt16.ofNat k :=
    fun _ _ h => h
  have hcast : ∀ {k} {m : M Unit}, P k m → UInt16.ofNat (1 + k) = modeLength md →
      (m.run (fetch.run n).2).2.pc = n.pc + modeLength md := by
    intro k m hm hlen
    have := hpc_step m k hm (fetch.run n).2
    rw [this, fetch_run_pc, UInt16.add_assoc, ← hlen]; congr 1
    apply UInt16.toNat.inj; rw [UInt16.toNat_add]; change (1 + k % 65536) % 65536 = (1 + k) % 65536; omega
  cases md
  case imp => exact hcast (hbL hget fun _ => hrdM _) rfl
  case acc => exact hcast (hbL hget fun _ => hrdM _) rfl
  case imm => exact hcast (hb0 hf' hrm') rfl
  case abw => exact hcast hmAbw rfl
  case abr => exact hcast (hb0 hmAbw fun _ => hbL hgt hrdM) rfl
  case axr => exact hcast (hbL hget fun _ => hmAbs _ _) rfl
  case axw => exact hcast (hbL hget fun _ => hmAbs _ _) rfl
  case axm => exact hcast (hbL hget fun _ => hb0 (hmAbs _ _) fun _ => hbL hgt hrdM) rfl
  case ayr => exact hcast (hbL hget fun _ => hmAbs _ _) rfl
  case ayw => exact hcast (hbL hget fun _ => hmAbs _ _) rfl
  case aym => exact hcast (hbL hget fun _ => hb0 (hmAbs _ _) fun _ => hbL hgt hrdM) rfl
  case ixw => dsimp only [addr]; exact hcast hmIxw rfl
  case ixr => dsimp only [addr]; exact hcast (hb0 hmIxw fun _ => hbL hgt hrdM) rfl
  case iyr => dsimp only [addr]; exact hcast (hmIy _) rfl
  case iyw => dsimp only [addr]; exact hcast (hmIy _) rfl
  case iym => dsimp only [addr]; exact hcast (hb0 (hmIy _) fun _ => hbL hgt hrdM) rfl
  case zpw => exact hcast (hb0 hf' fun _ => hta' _) rfl
  case zpr => exact hcast (hb0 hf' fun _ => hb0 (hta' _) fun _ => hbL hgt hrdM) rfl
  case zxw => exact hcast (hbL hget fun _ => hmZi _) rfl
  case zxr => exact hcast (hbL hget fun _ => hb0 (hmZi _) fun _ => hbL hgt hrdM) rfl
  case zyw => exact hcast (hbL hget fun _ => hmZi _) rfl
  case zyr => exact hcast (hbL hget fun _ => hb0 (hmZi _) fun _ => hbL hgt hrdM) rfl
  case rel => exact hcast (hb0 hf' fun _ => hta' _) rfl
  case ind => exact hcast (hb hf' fun _ => hb0 hf' fun _ => hbL (hrd' _) fun _ => hbL (hrd' _) fun _ => hta' _) rfl

private theorem postFetch_addr_rel_ta_v3 (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hend : n.pc.toNat + 2 ≤ 0x10000) :
    ((addr .rel).run (fetch.run n).2).2.ta = signExtend (romByteAt (n.pc + 1)) := by
  have hs0 := fetch_run_pc n; have hs0p := fetch_run_prg n
  dsimp [addr]
  simp only [StateT.run_modify, setTa]
  have hge1 : n.pc + 1 ≥ 0x8000 := by
    have h0 := UInt16.le_iff_toNat_le.mp hpc
    have h1 : (n.pc + 1).toNat = (n.pc.toNat + 1) % 65536 := UInt16.toNat_add n.pc 1
    exact UInt16.le_iff_toNat_le.mpr (by rw [h1]; omega)
  rw [fetch_eq_romByteAt _ (by rw [hs0]; exact hge1) (hs0p.trans hprg), hs0]; rfl

private theorem s2_branch_succs (n : Nes) (h : StackInv n) (mn : Mn) (fl : UInt8 × Bool)
    (hbf : branchFlag mn = some fl) (hmn : staticMn n.pc = mn) (hmd : staticMode n.pc = .rel) :
    let s2 := ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2
    s2.pc ∈ directStaticSuccs n.pc ∧
    s2.a = n.a ∧ s2.x = n.x ∧ s2.y = n.y ∧ s2.p = n.p ∧ s2.ram = n.ram ∧ s2.s = n.s ∧
    s2.pc = (if BranchCond mn n.p then n.pc + 2 + signExtend (romByteAt (n.pc + 1)) else n.pc + 2) := by
  intro s2
  have hpc_rom := stackInv_pc_rom n h
  have hend := stackInv_pc_end_lt n h
  have h1 := s2_addr_fetch_regs n
  obtain ⟨s1, hs1⟩ : ∃ x, ((addr .rel).run (fetch.run n).2).2 = x := ⟨_, rfl⟩
  have hs1_eq : ((addr (staticMode n.pc)).run (fetch.run n).2).2 = s1 := by rw [hmd, hs1]
  have hs1_pc : s1.pc = n.pc + 2 := by
    rw [← hs1]; have := postFetch_addr_pc_v3 .rel n; rw [show modeLength .rel = 2 by rfl] at this; exact this
  have hs1_ta : s1.ta = signExtend (romByteAt (n.pc + 1)) := by
    rw [← hs1]
    exact postFetch_addr_rel_ta_v3 n h.1 hpc_rom (by have := hend; simp [hmd, modeLength] at this; omega)
  have hs1_r : s1.a = n.a ∧ s1.x = n.x ∧ s1.y = n.y ∧ s1.p = n.p ∧ s1.ram = n.ram ∧ s1.s = n.s := by
    rw [← hs1_eq]; exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.1, h1.2.2.2.2.2.1⟩
  have hexec : ∀ (c : Bool) (t : Nes), ((branch c).run t).2.pc = (if c then t.pc + t.ta else t.pc) ∧
      ((branch c).run t).2.a = t.a ∧ ((branch c).run t).2.x = t.x ∧ ((branch c).run t).2.y = t.y ∧
      ((branch c).run t).2.p = t.p ∧ ((branch c).run t).2.ram = t.ram ∧ ((branch c).run t).2.s = t.s := by
    intro c t
    refine ⟨?_, branch_preserves Nes.a rd_run_a (fun _ _ => rfl) c t,
      branch_preserves Nes.x rd_run_x (fun _ _ => rfl) c t,
      branch_preserves Nes.y rd_run_y (fun _ _ => rfl) c t,
      branch_preserves Nes.p rd_run_p (fun _ _ => rfl) c t,
      branch_preserves Nes.ram rd_run_ram (fun _ _ => rfl) c t,
      branch_preserves Nes.s rd_run_s (fun _ _ => rfl) c t⟩
    have hbind : ∀ {β γ} (m : M β) (g : β → M γ) u, ((m >>= g).run u).2.pc = ((g (m.run u).1).run (m.run u).2).2.pc :=
      fun _ _ _ => rfl
    dsimp only [branch]; cases c
    · rfl
    · have hget_r : ∀ (g : Nes → M Unit) u, ((get >>= g).run u).2.pc = ((g u).run u).2.pc := fun _ _ => rfl
      have hgt_r : ∀ (g : UInt16 → M Unit) u, ((getTa >>= g).run u).2.pc = ((g u.ta).run u).2.pc := fun _ _ => rfl
      rw [ite_eq_left rfl, hget_r, hbind, hgt_r]
      have hta_rd : ((rd t.pc).run t).2.ta = t.ta := rd_run_ta t t.pc
      rw [hta_rd]
      by_cases hcr : t.ta + t.pc &&& 0xFF00 != t.pc &&& 0xFF00
      · rw [ite_eq_left hcr, hbind]; exact UInt16.add_comm t.ta t.pc
      · rw [ite_eq_right hcr]; exact UInt16.add_comm t.ta t.pc
  have hcond_eq : s2.pc = (if BranchCond mn n.p then n.pc + 2 + signExtend (romByteAt (n.pc + 1)) else n.pc + 2) ∧
      s2.a = n.a ∧ s2.x = n.x ∧ s2.y = n.y ∧ s2.p = n.p ∧ s2.ram = n.ram ∧ s2.s = n.s := by
    have heq_s2 : s2 = ((exec mn).run s1).2 := by dsimp [s2]; rw [hmn, hs1_eq]
    rw [heq_s2]
    cases mn <;> simp only [branchFlag] at hbf <;> try cases hbf
    all_goals
      simp only [exec, flag, StateT.run_bind, StateT.run_get, StateT.run_pure, bindId, pureId,
        BranchCond, hs1_r.2.2.2.1]
    · have hb := hexec (!(n.p &&& Flag.C != 0)) s1
      rw [hs1_pc, hs1_ta, hs1_r.1, hs1_r.2.1, hs1_r.2.2.1, hs1_r.2.2.2.1, hs1_r.2.2.2.2.1, hs1_r.2.2.2.2.2] at hb; exact hb
    · have hb := hexec (n.p &&& Flag.C != 0) s1
      rw [hs1_pc, hs1_ta, hs1_r.1, hs1_r.2.1, hs1_r.2.2.1, hs1_r.2.2.2.1, hs1_r.2.2.2.2.1, hs1_r.2.2.2.2.2] at hb; exact hb
    · have hb := hexec (n.p &&& Flag.Z != 0) s1
      rw [hs1_pc, hs1_ta, hs1_r.1, hs1_r.2.1, hs1_r.2.2.1, hs1_r.2.2.2.1, hs1_r.2.2.2.2.1, hs1_r.2.2.2.2.2] at hb; exact hb
    · have hb := hexec (n.p &&& Flag.N != 0) s1
      rw [hs1_pc, hs1_ta, hs1_r.1, hs1_r.2.1, hs1_r.2.2.1, hs1_r.2.2.2.1, hs1_r.2.2.2.2.1, hs1_r.2.2.2.2.2] at hb; exact hb
    · have hb := hexec (!(n.p &&& Flag.Z != 0)) s1
      rw [hs1_pc, hs1_ta, hs1_r.1, hs1_r.2.1, hs1_r.2.2.1, hs1_r.2.2.2.1, hs1_r.2.2.2.2.1, hs1_r.2.2.2.2.2] at hb; exact hb
    · have hb := hexec (!(n.p &&& Flag.N != 0)) s1
      rw [hs1_pc, hs1_ta, hs1_r.1, hs1_r.2.1, hs1_r.2.2.1, hs1_r.2.2.2.1, hs1_r.2.2.2.2.1, hs1_r.2.2.2.2.2] at hb; exact hb
    · have hb := hexec (!(n.p &&& Flag.V != 0)) s1
      rw [hs1_pc, hs1_ta, hs1_r.1, hs1_r.2.1, hs1_r.2.2.1, hs1_r.2.2.2.1, hs1_r.2.2.2.2.1, hs1_r.2.2.2.2.2] at hb; exact hb
    · have hb := hexec (n.p &&& Flag.V != 0) s1
      rw [hs1_pc, hs1_ta, hs1_r.1, hs1_r.2.1, hs1_r.2.2.1, hs1_r.2.2.2.1, hs1_r.2.2.2.2.1, hs1_r.2.2.2.2.2] at hb; exact hb
  have hmem : s2.pc ∈ directStaticSuccs n.pc := by
    rw [hcond_eq.1]
    dsimp [directStaticSuccs]; rw [hmn, hbf, hmd, show modeLength .rel = 2 by rfl]
    by_cases hc : BranchCond mn n.p = true <;> simp [hc]
  exact ⟨hmem, hcond_eq.2.1, hcond_eq.2.2.1, hcond_eq.2.2.2.1, hcond_eq.2.2.2.2.1,
    hcond_eq.2.2.2.2.2.1, hcond_eq.2.2.2.2.2.2, hcond_eq.1⟩

private theorem s2_exact_pc (n : Nes) (h : StackInv n) :
    let s2 := ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2
    (staticMn n.pc = .JMP → staticMode n.pc = .abw → s2.pc = romWordAt (n.pc + 1)) ∧
    (staticMn n.pc = .JMP → staticMode n.pc = .ind → s2.pc = ramWordAt n.ram (romWordAt (n.pc + 1)).toNat) ∧
    (staticMn n.pc = .JSR → s2.pc = romWordAt (n.pc + 1)) ∧
    (branchFlag (staticMn n.pc) = none → staticMn n.pc ≠ .JSR → staticMn n.pc ≠ .JMP →
      staticMn n.pc ≠ .RTS → staticMn n.pc ≠ .RTI → staticMn n.pc ≠ .BRK → staticMn n.pc ≠ .JAM →
      s2.pc = n.pc + modeLength (staticMode n.pc)) := by
  intro s2
  have hpc_rom := stackInv_pc_rom n h
  have hend := stackInv_pc_end_lt n h
  have hsz := h.2.1
  have hprg := h.1
  have hoff : OfficialMn (staticMn n.pc) = true := by
    have ho := stackInv_official n h; rw [fetch_eq_romByteAt n hpc_rom hprg] at ho; exact ho
  refine ⟨fun hmn hmd => ?_, fun hmn hmd => ?_, fun hmn => ?_, fun hbf h1 h2 h3 h4 h5 h6 => ?_⟩
  · dsimp [s2]; rw [hmn, hmd]
    change (((addr .abw).run (fetch.run n).2).2).ta = romWordAt (n.pc + 1)
    exact postFetch_addr_abw_ta n hprg hpc_rom (by simpa [hmd] using hend)
  · dsimp [s2]; rw [hmn, hmd]
    change (((addr .ind).run (fetch.run n).2).2).ta = ramWordAt n.ram (romWordAt (n.pc + 1)).toNat
    have h8e : n.pc = 0x8E16 := by
      rcases h.2.2.2.2.2 with ⟨k, d, ct, fs, hwf, _, _⟩
      exact (s2_cfg_props n.pc k d hwf.1 hwf.2.1).2.1 hmn hmd
    rw [h8e]
    have hb1 : romByteAt (0x8E16 + 1) = 0x06 := by native_decide
    have hb2 : romByteAt (0x8E16 + 1 + 1) = 0x00 := by native_decide
    have hpw : romWordAt (0x8E16 + 1) = 0x0006 := by native_decide
    have hs0 := fetch_run_pc n; have hs0p := fetch_run_prg n; have hs0r := fetch_run_ram n
    simp only [addr, StateT.run_bind, bindId, setTa]
    rw [fetch_eq_romByteAt _ (by rw [hs0, h8e]; decide) (hs0p.trans hprg), hs0, h8e, hb1,
        fetch_eq_romByteAt _ (by rw [fetch_run_pc, hs0, h8e]; decide) (by rw [fetch_run_prg, hs0p, hprg]),
        fetch_run_pc, hs0, h8e, hb2, hpw]
    have hp_eq : ((0x06 : UInt8).toUInt16 ||| ((0x00 : UInt8).toUInt16 <<< 8)) = 0x0006 := by decide
    simp only [rd, StateT.run_modifyGet, pureId, hp_eq,
      show ((0x0006 : UInt16) &&& 0xFF == 0xFF) = false by decide, Bool.false_eq_true, ite_false,
      show (0x0006 : UInt16) + 1 = 0x0007 by decide]
    rw [busRead_ram_val _ 0x0006 (by decide), busRead_ram_val _ 0x0007 (by decide), busRead_ram,
        fetch_run_ram, fetch_run_ram, hs0r,
        show ((0x0006 : UInt16) &&& 0x7FF).toNat = 6 by decide,
        show ((0x0007 : UInt16) &&& 0x7FF).toNat = 7 by decide]
    rfl
  · have hmd : staticMode n.pc = .abw := by
      have hc : (shapeTable.toList.all fun e =>
        if e.2.1 ≤ 2 && staticMn e.1 == .JSR then staticMode e.1 == .abw else true) = true := by
        native_decide
      rcases h.2.2.2.2.2 with ⟨k, d, _, _, hwf, _, _⟩
      have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
      dsimp only at hh
      rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, mn_beq_JSR]; exact ⟨hwf.2.1, hmn⟩)] at hh
      cases hm : staticMode n.pc <;> rw [hm] at hh <;> first | rfl | exact absurd hh (by decide)
    dsimp [s2]; rw [hmn, hmd]
    have hta : (((addr .abw).run (fetch.run n).2).2).ta = romWordAt (n.pc + 1) :=
      postFetch_addr_abw_ta n hprg hpc_rom (by simpa [hmd] using hend)
    change ((exec .JSR).run ((addr .abw).run (fetch.run n).2).2).2.pc = _
    dsimp [exec]; simp only [StateT.run_bind, StateT.run_modify, StateT.run_modifyGet,
      bindId, pureId, push, wr, rd, rawWrite_ta, busRead_ta]
    exact hta
  · dsimp [s2]
    rw [exec_pc_eq_of_nonctrl (staticMn n.pc) hoff ⟨hbf, h1, h2, h3, h4, h5, h6⟩]
    exact postFetch_addr_pc_v3 (staticMode n.pc) n

private theorem s2_rts_from_frame (n : Nes) (_h : StackInv n) (hmn : staticMn n.pc = .RTS)
    {k d : UInt8} {ct : List UInt8} {fs : List Frame}
    (hwf : FramesWF n n.pc k d ct fs)
    (hsm : StackMatches n.ram n.s (ct ++ fs.flatMap Frame.bytes)) :
    ∃ ret ck cd cts rest,
      fs = Frame.call ret ck cd cts :: rest ∧
      shapeAt ret = some (ck, cd) ∧
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.pc = ret ∧
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.s = n.s + 2 ∧
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.ram = n.ram ∧
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.p = n.p ∧
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.y = n.y ∧
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.a = n.a ∧
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.x = n.x := by
  have hcert := bdf6ClosureCert_true; dsimp only [checkBdf6Closure] at hcert
  simp only [Bool.and_eq_true] at hcert
  have hrts_sh : shapeAt n.pc = some (1, 2) := by
    have hh := List.all_eq_true.mp hcert.2 (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
    dsimp only at hh; rw [ite_eq_left hwf.2.1] at hh
    simp only [Bool.and_eq_true] at hh
    have hr := hh.2; rw [ite_eq_left (mn_beq_RTS.mpr hmn)] at hr; exact beq_iff_eq.mp hr
  have hkd : k = 1 ∧ d = 2 := Prod.mk.inj (Option.some.inj (hwf.1.symm.trans hrts_sh))
  rcases hkd with ⟨rfl, rfl⟩
  have hnje : inJumpEngine n.pc = false := by
    have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && staticMn e.1 == .RTS then !inJumpEngine e.1 else true) = true := by
      native_decide
    have hh := List.all_eq_true.mp hc (n.pc, 1, 2) (shapeAt_mem_shapeTable hwf.1)
    dsimp only at hh
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, mn_beq_RTS]; exact ⟨by decide, hmn⟩)] at hh
    cases hje : inJumpEngine n.pc
    · rfl
    · rw [hje] at hh; cases hh
  have htw := hwf.2.2; rw [hnje, ite_eq_right Bool.false_ne_true] at htw
  cases fs with
  | nil => simp [FramesTailWF] at htw
  | cons fr rest =>
    cases fr with
    | disp _ _ _ _ => simp [FramesTailWF] at htw
    | nmi _ _ _ _ _ => simp [FramesTailWF] at htw
    | call ret ck cd cts =>
      dsimp [FramesTailWF] at htw
      have hct : ct = [] := by
        cases ct with
        | nil => rfl
        | cons _ _ => have := htw.1; simp at this
      subst hct
      simp only [List.nil_append, List.flatMap_cons, Frame.bytes, List.cons_append, StackMatches] at hsm
      have hlo : n.ram.get! (stackAddr (n.s + 1) &&& 0x7FF).toNat = (ret - 1).toUInt8 := hsm.1
      have hhi : n.ram.get! (stackAddr (n.s + 1 + 1) &&& 0x7FF).toNat = ((ret - 1) >>> 8).toUInt8 := hsm.2.1
      have hmd : staticMode n.pc = .imp := by
        have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && staticMn e.1 == .RTS then staticMode e.1 == .imp else true) = true := by
          native_decide
        have hh := List.all_eq_true.mp hc (n.pc, 1, 2) (shapeAt_mem_shapeTable hwf.1)
        dsimp only at hh; rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, mn_beq_RTS]; exact ⟨by decide, hmn⟩)] at hh
        cases hm : staticMode n.pc <;> rw [hm] at hh <;> first | rfl | exact absurd hh (by decide)
      have h1 := s2_addr_fetch_regs n
      obtain ⟨s1, hs1⟩ : ∃ x, ((addr (staticMode n.pc)).run (fetch.run n).2).2 = x := ⟨_, rfl⟩
      have hs1r : s1.ram = n.ram ∧ s1.s = n.s ∧ s1.p = n.p ∧ s1.y = n.y ∧ s1.a = n.a ∧ s1.x = n.x := by
        rw [← hs1]; exact ⟨h1.1, h1.2.2.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.1, h1.2.1, h1.2.2.1⟩
      have hs_lt : ∀ u : UInt8, ((0x100 : UInt16) ||| u.toUInt16) < 0x2000 := fun u =>
        (ModeStep.u8_stack_arith u).2.2.1
      have hbr : ∀ (t : Nes) (u : UInt8), (busRead t (0x100 ||| u.toUInt16)).2 =
          t.ram.get! (stackAddr u &&& 0x7FF).toNat := fun t u => busRead_ram_val t _ (hs_lt u)
      refine ⟨ret, ck, cd, cts, rest, rfl, htw.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        rw [hmn, hs1]; dsimp [exec]
        simp only [pullS, rd, StateT.run_modifyGet, pureId, hbr, busRead_ram, busRead_s, busRead_p, busRead_y, busRead_a, busRead_x, hs1r]
      · have hrec : ((ret - 1).toUInt8.toUInt16 ||| (((ret - 1) >>> 8).toUInt8.toUInt16 <<< 8)) = ret - 1 := by
          apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
            UInt8.toBitVec_toUInt16, UInt16.toBitVec_toUInt8, BitVec.getLsbD_or,
            BitVec.getLsbD_setWidth]
          by_cases h8 : i < 8
          · simp [h8, hi]
          · simp [h8, hi, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
        rw [hlo, hhi, hrec]; simp
      · exact UInt8.add_assoc n.s 1 1

/-! ## Section 5: Direct Single-Tick Preservation of All 6 Folded Invariants -/

private theorem exec_preserves_regs_nonmod (n : Nes) (h : StackInv n) :
    let s2 := ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2
    (writesMemMn (staticMn n.pc) = false →
      staticMn n.pc ≠ .JSR → staticMn n.pc ≠ .PHA → staticMn n.pc ≠ .PHP → staticMn n.pc ≠ .BRK →
      s2.ram = n.ram) ∧
    (staticMn n.pc ≠ .DEX → staticMn n.pc ≠ .LDX → staticMn n.pc ≠ .TAX →
      staticMn n.pc ≠ .TSX → staticMn n.pc ≠ .INX → staticMn n.pc ≠ .BRK →
      s2.x = n.x) := by
  intro s2
  have hoff : OfficialMn (staticMn n.pc) = true := by
    have ho := stackInv_official n h; rw [fetch_eq_romByteAt n (stackInv_pc_rom n h) h.1] at ho; exact ho
  have h1 := s2_addr_fetch_regs n
  exact ⟨fun hnw h1' h2' h3' h4' =>
      (exec_ram_eq_of_nowr (staticMn n.pc) hoff hnw ⟨h1', h2', h3', h4'⟩ _).trans h1.1,
    fun h1' h2' h3' h4' h5' h6' =>
      (exec_x_eq_of_nomodX (staticMn n.pc) hoff ⟨h1', h2', h3', h4', h5', h6'⟩ _).trans h1.2.2.1⟩


private theorem exec_y_eq_of_nomodY (mn : Mn) (hoff : OfficialMn mn = true)
    (hny : mn ≠ .DEY ∧ mn ≠ .LDY ∧ mn ≠ .TAY ∧ mn ≠ .INY ∧ mn ≠ .BRK) (s : Nes) :
    ((exec mn).run s).2.y = s.y := by
  have hpull : ∀ t, (pullS.run t).2.y = t.y := fun _ => rfl
  have hbr : ∀ c t, ((branch c).run t).2.y = t.y := branch_preserves Nes.y rd_run_y (fun _ _ => rfl)
  have hrmw : ∀ f t, ((rmw f).run t).2.y = t.y := fun f t => by
    rw [rmw]
    simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
      getTa, wr, flag, bindId, pureId, rawWrite_y]
    cases f t.rm _ with
    | mk r cf =>
      cases cf <;> simp only [StateT.run_modify, modP, setRm, pureId, rawWrite_y]
  have hpush : ∀ v t, ((push v).run t).2.y = t.y := fun v t => by
    change (rawWrite { t with s := t.s - 1 } (stackAddr t.s) v).y = t.y; exact rawWrite_y _ _ _
  cases mn <;> simp only [OfficialMn] at hoff <;> try exact absurd hoff (by decide)
  all_goals try (rcases hny with ⟨h1, h2, h3, h4, h5⟩; first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | exact absurd rfl h5)
  all_goals
    simp only [exec, adc, cmp, accOp, setA, setX, modP, wr, flag, getTa,
      StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
      bindId, pureId, rd_run_y, rawWrite_y, hpush, hpull, hbr, hrmw]

private theorem exec_a_eq_of_nomodA (mn : Mn) (hoff : OfficialMn mn = true)
    (hna : mn ≠ .LDA ∧ mn ≠ .ADC ∧ mn ≠ .SBC ∧ mn ≠ .AND ∧ mn ≠ .ORA ∧ mn ≠ .EOR ∧
           mn ≠ .AAL ∧ mn ≠ .LAR ∧ mn ≠ .RAL ∧ mn ≠ .RAR ∧ mn ≠ .PLA ∧ mn ≠ .TXA ∧ mn ≠ .TYA) (s : Nes) :
    ((exec mn).run s).2.a = s.a := by
  have hpull : ∀ t, (pullS.run t).2.a = t.a := fun _ => rfl
  have hbr : ∀ c t, ((branch c).run t).2.a = t.a := branch_preserves Nes.a rd_run_a (fun _ _ => rfl)
  have hrmw : ∀ f t, ((rmw f).run t).2.a = t.a := fun f t => by
    rw [rmw]
    simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
      getTa, wr, flag, bindId, pureId, rawWrite_a]
    cases f t.rm _ with
    | mk r cf =>
      cases cf <;> simp only [StateT.run_modify, modP, setRm, pureId, rawWrite_a]
  have hpush : ∀ v t, ((push v).run t).2.a = t.a := fun v t => by
    change (rawWrite { t with s := t.s - 1 } (stackAddr t.s) v).a = t.a; exact rawWrite_a _ _ _
  have hbrk_case : ((exec .BRK).run s).2.a = s.a := by
    let P : ∀ {α}, M α → Prop := fun m => ∀ x : Nes, (m.run x).2.a = x.a
    have hb : ∀ {α β} {m1 : M α} {m2 : α → M β}, P m1 → (∀ v, P (m2 v)) → P (m1 >>= m2) :=
      fun h1 h2 x => by rw [StateT.run_bind]; exact (h2 _ _).trans (h1 x)
    have hbr : P (exec .BRK) := by
      dsimp only [exec]
      refine hb (fun _ => rfl) fun _ => hb (fun _ => rfl) fun _ => hb (fun _ => rfl) fun _ => hb (hpush _) fun _ => hb (hpush _) fun _ =>
        hb (fun _ => rfl) fun _ => hb (fun _ => rfl) fun _ => hb (fun _ => rfl) fun _ => hb (hpush _) fun _ =>
        hb (fun _ => rfl) fun _ => hb (fun x => rd_run_a x _) fun _ => hb (fun x => rd_run_a x _) fun _ => fun _ => rfl
    exact hbr s
  by_cases hbr_m : mn = .BRK
  · rw [hbr_m]; exact hbrk_case
  cases mn <;> simp only [OfficialMn] at hoff <;> try exact absurd hoff (by decide)
  all_goals try exact absurd rfl hbr_m
  all_goals try (first
    | exact absurd rfl hna.1 | exact absurd rfl hna.2.1 | exact absurd rfl hna.2.2.1
    | exact absurd rfl hna.2.2.2.1 | exact absurd rfl hna.2.2.2.2.1 | exact absurd rfl hna.2.2.2.2.2.1
    | exact absurd rfl hna.2.2.2.2.2.2.1 | exact absurd rfl hna.2.2.2.2.2.2.2.1
    | exact absurd rfl hna.2.2.2.2.2.2.2.2.1 | exact absurd rfl hna.2.2.2.2.2.2.2.2.2.1
    | exact absurd rfl hna.2.2.2.2.2.2.2.2.2.2.1 | exact absurd rfl hna.2.2.2.2.2.2.2.2.2.2.2.1
    | exact absurd rfl hna.2.2.2.2.2.2.2.2.2.2.2.2)
  all_goals
    simp only [exec, cmp, setX, setY, modP, wr, flag, getTa,
      StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
      bindId, pureId, rd_run_a, rawWrite_a, hpush, hpull, hbr, hrmw]

private theorem exec_s_eq_of_nomodS (mn : Mn) (hoff : OfficialMn mn = true)
    (hns : mn ≠ .JSR ∧ mn ≠ .RTS ∧ mn ≠ .RTI ∧ mn ≠ .BRK ∧ mn ≠ .PHA ∧ mn ≠ .PHP ∧
           mn ≠ .PLA ∧ mn ≠ .PLP ∧ mn ≠ .TXS) (s : Nes) :
    ((exec mn).run s).2.s = s.s := by
  have hbr : ∀ c t, ((branch c).run t).2.s = t.s := branch_preserves Nes.s rd_run_s (fun _ _ => rfl)
  have hrmw : ∀ f t, ((rmw f).run t).2.s = t.s := fun f t => by
    rw [rmw]
    simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
      getTa, wr, flag, bindId, pureId, rawWrite_s]
    cases f t.rm _ with
    | mk r cf =>
      cases cf <;> simp only [StateT.run_modify, modP, setRm, pureId, rawWrite_s]
  cases mn <;> simp only [OfficialMn] at hoff <;> try exact absurd hoff (by decide)
  all_goals try (first
    | exact absurd rfl hns.1 | exact absurd rfl hns.2.1 | exact absurd rfl hns.2.2.1
    | exact absurd rfl hns.2.2.2.1 | exact absurd rfl hns.2.2.2.2.1 | exact absurd rfl hns.2.2.2.2.2.1
    | exact absurd rfl hns.2.2.2.2.2.2.1 | exact absurd rfl hns.2.2.2.2.2.2.2.1
    | exact absurd rfl hns.2.2.2.2.2.2.2.2)
  all_goals
    simp only [exec, adc, cmp, accOp, setA, setX, setY, modP, wr, flag, getTa,
      StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
      bindId, pureId, rawWrite_s, hbr, hrmw]

private theorem u16_lo_hi_add (a b : UInt8) :
    (a.toUInt16 ||| (b.toUInt16 <<< 8)).toNat = a.toNat + b.toNat * 256 := by
  have hd : a.toUInt16 ||| (b.toUInt16 <<< 8) = a.toUInt16 + (b.toUInt16 <<< 8) := by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq
    have hdisj : a.toUInt16.toBitVec &&& (b.toUInt16 <<< 8).toBitVec = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16, BitVec.getLsbD_setWidth]
      by_cases h8 : i < 8
      · simp [h8]
      · have hz : a.toBitVec.getLsbD i = false := by
          rw [BitVec.getLsbD, UInt8.toNat_toBitVec]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [h8, hz]
    have hor := BitVec.add_eq_or_of_and_eq_zero _ _ hdisj
    intro i hi; simpa [UInt16.toBitVec_or, UInt16.toBitVec_add] using congrArg (fun bv => bv.getLsbD i) hor.symm
  rw [hd, UInt16.toNat_add, UInt16.toNat_shiftLeft]
  have ha := a.toNat_lt; have hb := b.toNat_lt
  change (a.toNat + (b.toNat <<< 8) % 65536) % 65536 = _
  rw [Nat.shiftLeft_eq]; omega

private theorem idx_addr_eq (lo hi y : UInt8) :
    let tr : UInt16 := lo.toUInt16 + y.toUInt16
    let ta : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
    (if tr &&& 0xFF00 != 0 then ta + 0x100 else ta) =
      (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + y.toUInt16 := by
  dsimp only
  have hlo := lo.toNat_lt; have hhi := hi.toNat_lt; have hy := y.toNat_lt
  have htr : (lo.toUInt16 + y.toUInt16).toNat = lo.toNat + y.toNat := by
    rw [UInt16.toNat_add]; change (lo.toNat + y.toNat) % 65536 = _; omega
  have hlow : ((lo.toUInt16 + y.toUInt16) &&& 0xFF) = (lo + y).toUInt16 := by
    apply UInt16.toNat.inj; rw [UInt16.toNat_and, htr]
    change (lo.toNat + y.toNat) &&& 255 = (lo.toNat + y.toNat) % 256
    rw [Nat.and_two_pow_sub_one_eq_mod _ 8]
  have hta_val : (((lo.toUInt16 + y.toUInt16) &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)).toNat =
      (lo.toNat + y.toNat) % 256 + hi.toNat * 256 := by
    rw [hlow, u16_lo_hi_add, UInt8.toNat_add]
  have hw := u16_lo_hi_add lo hi
  by_cases hcarry : lo.toNat + y.toNat < 256
  · have hfl : ((lo.toUInt16 + y.toUInt16) &&& 0xFF00 != 0) = false := by
      cases hb : ((lo.toUInt16 + y.toUInt16) &&& 0xFF00 != 0)
      · rfl
      · exfalso; have hne := bne_iff_ne.mp hb; apply hne; apply UInt16.toNat.inj; rw [UInt16.toNat_and, htr]
        change (lo.toNat + y.toNat) &&& 65280 = 0
        apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases h8 : i < 8
        · have : Nat.testBit 65280 i = false := by
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          simp [this]
        · have : Nat.testBit (lo.toNat + y.toNat) i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show lo.toNat + y.toNat < 2 ^ 8 by omega)
              (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [this]
    rw [hfl, ite_eq_right Bool.false_ne_true]; apply UInt16.toNat.inj
    rw [hta_val, UInt16.toNat_add, hw]
    change (lo.toNat + y.toNat) % 256 + hi.toNat * 256 = (lo.toNat + hi.toNat * 256 + y.toNat) % 65536; omega
  · have htr1 : ((lo.toUInt16 + y.toUInt16) &&& 0xFF00 != 0) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro hz; have h1 := congrArg UInt16.toNat hz; rw [UInt16.toNat_and, htr] at h1
      change (lo.toNat + y.toNat) &&& 65280 = 0 at h1
      have hbt := congrArg (fun x => Nat.testBit x 8) h1
      rw [Nat.testBit_and, Nat.zero_testBit] at hbt
      have h256 : Nat.testBit 65280 8 = true := by decide
      have hsum : Nat.testBit (lo.toNat + y.toNat) 8 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
      rw [h256, hsum] at hbt; cases hbt
    rw [htr1, ite_eq_left rfl]; apply UInt16.toNat.inj
    rw [UInt16.toNat_add, hta_val, UInt16.toNat_add, hw]
    change (((lo.toNat + y.toNat) % 256 + hi.toNat * 256) + 256) % 65536 = (lo.toNat + hi.toNat * 256 + y.toNat) % 65536
    omega

private theorem s2_imm_rm (n : Nes) (h : StackInv n) (hmd : staticMode n.pc = .imm) :
    ((addr (staticMode n.pc)).run (fetch.run n).2).2.rm = romByteAt (n.pc + 1) := by
  have hpc_rom := stackInv_pc_rom n h
  have hend := stackInv_pc_end_lt n h
  have hge1 : n.pc + 1 ≥ 0x8000 := by
    rw [hmd] at hend; change n.pc.toNat + 2 < 0x10000 at hend
    have h0 := UInt16.le_iff_toNat_le.mp hpc_rom; change 32768 ≤ n.pc.toNat at h0
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]; change 32768 ≤ (n.pc.toNat + 1) % 65536; omega
  rw [hmd]; change ((do let z ← fetch; setRm z).run (fetch.run n).2).2.rm = _
  rw [StateT.run_bind, bindId, setRm, StateT.run_modify]
  change (fetch.run (fetch.run n).2).1 = _
  rw [fetch_eq_romByteAt _ (by rw [fetch_run_pc]; exact hge1) (by rw [fetch_run_prg, h.1]), fetch_run_pc]

private theorem s2_zpr_rm (n : Nes) (h : StackInv n) (hmd : staticMode n.pc = .zpr) :
    ((addr (staticMode n.pc)).run (fetch.run n).2).2.rm = n.ram.get! (romByteAt (n.pc + 1)).toNat := by
  have hend_lt : n.pc.toNat + (modeLength .zpw).toNat < 0x10000 := by
    have := stackInv_pc_end_lt n h; rw [hmd] at this; exact this
  have hta := postFetch_addr_zpw_ta n h.1 (stackInv_pc_rom n h) hend_lt
  have hlt := ModeStep.u8_toUInt16_lt_2000 (romByteAt (n.pc + 1))
  rw [hmd]
  change ((addr .zpw >>= fun _ => do let a ← getTa; rdM a).run (fetch.run n).2).2.rm = _
  rw [StateT.run_bind, bindId]
  change ((rdM ((addr .zpw).run (fetch.run n).2).2.ta).run ((addr .zpw).run (fetch.run n).2).2).2.rm = _
  simp only [rdM, StateT.run_bind, bindId, rd, StateT.run_modifyGet, setRm, StateT.run_modify, pureId]
  rw [hta, busRead_ram_val _ _ hlt, addr_run_ram, fetch_run_ram, ModeStep.u8_toUInt16_and_7FF]

private theorem s2_abr_rm (n : Nes) (h : StackInv n) (hmd : staticMode n.pc = .abr)
    (hlt : romWordAt (n.pc + 1) < 0x2000) :
    ((addr (staticMode n.pc)).run (fetch.run n).2).2.rm = n.ram.get! ((romWordAt (n.pc + 1)) &&& 0x7FF).toNat := by
  have hend_lt : n.pc.toNat + (modeLength .abw).toNat < 0x10000 := by
    have := stackInv_pc_end_lt n h; rw [hmd] at this; exact this
  have hta := postFetch_addr_abw_ta n h.1 (stackInv_pc_rom n h) hend_lt
  rw [hmd]
  change ((addr .abw >>= fun _ => do let a ← getTa; rdM a).run (fetch.run n).2).2.rm = _
  rw [StateT.run_bind, bindId]
  change ((rdM ((addr .abw).run (fetch.run n).2).2.ta).run ((addr .abw).run (fetch.run n).2).2).2.rm = _
  simp only [rdM, StateT.run_bind, bindId, rd, StateT.run_modifyGet, setRm, StateT.run_modify, pureId]
  rw [hta, busRead_ram_val _ _ hlt, addr_run_ram, fetch_run_ram]

private theorem s2_ayr_rm_rom (n : Nes) (h : StackInv n) (hmd : staticMode n.pc = .ayr)
    (hge : romWordAt (n.pc + 1) + n.y.toUInt16 ≥ 0x8000) :
    ((addr (staticMode n.pc)).run (fetch.run n).2).2.rm = romByteAt (romWordAt (n.pc + 1) + n.y.toUInt16) := by
  have hpc_rom := stackInv_pc_rom n h
  have hend := stackInv_pc_end_lt n h
  have hge1 : n.pc + 1 ≥ 0x8000 := by
    rw [hmd] at hend; change n.pc.toNat + 3 < 0x10000 at hend
    have h0 := UInt16.le_iff_toNat_le.mp hpc_rom; change 32768 ≤ n.pc.toNat at h0
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]; change 32768 ≤ (n.pc.toNat + 1) % 65536; omega
  have hge2 : n.pc + 1 + 1 ≥ 0x8000 := by
    rw [hmd] at hend; change n.pc.toNat + 3 < 0x10000 at hend
    have h0 := UInt16.le_iff_toNat_le.mp hpc_rom; change 32768 ≤ n.pc.toNat at h0
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.add_assoc, show (1 : UInt16) + 1 = 2 by decide, UInt16.toNat_add]
    change 32768 ≤ (n.pc.toNat + 2) % 65536; omega
  rw [hmd]; unfold addr mAbsIdx
  simp only [StateT.run_bind, bindId, StateT.run_get, pureId, setTa, rdM, rd, StateT.run_modifyGet]
  rw [fetch_eq_romByteAt _ (by rw [fetch_run_pc]; exact hge1) (by rw [fetch_run_prg, h.1]), fetch_run_pc,
      fetch_eq_romByteAt _ (by rw [fetch_run_pc, fetch_run_pc]; exact hge2) (by rw [fetch_run_prg, fetch_run_prg, h.1]),
      fetch_run_pc, fetch_run_pc, fetch_run_y]
  have haddr_eq := idx_addr_eq (romByteAt (n.pc + 1)) (romByteAt (n.pc + 1 + 1)) n.y
  change _ = _ at haddr_eq
  have hprg_f : ((fetch.run (fetch.run (fetch.run n).2).2).2).prg = smbPrg := by
    rw [fetch_run_prg, fetch_run_prg, fetch_run_prg, h.1]
  by_cases hcross : ((romByteAt (n.pc + 1)).toUInt16 + n.y.toUInt16) &&& 0xFF00 != 0
  · simp only [hcross, ite_true, StateT.run_bind, bindId, pureId, StateT.run_modify, setRm, StateT.run_modifyGet] at haddr_eq ⊢
    rw [busRead_rom_val _ _ (by rw [haddr_eq]; exact hge), busRead_prg, hprg_f, haddr_eq, ← cfgPrg_eq_smbPrg]
    simpa only [romWordAt] using romByteAt_ge _ hge
  · have hcf : (((romByteAt (n.pc + 1)).toUInt16 + n.y.toUInt16) &&& 0xFF00 != 0) = false :=
      Bool.eq_false_iff.mpr hcross
    simp only [hcf, Bool.false_eq_true, ite_false, pureId, StateT.run_modify, setRm] at haddr_eq ⊢
    rw [busRead_rom_val _ _ (by rw [haddr_eq]; exact hge), hprg_f, haddr_eq, ← cfgPrg_eq_smbPrg]
    simpa only [romWordAt] using romByteAt_ge _ hge

private theorem s2_iyr_rm_rom (n : Nes) (h : StackInv n) (hmd : staticMode n.pc = .iyr)
    (zp : UInt8) (hzp : romByteAt (n.pc + 1) = zp) (hsz_zp : zp.toNat < 0xFF)
    (hge : ramWordAt n.ram zp.toNat + n.y.toUInt16 ≥ 0x8000) :
    ((addr (staticMode n.pc)).run (fetch.run n).2).2.rm =
      romByteAt (ramWordAt n.ram zp.toNat + n.y.toUInt16) := by
  have hpc_rom := stackInv_pc_rom n h
  have hend := stackInv_pc_end_lt n h
  have hge1 : n.pc + 1 ≥ 0x8000 := by
    rw [hmd] at hend; change n.pc.toNat + 2 < 0x10000 at hend
    have h0 := UInt16.le_iff_toNat_le.mp hpc_rom; change 32768 ≤ n.pc.toNat at h0
    rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]; change 32768 ≤ (n.pc.toNat + 1) % 65536; omega
  rw [hmd]; unfold addr mIy
  simp only [StateT.run_bind, bindId, StateT.run_get, pureId, setTa, rdM, rd, StateT.run_modifyGet]
  rw [fetch_eq_romByteAt _ (by rw [fetch_run_pc]; exact hge1) (by rw [fetch_run_prg, h.1]), fetch_run_pc, hzp]
  have hzlt : zp.toUInt16 < 0x2000 := ModeStep.u8_toUInt16_lt_2000 zp
  have hz1_eq : (zp + 1).toNat = zp.toNat + 1 := by rw [UInt8.toNat_add]; change (zp.toNat + 1) % 256 = _; omega
  have hz1lt : (zp + 1).toUInt16 < 0x2000 := ModeStep.u8_toUInt16_lt_2000 (zp + 1)
  have hbr_zp : ∀ (t : Nes) (u : UInt8), (busRead t u.toUInt16).2 = t.ram.get! u.toNat := fun t u => by
    rw [busRead_ram_val t _ (ModeStep.u8_toUInt16_lt_2000 u), ModeStep.u8_toUInt16_and_7FF]
  simp only [hbr_zp, busRead_ram, fetch_run_ram, hz1_eq, busRead_y, fetch_run_y]
  have haddr_eq := idx_addr_eq (n.ram.get! zp.toNat) (n.ram.get! (zp.toNat + 1)) n.y
  have hprg_f : ((busRead (busRead (fetch.run n).2 zp.toUInt16).1 (zp + 1).toUInt16).1).prg = smbPrg := by
    rw [busRead_prg, busRead_prg, fetch_run_prg, h.1]
  by_cases hcross : ((n.ram.get! zp.toNat).toUInt16 + n.y.toUInt16) &&& 0xFF00 != 0
  · simp only [hcross, ite_true, StateT.run_bind, bindId, pureId, StateT.run_modify, setRm, StateT.run_modifyGet] at haddr_eq ⊢
    rw [busRead_rom_val _ _ (by rw [haddr_eq]; exact hge), busRead_prg, busRead_prg, busRead_prg, fetch_run_prg, fetch_run_prg, h.1, haddr_eq, ← cfgPrg_eq_smbPrg]
    simpa only [ramWordAt] using romByteAt_ge _ hge
  · have hcf : (((n.ram.get! zp.toNat).toUInt16 + n.y.toUInt16) &&& 0xFF00 != 0) = false :=
      Bool.eq_false_iff.mpr hcross
    simp only [hcf, Bool.false_eq_true, ite_false, pureId, StateT.run_modify, setRm] at haddr_eq ⊢
    rw [busRead_rom_val _ _ (by rw [haddr_eq]; exact hge), busRead_prg, busRead_prg, fetch_run_prg, fetch_run_prg, h.1, haddr_eq, ← cfgPrg_eq_smbPrg]
    simpa only [ramWordAt] using romByteAt_ge _ hge

private theorem s2_store_abw_ram (n : Nes) (h : StackInv n) (hmd : staticMode n.pc = .abw)
    (hmn : staticMn n.pc = .STA ∨ staticMn n.pc = .STX ∨ staticMn n.pc = .STY)
    (hlt : romWordAt (n.pc + 1) < 0x2000) :
    let v := match staticMn n.pc with | .STA => n.a | .STX => n.x | _ => n.y
    ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.ram =
      n.ram.set! ((romWordAt (n.pc + 1)) &&& 0x7FF).toNat v := by
  have hta : (((addr (staticMode n.pc)).run (fetch.run n).2).2).ta = romWordAt (n.pc + 1) := by
    rw [hmd]; exact postFetch_addr_abw_ta n h.1 (stackInv_pc_rom n h) (by simpa [hmd] using stackInv_pc_end_lt n h)
  have hr := s2_addr_fetch_regs n
  rcases hmn with h1 | h1 | h1 <;> rw [h1]
  · change (rawWrite _ _ _).ram = _; rw [rawWrite_ram, hta, ite_eq_left hlt, hr.1, hr.2.1]
  · change (rawWrite _ _ _).ram = _; rw [rawWrite_ram, hta, ite_eq_left hlt, hr.1, hr.2.2.1]
  · change (rawWrite _ _ _).ram = _; rw [rawWrite_ram, hta, ite_eq_left hlt, hr.1, hr.2.2.2.1]

private theorem s2_store_zpw_ram (n : Nes) (h : StackInv n) (hmd : staticMode n.pc = .zpw)
    (hmn : staticMn n.pc = .STA ∨ staticMn n.pc = .STX ∨ staticMn n.pc = .STY) :
    let v := match staticMn n.pc with | .STA => n.a | .STX => n.x | _ => n.y
    ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.ram =
      n.ram.set! (romByteAt (n.pc + 1)).toNat v := by
  have hta : (((addr (staticMode n.pc)).run (fetch.run n).2).2).ta = (romByteAt (n.pc + 1)).toUInt16 := by
    rw [hmd]; exact postFetch_addr_zpw_ta n h.1 (stackInv_pc_rom n h) (by simpa [hmd] using stackInv_pc_end_lt n h)
  have hlt := ModeStep.u8_toUInt16_lt_2000 (romByteAt (n.pc + 1))
  have hr := s2_addr_fetch_regs n
  rcases hmn with h1 | h1 | h1 <;> rw [h1]
  · change (rawWrite _ _ _).ram = _; rw [rawWrite_ram, hta, ite_eq_left hlt, ModeStep.u8_toUInt16_and_7FF, hr.1, hr.2.1]
  · change (rawWrite _ _ _).ram = _; rw [rawWrite_ram, hta, ite_eq_left hlt, ModeStep.u8_toUInt16_and_7FF, hr.1, hr.2.2.1]
  · change (rawWrite _ _ _).ram = _; rw [rawWrite_ram, hta, ite_eq_left hlt, ModeStep.u8_toUInt16_and_7FF, hr.1, hr.2.2.2.1]

private theorem s2_dec_abr_ram (n : Nes) (h : StackInv n) (hmd : staticMode n.pc = .abr)
    (hmn : staticMn n.pc = .DEC) (hlt : romWordAt (n.pc + 1) < 0x2000) :
    let idx := ((romWordAt (n.pc + 1)) &&& 0x7FF).toNat
    ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.ram =
      n.ram.set! idx (n.ram.get! idx - 1) := by
  have hta : (((addr (staticMode n.pc)).run (fetch.run n).2).2).ta = romWordAt (n.pc + 1) := by
    rw [hmd]; change ((addr .abw >>= fun _ => do let a ← getTa; rdM a).run (fetch.run n).2).2.ta = _
    rw [StateT.run_bind, bindId]
    have hta_rd : ∀ (u : Nes) (a : UInt16), ((rdM a).run u).2.ta = u.ta := fun u a => by
      simp only [rdM, StateT.run_bind, bindId, rd, StateT.run_modifyGet, setRm, StateT.run_modify, pureId, busRead_ta]
    change ((rdM ((addr .abw).run (fetch.run n).2).2.ta).run ((addr .abw).run (fetch.run n).2).2).2.ta = _
    rw [hta_rd]
    have hend_lt : n.pc.toNat + (modeLength .abw).toNat < 0x10000 := by
      have := stackInv_pc_end_lt n h; rw [hmd] at this; exact this
    exact postFetch_addr_abw_ta n h.1 (stackInv_pc_rom n h) hend_lt
  have hrm := s2_abr_rm n h hmd hlt
  have hr := s2_addr_fetch_regs n
  rw [hmn]; change ((rmw fun v _ => (v - 1, none)).run _).2.ram = _
  rw [Bounds.rmw_ram_eq (fun v _ => (v - 1, none)) _ (by rw [hr.1, h.2.1]), hta, ite_eq_left hlt, hr.1, hrm]

private theorem s2_jsr_stack (n : Nes) (h : StackInv n) (hmn : staticMn n.pc = .JSR)
    (hmd : staticMode n.pc = .abw) :
    let s2 := ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2
    s2.pc = romWordAt (n.pc + 1) ∧
    s2.s = n.s - 2 ∧
    s2.ram = (n.ram.set! (stackAddr n.s &&& 0x7FF).toNat (((n.pc + 2) >>> 8).toUInt8)).set!
               (stackAddr (n.s - 1) &&& 0x7FF).toNat (n.pc + 2).toUInt8 ∧
    s2.a = n.a ∧ s2.x = n.x ∧ s2.y = n.y ∧ s2.p = n.p ∧ s2.prg = n.prg := by
  have hpc_s1 : (((addr (staticMode n.pc)).run (fetch.run n).2).2).pc = n.pc + 3 := by
    rw [hmd]; exact postFetch_addr_pc_v3 .abw n
  have hta : (((addr (staticMode n.pc)).run (fetch.run n).2).2).ta = romWordAt (n.pc + 1) := by
    rw [hmd]
    have hend_lt : n.pc.toNat + (modeLength .abw).toNat < 0x10000 := by
      have := stackInv_pc_end_lt n h; rw [hmd] at this; exact this
    exact postFetch_addr_abw_ta n h.1 (stackInv_pc_rom n h) hend_lt
  have hsub1 : (n.pc + 3) - 1 = n.pc + 2 := by
    rw [UInt16.sub_eq_add_neg, UInt16.add_assoc]; congr 1
  have hr := s2_addr_fetch_regs n
  have hlt1 : (0x100 ||| n.s.toUInt16) < 0x2000 := (ModeStep.u8_stack_arith n.s).2.2.1
  have hlt2 : (0x100 ||| (n.s - 1).toUInt16) < 0x2000 := (ModeStep.u8_stack_arith (n.s - 1)).2.2.1
  have hss : n.s - 1 - 1 = n.s - 2 := by
    apply UInt8.toNat.inj; simp only [UInt8.toNat_sub]; have := n.s.toNat_lt; change (255 + (255 + n.s.toNat) % 256) % 256 = (254 + n.s.toNat) % 256; omega
  obtain ⟨s1, hs1⟩ : ∃ x, ((addr (staticMode n.pc)).run (fetch.run n).2).2 = x := ⟨_, rfl⟩
  have hs1r : s1.ram = n.ram ∧ s1.a = n.a ∧ s1.x = n.x ∧ s1.y = n.y ∧ s1.p = n.p ∧ s1.s = n.s ∧ s1.prg = n.prg := by
    rw [← hs1]; exact hr
  have hs1_pc : s1.pc = n.pc + 3 := by rw [← hs1]; exact hpc_s1
  have hs1_ta : s1.ta = romWordAt (n.pc + 1) := by rw [← hs1]; exact hta
  rw [hmn, hs1]; dsimp [exec]
  simp only [StateT.run_bind, bindId, pureId, StateT.run_modify, push, wr, StateT.run_modifyGet,
    rd_run_pc, rd_run_s, rd_run_ram, rd_run_ta, rd_run_a, rd_run_x, rd_run_y, rd_run_p, rd_run_prg,
    rawWrite_pc, rawWrite_s, rawWrite_ram, rawWrite_ta, rawWrite_a, rawWrite_x, rawWrite_y, rawWrite_p, rawWrite_prg,
    hs1_pc, hs1_ta, hsub1, hs1r]
  exact ⟨trivial, hss, by rw [ite_eq_left hlt1, ite_eq_left hlt2]; rfl, trivial, trivial, trivial, trivial, trivial⟩

private theorem s2_pla_pop (n : Nes) (hmn : staticMn n.pc = .PLA) (hmd : staticMode n.pc = .imp) :
    let s2 := ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2
    s2.pc = n.pc + 1 ∧ s2.s = n.s + 1 ∧
    s2.a = n.ram.get! (stackAddr (n.s + 1) &&& 0x7FF).toNat ∧
    s2.x = n.x ∧ s2.y = n.y ∧ s2.ram = n.ram ∧ s2.prg = n.prg := by
  have hr := s2_addr_fetch_regs n
  have hpc1 : (((addr (staticMode n.pc)).run (fetch.run n).2).2).pc = n.pc + 1 := by
    rw [hmd]; exact postFetch_addr_pc_v3 .imp n
  have hlt : (0x100 ||| (n.s + 1).toUInt16) < 0x2000 := (ModeStep.u8_stack_arith (n.s + 1)).2.2.1
  obtain ⟨s1, hs1⟩ : ∃ x, ((addr (staticMode n.pc)).run (fetch.run n).2).2 = x := ⟨_, rfl⟩
  have hs1r : s1.ram = n.ram ∧ s1.x = n.x ∧ s1.y = n.y ∧ s1.s = n.s ∧ s1.prg = n.prg ∧ s1.pc = n.pc + 1 := by
    rw [← hs1]; exact ⟨hr.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2, hpc1⟩
  rw [hmn, hs1]; dsimp [exec]
  have hbr : ∀ (t : Nes) (u : UInt8), (busRead t (0x100 ||| u.toUInt16)).2 =
      t.ram.get! (stackAddr u &&& 0x7FF).toNat := fun t u => busRead_ram_val t _ (ModeStep.u8_stack_arith u).2.2.1
  simp only [pullS, rd, setA, pureId, StateT.run_modifyGet, StateT.run_modify,
    hbr, busRead_pc, busRead_s, busRead_x, busRead_y, busRead_ram, busRead_prg, hs1r]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem s2_pha_php_push (n : Nes) (hmn : staticMn n.pc = .PHA ∨ staticMn n.pc = .PHP)
    (hmd : staticMode n.pc = .imp) :
    let s2 := ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2
    let v := if staticMn n.pc == .PHA then n.a else n.p ||| Flag.U ||| Flag.B
    s2.pc = n.pc + 1 ∧ s2.s = n.s - 1 ∧
    s2.ram = n.ram.set! (stackAddr n.s &&& 0x7FF).toNat v := by
  have hr := s2_addr_fetch_regs n
  have hpc1 : (((addr (staticMode n.pc)).run (fetch.run n).2).2).pc = n.pc + 1 := by
    rw [hmd]; exact postFetch_addr_pc_v3 .imp n
  have hlt : (0x100 ||| n.s.toUInt16) < 0x2000 := (ModeStep.u8_stack_arith n.s).2.2.1
  obtain ⟨s1, hs1⟩ : ∃ x, ((addr (staticMode n.pc)).run (fetch.run n).2).2 = x := ⟨_, rfl⟩
  have hs1r : s1.ram = n.ram ∧ s1.a = n.a ∧ s1.p = n.p ∧ s1.s = n.s ∧ s1.pc = n.pc + 1 := by
    rw [← hs1]; exact ⟨hr.1, hr.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hpc1⟩
  rcases hmn with hm | hm <;> rw [hm, hs1]
  · dsimp [exec, push, wr]
    simp only [pureId, StateT.run_modifyGet,
      rawWrite_pc, rawWrite_s, rawWrite_ram, hs1r, ite_eq_left hlt]; exact ⟨trivial, trivial, rfl⟩
  · dsimp [exec, push, wr]
    simp only [pureId, StateT.run_modifyGet,
      rawWrite_pc, rawWrite_s, rawWrite_ram, hs1r, ite_eq_left hlt]
    refine ⟨trivial, trivial, ?_⟩
    congr 1; apply UInt8.toNat.inj
    change (n.p.toNat ||| 16) ||| 32 = (n.p.toNat ||| 32) ||| 16
    rw [Nat.or_assoc, Nat.or_assoc, Nat.or_comm 16 32]

private theorem s2_plp_pop (n : Nes) (hmn : staticMn n.pc = .PLP) (hmd : staticMode n.pc = .imp) :
    let s2 := ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2
    s2.pc = n.pc + 1 ∧ s2.s = n.s + 1 ∧ s2.ram = n.ram := by
  have hr := s2_addr_fetch_regs n
  have hpc1 : (((addr (staticMode n.pc)).run (fetch.run n).2).2).pc = n.pc + 1 := by
    rw [hmd]; exact postFetch_addr_pc_v3 .imp n
  obtain ⟨s1, hs1⟩ : ∃ x, ((addr (staticMode n.pc)).run (fetch.run n).2).2 = x := ⟨_, rfl⟩
  have hs1r : s1.ram = n.ram ∧ s1.s = n.s ∧ s1.pc = n.pc + 1 := by
    rw [← hs1]; exact ⟨hr.1, hr.2.2.2.2.2.1, hpc1⟩
  rw [hmn, hs1]; dsimp [exec]
  simp only [pullS, rd, modP, pureId, StateT.run_modifyGet, StateT.run_modify,
    busRead_pc, busRead_s, busRead_ram, hs1r]; exact ⟨trivial, trivial, trivial⟩

private theorem u8_setNZ_N (p v : UInt8) : (setNZ p v &&& Flag.N ≠ 0) ↔ 0x80 ≤ v.toNat := by
  have hN : ∀ x : UInt8, (x &&& 0x80 ≠ 0) ↔ 0x80 ≤ x.toNat := fun x => by
    have hlt := x.toNat_lt
    constructor
    · intro hne
      by_cases hge : 0x80 ≤ x.toNat
      · exact hge
      · exfalso
        apply hne; apply UInt8.toNat.inj; change x.toNat &&& 128 = 0
        apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases h7 : i = 7
        · subst h7; have : Nat.testBit x.toNat 7 = false :=
            Nat.testBit_lt_two_pow (by omega : x.toNat < 2 ^ 7); simp [this]
        · have : Nat.testBit 128 i = false := by
            rw [show (128 : Nat) = 2 ^ 7 by decide, Nat.testBit_two_pow]; simp [Ne.symm h7]
          simp [this]
    · intro hge hz
      have h0 : Nat.testBit (x.toNat &&& 128) 7 = false := by
        have := congrArg UInt8.toNat hz; change x.toNat &&& 128 = 0 at this; rw [this]; rfl
      rw [Nat.testBit_and, show Nat.testBit 128 7 = true by decide, Bool.and_true] at h0
      rw [Nat.testBit_eq_decide_div_mod_eq] at h0; simp at h0; omega
  dsimp [setNZ, Flag.N]
  have hbit : ((setFlag (setFlag p Flag.Z (v == 0)) 0x80 (v &&& 0x80 != 0)) &&& 0x80 ≠ 0) ↔ (v &&& 0x80 ≠ 0) := by
    dsimp [setFlag]
    by_cases hv : v &&& 0x80 != 0
    · rw [ite_eq_left hv]; simp only [bne_iff_ne.mp hv]
      have h128 : ∀ x : UInt8, (x ||| 128) &&& 128 ≠ 0 := fun x hz => by
        have ht := congrArg (fun k => Nat.testBit k.toNat 7) hz
        change Nat.testBit ((x.toNat ||| 128) &&& 128) 7 = Nat.testBit 0 7 at ht
        rw [Nat.testBit_and, Nat.testBit_or, show Nat.testBit 128 7 = true by decide,
            show Nat.testBit 0 7 = false by decide, Bool.or_true, Bool.true_and] at ht
        cases ht
      exact ⟨fun _ => not_false, fun _ => h128 _⟩
    · rw [ite_eq_right hv]
      have hv0 : v &&& 0x80 = 0 := by
        cases hvb : (v &&& 0x80 == 0)
        · exfalso; exact hv (by dsimp [bne]; rw [hvb]; rfl)
        · exact beq_iff_eq.mp hvb
      have h0 : ∀ x : UInt8, (x &&& 127) &&& 128 = 0 := fun x => by
        apply UInt8.toNat.inj; change (x.toNat &&& 127) &&& 128 = 0
        rw [Nat.and_assoc, show (127 : Nat) &&& 128 = 0 by decide, Nat.and_zero]
      rw [h0, hv0]
  rw [show (128 : UInt8) = 0x80 from rfl, ← ne_eq, hbit, hN]

private theorem u8_setNZ_Z (p v : UInt8) : (setNZ p v &&& Flag.Z = 0) ↔ v ≠ 0 := by
  dsimp [setNZ, setFlag, Flag.Z, Flag.N]
  have hno_z : ∀ x : UInt8, (if (v &&& 0x80 != 0) = true then x ||| 0x80 else x &&& 127) &&& 2 = x &&& 2 := fun x => by
    split
    · apply UInt8.toNat.inj; change (x.toNat ||| 128) &&& 2 = x.toNat &&& 2
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or]
      by_cases h1 : i = 1
      · subst h1; simp [show Nat.testBit 128 1 = false by decide]
      · have : Nat.testBit 2 i = false := by
          rw [show (2 : Nat) = 2 ^ 1 by decide, Nat.testBit_two_pow]; simp [Ne.symm h1]
        simp [this]
    · apply UInt8.toNat.inj; change (x.toNat &&& 127) &&& 2 = x.toNat &&& 2
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and]
      by_cases h1 : i = 1
      · subst h1; simp [show Nat.testBit 127 1 = true by decide]
      · have : Nat.testBit 2 i = false := by
          rw [show (2 : Nat) = 2 ^ 1 by decide, Nat.testBit_two_pow]; simp [Ne.symm h1]
        simp [this]
  rw [hno_z]
  by_cases hv : v = 0
  · subst hv; simp only [beq_self_eq_true, ite_true, ne_eq, not_true_eq_false, iff_false]
    intro hz; have := congrArg (fun k => Nat.testBit k.toNat 1) hz
    change Nat.testBit ((p.toNat ||| 2) &&& 2) 1 = Nat.testBit 0 1 at this
    rw [Nat.testBit_and, Nat.testBit_or, show Nat.testBit 2 1 = true by decide,
        show Nat.testBit 0 1 = false by decide, Bool.or_true, Bool.true_and] at this
    cases this
  · have hb : (v == 0) = false := beq_false_of_ne hv
    rw [hb, ite_eq_right Bool.false_ne_true]; simp only [hv, not_false_eq_true, iff_true]
    apply UInt8.toNat.inj; change (p.toNat &&& 253) &&& 2 = 0
    rw [Nat.and_assoc, show (253 : Nat) &&& 2 = 0 by decide, Nat.and_zero]

private theorem cmp_flags (p a m : UInt8) :
    let p' := setNZ (setFlag p Flag.C (a >= m)) (a - m)
    (p' &&& Flag.C = 0 ↔ a.toNat < m.toNat) ∧
    (p' &&& Flag.Z ≠ 0 → p' &&& Flag.C ≠ 0) := by
  have hkeepC : ∀ x : UInt8, (setNZ x (a - m)) &&& Flag.C = x &&& Flag.C := fun x => by
    dsimp [setNZ, setFlag, Flag.C, Flag.Z, Flag.N]
    have h1 : ∀ y : UInt8, (if (a - m &&& 0x80 != 0) = true then y ||| 0x80 else y &&& ~~~0x80) &&& 1 = y &&& 1 := fun y => by
      split
      · apply UInt8.toNat.inj; change (y.toNat ||| 128) &&& 1 = y.toNat &&& 1
        apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or]
        by_cases h0 : i = 0
        · subst h0; simp [show Nat.testBit 128 0 = false by decide]
        · have : Nat.testBit 1 i = false := by rw [show (1 : Nat) = 2 ^ 0 by decide, Nat.testBit_two_pow]; simp [Ne.symm h0]
          simp [this]
      · apply UInt8.toNat.inj; change (y.toNat &&& 127) &&& 1 = y.toNat &&& 1
        apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and]
        by_cases h0 : i = 0
        · subst h0; simp [show Nat.testBit 127 0 = true by decide]
        · have : Nat.testBit 1 i = false := by rw [show (1 : Nat) = 2 ^ 0 by decide, Nat.testBit_two_pow]; simp [Ne.symm h0]
          simp [this]
    have h2 : ∀ y : UInt8, (if (a - m == 0) = true then y ||| 2 else y &&& ~~~2) &&& 1 = y &&& 1 := fun y => by
      split
      · apply UInt8.toNat.inj; change (y.toNat ||| 2) &&& 1 = y.toNat &&& 1
        apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or]
        by_cases h0 : i = 0
        · subst h0; simp [show Nat.testBit 2 0 = false by decide]
        · have : Nat.testBit 1 i = false := by rw [show (1 : Nat) = 2 ^ 0 by decide, Nat.testBit_two_pow]; simp [Ne.symm h0]
          simp [this]
      · apply UInt8.toNat.inj; change (y.toNat &&& 253) &&& 1 = y.toNat &&& 1
        apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and]
        by_cases h0 : i = 0
        · subst h0; simp [show Nat.testBit 253 0 = true by decide]
        · have : Nat.testBit 1 i = false := by rw [show (1 : Nat) = 2 ^ 0 by decide, Nat.testBit_two_pow]; simp [Ne.symm h0]
          simp [this]
    exact (h1 _).trans (h2 _)
  have hc_iff : (setNZ (setFlag p Flag.C (a >= m)) (a - m)) &&& Flag.C = 0 ↔ a.toNat < m.toNat := by
    rw [hkeepC]; dsimp [setFlag, Flag.C]
    by_cases hge : a ≥ m
    · have hb : decide (a ≥ m) = true := decide_eq_true hge
      rw [hb, ite_eq_left rfl]
      have hge' : m.toNat ≤ a.toNat := UInt8.le_iff_toNat_le.mp hge
      refine ⟨fun hz => by
        have := congrArg (fun k => Nat.testBit k.toNat 0) hz
        change Nat.testBit ((p.toNat ||| 1) &&& 1) 0 = Nat.testBit 0 0 at this
        simp [] at this, fun hlt => by omega⟩
    · have hb : decide (a ≥ m) = false := decide_eq_false hge
      rw [hb, ite_eq_right Bool.false_ne_true]
      have hlt : a.toNat < m.toNat := by
        have := Nat.not_le.mp (fun hm => hge (UInt8.le_iff_toNat_le.mpr hm)); omega
      exact ⟨fun _ => hlt, fun _ => by
        apply UInt8.toNat.inj; change (p.toNat &&& 254) &&& 1 = 0
        rw [Nat.and_assoc, show (254 : Nat) &&& 1 = 0 by decide, Nat.and_zero]⟩
  refine ⟨hc_iff, fun hz hc0 => ?_⟩
  have hlt := hc_iff.mp hc0
  have hne : a - m ≠ 0 := fun h0 => by
    have := congrArg UInt8.toNat h0; rw [UInt8.toNat_sub] at this
    have ha := a.toNat_lt; have hm := m.toNat_lt
    change (256 - m.toNat + a.toNat) % 256 = 0 at this; omega
  exact hz ((u8_setNZ_Z _ _).mpr hne)

private theorem sbc_u8_9_13 (a p : UInt8) (h9 : 9 ≤ a.toNat) (h13 : a.toNat ≤ 13) (hc : p &&& Flag.C ≠ 0) :
    let r : UInt16 := a.toUInt16 + (5 ^^^ 0xFF : UInt8).toUInt16 + (if p &&& Flag.C != 0 then 1 else 0)
    r.toUInt8.toNat < 9 := by
  dsimp only
  have hcb : (p &&& Flag.C != 0) = true := bne_iff_ne.mpr hc
  rw [hcb, ite_eq_left rfl, UInt16.toNat_toUInt8, UInt16.toNat_add, UInt16.toNat_add,
      UInt8.toNat_toUInt16, show (5 ^^^ 0xFF : UInt8).toUInt16.toNat = 250 by decide,
      show (1 : UInt16).toNat = 1 by decide]
  omega

private theorem ramWordAt_of_lo_hi (ram : ByteArray) (a : Nat) (w : UInt16)
    (hlo : ram.get! a = w.toUInt8) (hhi : ram.get! (a + 1) = (w >>> 8).toUInt8) :
    ramWordAt ram a = w := by
  dsimp only [ramWordAt]; rw [hlo, hhi]
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt16, UInt16.toBitVec_toUInt8, BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · simp [h8, hi]
  · simp [h8, hi, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]

private theorem u8_double_half (idx : Nat) (_h : idx ≤ 100) :
    (UInt8.ofNat idx <<< 1) = UInt8.ofNat (2 * idx) ∧
    (UInt8.ofNat (2 * idx) + 1) = UInt8.ofNat (2 * idx + 1) ∧
    (UInt8.ofNat (2 * idx + 1) + 1) = UInt8.ofNat (2 * idx + 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply UInt8.toNat.inj
  · change ((idx % 256) <<< 1) % 256 = (2 * idx) % 256; rw [Nat.shiftLeft_eq]; omega
  · rw [UInt8.toNat_add]; change ((2 * idx) % 256 + 1) % 256 = (2 * idx + 1) % 256; omega
  · rw [UInt8.toNat_add]; change ((2 * idx + 1) % 256 + 1) % 256 = (2 * idx + 2) % 256; omega

private theorem stackWord_eq_of_site (ram : ByteArray) (sp : UInt8) (site : UInt16)
    (h1 : ram.get! (stackAddr (sp + 1) &&& 0x7FF).toNat = (site + 2).toUInt8)
    (h2 : ram.get! (stackAddr (sp + 1 + 1) &&& 0x7FF).toNat = ((site + 2) >>> 8).toUInt8) :
    stackWord ram (sp + 1) = site + 2 := by
  dsimp only [stackWord]; rw [h1, h2]
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt16, UInt16.toBitVec_toUInt8, BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · simp [h8, hi]
  · simp [h8, hi, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]

private theorem siteTarget_bytes (site : UInt16) (idx : Nat) (hidx : idx ≤ 100) :
    romByteAt ((site + 2) + (UInt8.ofNat (2 * idx + 1)).toUInt16) = (siteTarget site idx).toUInt8 ∧
    romByteAt ((site + 2) + (UInt8.ofNat (2 * idx + 2)).toUInt16) = (siteTarget site idx >>> 8).toUInt8 := by
  have ha1 : (site + 2) + (UInt8.ofNat (2 * idx + 1)).toUInt16 = site + 3 + (2 * idx).toUInt16 := by
    apply UInt16.toNat.inj
    simp only [UInt16.toNat_add, UInt8.toNat_toUInt16]
    change ((site.toNat + 2) % 65536 + (2 * idx + 1) % 256) % 65536 =
      ((site.toNat + 3) % 65536 + (2 * idx) % 65536) % 65536; omega
  have ha2 : (site + 2) + (UInt8.ofNat (2 * idx + 2)).toUInt16 = (site + 3 + (2 * idx).toUInt16) + 1 := by
    apply UInt16.toNat.inj
    simp only [UInt16.toNat_add, UInt8.toNat_toUInt16]
    change ((site.toNat + 2) % 65536 + (2 * idx + 2) % 256) % 65536 =
      (((site.toNat + 3) % 65536 + (2 * idx) % 65536) % 65536 + 1) % 65536; omega
  rw [ha1, ha2]
  dsimp only [siteTarget, romWordAt]
  constructor
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt16.toBitVec_toUInt8, UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft,
      UInt8.toBitVec_toUInt16, BitVec.getLsbD_setWidth, BitVec.getLsbD_or]
    simp [hi, show i < 16 by omega]
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight, UInt16.toBitVec_or,
      UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16, BitVec.getLsbD_setWidth,
      ]
    simp [hi, show i < 16 by omega, show 8 + i < 16 by omega, show ¬ (8 + i < 8) by omega]

private theorem siteTarget_ge_8000 (site : UInt16) (len idx : Nat)
    (hmem : (site, len) ∈ dispatchSites.toList) (hlt : idx < len) :
    (site + 2) + (UInt8.ofNat (2 * idx + 1)).toUInt16 ≥ 0x8000 ∧
    (site + 2) + (UInt8.ofNat (2 * idx + 2)).toUInt16 ≥ 0x8000 := by
  have hd := cfgV3_parts.2.2.2.2.1 site len hmem
  have h1 := hd.1; have h2 := hd.2.1; have h3 := hd.2.2.1
  have hge3 : (site + 2).toNat ≥ 0x8000 := UInt16.le_iff_toNat_le.mp h3
  constructor
  · rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add, UInt8.toNat_toUInt16]
    change 0x8000 ≤ ((site + 2).toNat + (2 * idx + 1) % 256) % 65536; omega
  · rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add, UInt8.toNat_toUInt16]
    change 0x8000 ≤ ((site + 2).toNat + (2 * idx + 2) % 256) % 65536; omega

private theorem not_in_allFolded_8082 : (0x8082 : UInt16) ∉ allFoldedPcsV3 := cfgV3_parts.2.1

private theorem cpuTick_nmi_no_call (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n)
    (hnd : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.nmiDelay = true) :
    let n' := (NesMario.cpuTick.run n).2
    n'.pc = 0x8082 ∧
    (∀ r k d ct fs,
      FramesWF n' n'.pc k d ct fs →
      StackMatches n'.ram n'.s (ct ++ fs.flatMap Frame.bytes) →
      BoundedFrames n'.pc k d fs →
      ¬ (∃ ck cd cts, Frame.call r ck cd cts ∈ fs)) := by
  intro n'
  have hred := reducedStepSide_of_globalSafeInvV3 n hg hr
  have hsc' := stackClosureInv_cpuTick n hg.base.1 hred
  have hpair : opTable[(fetch.run n).1.toNat]! = (staticMn n.pc, staticMode n.pc) := by
    rw [fetch_eq_romByteAt n (stackInv_pc_rom n hg.base.1.1) hg.base.1.1.1]; rfl
  have heq : n' = (interrupt.run ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2).2 := by
    change (NesMario.cpuTick.run n).2 = _
    rw [cpuTick_eq_split_v3 n hg.base.1.1.2.2.1]; dsimp only; rw [hpair, hnd, ite_eq_left rfl]
  have hs2_prg : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.prg = smbPrg := by
    rw [exec_prg, addr_run_prg, fetch_run_prg, hg.base.1.1.1]
  have hpc : n'.pc = 0x8082 := by
    rw [heq]; exact interrupt_pc_of_not_frozen _ hs2_prg (by rw [← heq]; exact hsc'.1.2.2.1)
  refine ⟨hpc, fun r k d ct fs hwf _ hbf hmem => ?_⟩
  have hsh82 : shapeAt 0x8082 = some (2, 2) := by native_decide
  have hkd : k = 2 ∧ d = 2 := Prod.mk.inj (Option.some.inj (by rw [← hpc] at hsh82; exact hwf.1.symm.trans hsh82))
  rcases hkd with ⟨rfl, rfl⟩
  have hnje : inJumpEngine n'.pc = false := by rw [hpc]; decide
  have htw := hwf.2.2; rw [hnje] at htw; simp only [Bool.false_eq_true, ite_false] at htw
  cases fs with
  | nil => simp [FramesTailWF] at htw
  | cons fr rest =>
    cases fr with
    | disp _ _ _ _ => simp [FramesTailWF] at htw
    | call _ _ _ _ => simp [FramesTailWF] at htw
    | nmi p ret pk pd pts =>
      have hrest : rest = [] := by
        dsimp [BoundedFrames] at hbf; exact hbf.1.2.1
      subst hrest
      rcases hmem with ⟨_, _, _, hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm

private theorem s2_non_call_pc_in (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n)
    (hnd : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.nmiDelay = false)
    (hn_rts : staticMn n.pc ≠ .RTS) (hn_rti : staticMn n.pc ≠ .RTI)
    (hn_ind : ¬(staticMn n.pc = .JMP ∧ staticMode n.pc = .ind)) :
    (NesMario.cpuTick.run n).2.pc ∈ directStaticSuccs n.pc := by
  have hsi := hg.base.1.1
  have hpair : opTable[(fetch.run n).1.toNat]! = (staticMn n.pc, staticMode n.pc) := by
    rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1]; rfl
  have heq : (NesMario.cpuTick.run n).2 =
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := by
    rw [cpuTick_eq_split_v3 n hsi.2.2.1]; dsimp only; rw [hpair, hnd, ite_eq_right Bool.false_ne_true]
  rw [heq]
  have hx := s2_exact_pc n hsi
  rcases hsi.2.2.2.2.2 with ⟨k, d, _, _, hwf, _, _⟩
  have hcfg := s2_cfg_props n.pc k d hwf.1 hwf.2.1
  have hnbrk : staticMn n.pc ≠ .BRK := hcfg.1
  have hnjam : staticMn n.pc ≠ .JAM := by
    intro hj
    have hred := reducedStepSide_of_globalSafeInvV3 n hg hr
    have hsc' := stackClosureInv_cpuTick n hg.base.1 hred
    have hfz' : ((exec .JAM).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.frozen = true := rfl
    have hf' := hsc'.1.2.2.1; rw [hj] at heq; rw [heq, hfz'] at hf'; cases hf'
  cases hbf : branchFlag (staticMn n.pc) with
  | some fl => exact (s2_branch_succs n hsi (staticMn n.pc) fl hbf rfl (by
      have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && (branchFlag (staticMn e.1)).isSome then staticMode e.1 == .rel else true) = true := by
        native_decide
      have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
      dsimp only at hh; rw [hbf] at hh
      rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_some]; exact ⟨hwf.2.1, trivial⟩)] at hh
      cases hm : staticMode n.pc <;> rw [hm] at hh <;> first | rfl | exact absurd hh (by decide))).1
  | none =>
    by_cases hjsr : staticMn n.pc = .JSR
    · rw [hx.2.2.1 hjsr]; dsimp [directStaticSuccs]; rw [hbf, hjsr]; simp
    · by_cases hjmp : staticMn n.pc = .JMP
      · have hnabw : staticMode n.pc ≠ .ind := fun hi => hn_ind ⟨hjmp, hi⟩
        have habw : staticMode n.pc = .abw := by
          have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && staticMn e.1 == .JMP then (staticMode e.1 == .abw || staticMode e.1 == .ind) else true) = true := by
            native_decide
          have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
          dsimp only at hh; rw [hjmp] at hh
          rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, mn_beq_JMP]; exact ⟨hwf.2.1, trivial⟩)] at hh
          rcases (Bool.or_eq_true _ _).mp hh with ha | hi
          · cases hm : staticMode n.pc <;> rw [hm] at ha <;> first | rfl | exact absurd ha (by decide)
          · exact absurd (by cases hm : staticMode n.pc <;> rw [hm] at hi <;> first | rfl | exact absurd hi (by decide)) hnabw
        rw [hx.1 hjmp habw]; dsimp [directStaticSuccs]; rw [hbf, hjmp, habw]; simp [show (Mode.abw == Mode.ind) = false by decide]
      · rw [hx.2.2.2 hbf hjsr hjmp hn_rts hn_rti hnbrk hnjam]
        dsimp [directStaticSuccs]; rw [hbf]
        cases hmn : staticMn n.pc <;> first | exact absurd hmn hjsr | exact absurd hmn hjmp | exact absurd hmn hn_rts | exact absurd hmn hn_rti | exact absurd hmn hnbrk | exact absurd hmn hnjam | simp

private theorem rti_ret_isNoNmi (n : Nes) (h : StackClosureInv n) (hrti : staticMn n.pc = .RTI)
    (hnd : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.nmiDelay = false) :
    isNoNmiPc (NesMario.cpuTick.run n).2.pc = true := by
  have hsi := h.1
  have hpair : opTable[(fetch.run n).1.toNat]! = (staticMn n.pc, staticMode n.pc) := by
    rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1]; rfl
  have heq : (NesMario.cpuTick.run n).2 =
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := by
    rw [cpuTick_eq_split_v3 n hsi.2.2.1]; dsimp only; rw [hpair, hnd, ite_eq_right Bool.false_ne_true]
  rcases h.2.2.2 with ⟨k, d, ct, fs, hwf, hsm, _, hbf, _, _⟩
  have h8181 : n.pc = 0x8181 := (s2_cfg_props n.pc k d hwf.1 hwf.2.1).2.2.1 hrti
  have hsh : shapeAt 0x8181 = some (2, 2) := by native_decide
  have hkd : k = 2 ∧ d = 2 := Prod.mk.inj (Option.some.inj (by rw [← h8181] at hsh; exact hwf.1.symm.trans hsh))
  rcases hkd with ⟨rfl, rfl⟩
  have hnje : inJumpEngine n.pc = false := by rw [h8181]; decide
  have htw := hwf.2.2; rw [hnje] at htw; simp only [Bool.false_eq_true, ite_false] at htw
  cases fs with
  | nil => simp [FramesTailWF] at htw
  | cons fr rest =>
    cases fr with
    | disp _ _ _ _ => simp [FramesTailWF] at htw
    | call _ _ _ _ => simp [FramesTailWF] at htw
    | nmi p ret pk pd pts =>
      dsimp [FramesTailWF] at htw
      have hct : ct = [] := by
        cases ct with
        | nil => rfl
        | cons _ _ => have := htw.1; simp at this
      subst hct
      simp only [List.nil_append, List.flatMap_cons, Frame.bytes, List.cons_append, StackMatches] at hsm
      have hlo : n.ram.get! (stackAddr (n.s + 1 + 1) &&& 0x7FF).toNat = ret.toUInt8 := hsm.2.1
      have hhi : n.ram.get! (stackAddr (n.s + 1 + 1 + 1) &&& 0x7FF).toNat = (ret >>> 8).toUInt8 := hsm.2.2.1
      have h1 := s2_addr_fetch_regs n
      obtain ⟨s1, hs1⟩ : ∃ x, ((addr (staticMode n.pc)).run (fetch.run n).2).2 = x := ⟨_, rfl⟩
      have hs1r : s1.ram = n.ram ∧ s1.s = n.s := by rw [← hs1]; exact ⟨h1.1, h1.2.2.2.2.2.1⟩
      have hs_lt : ∀ u : UInt8, ((0x100 : UInt16) ||| u.toUInt16) < 0x2000 := fun u =>
        (ModeStep.u8_stack_arith u).2.2.1
      have hrec : (ret.toUInt8.toUInt16 ||| ((ret >>> 8).toUInt8.toUInt16 <<< 8)) = ret := by
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
          UInt8.toBitVec_toUInt16, UInt16.toBitVec_toUInt8, BitVec.getLsbD_or,
          BitVec.getLsbD_setWidth]
        by_cases h8 : i < 8
        · simp [h8, hi]
        · simp [h8, hi, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
      have hbr : ∀ (t : Nes) (u : UInt8), (busRead t (0x100 ||| u.toUInt16)).2 =
          t.ram.get! (stackAddr u &&& 0x7FF).toNat := fun t u => busRead_ram_val t _ (hs_lt u)
      have hpc_ret : (NesMario.cpuTick.run n).2.pc = ret := by
        rw [heq, hrti, hs1]; dsimp [exec]
        simp only [pullS, modP, rd, StateT.run_modifyGet, StateT.run_modify,
          pureId, hbr, busRead_ram, busRead_s, hs1r, hlo, hhi]
        exact hrec
      rw [hpc_ret]
      dsimp [BoundedFrames] at hbf; exact hbf.1.2.2.1

/-- Unified predecessor-inversion theorem for ANY target `t ∈ allFoldedPcsV3`:
uses `StackMetaInvV3` (valid `JSR` callers for every `Frame.call`) so `RTS` can land on `t`
ONLY when `t ∈ {0x92BF, 0xBDB4}`! -/
theorem folded_target_pred (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n)
    (t : UInt16) (ht : t ∈ allFoldedPcsV3) (hpc' : (NesMario.cpuTick.run n).2.pc = t) :
    ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.nmiDelay = false ∧
    ((n.pc = 0x8E16 ∧ t = ramWordAt n.ram 6) ∨
     (staticMn n.pc = .RTS ∧ (t = 0x92BF ∨ t = 0xBDB4) ∧
       ∃ k d ct fs, FramesWF n n.pc k d ct fs ∧
         StackMatches n.ram n.s (ct ++ fs.flatMap Frame.bytes) ∧
         n.s.toNat + (ct ++ fs.flatMap Frame.bytes).length ≤ 0xFF ∧
         ∃ ck cd cts rest, fs = Frame.call t ck cd cts :: rest) ∨
     (t ∈ directStaticSuccs n.pc)) := by
  have hk1_t := allFolded_k1 t ht
  cases hnd : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.nmiDelay
  · refine ⟨rfl, ?_⟩
    by_cases hrts : staticMn n.pc = .RTS
    · right; left
      rcases hg.stackMetaV3 with ⟨k, d, ct, fs, hwf, hsm, hlen, hrets, _, _⟩
      obtain ⟨ret, ck, cd, cts, rest, hfs, _, hpc_r, _, _, _, _, _, _⟩ := s2_rts_from_frame n hg.base.1.1 hrts hwf hsm
      have hpair : opTable[(fetch.run n).1.toNat]! = (staticMn n.pc, staticMode n.pc) := by
        rw [fetch_eq_romByteAt n (stackInv_pc_rom n hg.base.1.1) hg.base.1.1.1]; rfl
      have heq : (NesMario.cpuTick.run n).2 =
          ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := by
        rw [cpuTick_eq_split_v3 n hg.base.1.1.2.2.1]; dsimp only; rw [hpair, hnd, ite_eq_right Bool.false_ne_true]
      have hret_eq : ret = t := by rw [heq, hpc_r] at hpc'; exact hpc'
      have hmem_t : Frame.call t ck cd cts ∈ fs := by rw [hfs, hret_eq]; exact List.mem_cons_self
      obtain ⟨p, kp, dp, hsp, hkp, hj, h3⟩ := hrets t ck cd cts hmem_t
      have hjsr_ok := (s2_cfg_props p kp dp hsp hkp).2.2.2.2.2 hj
      rw [h3] at hjsr_ok
      have htor : t = 0x92BF ∨ t = 0xBDB4 := by
        rcases hjsr_ok with hnot | ⟨h92, _⟩ | ⟨hbd, _⟩
        · exact absurd ht hnot
        · exact Or.inl h92
        · exact Or.inr hbd
      exact ⟨hrts, htor, k, d, ct, fs, hwf, hsm, hlen, ck, cd, cts, rest, hret_eq ▸ hfs⟩
    · by_cases hrti : staticMn n.pc = .RTI
      · exfalso
        have hnn := rti_ret_isNoNmi n hg.base.1 hrti hnd
        rw [hpc', hk1_t.2] at hnn; cases hnn
      · by_cases hind : staticMn n.pc = .JMP ∧ staticMode n.pc = .ind
        · left
          rcases hg.base.1.1.2.2.2.2.2 with ⟨k, d, _, _, hwf, _, _⟩
          have h8e : n.pc = 0x8E16 := (s2_cfg_props n.pc k d hwf.1 hwf.2.1).2.1 hind.1 hind.2
          have hpair : opTable[(fetch.run n).1.toNat]! = (staticMn n.pc, staticMode n.pc) := by
            rw [fetch_eq_romByteAt n (stackInv_pc_rom n hg.base.1.1) hg.base.1.1.1]; rfl
          have heq : (NesMario.cpuTick.run n).2 =
              ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := by
            rw [cpuTick_eq_split_v3 n hg.base.1.1.2.2.1]; dsimp only; rw [hpair, hnd, ite_eq_right Bool.false_ne_true]
          have hpw : romWordAt (n.pc + 1) = 0x0006 := by rw [h8e]; native_decide
          have hta := (s2_exact_pc n hg.base.1.1).2.1 hind.1 hind.2
          rw [heq, hta, hpw] at hpc'
          exact ⟨h8e, hpc'.symm⟩
        · right; right
          rw [← hpc']
          exact s2_non_call_pc_in n hg hr hnd hrts hrti hind
  · exfalso
    have hinfo := cpuTick_nmi_no_call n hg hr hnd
    rw [hinfo.1] at hpc'
    exact not_in_allFolded_8082 (hpc' ▸ ht)

private theorem no_disp_to_non_oper_cert :
    (let nonDisp :=
       [0x8215, 0x8234, 0x83A0, 0x83A3, 0x856A, 0x921B, 0xAEDF, 0xB04C,
        0xB345, 0xB347, 0xB349, 0xB34B, 0xB34E]
       ++ jumpEnginePcsV3
       ++ digitsMathLoopPcs
       ++ [0x8F7E, 0x8F80, 0x8F83, 0x8F84]
       ++ [0x84F1, 0x84F2, 0x84F3, 0x84F4, 0x84F5, 0x84F8, 0x84FA]
       ++ [0xB89C, 0xB89F, 0xB8A2]
       ++ [0xDE63, 0xDE65, 0xDE68, 0xDE6B, 0xDE6D, 0xDE6E, 0xDE70]
       ++ [0x92B3, 0x92B7, 0x92BA, 0x92BB, 0x92BC, 0x92C8]
       ++ [0xD2E3, 0xD2E5]
       ++ [0xBDB6, 0xBDB7, 0xBDB9, 0xBDBB, 0xBDBD]
       ++ [0xBDF8, 0xBDFB, 0xBDFD, 0xBDFE, 0xBE00, 0xBE01]
     dispatchSites.toList.all fun (site, len) =>
       (List.range len).all fun i => !nonDisp.contains (siteTarget site i)) = true := by
  native_decide

private theorem pred_eq_of_target (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n)
    (t : UInt16) (ht_nd : t ∈
       ([0x8215, 0x8234, 0x83A0, 0x83A3, 0x856A, 0x921B, 0xAEDF, 0xB04C,
         0xB345, 0xB347, 0xB349, 0xB34B, 0xB34E]
        ++ jumpEnginePcsV3
        ++ digitsMathLoopPcs
        ++ [0x8F7E, 0x8F80, 0x8F83, 0x8F84]
        ++ [0x84F1, 0x84F2, 0x84F3, 0x84F4, 0x84F5, 0x84F8, 0x84FA]
        ++ [0xB89C, 0xB89F, 0xB8A2]
        ++ [0xDE63, 0xDE65, 0xDE68, 0xDE6B, 0xDE6D, 0xDE6E, 0xDE70]
        ++ [0x92B3, 0x92B7, 0x92BA, 0x92BB, 0x92BC, 0x92C8]
        ++ [0xD2E3, 0xD2E5]
        ++ [0xBDB6, 0xBDB7, 0xBDB9, 0xBDBB, 0xBDBD]
        ++ [0xBDF8, 0xBDFB, 0xBDFD, 0xBDFE, 0xBE00, 0xBE01]))
    (ht_f : t ∈ allFoldedPcsV3) (hpc' : (NesMario.cpuTick.run n).2.pc = t) :
    t ∈ directStaticSuccs n.pc ∧
    (NesMario.cpuTick.run n).2 =
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := by
  obtain ⟨hnd, hcase⟩ := folded_target_pred n hg hr t ht_f hpc'
  have hpair : opTable[(fetch.run n).1.toNat]! = (staticMn n.pc, staticMode n.pc) := by
    rw [fetch_eq_romByteAt n (stackInv_pc_rom n hg.base.1.1) hg.base.1.1.1]; rfl
  have heq : (NesMario.cpuTick.run n).2 =
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := by
    rw [cpuTick_eq_split_v3 n hg.base.1.1.2.2.1]; dsimp only; rw [hpair, hnd, ite_eq_right Bool.false_ne_true]
  rcases hcase with ⟨h8e, htw⟩ | ⟨_, h92bd, _⟩ | hds
  · exfalso
    rcases hg.base.1.1.2.2.2.2.2 with ⟨k, d, ct, fs, hwf, _, _⟩
    have hje : inJumpEngine n.pc = true := by rw [h8e]; decide
    have ht_wf := hwf.2.2; rw [hje, ite_eq_left rfl] at ht_wf
    rcases ht_wf with ⟨_, _, site, len, idx, rem, rest, _, hmem, hlt, _, hjp⟩
    have h16 : ramWordAt n.ram 6 = siteTarget site idx := by
      rcases hjp with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ |
        ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, _, h6, h7⟩
      all_goals try (rw [h8e] at hp; exact absurd hp (by decide))
      exact ramWordAt_of_lo_hi n.ram 6 (siteTarget site idx) h6 h7
    have hh := List.all_eq_true.mp no_disp_to_non_oper_cert (site, len) hmem
    have h2 := List.all_eq_true.mp hh idx (List.mem_range.mpr hlt)
    rw [← h16, ← htw, List.contains_iff_mem.mpr ht_nd] at h2; cases h2
  · exfalso
    rcases h92bd with rfl | rfl <;> simp [jumpEnginePcsV3, digitsMathLoopPcs] at ht_nd
  · exact ⟨hds, heq⟩

private theorem oper_target_from_8e16 (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n)
    (t : UInt16) (ht : t ∈ operModeTargetsV3) (hpc' : (NesMario.cpuTick.run n).2.pc = t) :
    n.pc = 0x8E16 ∧ ramWordAt n.ram 6 = t ∧
    (NesMario.cpuTick.run n).2 =
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := by
  have ht_f : t ∈ allFoldedPcsV3 := by
    simp only [operModeTargetsV3, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hnd, hcase⟩ := folded_target_pred n hg hr t ht_f hpc'
  have hpair : opTable[(fetch.run n).1.toNat]! = (staticMn n.pc, staticMode n.pc) := by
    rw [fetch_eq_romByteAt n (stackInv_pc_rom n hg.base.1.1) hg.base.1.1.1]; rfl
  have heq : (NesMario.cpuTick.run n).2 =
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := by
    rw [cpuTick_eq_split_v3 n hg.base.1.1.2.2.1]; dsimp only; rw [hpair, hnd, ite_eq_right Bool.false_ne_true]
  rcases hcase with ⟨h8e, htw⟩ | ⟨_, h92bd, _⟩ | hds
  · exact ⟨h8e, htw.symm, heq⟩
  · exfalso
    simp only [operModeTargetsV3, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> rcases h92bd with h | h <;> exact absurd h (by decide)
  · exfalso
    rcases hg.base.1.1.2.2.2.2.2 with ⟨k, d, _, _, hwf, _, _⟩
    have hp := (s2_cfg_props n.pc k d hwf.1 hwf.2.1).2.2.2.2.1 t hds
    simp only [operModeTargetsV3, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hp.2.1 rfl
    · exact hp.2.2.1 rfl
    · exact hp.2.2.2.1 rfl
    · exact hp.2.2.2.2.1 rfl

private def mnByIdxV3 : Array Mn := #[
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

private theorem mnByIdxV3_ctorIdx (m : Mn) : mnByIdxV3[m.ctorIdx]?.getD .AAL = m := by
  cases m <;> rfl

local instance : LawfulBEq Mn where
  eq_of_beq {a b} h := by
    have hidx : a.ctorIdx = b.ctorIdx := beq_iff_eq.mp (by exact h)
    have ha := mnByIdxV3_ctorIdx a
    have hb := mnByIdxV3_ctorIdx b
    rw [hidx] at ha
    exact ha.symm.trans hb
  rfl {a} := Nat.beq_refl a.ctorIdx

local instance : DecidableEq Mn := fun a b =>
  if h : (a == b) = true then isTrue (beq_iff_eq.mp h)
  else isFalse fun he => h (he ▸ beq_self_eq_true a)

private def modeByIdxV3 : Array Mode := #[
  .abr, .abw, .acc, .axm, .axr, .axw, .aym, .ayr,
  .ayw, .imm, .imp, .ind, .ixr, .ixw, .iym, .iyr,
  .iyw, .rel, .zpr, .zpw, .zxr, .zxw, .zyr, .zyw]

private theorem modeByIdxV3_ctorIdx (m : Mode) : modeByIdxV3[m.ctorIdx]?.getD .abr = m := by
  cases m <;> rfl

local instance : LawfulBEq Mode where
  eq_of_beq {a b} h := by
    have hidx : a.ctorIdx = b.ctorIdx := beq_iff_eq.mp (by exact h)
    have ha := modeByIdxV3_ctorIdx a
    have hb := modeByIdxV3_ctorIdx b
    rw [hidx] at ha
    exact ha.symm.trans hb
  rfl {a} := Nat.beq_refl a.ctorIdx

local instance : DecidableEq Mode := fun a b =>
  if h : (a == b) = true then isTrue (beq_iff_eq.mp h)
  else isFalse fun he => h (he ▸ beq_self_eq_true a)

private theorem eightAgreeV3_step (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n) :
    EightModeEntryAgreeV3 (NesMario.cpuTick.run n).2 := by
  have hsi := hg.base.1.1
  have hsz := hsi.2.1
  have he := hg.eightAgreeV3
  have hr_regs := s2_addr_fetch_regs n
  have hoff_at : ∀ pc, n.pc = pc → OfficialMn (staticMn n.pc) = true := fun _ _ => by
    have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho
  obtain ⟨k0, d0, _, _, hwf0, _, _⟩ := hsi.2.2.2.2.2
  have hpred := (s2_cfg_props n.pc k0 d0 hwf0.1 hwf0.2.1).2.2.2.2.1
  have h_nd : ∀ (t : UInt16), t ∈
       ([0x8215, 0x8234, 0x83A0, 0x83A3, 0x856A, 0x921B, 0xAEDF, 0xB04C,
         0xB345, 0xB347, 0xB349, 0xB34B, 0xB34E] ++ jumpEnginePcsV3) →
      (NesMario.cpuTick.run n).2.pc = t →
      t ∈ directStaticSuccs n.pc ∧
      (NesMario.cpuTick.run n).2 =
        ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := fun t ht hpc' =>
    pred_eq_of_target n hg hr t
      (by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
        rcases ht with h1 | h2
        · simp [h1]
        · simp [h2])
      (by
        rcases List.mem_append.mp ht with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        · simp only [jumpEnginePcsV3, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) hpc'
  have h_ram_eq_of_nowr : ∀ (hnw : writesMemMn (staticMn n.pc) = false)
      (h1 : staticMn n.pc ≠ .JSR) (h2 : staticMn n.pc ≠ .PHA) (h3 : staticMn n.pc ≠ .PHP) (h4 : staticMn n.pc ≠ .BRK),
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.ram = n.ram :=
    (exec_preserves_regs_nonmod n hsi).1
  have h_oper : ∀ t ∈ operModeTargetsV3, (NesMario.cpuTick.run n).2.pc = t →
      (NesMario.cpuTick.run n).2.ram.get! 0x770 =
        (if t = 0x8231 then 0 else if t = 0xAEDC then 1 else if t = 0x838B then 2 else 3) := by
    intro t ht hpc'
    obtain ⟨h8e, hw, heq⟩ := oper_target_from_8e16 n hg hr t ht hpc'
    have hmn : staticMn n.pc = .JMP := by rw [h8e]; decide
    rw [heq, h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)]
    have h16 := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h8e
    simp only [operModeTargetsV3, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · simpa using h16.1 hw
    · simpa using h16.2.1 hw
    · simpa using h16.2.2.1 hw
    · simpa using h16.2.2.2 hw
  have hne770 : ∀ (sp : UInt8), (stackAddr sp &&& 0x7FF).toNat ≠ 0x770 := fun sp => by
    have := (ModeStep.u8_stack_arith sp).2.2.2.2.2.2.2.2; omega
  have hstk_lt : ∀ (sp : UInt8), (stackAddr sp &&& 0x7FF).toNat < 0x800 := fun sp => by
    change (stackAddr sp).toNat &&& 2047 < 2048
    exact Nat.lt_succ_of_le Nat.and_le_right
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8215 (by decide) hpc'
    have hp : n.pc = 0x8212 := (hpred 0x8215 hds).1 rfl
    have hmn : staticMn n.pc = .LDA := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .abr := by rw [hp]; native_decide
    have hrm := s2_abr_rm n hsi hmd (by rw [hp]; native_decide)
    rw [heq, h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmn]
    simp only [exec, setA, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hrm, hp]; congr 1
  · intro hpc'; simpa using h_oper 0x8231 (by decide) hpc'
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8234 (by decide) hpc'
    have hp : n.pc = 0x8231 := (hpred 0x8234 hds).2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .LDA := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .abr := by rw [hp]; native_decide
    have hrm := s2_abr_rm n hsi hmd (by rw [hp]; native_decide)
    rw [heq, h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)]
    refine ⟨he.2.1 hp, ?_⟩
    rw [hmn]; simp only [exec, setA, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hrm, hp]; congr 1
  · intro hpc'; simpa using h_oper 0xAEDC (by decide) hpc'
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xAEDF (by decide) hpc'
    have hp : n.pc = 0xAEDC := (hpred 0xAEDF hds).2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .LDA := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .abr := by rw [hp]; native_decide
    have hrm := s2_abr_rm n hsi hmd (by rw [hp]; native_decide)
    rw [heq, h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)]
    refine ⟨he.2.2.2.1 hp, ?_⟩
    rw [hmn]; simp only [exec, setA, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hrm, hp]; congr 1
  · intro hpc'; simpa using h_oper 0x838B (by decide) hpc'
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x83A0 (by decide) hpc'
    have hp : n.pc = 0x838B := (hpred 0x83A0 hds).2.2.2.2.2.2.1 rfl
    have hjs := s2_jsr_stack n hsi (by rw [hp]; native_decide) (by rw [hp]; native_decide)
    rw [heq, hjs.2.2.1, ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, hsz]) _ 0x770 _ (by omega) (hne770 _),
        ModeStep.ram_get!_set!_ne _ hsz _ 0x770 _ (by omega) (hne770 _)]
    exact he.2.2.2.2.2.1 hp
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x83A3 (by decide) hpc'
    have hp : n.pc = 0x83A0 := (hpred 0x83A3 hds).2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .LDA := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .abr := by rw [hp]; native_decide
    have hrm := s2_abr_rm n hsi hmd (by rw [hp]; native_decide)
    rw [heq, h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)]
    refine ⟨he.2.2.2.2.2.2.1 hp, ?_⟩
    rw [hmn]; simp only [exec, setA, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hrm, hp]; congr 1
  · intro hpc'; simpa using h_oper 0x9218 (by decide) hpc'
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x921B (by decide) hpc'
    have hp : n.pc = 0x9218 := (hpred 0x921B hds).2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .LDA := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .abr := by rw [hp]; native_decide
    have hrm := s2_abr_rm n hsi hmd (by rw [hp]; native_decide)
    rw [heq, h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)]
    refine ⟨he.2.2.2.2.2.2.2.2.1 hp, ?_⟩
    rw [hmn]; simp only [exec, setA, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hrm, hp]; congr 1
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x856A (by decide) hpc'
    have hp : n.pc = 0x8567 := (hpred 0x856A hds).2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .LDA := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .abr := by rw [hp]; native_decide
    have hrm := s2_abr_rm n hsi hmd (by rw [hp]; native_decide)
    rw [heq, h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmn]
    simp only [exec, setA, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hrm, hp]; congr 1
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xB04C (by decide) hpc'
    have hp : n.pc = 0xB04A := (hpred 0xB04C hds).2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .LDA := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .zpr := by rw [hp]; native_decide
    have hrm := s2_zpr_rm n hsi hmd
    rw [heq, h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmn]
    simp only [exec, setA, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hrm, hp]; congr 1
  · intro hpc'
    rcases hpc' with h5 | h7 | h9 | h11 | h14
    · obtain ⟨hds, heq⟩ := h_nd 0xB345 (by decide) h5
      have hp : n.pc = 0xB343 := (hpred 0xB345 hds).2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      have hmn : staticMn n.pc = .LDA := by rw [hp]; native_decide
      have hmd : staticMode n.pc = .zpr := by rw [hp]; native_decide
      have hrm := s2_zpr_rm n hsi hmd
      rw [heq, h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmn]
      simp only [exec, setA, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hrm, hp]; congr 1
    · obtain ⟨hds, heq⟩ := h_nd 0xB347 (by decide) h7
      have hp : n.pc = 0xB345 := (hpred 0xB347 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      have hmn : staticMn n.pc = .CMP := by rw [hp]; native_decide
      rw [heq, h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide),
          (exec_a_eq_of_nomodA _ (hoff_at _ hp) (by rw [hmn]; decide) _).trans hr_regs.2.1]
      exact he.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inl hp)
    · obtain ⟨hds, heq⟩ := h_nd 0xB349 (by decide) h9
      have hp : n.pc = 0xB347 := (hpred 0xB349 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      have hmn : staticMn n.pc = .BEQ := by rw [hp]; native_decide
      rw [heq, h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide),
          (exec_a_eq_of_nomodA _ (hoff_at _ hp) (by rw [hmn]; decide) _).trans hr_regs.2.1]
      exact he.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inr (Or.inl hp))
    · obtain ⟨hds, heq⟩ := h_nd 0xB34B (by decide) h11
      have hp : n.pc = 0xB349 := (hpred 0xB34B hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      have hmn : staticMn n.pc = .LDY := by rw [hp]; native_decide
      rw [heq, h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide),
          (exec_a_eq_of_nomodA _ (hoff_at _ hp) (by rw [hmn]; decide) _).trans hr_regs.2.1]
      exact he.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inr (Or.inr (Or.inl hp)))
    · obtain ⟨hds, heq⟩ := h_nd 0xB34E (by decide) h14
      have hps : n.pc = 0xB347 ∨ n.pc = 0xB34B := (hpred 0xB34E hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      rcases hps with hp | hp
      · have hmn : staticMn n.pc = .BEQ := by rw [hp]; native_decide
        rw [heq, h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide),
            (exec_a_eq_of_nomodA _ (hoff_at _ hp) (by rw [hmn]; decide) _).trans hr_regs.2.1]
        exact he.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inr (Or.inl hp))
      · have hmn : staticMn n.pc = .STY := by rw [hp]; native_decide
        have hmd : staticMode n.pc = .abw := by rw [hp]; native_decide
        have hram := s2_store_abw_ram n hsi hmd (Or.inr (Or.inr hmn)) (by rw [hp]; native_decide)
        rw [heq, hram, (exec_a_eq_of_nomodA _ (hoff_at _ hp) (by rw [hmn]; decide) _).trans hr_regs.2.1,
            ModeStep.ram_get!_set!_ne _ hsz _ 0x1D _ (by omega) (by rw [hp]; native_decide)]
        exact he.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inl hp))))
  · -- 0x8E04
    intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8E04 (by decide) hpc'
    have ⟨hjsr, _, ⟨len, hlen_mem⟩⟩ := (hpred 0x8E04 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmd : staticMode n.pc = .abw := by
      rcases hsi.2.2.2.2.2 with ⟨k, d, _, _, hwf, _, _⟩
      have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && staticMn e.1 == .JSR then staticMode e.1 == .abw else true) = true := by native_decide
      have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
      simp only [hwf.2.1, hjsr, show (Mn.JSR == Mn.JSR) = true by rfl] at hh
      cases hm : staticMode n.pc <;> rw [hm] at hh <;> first | rfl | exact absurd hh (by decide)
    have hjs := s2_jsr_stack n hsi hjsr hmd
    have hlt_len : n.a.toNat < len := (reducedStepSide_of_globalSafeInvV3 n hg hr).1 len hlen_mem
    have hs_eq : stackWord ((NesMario.cpuTick.run n).2.ram) ((NesMario.cpuTick.run n).2.s + 1) = n.pc + 2 := by
      rw [heq, hjs.2.1, hjs.2.2.1]
      have ha1 : n.s - 2 + 1 = n.s - 1 := by
        apply UInt8.toNat.inj; simp only [UInt8.toNat_add, UInt8.toNat_sub]; have := n.s.toNat_lt
        change ((254 + n.s.toNat) % 256 + 1) % 256 = (255 + n.s.toNat) % 256; omega
      have ha2 : n.s - 1 + 1 = n.s := by
        apply UInt8.toNat.inj; simp only [UInt8.toNat_add, UInt8.toNat_sub]; have := n.s.toNat_lt
        change ((255 + n.s.toNat) % 256 + 1) % 256 = n.s.toNat; omega
      apply stackWord_eq_of_site
      · rw [ha1]; exact ModeStep.ram_get!_set!_eq _ (by rw [ByteArray.size_set!, hsz]) _ _ (hstk_lt _)
      · rw [ha1, ha2]
        rw [ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, hsz]) _ _ _ (hstk_lt _) (by
          have h1 := ModeStep.u8_stack_arith (n.s - 1); have h2 := ModeStep.u8_stack_arith n.s; omega)]
        exact ModeStep.ram_get!_set!_eq _ hsz _ _ (hstk_lt _)
    dsimp only; rw [hs_eq, UInt16.add_sub_cancel]
    refine ⟨len, hlen_mem, by rw [heq, hjs.2.2.2.1]; exact hlt_len, fun h82 => ?_⟩
    rw [heq, hjs.2.2.2.1, hjs.2.2.1]
    rw [ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, hsz]) _ 0x770 _ (by omega) (hne770 _),
        ModeStep.ram_get!_set!_ne _ hsz _ 0x770 _ (by omega) (hne770 _)]
    exact he.1 h82
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8E05 (by decide) hpc'
    have hp : n.pc = 0x8E04 := (hpred 0x8E05 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .AAL := by rw [hp]; native_decide
    obtain ⟨len, hmem, hlt, he82⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp
    have hlen100 : len ≤ 100 := (cfgV3_parts.2.2.2.2.1 _ len hmem).1
    have hram := h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)
    have hs := (exec_s_eq_of_nomodS _ (hoff_at _ hp) (by rw [hmn]; decide) _).trans hr_regs.2.2.2.2.2.1
    rw [heq, hram, hs]
    refine ⟨len, n.a.toNat, hmem, hlt, ?_, fun h82 => by rw [he82 h82]⟩
    rw [hmn]; simp only [exec, accOp, aslF, flag, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
    rw [hr_regs.2.1]
    have := (u8_double_half n.a.toNat (by omega)).1; simpa using this
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8E06 (by decide) hpc'
    have hp : n.pc = 0x8E05 := (hpred 0x8E06 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .TAY := by rw [hp]; native_decide
    obtain ⟨len, idx, hmem, hlt, ha, he82⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp
    have hram := h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)
    have hs := (exec_s_eq_of_nomodS _ (hoff_at _ hp) (by rw [hmn]; decide) _).trans hr_regs.2.2.2.2.2.1
    rw [heq, hram, hs]
    refine ⟨len, idx, hmem, hlt, ?_, he82⟩
    rw [hmn]; simp only [exec, setY, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hr_regs.2.1, ha]
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8E07 (by decide) hpc'
    have hp : n.pc = 0x8E06 := (hpred 0x8E07 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .PLA := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .imp := by rw [hp]; native_decide
    obtain ⟨len, idx, hmem, hlt, hy, he82⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp
    have hpl := s2_pla_pop n hmn hmd
    rw [heq, hpl.2.2.2.2.2.1, hpl.2.1, hpl.2.2.1, hpl.2.2.2.2.1]
    exact ⟨len, idx, hmem, hlt, hy, he82⟩
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8E09 (by decide) hpc'
    have hp : n.pc = 0x8E07 := (hpred 0x8E09 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .STA := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .zpw := by rw [hp]; native_decide
    obtain ⟨len, idx, hmem, hlt, hy, he82⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp
    have hram := s2_store_zpw_ram n hsi hmd (Or.inl hmn)
    rw [hmn] at hram; dsimp only at hram
    have hs := (exec_s_eq_of_nomodS _ (hoff_at _ hp) (by rw [hmn]; decide) _).trans hr_regs.2.2.2.2.2.1
    have hy' := (exec_y_eq_of_nomodY _ (hoff_at _ hp) (by rw [hmn]; decide) _).trans hr_regs.2.2.2.1
    have h4 : (romByteAt (n.pc + 1)).toNat = 4 := by rw [hp]; native_decide
    have hstk_ne4 : (stackAddr (n.s + 1) &&& 0x7FF).toNat ≠ 4 := by
      have := (ModeStep.u8_stack_arith (n.s + 1)).2.2.2.2.2.2.2.1; omega
    rw [heq, hs, hy', hmn, hram, h4, ModeStep.ram_get!_set!_eq _ hsz 4 _ (by omega),
        ModeStep.ram_get!_set!_ne _ hsz 4 _ _ (hstk_lt _) hstk_ne4.symm,
        ModeStep.ram_get!_set!_ne _ hsz 4 0x770 _ (by omega) (by decide)]
    exact ⟨len, idx, hmem, hlt, hy, he82⟩
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8E0A (by decide) hpc'
    have hp : n.pc = 0x8E09 := (hpred 0x8E0A hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .PLA := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .imp := by rw [hp]; native_decide
    obtain ⟨len, idx, hmem, hlt, hy, he82⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp
    have hpl := s2_pla_pop n hmn hmd
    rw [heq, hpl.2.2.2.2.2.1, hpl.2.2.1, hpl.2.2.2.2.1]
    exact ⟨len, idx, hmem, hlt, hy, he82⟩
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8E0C (by decide) hpc'
    have hp : n.pc = 0x8E0A := (hpred 0x8E0C hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .STA := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .zpw := by rw [hp]; native_decide
    obtain ⟨len, idx, hmem, hlt, hy, he82⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp
    have hram := s2_store_zpw_ram n hsi hmd (Or.inl hmn)
    rw [hmn] at hram; dsimp only at hram
    have hy' := (exec_y_eq_of_nomodY _ (hoff_at _ hp) (by rw [hmn]; decide) _).trans hr_regs.2.2.2.1
    have h5 : (romByteAt (n.pc + 1)).toNat = 5 := by rw [hp]; native_decide
    rw [heq, hy', hmn, hram, h5]
    dsimp only [ramWordAt]
    rw [ModeStep.ram_get!_set!_ne _ hsz 5 4 _ (by omega) (by decide),
        ModeStep.ram_get!_set!_eq _ hsz 5 _ (by omega),
        ModeStep.ram_get!_set!_ne _ hsz 5 0x770 _ (by omega) (by decide)]
    exact ⟨len, idx, hmem, hlt, hy, he82⟩
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8E0D (by decide) hpc'
    have hp : n.pc = 0x8E0C := (hpred 0x8E0D hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .INY := by rw [hp]; native_decide
    obtain ⟨len, idx, hmem, hlt, hy, he82⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp
    have hlen100 : len ≤ 100 := (cfgV3_parts.2.2.2.2.1 _ len hmem).1
    have hram := h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)
    rw [heq, hram]
    refine ⟨len, idx, hmem, hlt, ?_, he82⟩
    rw [hmn]; simp only [exec, setY, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hr_regs.2.2.2.1, hy]
    exact (u8_double_half idx (by omega)).2.1
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8E0F (by decide) hpc'
    have hp : n.pc = 0x8E0D := (hpred 0x8E0F hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .LDA := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .iyr := by rw [hp]; native_decide
    obtain ⟨len, idx, hmem, hlt, hy, he82⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp
    have hlen100 : len ≤ 100 := (cfgV3_parts.2.2.2.2.1 _ len hmem).1
    have hw_eq : ramWordAt n.ram 4 = (ramWordAt n.ram 4 - 2) + 2 := (UInt16.sub_add_cancel _ _).symm
    have hge_r : ramWordAt n.ram 4 + n.y.toUInt16 ≥ 0x8000 := by
      rw [hw_eq, hy]; exact (siteTarget_ge_8000 _ len idx hmem hlt).1
    have hrm := s2_iyr_rm_rom n hsi hmd 0x04 (by rw [hp]; native_decide) (by decide) hge_r
    have hram := h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)
    have hy' := (exec_y_eq_of_nomodY _ (hoff_at _ hp) (by rw [hmn]; decide) _).trans hr_regs.2.2.2.1
    rw [heq, hram, hy']
    refine ⟨len, idx, hmem, hlt, hy, ?_, he82⟩
    rw [hmn]; simp only [exec, setA, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
    rw [hrm, show (0x04 : UInt8).toNat = 4 by rfl, hw_eq, hy]
    have hsb := (siteTarget_bytes (ramWordAt n.ram 4 - 2) idx (by omega)).1
    simpa only [UInt16.add_sub_cancel] using hsb
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8E11 (by decide) hpc'
    have hp : n.pc = 0x8E0F := (hpred 0x8E11 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .STA := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .zpw := by rw [hp]; native_decide
    obtain ⟨len, idx, hmem, hlt, hy, ha, he82⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp
    have hram := s2_store_zpw_ram n hsi hmd (Or.inl hmn)
    rw [hmn] at hram; dsimp only at hram
    have hy' := (exec_y_eq_of_nomodY _ (hoff_at _ hp) (by rw [hmn]; decide) _).trans hr_regs.2.2.2.1
    have h6 : (romByteAt (n.pc + 1)).toNat = 6 := by rw [hp]; native_decide
    rw [heq, hy', hmn, hram, h6]
    have h45 : ramWordAt (n.ram.set! 6 n.a) 4 = ramWordAt n.ram 4 := by
      dsimp only [ramWordAt]
      rw [ModeStep.ram_get!_set!_ne _ hsz 6 4 _ (by omega) (by decide),
          ModeStep.ram_get!_set!_ne _ hsz 6 5 _ (by omega) (by decide)]
    rw [h45, ModeStep.ram_get!_set!_eq _ hsz 6 _ (by omega),
        ModeStep.ram_get!_set!_ne _ hsz 6 0x770 _ (by omega) (by decide)]
    exact ⟨len, idx, hmem, hlt, hy, ha, he82⟩
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8E12 (by decide) hpc'
    have hp : n.pc = 0x8E11 := (hpred 0x8E12 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .INY := by rw [hp]; native_decide
    obtain ⟨len, idx, hmem, hlt, hy, h6, he82⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp
    have hlen100 : len ≤ 100 := (cfgV3_parts.2.2.2.2.1 _ len hmem).1
    have hram := h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)
    rw [heq, hram]
    refine ⟨len, idx, hmem, hlt, ?_, h6, he82⟩
    rw [hmn]; simp only [exec, setY, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hr_regs.2.2.2.1, hy]
    exact (u8_double_half idx (by omega)).2.2
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8E14 (by decide) hpc'
    have hp : n.pc = 0x8E12 := (hpred 0x8E14 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .LDA := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .iyr := by rw [hp]; native_decide
    obtain ⟨len, idx, hmem, hlt, hy, h6, he82⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp
    have hlen100 : len ≤ 100 := (cfgV3_parts.2.2.2.2.1 _ len hmem).1
    have hw_eq : ramWordAt n.ram 4 = (ramWordAt n.ram 4 - 2) + 2 := (UInt16.sub_add_cancel _ _).symm
    have hge_r : ramWordAt n.ram 4 + n.y.toUInt16 ≥ 0x8000 := by
      rw [hw_eq, hy]; exact (siteTarget_ge_8000 _ len idx hmem hlt).2
    have hrm := s2_iyr_rm_rom n hsi hmd 0x04 (by rw [hp]; native_decide) (by decide) hge_r
    have hram := h_ram_eq_of_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)
    rw [heq, hram]
    refine ⟨ramWordAt n.ram 4 - 2, len, idx, hmem, hlt, h6, ?_, he82⟩
    rw [hmn]; simp only [exec, setA, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
    rw [hrm, show (0x04 : UInt8).toNat = 4 by rfl, hw_eq, hy]
    have hsb := (siteTarget_bytes (ramWordAt n.ram 4 - 2) idx (by omega)).2
    simpa only [UInt16.add_sub_cancel] using hsb
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8E16 (by decide) hpc'
    have hp : n.pc = 0x8E14 := (hpred 0x8E16 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .STA := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .zpw := by rw [hp]; native_decide
    obtain ⟨s, len, idx, hmem, hlt, h6, ha, he82⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp
    have hram := s2_store_zpw_ram n hsi hmd (Or.inl hmn)
    rw [hmn] at hram; dsimp only at hram
    have h7 : (romByteAt (n.pc + 1)).toNat = 7 := by rw [hp]; native_decide
    rw [heq, hmn, hram, h7]
    have hw6 : ramWordAt (n.ram.set! 7 n.a) 6 = siteTarget s idx :=
      ramWordAt_of_lo_hi _ 6 (siteTarget s idx)
        (by rw [ModeStep.ram_get!_set!_ne _ hsz 7 6 _ (by omega) (by decide)]; exact h6)
        (by rw [ModeStep.ram_get!_set!_eq _ hsz 7 _ (by omega)]; exact ha)
    have h770 : (n.ram.set! 7 n.a).get! 0x770 = n.ram.get! 0x770 :=
      ModeStep.ram_get!_set!_ne _ hsz 7 0x770 _ (by omega) (by decide)
    rw [hw6, h770]
    by_cases hs82 : s = 0x8215
    · subst hs82
      have hbi := (cfgV3_parts.2.2.2.2.1 0x8215 len hmem).2.2.2.2.1 rfl
      have hm_eq : idx = (n.ram.get! 0x770).toNat := he82 rfl
      have hlt4 : idx < 4 := by rw [← hbi.1]; exact hlt
      have h4 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl
      · rw [hbi.2.1]; refine ⟨fun _ => UInt8.toNat.inj (by change (n.ram.get! 0x770).toNat = 0; omega), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · rw [hbi.2.2.1]; refine ⟨fun h => absurd h (by decide), fun _ => UInt8.toNat.inj (by change (n.ram.get! 0x770).toNat = 1; omega), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · rw [hbi.2.2.2.1]; refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => UInt8.toNat.inj (by change (n.ram.get! 0x770).toNat = 2; omega), fun h => absurd h (by decide)⟩
      · rw [hbi.2.2.2.2]; refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => UInt8.toNat.inj (by change (n.ram.get! 0x770).toNat = 3; omega)⟩
    · have hno := (cfgV3_parts.2.2.2.2.1 s len hmem).2.2.2.2.2 hs82 idx hlt
      exact ⟨fun h => absurd (by rw [h]; decide : siteTarget s idx ∈ operModeTargetsV3) hno,
             fun h => absurd (by rw [h]; decide : siteTarget s idx ∈ operModeTargetsV3) hno,
             fun h => absurd (by rw [h]; decide : siteTarget s idx ∈ operModeTargetsV3) hno,
             fun h => absurd (by rw [h]; decide : siteTarget s idx ∈ operModeTargetsV3) hno⟩

/-! ### `DigitsMathLoopSafeV3`, `LocalAbsXSafeV3`, `FlagpoleWriterSafeV3` -/

private theorem digitsMathV3_step (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n) :
    DigitsMathLoopSafeV3 (NesMario.cpuTick.run n).2 := by
  have hsi := hg.base.1.1
  have hd := hg.digitsMathV3
  have hr_regs := s2_addr_fetch_regs n
  have hoff_at : OfficialMn (staticMn n.pc) = true := by
    have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho
  obtain ⟨k0, d0, _, _, hwf0, _, _⟩ := hsi.2.2.2.2.2
  have hpred := (s2_cfg_props n.pc k0 d0 hwf0.1 hwf0.2.1).2.2.2.2.1
  have hcore_ok : ∀ pc ∈ digitsMathLoopCorePcs,
      (pc = 0x8F79 ∧ staticMn pc = .DEX) ∨
      (staticMn pc ≠ .DEX ∧ staticMn pc ≠ .LDX ∧ staticMn pc ≠ .TAX ∧ staticMn pc ≠ .TSX ∧
       staticMn pc ≠ .INX ∧ staticMn pc ≠ .BRK) := by
    intro pc hm
    have hh := List.all_eq_true.mp digitsMathCoreV3Cert_true pc hm
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      bne_of_beq_iff mn_beq_DEX, bne_of_beq_iff mn_beq_LDX, bne_of_beq_iff mn_beq_TAX,
      bne_of_beq_iff mn_beq_TSX, bne_of_beq_iff mn_beq_INX, bne_of_beq_iff mn_beq_BRK] at hh
    rcases hh with ⟨h1, h2⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2, h3, h4, h5, h6⟩
  have h_nd : ∀ (t : UInt16), t ∈ digitsMathLoopPcs → (NesMario.cpuTick.run n).2.pc = t →
      t ∈ directStaticSuccs n.pc ∧
      (NesMario.cpuTick.run n).2 =
        ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := fun t ht hpc' =>
    pred_eq_of_target n hg hr t (by simp [ht]) (by
      simp only [allFoldedPcsV3, digitsMathLoopPcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h]) hpc'
  constructor
  · intro hm
    have hmem_l : (NesMario.cpuTick.run n).2.pc ∈ digitsMathLoopPcs := by
      simp only [digitsMathLoopCorePcs, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> (rw [h]; decide)
    obtain ⟨hds, heq⟩ := h_nd _ hmem_l rfl
    by_cases h68 : (NesMario.cpuTick.run n).2.pc = 0x8F68
    · rw [h68] at hds
      have hps : n.pc = 0x8F66 ∨ n.pc = 0x8F7A :=
        (hpred 0x8F68 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      rcases hps with hp | hp
      · have hmn : staticMn n.pc = .LDX := by rw [hp]; native_decide
        have hmd : staticMode n.pc = .imm := by rw [hp]; native_decide
        have hrm := s2_imm_rm n hsi hmd
        rw [heq, hmn]; simp only [exec, setX, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hrm, hp]; native_decide
      · have hmn : staticMn n.pc = .BPL := by rw [hp]; native_decide
        have hmd : staticMode n.pc = .rel := by rw [hp]; native_decide
        have hbr := s2_branch_succs n hsi .BPL (Flag.N, false) rfl hmn hmd
        rw [heq, hbr.2.2.1]
        have h7a := hd.2 hp
        rcases h7a with hle | hneg
        · exact hle
        · exfalso
          have hf_eq : (if BranchCond .BPL n.p then n.pc + 2 + signExtend (romByteAt (n.pc + 1)) else n.pc + 2) = 0x8F68 := by
            rw [← hbr.2.2.2.2.2.2.2, ← heq, h68]
          have hcond : BranchCond .BPL n.p = false := by
            dsimp [BranchCond]; simp [bne_iff_ne.mpr hneg]
          rw [hcond, ite_eq_right Bool.false_ne_true, hp] at hf_eq
          exact absurd hf_eq (by decide)
    · have hpc_core : n.pc ∈ digitsMathLoopCorePcs :=
        (hpred _ hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hm h68
      rcases hcore_ok n.pc hpc_core with ⟨h79, _⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
      · exfalso
        have : (NesMario.cpuTick.run n).2.pc = 0x8F7A := by
          have hmd79 : staticMode 0x8F79 = .imp := by native_decide
          have hx_pc := (s2_exact_pc n hsi).2.2.2 (by rw [h79]; native_decide) (by rw [h79]; native_decide)
            (by rw [h79]; native_decide) (by rw [h79]; native_decide) (by rw [h79]; native_decide)
            (by rw [h79]; native_decide) (by rw [h79]; native_decide)
          rw [heq, hx_pc, h79, hmd79]; rfl
        rw [this] at hm; exact absurd hm (by decide)
      · rw [heq, (exec_x_eq_of_nomodX _ hoff_at ⟨h1, h2, h3, h4, h5, h6⟩ _).trans hr_regs.2.2.1]
        exact hd.1 hpc_core
  · intro hpc'
    obtain ⟨hds, heq⟩ := h_nd 0x8F7A (by decide) hpc'
    have hp : n.pc = 0x8F79 :=
      (hpred 0x8F7A hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .DEX := by rw [hp]; native_decide
    have hle : n.x.toNat ≤ 5 := hd.1 (by rw [hp]; decide)
    rw [heq, hmn]; simp only [exec, setX, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
    rw [hr_regs.2.2.1, u8_setNZ_N]
    by_cases hz : n.x.toNat = 0
    · right
      have hxlt := n.x.toNat_lt
      have : (n.x - 1).toNat = 255 := by rw [UInt8.toNat_sub]; change (255 + n.x.toNat) % 256 = 255; omega
      omega
    · left
      have hxlt := n.x.toNat_lt
      have : (n.x - 1).toNat = n.x.toNat - 1 := by rw [UInt8.toNat_sub]; change (255 + n.x.toNat) % 256 = n.x.toNat - 1; omega
      omega

private theorem localAbsXV3_step (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n) :
    LocalAbsXSafeV3 (NesMario.cpuTick.run n).2 := by
  have hsi := hg.base.1.1
  have hl := hg.localAbsXV3
  have hr_regs := s2_addr_fetch_regs n
  have hoff_at : OfficialMn (staticMn n.pc) = true := by
    have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho
  obtain ⟨k0, d0, _, _, hwf0, _, _⟩ := hsi.2.2.2.2.2
  have hpred := (s2_cfg_props n.pc k0 d0 hwf0.1 hwf0.2.1).2.2.2.2.1
  have h_nd : ∀ (t : UInt16), t ∈
      [0x84F1, 0x84F2, 0x84F3, 0x84F4, 0x84F5, 0x84F8, 0x84FA, 0x8F80, 0x8F83, 0x8F84, 0xB89C, 0xB89F, 0xB8A2] →
      (NesMario.cpuTick.run n).2.pc = t →
      t ∈ directStaticSuccs n.pc ∧
      (NesMario.cpuTick.run n).2 =
        ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := fun t ht hpc' =>
    pred_eq_of_target n hg hr t (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) hpc'
  have hlsr : ∀ (k : Nat), (staticMn n.pc = .LAR) → n.a.toNat ≤ k →
      (((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2).a.toNat ≤ k / 2 := by
    intro k hmn hk
    rw [hmn]; simp only [exec, accOp, lsrF, flag, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
    rw [hr_regs.2.1]
    change (n.a.toNat >>> 1) ≤ k / 2
    rw [Nat.shiftRight_eq_div_pow]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x84F1 (by decide) hpc'
    have hp : n.pc = 0x84F0 := (hpred 0x84F1 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    rw [heq]; have := hlsr 255 (by rw [hp]; native_decide) (by have := n.a.toNat_lt; omega); omega
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x84F2 (by decide) hpc'
    have hp : n.pc = 0x84F1 := (hpred 0x84F2 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    rw [heq]; have := hlsr 0x7F (by rw [hp]; native_decide) (hl.1 hp); omega
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x84F3 (by decide) hpc'
    have hp : n.pc = 0x84F2 := (hpred 0x84F3 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    rw [heq]; have := hlsr 0x3F (by rw [hp]; native_decide) (hl.2.1 hp); omega
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x84F4 (by decide) hpc'
    have hp : n.pc = 0x84F3 := (hpred 0x84F4 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    rw [heq]; have := hlsr 0x1F (by rw [hp]; native_decide) (hl.2.2.1 hp); omega
  · intro hpc'
    rcases hpc' with h5 | h8 | h10
    · obtain ⟨hds, heq⟩ := h_nd 0x84F5 (by decide) h5
      have hp : n.pc = 0x84F4 := (hpred 0x84F5 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      have hmn : staticMn n.pc = .TAX := by rw [hp]; native_decide
      rw [heq, hmn]; simp only [exec, setX, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hr_regs.2.1]; exact hl.2.2.2.1 hp
    · obtain ⟨hds, heq⟩ := h_nd 0x84F8 (by decide) h8
      have hp : n.pc = 0x84F5 := (hpred 0x84F8 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      have hmn : staticMn n.pc = .LDA := by rw [hp]; native_decide
      rw [heq, (exec_x_eq_of_nomodX _ hoff_at (by rw [hmn]; decide) _).trans hr_regs.2.2.1]
      exact hl.2.2.2.2.1 (Or.inl hp)
    · obtain ⟨hds, heq⟩ := h_nd 0x84FA (by decide) h10
      have hp : n.pc = 0x84F8 := (hpred 0x84FA hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      have hmn : staticMn n.pc = .AND := by rw [hp]; native_decide
      rw [heq, (exec_x_eq_of_nomodX _ hoff_at (by rw [hmn]; decide) _).trans hr_regs.2.2.1]
      exact hl.2.2.2.2.1 (Or.inr (Or.inl hp))
  · intro hpc'
    rcases hpc' with h80 | h83
    · obtain ⟨hds, heq⟩ := h_nd 0x8F80 (by decide) h80
      have hps : n.pc = 0x8F7E ∨ n.pc = 0x8F84 :=
        (hpred 0x8F80 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      rcases hps with hp | hp
      · have hmn : staticMn n.pc = .LDX := by rw [hp]; native_decide
        have hmd : staticMode n.pc = .imm := by rw [hp]; native_decide
        have hrm := s2_imm_rm n hsi hmd
        rw [heq, hmn]; simp only [exec, setX, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hrm, hp]; native_decide
      · have hmn : staticMn n.pc = .BPL := by rw [hp]; native_decide
        have hmd : staticMode n.pc = .rel := by rw [hp]; native_decide
        have hbr := s2_branch_succs n hsi .BPL (Flag.N, false) rfl hmn hmd
        rw [heq, hbr.2.2.1]
        rcases hl.2.2.2.2.2.2.1 hp with hle | hneg
        · exact hle
        · exfalso
          have hf_eq : (if BranchCond .BPL n.p then n.pc + 2 + signExtend (romByteAt (n.pc + 1)) else n.pc + 2) = 0x8F80 := by
            rw [← hbr.2.2.2.2.2.2.2, ← heq, h80]
          have hcond : BranchCond .BPL n.p = false := by dsimp [BranchCond]; simp [bne_iff_ne.mpr hneg]
          rw [hcond, ite_eq_right Bool.false_ne_true, hp] at hf_eq; exact absurd hf_eq (by decide)
    · obtain ⟨hds, heq⟩ := h_nd 0x8F83 (by decide) h83
      have hp : n.pc = 0x8F80 := (hpred 0x8F83 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      have hmn : staticMn n.pc = .STA := by rw [hp]; native_decide
      rw [heq, (exec_x_eq_of_nomodX _ hoff_at (by rw [hmn]; decide) _).trans hr_regs.2.2.1]
      exact hl.2.2.2.2.2.1 (Or.inl hp)
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x8F84 (by decide) hpc'
    have hp : n.pc = 0x8F83 := (hpred 0x8F84 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .DEX := by rw [hp]; native_decide
    have hle : n.x.toNat ≤ 6 := hl.2.2.2.2.2.1 (Or.inr hp)
    rw [heq, hmn]; simp only [exec, setX, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
    rw [hr_regs.2.2.1, u8_setNZ_N]
    by_cases hz : n.x.toNat = 0
    · right
      have hxlt := n.x.toNat_lt
      have : (n.x - 1).toNat = 255 := by rw [UInt8.toNat_sub]; change (255 + n.x.toNat) % 256 = 255; omega
      omega
    · left
      have hxlt := n.x.toNat_lt
      have : (n.x - 1).toNat = n.x.toNat - 1 := by rw [UInt8.toNat_sub]; change (255 + n.x.toNat) % 256 = n.x.toNat - 1; omega
      omega
  · intro hpc'
    rcases hpc' with h9c | h9f
    · obtain ⟨hds, heq⟩ := h_nd 0xB89C (by decide) h9c
      have hp : n.pc = 0xB899 := (hpred 0xB89C hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      have hmn : staticMn n.pc = .LDY := by rw [hp]; native_decide
      have hmd : staticMode n.pc = .abr := by rw [hp]; native_decide
      have hrm := s2_abr_rm n hsi hmd (by rw [hp]; native_decide)
      rw [heq, hmn]; simp only [exec, setY, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
      rw [hrm, hp, show (romWordAt (0xB899 + 1) &&& 0x7FF).toNat = 0x10F by native_decide]
      exact hg.base.2.2.2.1
    · obtain ⟨hds, heq⟩ := h_nd 0xB89F (by decide) h9f
      have hp : n.pc = 0xB89C := (hpred 0xB89F hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      have hmn : staticMn n.pc = .LDA := by rw [hp]; native_decide
      rw [heq, (exec_y_eq_of_nomodY _ hoff_at (by rw [hmn]; decide) _).trans hr_regs.2.2.2.1]
      exact hl.2.2.2.2.2.2.2.1 (Or.inl hp)
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xB8A2 (by decide) hpc'
    have hp : n.pc = 0xB89F := (hpred 0xB8A2 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .LDX := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .ayr := by rw [hp]; native_decide
    have hy5 : n.y.toNat < 5 := hl.2.2.2.2.2.2.2.1 (Or.inr hp)
    have hge : romWordAt (n.pc + 1) + n.y.toUInt16 ≥ 0x8000 := by
      rw [hp, show romWordAt (0xB89F + 1) = 0xB850 by native_decide]
      rw [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.toNat_add]; change 0x8000 ≤ (0xB850 + n.y.toNat) % 65536; omega
    have hrm := s2_ayr_rm_rom n hsi hmd hge
    rw [heq, hmn]; simp only [exec, setX, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
    rw [hrm, hp, show romWordAt (0xB89F + 1) = 0xB850 by native_decide]
    have h5 : n.y = 0 ∨ n.y = 1 ∨ n.y = 2 ∨ n.y = 3 ∨ n.y = 4 := by
      have : n.y.toNat = 0 ∨ n.y.toNat = 1 ∨ n.y.toNat = 2 ∨ n.y.toNat = 3 ∨ n.y.toNat = 4 := by omega
      rcases this with h | h | h | h | h
      · exact Or.inl (UInt8.toNat.inj h)
      · exact Or.inr (Or.inl (UInt8.toNat.inj h))
      · exact Or.inr (Or.inr (Or.inl (UInt8.toNat.inj h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat.inj h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (UInt8.toNat.inj h))))
    rcases h5 with h|h|h|h|h <;> (rw [h]; native_decide)

private theorem flagpoleWriterV3_step (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n) :
    FlagpoleWriterSafeV3 (NesMario.cpuTick.run n).2 := by
  have hsi := hg.base.1.1
  have hf := hg.flagpoleWriterV3
  have hr_regs := s2_addr_fetch_regs n
  have hoff_at : OfficialMn (staticMn n.pc) = true := by
    have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho
  obtain ⟨k0, d0, _, _, hwf0, _, _⟩ := hsi.2.2.2.2.2
  have hpred := (s2_cfg_props n.pc k0 d0 hwf0.1 hwf0.2.1).2.2.2.2.1
  have h_nd : ∀ (t : UInt16), t ∈ [0xDE63, 0xDE65, 0xDE68, 0xDE6B, 0xDE6D, 0xDE6E, 0xDE70] →
      (NesMario.cpuTick.run n).2.pc = t →
      t ∈ directStaticSuccs n.pc ∧
      (NesMario.cpuTick.run n).2 =
        ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := fun t ht hpc' =>
    pred_eq_of_target n hg hr t (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) hpc'
  refine ⟨?_, ?_, ?_⟩
  · intro hpc'
    rcases hpc' with h3 | h5 | h8 | hb | hd
    · obtain ⟨hds, heq⟩ := h_nd 0xDE63 (by decide) h3
      have hp : n.pc = 0xDE61 := (hpred 0xDE63 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      have hmn : staticMn n.pc = .LDX := by rw [hp]; native_decide
      have hmd : staticMode n.pc = .imm := by rw [hp]; native_decide
      have hrm := s2_imm_rm n hsi hmd
      rw [heq, hmn]; simp only [exec, setX, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hrm, hp]; native_decide
    · obtain ⟨hds, heq⟩ := h_nd 0xDE65 (by decide) h5
      have hp : n.pc = 0xDE63 := (hpred 0xDE65 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      have hmn : staticMn n.pc = .LDA := by rw [hp]; native_decide
      rw [heq, (exec_x_eq_of_nomodX _ hoff_at (by rw [hmn]; decide) _).trans hr_regs.2.2.1]
      exact hf.1 (Or.inl hp)
    · obtain ⟨hds, heq⟩ := h_nd 0xDE68 (by decide) h8
      have hps : n.pc = 0xDE65 ∨ n.pc = 0xDE6E :=
        (hpred 0xDE68 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      rcases hps with hp | hp
      · have hmn : staticMn n.pc = .STA := by rw [hp]; native_decide
        rw [heq, (exec_x_eq_of_nomodX _ hoff_at (by rw [hmn]; decide) _).trans hr_regs.2.2.1]
        exact hf.1 (Or.inr (Or.inl hp))
      · have hmn : staticMn n.pc = .BNE := by rw [hp]; native_decide
        have hmd : staticMode n.pc = .rel := by rw [hp]; native_decide
        have hbr := s2_branch_succs n hsi .BNE (Flag.Z, false) rfl hmn hmd
        rw [heq, hbr.2.2.1]
        rcases hf.2.1 hp with h14 | ⟨_, hz⟩
        · exact h14
        · exfalso
          have hf_eq : (if BranchCond .BNE n.p then n.pc + 2 + signExtend (romByteAt (n.pc + 1)) else n.pc + 2) = 0xDE68 := by
            rw [← hbr.2.2.2.2.2.2.2, ← heq, h8]
          have hcond : BranchCond .BNE n.p = false := by dsimp [BranchCond]; simp [bne_iff_ne.mpr hz]
          rw [hcond, ite_eq_right Bool.false_ne_true, hp] at hf_eq; exact absurd hf_eq (by decide)
    · obtain ⟨hds, heq⟩ := h_nd 0xDE6B (by decide) hb
      have hp : n.pc = 0xDE68 := (hpred 0xDE6B hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      have hmn : staticMn n.pc = .CMP := by rw [hp]; native_decide
      rw [heq, (exec_x_eq_of_nomodX _ hoff_at (by rw [hmn]; decide) _).trans hr_regs.2.2.1]
      exact hf.1 (Or.inr (Or.inr (Or.inl hp)))
    · obtain ⟨hds, heq⟩ := h_nd 0xDE6D (by decide) hd
      have hp : n.pc = 0xDE6B := (hpred 0xDE6D hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      have hmn : staticMn n.pc = .BCS := by rw [hp]; native_decide
      rw [heq, (exec_x_eq_of_nomodX _ hoff_at (by rw [hmn]; decide) _).trans hr_regs.2.2.1]
      exact hf.1 (Or.inr (Or.inr (Or.inr (Or.inl hp))))
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xDE6E (by decide) hpc'
    have hp : n.pc = 0xDE6D := (hpred 0xDE6E hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .DEX := by rw [hp]; native_decide
    have ⟨h1, h4⟩ := hf.1 (Or.inr (Or.inr (Or.inr (Or.inr hp))))
    rw [heq, hmn]; simp only [exec, setX, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hr_regs.2.2.1]
    by_cases h1x : n.x.toNat = 1
    · right
      have hxlt := n.x.toNat_lt
      have hx0 : n.x - 1 = 0 := UInt8.toNat.inj (by rw [UInt8.toNat_sub]; change (255 + n.x.toNat) % 256 = 0; omega)
      exact ⟨hx0, by rw [hx0]; intro hz; exact (u8_setNZ_Z _ _).mp hz rfl⟩
    · left
      have hxlt := n.x.toNat_lt
      have : (n.x - 1).toNat = n.x.toNat - 1 := by rw [UInt8.toNat_sub]; change (255 + n.x.toNat) % 256 = n.x.toNat - 1; omega
      omega
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xDE70 (by decide) hpc'
    have hps : n.pc = 0xDE6B ∨ n.pc = 0xDE6E :=
      (hpred 0xDE70 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    rcases hps with hp | hp
    · have hmn : staticMn n.pc = .BCS := by rw [hp]; native_decide
      rw [heq, (exec_x_eq_of_nomodX _ hoff_at (by rw [hmn]; decide) _).trans hr_regs.2.2.1]
      exact (hf.1 (Or.inr (Or.inr (Or.inr (Or.inl hp))))).2
    · have hmn : staticMn n.pc = .BNE := by rw [hp]; native_decide
      rw [heq, (exec_x_eq_of_nomodX _ hoff_at (by rw [hmn]; decide) _).trans hr_regs.2.2.1]
      rcases hf.2.1 hp with h14 | ⟨hx0, _⟩
      · exact h14.2
      · rw [hx0]; decide

private theorem areaParserV3_step (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n) :
    AreaParserTaskSafeV3 (NesMario.cpuTick.run n).2 := by
  have hsi := hg.base.1.1
  have hsz := hsi.2.1
  have ha := hg.areaParserV3
  have hr_regs := s2_addr_fetch_regs n
  have hoff_at : OfficialMn (staticMn n.pc) = true := by
    have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho
  obtain ⟨k0, d0, _, _, hwf0, _, _⟩ := hsi.2.2.2.2.2
  have hpred := (s2_cfg_props n.pc k0 d0 hwf0.1 hwf0.2.1).2.2.2.2.1
  have h_nd : ∀ (t : UInt16), t ∈ [0x92B3, 0x92B7, 0x92BA, 0x92BB, 0x92BC, 0x92C8] →
      (NesMario.cpuTick.run n).2.pc = t →
      t ∈ directStaticSuccs n.pc ∧
      (NesMario.cpuTick.run n).2 =
        ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := fun t ht hpc' =>
    pred_eq_of_target n hg hr t (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) hpc'
  have hram_nowr : ∀ (hnw : writesMemMn (staticMn n.pc) = false)
      (h1 : staticMn n.pc ≠ .JSR) (h2 : staticMn n.pc ≠ .PHA) (h3 : staticMn n.pc ≠ .PHP) (h4 : staticMn n.pc ≠ .BRK),
      ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.ram = n.ram :=
    (exec_preserves_regs_nonmod n hsi).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x92B3 (by decide) hpc'
    have hp : n.pc = 0x92B0 := (hpred 0x92B3 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .LDY := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .abr := by rw [hp]; native_decide
    have hrm := s2_abr_rm n hsi hmd (by rw [hp]; native_decide)
    rw [heq, hram_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)]
    rw [hmn]; simp only [exec, setY, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
    rw [hrm, hp, show (romWordAt (0x92B0 + 1) &&& 0x7FF).toNat = 0x71F by native_decide]
    exact ⟨hg.base.2.1, rfl, (u8_setNZ_Z _ _).mp⟩
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x92B7 (by decide) hpc'
    have hp : n.pc = 0x92B5 := (hpred 0x92B7 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .LDY := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .imm := by rw [hp]; native_decide
    have hrm := s2_imm_rm n hsi hmd
    rw [heq, hmn]; simp only [exec, setY, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hrm, hp]; native_decide
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x92BA (by decide) hpc'
    have hps : n.pc = 0x92B3 ∨ n.pc = 0x92B7 :=
      (hpred 0x92BA hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    rcases hps with hp | hp
    · have hmn : staticMn n.pc = .BNE := by rw [hp]; native_decide
      have hmd : staticMode n.pc = .rel := by rw [hp]; native_decide
      have hbr := s2_branch_succs n hsi .BNE (Flag.Z, false) rfl hmn hmd
      have ⟨h8, hye, hnz⟩ := ha.1 hp
      have hne0 : n.y ≠ 0 := by
        apply hnz
        cases hzb : (n.p &&& Flag.Z == 0)
        · exfalso
          have hne_z : n.p &&& Flag.Z ≠ 0 := by intro hz; rw [hz] at hzb; cases hzb
          have hf_eq : (if BranchCond .BNE n.p then n.pc + 2 + signExtend (romByteAt (n.pc + 1)) else n.pc + 2) = 0x92BA := by
            rw [← hbr.2.2.2.2.2.2.2, ← heq, hpc']
          have hcond : BranchCond .BNE n.p = false := by dsimp [BranchCond]; simp [bne_iff_ne.mpr hne_z]
          rw [hcond, ite_eq_right Bool.false_ne_true, hp] at hf_eq; exact absurd hf_eq (by decide)
        · exact beq_iff_eq.mp hzb
      have hpos : 1 ≤ n.y.toNat := by
        have : n.y.toNat ≠ 0 := fun h0 => hne0 (UInt8.toNat.inj h0); omega
      rw [heq, hbr.2.2.2.1, hbr.2.2.2.2.2.1, ← hye]; exact ⟨hpos, h8, hpos⟩
    · have hmn : staticMn n.pc = .STY := by rw [hp]; native_decide
      have hmd : staticMode n.pc = .abw := by rw [hp]; native_decide
      have hram := s2_store_abw_ram n hsi hmd (Or.inr (Or.inr hmn)) (by rw [hp]; native_decide)
      rw [hmn] at hram; dsimp only at hram
      have hy8 : n.y = 8 := ha.2.1 hp
      rw [heq, (exec_y_eq_of_nomodY _ hoff_at (by rw [hmn]; decide) _).trans hr_regs.2.2.2.1, hmn, hram,
          hp, show (romWordAt (0x92B7 + 1) &&& 0x7FF).toNat = 0x71F by native_decide,
          ModeStep.ram_get!_set!_eq _ hsz 0x71F _ (by omega), hy8]
      decide
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x92BB (by decide) hpc'
    have hp : n.pc = 0x92BA := (hpred 0x92BB hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .DEY := by rw [hp]; native_decide
    have ⟨h1, h8, h71⟩ := ha.2.2.1 hp
    rw [heq, hram_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmn]
    simp only [exec, setY, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hr_regs.2.2.2.1]
    exact ⟨by have hylt := n.y.toNat_lt; rw [UInt8.toNat_sub]; change (255 + n.y.toNat) % 256 ≤ 7; omega, h71⟩
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x92BC (by decide) hpc'
    have hp : n.pc = 0x92BB := (hpred 0x92BC hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .TYA := by rw [hp]; native_decide
    have ⟨h7, h71⟩ := ha.2.2.2.1 hp
    rw [heq, hram_nowr (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmn]
    simp only [exec, setA, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hr_regs.2.2.2.1]
    exact ⟨h7, h71⟩
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0x92C8 (by decide) hpc'
    have hp : n.pc = 0x92BC := (hpred 0x92C8 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .JSR := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .abw := by rw [hp]; native_decide
    have hjs := s2_jsr_stack n hsi hmn hmd
    rw [heq, hjs.2.2.2.1]; have := (ha.2.2.2.2.1 hp).1; omega
  · intro hpc'
    obtain ⟨hnd, hcase⟩ := folded_target_pred n hg hr 0x92BF (by decide) hpc'
    have hpair : opTable[(fetch.run n).1.toNat]! = (staticMn n.pc, staticMode n.pc) := by
      rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1]; rfl
    have heq : (NesMario.cpuTick.run n).2 =
        ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := by
      rw [cpuTick_eq_split_v3 n hsi.2.2.1]; dsimp only; rw [hpair, hnd, ite_eq_right Bool.false_ne_true]
    rcases hcase with ⟨h8e, htw⟩ | ⟨hrts, _, k, d, ct, fs, hwf, hsm, hlen, ck, cd, cts, rest, hfs⟩ | hds
    · exfalso
      rcases hsi.2.2.2.2.2 with ⟨k, d, ct, fs, hwf, _, _⟩
      have hje : inJumpEngine n.pc = true := by rw [h8e]; decide
      have ht_wf := hwf.2.2; rw [hje, ite_eq_left rfl] at ht_wf
      rcases ht_wf with ⟨_, _, site, len, idx, rem, rest, _, hmem, hlt, _, hjp⟩
      have h16 : ramWordAt n.ram 6 = siteTarget site idx := by
        rcases hjp with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ |
          ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, _, h6, h7⟩
        all_goals try (rw [h8e] at hp; exact absurd hp (by decide))
        exact ramWordAt_of_lo_hi n.ram 6 (siteTarget site idx) h6 h7
      have hcert : (dispatchSites.toList.all fun (s, l) => (List.range l).all fun i => siteTarget s i != 0x92BF) = true := by native_decide
      have hh := List.all_eq_true.mp (List.all_eq_true.mp hcert (site, len) hmem) idx (List.mem_range.mpr hlt)
      rw [← h16, ← htw] at hh; exact absurd hh (by decide)
    · rcases hg.stackMetaV3 with ⟨k0, d0, ct0, fs0, hwf0, hsm0, hlen0, _, h92, _⟩
      have hnje : inJumpEngine n.pc = false := by
        have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && staticMn e.1 == .RTS then !inJumpEngine e.1 else true) = true := by native_decide
        have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
        dsimp only at hh; rw [hrts] at hh; simpa [hwf.2.1] using hh
      have hfs_eq : fs = fs0 := ((framesWF_rest_unique hwf hwf0 hsm hsm0 hlen hlen0).1 hnje).2
      have hmem : ∃ ck cd cts, Frame.call 0x92BF ck cd cts ∈ fs0 := ⟨ck, cd, cts, by rw [← hfs_eq, hfs]; simp⟩
      have hpos : 1 ≤ (n.ram.get! 0x71F).toNat := (h92 hmem).1
      rw [heq, hram_nowr (by rw [hrts]; rfl) (by rw [hrts]; decide) (by rw [hrts]; decide) (by rw [hrts]; decide) (by rw [hrts]; decide)]
      exact hpos
    · exfalso; exact (hpred 0x92BF hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

private theorem localDispatchV3_step (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n) :
    LocalDispatchGuardsV3 (NesMario.cpuTick.run n).2 := by
  have hsi := hg.base.1.1
  have hl := hg.localDispatchV3
  have hr_regs := s2_addr_fetch_regs n
  have hoff_at : OfficialMn (staticMn n.pc) = true := by
    have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho
  obtain ⟨k0, d0, _, _, hwf0, _, _⟩ := hsi.2.2.2.2.2
  have hpred := (s2_cfg_props n.pc k0 d0 hwf0.1 hwf0.2.1).2.2.2.2.1
  have h_nd : ∀ (t : UInt16), t ∈ [0xD2E3, 0xD2E5, 0xBDF8, 0xBDFB, 0xBDFD, 0xBDFE, 0xBE01, 0xBDB6, 0xBDB7, 0xBDB9, 0xBDBB, 0xBDBD] →
      (NesMario.cpuTick.run n).2.pc = t →
      t ∈ directStaticSuccs n.pc ∧
      (NesMario.cpuTick.run n).2 =
        ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := fun t ht hpc' =>
    pred_eq_of_target n hg hr t (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) hpc'
  have hno_p_mod : ∀ (mn : Mn), (mn = .TYA ∨ mn = .LDA) → True := fun _ _ => trivial
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xD2E3 (by decide) hpc'
    have hp : n.pc = 0xD2E1 := (hpred 0xD2E3 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .CMP := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .imm := by rw [hp]; native_decide
    have hrm := s2_imm_rm n hsi hmd
    rw [heq, hmn]; simp only [exec, cmp, modP, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
    rw [hr_regs.2.1, hr_regs.2.2.2.2.1, hrm, hp, show romByteAt (0xD2E1 + 1) = 5 by native_decide]
    exact (cmp_flags n.p n.a 5).1.mp
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xD2E5 (by decide) hpc'
    have hp : n.pc = 0xD2E3 := (hpred 0xD2E5 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .BCS := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .rel := by rw [hp]; native_decide
    have hbr := s2_branch_succs n hsi .BCS (Flag.C, true) rfl hmn hmd
    have hc0 : n.p &&& Flag.C = 0 := by
      cases hcb : (n.p &&& Flag.C == 0)
      · exfalso
        have hne : n.p &&& Flag.C ≠ 0 := by intro hz; rw [hz] at hcb; cases hcb
        have hf_eq : (if BranchCond .BCS n.p then n.pc + 2 + signExtend (romByteAt (n.pc + 1)) else n.pc + 2) = 0xD2E5 := by
          rw [← hbr.2.2.2.2.2.2.2, ← heq, hpc']
        have hcond : BranchCond .BCS n.p = true := by dsimp [BranchCond]; exact bne_iff_ne.mpr hne
        rw [hcond, ite_eq_left rfl, hp] at hf_eq; exact absurd hf_eq (by decide)
      · exact beq_iff_eq.mp hcb
    rw [heq, hbr.2.1]; exact hl.1 hp hc0
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xBDF8 (by decide) hpc'
    have hps : n.pc = 0xBDF6 ∨ n.pc = 0xBDFE :=
      (hpred 0xBDF8 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    rcases hps with hp | hp
    · have hmn : staticMn n.pc = .LDY := by rw [hp]; native_decide
      have hmd : staticMode n.pc = .imm := by rw [hp]; native_decide
      have hrm := s2_imm_rm n hsi hmd
      rw [heq, hmn]; simp only [exec, setY, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hrm, hp]; native_decide
    · have hmn : staticMn n.pc = .BPL := by rw [hp]; native_decide
      have hmd : staticMode n.pc = .rel := by rw [hp]; native_decide
      have hbr := s2_branch_succs n hsi .BPL (Flag.N, false) rfl hmn hmd
      rw [heq, hbr.2.2.2.1]
      rcases hl.2.2.2.2.2.1 hp with hle | hneg
      · exact hle
      · exfalso
        have hf_eq : (if BranchCond .BPL n.p then n.pc + 2 + signExtend (romByteAt (n.pc + 1)) else n.pc + 2) = 0xBDF8 := by
          rw [← hbr.2.2.2.2.2.2.2, ← heq, hpc']
        have hcond : BranchCond .BPL n.p = false := by dsimp [BranchCond]; simp [bne_iff_ne.mpr hneg]
        rw [hcond, ite_eq_right Bool.false_ne_true, hp] at hf_eq; exact absurd hf_eq (by decide)
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xBDFB (by decide) hpc'
    have hp : n.pc = 0xBDF8 := (hpred 0xBDFB hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .CMP := by rw [hp]; native_decide
    rw [heq]
    refine ⟨by rw [(exec_y_eq_of_nomodY _ hoff_at (by rw [hmn]; decide) _).trans hr_regs.2.2.2.1]; exact hl.2.2.1 hp, ?_⟩
    rw [hmn]; simp only [exec, cmp, modP, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
    exact (cmp_flags _ _ _).2
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xBDFD (by decide) hpc'
    have hp : n.pc = 0xBDFB := (hpred 0xBDFD hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .BEQ := by rw [hp]; native_decide
    rw [heq, (exec_y_eq_of_nomodY _ hoff_at (by rw [hmn]; decide) _).trans hr_regs.2.2.2.1]
    exact (hl.2.2.2.1 hp).1
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xBDFE (by decide) hpc'
    have hp : n.pc = 0xBDFD := (hpred 0xBDFE hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .DEY := by rw [hp]; native_decide
    have hle : n.y.toNat ≤ 13 := hl.2.2.2.2.1 hp
    rw [heq, hmn]; simp only [exec, setY, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
    rw [hr_regs.2.2.2.1, u8_setNZ_N]
    by_cases hz : n.y.toNat = 0
    · right
      have hylt := n.y.toNat_lt
      have : (n.y - 1).toNat = 255 := by rw [UInt8.toNat_sub]; change (255 + n.y.toNat) % 256 = 255; omega
      omega
    · left
      have hylt := n.y.toNat_lt
      have : (n.y - 1).toNat = n.y.toNat - 1 := by rw [UInt8.toNat_sub]; change (255 + n.y.toNat) % 256 = n.y.toNat - 1; omega
      omega
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xBE01 (by decide) hpc'
    have hps : n.pc = 0xBDFB ∨ n.pc = 0xBE00 :=
      (hpred 0xBE01 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl
    rcases hps with hp | hp
    · have hmn : staticMn n.pc = .BEQ := by rw [hp]; native_decide
      rw [heq, (exec_y_eq_of_nomodY _ hoff_at (by rw [hmn]; decide) _).trans hr_regs.2.2.2.1]
      exact fun _ => (hl.2.2.2.1 hp).1
    · have hmn : staticMn n.pc = .CLC := by rw [hp]; native_decide
      rw [heq, hmn]; simp only [exec, modP, setFlag, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
      rw [hr_regs.2.2.2.2.1]
      intro hc; exfalso
      have : (if false = true then n.p ||| Flag.C else n.p &&& ~~~Flag.C) &&& Flag.C = 0 := by
        dsimp [setFlag, Flag.C]; apply UInt8.toNat.inj
        change (n.p.toNat &&& 254) &&& 1 = 0
        rw [Nat.and_assoc, show (254 : Nat) &&& 1 = 0 by decide, Nat.and_zero]
      exact hc this
  · intro hpc'
    obtain ⟨hnd, hcase⟩ := folded_target_pred n hg hr 0xBDB4 (by decide) hpc'
    have hpair : opTable[(fetch.run n).1.toNat]! = (staticMn n.pc, staticMode n.pc) := by
      rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1]; rfl
    have heq : (NesMario.cpuTick.run n).2 =
        ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := by
      rw [cpuTick_eq_split_v3 n hsi.2.2.1]; dsimp only; rw [hpair, hnd, ite_eq_right Bool.false_ne_true]
    rcases hcase with ⟨h8e, htw⟩ | ⟨hrts, _, k, d, ct, fs, hwf, hsm, hlen, ck, cd, cts, rest, hfs⟩ | hds
    · exfalso
      rcases hsi.2.2.2.2.2 with ⟨k, d, ct, fs, hwf, _, _⟩
      have hje : inJumpEngine n.pc = true := by rw [h8e]; decide
      have ht_wf := hwf.2.2; rw [hje, ite_eq_left rfl] at ht_wf
      rcases ht_wf with ⟨_, _, site, len, idx, rem, rest, _, hmem, hlt, _, hjp⟩
      have h16 : ramWordAt n.ram 6 = siteTarget site idx := by
        rcases hjp with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ |
          ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, _, h6, h7⟩
        all_goals try (rw [h8e] at hp; exact absurd hp (by decide))
        exact ramWordAt_of_lo_hi n.ram 6 (siteTarget site idx) h6 h7
      have hcert : (dispatchSites.toList.all fun (s, l) => (List.range l).all fun i => siteTarget s i != 0xBDB4) = true := by native_decide
      have hh := List.all_eq_true.mp (List.all_eq_true.mp hcert (site, len) hmem) idx (List.mem_range.mpr hlt)
      rw [← h16, ← htw] at hh; exact absurd hh (by decide)
    · rcases hg.stackMetaV3 with ⟨k0, d0, ct0, fs0, hwf0, hsm0, hlen0, _, _, hbd⟩
      have hnje : inJumpEngine n.pc = false := by
        have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && staticMn e.1 == .RTS then !inJumpEngine e.1 else true) = true := by native_decide
        have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
        dsimp only at hh; rw [hrts] at hh; simpa [hwf.2.1] using hh
      have hfs_eq : fs = fs0 := ((framesWF_rest_unique hwf hwf0 hsm hsm0 hlen hlen0).1 hnje).2
      have hmem : ∃ ck cd cts, Frame.call 0xBDB4 ck cd cts ∈ fs0 := ⟨ck, cd, cts, by rw [← hfs_eq, hfs]; simp⟩
      have hin : n.pc ∈ bdf6ClosurePcs := (hbd hmem).1
      have hbe01 : n.pc = 0xBE01 := by
        simp only [bdf6ClosurePcs, List.mem_cons, List.not_mem_nil, or_false] at hin
        rcases hin with h|h|h|h|h|h|h
        all_goals try (rw [h] at hrts; exact absurd hrts (by native_decide))
        exact h
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hp_r, hy_r, _, _⟩ := s2_rts_from_frame n hsi hrts hwf hsm
      rw [heq, hp_r, hy_r]; exact hl.2.2.2.2.2.2.1 hbe01
    · exfalso; exact (hpred 0xBDB4 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xBDB6 (by decide) hpc'
    have hp : n.pc = 0xBDB4 := (hpred 0xBDB6 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .BCC := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .rel := by rw [hp]; native_decide
    have hbr := s2_branch_succs n hsi .BCC (Flag.C, false) rfl hmn hmd
    have hc1 : n.p &&& Flag.C ≠ 0 := by
      intro hz
      have hf_eq : (if BranchCond .BCC n.p then n.pc + 2 + signExtend (romByteAt (n.pc + 1)) else n.pc + 2) = 0xBDB6 := by
        rw [← hbr.2.2.2.2.2.2.2, ← heq, hpc']
      have hcond : BranchCond .BCC n.p = true := by dsimp [BranchCond]; simp [hz]
      rw [hcond, ite_eq_left rfl, hp] at hf_eq; exact absurd hf_eq (by decide)
    rw [heq, hbr.2.2.2.1]; exact hl.2.2.2.2.2.2.2.1 hp hc1
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xBDB7 (by decide) hpc'
    have hp : n.pc = 0xBDB6 := (hpred 0xBDB7 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .TYA := by rw [hp]; native_decide
    rw [heq, hmn]; simp only [exec, setA, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hr_regs.2.2.2.1]
    exact hl.2.2.2.2.2.2.2.2.1 hp
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xBDB9 (by decide) hpc'
    have hp : n.pc = 0xBDB7 := (hpred 0xBDB9 hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .CMP := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .imm := by rw [hp]; native_decide
    have hrm := s2_imm_rm n hsi hmd
    rw [heq, hmn]; simp only [exec, cmp, modP, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
    rw [hr_regs.2.1, hr_regs.2.2.2.2.1, hrm, hp, show romByteAt (0xBDB7 + 1) = 9 by native_decide]
    exact ⟨hl.2.2.2.2.2.2.2.2.2.1 hp, (cmp_flags n.p n.a 9).1.mp,
      fun hc => by
        by_cases h : 9 ≤ n.a.toNat
        · exact h
        · have hlt : n.a.toNat < (9 : UInt8).toNat := by change n.a.toNat < 9; omega
          exact absurd ((cmp_flags n.p n.a 9).1.mpr hlt) hc⟩
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xBDBB (by decide) hpc'
    have hp : n.pc = 0xBDB9 := (hpred 0xBDBB hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    have hmn : staticMn n.pc = .BCC := by rw [hp]; native_decide
    have hmd : staticMode n.pc = .rel := by rw [hp]; native_decide
    have hbr := s2_branch_succs n hsi .BCC (Flag.C, false) rfl hmn hmd
    have hc1 : n.p &&& Flag.C ≠ 0 := by
      intro hz
      have hf_eq : (if BranchCond .BCC n.p then n.pc + 2 + signExtend (romByteAt (n.pc + 1)) else n.pc + 2) = 0xBDBB := by
        rw [← hbr.2.2.2.2.2.2.2, ← heq, hpc']
      have hcond : BranchCond .BCC n.p = true := by dsimp [BranchCond]; simp [hz]
      rw [hcond, ite_eq_left rfl, hp] at hf_eq; exact absurd hf_eq (by decide)
    have ⟨h13, _, hge9f⟩ := hl.2.2.2.2.2.2.2.2.2.2.1 hp
    rw [heq, hbr.2.1, hbr.2.2.2.2.1]; exact ⟨hge9f hc1, h13, hc1⟩
  · intro hpc'; obtain ⟨hds, heq⟩ := h_nd 0xBDBD (by decide) hpc'
    have hps : n.pc = 0xBDB9 ∨ n.pc = 0xBDBB :=
      (hpred 0xBDBD hds).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    rcases hps with hp | hp
    · have hmn : staticMn n.pc = .BCC := by rw [hp]; native_decide
      have hmd : staticMode n.pc = .rel := by rw [hp]; native_decide
      have hbr := s2_branch_succs n hsi .BCC (Flag.C, false) rfl hmn hmd
      have hc0 : n.p &&& Flag.C = 0 := by
        cases hc : n.p &&& Flag.C == 0
        · exfalso
          have hne : n.p &&& Flag.C ≠ 0 := by intro hz; rw [hz] at hc; cases hc
          have hf_eq : (if BranchCond .BCC n.p then n.pc + 2 + signExtend (romByteAt (n.pc + 1)) else n.pc + 2) = 0xBDBD := by
            rw [← hbr.2.2.2.2.2.2.2, ← heq, hpc']
          have hcond : BranchCond .BCC n.p = false := by dsimp [BranchCond]; simp [bne_iff_ne.mpr hne]
          rw [hcond, ite_eq_right Bool.false_ne_true, hp] at hf_eq; exact absurd hf_eq (by decide)
        · exact beq_iff_eq.mp hc
      rw [heq, hbr.2.1]; exact (hl.2.2.2.2.2.2.2.2.2.2.1 hp).2.1 hc0
    · have hmn : staticMn n.pc = .SBC := by rw [hp]; native_decide
      have hmd : staticMode n.pc = .imm := by rw [hp]; native_decide
      have hrm := s2_imm_rm n hsi hmd
      have ⟨h9, h13, hc1⟩ := hl.2.2.2.2.2.2.2.2.2.2.2.1 hp
      rw [heq, hmn]; simp only [exec, adc, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
      rw [hr_regs.2.1, hr_regs.2.2.2.2.1, hrm, hp, show romByteAt (0xBDBB + 1) = 5 by native_decide]
      exact sbc_u8_9_13 n.a n.p h9 h13 hc1

/-! ### `StackMetaInvV3` Single-Tick Preservation -/

private theorem exec_preserves_ram_of_nolive (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n)
    (bs : List UInt8) (hbnd : n.s.toNat + bs.length ≤ 0xFF)
    (hm : StackMatches n.ram n.s bs)
    (hns : staticMn n.pc ≠ .JSR ∧ staticMn n.pc ≠ .PHA ∧ staticMn n.pc ≠ .PHP ∧ staticMn n.pc ≠ .BRK) :
    StackMatches (((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2).ram n.s bs := by
  have hsi := hg.base.1.1
  have hsz := hsi.2.1
  have hoff : OfficialMn (staticMn n.pc) = true := by
    have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho
  have h1 := s2_addr_fetch_regs n
  by_cases hw : writesMemMn (staticMn n.pc) = true
  · have hred := reducedStepSide_of_globalSafeInvV3 n hg hr
    have hsp : 0xDC ≤ n.s.toNat := stackClosureInv_sp_ge_dc n hg.base.1
    have hnol : NotLiveStackAddr n.s (((addr (staticMode n.pc)).run (fetch.run n).2).2.ta) :=
      notLiveStackAddr_of_highStack_safe_ge n hsi hsp hw hred.2.1
        (fun hiy => (hred.2.2.1.1 hiy).1)
    obtain ⟨s1, hs1⟩ : ∃ x, ((addr (staticMode n.pc)).run (fetch.run n).2).2 = x := ⟨_, rfl⟩
    have hs1r : s1.ram = n.ram ∧ s1.s = n.s ∧ s1.ta = (((addr (staticMode n.pc)).run (fetch.run n).2).2).ta :=
      ⟨by rw [← hs1]; exact h1.1, by rw [← hs1]; exact h1.2.2.2.2.2.1, by rw [← hs1]⟩
    rw [hs1]
    have hwr1 : ∀ (v : UInt8) (t : Nes), t.ram.size = 0x800 → t.s = n.s → t.ta = s1.ta →
        StackMatches t.ram n.s bs → StackMatches ((wr t.ta v).run t).2.ram n.s bs := by
      intro v t hts hsp_t hta_t hmt
      rw [wr, StateT.run_modify]
      have hnol_s1 : NotLiveStackAddr n.s s1.ta := by rw [hs1r.2.2]; exact hnol
      have hrw := stackMatches_rawWrite_of_not_live t t.ta v bs hts (hsp_t.symm ▸ hbnd) (hsp_t.symm ▸ hta_t.symm ▸ hnol_s1) (hsp_t.symm ▸ hmt)
      rwa [hsp_t] at hrw
    have hrmw1 : ∀ (f : UInt8 → Bool → UInt8 × Option Bool),
        StackMatches ((rmw f).run s1).2.ram n.s bs := by
      intro f
      have hram_eq := Bounds.rmw_ram_eq f s1 (by rw [hs1r.1, hsz])
      have hnol' : NotLiveStackAddr s1.s s1.ta := by rw [hs1r.2.1, hs1r.2.2]; exact hnol
      have hm' : StackMatches s1.ram s1.s bs := by rw [hs1r.1, hs1r.2.1]; exact hm
      have hsz1 : s1.ram.size = 0x800 := by rw [hs1r.1, hsz]
      have h1w := stackMatches_rawWrite_of_not_live s1 s1.ta (f s1.rm (s1.p &&& Flag.C != 0)).1 bs hsz1 (hs1r.2.1 ▸ hbnd) hnol' hm'
      rw [hram_eq, ← rawWrite_ram s1 s1.ta (f s1.rm (s1.p &&& Flag.C != 0)).1]; exact hs1r.2.1 ▸ h1w
    cases hmn : staticMn n.pc <;> rw [hmn] at hoff hw <;> try exact absurd hoff (by decide)
    all_goals try exact absurd hw (by decide)
    all_goals try (first | exact absurd hmn hns.1 | exact absurd hmn hns.2.1 | exact absurd hmn hns.2.2.1 | exact absurd hmn hns.2.2.2)
    · dsimp [exec]; exact hrmw1 _
    · dsimp [exec]; exact hrmw1 _
    · dsimp [exec]; exact hrmw1 _
    · dsimp [exec]; exact hrmw1 _
    · dsimp [exec]; exact hrmw1 _
    · dsimp [exec]; exact hrmw1 _
    · simp only [exec, getTa, StateT.run_bind, bindId, StateT.run_get, pureId]
      exact hwr1 _ s1 (by rw [hs1r.1, hsz]) hs1r.2.1 rfl (hs1r.1 ▸ hm)
    · simp only [exec, getTa, StateT.run_bind, bindId, StateT.run_get, pureId]
      exact hwr1 _ s1 (by rw [hs1r.1, hsz]) hs1r.2.1 rfl (hs1r.1 ▸ hm)
    · simp only [exec, getTa, StateT.run_bind, bindId, StateT.run_get, pureId]
      exact hwr1 _ s1 (by rw [hs1r.1, hsz]) hs1r.2.1 rfl (hs1r.1 ▸ hm)
  · have hwf : writesMemMn (staticMn n.pc) = false := Bool.eq_false_iff.mpr hw
    rw [(exec_preserves_regs_nonmod n hsi).1 hwf hns.1 hns.2.1 hns.2.2.1 hns.2.2.2]
    exact hm

private theorem framesTailWF_append_mem {k d : UInt8} {ct : List UInt8} {fs : List Frame}
    (_hwf : FramesTailWF k d ct fs) : True := trivial

private theorem dispatchSites_keys_nodup : (dispatchSites.toList.map Prod.fst).Nodup := by native_decide

private theorem siteLength_eq_some_iff {pc : UInt16} {len : Nat} :
    siteLength pc = some len ↔ (pc, len) ∈ dispatchSites.toList := by
  unfold siteLength
  rw [← Array.find?_toList]
  constructor
  · intro h
    cases hf : dispatchSites.toList.find? (·.1 == pc) with
    | none => rw [hf] at h; cases h
    | some p =>
      rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
      have hmem := List.mem_of_find?_eq_some hf
      have hbeq := List.find?_some hf
      simp only [beq_iff_eq] at hbeq
      cases p; dsimp only at h hbeq; subst hbeq; subst h; exact hmem
  · intro hmem
    have hnod := dispatchSites_keys_nodup
    have haux : ∀ (l : List (UInt16 × Nat)), (l.map Prod.fst).Nodup → (pc, len) ∈ l →
        l.find? (fun p => p.1 == pc) = some (pc, len) := by
      intro l; induction l with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        intro hn hm
        simp only [List.map_cons, List.nodup_cons] at hn
        rcases List.mem_cons.mp hm with rfl | htl
        · simp []
        · have hne : hd.1 ≠ pc := fun heq => hn.1 (heq ▸ List.mem_map_of_mem (f := Prod.fst) htl)
          simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hne, ih hn.2 htl]
    rw [haux _ hnod hmem]; rfl

private theorem c92c8_props {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) (hk : k ≤ 2) (hc : isInC92c8 pc = true) :
    k = 1 ∧ inJumpEngine pc = false ∧
    staticMn pc ≠ .RTI ∧ staticMn pc ≠ .BRK ∧ staticMn pc ≠ .JAM ∧
    ¬(staticMn pc = .JMP ∧ staticMode pc = .ind) ∧
    pc ≠ 0x92B7 ∧ pc ≠ 0x92BF ∧ pc ≠ 0x92BC ∧
    (∀ v ∈ directStaticSuccs pc, if staticMn pc = .JSR ∧ romWordAt (pc + 1) = 0x8E04 then True else isInC92c8 v = true) ∧
    (staticMn pc = .JSR →
      if romWordAt (pc + 1) = 0x8E04 then
        ∃ len, (pc, len) ∈ dispatchSites.toList ∧ (List.range len).all (fun i => isInC92c8 (siteTarget pc i)) = true
      else isInC92c8 (romWordAt (pc + 1)) = true ∧ isInC92c8 (pc + 3) = true) := by
  have hcert := c92c8ClosureCert_true; dsimp only [checkC92c8Closure] at hcert
  simp only [Bool.and_eq_true] at hcert
  have hh := List.all_eq_true.mp hcert.2 (pc, k, d) (shapeAt_mem_shapeTable hsh)
  dsimp only at hh; rw [ite_eq_left hk] at hh
  simp only [Bool.and_eq_true, hc, ite_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
    
    bne_of_beq_iff mn_beq_RTI, bne_of_beq_iff mn_beq_BRK, bne_of_beq_iff mn_beq_JAM] at hh
  rcases hh.2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk1, hnje⟩, hrti⟩, hbrk⟩, hjam⟩, hind⟩, h92b7⟩, h92bf⟩, h92bc⟩, hsucc⟩, hjsr⟩
  refine ⟨hk1, hnje, hrti, hbrk, hjam,
    by intro ⟨h1, h2⟩; rw [h1, h2] at hind; simp [] at hind,
    h92b7, h92bf, h92bc,
    fun v hv => by
      have hv' := List.all_eq_true.mp hsucc v hv
      by_cases h8 : staticMn pc = .JSR ∧ romWordAt (pc + 1) = 0x8E04
      · rw [ite_eq_left h8]; exact trivial
      · rw [ite_eq_right h8]
        simp at hv'
        rcases hv' with h | h
        · exact absurd h h8
        · exact h,
    fun hj => by
      simp only [hj, ite_true] at hjsr
      by_cases h8 : romWordAt (pc + 1) = 0x8E04
      · rw [ite_eq_left h8]; simp only [h8, ite_true] at hjsr
        cases hsl : siteLength pc with
        | none => rw [hsl] at hjsr; cases hjsr
        | some len =>
          rw [hsl] at hjsr
          have hmem : (pc, len) ∈ dispatchSites.toList := by
            have := siteLength_eq_some_iff.mp hsl; exact this
          exact ⟨len, hmem, hjsr⟩
      · rw [ite_eq_right h8] at hjsr ⊢
        simp only [Bool.and_eq_true] at hjsr; exact hjsr⟩

private theorem c92c8_not_92b7_92bf_bc :
    isInC92c8 0x92B7 = false ∧ isInC92c8 0x92BF = false ∧ isInC92c8 0x92BC = false ∧ isInC92c8 0x92C8 = true := by
  have hcert := c92c8ClosureCert_true; dsimp only [checkC92c8Closure] at hcert
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcert
  exact ⟨hcert.1.1.1.1.1.1.2, hcert.1.1.2, hcert.1.1.1.2, hcert.1.1.1.1.1.1.1.1.1⟩

private theorem c92c8_jsr_caller {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) (hk : k ≤ 2) (hj : staticMn pc = .JSR) :
    (romWordAt (pc + 1) = 0x92C8 → pc = 0x92BC) ∧
    (pc + 3 = 0x92BF → pc = 0x92BC) := by
  have hcert := c92c8ClosureCert_true; dsimp only [checkC92c8Closure] at hcert
  simp only [Bool.and_eq_true] at hcert
  have hh := List.all_eq_true.mp hcert.2 (pc, k, d) (shapeAt_mem_shapeTable hsh)
  dsimp only at hh; rw [ite_eq_left hk] at hh
  simp only [Bool.and_eq_true, hj, show (Mn.JSR == Mn.JSR) = true by rfl, beq_iff_eq] at hh
  exact ⟨fun h => by simpa [h] using hh.1.1, fun h => by simpa [h] using hh.1.2⟩

private theorem bdf6_props {pc : UInt16} (hm : pc ∈ bdf6ClosurePcs) :
    shapeAt pc = some (1, 2) ∧ inJumpEngine pc = false ∧
    staticMn pc ≠ .JSR ∧ staticMn pc ≠ .RTI ∧ staticMn pc ≠ .BRK ∧ staticMn pc ≠ .JAM ∧
    ¬(staticMn pc = .JMP ∧ staticMode pc = .ind) ∧
    (∀ v ∈ directStaticSuccs pc, v ∈ bdf6ClosurePcs) := by
  have hcert := bdf6ClosureCert_true; dsimp only [checkBdf6Closure] at hcert
  simp only [Bool.and_eq_true] at hcert
  have hh := List.all_eq_true.mp hcert.1 pc hm
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    bne_of_beq_iff mn_beq_JSR, bne_of_beq_iff mn_beq_RTI,
    bne_of_beq_iff mn_beq_BRK, bne_of_beq_iff mn_beq_JAM] at hh
  rcases hh with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  exact ⟨h1, h2, h3, h4, h5, h6,
    by intro ⟨a, b⟩; rw [a, b] at h7; simp at h7,
    fun v hv => List.contains_iff_mem.mp (List.all_eq_true.mp h8 v hv)⟩

private theorem bdf6_jsr_92bf_caller {pc : UInt16} {k d : UInt8}
    (hsh : shapeAt pc = some (k, d)) (hk : k ≤ 2) (hj : staticMn pc = .JSR) :
    (pc + 3 = 0xBDB4 → pc = 0xBDB1) := by
  have hcert := bdf6ClosureCert_true; dsimp only [checkBdf6Closure] at hcert
  simp only [Bool.and_eq_true] at hcert
  have hh := List.all_eq_true.mp hcert.2 (pc, k, d) (shapeAt_mem_shapeTable hsh)
  dsimp only at hh; rw [ite_eq_left hk] at hh
  simp only [Bool.and_eq_true, hj, show (Mn.JSR == Mn.JSR) = true by rfl, beq_iff_eq] at hh
  intro h; simpa [h] using hh.1.2

private theorem stackMatches_set_zp (ram : ByteArray) (hsz : ram.size = 0x800)
    (z : Nat) (hz : z < 0x100) (v sp : UInt8) (bs : List UInt8)
    (hm : StackMatches ram sp bs) : StackMatches (ram.set! z v) sp bs := by
  induction bs generalizing sp with
  | nil => trivial
  | cons b bs ih =>
    have hlo := (ModeStep.u8_stack_arith (sp + 1)).2.2.2.2.2.2.2.1
    have hhi := (ModeStep.u8_stack_arith (sp + 1)).2.2.2.2.2.2.2.2
    exact ⟨by rw [ModeStep.ram_get!_set!_ne ram hsz z _ v (by omega) (by omega)]; exact hm.1,
           ih (sp + 1) hm.2⟩

private theorem stackMetaV3_step (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n) :
    StackMetaInvV3 (NesMario.cpuTick.run n).2 := by
  have hsi := hg.base.1.1
  have hsz := hsi.2.1
  have hred := reducedStepSide_of_globalSafeInvV3 n hg hr
  have hsc' := stackClosureInv_cpuTick n hg.base.1 hred
  have hpair : opTable[(fetch.run n).1.toNat]! = (staticMn n.pc, staticMode n.pc) := by
    rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1]; rfl
  cases hnd : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.nmiDelay
  · -- Non-NMI step: `n' = s2`
    have heq : (NesMario.cpuTick.run n).2 =
        ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2 := by
      rw [cpuTick_eq_split_v3 n hsi.2.2.1]; dsimp only; rw [hpair, hnd, ite_eq_right Bool.false_ne_true]
    rcases hg.stackMetaV3 with ⟨k, d, ct, fs, hwf, hsm, hlen, hrets, h92, hbd⟩
    have hsp : 0xDC ≤ n.s.toNat := stackClosureInv_sp_ge_dc n hg.base.1
    have hcfg := s2_cfg_props n.pc k d hwf.1 hwf.2.1
    have hmisc := cfgV3_parts.2.2.2.2.2.2 n.pc k d hwf.1 hwf.2.1
    have hram_071f_if_c92 : isInC92c8 n.pc = true → (NesMario.cpuTick.run n).2.ram.get! 0x71F = n.ram.get! 0x71F := by
      intro hc
      have hcp := c92c8_props hwf.1 hwf.2.1 hc
      exact stackClosure_preserves_071F_outside n hg.base.1 hcp.2.2.2.2.2.2.1 hcp.2.2.2.2.2.2.2.1 hr.stepMemGuardsV3.1
    by_cases hje : inJumpEngine n.pc = true
    · -- Inside JumpEngine (`0x8E04..0x8E16`)
      have ht_wf := hwf.2.2; rw [hje, ite_eq_left rfl] at ht_wf
      rcases ht_wf with ⟨hct_nil, hk1_je, site, len, idx, rem, rest, rfl, hmem_d, hlt_d, htail_r, hjp⟩
      subst hct_nil; subst hk1_je
      have hno_bd : ¬ ∃ ck cd cts, Frame.call 0xBDB4 ck cd cts ∈ Frame.disp site len idx rem :: rest := by
        intro hm; have hin := (hbd hm).1
        simp only [bdf6ClosurePcs, List.mem_cons, List.not_mem_nil, or_false] at hin
        rcases hin with h|h|h|h|h|h|h <;> (rw [h] at hje; exact absurd hje (by decide))
      have hno_bd_r : ¬ ∃ ck cd cts, Frame.call 0xBDB4 ck cd cts ∈ rest := fun ⟨a,b,c,hm⟩ => hno_bd ⟨a,b,c, by simp [hm]⟩
      have hrets_r : ∀ r ck cd cts, Frame.call r ck cd cts ∈ rest →
          ∃ p kp dp, shapeAt p = some (kp, dp) ∧ kp ≤ 2 ∧ staticMn p = .JSR ∧ p + 3 = r :=
        fun r ck cd cts hm => hrets r ck cd cts (by simp [hm])
      have h92_disp : (∃ ck cd cts, Frame.call 0x92BF ck cd cts ∈ rest) →
          1 ≤ (n.ram.get! 0x71F).toNat ∧ isInC92c8 site = true ∧
          (List.range len).all (fun i => isInC92c8 (siteTarget site i)) = true ∧
          FramesAboveInClosure 0x92BF isInC92c8 rest := by
        intro hm
        have hm' : ∃ ck cd cts, Frame.call 0x92BF ck cd cts ∈ Frame.disp site len idx rem :: rest :=
          let ⟨a,b,c,h⟩ := hm; ⟨a,b,c, by simp [h]⟩
        obtain ⟨h1, hab, hsi_c⟩ := h92 hm'
        exact ⟨h1, hsi_c, hab.1 hm, hab.2⟩
      have h071f_je : (NesMario.cpuTick.run n).2.ram.get! 0x71F = n.ram.get! 0x71F := by
        refine stackClosure_preserves_071F_outside n hg.base.1 ?_ ?_ hr.stepMemGuardsV3.1
        · intro h; rw [h] at hje; exact absurd hje (by decide)
        · intro h; rw [h] at hje; exact absurd hje (by decide)
      rcases hjp with ⟨hpc, hr2, hja⟩ | ⟨hpc, hr2, hja⟩ | ⟨hpc, hr2, hjy⟩ | ⟨hpc, hr1, hjy, hja⟩ | ⟨hpc, hr1, hjy, hj4⟩ |
        ⟨hpc, hr0, hjy, hj4, hja⟩ | ⟨hpc, hr0, hjy, hj4, hj5⟩ | ⟨hpc, hr0, hjy, hj4, hj5⟩ | ⟨hpc, hr0, hjy, hj4, hj5, hja⟩ |
        ⟨hpc, hr0, hjy, hj4, hj5, hj6⟩ | ⟨hpc, hr0, hjy, hj4, hj5, hj6⟩ | ⟨hpc, hr0, hj6, hja⟩ | ⟨hpc, hr0, h6, h7⟩
      -- Note: 0x8E16 exits JumpEngine to `siteTarget site idx`; others stay inside JumpEngine!
      · -- 0x8E04 (`AAL`): `a' = 2*idx`, `pc' = 0x8E05`, `rem' = 2`
        subst hr2
        have hmn : staticMn n.pc = .AAL := by rw [hpc]; native_decide
        have hmd : staticMode n.pc = .acc := by rw [hpc]; native_decide
        have hpc' : (NesMario.cpuTick.run n).2.pc = 0x8E05 := by
          rw [heq, (s2_exact_pc n hsi).2.2.2 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide)
            (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmd, hpc]; rfl
        have hram' : (NesMario.cpuTick.run n).2.ram = n.ram := by rw [heq]; exact (exec_preserves_regs_nonmod n hsi).1 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)
        have hs' : (NesMario.cpuTick.run n).2.s = n.s := by rw [heq]; exact (exec_s_eq_of_nomodS _ (by have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho) (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.2.2.1
        have ha' : (NesMario.cpuTick.run n).2.a = UInt8.ofNat (2 * idx) := by
          rw [heq, hmn]; simp only [exec, accOp, aslF, flag, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]
          rw [(s2_addr_fetch_regs n).2.1]
          have hlen100 := (cfgV3_parts.2.2.2.2.1 site len hmem_d).1
          have hidx_eq : n.a = UInt8.ofNat idx := UInt8.toNat.inj (by change n.a.toNat = idx % 256; omega)
          rw [hidx_eq]; exact (u8_double_half idx (by omega)).1
        refine ⟨1, 2, [], Frame.disp site len idx 2 :: rest, ?_, by rw [hram', hs']; exact hsm, by rw [hs']; exact hlen, hrets, ?_, fun hm => absurd hm hno_bd⟩
        · exact ⟨by rw [hpc']; native_decide, by decide, by rw [hpc']; simp only [show inJumpEngine 0x8E05 = true by decide, ite_true]; exact ⟨trivial, trivial, site, len, idx, 2, rest, rfl, hmem_d, hlt_d, htail_r, Or.inr (Or.inl ⟨rfl, rfl, ha'⟩)⟩⟩
        · intro hm; rw [h071f_je]; exact h92 hm
      · -- 0x8E05 (`TAY`)
        subst hr2
        have hmn : staticMn n.pc = .TAY := by rw [hpc]; native_decide
        have hmd : staticMode n.pc = .imp := by rw [hpc]; native_decide
        have hpc' : (NesMario.cpuTick.run n).2.pc = 0x8E06 := by
          rw [heq, (s2_exact_pc n hsi).2.2.2 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide)
            (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmd, hpc]; rfl
        have hram' : (NesMario.cpuTick.run n).2.ram = n.ram := by rw [heq]; exact (exec_preserves_regs_nonmod n hsi).1 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)
        have hs' : (NesMario.cpuTick.run n).2.s = n.s := by rw [heq]; exact (exec_s_eq_of_nomodS _ (by have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho) (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.2.2.1
        have hy' : (NesMario.cpuTick.run n).2.y = UInt8.ofNat (2 * idx) := by
          rw [heq, hmn]; simp only [exec, setY, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [(s2_addr_fetch_regs n).2.1]; exact hja
        refine ⟨1, 2, [], Frame.disp site len idx 2 :: rest, ?_, by rw [hram', hs']; exact hsm, by rw [hs']; exact hlen, hrets, ?_, fun hm => absurd hm hno_bd⟩
        · exact ⟨by rw [hpc']; native_decide, by decide, by rw [hpc']; simp only [show inJumpEngine 0x8E06 = true by decide, ite_true]; exact ⟨trivial, trivial, site, len, idx, 2, rest, rfl, hmem_d, hlt_d, htail_r, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hy'⟩))⟩⟩
        · intro hm; rw [h071f_je]; exact h92 hm
      · -- 0x8E06 (`PLA`): pops `lo`
        subst hr2
        have hpl := s2_pla_pop n (by rw [hpc]; native_decide) (by rw [hpc]; native_decide)
        have hpop := stackMatches_pop1 (ram := n.ram) (s := n.s) (b := (site + 2).toUInt8)
          (bs := Frame.bytes (Frame.disp site len idx 1) ++ rest.flatMap Frame.bytes)
          (by simpa [List.nil_append, List.flatMap_cons, Frame.bytes, List.cons_append] using hlen)
          (by simpa [List.nil_append, List.flatMap_cons, Frame.bytes, List.cons_append] using hsm)
        have hlo : n.ram.get! (stackAddr (n.s + 1) &&& 0x7FF).toNat = (site + 2).toUInt8 := by
          simpa [List.nil_append, List.flatMap_cons, Frame.bytes, List.cons_append, StackMatches] using hsm.1
        refine ⟨1, 1, [], Frame.disp site len idx 1 :: rest, ?_, ?_, ?_, (fun r a b c hm => hrets_r r a b c (by simpa using hm)), ?_, fun hm => absurd (by simpa using hm) hno_bd_r⟩
        · exact ⟨by rw [heq, hpl.1, hpc]; native_decide, by decide, by
            rw [heq, hpl.1, hpc]; simp only []
            exact ⟨trivial, trivial, site, len, idx, 1, rest, rfl, hmem_d, hlt_d, htail_r,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by rw [← hpc, hpl.2.2.2.2.1]; exact hjy, by rw [← hpc, hpl.2.2.1, hlo]⟩)))⟩⟩
        · rw [heq, hpl.2.2.2.2.2.1, hpl.2.1]; simpa [List.nil_append, List.flatMap_cons] using hpop.2.1
        · rw [heq, hpl.2.1]; simpa [List.nil_append, List.flatMap_cons] using hpop.2.2
        · intro hm
          obtain ⟨h1, hsc, hall, hab⟩ := h92_disp (let ⟨a,b,c,h⟩ := hm; ⟨a,b,c, by simpa using h⟩)
          exact ⟨by rw [h071f_je]; exact h1, ⟨fun _ => hall, hab⟩, hsc⟩
      · -- 0x8E07 (`STA $04`)
        subst hr1
        have hmn : staticMn n.pc = .STA := by rw [hpc]; native_decide
        have hmd : staticMode n.pc = .zpw := by rw [hpc]; native_decide
        have hram2 := s2_store_zpw_ram n hsi hmd (Or.inl hmn)
        rw [hmn] at hram2; dsimp only at hram2
        have hzp : (romByteAt (n.pc + 1)).toNat = 4 := by rw [hpc]; native_decide
        rw [hzp] at hram2
        have hs' : (NesMario.cpuTick.run n).2.s = n.s := by rw [heq]; exact (exec_s_eq_of_nomodS _ (by have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho) (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.2.2.1
        have hpc' : (NesMario.cpuTick.run n).2.pc = 0x8E09 := by
          rw [heq, (s2_exact_pc n hsi).2.2.2 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide)
            (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmd, hpc]; rfl
        have hy' : (NesMario.cpuTick.run n).2.y = n.y := by rw [heq]; exact (exec_y_eq_of_nomodY _ (by have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho) (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.1
        have hsm' : StackMatches (NesMario.cpuTick.run n).2.ram (NesMario.cpuTick.run n).2.s (Frame.bytes (Frame.disp site len idx 1) ++ rest.flatMap Frame.bytes) := by
          rw [hs', heq, hmn, hram2]; exact stackMatches_set_zp n.ram hsz 4 (by omega) n.a n.s _ hsm
        refine ⟨1, 1, [], Frame.disp site len idx 1 :: rest, ?_, hsm', by rw [hs']; exact hlen, (fun r a b c hm => hrets_r r a b c (by simpa using hm)), ?_, fun hm => absurd (by simpa using hm) hno_bd_r⟩
        · exact ⟨by rw [hpc']; native_decide, by decide, by
            rw [hpc']; simp only [show inJumpEngine 0x8E09 = true by decide, ite_true]
            exact ⟨trivial, trivial, site, len, idx, 1, rest, rfl, hmem_d, hlt_d, htail_r,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by rw [hy']; exact hjy,
                by rw [heq, hmn, hram2, ModeStep.ram_get!_set!_eq _ hsz 4 _ (by omega)]; exact hja⟩))))⟩⟩
        · intro hm; rw [h071f_je]; exact h92 hm
      · -- 0x8E09 (`PLA`): pops `hi`
        subst hr1
        have hpl := s2_pla_pop n (by rw [hpc]; native_decide) (by rw [hpc]; native_decide)
        have hpop := stackMatches_pop1 (ram := n.ram) (s := n.s) (b := ((site + 2) >>> 8).toUInt8)
          (bs := rest.flatMap Frame.bytes)
          (by simpa [List.nil_append, List.flatMap_cons, Frame.bytes, List.cons_append] using hlen)
          (by simpa [List.nil_append, List.flatMap_cons, Frame.bytes, List.cons_append] using hsm)
        have hhi : n.ram.get! (stackAddr (n.s + 1) &&& 0x7FF).toNat = ((site + 2) >>> 8).toUInt8 := by
          simpa [List.nil_append, List.flatMap_cons, Frame.bytes, List.cons_append, StackMatches] using hsm.1
        refine ⟨1, 0, [], Frame.disp site len idx 0 :: rest, ?_, ?_, ?_, (fun r a b c hm => hrets_r r a b c (by simpa using hm)), ?_, fun hm => absurd (by simpa using hm) hno_bd_r⟩
        · exact ⟨by rw [heq, hpl.1, hpc]; native_decide, by decide, by
            rw [heq, hpl.1, hpc]; simp only []
            exact ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hmem_d, hlt_d, htail_r,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by rw [← hpc, hpl.2.2.2.2.1]; exact hjy,
                by rw [← hpc, hpl.2.2.2.2.2.1]; exact hj4, by rw [← hpc, hpl.2.2.1, hhi]⟩)))))⟩⟩
        · rw [heq, hpl.2.2.2.2.2.1, hpl.2.1]; simpa [List.nil_append, List.flatMap_cons, Frame.bytes] using hpop.2.1
        · rw [heq, hpl.2.1]; simpa [List.nil_append, List.flatMap_cons, Frame.bytes] using hpop.2.2
        · intro hm
          obtain ⟨h1, hsc, hall, hab⟩ := h92_disp (let ⟨a,b,c,h⟩ := hm; ⟨a,b,c, by simpa using h⟩)
          exact ⟨by rw [h071f_je]; exact h1, ⟨fun _ => hall, hab⟩, hsc⟩
      · -- 0x8E0A (`STA $05`)
        subst hr0
        have hmn : staticMn n.pc = .STA := by rw [hpc]; native_decide
        have hmd : staticMode n.pc = .zpw := by rw [hpc]; native_decide
        have hram2 := s2_store_zpw_ram n hsi hmd (Or.inl hmn)
        rw [hmn] at hram2; dsimp only at hram2
        have hzp : (romByteAt (n.pc + 1)).toNat = 5 := by rw [hpc]; native_decide
        rw [hzp] at hram2
        have hs' : (NesMario.cpuTick.run n).2.s = n.s := by rw [heq]; exact (exec_s_eq_of_nomodS _ (by have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho) (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.2.2.1
        have hpc' : (NesMario.cpuTick.run n).2.pc = 0x8E0C := by
          rw [heq, (s2_exact_pc n hsi).2.2.2 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide)
            (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmd, hpc]; rfl
        have hy' : (NesMario.cpuTick.run n).2.y = n.y := by rw [heq]; exact (exec_y_eq_of_nomodY _ (by have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho) (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.1
        have hsm' : StackMatches (NesMario.cpuTick.run n).2.ram (NesMario.cpuTick.run n).2.s (Frame.bytes (Frame.disp site len idx 0) ++ rest.flatMap Frame.bytes) := by
          rw [hs', heq, hmn, hram2]; exact stackMatches_set_zp n.ram hsz 5 (by omega) n.a n.s _ hsm
        refine ⟨1, 0, [], Frame.disp site len idx 0 :: rest, ?_, hsm', by rw [hs']; exact hlen, (fun r a b c hm => hrets_r r a b c (by simpa using hm)), ?_, fun hm => absurd (by simpa using hm) hno_bd_r⟩
        · exact ⟨by rw [hpc']; native_decide, by decide, by
            rw [hpc']; simp only [show inJumpEngine 0x8E0C = true by decide, ite_true]
            exact ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hmem_d, hlt_d, htail_r,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by rw [hy']; exact hjy,
                by rw [heq, hmn, hram2, ModeStep.ram_get!_set!_ne _ hsz 5 4 _ (by omega) (by omega)]; exact hj4,
                by rw [heq, hmn, hram2, ModeStep.ram_get!_set!_eq _ hsz 5 _ (by omega)]; exact hja⟩))))))⟩⟩
        · intro hm; rw [h071f_je]; exact h92 hm
      · -- 0x8E0C (`INY`)
        subst hr0
        have hmn : staticMn n.pc = .INY := by rw [hpc]; native_decide
        have hmd : staticMode n.pc = .imp := by rw [hpc]; native_decide
        have hram' : (NesMario.cpuTick.run n).2.ram = n.ram := by rw [heq]; exact (exec_preserves_regs_nonmod n hsi).1 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)
        have hs' : (NesMario.cpuTick.run n).2.s = n.s := by rw [heq]; exact (exec_s_eq_of_nomodS _ (by have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho) (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.2.2.1
        have hpc' : (NesMario.cpuTick.run n).2.pc = 0x8E0D := by
          rw [heq, (s2_exact_pc n hsi).2.2.2 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide)
            (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmd, hpc]; rfl
        have hy' : (NesMario.cpuTick.run n).2.y = UInt8.ofNat (2 * idx + 1) := by
          rw [heq, hmn]; simp only [exec, setY, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [(s2_addr_fetch_regs n).2.2.2.1]
          have hlen100 := (cfgV3_parts.2.2.2.2.1 site len hmem_d).1
          rw [hjy]; exact (u8_double_half idx (by omega)).2.1
        refine ⟨1, 0, [], Frame.disp site len idx 0 :: rest, ?_, by rw [hram', hs']; exact hsm, by rw [hs']; exact hlen, (fun r a b c hm => hrets_r r a b c (by simpa using hm)), ?_, fun hm => absurd (by simpa using hm) hno_bd_r⟩
        · exact ⟨by rw [hpc']; native_decide, by decide, by
            rw [hpc']; simp only [show inJumpEngine 0x8E0D = true by decide, ite_true]
            exact ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hmem_d, hlt_d, htail_r,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hy',
                by rw [hram']; exact hj4, by rw [hram']; exact hj5⟩)))))))⟩⟩
        · intro hm; rw [h071f_je]; exact h92 hm
      · -- 0x8E0D (`LDA ($04),Y`)
        subst hr0
        have hmn : staticMn n.pc = .LDA := by rw [hpc]; native_decide
        have hmd : staticMode n.pc = .iyr := by rw [hpc]; native_decide
        have hram' : (NesMario.cpuTick.run n).2.ram = n.ram := by rw [heq]; exact (exec_preserves_regs_nonmod n hsi).1 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)
        have hs' : (NesMario.cpuTick.run n).2.s = n.s := by rw [heq]; exact (exec_s_eq_of_nomodS _ (by have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho) (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.2.2.1
        have hpc' : (NesMario.cpuTick.run n).2.pc = 0x8E0F := by
          rw [heq, (s2_exact_pc n hsi).2.2.2 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide)
            (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmd, hpc]; rfl
        have hy' : (NesMario.cpuTick.run n).2.y = n.y := by rw [heq]; exact (exec_y_eq_of_nomodY _ (by have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho) (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.1
        have ha' : (NesMario.cpuTick.run n).2.a = (siteTarget site idx).toUInt8 := by
          have hlen100 := (cfgV3_parts.2.2.2.2.1 site len hmem_d).1
          have hw := ramWordAt_of_lo_hi n.ram 4 (site + 2) hj4 hj5
          have hge := (siteTarget_ge_8000 site len idx hmem_d hlt_d).1
          have hge_r : ramWordAt n.ram (0x04 : UInt8).toNat + n.y.toUInt16 ≥ 0x8000 := by
            rw [show (0x04 : UInt8).toNat = 4 by decide, hw, hjy]; exact hge
          have hrm := s2_iyr_rm_rom n hsi hmd 0x04 (by rw [hpc]; native_decide) (by decide) hge_r
          rw [heq, hmn]; simp only [exec, setA, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hrm]
          have hb := (siteTarget_bytes site idx (by omega)).1
          rw [show (0x04 : UInt8).toNat = 4 by decide]
          have haddr : ramWordAt n.ram 4 + n.y.toUInt16 = (site + 2) + (UInt8.ofNat (2 * idx + 1)).toUInt16 := by
            rw [hw, hjy]
          rw [haddr, hb]
        refine ⟨1, 0, [], Frame.disp site len idx 0 :: rest, ?_, by rw [hram', hs']; exact hsm, by rw [hs']; exact hlen, (fun r a b c hm => hrets_r r a b c (by simpa using hm)), ?_, fun hm => absurd (by simpa using hm) hno_bd_r⟩
        · exact ⟨by rw [hpc']; native_decide, by decide, by
            rw [hpc']; simp only [show inJumpEngine 0x8E0F = true by decide, ite_true]
            exact ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hmem_d, hlt_d, htail_r,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by rw [hy']; exact hjy,
                by rw [hram']; exact hj4, by rw [hram']; exact hj5, ha'⟩))))))))⟩⟩
        · intro hm; rw [h071f_je]; exact h92 hm
      · -- 0x8E0F (`STA $06`)
        subst hr0
        have hmn : staticMn n.pc = .STA := by rw [hpc]; native_decide
        have hmd : staticMode n.pc = .zpw := by rw [hpc]; native_decide
        have hram2 := s2_store_zpw_ram n hsi hmd (Or.inl hmn)
        rw [hmn] at hram2; dsimp only at hram2
        have hzp : (romByteAt (n.pc + 1)).toNat = 6 := by rw [hpc]; native_decide
        rw [hzp] at hram2
        have hs' : (NesMario.cpuTick.run n).2.s = n.s := by rw [heq]; exact (exec_s_eq_of_nomodS _ (by have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho) (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.2.2.1
        have hpc' : (NesMario.cpuTick.run n).2.pc = 0x8E11 := by
          rw [heq, (s2_exact_pc n hsi).2.2.2 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide)
            (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmd, hpc]; rfl
        have hy' : (NesMario.cpuTick.run n).2.y = n.y := by rw [heq]; exact (exec_y_eq_of_nomodY _ (by have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho) (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.1
        have hsm' : StackMatches (NesMario.cpuTick.run n).2.ram (NesMario.cpuTick.run n).2.s (Frame.bytes (Frame.disp site len idx 0) ++ rest.flatMap Frame.bytes) := by
          rw [hs', heq, hmn, hram2]; exact stackMatches_set_zp n.ram hsz 6 (by omega) n.a n.s _ hsm
        refine ⟨1, 0, [], Frame.disp site len idx 0 :: rest, ?_, hsm', by rw [hs']; exact hlen, (fun r a b c hm => hrets_r r a b c (by simpa using hm)), ?_, fun hm => absurd (by simpa using hm) hno_bd_r⟩
        · exact ⟨by rw [hpc']; native_decide, by decide, by
            rw [hpc']; simp only [show inJumpEngine 0x8E11 = true by decide, ite_true]
            exact ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hmem_d, hlt_d, htail_r,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by rw [hy']; exact hjy,
                by rw [heq, hmn, hram2, ModeStep.ram_get!_set!_ne _ hsz 6 4 _ (by omega) (by omega)]; exact hj4,
                by rw [heq, hmn, hram2, ModeStep.ram_get!_set!_ne _ hsz 6 5 _ (by omega) (by omega)]; exact hj5,
                by rw [heq, hmn, hram2, ModeStep.ram_get!_set!_eq _ hsz 6 _ (by omega)]; exact hja⟩)))))))))⟩⟩
        · intro hm; rw [h071f_je]; exact h92 hm
      · -- 0x8E11 (`INY`)
        subst hr0
        have hmn : staticMn n.pc = .INY := by rw [hpc]; native_decide
        have hmd : staticMode n.pc = .imp := by rw [hpc]; native_decide
        have hram' : (NesMario.cpuTick.run n).2.ram = n.ram := by rw [heq]; exact (exec_preserves_regs_nonmod n hsi).1 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)
        have hs' : (NesMario.cpuTick.run n).2.s = n.s := by rw [heq]; exact (exec_s_eq_of_nomodS _ (by have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho) (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.2.2.1
        have hpc' : (NesMario.cpuTick.run n).2.pc = 0x8E12 := by
          rw [heq, (s2_exact_pc n hsi).2.2.2 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide)
            (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmd, hpc]; rfl
        have hy' : (NesMario.cpuTick.run n).2.y = UInt8.ofNat (2 * idx + 2) := by
          rw [heq, hmn]; simp only [exec, setY, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [(s2_addr_fetch_regs n).2.2.2.1]
          have hlen100 := (cfgV3_parts.2.2.2.2.1 site len hmem_d).1
          rw [hjy]; exact (u8_double_half idx (by omega)).2.2
        refine ⟨1, 0, [], Frame.disp site len idx 0 :: rest, ?_, by rw [hram', hs']; exact hsm, by rw [hs']; exact hlen, (fun r a b c hm => hrets_r r a b c (by simpa using hm)), ?_, fun hm => absurd (by simpa using hm) hno_bd_r⟩
        · exact ⟨by rw [hpc']; native_decide, by decide, by
            rw [hpc']; simp only [show inJumpEngine 0x8E12 = true by decide, ite_true]
            exact ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hmem_d, hlt_d, htail_r,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hy',
                by rw [hram']; exact hj4, by rw [hram']; exact hj5, by rw [hram']; exact hj6⟩))))))))))⟩⟩
        · intro hm; rw [h071f_je]; exact h92 hm
      · -- 0x8E12 (`LDA ($04),Y`)
        subst hr0
        have hmn : staticMn n.pc = .LDA := by rw [hpc]; native_decide
        have hmd : staticMode n.pc = .iyr := by rw [hpc]; native_decide
        have hram' : (NesMario.cpuTick.run n).2.ram = n.ram := by rw [heq]; exact (exec_preserves_regs_nonmod n hsi).1 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)
        have hs' : (NesMario.cpuTick.run n).2.s = n.s := by rw [heq]; exact (exec_s_eq_of_nomodS _ (by have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho) (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.2.2.1
        have hpc' : (NesMario.cpuTick.run n).2.pc = 0x8E14 := by
          rw [heq, (s2_exact_pc n hsi).2.2.2 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide)
            (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmd, hpc]; rfl
        have ha' : (NesMario.cpuTick.run n).2.a = (siteTarget site idx >>> 8).toUInt8 := by
          have hlen100 := (cfgV3_parts.2.2.2.2.1 site len hmem_d).1
          have hw := ramWordAt_of_lo_hi n.ram 4 (site + 2) hj4 hj5
          have hge := (siteTarget_ge_8000 site len idx hmem_d hlt_d).2
          have hge_r : ramWordAt n.ram (0x04 : UInt8).toNat + n.y.toUInt16 ≥ 0x8000 := by
            rw [show (0x04 : UInt8).toNat = 4 by decide, hw, hjy]; exact hge
          have hrm := s2_iyr_rm_rom n hsi hmd 0x04 (by rw [hpc]; native_decide) (by decide) hge_r
          rw [heq, hmn]; simp only [exec, setA, StateT.run_bind, bindId, StateT.run_get, pureId, StateT.run_modify]; rw [hrm]
          have hb := (siteTarget_bytes site idx (by omega)).2
          rw [show (0x04 : UInt8).toNat = 4 by decide]
          have haddr : ramWordAt n.ram 4 + n.y.toUInt16 = (site + 2) + (UInt8.ofNat (2 * idx + 2)).toUInt16 := by
            rw [hw, hjy]
          rw [haddr, hb]
        refine ⟨1, 0, [], Frame.disp site len idx 0 :: rest, ?_, by rw [hram', hs']; exact hsm, by rw [hs']; exact hlen, (fun r a b c hm => hrets_r r a b c (by simpa using hm)), ?_, fun hm => absurd (by simpa using hm) hno_bd_r⟩
        · exact ⟨by rw [hpc']; native_decide, by decide, by
            rw [hpc']; simp only [show inJumpEngine 0x8E14 = true by decide, ite_true]
            exact ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hmem_d, hlt_d, htail_r,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl,
                by rw [hram']; exact hj6, ha'⟩)))))))))))⟩⟩
        · intro hm; rw [h071f_je]; exact h92 hm
      · -- 0x8E14 (`STA $07`)
        subst hr0
        have hmn : staticMn n.pc = .STA := by rw [hpc]; native_decide
        have hmd : staticMode n.pc = .zpw := by rw [hpc]; native_decide
        have hram2 := s2_store_zpw_ram n hsi hmd (Or.inl hmn)
        rw [hmn] at hram2; dsimp only at hram2
        have hzp : (romByteAt (n.pc + 1)).toNat = 7 := by rw [hpc]; native_decide
        rw [hzp] at hram2
        have hs' : (NesMario.cpuTick.run n).2.s = n.s := by rw [heq]; exact (exec_s_eq_of_nomodS _ (by have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho) (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.2.2.1
        have hpc' : (NesMario.cpuTick.run n).2.pc = 0x8E16 := by
          rw [heq, (s2_exact_pc n hsi).2.2.2 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide)
            (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide), hmd, hpc]; rfl
        have hsm' : StackMatches (NesMario.cpuTick.run n).2.ram (NesMario.cpuTick.run n).2.s (Frame.bytes (Frame.disp site len idx 0) ++ rest.flatMap Frame.bytes) := by
          rw [hs', heq, hmn, hram2]; exact stackMatches_set_zp n.ram hsz 7 (by omega) n.a n.s _ hsm
        refine ⟨1, 0, [], Frame.disp site len idx 0 :: rest, ?_, hsm', by rw [hs']; exact hlen, (fun r a b c hm => hrets_r r a b c (by simpa using hm)), ?_, fun hm => absurd (by simpa using hm) hno_bd_r⟩
        · exact ⟨by rw [hpc']; native_decide, by decide, by
            rw [hpc']; simp only [show inJumpEngine 0x8E16 = true by decide, ite_true]
            exact ⟨trivial, trivial, site, len, idx, 0, rest, rfl, hmem_d, hlt_d, htail_r,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl,
                by rw [heq, hmn, hram2, ModeStep.ram_get!_set!_ne _ hsz 7 6 _ (by omega) (by omega)]; exact hj6,
                by rw [heq, hmn, hram2, ModeStep.ram_get!_set!_eq _ hsz 7 _ (by omega)]; exact hja⟩)))))))))))⟩⟩
        · intro hm; rw [h071f_je]; exact h92 hm
      · -- 0x8E16: `JMP ($0006)` pops `Frame.disp site len idx 0`, leaving `rest`!
        subst hr0
        have hmn : staticMn n.pc = .JMP := by rw [hpc]; native_decide
        have hmd : staticMode n.pc = .ind := by rw [hpc]; native_decide
        have hpw : romWordAt (n.pc + 1) = 0x0006 := by rw [hpc]; native_decide
        have hw6 : ramWordAt n.ram 6 = siteTarget site idx := ramWordAt_of_lo_hi n.ram 6 (siteTarget site idx) h6 h7
        have hpc' : (NesMario.cpuTick.run n).2.pc = siteTarget site idx := by
          rw [heq, (s2_exact_pc n hsi).2.1 hmn hmd, hpw]; exact hw6
        have hram' : (NesMario.cpuTick.run n).2.ram = n.ram := by rw [heq]; exact (exec_preserves_regs_nonmod n hsi).1 (by rw [hmn]; rfl) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide) (by rw [hmn]; decide)
        have hs' : (NesMario.cpuTick.run n).2.s = n.s := by rw [heq]; exact (exec_s_eq_of_nomodS _ (by have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho) (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.2.2.1
        have htd := (cfgV3_parts.2.2.2.2.1 site len hmem_d).2.2.2.1 idx hlt_d
        refine ⟨1, 2, [], rest, ⟨by rw [hpc']; exact htd.2, by decide, by rw [hpc', htd.1]; simp [htail_r]⟩,
          by rw [hram', hs']; simpa [Frame.bytes] using hsm, by rw [hs']; simpa [Frame.bytes] using hlen,
          hrets_r, fun hm => ?_, fun hm => absurd hm hno_bd_r⟩
        obtain ⟨h1, _, hall_c, hab_r⟩ := h92_disp hm
        have hc_tgt : isInC92c8 (siteTarget site idx) = true := List.all_eq_true.mp hall_c idx (List.mem_range.mpr hlt_d)
        refine ⟨by rw [h071f_je]; exact h1, hab_r, ?_⟩
        rw [hpc']; cases rest with
        | nil => exact hc_tgt
        | cons f rs => cases f with | disp _ _ _ _ => simp [FramesTailWF] at htail_r | call _ _ _ _ => exact hc_tgt | nmi _ _ _ _ _ => exact hc_tgt
    · -- Outside JumpEngine (`inJumpEngine n.pc = false`)
      have htw := hwf.2.2; rw [Bool.eq_false_iff.mpr hje, ite_eq_right Bool.false_ne_true] at htw
      by_cases htxs : staticMn n.pc = .TXS
      · have h8009 : n.pc = 0x8009 := hmisc.1 htxs
        rcases hsc'.2.2.2 with ⟨k', d', ct', fs', hwf', hsm', hlen', hbf', _, _⟩
        have hpc' : (NesMario.cpuTick.run n).2.pc = 0x800A := by
          rw [heq, (s2_exact_pc n hsi).2.2.2 (by rw [h8009]; native_decide) (by rw [h8009]; native_decide)
            (by rw [h8009]; native_decide) (by rw [h8009]; native_decide) (by rw [h8009]; native_decide)
            (by rw [h8009]; native_decide) (by rw [h8009]; native_decide), h8009]; native_decide
        have hsh0a : shapeAt 0x800A = some (0, 2) := by native_decide
        have hk0 : k' = 0 := (Prod.mk.inj (Option.some.inj (by rw [← hpc'] at hsh0a; exact hwf'.1.symm.trans hsh0a))).1
        have hfs_nil : fs' = [] := by
          have hnje' : inJumpEngine (NesMario.cpuTick.run n).2.pc = false := by rw [hpc']; decide
          have ht := hwf'.2.2; rw [hnje', ite_eq_right Bool.false_ne_true, hk0] at ht
          cases fs' with
          | nil => rfl
          | cons fr _ => cases fr <;> simp [FramesTailWF] at ht
        subst hfs_nil
        exact ⟨k', d', ct', [], hwf', hsm', hlen', (fun _ _ _ _ hm => by cases hm), (fun ⟨_,_,_,hm⟩ => by cases hm), (fun ⟨_,_,_,hm⟩ => by cases hm)⟩
      · by_cases hrti : staticMn n.pc = .RTI
        · have h8181 : n.pc = 0x8181 := hcfg.2.2.1 hrti
          have hsh : shapeAt 0x8181 = some (2, 2) := by native_decide
          have hkd : k = 2 ∧ d = 2 := Prod.mk.inj (Option.some.inj (by rw [← h8181] at hsh; exact hwf.1.symm.trans hsh))
          rcases hkd with ⟨rfl, rfl⟩
          cases fs with
          | nil => simp [FramesTailWF] at htw
          | cons fr rest =>
            cases fr with
            | disp _ _ _ _ => simp [FramesTailWF] at htw
            | call _ _ _ _ => simp [FramesTailWF] at htw
            | nmi p ret pk pd pts =>
              dsimp [FramesTailWF] at htw
              rcases htw with ⟨hct_len, _, hsh_r, hnje_r, hpk_le, _, _, htail_r⟩
              have hct_nil : ct = [] := by cases ct with | nil => rfl | cons _ _ => simp at hct_len
              subst hct_nil
              have hlo : n.ram.get! (stackAddr (n.s + 1 + 1) &&& 0x7FF).toNat = ret.toUInt8 := hsm.2.1
              have hhi : n.ram.get! (stackAddr (n.s + 1 + 1 + 1) &&& 0x7FF).toNat = (ret >>> 8).toUInt8 := hsm.2.2.1
              have h1 := s2_addr_fetch_regs n
              have hs_lt : ∀ u : UInt8, ((0x100 : UInt16) ||| u.toUInt16) < 0x2000 := fun u =>
                (ModeStep.u8_stack_arith u).2.2.1
              have hrec : (ret.toUInt8.toUInt16 ||| ((ret >>> 8).toUInt8.toUInt16 <<< 8)) = ret := by
                apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
                simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
                  UInt8.toBitVec_toUInt16, UInt16.toBitVec_toUInt8, BitVec.getLsbD_or,
                  BitVec.getLsbD_setWidth]
                by_cases h8 : i < 8
                · simp [h8, hi]
                · simp [h8, hi, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
              have hbr : ∀ (t : Nes) (u : UInt8), (busRead t (0x100 ||| u.toUInt16)).2 =
                  t.ram.get! (stackAddr u &&& 0x7FF).toNat := fun t u => busRead_ram_val t _ (hs_lt u)
              have hrti_out : (NesMario.cpuTick.run n).2.pc = ret ∧
                  (NesMario.cpuTick.run n).2.s = n.s + 1 + 1 + 1 ∧
                  (NesMario.cpuTick.run n).2.ram = n.ram := by
                rw [heq, hrti]; dsimp [exec]
                simp only [pullS, modP, rd, StateT.run_modifyGet, StateT.run_modify, pureId, hbr, busRead_ram, busRead_s, h1.1, h1.2.2.2.2.2.1, hlo, hhi]
                exact ⟨hrec, by simp, by simp⟩
              have hp1 := stackMatches_pop1 (ram := n.ram) (s := n.s) (b := p)
                (bs := ret.toUInt8 :: (ret >>> 8).toUInt8 :: (pts ++ rest.flatMap Frame.bytes))
                (by simpa [List.nil_append, List.flatMap_cons, Frame.bytes, List.cons_append] using hlen)
                (by simpa [List.nil_append, List.flatMap_cons, Frame.bytes, List.cons_append] using hsm)
              have hp2 := stackMatches_pop1 (ram := n.ram) (s := n.s + 1) (b := ret.toUInt8)
                (bs := (ret >>> 8).toUInt8 :: (pts ++ rest.flatMap Frame.bytes)) hp1.2.2 hp1.2.1
              have hp3 := stackMatches_pop1 (ram := n.ram) (s := n.s + 1 + 1) (b := (ret >>> 8).toUInt8)
                (bs := pts ++ rest.flatMap Frame.bytes) hp2.2.2 hp2.2.1
              refine ⟨pk, pd, pts, rest, ⟨by rw [hrti_out.1]; exact hsh_r, hpk_le, by rw [hrti_out.1, hnje_r, ite_eq_right Bool.false_ne_true]; exact htail_r⟩,
                by rw [hrti_out.2.2, hrti_out.2.1]; exact hp3.2.1,
                by rw [hrti_out.2.1]; exact hp3.2.2,
                fun r a b c hm => hrets r a b c (by simp [hm]),
                fun ⟨a,b,c,hm⟩ => False.elim ((h92 ⟨a,b,c, by simp [hm]⟩).2.1 ⟨a,b,c,hm⟩),
                fun ⟨a,b,c,hm⟩ => False.elim (hbd ⟨a,b,c, by simp [hm]⟩).2⟩
        · by_cases hrts : staticMn n.pc = .RTS
          · obtain ⟨ret, ck, cd, cts, rest, rfl, hsh_r, hpc_r, hs_r, hram_r, _, _, _, _⟩ :=
              s2_rts_from_frame n hsi hrts hwf hsm
            have hct_nil : ct = [] := by
              have hsh1 := hcfg.2.2.2.1 hrts
              have hk1d2 : k = 1 ∧ d = 2 := Prod.mk.inj (Option.some.inj (hwf.1.symm.trans hsh1))
              rcases hk1d2 with ⟨rfl, rfl⟩
              dsimp [FramesTailWF] at htw; cases ct with | nil => rfl | cons _ _ => have := htw.1; simp at this
            subst hct_nil
            have hsh1 := hcfg.2.2.2.1 hrts
            have hk1d2 : k = 1 ∧ d = 2 := Prod.mk.inj (Option.some.inj (hwf.1.symm.trans hsh1))
            rcases hk1d2 with ⟨rfl, rfl⟩
            dsimp [FramesTailWF] at htw
            rcases htw with ⟨_, _, _, hnje_r, hck_le, _, htail_r⟩
            have hsm_pop := ramWord_of_stackMatches_rts
              (ram := n.ram) (s := n.s) (ret := ret) (rest := cts ++ rest.flatMap Frame.bytes)
              (by simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using hlen)
              (by simpa [List.flatMap_cons, Frame.bytes, List.append_assoc] using hsm)
            refine ⟨ck, cd, cts, rest, ⟨by rw [heq, hpc_r]; exact hsh_r, hck_le, by rw [heq, hpc_r, hnje_r, ite_eq_right Bool.false_ne_true]; exact htail_r⟩,
              by rw [heq, hram_r, hs_r]; exact hsm_pop.2.1,
              by rw [heq, hs_r]; exact hsm_pop.2.2,
              fun r a b c hm => hrets r a b c (by simp [hm]),
              fun hm => ?_, fun hm => ?_⟩
            · have hm' : ∃ a b c, Frame.call 0x92BF a b c ∈ Frame.call ret ck cd cts :: rest :=
                let ⟨a,b,c,h⟩ := hm; ⟨a,b,c, by simp [h]⟩
              obtain ⟨h1, hab, _⟩ := h92 hm'
              have hne : ret ≠ 0x92BF := by
                intro he92; dsimp [FramesAboveInClosure] at hab; rw [ite_eq_left he92] at hab; exact hab hm
              dsimp [FramesAboveInClosure] at hab; rw [ite_eq_right hne] at hab
              have hc_ret : isInC92c8 ret = true := hab.1 hm
              have h071f : (NesMario.cpuTick.run n).2.ram.get! 0x71F = n.ram.get! 0x71F := by rw [heq, hram_r]
              refine ⟨by rw [h071f]; exact h1, hab.2, ?_⟩
              rw [heq, hpc_r]
              cases rest with
              | nil => exact hc_ret
              | cons f rs => cases f with | disp _ _ _ _ => simp [FramesTailWF] at htail_r | call _ _ _ _ => exact hc_ret | nmi _ _ _ _ _ => exact hc_ret
            · exfalso
              have hm' : ∃ a b c, Frame.call 0xBDB4 a b c ∈ Frame.call ret ck cd cts :: rest :=
                let ⟨a,b,c,h⟩ := hm; ⟨a,b,c, by simp [h]⟩
              have hno := (hbd hm').2
              rcases hm with ⟨a,b,c,h⟩
              by_cases hebd : ret = 0xBDB4
              · subst hebd; exact hno a b c h
              · simp [hebd] at hno
          · by_cases hjsr : staticMn n.pc = .JSR
            · have hmd : staticMode n.pc = .abw := by
                have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && staticMn e.1 == .JSR then staticMode e.1 == .abw else true) = true := by native_decide
                have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
                simp only [hwf.2.1, hjsr, show (Mn.JSR == Mn.JSR) = true by rfl] at hh
                cases hm : staticMode n.pc <;> rw [hm] at hh <;> first | rfl | exact absurd hh (by decide)
              have hjs := s2_jsr_stack n hsi hjsr hmd
              have hjinfo := cfgV3_parts.2.2.2.2.2.1 n.pc k d hwf.1 hwf.2.1 hjsr
              have hpush := stackMatches_push2 n.ram n.s (((n.pc + 2) >>> 8).toUInt8) (n.pc + 2).toUInt8
                (ct ++ fs.flatMap Frame.bytes) hsz (by omega) hlen hsm
              by_cases h8e : romWordAt (n.pc + 1) = 0x8E04
              · rw [ite_eq_left h8e] at hjinfo
                rcases hjinfo with ⟨⟨len, hmem_d⟩, hk1, hd2⟩
                subst hk1; subst hd2
                have hct_nil : ct = [] := by
                  cases fs with
                  | nil => simp [FramesTailWF] at htw
                  | cons f rs =>
                    cases f with
                    | disp _ _ _ _ => simp [FramesTailWF] at htw
                    | call _ _ _ _ => dsimp [FramesTailWF] at htw; cases ct with | nil => rfl | cons _ _ => simp at htw
                    | nmi _ _ _ _ _ => simp [FramesTailWF] at htw
                subst hct_nil
                have hlt_len : n.a.toNat < len := hred.1 len hmem_d
                refine ⟨1, 2, [], Frame.disp n.pc len n.a.toNat 2 :: fs, ?_, ?_, ?_,
                  fun r a b c hm => hrets r a b c (by simp only [List.mem_cons] at hm; rcases hm with h | h; cases h; exact h),
                  fun hm => ?_, fun hm => ?_⟩
                · refine ⟨by rw [heq, hjs.1, h8e]; native_decide, by decide, ?_⟩
                  rw [heq, hjs.1, h8e]; simp only [show inJumpEngine 0x8E04 = true by decide, ite_true]
                  exact ⟨trivial, trivial, n.pc, len, n.a.toNat, 2, fs, rfl, hmem_d, hlt_len, htw,
                    Or.inl ⟨rfl, rfl, by rw [hjs.2.2.2.1]⟩⟩
                · rw [heq, hjs.2.2.1, hjs.2.1]
                  simpa [List.nil_append, List.flatMap_cons, Frame.bytes] using hpush.1
                · rw [heq, hjs.2.1]
                  simpa [List.nil_append, List.flatMap_cons, Frame.bytes] using hpush.2
                · rcases hm with ⟨a,b,c,h⟩; simp only [List.mem_cons] at h
                  have hm_fs : ∃ a b c, Frame.call 0x92BF a b c ∈ fs := ⟨a,b,c, by rcases h with h | h; cases h; exact h⟩
                  obtain ⟨h1, hab, hsc_pc⟩ := h92 hm_fs
                  have hc_pc : isInC92c8 n.pc = true := by
                    cases fs with
                    | nil => rcases hm_fs with ⟨_,_,_,h0⟩; cases h0
                    | cons f rs => cases f with | disp _ _ _ _ => simp [FramesTailWF] at htw | call _ _ _ _ => exact hsc_pc | nmi _ _ _ _ _ => exact hsc_pc
                  have hj_c := (c92c8_props hwf.1 hwf.2.1 hc_pc).2.2.2.2.2.2.2.2.2.2 hjsr
                  rw [ite_eq_left h8e] at hj_c
                  rcases hj_c with ⟨len2, hmem2, hall2⟩
                  have hll : len = len2 := by
                    have h1' := siteLength_eq_some_iff.mpr hmem_d
                    have h2' := siteLength_eq_some_iff.mpr hmem2
                    exact Option.some.inj (h1'.symm.trans h2')
                  subst hll
                  exact ⟨by rw [hram_071f_if_c92 hc_pc]; exact h1, ⟨fun _ => hall2, hab⟩, hc_pc⟩
                · exfalso
                  rcases hm with ⟨a,b,c,h⟩; simp only [List.mem_cons] at h
                  have hm_fs : ∃ a b c, Frame.call 0xBDB4 a b c ∈ fs := ⟨a,b,c, by rcases h with h | h; cases h; exact h⟩
                  exact (bdf6_props (hbd hm_fs).1).2.2.1 hjsr
              · rw [ite_eq_right h8e] at hjinfo
                rcases hjinfo with ⟨hsh_cal, hsh_ret, hnje_ret, hfl_ret⟩
                have hret_eq : (n.pc + 3) - 1 = n.pc + 2 := by
                  apply UInt16.toNat.inj
                  rw [UInt16.toNat_sub, UInt16.toNat_add, UInt16.toNat_add]
                  change (65535 + (n.pc.toNat + 3) % 65536) % 65536 = (n.pc.toNat + 2) % 65536; omega
                refine ⟨1, 2, [], Frame.call (n.pc + 3) k d ct :: fs, ?_, ?_, ?_,
                  fun r a b c hm => by
                    simp only [List.mem_cons] at hm
                    rcases hm with heq_f | hm_r
                    · cases heq_f; exact ⟨n.pc, k, d, hwf.1, hwf.2.1, hjsr, rfl⟩
                    · exact hrets r a b c hm_r,
                  fun hm => ?_, fun hm => ?_⟩
                · refine ⟨by rw [heq, hjs.1]; exact hsh_cal, by decide, ?_⟩
                  have hnje_cal : inJumpEngine (romWordAt (n.pc + 1)) = false := by
                    cases h : inJumpEngine (romWordAt (n.pc + 1))
                    · rfl
                    · have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && staticMn e.1 == .JSR && inJumpEngine (romWordAt (e.1 + 1)) then romWordAt (e.1 + 1) == 0x8E04 else true) = true := by native_decide
                      have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
                      simp only [hwf.2.1, hjsr, h, show (Mn.JSR == Mn.JSR) = true by rfl, decide_true, Bool.and_self, ite_true, beq_iff_eq] at hh
                      exact absurd hh h8e
                  rw [heq, hjs.1, hnje_cal, ite_eq_right Bool.false_ne_true]
                  dsimp [FramesTailWF]
                  exact ⟨rfl, by decide, hsh_ret, hnje_ret, hwf.2.1, hfl_ret, htw⟩
                · rw [heq, hjs.2.2.1, hjs.2.1]
                  simpa [List.nil_append, List.flatMap_cons, Frame.bytes, hret_eq, List.append_assoc] using hpush.1
                · rw [heq, hjs.2.1]
                  simpa [List.nil_append, List.flatMap_cons, Frame.bytes, hret_eq, List.append_assoc] using hpush.2
                · rcases hm with ⟨a,b,c,h⟩; simp only [List.mem_cons] at h
                  rcases h with heq_f | hm_r
                  · have heq_ret : n.pc + 3 = 0x92BF := (Frame.call.inj heq_f).1.symm
                    have h92bc : n.pc = 0x92BC := (c92c8_jsr_caller hwf.1 hwf.2.1 hjsr).2 heq_ret
                    have hnot_fs : ¬ ∃ ck cd cts, Frame.call 0x92BF ck cd cts ∈ fs := by
                      intro hm_fs
                      have hsc_pc := (h92 hm_fs).2.2
                      have hcc : isInC92c8 n.pc = true := by
                        cases fs with
                        | nil => rcases hm_fs with ⟨_,_,_,h0⟩; cases h0
                        | cons f rs => cases f with | disp _ _ _ _ => simp [FramesTailWF] at htw | call _ _ _ _ => exact hsc_pc | nmi _ _ _ _ _ => exact hsc_pc
                      rw [h92bc, c92c8_not_92b7_92bf_bc.2.2.1] at hcc; cases hcc
                    have hpos : 1 ≤ (n.ram.get! 0x71F).toNat := (hg.areaParserV3.2.2.2.2.1 h92bc).2
                    have h071f : (NesMario.cpuTick.run n).2.ram.get! 0x71F = n.ram.get! 0x71F := by
                      rw [heq, hjs.2.2.1]
                      have hne7 : ∀ sp : UInt8, (stackAddr sp &&& 0x7FF).toNat ≠ 0x71F := fun sp => by
                        have := (ModeStep.u8_stack_arith sp).2.2.2.2.2.2.2.2; omega
                      rw [ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, hsz]) _ 0x71F _ (by omega) (hne7 _),
                          ModeStep.ram_get!_set!_ne _ hsz _ 0x71F _ (by omega) (hne7 _)]
                    refine ⟨by rw [h071f]; exact hpos, ?_, ?_⟩
                    · dsimp [FramesAboveInClosure]; rw [ite_eq_left heq_ret]; exact hnot_fs
                    · rw [heq, hjs.1, h92bc, show romWordAt (0x92BC + 1) = 0x92C8 by native_decide]
                      exact c92c8_not_92b7_92bf_bc.2.2.2
                  · have hm_fs : ∃ a b c, Frame.call 0x92BF a b c ∈ fs := ⟨a,b,c, hm_r⟩
                    obtain ⟨h1, hab, hsc_pc⟩ := h92 hm_fs
                    have hc_pc : isInC92c8 n.pc = true := by
                      cases fs with
                      | nil => cases hm_r
                      | cons f rs => cases f with | disp _ _ _ _ => simp [FramesTailWF] at htw | call _ _ _ _ => exact hsc_pc | nmi _ _ _ _ _ => exact hsc_pc
                    have hj_c := (c92c8_props hwf.1 hwf.2.1 hc_pc).2.2.2.2.2.2.2.2.2.2 hjsr
                    rw [ite_eq_right h8e] at hj_c
                    have hne_92 : n.pc + 3 ≠ 0x92BF := by
                      intro he92
                      have hbc := (c92c8_jsr_caller hwf.1 hwf.2.1 hjsr).2 he92
                      rw [hbc, c92c8_not_92b7_92bf_bc.2.2.1] at hc_pc; cases hc_pc
                    refine ⟨by rw [hram_071f_if_c92 hc_pc]; exact h1, ?_, by rw [heq, hjs.1]; exact hj_c.1⟩
                    dsimp [FramesAboveInClosure]; rw [ite_eq_right hne_92]
                    exact ⟨fun _ => hj_c.2, hab⟩
                · rcases hm with ⟨a,b,c,h⟩; simp only [List.mem_cons] at h
                  rcases h with heq_f | hm_r
                  · have heq_ret : n.pc + 3 = 0xBDB4 := (Frame.call.inj heq_f).1.symm
                    have hbdb1 : n.pc = 0xBDB1 := bdf6_jsr_92bf_caller hwf.1 hwf.2.1 hjsr heq_ret
                    rw [heq_ret]
                    refine ⟨by rw [heq, hjs.1, hbdb1, show romWordAt (0xBDB1 + 1) = 0xBDF6 by native_decide]; decide, ?_⟩
                    intro ck cd cts hm_fs
                    have hin := (hbd ⟨ck, cd, cts, hm_fs⟩).1
                    rw [hbdb1] at hin; exact absurd hin (by decide)
                  · exfalso
                    exact (bdf6_props (hbd ⟨a,b,c, hm_r⟩).1).2.2.1 hjsr
            · by_cases hpp : staticMn n.pc = .PHA ∨ staticMn n.pc = .PHP
              · have hmd : staticMode n.pc = .imp := by
                  have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && (staticMn e.1 == .PHA || staticMn e.1 == .PHP) then staticMode e.1 == .imp else true) = true := by native_decide
                  have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
                  have hb : (staticMn n.pc == .PHA || staticMn n.pc == .PHP) = true := by rcases hpp with h|h <;> simp [h]
                  simp only [hwf.2.1, hb, decide_true, Bool.and_self, ite_true] at hh
                  cases hm : staticMode n.pc <;> rw [hm] at hh <;> first | rfl | exact absurd hh (by decide)
                have hpush_op := s2_pha_php_push n hpp hmd
                let v := if staticMn n.pc == .PHA then n.a else n.p ||| Flag.U ||| Flag.B
                have hpush_m := stackMatches_push1 n.ram n.s v (ct ++ fs.flatMap Frame.bytes) hsz (by omega) hlen hsm
                rcases hsc'.2.2.2 with ⟨k', d', ct', fs', hwf', hsm', hlen', _, _, _⟩
                have hsucc : (NesMario.cpuTick.run n).2.pc ∈ directStaticSuccs n.pc := by
                  rw [heq, hpush_op.1]; dsimp [directStaticSuccs]
                  have hbf : branchFlag (staticMn n.pc) = none := by rcases hpp with h|h <;> simp [h, branchFlag]
                  rw [hbf, hmd]; rcases hpp with h|h <;> simp [h, modeLength]
                have hk_eq : k' = k := by
                  have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && (staticMn e.1 == .PHA || staticMn e.1 == .PHP) then (directStaticSuccs e.1).all (fun v => (shapeAt v).map (·.1) == some e.2.1 && !inJumpEngine v && (shapeAt v).map (·.2) == some (e.2.2 + 1)) else true) = true := by native_decide
                  have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
                  have hb : (staticMn n.pc == .PHA || staticMn n.pc == .PHP) = true := by rcases hpp with h|h <;> simp [h]
                  simp only [hwf.2.1, hb, decide_true, Bool.and_self, ite_true] at hh
                  have h2 := List.all_eq_true.mp hh _ hsucc
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
                  rw [hwf'.1] at h2; exact Option.some.inj (by simpa using h2.1.1)
                have hnje' : inJumpEngine (NesMario.cpuTick.run n).2.pc = false := by
                  have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && (staticMn e.1 == .PHA || staticMn e.1 == .PHP) then (directStaticSuccs e.1).all (fun v => !inJumpEngine v) else true) = true := by native_decide
                  have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
                  have hb : (staticMn n.pc == .PHA || staticMn n.pc == .PHP) = true := by rcases hpp with h|h <;> simp [h]
                  simp only [hwf.2.1, hb, decide_true, Bool.and_self, ite_true] at hh
                  simpa using List.all_eq_true.mp hh _ hsucc
                have hd_eq : d' = d + 1 := by
                  have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && (staticMn e.1 == .PHA || staticMn e.1 == .PHP) then (directStaticSuccs e.1).all (fun v => (shapeAt v).map (·.2) == some (e.2.2 + 1)) else true) = true := by native_decide
                  have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
                  have hb : (staticMn n.pc == .PHA || staticMn n.pc == .PHP) = true := by rcases hpp with h|h <;> simp [h]
                  simp only [hwf.2.1, hb, decide_true, Bool.and_self, ite_true] at hh
                  have h2 := List.all_eq_true.mp hh _ hsucc
                  rw [hwf'.1] at h2; exact Option.some.inj (by simpa using beq_iff_eq.mp h2)
                have htw_new : FramesTailWF k' d' (v :: ct) fs := by
                  have hb : (staticMn n.pc == .PHA || staticMn n.pc == .PHP) = true := by rcases hpp with h|h <;> simp [h]
                  have hd4 : d.toNat < 4 := by
                    have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && (staticMn e.1 == .PHA || staticMn e.1 == .PHP) then e.2.2 < 4 else true) = true := by native_decide
                    have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
                    simp only [hwf.2.1, hb, decide_true, Bool.and_self, ite_true, decide_eq_true_eq] at hh; exact hh
                  rw [hk_eq, hd_eq]
                  cases fs with
                  | nil =>
                    dsimp [FramesTailWF] at htw ⊢
                    have hd1 : (d + 1).toNat = d.toNat + 1 := by rw [UInt8.toNat_add]; change (d.toNat + 1) % 256 = _; omega
                    by_cases hk0 : (k == 0) = true
                    · simp only [hk0, ite_true] at htw ⊢
                      exact ⟨by rw [hd1, ← htw.1], UInt8.le_iff_toNat_le.mpr (by change (d + 1).toNat ≤ 4; rw [hd1]; omega)⟩
                    · simp only [Bool.eq_false_iff.mpr hk0, Bool.false_eq_true, ite_false] at htw ⊢
                  | cons f rs =>
                    have hd1 : (d + 1).toNat = d.toNat + 1 := by rw [UInt8.toNat_add]; change (d.toNat + 1) % 256 = _; omega
                    cases f with
                    | disp _ _ _ _ => exact htw
                    | call ret ck cd cts =>
                      dsimp [FramesTailWF] at htw ⊢
                      by_cases hk1 : (k == 1) = true
                      · simp only [hk1, ite_true] at htw ⊢
                        exact ⟨by rw [hd1, ← htw.1], UInt8.le_iff_toNat_le.mpr (by change (d + 1).toNat ≤ 4; rw [hd1]; omega), htw.2.2⟩
                      · simp only [Bool.eq_false_iff.mpr hk1, Bool.false_eq_true, ite_false] at htw ⊢
                    | nmi pr ret pk pd pts =>
                      dsimp [FramesTailWF] at htw ⊢
                      by_cases hk2 : (k == 2) = true
                      · simp only [hk2, ite_true] at htw ⊢
                        exact ⟨by rw [hd1, ← htw.1], UInt8.le_iff_toNat_le.mpr (by change (d + 1).toNat ≤ 4; rw [hd1]; omega), htw.2.2⟩
                      · simp only [Bool.eq_false_iff.mpr hk2, Bool.false_eq_true, ite_false] at htw ⊢
                refine ⟨k', d', v :: ct, fs, ⟨hwf'.1, hwf'.2.1, by rw [hnje', ite_eq_right Bool.false_ne_true]; exact htw_new⟩,
                  by rw [heq, hpush_op.2.2, hpush_op.2.1]; simpa [v] using hpush_m.1,
                  by rw [heq, hpush_op.2.1]; simpa [v] using hpush_m.2, hrets, ?_, ?_⟩
                · intro hm
                  obtain ⟨h1, hab, hsc_pc⟩ := h92 hm
                  have hc_pc : isInC92c8 n.pc = true := by
                    cases fs with
                    | nil => rcases hm with ⟨_,_,_,h0⟩; cases h0
                    | cons f rs => cases f with | disp _ _ _ _ => simp [FramesTailWF] at htw | call _ _ _ _ => exact hsc_pc | nmi _ _ _ _ _ => exact hsc_pc
                  have hcp := c92c8_props hwf.1 hwf.2.1 hc_pc
                  have hc_next := hcp.2.2.2.2.2.2.2.2.2.1 _ hsucc
                  have hnj : ¬ (staticMn n.pc = .JSR ∧ romWordAt (n.pc + 1) = 0x8E04) := by
                    rintro ⟨h,_⟩; rcases hpp with hp|hp <;> rw [hp] at h <;> cases h
                  rw [ite_eq_right hnj] at hc_next
                  exact ⟨by rw [hram_071f_if_c92 hc_pc]; exact h1, hab, by cases fs with | nil => exact hc_next | cons f rs => cases f with | disp _ _ _ _ => simp [FramesTailWF] at htw | call _ _ _ _ => exact hc_next | nmi _ _ _ _ _ => exact hc_next⟩
                · intro hm; exfalso
                  have hin := (hbd hm).1
                  rcases hpp with h|h
                  · exact (hmisc.2 hin).1 h
                  · exact (hmisc.2 hin).2.1 h
              · by_cases hpl : staticMn n.pc = .PLA ∨ staticMn n.pc = .PLP
                · have hmd : staticMode n.pc = .imp := by
                    have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && (staticMn e.1 == .PLA || staticMn e.1 == .PLP) then staticMode e.1 == .imp else true) = true := by native_decide
                    have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
                    have hb : (staticMn n.pc == .PLA || staticMn n.pc == .PLP) = true := by rcases hpl with h|h <;> simp [h]
                    simp only [hwf.2.1, hb, decide_true, Bool.and_self, ite_true] at hh
                    cases hm : staticMode n.pc <;> rw [hm] at hh <;> first | rfl | exact absurd hh (by decide)
                  have hpop_sr : (NesMario.cpuTick.run n).2.s = n.s + 1 ∧ (NesMario.cpuTick.run n).2.ram = n.ram ∧
                      (NesMario.cpuTick.run n).2.pc = n.pc + 1 := by
                    rcases hpl with h|h
                    · have := s2_pla_pop n h hmd; rw [heq]; exact ⟨this.2.1, this.2.2.2.2.2.1, this.1⟩
                    · have := s2_plp_pop n h hmd; rw [heq]; exact ⟨this.2.1, this.2.2, this.1⟩
                  have hsucc : (NesMario.cpuTick.run n).2.pc ∈ directStaticSuccs n.pc := by
                    rw [hpop_sr.2.2]; dsimp [directStaticSuccs]
                    have hbf : branchFlag (staticMn n.pc) = none := by rcases hpl with h|h <;> simp [h, branchFlag]
                    rw [hbf, hmd]; rcases hpl with h|h <;> simp [h, modeLength]
                  have hd3 : 3 ≤ d.toNat := by
                    have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && !inJumpEngine e.1 && (staticMn e.1 == .PLA || staticMn e.1 == .PLP) then 3 ≤ e.2.2 else true) = true := by native_decide
                    have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
                    have hb : (staticMn n.pc == .PLA || staticMn n.pc == .PLP) = true := by rcases hpl with h|h <;> simp [h]
                    simp only [hwf.2.1, Bool.eq_false_iff.mpr hje, hb, decide_true, Bool.not_false, Bool.and_self, ite_true, decide_eq_true_eq] at hh; exact hh
                  have hct_cons : ∃ b ct0, ct = b :: ct0 := by
                    cases ct with
                    | nil =>
                      exfalso
                      cases fs with
                      | nil =>
                        dsimp [FramesTailWF] at htw
                        by_cases hk0 : (k == 0) = true
                        · rw [hk0, ite_eq_left rfl] at htw; have := htw.1; change 0 + 2 = d.toNat at this; omega
                        · rw [Bool.eq_false_iff.mpr hk0, ite_eq_right Bool.false_ne_true] at htw; exact htw
                      | cons f rs =>
                        cases f with
                        | disp _ _ _ _ => exact htw
                        | call _ _ _ _ =>
                          dsimp [FramesTailWF] at htw
                          by_cases hk1 : (k == 1) = true
                          · rw [hk1, ite_eq_left rfl] at htw; have := htw.1; change 0 + 2 = d.toNat at this; omega
                          · rw [Bool.eq_false_iff.mpr hk1, ite_eq_right Bool.false_ne_true] at htw; exact htw
                        | nmi _ _ _ _ _ =>
                          dsimp [FramesTailWF] at htw
                          by_cases hk2 : (k == 2) = true
                          · rw [hk2, ite_eq_left rfl] at htw; have := htw.1; change 0 + 2 = d.toNat at this; omega
                          · rw [Bool.eq_false_iff.mpr hk2, ite_eq_right Bool.false_ne_true] at htw; exact htw
                    | cons b ct0 => exact ⟨b, ct0, rfl⟩
                  rcases hct_cons with ⟨b, ct0, rfl⟩
                  have hpop_m := stackMatches_pop1 (ram := n.ram) (s := n.s) (b := b) (bs := ct0 ++ fs.flatMap Frame.bytes)
                    (by simpa [List.cons_append] using hlen) (by simpa [List.cons_append] using hsm)
                  have hnext_sh : shapeAt (n.pc + 1) = some (k, d - 1) ∧ inJumpEngine (n.pc + 1) = false := by
                    have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && !inJumpEngine e.1 && (staticMn e.1 == .PLA || staticMn e.1 == .PLP) then shapeAt (e.1 + 1) == some (e.2.1, e.2.2 - 1) && !inJumpEngine (e.1 + 1) else true) = true := by native_decide
                    have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
                    have hb : (staticMn n.pc == .PLA || staticMn n.pc == .PLP) = true := by rcases hpl with h|h <;> simp [h]
                    simp only [hwf.2.1, Bool.eq_false_iff.mpr hje, hb, decide_true, Bool.not_false, Bool.and_self, ite_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hh; exact hh
                  have htw_new : FramesTailWF k (d - 1) ct0 fs := by
                    have hdlt := d.toNat_lt
                    have hd_sub : (d - 1).toNat = d.toNat - 1 := by rw [UInt8.toNat_sub]; change (255 + d.toNat) % 256 = _; omega
                    cases fs with
                    | nil =>
                      dsimp [FramesTailWF] at htw ⊢
                      by_cases hk0 : (k == 0) = true
                      · simp only [hk0, ite_true] at htw ⊢
                        have hdle := UInt8.le_iff_toNat_le.mp htw.2
                        exact ⟨by rw [hd_sub]; omega, UInt8.le_iff_toNat_le.mpr (by rw [hd_sub]; omega)⟩
                      · simp only [Bool.eq_false_iff.mpr hk0, Bool.false_eq_true, ite_false] at htw ⊢
                    | cons f rs =>
                      cases f with
                      | disp _ _ _ _ => exact htw
                      | call _ _ _ _ =>
                        dsimp [FramesTailWF] at htw ⊢
                        by_cases hk1 : (k == 1) = true
                        · simp only [hk1, ite_true] at htw ⊢
                          have hdle := UInt8.le_iff_toNat_le.mp htw.2.1
                          exact ⟨by rw [hd_sub]; omega, UInt8.le_iff_toNat_le.mpr (by rw [hd_sub]; omega), htw.2.2⟩
                        · simp only [Bool.eq_false_iff.mpr hk1, Bool.false_eq_true, ite_false] at htw ⊢
                      | nmi _ _ _ _ _ =>
                        dsimp [FramesTailWF] at htw ⊢
                        by_cases hk2 : (k == 2) = true
                        · simp only [hk2, ite_true] at htw ⊢
                          have hdle := UInt8.le_iff_toNat_le.mp htw.2.1
                          exact ⟨by rw [hd_sub]; omega, UInt8.le_iff_toNat_le.mpr (by rw [hd_sub]; omega), htw.2.2⟩
                        · simp only [Bool.eq_false_iff.mpr hk2, Bool.false_eq_true, ite_false] at htw ⊢
                  refine ⟨k, d - 1, ct0, fs, ⟨by rw [hpop_sr.2.2]; exact hnext_sh.1, hwf.2.1, by rw [hpop_sr.2.2, hnext_sh.2, ite_eq_right Bool.false_ne_true]; exact htw_new⟩,
                    by rw [hpop_sr.2.1, hpop_sr.1]; exact hpop_m.2.1,
                    by rw [hpop_sr.1]; exact hpop_m.2.2, hrets, ?_, ?_⟩
                  · intro hm
                    obtain ⟨h1, hab, hsc_pc⟩ := h92 hm
                    have hc_pc : isInC92c8 n.pc = true := by
                      cases fs with
                      | nil => rcases hm with ⟨_,_,_,h0⟩; cases h0
                      | cons f rs => cases f with | disp _ _ _ _ => simp [FramesTailWF] at htw | call _ _ _ _ => exact hsc_pc | nmi _ _ _ _ _ => exact hsc_pc
                    have hc_next := (c92c8_props hwf.1 hwf.2.1 hc_pc).2.2.2.2.2.2.2.2.2.1 _ hsucc
                    have hnj : ¬ (staticMn n.pc = .JSR ∧ romWordAt (n.pc + 1) = 0x8E04) := by
                      rintro ⟨h,_⟩; rcases hpl with hp|hp <;> rw [hp] at h <;> cases h
                    rw [ite_eq_right hnj] at hc_next
                    exact ⟨by rw [hram_071f_if_c92 hc_pc]; exact h1, hab, by cases fs with | nil => exact hc_next | cons f rs => cases f with | disp _ _ _ _ => simp [FramesTailWF] at htw | call _ _ _ _ => exact hc_next | nmi _ _ _ _ _ => exact hc_next⟩
                  · intro hm; exfalso
                    have hin := (hbd hm).1
                    rcases hpl with h|h
                    · exact (hmisc.2 hin).2.2.1 h
                    · exact (hmisc.2 hin).2.2.2 h
                · -- Non-stack, non-control op: `fs' = fs`, `ct' = ct`, `s' = s`!
                  have hn_ind : ¬(staticMn n.pc = .JMP ∧ staticMode n.pc = .ind) := by
                    intro ⟨hj, hi⟩; have := hcfg.2.1 hj hi; rw [this] at hje; exact absurd hje (by decide)
                  have hsucc := s2_non_call_pc_in n hg hr hnd hrts hrti hn_ind
                  have hoff : OfficialMn (staticMn n.pc) = true := by
                    have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho
                  have hns : staticMn n.pc ≠ .JSR ∧ staticMn n.pc ≠ .PHA ∧ staticMn n.pc ≠ .PHP ∧ staticMn n.pc ≠ .BRK :=
                    ⟨hjsr, fun h => hpp (Or.inl h), fun h => hpp (Or.inr h), hcfg.1⟩
                  have hss : (NesMario.cpuTick.run n).2.s = n.s := by
                    rw [heq]; exact (exec_s_eq_of_nomodS _ hoff
                      ⟨hjsr, hrts, hrti, hcfg.1, fun h => hpp (Or.inl h), fun h => hpp (Or.inr h),
                       fun h => hpl (Or.inl h), fun h => hpl (Or.inr h), htxs⟩ _).trans (s2_addr_fetch_regs n).2.2.2.2.2.1
                  have hsm' : StackMatches (NesMario.cpuTick.run n).2.ram (NesMario.cpuTick.run n).2.s (ct ++ fs.flatMap Frame.bytes) := by
                    rw [heq, (exec_s_eq_of_nomodS _ hoff
                      ⟨hjsr, hrts, hrti, hcfg.1, fun h => hpp (Or.inl h), fun h => hpp (Or.inr h),
                       fun h => hpl (Or.inl h), fun h => hpl (Or.inr h), htxs⟩ _).trans (s2_addr_fetch_regs n).2.2.2.2.2.1]
                    exact exec_preserves_ram_of_nolive n hg hr (ct ++ fs.flatMap Frame.bytes) hlen hsm hns
                  have hsame_kd : shapeAt (NesMario.cpuTick.run n).2.pc = some (k, d) ∧ inJumpEngine (NesMario.cpuTick.run n).2.pc = false := by
                    by_cases hok : (shapeAt (NesMario.cpuTick.run n).2.pc == some (k, d) && !inJumpEngine (NesMario.cpuTick.run n).2.pc) = true
                    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok; exact hok
                    · exfalso
                      have hfl : n.p &&& (flagsAt n.pc).1 = (flagsAt n.pc).2 &&& (flagsAt n.pc).1 := hsi.2.2.2.2.1
                      have hc : (shapeTable.toList.all fun e => if e.2.1 ≤ 2 && !inJumpEngine e.1 && staticMn e.1 != .JSR && staticMn e.1 != .RTS && staticMn e.1 != .RTI && staticMn e.1 != .PHA && staticMn e.1 != .PHP && staticMn e.1 != .PLA && staticMn e.1 != .PLP && staticMn e.1 != .TXS then (directStaticSuccs e.1).all (fun v => if !(shapeAt v == some (e.2.1, e.2.2) && !inJumpEngine v) then (e.1 == 0xBEB1 && v == 0xBEB3) || (e.1 == 0xD963 && v == 0xD965) || (e.1 == 0xF3AF && v == 0xF3B1) else true) else true) = true := by native_decide
                      have hh := List.all_eq_true.mp hc (n.pc, k, d) (shapeAt_mem_shapeTable hwf.1)
                      simp only [hwf.2.1, Bool.eq_false_iff.mpr hje, decide_true,
                        (bne_of_beq_iff mn_beq_JSR).mpr hjsr, (bne_of_beq_iff mn_beq_RTS).mpr hrts,
                        (bne_of_beq_iff mn_beq_RTI).mpr hrti, (bne_of_beq_iff mn_beq_PHA).mpr hns.2.1,
                        (bne_of_beq_iff mn_beq_PHP).mpr hns.2.2.1, (bne_of_beq_iff mn_beq_PLA).mpr (fun h => hpl (Or.inl h)),
                        (bne_of_beq_iff mn_beq_PLP).mpr (fun h => hpl (Or.inr h)), (bne_of_beq_iff mn_beq_TXS).mpr htxs,
                        Bool.not_false, Bool.and_self, ite_true] at hh
                      have h2 := List.all_eq_true.mp hh _ hsucc
                      rw [Bool.eq_false_iff.mpr hok] at h2
                      simp only [Bool.not_false, ite_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
                      rcases h2 with (⟨hp1, hv1⟩ | ⟨hp1, hv1⟩) | ⟨hp1, hv1⟩
                      · have hbr := s2_branch_succs n hsi .BCS (Flag.C, true) rfl (by rw [hp1]; native_decide) (by rw [hp1]; native_decide)
                        have hf1 : flagsAt n.pc = (0x01, 0x01) := by rw [hp1]; native_decide
                        rw [hf1] at hfl
                        have hc1 : n.p &&& Flag.C ≠ 0 := by rw [show Flag.C = 1 by rfl, hfl]; decide
                        have hf_eq := hbr.2.2.2.2.2.2.2; rw [← heq, hv1] at hf_eq
                        rw [show BranchCond .BCS n.p = true by dsimp [BranchCond]; exact bne_iff_ne.mpr hc1, ite_eq_left rfl, hp1] at hf_eq
                        exact absurd hf_eq (by decide)
                      · have hbr := s2_branch_succs n hsi .BNE (Flag.Z, false) rfl (by rw [hp1]; native_decide) (by rw [hp1]; native_decide)
                        have hf1 : flagsAt n.pc = (0x82, 0x00) := by rw [hp1]; native_decide
                        rw [hf1] at hfl
                        have hz0 : n.p &&& Flag.Z = 0 := by
                          apply UInt8.toNat.inj
                          have := congrArg (fun x => x.toNat &&& 2) hfl
                          simpa [Nat.and_assoc, Flag.Z] using this
                        have hf_eq := hbr.2.2.2.2.2.2.2; rw [← heq, hv1] at hf_eq
                        rw [show BranchCond .BNE n.p = true by dsimp [BranchCond]; simp [hz0], ite_eq_left rfl, hp1] at hf_eq
                        exact absurd hf_eq (by decide)
                      · have hbr := s2_branch_succs n hsi .BNE (Flag.Z, false) rfl (by rw [hp1]; native_decide) (by rw [hp1]; native_decide)
                        have hf1 : flagsAt n.pc = (0x82, 0x00) := by rw [hp1]; native_decide
                        rw [hf1] at hfl
                        have hz0 : n.p &&& Flag.Z = 0 := by
                          apply UInt8.toNat.inj
                          have := congrArg (fun x => x.toNat &&& 2) hfl
                          simpa [Nat.and_assoc, Flag.Z] using this
                        have hf_eq := hbr.2.2.2.2.2.2.2; rw [← heq, hv1] at hf_eq
                        rw [show BranchCond .BNE n.p = true by dsimp [BranchCond]; simp [hz0], ite_eq_left rfl, hp1] at hf_eq
                        exact absurd hf_eq (by decide)
                  refine ⟨k, d, ct, fs, ⟨hsame_kd.1, hwf.2.1, by rw [hsame_kd.2, ite_eq_right Bool.false_ne_true]; exact htw⟩,
                    hsm', by rw [hss]; exact hlen, hrets, ?_, ?_⟩
                  · intro hm
                    obtain ⟨h1, hab, hsc_pc⟩ := h92 hm
                    have hc_pc : isInC92c8 n.pc = true := by
                      cases fs with | nil => rcases hm with ⟨_,_,_,h0⟩; cases h0 | cons f rs => cases f with | disp _ _ _ _ => simp [FramesTailWF] at htw | call _ _ _ _ => exact hsc_pc | nmi _ _ _ _ _ => exact hsc_pc
                    have hc_next := (c92c8_props hwf.1 hwf.2.1 hc_pc).2.2.2.2.2.2.2.2.2.1 _ hsucc
                    simp only [show ¬ (staticMn n.pc = .JSR ∧ romWordAt (n.pc + 1) = 0x8E04) by rintro ⟨h,_⟩; exact hjsr h, ite_false] at hc_next
                    exact ⟨by rw [hram_071f_if_c92 hc_pc]; exact h1, hab, by cases fs with | nil => exact hc_next | cons f rs => cases f with | disp _ _ _ _ => simp [FramesTailWF] at htw | call _ _ _ _ => exact hc_next | nmi _ _ _ _ _ => exact hc_next⟩
                  · intro hm
                    have ⟨hin, htail⟩ := hbd hm
                    exact ⟨(bdf6_props hin).2.2.2.2.2.2.2 _ hsucc, htail⟩
  · -- NMI step: `cpuTick_nmi_no_call` guarantees NO `Frame.call` on the stack!
    have hinfo := cpuTick_nmi_no_call n hg hr hnd
    rcases hsc'.2.2.2 with ⟨k', d', ct', fs', hwf', hsm', hlen', hbf', _, _⟩
    exact ⟨k', d', ct', fs', hwf', hsm', hlen',
      fun r ck cd cts hm => False.elim (hinfo.2 r k' d' ct' fs' hwf' hsm' hbf' ⟨ck, cd, cts, hm⟩),
      fun hm => False.elim (hinfo.2 0x92BF k' d' ct' fs' hwf' hsm' hbf' hm),
      fun hm => False.elim (hinfo.2 0xBDB4 k' d' ct' fs' hwf' hsm' hbf' hm)⟩

/-! ## Section 6: Master `GlobalSafeInvV3` Step & Multi-Tick Preservation -/

private theorem interrupt_preserves_addr_outside_stack (s : Nes) (hsz : s.ram.size = 2048) (t : Nat)
    (ht_lt : t < 2048) (ht : t < 0x100 ∨ 0x200 ≤ t) : (interrupt.run s).2.ram.get! t = s.ram.get! t := by
  have hp : ∀ (v : UInt8) (x : Nes), x.ram.size = 2048 →
      ((push v).run x).2.ram.size = 2048 ∧ ((push v).run x).2.ram.get! t = x.ram.get! t := by
    intro v x hx
    have hlo := (ModeStep.u8_stack_arith x.s).2.2.2.2.2.2.2.1
    have hhi := (ModeStep.u8_stack_arith x.s).2.2.2.2.2.2.2.2
    have hlt := (ModeStep.u8_stack_arith x.s).2.2.1
    have hr : ((push v).run x).2.ram = x.ram.set! (stackAddr x.s &&& 0x7FF).toNat v := by
      change (rawWrite { x with s := x.s - 1 } (stackAddr x.s) v).ram = _
      rw [rawWrite_ram, ite_eq_left hlt]
    rw [hr]
    exact ⟨by rw [ByteArray.size_set!, hx],
           ModeStep.ram_get!_set!_ne x.ram hx _ t v (by omega) (by omega)⟩
  let f : ∀ {α}, M α → Prop := fun m => ∀ x : Nes, x.ram.size = 2048 →
    (m.run x).2.ram.size = 2048 ∧ (m.run x).2.ram.get! t = x.ram.get! t
  have hbind : ∀ {α β} {m1 : M α} {m2 : α → M β}, f m1 → (∀ a, f (m2 a)) → f (m1 >>= m2) := by
    intro α β m1 m2 h1 h2 x hx
    rw [StateT.run_bind]; have r1 := h1 x hx; have r2 := h2 (StateT.run m1 x).1 (StateT.run m1 x).2 r1.1
    exact ⟨r2.1, r2.2.trans r1.2⟩
  have hreq : ∀ {α} {m : M α}, (∀ x, (m.run x).2.ram = x.ram) → f m := fun h x hx => by
    rw [h x]; exact ⟨hx, rfl⟩
  have hpu : ∀ v, f (push v) := fun v x hx => hp v x hx
  have hinter : f interrupt := by
    dsimp [interrupt]
    refine hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun x => rd_run_ram x _) fun _ => ?_
    refine hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun x => rd_run_ram x _) fun _ => ?_
    refine hbind (hreq fun _ => rfl) fun _ => hbind (hpu _) fun _ => hbind (hpu _) fun _ => ?_
    refine hbind (hreq fun _ => rfl) fun _ => ?_
    split
    · refine hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun _ => rfl) fun _ => hbind (hpu _) fun _ => ?_
      exact hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun x => rd_run_ram x _) fun _ =>
        hbind (hreq fun x => rd_run_ram x _) fun _ => hreq fun _ => rfl
    · refine hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun _ => rfl) fun _ => hbind (hreq fun _ => rfl) fun _ => ?_
      refine hbind (hpu _) fun _ => hbind (hreq fun _ => rfl) fun _ => ?_
      exact hbind (hreq fun x => rd_run_ram x _) fun _ => hbind (hreq fun x => rd_run_ram x _) fun _ => hreq fun _ => rfl
  exact (hinter s hsz).2

private theorem interrupt_preserves_10F_of_sp_ge_13 (s : Nes) (hsz : s.ram.size = 2048)
    (hsp : 0x13 ≤ s.s.toNat) : (interrupt.run s).2.ram.get! 0x10F = s.ram.get! 0x10F := by
  have hp : ∀ (v : UInt8) (x : Nes), x.ram.size = 2048 → 0x11 ≤ x.s.toNat →
      ((push v).run x).2.ram.size = 2048 ∧ ((push v).run x).2.s.toNat = x.s.toNat - 1 ∧
      ((push v).run x).2.ram.get! 0x10F = x.ram.get! 0x10F := by
    intro v x hx hxs
    have hlt := (ModeStep.u8_stack_arith x.s).2.2.1
    have hidx : (stackAddr x.s &&& 0x7FF).toNat = 0x100 + x.s.toNat := by
      have : (0x100 ||| x.s.toUInt16).toNat = 0x100 + x.s.toNat := by
        have hd := u16_lo_hi_add x.s 1
        simpa [UInt16.or_comm, Nat.add_comm] using hd
      change (0x100 ||| x.s.toUInt16).toNat &&& 0x7FF = 0x100 + x.s.toNat
      rw [this]; have := x.s.toNat_lt
      have hlt2k : 0x100 + x.s.toNat < 2048 := by omega
      change (0x100 + x.s.toNat) &&& (2 ^ 11 - 1) = 0x100 + x.s.toNat
      rw [Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 11 : Nat) = 2048 by decide, Nat.mod_eq_of_lt hlt2k]
    have hr : ((push v).run x).2.ram = x.ram.set! (stackAddr x.s &&& 0x7FF).toNat v := by
      change (rawWrite { x with s := x.s - 1 } (stackAddr x.s) v).ram = _
      rw [rawWrite_ram, ite_eq_left hlt]
    have hs' : ((push v).run x).2.s.toNat = x.s.toNat - 1 := by
      have hps : ((push v).run x).2.s = x.s - 1 := rawWrite_s _ _ _
      have := x.s.toNat_lt
      rw [hps, UInt8.toNat_sub]; change (255 + x.s.toNat) % 256 = x.s.toNat - 1; omega
    exact ⟨by rw [hr, ByteArray.size_set!, hx], hs',
           by rw [hr]; exact ModeStep.ram_get!_set!_ne x.ram hx _ 0x10F v (by omega) (by omega)⟩
  let g : Nat → Nat → ∀ {α}, M α → Prop := fun k1 k2 {α} m => ∀ x : Nes, x.ram.size = 2048 → 0x10 + k1 ≤ x.s.toNat →
    (m.run x).2.ram.size = 2048 ∧ 0x10 + k2 ≤ (m.run x).2.s.toNat ∧ (m.run x).2.ram.get! 0x10F = x.ram.get! 0x10F
  have hbind : ∀ {k1 k2 k3 : Nat} {α β} {m1 : M α} {m2 : α → M β},
      g k1 k2 m1 → (∀ a, g k2 k3 (m2 a)) → g k1 k3 (m1 >>= m2) := by
    intro k1 k2 k3 α β m1 m2 h1 h2 x hx hxs
    rw [StateT.run_bind]; have r1 := h1 x hx hxs; have r2 := h2 (StateT.run m1 x).1 (StateT.run m1 x).2 r1.1 r1.2.1
    exact ⟨r2.1, r2.2.1, r2.2.2.trans r1.2.2⟩
  have hreq : ∀ {k : Nat} {α} {m : M α}, (∀ x, (m.run x).2.ram = x.ram ∧ (m.run x).2.s = x.s) → g k k m :=
    fun h x hx hxs => by rw [(h x).1, (h x).2]; exact ⟨hx, hxs, rfl⟩
  have hpu : ∀ {k : Nat} (v : UInt8), g (k + 1) k (push v) := fun {k} v x hx hxs => by
    have r := hp v x hx (by omega); exact ⟨r.1, by omega, r.2.2⟩
  have hmodp : ∀ (f : UInt8 → UInt8), g 0 0 (modP f) := fun f => hreq fun _ => ⟨rfl, rfl⟩
  have hrd0 : ∀ (a : UInt16), g 0 0 (rd a) := fun a => hreq fun x => ⟨rd_run_ram x a, busRead_s x a⟩
  have htail : ∀ (vec : UInt16), g 0 0 (do
      modP (· ||| Flag.I)
      let lo ← rd vec
      let hi ← rd (vec + 1)
      modify fun n => { n with pc := lo.toUInt16 ||| (hi.toUInt16 <<< 8) }) :=
    fun vec => hbind (hmodp _) fun _ => hbind (hrd0 _) fun _ => hbind (hrd0 _) fun _ => hreq fun _ => ⟨rfl, rfl⟩
  have hinter : g 3 0 interrupt := by
    dsimp [interrupt]
    refine hbind (hreq (k := 3) fun _ => ⟨rfl, rfl⟩) fun _ => hbind (hreq (k := 3) fun x => ⟨rd_run_ram x _, busRead_s x _⟩) fun _ => ?_
    refine hbind (hreq (k := 3) fun _ => ⟨rfl, rfl⟩) fun _ => hbind (hreq (k := 3) fun x => ⟨rd_run_ram x _, busRead_s x _⟩) fun _ => ?_
    refine hbind (hreq (k := 3) fun _ => ⟨rfl, rfl⟩) fun _ => hbind (hpu (k := 2) _) fun _ => hbind (hpu (k := 1) _) fun _ => ?_
    refine hbind (hreq (k := 1) fun _ => ⟨rfl, rfl⟩) fun _ => ?_
    split
    · exact hbind (hreq (k := 1) fun _ => ⟨rfl, rfl⟩) fun _ => hbind (hreq (k := 1) fun _ => ⟨rfl, rfl⟩) fun _ => hbind (hpu (k := 0) _) fun _ => htail _
    · exact hbind (hreq (k := 1) fun _ => ⟨rfl, rfl⟩) fun _ => hbind (hreq (k := 1) fun _ => ⟨rfl, rfl⟩) fun _ => hbind (hreq (k := 1) fun _ => ⟨rfl, rfl⟩) fun _ => hbind (hpu (k := 0) _) fun _ => htail _
  exact (hinter s hsz hsp).2.2

/-- **Direct single-tick preservation of `GlobalSafeInvV3` under `GlobalResidualV3`**
(zero `eightAgree`, zero `$92C8/$BDBD/$D2E5`, zero `$84FA/$8F80/$B8A2/DigitsMath`,
zero `{$92B7,$92BF,$DE70}`, zero `hnot68`, zero `h8f7a`, zero `hne3`). -/
theorem globalSafeInvV3_step_of_residualV3 (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n) :
    GlobalSafeInvV3 (NesMario.cpuTick.run n).2 := by
  have hsi := hg.base.1.1
  have hsz := hsi.2.1
  have hred := reducedStepSide_of_globalSafeInvV3 n hg hr
  have hsc' := stackClosureInv_cpuTick n hg.base.1 hred
  have hsp : 0xDC ≤ n.s.toNat := stackClosureInv_sp_ge_dc n hg.base.1
  have hpair : opTable[(fetch.run n).1.toNat]! = (staticMn n.pc, staticMode n.pc) := by
    rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1]; rfl
  -- `$071F ≤ 8`: handle `$92B7` (`LDY #$08`) and `$92BF` (`DEC $071F`) directly!
  have h71f' : ((NesMario.cpuTick.run n).2.ram.get! 0x71F).toNat ≤ 8 := by
    by_cases h92b7 : n.pc = 0x92B7
    · have hmn : staticMn n.pc = .STY := by rw [h92b7]; native_decide
      have hmd : staticMode n.pc = .abw := by rw [h92b7]; native_decide
      have hram2 := s2_store_abw_ram n hsi hmd (Or.inr (Or.inr hmn)) (by rw [h92b7]; native_decide)
      rw [hmn] at hram2; dsimp only at hram2
      have hy8 : n.y = 8 := hg.areaParserV3.2.1 h92b7
      have hs2_val : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.ram.get! 0x71F = 8 := by
        rw [hmn, hram2, hy8, h92b7, show (romWordAt (0x92B7 + 1) &&& 0x7FF).toNat = 0x71F by native_decide,
            ModeStep.ram_get!_set!_eq _ hsz 0x71F _ (by omega)]
      have hs2_sz : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.ram.size = 2048 := by
        rw [hmn, hram2, ByteArray.size_set!, hsz]
      rw [cpuTick_eq_split_v3 n hsi.2.2.1]; dsimp only; rw [hpair]
      split
      · rw [interrupt_preserves_addr_outside_stack _ hs2_sz 0x71F (by omega) (Or.inr (by omega)), hs2_val]; decide
      · rw [hs2_val]; decide
    · by_cases h92bf : n.pc = 0x92BF
      · have hmn : staticMn n.pc = .DEC := by rw [h92bf]; native_decide
        have hmd : staticMode n.pc = .abr := by rw [h92bf]; native_decide
        have hram2 := s2_dec_abr_ram n hsi hmd hmn (by rw [h92bf]; native_decide)
        have hpos : 1 ≤ (n.ram.get! 0x71F).toNat := hg.areaParserV3.2.2.2.2.2.2 h92bf
        have hle8 : (n.ram.get! 0x71F).toNat ≤ 8 := hg.base.2.1
        have hs2_val : (((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.ram.get! 0x71F).toNat ≤ 8 := by
          rw [hram2, h92bf, show (romWordAt (0x92BF + 1) &&& 0x7FF).toNat = 0x71F by native_decide,
              ModeStep.ram_get!_set!_eq _ hsz 0x71F _ (by omega), UInt8.toNat_sub]
          change (255 + (n.ram.get! 0x71F).toNat) % 256 ≤ 8; omega
        have hs2_sz : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.ram.size = 2048 := by
          rw [hram2, ByteArray.size_set!, hsz]
        rw [cpuTick_eq_split_v3 n hsi.2.2.1]; dsimp only; rw [hpair]
        split
        · rw [interrupt_preserves_addr_outside_stack _ hs2_sz 0x71F (by omega) (Or.inr (by omega))]; exact hs2_val
        · exact hs2_val
      · rw [stackClosure_preserves_071F_outside n hg.base.1 h92b7 h92bf hr.stepMemGuardsV3.1]
        exact hg.base.2.1
  -- `ModeStateInv`
  have hm' := cpuTick_preserves_modeStateInv_of_ranges n hsi
    hr.stepMemGuardsV3.2.1.1 hr.stepMemGuardsV3.2.1.2 hg.base.2.2.1
  -- `FlagpoleScoreInv` (`$010F < 5`): handle `$DE70` (`STX $010F`) directly!
  have hf' : FlagpoleScoreInv (NesMario.cpuTick.run n).2 := by
    by_cases hde70 : n.pc = 0xDE70
    · have hmn : staticMn n.pc = .STX := by rw [hde70]; native_decide
      have hmd : staticMode n.pc = .abw := by rw [hde70]; native_decide
      have hram2 := s2_store_abw_ram n hsi hmd (Or.inr (Or.inl hmn)) (by rw [hde70]; native_decide)
      rw [hmn] at hram2; dsimp only at hram2
      have hx4 : n.x.toNat ≤ 4 := hg.flagpoleWriterV3.2.2 hde70
      have hs2_val : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.ram.get! 0x10F = n.x := by
        rw [hmn, hram2, hde70, show (romWordAt (0xDE70 + 1) &&& 0x7FF).toNat = 0x10F by native_decide,
            ModeStep.ram_get!_set!_eq _ hsz 0x10F _ (by omega)]
      have hs2_sz : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.ram.size = 2048 := by
        rw [hmn, hram2, ByteArray.size_set!, hsz]
      have hs2_sp : 0x13 ≤ ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.s.toNat := by
        have hoff : OfficialMn (staticMn n.pc) = true := by
          have ho := stackInv_official n hsi; rw [fetch_eq_romByteAt n (stackInv_pc_rom n hsi) hsi.1] at ho; exact ho
        rw [(exec_s_eq_of_nomodS _ hoff (by rw [hmn]; decide) _).trans (s2_addr_fetch_regs n).2.2.2.2.2.1]; omega
      dsimp only [FlagpoleScoreInv]
      rw [cpuTick_eq_split_v3 n hsi.2.2.1]; dsimp only; rw [hpair]
      split
      · rw [interrupt_preserves_10F_of_sp_ge_13 _ hs2_sz hs2_sp, hs2_val]; omega
      · rw [hs2_val]; omega
    · exact cpuTick_preserves_flagpoleScoreInv_outside n hsi (by omega)
        (sp_ge_13_of_stackClosure n hg.base.1) hde70 hr.stepMemGuardsV3.2.2 hg.base.2.2.2.1
  -- `IyrRomPtrBootOrRom` and `$01/$07 ∉ {0x3F, 0x40}`
  have hptr' :
      let m := (NesMario.cpuTick.run n).2
      IyrRomPtrBootOrRom m ∧ m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40 ∧
      m.ram.get! 0x07 ≠ 0x3F ∧ m.ram.get! 0x07 ≠ 0x40 := by
    have hram_eq_single : ∀ (addrW : Nat) (val : UInt8),
        ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.ram = n.ram.set! addrW val →
        (addrW = 0x71F ∨ addrW = 0x10F) →
        let m := (NesMario.cpuTick.run n).2
        IyrRomPtrBootOrRom m ∧ m.ram.get! 0x01 ≠ 0x3F ∧ m.ram.get! 0x01 ≠ 0x40 ∧
        m.ram.get! 0x07 ≠ 0x3F ∧ m.ram.get! 0x07 ≠ 0x40 := by
      intro addrW val hram2 hdisj
      have hpres : ∀ t : Nat, t < 0x100 → (NesMario.cpuTick.run n).2.ram.get! t = n.ram.get! t := by
        intro t ht
        have hs2_sz : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.ram.size = 2048 := by
          rw [hram2, ByteArray.size_set!, hsz]
        have hs2_t : ((exec (staticMn n.pc)).run ((addr (staticMode n.pc)).run (fetch.run n).2).2).2.ram.get! t = n.ram.get! t := by
          rw [hram2]; exact ModeStep.ram_get!_set!_ne n.ram hsz addrW t val (by omega) (by omega)
        rw [cpuTick_eq_split_v3 n hsi.2.2.1]; dsimp only; rw [hpair]
        split
        · rw [interrupt_preserves_addr_outside_stack _ hs2_sz t (by omega) (Or.inl ht), hs2_t]
        · exact hs2_t
      exact ⟨⟨by rw [hpres 0xE8 (by omega)]; exact hg.base.2.2.2.2.1.1,
              by rw [hpres 0xEA (by omega)]; exact hg.base.2.2.2.2.1.2.1,
              by rw [hpres 0xF6 (by omega)]; exact hg.base.2.2.2.2.1.2.2⟩,
             by rw [hpres 1 (by omega)]; exact hg.base.2.2.2.2.2.1,
             by rw [hpres 1 (by omega)]; exact hg.base.2.2.2.2.2.2.1,
             by rw [hpres 7 (by omega)]; exact hg.base.2.2.2.2.2.2.2.1,
             by rw [hpres 7 (by omega)]; exact hg.base.2.2.2.2.2.2.2.2⟩
    by_cases h92b7 : n.pc = 0x92B7
    · have hmn : staticMn n.pc = .STY := by rw [h92b7]; native_decide
      have hmd : staticMode n.pc = .abw := by rw [h92b7]; native_decide
      have hram2 := s2_store_abw_ram n hsi hmd (Or.inr (Or.inr hmn)) (by rw [h92b7]; native_decide)
      rw [hmn] at hram2; dsimp only at hram2
      rw [show (romWordAt (n.pc + 1) &&& 0x7FF).toNat = 0x71F by rw [h92b7]; native_decide] at hram2
      exact hram_eq_single 0x71F n.y (by rw [hmn]; exact hram2) (Or.inl rfl)
    · by_cases h92bf : n.pc = 0x92BF
      · have hmn : staticMn n.pc = .DEC := by rw [h92bf]; native_decide
        have hmd : staticMode n.pc = .abr := by rw [h92bf]; native_decide
        have hram2 := s2_dec_abr_ram n hsi hmd hmn (by rw [h92bf]; native_decide)
        rw [show (romWordAt (n.pc + 1) &&& 0x7FF).toNat = 0x71F by rw [h92bf]; native_decide] at hram2
        exact hram_eq_single 0x71F _ hram2 (Or.inl rfl)
      · by_cases hde70 : n.pc = 0xDE70
        · have hmn : staticMn n.pc = .STX := by rw [hde70]; native_decide
          have hmd : staticMode n.pc = .abw := by rw [hde70]; native_decide
          have hram2 := s2_store_abw_ram n hsi hmd (Or.inr (Or.inl hmn)) (by rw [hde70]; native_decide)
          rw [hmn] at hram2; dsimp only at hram2
          rw [show (romWordAt (n.pc + 1) &&& 0x7FF).toNat = 0x10F by rw [hde70]; native_decide] at hram2
          exact hram_eq_single 0x10F n.x (by rw [hmn]; exact hram2) (Or.inr rfl)
        · by_cases hw0107 : n.pc ∈ w0001DirectSites ∨ n.pc ∈ w0007DirectSites
          · have h64 := cpuTick_preserves_01_07_at_all64_stackInv n hsi hw0107
              hr.stepPtrHiV2.1.1 ⟨hg.base.2.2.2.2.2.1, hg.base.2.2.2.2.2.2.1⟩
              ⟨hg.base.2.2.2.2.2.2.2.1, hg.base.2.2.2.2.2.2.2.2⟩
            exact ⟨⟨by rw [h64.2.2.2.2.1]; exact hg.base.2.2.2.2.1.1,
                    by rw [h64.2.2.2.2.2.1]; exact hg.base.2.2.2.2.1.2.1,
                    by rw [h64.2.2.2.2.2.2]; exact hg.base.2.2.2.2.1.2.2⟩,
                   h64.1, h64.2.1, h64.2.2.1, h64.2.2.2.1⟩
          · have hnot68 : n.pc ∉ wAllPtrHiDirectSites := by
              simp only [wAllPtrHiDirectSites, List.mem_append]
              rintro ((h1 | h7) | hi)
              · exact hw0107 (Or.inl h1)
              · exact hw0107 (Or.inr h7)
              · exact hr.stepPtrHiV2.1.2 hi
            have hst_ptr := globalSafeInv_step_of_residuals n hg.base
              { tenDispatch := tenDispatch_of_v3 n hg hr
                eightAgree := eightModeEntryAgree_of_v3 n hg.eightAgreeV3
                absXWeak := absXSafeWeak_of_v3 n hg hr
                iywWeak := hr.iywWeak
                iyrRomLoaded := hr.iyrRomLoaded
                rootNmi := hr.rootNmi
                step071F := ⟨h92b7, h92bf, hr.stepMemGuardsV3.1⟩
                stepModeState := hr.stepMemGuardsV3.2.1
                stepFlagpole := ⟨hde70, hr.stepMemGuardsV3.2.2,
                                 sp_ge_13_of_stackClosure n hg.base.1⟩
                stepPtrHi := ⟨hnot68, hr.stepPtrHiV2.2⟩ }
            exact ⟨hst_ptr.2.2.2.2.1, hst_ptr.2.2.2.2.2.1, hst_ptr.2.2.2.2.2.2.1,
                   hst_ptr.2.2.2.2.2.2.2.1, hst_ptr.2.2.2.2.2.2.2.2⟩
  exact ⟨⟨hsc', h71f', hm', hf', hptr'.1, hptr'.2.1, hptr'.2.2.1, hptr'.2.2.2.1, hptr'.2.2.2.2⟩,
    eightAgreeV3_step n hg hr, digitsMathV3_step n hg hr, localAbsXV3_step n hg hr,
    flagpoleWriterV3_step n hg hr, areaParserV3_step n hg hr, localDispatchV3_step n hg hr,
    stackMetaV3_step n hg hr⟩

/-- Inductive `k`-tick preservation of `GlobalSafeInvV3` from `smbBootState` under `GlobalResidualV3`. -/
theorem globalSafeInvV3_tickN_of_residualV3 (k : Nat)
    (hr : ∀ i < k, GlobalResidualV3 (Bounds.tickN i smbBootState)) :
    GlobalSafeInvV3 (Bounds.tickN k smbBootState) := by
  induction k with
  | zero => rw [tickN_zero]; exact globalSafeInvV3_boot
  | succ m ih =>
    have hprev := ih fun i hi => hr i (Nat.lt_succ_of_lt hi)
    have hlast := hr m (Nat.lt_succ_self m)
    have hstep := globalSafeInvV3_step_of_residualV3 (Bounds.tickN m smbBootState) hprev hlast
    have heq : Bounds.tickN (m + 1) smbBootState = (NesMario.cpuTick.run (Bounds.tickN m smbBootState)).2 := by
      have : ∀ (j : Nat) (s : Nes), Bounds.tickN (j + 1) s = (NesMario.cpuTick.run (Bounds.tickN j s)).2 := by
        intro j; induction j with
        | zero => intro s; rw [tickN_succ, tickN_zero, tickN_zero]
        | succ r ihr => intro s; rw [tickN_succ, ihr, ← tickN_succ]
      exact this m smbBootState
    rw [heq]; exact hstep

/-! ## Section 7: Unconditional Termination (`≤ 29,782` Ticks) & V2/V3 Capstone Bridges -/

private theorem stackMetaV3_pad1 (n : Nes) (pad : UInt8) (h : StackMetaInvV3 n) :
    StackMetaInvV3 { n with pad1 := pad } := by
  rcases h with ⟨k, d, ct, fs, hwf, hsm, hlen, hrets, h92, hbd⟩
  have hwf' : FramesWF { n with pad1 := pad } n.pc k d ct fs := by
    refine ⟨hwf.1, hwf.2.1, ?_⟩
    have ht := hwf.2.2
    by_cases hje : inJumpEngine n.pc = true
    · rw [ite_eq_left hje] at ht ⊢; rcases ht with ⟨h1, h2, s, l, i, r, rs, h3, h4, h5, h6, hjp⟩
      exact ⟨h1, h2, s, l, i, r, rs, h3, h4, h5, h6, hjp⟩
    · rw [ite_eq_right hje] at ht ⊢; exact ht
  exact ⟨k, d, ct, fs, hwf', hsm, hlen, hrets, h92, hbd⟩

private theorem stackMetaV3_clear_frameReady (n : Nes) (h : StackMetaInvV3 n) :
    StackMetaInvV3 { n with frameReady := false } := by
  rcases h with ⟨k, d, ct, fs, hwf, hsm, hlen, hrets, h92, hbd⟩
  have hwf' : FramesWF { n with frameReady := false } n.pc k d ct fs := by
    refine ⟨hwf.1, hwf.2.1, ?_⟩
    have ht := hwf.2.2
    by_cases hje : inJumpEngine n.pc = true
    · rw [ite_eq_left hje] at ht ⊢; rcases ht with ⟨h1, h2, s, l, i, r, rs, h3, h4, h5, h6, hjp⟩
      exact ⟨h1, h2, s, l, i, r, rs, h3, h4, h5, h6, hjp⟩
    · rw [ite_eq_right hje] at ht ⊢; exact ht
  exact ⟨k, d, ct, fs, hwf', hsm, hlen, hrets, h92, hbd⟩

theorem globalSafeInvV3_pad1 (n : Nes) (pad : UInt8) (h : GlobalSafeInvV3 n) :
    GlobalSafeInvV3 { n with pad1 := pad } :=
  ⟨globalSafeInv_pad1 n pad h.base, h.eightAgreeV3, h.digitsMathV3, h.localAbsXV3,
   h.flagpoleWriterV3, h.areaParserV3, h.localDispatchV3, stackMetaV3_pad1 n pad h.stackMetaV3⟩

theorem globalSafeInvV3_clear_frameReady (n : Nes) (h : GlobalSafeInvV3 n) :
    GlobalSafeInvV3 { n with frameReady := false } :=
  ⟨globalSafeInv_clear_frameReady n h.base, h.eightAgreeV3, h.digitsMathV3, h.localAbsXV3,
   h.flagpoleWriterV3, h.areaParserV3, h.localDispatchV3, stackMetaV3_clear_frameReady n h.stackMetaV3⟩

/-- Single-frame termination + shrunken `GlobalResidualV3` side condition (7 fields!). -/
def HaltsReadyV3 : Nat → Nes → Prop
  | 0, _ => False
  | k + 1, s => s.frameReady = true ∨ (GlobalResidualV3 s ∧ HaltsReadyV3 k (tickStep s))

/-- Pad-driven multi-frame `HaltsReadyV3` predicate along `NesMario.step`. -/
def TraceHaltsReadyV3 : List UInt8 → Nes → Prop
  | [], _ => True
  | pad :: rest, n =>
      HaltsReadyV3 200000 { n with pad1 := pad } ∧ TraceHaltsReadyV3 rest (NesMario.step pad n)

/-- Pure per-tick `GlobalResidualV3` predicate along a single frame (**zero fuel/termination bound**). -/
def FrameResidualsV3 (s : Nes) : Prop :=
  ∀ i : Nat, (∀ j ≤ i, (Bounds.tickN j s).frameReady = false) →
    GlobalResidualV3 (Bounds.tickN i s)

/-- Pad-driven multi-frame per-tick `GlobalResidualV3` predicate (**zero fuel/termination bound**). -/
def TraceResidualsV3 : List UInt8 → Nes → Prop
  | [], _ => True
  | pad :: rest, n =>
      FrameResidualsV3 { n with pad1 := pad } ∧ TraceResidualsV3 rest (NesMario.step pad n)

theorem haltsReadyV3_mono {k1 k2 : Nat} {s : Nes} (hle : k1 ≤ k2) (h : HaltsReadyV3 k1 s) :
    HaltsReadyV3 k2 s := by
  induction k1 generalizing k2 s with
  | zero => exact False.elim h
  | succ m ih =>
    cases k2 with
    | zero => omega
    | succ r =>
      rcases h with hfr | ⟨hres, hrest⟩
      · exact Or.inl hfr
      · exact Or.inr ⟨hres, ih (by omega) hrest⟩

private theorem tickN_succ_right_v3 (j : Nat) (s : Nes) :
    Bounds.tickN (j + 1) s = Bounds.tickN j (tickStep s) := by
  induction j generalizing s with
  | zero => rw [tickN_succ, tickN_zero, tickN_zero]; rfl
  | succ r ih => rw [tickN_succ]; exact ih (tickStep s)

private theorem frameResidualsV3_step {s : Nes} (hfr : s.frameReady = false)
    (h : FrameResidualsV3 s) : FrameResidualsV3 (tickStep s) := by
  intro i hi
  have hall : ∀ j ≤ i + 1, (Bounds.tickN j s).frameReady = false := by
    intro j hj
    cases j with
    | zero => rw [tickN_zero]; exact hfr
    | succ m => rw [tickN_succ_right_v3]; exact hi m (by omega)
  have hr := h (i + 1) hall
  rw [tickN_succ_right_v3] at hr; exact hr

private theorem haltsReadyV3_aux_of_dots :
    ∀ (d : Nat) (s : Nes),
      ppuDotsTo241_1 s.dy.toNat s.dx.toNat ≤ d →
      GlobalSafeInvV3 s →
      PpuCoordsValid s →
      FrameResidualsV3 s →
      HaltsReadyV3 (d / 3 + 2) s
  | d, s, hd, hg, hc, hres => by
    by_cases hfr : s.frameReady = true
    · exact Or.inl hfr
    · have hfr' : s.frameReady = false := Bool.eq_false_iff.mpr hfr
      have hr0 : GlobalResidualV3 s := by
        simpa [tickN_zero] using hres 0 (fun j hj => by
          have : j = 0 := by omega
          subst this; simpa [tickN_zero] using hfr')
      have hg' : GlobalSafeInvV3 (tickStep s) := globalSafeInvV3_step_of_residualV3 s hg hr0
      have hp := cpuTick_progress s hc hg.base.1.1.2.2.1
      have hres' : FrameResidualsV3 (tickStep s) := frameResidualsV3_step hfr' hres
      by_cases hfr1 : (tickStep s).frameReady = true
      · exact Or.inr ⟨hr0, Or.inl hfr1⟩
      · have hfr1' : (tickStep s).frameReady = false := Bool.eq_false_iff.mpr hfr1
        have hdec : ppuDotsTo241_1 (tickStep s).dy.toNat (tickStep s).dx.toNat + 3 ≤ d := by
          have h3 := hp.2.2 hfr1'
          change ppuDotsTo241_1 (tickStep s).dy.toNat (tickStep s).dx.toNat + 3 ≤
            ppuDotsTo241_1 s.dy.toNat s.dx.toNat at h3
          omega
        have hrec := haltsReadyV3_aux_of_dots (d - 3) (tickStep s) (by omega) hg' hp.1 hres'
        have hfuel : (d - 3) / 3 + 2 ≤ d / 3 + 1 := by omega
        exact Or.inr ⟨hr0, haltsReadyV3_mono hfuel hrec⟩
termination_by d => d

theorem haltsReadyV3_29782_of_residualV3 (s : Nes)
    (hg : GlobalSafeInvV3 s) (hc : PpuCoordsValid s) (hres : FrameResidualsV3 s) :
    HaltsReadyV3 maxCpuTicksPerFrame s :=
  haltsReadyV3_mono (ppuDots_div3_add2_le_max s.dy.toNat s.dx.toNat)
    (haltsReadyV3_aux_of_dots (ppuDotsTo241_1 s.dy.toNat s.dx.toNat) s (Nat.le_refl _) hg hc hres)

theorem haltsReadyV3_200000_of_residualV3 (s : Nes)
    (hg : GlobalSafeInvV3 s) (hc : PpuCoordsValid s) (hres : FrameResidualsV3 s) :
    HaltsReadyV3 200000 s :=
  haltsReadyV3_mono maxCpuTicksPerFrame_le_200000 (haltsReadyV3_29782_of_residualV3 s hg hc hres)

theorem stepAux_globalSafeInvV3_of_haltsReadyV3 (pad : UInt8) : ∀ (fuel : Nat) (s : Nes),
    GlobalSafeInvV3 s → HaltsReadyV3 fuel s →
    (stepAux pad fuel s).prg = s.prg ∧
    (stepAux pad fuel s).chr = s.chr ∧
    (stepAux pad fuel s).frozen = false ∧
    (stepAux pad fuel s).frameReady = false ∧
    GlobalSafeInvV3 (stepAux pad fuel s)
  | 0, _, _, h => False.elim h
  | k + 1, s, hg, h => by
    by_cases hfr : s.frameReady = true
    · rw [stepAux_succ_of_frameReady pad k s hfr]
      exact ⟨rfl, rfl, hg.base.1.1.2.2.1, rfl, globalSafeInvV3_clear_frameReady s hg⟩
    · have hfr' : s.frameReady = false := Bool.eq_false_iff.mpr hfr
      rcases h with h1 | ⟨hres, hrest⟩
      · exact absurd h1 hfr
      · have hg' : GlobalSafeInvV3 (tickStep s) := globalSafeInvV3_step_of_residualV3 s hg hres
        have hfz : (tickStep s).frozen = false := hg'.base.1.1.2.2.1
        rw [stepAux_succ_of_not_frameReady pad k s hfr']
        simp only [show (cpuTick.run s).2 = tickStep s from rfl, hfz, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hprg, hchr, hfz', hfr'', hg''⟩ :=
          stepAux_globalSafeInvV3_of_haltsReadyV3 pad k (tickStep s) hg' hrest
        exact ⟨hprg.trans (cpuTick_prg s), hchr.trans (cpuTick_chr s), hfz', hfr'', hg''⟩

theorem haltsReady_of_haltsReadyV3 : ∀ (fuel : Nat) (s : Nes),
    GlobalSafeInvV3 s → HaltsReadyV3 fuel s → HaltsReady fuel s
  | 0, _, _, h => False.elim h
  | k + 1, s, hg, h => by
    rcases h with h1 | ⟨hres, hrest⟩
    · exact Or.inl h1
    · exact Or.inr ⟨reducedStepSide_of_globalSafeInvV3 s hg hres,
        haltsReady_of_haltsReadyV3 k (tickStep s)
          (globalSafeInvV3_step_of_residualV3 s hg hres) hrest⟩

theorem haltsReady_of_residualV3 (s : Nes)
    (hg : GlobalSafeInvV3 s) (hc : PpuCoordsValid s) (hres : FrameResidualsV3 s) :
    HaltsReady 200000 s :=
  haltsReady_of_haltsReadyV3 200000 s hg (haltsReadyV3_200000_of_residualV3 s hg hc hres)

theorem traceHaltsReadyV3_of_residualV3_from :
    ∀ (pads : List UInt8) (n : Nes),
      GlobalSafeInvV3 n → PpuCoordsValid n → TraceResidualsV3 pads n → TraceHaltsReadyV3 pads n
  | [], _, _, _, _ => trivial
  | pad :: rest, n, hg, hc, ⟨hres, hrest⟩ => by
    have hhalt : HaltsReadyV3 200000 { n with pad1 := pad } :=
      haltsReadyV3_200000_of_residualV3 { n with pad1 := pad }
        (globalSafeInvV3_pad1 n pad hg) (ppuCoordsValid_pad1 n pad hc) hres
    have hg' : GlobalSafeInvV3 (NesMario.step pad n) :=
      (stepAux_globalSafeInvV3_of_haltsReadyV3 pad 200000 { n with pad1 := pad }
        (globalSafeInvV3_pad1 n pad hg) hhalt).2.2.2.2
    have hc' : PpuCoordsValid (NesMario.step pad n) := step_ppuCoordsValid pad n 200000 hc
    exact ⟨hhalt, traceHaltsReadyV3_of_residualV3_from rest (NesMario.step pad n) hg' hc' hrest⟩

theorem traceHaltsReadyV3_of_residualV3 (pads : List UInt8)
    (hres : TraceResidualsV3 pads smbBootState) :
    TraceHaltsReadyV3 pads smbBootState :=
  traceHaltsReadyV3_of_residualV3_from pads smbBootState
    globalSafeInvV3_boot smbBootState_ppuCoordsValid hres

private theorem runFrames_globalSafeInvV3_from :
    ∀ (pads : List UInt8) (n : Nes),
      frameBoundary smbRom n → GlobalSafeInvV3 n → PpuCoordsValid n → TraceResidualsV3 pads n →
      runAbs smbRom pads (abs n) = .ok (abs (Endgame.run NesMario.step n pads)) ∧
      frameBoundary smbRom (Endgame.run NesMario.step n pads) ∧
      GlobalSafeInvV3 (Endgame.run NesMario.step n pads)
  | [], n, hfb, hg, _, _ => ⟨rfl, hfb, hg⟩
  | pad :: rest, n, hfb, hg, hc, ⟨hres, hrest⟩ => by
    have hnext := next_correct_reachable smbRom pad n hfb
    have hgP := globalSafeInvV3_pad1 n pad hg
    have hcP := ppuCoordsValid_pad1 n pad hc
    have hhalt := haltsReadyV3_200000_of_residualV3 { n with pad1 := pad } hgP hcP hres
    have hfb' := (step_preserves_frameBoundary smbRom pad n 200000 hfb hg.base.1
      (haltsReady_of_haltsReadyV3 200000 { n with pad1 := pad } hgP hhalt)).1
    have hg' := (stepAux_globalSafeInvV3_of_haltsReadyV3 pad 200000 { n with pad1 := pad } hgP hhalt).2.2.2.2
    have hc' := step_ppuCoordsValid pad n 200000 hc
    have ih := runFrames_globalSafeInvV3_from rest (NesMario.step pad n) hfb' hg' hc' hrest
    refine ⟨?_, ih.2.1, ih.2.2⟩
    simp only [runAbs, hnext]; exact ih.1

/-- **End-to-end V3 capstone theorem**: from pure per-tick `TraceResidualsV3` (**7 fields**,
**zero** `eightAgree`, **zero** `$92C8/$BDBD/$D2E5`, **zero** `$84FA/$8F80/$B8A2/DigitsMath`,
**zero** `{$92B7,$92BF,$DE70}`, **zero** `hnot68`, **zero** `h8f7a`, **zero** `hne3`,
**zero** fuel or termination hypothesis!), the exact NES machine agrees frame-for-frame with
`GameState.next` and preserves `frameBoundary smbRom`, `StackClosureInv`, and `GlobalSafeInvV3`. -/
theorem smb_runFrames_globalSafeInvV3_of_residualV3 (pads : List UInt8)
    (hres : TraceResidualsV3 pads smbBootState) :
    runAbs smbRom pads (abs smbBootState) =
      .ok (abs (Endgame.run NesMario.step smbBootState pads)) ∧
    frameBoundary smbRom (Endgame.run NesMario.step smbBootState pads) ∧
    StackClosureInv (Endgame.run NesMario.step smbBootState pads) ∧
    GlobalSafeInvV3 (Endgame.run NesMario.step smbBootState pads) := by
  have h := runFrames_globalSafeInvV3_from pads smbBootState
    smb_boot_frameBoundary globalSafeInvV3_boot smbBootState_ppuCoordsValid hres
  exact ⟨h.1, h.2.1, h.2.2.base.1, h.2.2⟩

/-- Explicit bridge from `GlobalResidualV3` back to `GlobalResidualV2` (taking ONLY V2's
syntactic exclusions `hne3` and `h8f7a`; `eightAgree`, `tenDispatch`, `$84FA/$8F80/$B8A2`,
and `DigitsMathLoopSafe` core PCs are derived unconditionally from `GlobalSafeInvV3`). -/
theorem globalResidualV2_of_v3 (n : Nes) (hg : GlobalSafeInvV3 n) (hr : GlobalResidualV3 n)
    (hne3 : n.pc ≠ 0x92B7 ∧ n.pc ≠ 0x92BF ∧ n.pc ≠ 0xDE70)
    (h8f7a : n.pc = 0x8F7A → n.x.toNat ≤ 5) :
    GlobalResidualV2 n :=
  { tenDispatch := tenDispatch_of_v3 n hg hr
    eightAgree := eightModeEntryAgree_of_v3 n hg.eightAgreeV3
    absXWeakV2 :=
      ⟨fun h => hg.localAbsXV3.2.2.2.2.1 (Or.inr (Or.inr h)),
       fun h => hg.localAbsXV3.2.2.2.2.2.1 (Or.inl h),
       fun hmem => by
          by_cases h7a : n.pc = 0x8F7A
          · exact h8f7a h7a
          · exact hg.digitsMathV3.1 (by
              simp only [digitsMathLoopCorePcs, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
              rcases hmem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
              all_goals first | exact absurd h h7a | simp [h]),
       hg.localAbsXV3.2.2.2.2.2.2.2.2,
       hr.absXObjOfsOnly⟩
    iywWeak := hr.iywWeak
    iyrRomLoaded := hr.iyrRomLoaded
    rootNmi := hr.rootNmi
    stepMemGuards :=
      ⟨⟨hne3.1, hne3.2.1, hr.stepMemGuardsV3.1⟩,
       hr.stepMemGuardsV3.2.1,
       ⟨hne3.2.2, hr.stepMemGuardsV3.2.2⟩⟩
    stepPtrHiV2 := hr.stepPtrHiV2 }

/-- Per-frame V2-only syntactic exclusion predicate (tracks only `{$92B7,$92BF,$DE70}` and
the over-strong `$8F7A` bound needed to match the unchanged `HaltsReadyV2` type). -/
def FrameV2Syn (s : Nes) : Prop :=
  ∀ i : Nat, (∀ j ≤ i, (Bounds.tickN j s).frameReady = false) →
    let t := Bounds.tickN i s
    (t.pc ≠ 0x92B7 ∧ t.pc ≠ 0x92BF ∧ t.pc ≠ 0xDE70) ∧ (t.pc = 0x8F7A → t.x.toNat ≤ 5)

/-- Pad-driven multi-frame V2-only syntactic exclusion predicate along `NesMario.step`. -/
def TraceV2Syn : List UInt8 → Nes → Prop
  | [], _ => True
  | pad :: rest, n =>
      FrameV2Syn { n with pad1 := pad } ∧ TraceV2Syn rest (NesMario.step pad n)

/-- Unconditional single-frame V3 → `HaltsReadyV2 200000` bridge (zero fuel/termination bound;
only V2's syntactic `hne3` and `h8f7a` exclusions are needed to match the unchanged V2 type). -/
theorem haltsReadyV2_of_residualV3 (s : Nes)
    (hg : GlobalSafeInvV3 s) (hc : PpuCoordsValid s) (hres : FrameResidualsV3 s)
    (hV2syn : FrameV2Syn s) :
    HaltsReadyV2 200000 s := by
  have hv2 : FrameResidualsV2 s := by
    have hiter : ∀ k : Nat, (∀ j < k, (Bounds.tickN j s).frameReady = false) →
        GlobalSafeInvV3 (Bounds.tickN k s) := by
      intro k
      induction k with
      | zero => intro _; simpa [tickN_zero] using hg
      | succ m ih =>
        intro hall
        have hm := ih (fun j hj => hall j (by omega))
        have hrm := hres m (fun j hj => hall j (by omega))
        have hstep := globalSafeInvV3_step_of_residualV3 _ hm hrm
        have hsucc : Bounds.tickN (m + 1) s = tickStep (Bounds.tickN m s) := by
          have : ∀ (r : Nat) (x : Nes), Bounds.tickN (r + 1) x = tickStep (Bounds.tickN r x) := by
            intro r; induction r with
            | zero => intro x; rw [tickN_succ, tickN_zero, tickN_zero]; rfl
            | succ t iht => intro x; rw [tickN_succ, iht, ← tickN_succ]
          exact this m s
        rw [hsucc]; exact hstep
    intro i hi
    have hgi := hiter i (fun j hj => hi j (Nat.le_of_lt hj))
    have hri := hres i hi
    have hsi := hV2syn i hi
    exact globalResidualV2_of_v3 _ hgi hri hsi.1 hsi.2
  exact haltsReadyV2_200000_of_step_inv s hg.base hc hv2

/-- Unconditional multi-frame V3 → `TraceHaltsReadyV2` bridge (**zero fuel or termination bound**!). -/
theorem traceHaltsReadyV2_of_residualV3_from :
    ∀ (pads : List UInt8) (n : Nes),
      GlobalSafeInvV3 n → PpuCoordsValid n → TraceResidualsV3 pads n → TraceV2Syn pads n →
      TraceHaltsReadyV2 pads n
  | [], _, _, _, _, _ => trivial
  | pad :: rest, n, hg, hc, ⟨hres, hrest⟩, ⟨hV2syn, hV2rest⟩ => by
    have hgP := globalSafeInvV3_pad1 n pad hg
    have hcP := ppuCoordsValid_pad1 n pad hc
    have hhalt : HaltsReadyV2 200000 { n with pad1 := pad } :=
      haltsReadyV2_of_residualV3 { n with pad1 := pad } hgP hcP hres hV2syn
    have hhalt3 := haltsReadyV3_200000_of_residualV3 { n with pad1 := pad } hgP hcP hres
    have hg' := (stepAux_globalSafeInvV3_of_haltsReadyV3 pad 200000 { n with pad1 := pad } hgP hhalt3).2.2.2.2
    have hc' := step_ppuCoordsValid pad n 200000 hc
    exact ⟨hhalt, traceHaltsReadyV2_of_residualV3_from rest (NesMario.step pad n) hg' hc' hrest hV2rest⟩

/-- Unconditional multi-frame V3 → `TraceHaltsReadyV2 pads smbBootState` from cold boot. -/
theorem traceHaltsReadyV2_of_residualV3 (pads : List UInt8)
    (hres : TraceResidualsV3 pads smbBootState) (hV2syn : TraceV2Syn pads smbBootState) :
    TraceHaltsReadyV2 pads smbBootState :=
  traceHaltsReadyV2_of_residualV3_from pads smbBootState
    globalSafeInvV3_boot smbBootState_ppuCoordsValid hres hV2syn

end NesMario.Proofs

#print axioms NesMario.Proofs.checkedDispatchSites_v3_partition
#print axioms NesMario.Proofs.c92c8ClosureCert_true
#print axioms NesMario.Proofs.bdf6ClosureCert_true
#print axioms NesMario.Proofs.globalCfgV3Cert_true
#print axioms NesMario.Proofs.digitsMathCoreV3Cert_true
#print axioms NesMario.Proofs.framesWF_rest_unique
#print axioms NesMario.Proofs.globalSafeInvV3_boot
#print axioms NesMario.Proofs.tenDispatch_of_v3
#print axioms NesMario.Proofs.absXSafeWeak_of_v3
#print axioms NesMario.Proofs.reducedStepSide_of_globalSafeInvV3
#print axioms NesMario.Proofs.folded_target_pred
#print axioms NesMario.Proofs.globalSafeInvV3_step_of_residualV3
#print axioms NesMario.Proofs.globalSafeInvV3_tickN_of_residualV3
#print axioms NesMario.Proofs.haltsReadyV3_29782_of_residualV3
#print axioms NesMario.Proofs.haltsReadyV3_200000_of_residualV3
#print axioms NesMario.Proofs.traceHaltsReadyV3_of_residualV3
#print axioms NesMario.Proofs.haltsReady_of_residualV3
#print axioms NesMario.Proofs.smb_runFrames_globalSafeInvV3_of_residualV3
#print axioms NesMario.Proofs.haltsReadyV2_of_residualV3
#print axioms NesMario.Proofs.traceHaltsReadyV2_of_residualV3
