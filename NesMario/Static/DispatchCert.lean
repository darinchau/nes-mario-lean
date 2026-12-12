import NesMario.Proofs.EffectiveAddr
import NesMario.Bounds.RouteBlock

set_option Elab.async false

/-!
# Dispatch-Site Certificates (`DispatchCert`)

Kernel-checked static certificates (`native_decide`) and dynamic execution-bound theorems
under `Bounds.tickN` for all 10 `JumpEngine` dispatch sites audited in `tools/route/level_dispatch.py`:

* **Part A** (7 data-driven dispatch sites): table lengths in `dispatchSites`/`romByteAt`,
  39-pointer `AreaPointers` transitive closure (`36` world/area + `23` row-`$0E`),
  area row-`$0D` (`d6=1`) bounds (`≤ 11`), enemy ID bounds across all 34 enemy tables plus
  auxiliary ROM tables, `HandleGroupEnemies` / `AreaStyle` byte guards, CFG entry closures
  for `$C7A0` / `$C8E0` / `$C965`, ZP `$16` write census across reachable callees (`isLiteralZp16Write`
  on `[0xC99C, 0xD9B9, 0xE02D]` and `mayTouchZp16` on `[0xC99A, 0xC99C, 0xD9B9, 0xE007, 0xE02D]`),
  and intra-procedural `X = mem[$08]` restoration on all 9 immediate callees.
* **Part B** (3 local-guard dispatch sites: `$D2E5`, `$BDBD`, `$92C8`): reverse-CFG and
  `$071F` write census (`localGuards_rev_cfg_cert`) plus multi-tick execution-bound theorems
  (`guard_d2e5_exec`, `guard_bdbd_exec`, `guard_92c8_exec`) under `NesMario.cpuTick`.
-/

namespace NesMario.Static

open NesMario NesMario.Proofs NesMario.Bounds

/-! ## Part A: Kernel-Checked ROM & CFG Dispatch-Table Certificates -/

/-- The 7 data-driven `JumpEngine` dispatch sites `(pc, table_len)`. -/
def sevenDispatchSites : List (UInt16 × Nat) :=
  [(0x9664, 47), (0x9743, 3), (0xC27F, 55), (0xC7A8, 6), (0xC88F, 34), (0xC907, 21), (0xC987, 7)]

/-- All 10 `JumpEngine` sites checked here: 7 data-driven + 3 local-guard sites. -/
def checkedDispatchSites : List (UInt16 × Nat) :=
  sevenDispatchSites ++ [(0x92C8, 8), (0xBDBD, 9), (0xD2E5, 5)]

def checkSevenDispatchSites : Bool :=
  sevenDispatchSites.all fun (pc, len) =>
    siteLength pc == some len && romByteAt pc == 0x20 && romWordAt (pc + 1) == 0x8E04

def checkAllDispatchSites : Bool :=
  dispatchSites.size == 18 &&
  checkedDispatchSites.all fun (pc, len) =>
    siteLength pc == some len && romByteAt pc == 0x20 && romWordAt (pc + 1) == 0x8E04

private def ptrIdx (p : UInt8) (baseOff : UInt16) : Nat :=
  (romByteAt (baseOff + ((p &&& 0x60) >>> 5).toUInt16)).toNat + (p &&& 0x1F).toNat

private def areaTableAddr (i : Nat) : UInt16 :=
  (romByteAt (0x9D2C + i.toUInt16)).toUInt16 ||| ((romByteAt (0x9D4E + i.toUInt16)).toUInt16 <<< 8)

private def enemyTableAddr (i : Nat) : UInt16 :=
  (romByteAt (0x9CE4 + i.toUInt16)).toUInt16 ||| ((romByteAt (0x9D06 + i.toUInt16)).toUInt16 <<< 8)

private def insertUnique8 (xs : List UInt8) (x : UInt8) : List UInt8 :=
  if xs.contains x then xs else x :: xs

private def insertUnique16 (xs : List UInt16) (x : UInt16) : List UInt16 :=
  if xs.contains x then xs else x :: xs

private def scanEnemyRow0E (off : UInt16) (fuel : Nat) (acc : List UInt8) : Option (List UInt8) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let b := romByteAt off
    if b == 0xFF then some acc
    else if (b &&& 0x0F) == 0x0E then
      scanEnemyRow0E (off + 3) fuel (insertUnique8 acc (romByteAt (off + 1)))
    else
      scanEnemyRow0E (off + 2) fuel acc

private def closureStep (reach row0E : List UInt8) : Option (List UInt8 × List UInt8 × Bool) :=
  reach.foldlM (fun (r, r0e, ch) p => do
    let ai := ptrIdx p 0x9D28
    let ei := ptrIdx p 0x9CE0
    if !(ai < 34 && ei < 34) then none
    let found ← scanEnemyRow0E (enemyTableAddr ei) 512 []
    let (r', ch') := found.foldl (fun (acc, c) np =>
      if acc.contains np then (acc, c) else (np :: acc, true)) (r, ch)
    let r0e' := found.foldl insertUnique8 r0e
    some (r', r0e', ch')) (reach, row0E, false)

private def closureLoop (fuel : Nat) (reach row0E : List UInt8) : Option (List UInt8 × List UInt8) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match closureStep reach row0E with
    | none => none
    | some (r', r0e', false) => some (r', r0e')
    | some (r', r0e', true) => closureLoop fuel r' r0e'

def checkAreaPointersClosed : Bool :=
  let init := (List.range 36).foldl (fun acc i => insertUnique8 acc (romByteAt (0x9CBC + i.toUInt16))) []
  match closureLoop 32 init [] with
  | none => false
  | some (reach, r0e) =>
    reach.length == 39 && r0e.length == 23 &&
    reach.all fun p => ptrIdx p 0x9D28 < 34 && ptrIdx p 0x9CE0 < 34

private def scanAreaRow0D (off : UInt16) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    let b1 := romByteAt off
    if b1 == 0xFD then true
    else
      let b2 := romByteAt (off + 1)
      let ok := !(((b1 &&& 0x0F) == 0x0D) && ((b2 &&& 0x40) != 0)) || ((b2 &&& 0x3F).toNat ≤ 11)
      ok && scanAreaRow0D (off + 2) fuel

def checkAreaRow0D : Bool :=
  (List.range 34).all fun i => scanAreaRow0D (areaTableAddr i + 2) 512

private def validEnemyId (eid : UInt8) : Bool :=
  eid.toNat ≤ 0x35 || (0x37 ≤ eid.toNat && eid.toNat ≤ 0x3E)

private def scanEnemyIds (off : UInt16) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    let b := romByteAt off
    if b == 0xFF then true
    else
      let row := b &&& 0x0F
      if row == 0x0E then scanEnemyIds (off + 3) fuel
      else if row == 0x0F then scanEnemyIds (off + 2) fuel
      else
        let eid := romByteAt (off + 1) &&& 0x3F
        validEnemyId eid && scanEnemyIds (off + 2) fuel

def checkEnemyIdsAndAux : Bool :=
  (List.range 34).all (fun i => scanEnemyIds (enemyTableAddr i) 512) &&
  ((List.range 2).map fun i => romByteAt (0xC69A + i.toUInt16)) == [0x0A, 0x0B] &&
  ((List.range 8).map fun i => romByteAt (0xD736 + i.toUInt16)) == [0x06, 0x00, 0x02, 0x12, 0x11, 0x07, 0x05, 0x2D] &&
  ((List.range 3).map fun i => romByteAt (0x9728 + i.toUInt16)) == [0x14, 0x17, 0x18]

def checkGroupAndStyle : Bool :=
  ((List.range 23).map fun i => romByteAt (0xC71B + i.toUInt16)) ==
    [0xA0, 0x00, 0x38, 0xE9, 0x37, 0x48, 0xC9, 0x04, 0xB0, 0x0B, 0x48, 0xA0, 0x06,
     0xAD, 0x6A, 0x07, 0xF0, 0x02, 0xA0, 0x02, 0x68, 0x84, 0x01] &&
  ((List.range 4).map fun i => romByteAt (0xC75B + i.toUInt16)) == [0xA5, 0x01, 0x95, 0x16] &&
  romByteAt 0x9C9A == 0xC9 && romByteAt 0x9C9B == 0x03 &&
  romByteAt 0x9CA3 == 0x8D && romWordAt 0x9CA4 == 0x0733

def cfgSuccs (u : UInt16) : List UInt16 :=
  cfgEdges.toList.filterMap fun (a, b) => if a == u then some b else none

def cfgPreds (v : UInt16) : List UInt16 :=
  cfgEdges.toList.filterMap fun (a, b) => if b == v then some a else none

private def bfsCfg (starts : List UInt16) (fuel : Nat) : Option (List UInt16) :=
  let rec go (q vis : List UInt16) (f : Nat) : Option (List UInt16) :=
    match f with
    | 0 => none
    | f + 1 =>
      match q with
      | [] => some vis
      | u :: rest =>
        let nexts := (cfgSuccs u).filter fun v => !vis.contains v
        go (rest ++ nexts) (vis ++ nexts) f
  go starts starts fuel

def isLiteralZp16Write (pc : UInt16) : Bool :=
  writesMemMn (staticMn pc) &&
  (((staticMode pc == .zpw || staticMode pc == .zxw || staticMode pc == .zyw) &&
    romByteAt (pc + 1) == 0x16) || mayHitDirectTarget 0x0016 pc)

def mayTouchZp16 (pc : UInt16) : Bool :=
  if !writesMemMn (staticMn pc) then false
  else match staticMode pc with
  | .zpw => romByteAt (pc + 1) == 0x16
  | .zxw | .zyw => romByteAt (pc + 1) ≤ 0x16
  | .iyw | .ixw => true
  | _ => mayHitDirectTarget 0x0016 pc || mayHitIndexedTarget 0x0016 pc

private inductive XState | orig | x08 | plus1 | bad deriving BEq, DecidableEq

private def xMods : List UInt8 := [0xAA, 0xA2, 0xA6, 0xB6, 0xAE, 0xBE, 0xE8, 0xCA, 0xBA]

private def subRestoresX (entry : UInt16) (knownOk : List UInt16) : Bool :=
  let rec go (q vis : List (UInt16 × XState)) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match q with
      | [] => true
      | (u, xs) :: rest =>
        let op := romByteAt u
        if op == 0x60 then
          (xs == .x08 || xs == .orig) && go rest vis fuel
        else if op == 0x20 then
          let tgt := romWordAt (u + 1)
          let xs' := if tgt == 0xF1F6 then xs else if knownOk.contains tgt then .x08 else .bad
          let nxt := u + 3
          if (cfgSuccs u).contains nxt && !vis.contains (nxt, xs') then
            go (rest ++ [(nxt, xs')]) (vis ++ [(nxt, xs')]) fuel
          else go rest vis fuel
        else
          let xs' :=
            if op == 0xA6 && romByteAt (u + 1) == 0x08 then .x08
            else if op == 0xE8 && (xs == .orig || xs == .x08) then .plus1
            else if op == 0xCA && xs == .plus1 then .x08
            else if xMods.contains op then .bad
            else xs
          let newPairs := (cfgSuccs u).filterMap fun v =>
            if vis.contains (v, xs') then none else some (v, xs')
          go (rest ++ newPairs) (vis ++ newPairs) fuel
  go [(entry, .x08)] [(entry, .x08)] 2048

private def candidatesX08 : List UInt16 :=
  [0xF1AF, 0xF152, 0xE87D, 0xE243, 0xDFC1, 0xDA33, 0xD853, 0xE273, 0xDB45]

def checkX08Closure : Bool :=
  let r1 := bfsCfg [0xF1AF, 0xF152, 0xE87D, 0xE243, 0xDFC1, 0xDA33, 0xD853] 2048
  let r2 := bfsCfg [0xF1AF, 0xF152, 0xE273, 0xDB45] 2048
  match r1, r2 with
  | some rC8E0, some rC965 =>
    let allU := rC8E0.foldl insertUnique16 rC965
    let allSubs := allU.filterMap fun u => if romByteAt u == 0x20 then some (romWordAt (u + 1)) else none
    let subUniv := candidatesX08.foldl insertUnique16 allSubs
    let rec loop (ok : List UInt16) (fuel : Nat) : List UInt16 :=
      match fuel with
      | 0 => ok
      | fuel + 1 =>
        let newly := subUniv.filter fun s => !ok.contains s && subRestoresX s ok
        if newly.isEmpty then ok else loop (ok ++ newly) fuel
    let okSubs := loop [] 32
    romByteAt 0xF1F6 == 0x86 && romByteAt 0xF1F7 == 0x04 &&
    romByteAt 0xF221 == 0xA6 && romByteAt 0xF222 == 0x04 && romByteAt 0xF22A == 0x60 &&
    candidatesX08.all fun s => okSubs.contains s
  | _, _ => false

def checkEnemyX08AndCfg : Bool :=
  cfgPreds 0xC7A0 == [] && cfgPreds 0xC8E0 == [] && cfgPreds 0xC965 == [] &&
  cfgPreds 0xC905 == [0xC8FF] && cfgPreds 0xC982 == [0xC976] &&
  ((List.range 55).filter fun i => romWordAt (0xC27F + 3 + 2 * i.toUInt16) == 0xC7A0) == [18, 20, 21, 22, 23] &&
  ((List.range 34).filter fun i => romWordAt (0xC88F + 3 + 2 * i.toUInt16) == 0xC8E0) == [0] &&
  ((List.range 34).filter fun i => romWordAt (0xC88F + 3 + 2 * i.toUInt16) == 0xC965) == [16, 17, 18, 19, 20, 21, 22] &&
  ((List.range 11).map fun i => romByteAt (0xC7A0 + i.toUInt16)) ==
    [0xB5, 0x16, 0x8D, 0xCB, 0x06, 0x38, 0xE9, 0x12, 0x20, 0x04, 0x8E] &&
  ((List.range 13).map fun i => romByteAt (0xC8FD + i.toUInt16)) ==
    [0xD0, 0x03, 0x20, 0x05, 0xC9, 0x4C, 0x7A, 0xD6, 0xB5, 0x16, 0x20, 0x04, 0x8E] &&
  ((List.range 21).map fun i => romByteAt (0xC975 + i.toUInt16)) ==
    [0x03, 0x20, 0x82, 0xC9, 0x20, 0x52, 0xF1, 0x20, 0xC8, 0xE5, 0x4C, 0x7A, 0xD6, 0xB5, 0x16, 0x38,
     0xE9, 0x24, 0x20, 0x04, 0x8E] &&
  ((List.range 6).map fun i => romByteAt (0xC998 + i.toUInt16)) == [0xA9, 0x00, 0x95, 0x0F, 0x95, 0x16] &&
  ((List.range 4).map fun i => romByteAt (0xE005 + i.toUInt16)) == [0xA9, 0x00, 0x91, 0x06] &&
  ((List.range 4).map fun i => romByteAt (0xD9B7 + i.toUInt16)) == [0x29, 0x01, 0x95, 0x16] &&
  ((List.range 4).map fun i => romByteAt (0xE02B + i.toUInt16)) == [0x29, 0x01, 0x95, 0x16] &&
  match bfsCfg [0xF1AF, 0xF152, 0xE87D, 0xE243, 0xDFC1, 0xDA33, 0xD853] 2048,
        bfsCfg [0xF1AF, 0xF152, 0xE273, 0xDB45] 2048 with
  | some rC8E0, some rC965 =>
    let litC8E0 := rC8E0.filter isLiteralZp16Write
    let litC965 := rC965.filter isLiteralZp16Write
    let touchC8E0 := rC8E0.filter mayTouchZp16
    let touchC965 := rC965.filter mayTouchZp16
    litC8E0.length == 3 && [0xC99C, 0xD9B9, 0xE02D].all (fun pc => litC8E0.contains pc) &&
    litC965.isEmpty &&
    touchC8E0.length == 5 && [0xC99A, 0xC99C, 0xD9B9, 0xE007, 0xE02D].all (fun pc => touchC8E0.contains pc) &&
    touchC965.isEmpty &&
    rC8E0.all (fun u => (siteLength u).isNone) &&
    rC965.all (fun u => (siteLength u).isNone) &&
    checkX08Closure
  | _, _ => false

theorem sevenDispatchSites_lengths_cert : checkSevenDispatchSites = true := by native_decide
theorem allDispatchSites_lengths_cert : checkAllDispatchSites = true := by native_decide
theorem areaPointers_closed_cert : checkAreaPointersClosed = true := by native_decide
theorem areaData_row0D_cert : checkAreaRow0D = true := by native_decide
theorem enemyData_ids_cert : checkEnemyIdsAndAux = true := by native_decide
theorem groupEnemies_and_areaStyle_rom_cert : checkGroupAndStyle = true := by native_decide
theorem enemyDispatch_cfg_and_x08_cert : checkEnemyX08AndCfg = true := by native_decide

/-! ## Part B: Local-Guard Reverse-CFG Certificates and Dynamic Execution Bounds -/

def checkLocalGuardsRevCfg : Bool :=
  cfgPreds 0xD2E5 == [0xD2E3] && cfgPreds 0xD2E3 == [0xD2E1] && cfgPreds 0xD2E1 == [0xD2DE] &&
  cfgPreds 0xD2DE == [0xD2DB] &&
  cfgPreds 0xBDBD == [0xBDB9, 0xBDBB] && cfgPreds 0xBDBB == [0xBDB9] && cfgPreds 0xBDB9 == [0xBDB7] &&
  cfgPreds 0xBDB7 == [0xBDB6] && cfgPreds 0xBDB6 == [0xBDB4] && cfgPreds 0xBDB4 == [0xBDB1] &&
  cfgPreds 0x92C8 == [0x92BC] && cfgPreds 0x92BC == [0x92BB] && cfgPreds 0x92BB == [0x92BA] &&
  cfgPreds 0x92BA == [0x92B3, 0x92B7] && cfgPreds 0x92B7 == [0x92B5] && cfgPreds 0x92B5 == [0x92B3] &&
  cfgPreds 0x92B3 == [0x92B0] && cfgPreds 0x92B0 == [0x86E9, 0xAF8F] &&
  ((List.range 10).map fun i => romByteAt (0xD2DE + i.toUInt16)) ==
    [0xAD, 0x46, 0x07, 0xC9, 0x05, 0xB0, 0x2C, 0x20, 0x04, 0x8E] &&
  ((List.range 15).map fun i => romByteAt (0xBDB1 + i.toUInt16)) ==
    [0x20, 0xF6, 0xBD, 0x90, 0x31, 0x98, 0xC9, 0x09, 0x90, 0x02, 0xE9, 0x05, 0x20, 0x04, 0x8E] &&
  ((List.range 12).map fun i => romByteAt (0xBDF6 + i.toUInt16)) ==
    [0xA0, 0x0D, 0xD9, 0xE8, 0xBD, 0xF0, 0x04, 0x88, 0x10, 0xF8, 0x18, 0x60] &&
  ((List.range 27).map fun i => romByteAt (0x92B0 + i.toUInt16)) ==
    [0xAC, 0x1F, 0x07, 0xD0, 0x05, 0xA0, 0x08, 0x8C, 0x1F, 0x07, 0x88, 0x98, 0x20, 0xC8, 0x92,
     0xCE, 0x1F, 0x07, 0xD0, 0x03, 0x20, 0x6A, 0x89, 0x60, 0x20, 0x04, 0x8E] &&
  (cfgNodes.toList.filter fun pc => writesMemMn (staticMn pc) && mayHitDirectTarget 0x071F pc) == [0x92B7, 0x92BF] &&
  (cfgNodes.toList.filter fun pc => writesMemMn (staticMn pc) && mayHitIndexedTarget 0x071F pc).all
    (fun pc => 0x06A1 ≤ romWordAt (pc + 1) && romWordAt (pc + 1) ≤ 0x06FC)

theorem localGuards_rev_cfg_cert : checkLocalGuardsRevCfg = true := by native_decide

private theorem rom_d2e1_cert :
    (romByteAt 0xD2E1 == 0xC9 && romByteAt 0xD2E2 == 0x05 &&
     romByteAt 0xD2E3 == 0xB0 && romByteAt 0xD2E4 == 0x2C) = true := by native_decide

private theorem rom_bdb6_cert :
    (romByteAt 0xBDB6 == 0x98 && romByteAt 0xBDB7 == 0xC9 && romByteAt 0xBDB8 == 0x09 &&
     romByteAt 0xBDB9 == 0x90 && romByteAt 0xBDBA == 0x02 &&
     romByteAt 0xBDBB == 0xE9 && romByteAt 0xBDBC == 0x05) = true := by native_decide

private theorem rom_92b0_cert :
    (romByteAt 0x92B0 == 0xAC && romWordAt 0x92B1 == 0x071F &&
     romByteAt 0x92B3 == 0xD0 && romByteAt 0x92B4 == 0x05 &&
     romByteAt 0x92B5 == 0xA0 && romByteAt 0x92B6 == 0x08 &&
     romByteAt 0x92B7 == 0x8C && romWordAt 0x92B8 == 0x071F &&
     romByteAt 0x92BA == 0x88 && romByteAt 0x92BB == 0x98 &&
     romByteAt 0x92BC == 0x20 && romWordAt 0x92BD == 0x92C8) = true := by native_decide

private theorem rom_d2e1_bytes :
    romByteAt 0xD2E1 = 0xC9 ∧ romByteAt 0xD2E2 = 0x05 ∧
    romByteAt 0xD2E3 = 0xB0 ∧ romByteAt 0xD2E4 = 0x2C := by
  have h := rom_d2e1_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨h1, h2, h3, h4⟩

private theorem rom_bdb6_bytes :
    romByteAt 0xBDB6 = 0x98 ∧ romByteAt 0xBDB7 = 0xC9 ∧ romByteAt 0xBDB8 = 0x09 ∧
    romByteAt 0xBDB9 = 0x90 ∧ romByteAt 0xBDBA = 0x02 ∧
    romByteAt 0xBDBB = 0xE9 ∧ romByteAt 0xBDBC = 0x05 := by
  have h := rom_bdb6_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private theorem rom_92b0_bytes :
    romByteAt 0x92B0 = 0xAC ∧ romWordAt 0x92B1 = 0x071F ∧
    romByteAt 0x92B3 = 0xD0 ∧ romByteAt 0x92B4 = 0x05 ∧
    romByteAt 0x92B5 = 0xA0 ∧ romByteAt 0x92B6 = 0x08 ∧
    romByteAt 0x92B7 = 0x8C ∧ romWordAt 0x92B8 = 0x071F ∧
    romByteAt 0x92BA = 0x88 ∧ romByteAt 0x92BB = 0x98 ∧
    romByteAt 0x92BC = 0x20 ∧ romWordAt 0x92BD = 0x92C8 := by
  have h := rom_92b0_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

private theorem ppu3pre_frozen (n : Nes) : (ppu3pre n).frozen = n.frozen := by
  rw [ppu3pre, Ppu_tick_frozen, Ppu_tick_frozen]

private theorem ppu3pre_dmaPending (n : Nes) : (ppu3pre n).dmaPending = n.dmaPending := by
  rw [ppu3pre, Ppu_tick_dmaPending, Ppu_tick_dmaPending]

private theorem rawRead_frozen_ne (n : Nes) (a : UInt16) (ha : a ≠ 0x4015) :
    (rawRead n a).fst.frozen = n.frozen := by
  dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_frozen]
    have h1 := readCpu_frozen_ne (ppu3pre (apuTick n)) a ha; rw [hrc] at h1
    simpa [ppu3pre_frozen, apuTick] using h1

private theorem rawRead_dmaPending (n : Nes) (a : UInt16) :
    (rawRead n a).fst.dmaPending = n.dmaPending := by
  dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_dmaPending]
    have h1 := readCpu_dmaPending (ppu3pre (apuTick n)) a; rw [hrc] at h1
    simpa [ppu3pre_dmaPending, apuTick] using h1

private theorem busRead_frozen_ne (n : Nes) (hd : n.dmaPending = false) (a : UInt16) (ha : a ≠ 0x4015) :
    (busRead n a).fst.frozen = n.frozen := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]
  exact rawRead_frozen_ne n a ha

private theorem busRead_dmaPending_pres (n : Nes) (hd : n.dmaPending = false) (a : UInt16) :
    (busRead n a).fst.dmaPending = false := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]
  rw [rawRead_dmaPending, hd]

private theorem rawWrite_frozen_ne (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4015) :
    (rawWrite n a v).frozen = n.frozen := by
  rw [rawWrite]; dsimp [poll]
  rw [Ppu_tick_frozen, writeCpu_frozen_ne _ a v ha, ppu3pre_frozen]; rfl

private theorem rawWrite_dmaPending_ne (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4014) :
    (rawWrite n a v).dmaPending = n.dmaPending := by
  rw [rawWrite]; dsimp [poll]
  rw [Ppu_tick_dmaPending, writeCpu_dmaPending_ne _ a v ha, ppu3pre_dmaPending]; rfl

/-- Local execution invariant preserving SMB ROM, non-frozen state, inactive DMA, and NMI quietness. -/
def LocalClean (n : Nes) : Prop :=
  n.prg = smbPrg ∧ n.frozen = false ∧ n.dmaPending = false ∧ NmiQuiet n

private theorem ne_4015_of_ge_8000 {a : UInt16} (ha : a ≥ 0x8000) : a ≠ 0x4015 := by
  intro h; subst h; contradiction

private theorem ne_4015_of_lt_2000 {a : UInt16} (ha : a < 0x2000) : a ≠ 0x4015 := by
  intro h; subst h; contradiction

private theorem ne_4014_of_lt_2000 {a : UInt16} (ha : a < 0x2000) : a ≠ 0x4014 := by
  intro h; subst h; contradiction

private theorem ram_get!_set!_ne (ram : ByteArray) (hsz : ram.size = 2048) (i j : Nat)
    (v : UInt8) (hj : j < 2048) (hne : i ≠ j) :
    (ram.set! i v).get! j = ram.get! j := by
  have hj_sz : j < ram.size := by rw [hsz]; exact hj
  have hj' : j < (ram.set! i v).size := by rw [ByteArray.size_set!]; exact hj_sz
  change (ram.set! i v).data[j]! = ram.data[j]!
  rw [getElem!_pos (ram.set! i v).data j hj', getElem!_pos ram.data j hj_sz]
  exact ByteArray.getElem_set!_ne ram i j v hne hj_sz

private theorem ram_get!_set!_eq (ram : ByteArray) (hsz : ram.size = 2048) (i : Nat)
    (v : UInt8) (hi : i < 2048) :
    (ram.set! i v).get! i = v := by
  have hi_sz : i < ram.size := by rw [hsz]; exact hi
  have hi' : i < (ram.set! i v).size := by rw [ByteArray.size_set!]; exact hi_sz
  have h : (ram.set! i v)[i]'hi' = v := by
    simpa using ByteArray.getElem_set! ram i i v hi_sz hi_sz
  change (ram.set! i v).data[i]! = v
  rw [getElem!_pos (ram.set! i v).data i hi']
  exact h

private theorem toNat_toUInt8 (y : UInt8) : y.toNat.toUInt8 = y := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp [Nat.toUInt8, UInt8.ofNat]

private theorem sbc5_cert :
    ((List.range 256).all fun i =>
      let u := i.toUInt8
      !(9 ≤ u.toNat && u.toNat ≤ 13) ||
        (u.toUInt16 + ((5 : UInt8) ^^^ 255).toUInt16 + 1).toUInt8.toNat < 9) = true := by native_decide

private theorem pred8_cert :
    ((List.range 256).all fun i =>
      let u := i.toUInt8
      !(u ≠ 0 && u.toNat ≤ 8) || (u - 1).toNat < 8) = true := by native_decide

private theorem stack_cert :
    ((List.range 256).all fun i =>
      let u := i.toUInt8
      (256 ||| u.toUInt16) < 0x2000 && (256 ||| u.toUInt16) ≠ 0x4014 &&
      (256 ||| u.toUInt16) ≠ 0x4015 && ((256 ||| u.toUInt16) &&& 2047).toNat ≠ 0x71F) = true := by native_decide

private theorem flagC_cert :
    ((List.range 256).all fun i =>
      let p := i.toUInt8
      ([false, true].all fun bz => [false, true].all fun bn =>
        ((setFlag (setFlag p Flag.Z bz) Flag.N bn &&& Flag.C != 0) == (p &&& Flag.C != 0)) &&
        ((setFlag p Flag.C bz &&& Flag.C != 0) == bz))) = true := by native_decide

private theorem sbc5_lt_9 (u : UInt8) (h1 : 9 ≤ u.toNat) (h2 : u.toNat ≤ 13) :
    (u.toUInt16 + ((5 : UInt8) ^^^ 255).toUInt16 + 1).toUInt8.toNat < 9 := by
  have h := List.all_eq_true.mp sbc5_cert u.toNat (List.mem_range.mpr u.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  cases h with
  | inl hc => cases hc with | inl hn => exact absurd h1 hn | inr hn => exact absurd h2 hn
  | inr ok => exact ok

private theorem pred_lt_8 (u : UInt8) (h1 : u ≠ 0) (h2 : u.toNat ≤ 8) : (u - 1).toNat < 8 := by
  have h := List.all_eq_true.mp pred8_cert u.toNat (List.mem_range.mpr u.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  cases h with
  | inl hc => cases hc with | inl hn => exact absurd h1 hn | inr hn => exact absurd h2 hn
  | inr ok => exact ok

private theorem stack_slot_props (u : UInt8) :
    (256 ||| u.toUInt16) < 0x2000 ∧ (256 ||| u.toUInt16) ≠ 0x4014 ∧
    (256 ||| u.toUInt16) ≠ 0x4015 ∧ ((256 ||| u.toUInt16) &&& 2047).toNat ≠ 0x71F := by
  have h := List.all_eq_true.mp stack_cert u.toNat (List.mem_range.mpr u.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem setNZ_C_pres (p v : UInt8) : (setNZ p v &&& Flag.C != 0) = (p &&& Flag.C != 0) := by
  have h := List.all_eq_true.mp flagC_cert p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  have hbz := List.all_eq_true.mp h (v == 0) (by cases (v == 0) <;> simp)
  have hbn := List.all_eq_true.mp hbz (v &&& 128 != 0) (by cases (v &&& 128 != 0) <;> simp)
  simp only [Bool.and_eq_true, beq_iff_eq] at hbn
  exact hbn.1

private theorem setFlag_C_test (p : UInt8) (b : Bool) : (setFlag p Flag.C b &&& Flag.C != 0) = b := by
  have h := List.all_eq_true.mp flagC_cert p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  rw [toNat_toUInt8] at h
  have hbz := List.all_eq_true.mp h b (by cases b <;> simp)
  have hbn := List.all_eq_true.mp hbz false (by simp)
  simp only [Bool.and_eq_true, beq_iff_eq] at hbn
  exact hbn.2

private theorem setTa_a (v : UInt16) (n : Nes) : (StateT.run (setTa v) n).snd.a = n.a := rfl
private theorem setTa_y (v : UInt16) (n : Nes) : (StateT.run (setTa v) n).snd.y = n.y := rfl
private theorem setTa_p (v : UInt16) (n : Nes) : (StateT.run (setTa v) n).snd.p = n.p := rfl
private theorem setTa_pc (v : UInt16) (n : Nes) : (StateT.run (setTa v) n).snd.pc = n.pc := rfl
private theorem setTa_ram (v : UInt16) (n : Nes) : (StateT.run (setTa v) n).snd.ram = n.ram := rfl
private theorem setTa_prg (v : UInt16) (n : Nes) : (StateT.run (setTa v) n).snd.prg = n.prg := rfl
private theorem setTa_frozen (v : UInt16) (n : Nes) : (StateT.run (setTa v) n).snd.frozen = n.frozen := rfl
private theorem setTa_dma (v : UInt16) (n : Nes) : (StateT.run (setTa v) n).snd.dmaPending = n.dmaPending := rfl

private theorem setRm_a (v : UInt8) (n : Nes) : (StateT.run (setRm v) n).snd.a = n.a := rfl
private theorem setRm_y (v : UInt8) (n : Nes) : (StateT.run (setRm v) n).snd.y = n.y := rfl
private theorem setRm_p (v : UInt8) (n : Nes) : (StateT.run (setRm v) n).snd.p = n.p := rfl
private theorem setRm_pc (v : UInt8) (n : Nes) : (StateT.run (setRm v) n).snd.pc = n.pc := rfl
private theorem setRm_ta (v : UInt8) (n : Nes) : (StateT.run (setRm v) n).snd.ta = n.ta := rfl
private theorem setRm_rm (v : UInt8) (n : Nes) : (StateT.run (setRm v) n).snd.rm = v := rfl
private theorem setRm_ram (v : UInt8) (n : Nes) : (StateT.run (setRm v) n).snd.ram = n.ram := rfl
private theorem setRm_prg (v : UInt8) (n : Nes) : (StateT.run (setRm v) n).snd.prg = n.prg := rfl
private theorem setRm_frozen (v : UInt8) (n : Nes) : (StateT.run (setRm v) n).snd.frozen = n.frozen := rfl
private theorem setRm_dma (v : UInt8) (n : Nes) : (StateT.run (setRm v) n).snd.dmaPending = n.dmaPending := rfl

private def withPcStep (n : Nes) : UInt16 × Nes := (n.pc, { n with pc := n.pc + 1 })
private theorem withPcStep_prg (n : Nes) : (withPcStep n).snd.prg = n.prg := rfl
private theorem withPcStep_frozen (n : Nes) : (withPcStep n).snd.frozen = n.frozen := rfl
private theorem withPcStep_dma (n : Nes) : (withPcStep n).snd.dmaPending = n.dmaPending := rfl

private theorem fetch_eq_withPc (n : Nes) :
    StateT.run fetch n = StateT.run (rd n.pc) (withPcStep n).snd := by
  dsimp only [fetch]; rw [StateT.run_bind, bindId, StateT.run_modifyGet]; rfl

private theorem fetch_clean (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hd : n.dmaPending = false) :
    (StateT.run fetch n).fst = Static.romByteAt n.pc ∧
      (StateT.run fetch n).snd.frozen = n.frozen ∧
      (StateT.run fetch n).snd.dmaPending = false := by
  have hne : n.pc ≠ 0x4015 := ne_4015_of_ge_8000 hpc
  have hnotlt : ¬ (n.pc < 0x8000) := UInt16.not_lt.mpr hpc
  rw [fetch_eq_withPc, rd_run]; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [busRead_rom _ _ hpc, withPcStep_prg]
    simp [Static.romByteAt, hnotlt, Static.cfgPrg_eq_smbPrg, hprg]
  · rw [busRead_frozen_ne _ (by rw [withPcStep_dma]; exact hd) n.pc hne, withPcStep_frozen]
  · rw [busRead_dmaPending_pres _ (by rw [withPcStep_dma]; exact hd) n.pc]

private theorem rdM_run_eq (a : UInt16) (n : Nes) :
    (StateT.run (rdM a) n).snd = (StateT.run (setRm (busRead n a).snd) (busRead n a).fst).snd := by
  rw [rdM, StateT.run_bind, bindId, rd_run]

private theorem rdM_clean (a : UInt16) (n : Nes) (ha : a ≠ 0x4015) (hd : n.dmaPending = false) :
    (StateT.run (rdM a) n).snd.a = n.a ∧ (StateT.run (rdM a) n).snd.y = n.y ∧
      (StateT.run (rdM a) n).snd.p = n.p ∧ (StateT.run (rdM a) n).snd.pc = n.pc ∧
      (StateT.run (rdM a) n).snd.ta = n.ta ∧ (StateT.run (rdM a) n).snd.ram = n.ram ∧
      (StateT.run (rdM a) n).snd.prg = n.prg ∧ (StateT.run (rdM a) n).snd.frozen = n.frozen ∧
      (StateT.run (rdM a) n).snd.dmaPending = false := by
  rw [rdM_run_eq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setRm_a, busRead_a]
  · rw [setRm_y, busRead_y]
  · rw [setRm_p, busRead_p]
  · rw [setRm_pc, busRead_pc]
  · rw [setRm_ta, busRead_ta]
  · rw [setRm_ram, busRead_ram]
  · rw [setRm_prg, busRead_prg]
  · rw [setRm_frozen, busRead_frozen_ne _ hd a ha]
  · rw [setRm_dma, busRead_dmaPending_pres _ hd a]

private theorem tickClean_of_nmiQuiet_safe (n : Nes) (hf : n.frozen = false) (hq : NmiQuiet n)
    (mn : Mn) (md : Mode) (hop : opTable[(StateT.run fetch n).fst.toNat]! = (mn, md))
    (hsafe : NmiWriteSafe (StateT.run (addr md) (StateT.run fetch n).snd).snd mn) :
    TickClean n := by
  refine ⟨hf, ?_⟩
  rcases hft : StateT.run fetch n with ⟨opc, s1⟩
  have hft1 : (StateT.run fetch n).fst = opc := by rw [hft]
  have hft2 : (StateT.run fetch n).snd = s1 := by rw [hft]
  have hop' : opTable[opc.toNat]! = (mn, md) := by rw [← hft1]; exact hop
  have hsafe' : NmiWriteSafe (StateT.run (addr md) s1).snd mn := by rw [← hft2]; exact hsafe
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hq (by rw [hft]; dsimp only; rw [hop']; exact hsafe')
  have hnd : (StateT.run cpuTick n).snd.nmiDelay = false := hq'.2.2.2
  rw [heq hf, hft] at hnd; dsimp only at hnd; rw [hop'] at hnd; dsimp only at hnd
  dsimp only; rw [hop', StateT.run_bind, bindId, hft]; dsimp only; rw [StateT.run_bind, bindId]
  exact hnd

private theorem op_pair_eq {a b : Mn} {c d : Mode}
    (ha : (a == b) = true) (hc : (c == d) = true) : (a, c) = (b, d) := by
  have h1 : a = b := by cases b <;> cases a <;> first | rfl | contradiction
  have h2 : c = d := by cases d <;> cases c <;> first | rfl | contradiction
  exact Prod.ext h1 h2

private def localOpSpecs : List (UInt8 × Mn × Mode) :=
  [(0xC9, .CMP, .imm), (0xB0, .BCS, .rel), (0x90, .BCC, .rel), (0xD0, .BNE, .rel),
   (0x98, .TYA, .imp), (0x88, .DEY, .imp), (0xE9, .SBC, .imm), (0xA0, .LDY, .imm),
   (0xAC, .LDY, .abr), (0x8C, .STY, .abw), (0x20, .JSR, .abw)]

private theorem opTable_local_cert :
    (localOpSpecs.all fun (opc, mn, md) =>
      opTable[opc.toNat]!.fst == mn && opTable[opc.toNat]!.snd == md) = true := by
  native_decide

private theorem opTable_of_mem {opc : UInt8} {mn : Mn} {md : Mode}
    (hm : (opc, mn, md) ∈ localOpSpecs) :
    opTable[opc.toNat]! = (mn, md) := by
  have h := List.all_eq_true.mp opTable_local_cert (opc, mn, md) hm
  simp only [Bool.and_eq_true] at h
  rcases hp : opTable[opc.toNat]! with ⟨x, y⟩
  rw [hp] at h
  exact op_pair_eq h.1 h.2

private theorem opTable_0xC9 : opTable[(0xC9 : UInt8).toNat]! = (.CMP, .imm) :=
  opTable_of_mem (by simp [localOpSpecs])
private theorem opTable_0xB0 : opTable[(0xB0 : UInt8).toNat]! = (.BCS, .rel) :=
  opTable_of_mem (by simp [localOpSpecs])
private theorem opTable_0x90 : opTable[(0x90 : UInt8).toNat]! = (.BCC, .rel) :=
  opTable_of_mem (by simp [localOpSpecs])
private theorem opTable_0xD0 : opTable[(0xD0 : UInt8).toNat]! = (.BNE, .rel) :=
  opTable_of_mem (by simp [localOpSpecs])
private theorem opTable_0x98 : opTable[(0x98 : UInt8).toNat]! = (.TYA, .imp) :=
  opTable_of_mem (by simp [localOpSpecs])
private theorem opTable_0x88 : opTable[(0x88 : UInt8).toNat]! = (.DEY, .imp) :=
  opTable_of_mem (by simp [localOpSpecs])
private theorem opTable_0xE9 : opTable[(0xE9 : UInt8).toNat]! = (.SBC, .imm) :=
  opTable_of_mem (by simp [localOpSpecs])
private theorem opTable_0xA0 : opTable[(0xA0 : UInt8).toNat]! = (.LDY, .imm) :=
  opTable_of_mem (by simp [localOpSpecs])
private theorem opTable_0xAC : opTable[(0xAC : UInt8).toNat]! = (.LDY, .abr) :=
  opTable_of_mem (by simp [localOpSpecs])
private theorem opTable_0x8C : opTable[(0x8C : UInt8).toNat]! = (.STY, .abw) :=
  opTable_of_mem (by simp [localOpSpecs])
private theorem opTable_0x20 : opTable[(0x20 : UInt8).toNat]! = (.JSR, .abw) :=
  opTable_of_mem (by simp [localOpSpecs])

private theorem cpuTick_nmiQuiet_step (n : Nes) (hf : n.frozen = false) (hq : NmiQuiet n)
    (mn : Mn) (md : Mode) (hop : opTable[(StateT.run fetch n).fst.toNat]! = (mn, md))
    (hsafe : NmiWriteSafe (StateT.run (addr md) (StateT.run fetch n).snd).snd mn) :
    NmiQuiet (StateT.run cpuTick n).snd ∧
      (StateT.run cpuTick n).snd =
        (StateT.run (exec mn) (StateT.run (addr md) (StateT.run fetch n).snd).snd).snd := by
  obtain ⟨opc, s1, hft⟩ : ∃ opc s1, StateT.run fetch n = (opc, s1) := ⟨_, _, rfl⟩
  have hft1 : (StateT.run fetch n).fst = opc := by rw [hft]
  have hft2 : (StateT.run fetch n).snd = s1 := by rw [hft]
  have hop' : opTable[opc.toNat]! = (mn, md) := by rw [← hft1]; exact hop
  have hsafe' : NmiWriteSafe (StateT.run (addr md) s1).snd mn := by rw [← hft2]; exact hsafe
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hq (by rw [hft]; dsimp only; rw [hop']; exact hsafe')
  have hstep := heq hf
  rw [hft] at hstep; dsimp only at hstep; rw [hop'] at hstep; dsimp only at hstep
  rw [← hft2] at hstep
  exact ⟨hq', hstep⟩

private theorem localClean_step_nonWrite (n : Nes) (hc : LocalClean n) (hpc : n.pc ≥ 0x8000)
    (mn : Mn) (md : Mode) (hop : opTable[(Static.romByteAt n.pc).toNat]! = (mn, md))
    (hnowr : writesMemMn mn = false) :
    TickClean n ∧
    (StateT.run cpuTick n).snd =
      (StateT.run (exec mn) (StateT.run (addr md) (StateT.run fetch n).snd).snd).snd ∧
    (StateT.run cpuTick n).snd.prg = smbPrg ∧
    NmiQuiet (StateT.run cpuTick n).snd := by
  rcases hc with ⟨hprg, hf, hd, hq⟩
  have hfc := fetch_clean n hprg hpc hd
  have hop_ft : opTable[(StateT.run fetch n).fst.toNat]! = (mn, md) := by rw [hfc.1]; exact hop
  have hsafe : NmiWriteSafe (StateT.run (addr md) (StateT.run fetch n).snd).snd mn := fun hw => by
    rw [hnowr] at hw; cases hw
  have htc : TickClean n := tickClean_of_nmiQuiet_safe n hf hq mn md hop_ft hsafe
  obtain ⟨hq', hstep⟩ := cpuTick_nmiQuiet_step n hf hq mn md hop_ft hsafe
  exact ⟨htc, hstep, by rw [cpuTick_prg, hprg], hq'⟩

private theorem mAbw_clean (n : Nes) (hprg : n.prg = smbPrg) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hd : n.dmaPending = false) :
    (StateT.run mAbw n).snd.pc = n.pc + 2 ∧ (StateT.run mAbw n).snd.a = n.a ∧
    (StateT.run mAbw n).snd.y = n.y ∧ (StateT.run mAbw n).snd.p = n.p ∧
    (StateT.run mAbw n).snd.ram = n.ram ∧ (StateT.run mAbw n).snd.prg = smbPrg ∧
    (StateT.run mAbw n).snd.frozen = n.frozen ∧ (StateT.run mAbw n).snd.dmaPending = false := by
  rw [mAbw, StateT.run_bind, bindId]
  rcases hft1 : StateT.run fetch n with ⟨lo, s1⟩
  have hft1_snd : (StateT.run fetch n).snd = s1 := by rw [hft1]
  have hfc1 := fetch_clean n hprg hpc0 hd
  have h1_pc : s1.pc = n.pc + 1 := by rw [← hft1_snd, fetch_run_pc]
  have h1_a : s1.a = n.a := by rw [← hft1_snd, fetch_run_a]
  have h1_y : s1.y = n.y := by rw [← hft1_snd, fetch_run_y]
  have h1_p : s1.p = n.p := by rw [← hft1_snd, fetch_run_p]
  have h1_ram : s1.ram = n.ram := by rw [← hft1_snd, fetch_run_ram]
  have h1_prg : s1.prg = smbPrg := by rw [← hft1_snd, fetch_run_prg]; exact hprg
  have h1_f : s1.frozen = n.frozen := by rw [← hft1_snd]; exact hfc1.2.1
  have h1_d : s1.dmaPending = false := by rw [← hft1_snd]; exact hfc1.2.2
  dsimp only; rw [StateT.run_bind, bindId]
  rcases hft2 : StateT.run fetch s1 with ⟨hi, s2⟩
  have hft2_snd : (StateT.run fetch s1).snd = s2 := by rw [hft2]
  have hfc2 := fetch_clean s1 h1_prg (by rw [h1_pc]; exact hpc1) h1_d
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setTa_pc, ← hft2_snd, fetch_run_pc, h1_pc, UInt16.add_assoc]; rfl
  · rw [setTa_a, ← hft2_snd, fetch_run_a, h1_a]
  · rw [setTa_y, ← hft2_snd, fetch_run_y, h1_y]
  · rw [setTa_p, ← hft2_snd, fetch_run_p, h1_p]
  · rw [setTa_ram, ← hft2_snd, fetch_run_ram, h1_ram]
  · rw [setTa_prg, ← hft2_snd, fetch_run_prg, h1_prg]
  · rw [setTa_frozen, ← hft2_snd, hfc2.2.1, h1_f]
  · rw [setTa_dma, ← hft2_snd, hfc2.2.2]

private theorem postFetch_addr_imp_clean (n : Nes) (hprg : n.prg = smbPrg) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hd : n.dmaPending = false) :
    (StateT.run (addr .imp) (StateT.run fetch n).snd).snd.a = n.a ∧
    (StateT.run (addr .imp) (StateT.run fetch n).snd).snd.y = n.y ∧
    (StateT.run (addr .imp) (StateT.run fetch n).snd).snd.p = n.p ∧
    (StateT.run (addr .imp) (StateT.run fetch n).snd).snd.pc = n.pc + 1 ∧
    (StateT.run (addr .imp) (StateT.run fetch n).snd).snd.ram = n.ram ∧
    (StateT.run (addr .imp) (StateT.run fetch n).snd).snd.prg = smbPrg ∧
    (StateT.run (addr .imp) (StateT.run fetch n).snd).snd.frozen = n.frozen ∧
    (StateT.run (addr .imp) (StateT.run fetch n).snd).snd.dmaPending = false := by
  have hfc1 := fetch_clean n hprg hpc0 hd
  have h1_pc : (StateT.run fetch n).snd.pc = n.pc + 1 := fetch_run_pc n
  have hne : (StateT.run fetch n).snd.pc ≠ 0x4015 := by rw [h1_pc]; exact ne_4015_of_ge_8000 hpc1
  rw [addr, StateT.run_bind, bindId, StateT.run_get, pureId]
  dsimp only
  have hrm := rdM_clean (StateT.run fetch n).snd.pc (StateT.run fetch n).snd hne hfc1.2.2
  refine ⟨hrm.1.trans (fetch_run_a n), hrm.2.1.trans (fetch_run_y n), hrm.2.2.1.trans (fetch_run_p n),
    hrm.2.2.2.1.trans h1_pc, hrm.2.2.2.2.2.1.trans (fetch_run_ram n),
    hrm.2.2.2.2.2.2.1.trans ((fetch_run_prg n).trans hprg),
    hrm.2.2.2.2.2.2.2.1.trans hfc1.2.1, hrm.2.2.2.2.2.2.2.2⟩

private theorem postFetch_addr_rel_clean (n : Nes) (hprg : n.prg = smbPrg) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hd : n.dmaPending = false) :
    (StateT.run (addr .rel) (StateT.run fetch n).snd).snd.a = n.a ∧
    (StateT.run (addr .rel) (StateT.run fetch n).snd).snd.y = n.y ∧
    (StateT.run (addr .rel) (StateT.run fetch n).snd).snd.p = n.p ∧
    (StateT.run (addr .rel) (StateT.run fetch n).snd).snd.pc = n.pc + 2 ∧
    (StateT.run (addr .rel) (StateT.run fetch n).snd).snd.ram = n.ram ∧
    (StateT.run (addr .rel) (StateT.run fetch n).snd).snd.prg = smbPrg ∧
    (StateT.run (addr .rel) (StateT.run fetch n).snd).snd.frozen = n.frozen ∧
    (StateT.run (addr .rel) (StateT.run fetch n).snd).snd.dmaPending = false := by
  have hfc1 := fetch_clean n hprg hpc0 hd
  have h1_pc : (StateT.run fetch n).snd.pc = n.pc + 1 := fetch_run_pc n
  have hfc2 := fetch_clean (StateT.run fetch n).snd ((fetch_run_prg n).trans hprg)
    (by rw [h1_pc]; exact hpc1) hfc1.2.2
  rw [addr, StateT.run_bind, bindId]
  rcases hft2 : StateT.run fetch (StateT.run fetch n).snd with ⟨o, s2'⟩
  have hs2' : (StateT.run fetch (StateT.run fetch n).snd).snd = s2' := by rw [hft2]
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setTa_a, ← hs2', fetch_run_a, fetch_run_a]
  · rw [setTa_y, ← hs2', fetch_run_y, fetch_run_y]
  · rw [setTa_p, ← hs2', fetch_run_p, fetch_run_p]
  · rw [setTa_pc, ← hs2', fetch_run_pc, h1_pc, UInt16.add_assoc]; rfl
  · rw [setTa_ram, ← hs2', fetch_run_ram, fetch_run_ram]
  · rw [setTa_prg, ← hs2', fetch_run_prg, fetch_run_prg, hprg]
  · rw [setTa_frozen, ← hs2', hfc2.2.1, hfc1.2.1]
  · rw [setTa_dma, ← hs2', hfc2.2.2]

private theorem postFetch_addr_imm_clean (n : Nes) (hprg : n.prg = smbPrg) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hd : n.dmaPending = false) :
    (StateT.run (addr .imm) (StateT.run fetch n).snd).snd.rm = Static.romByteAt (n.pc + 1) ∧
    (StateT.run (addr .imm) (StateT.run fetch n).snd).snd.a = n.a ∧
    (StateT.run (addr .imm) (StateT.run fetch n).snd).snd.y = n.y ∧
    (StateT.run (addr .imm) (StateT.run fetch n).snd).snd.p = n.p ∧
    (StateT.run (addr .imm) (StateT.run fetch n).snd).snd.pc = n.pc + 2 ∧
    (StateT.run (addr .imm) (StateT.run fetch n).snd).snd.ram = n.ram ∧
    (StateT.run (addr .imm) (StateT.run fetch n).snd).snd.prg = smbPrg ∧
    (StateT.run (addr .imm) (StateT.run fetch n).snd).snd.frozen = n.frozen ∧
    (StateT.run (addr .imm) (StateT.run fetch n).snd).snd.dmaPending = false := by
  have hfc1 := fetch_clean n hprg hpc0 hd
  have h1_pc : (StateT.run fetch n).snd.pc = n.pc + 1 := fetch_run_pc n
  have hfc2 := fetch_clean (StateT.run fetch n).snd ((fetch_run_prg n).trans hprg)
    (by rw [h1_pc]; exact hpc1) hfc1.2.2
  rw [addr, StateT.run_bind, bindId]
  rcases hft2 : StateT.run fetch (StateT.run fetch n).snd with ⟨imm, s2'⟩
  have hs2' : (StateT.run fetch (StateT.run fetch n).snd).snd = s2' := by rw [hft2]
  have hs2f : (StateT.run fetch (StateT.run fetch n).snd).fst = imm := by rw [hft2]
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setRm_rm, ← hs2f, hfc2.1, h1_pc]
  · rw [setRm_a, ← hs2', fetch_run_a, fetch_run_a]
  · rw [setRm_y, ← hs2', fetch_run_y, fetch_run_y]
  · rw [setRm_p, ← hs2', fetch_run_p, fetch_run_p]
  · rw [setRm_pc, ← hs2', fetch_run_pc, h1_pc, UInt16.add_assoc]; rfl
  · rw [setRm_ram, ← hs2', fetch_run_ram, fetch_run_ram]
  · rw [setRm_prg, ← hs2', fetch_run_prg, fetch_run_prg, hprg]
  · rw [setRm_frozen, ← hs2', hfc2.2.1, hfc1.2.1]
  · rw [setRm_dma, ← hs2', hfc2.2.2]

private theorem postFetch_addr_abw_clean (n : Nes) (hprg : n.prg = smbPrg) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hd : n.dmaPending = false) :
    (StateT.run (addr .abw) (StateT.run fetch n).snd).snd.ta = Static.romWordAt (n.pc + 1) ∧
    (StateT.run (addr .abw) (StateT.run fetch n).snd).snd.pc = n.pc + 3 ∧
    (StateT.run (addr .abw) (StateT.run fetch n).snd).snd.a = n.a ∧
    (StateT.run (addr .abw) (StateT.run fetch n).snd).snd.y = n.y ∧
    (StateT.run (addr .abw) (StateT.run fetch n).snd).snd.p = n.p ∧
    (StateT.run (addr .abw) (StateT.run fetch n).snd).snd.ram = n.ram ∧
    (StateT.run (addr .abw) (StateT.run fetch n).snd).snd.prg = smbPrg ∧
    (StateT.run (addr .abw) (StateT.run fetch n).snd).snd.frozen = n.frozen ∧
    (StateT.run (addr .abw) (StateT.run fetch n).snd).snd.dmaPending = false := by
  have hfc1 := fetch_clean n hprg hpc0 hd
  have h1_pc : (StateT.run fetch n).snd.pc = n.pc + 1 := fetch_run_pc n
  have h1_prg : (StateT.run fetch n).snd.prg = smbPrg := (fetch_run_prg n).trans hprg
  have hta := Proofs.postFetch_addr_abw_ta n hprg hpc0 hlt
  have hm := mAbw_clean (StateT.run fetch n).snd h1_prg (by rw [h1_pc]; exact hpc1)
    (by rw [h1_pc, UInt16.add_assoc]; exact hpc2) hfc1.2.2
  rw [addr]
  refine ⟨by rw [addr] at hta; exact hta, ?_, hm.2.1.trans (fetch_run_a n),
    hm.2.2.1.trans (fetch_run_y n), hm.2.2.2.1.trans (fetch_run_p n),
    hm.2.2.2.2.1.trans (fetch_run_ram n), hm.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.1.trans hfc1.2.1, hm.2.2.2.2.2.2.2⟩
  rw [hm.1, h1_pc, UInt16.add_assoc]; rfl

private theorem getTa_run (s : Nes) : StateT.run getTa s = (s.ta, s) := rfl

private theorem postFetch_addr_abr_clean (n : Nes) (hprg : n.prg = smbPrg) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hram : Static.romWordAt (n.pc + 1) < 0x2000) (hd : n.dmaPending = false) :
    (StateT.run (addr .abr) (StateT.run fetch n).snd).snd.rm =
      n.ram.get! (Static.romWordAt (n.pc + 1) &&& 2047).toNat ∧
    (StateT.run (addr .abr) (StateT.run fetch n).snd).snd.a = n.a ∧
    (StateT.run (addr .abr) (StateT.run fetch n).snd).snd.y = n.y ∧
    (StateT.run (addr .abr) (StateT.run fetch n).snd).snd.p = n.p ∧
    (StateT.run (addr .abr) (StateT.run fetch n).snd).snd.pc = n.pc + 3 ∧
    (StateT.run (addr .abr) (StateT.run fetch n).snd).snd.ram = n.ram ∧
    (StateT.run (addr .abr) (StateT.run fetch n).snd).snd.prg = smbPrg ∧
    (StateT.run (addr .abr) (StateT.run fetch n).snd).snd.frozen = n.frozen ∧
    (StateT.run (addr .abr) (StateT.run fetch n).snd).snd.dmaPending = false := by
  have hfc1 := fetch_clean n hprg hpc0 hd
  have h1_pc : (StateT.run fetch n).snd.pc = n.pc + 1 := fetch_run_pc n
  have h1_prg : (StateT.run fetch n).snd.prg = smbPrg := (fetch_run_prg n).trans hprg
  have hm := mAbw_clean (StateT.run fetch n).snd h1_prg (by rw [h1_pc]; exact hpc1)
    (by rw [h1_pc, UInt16.add_assoc]; exact hpc2) hfc1.2.2
  have hta_m : (StateT.run mAbw (StateT.run fetch n).snd).snd.ta = Static.romWordAt (n.pc + 1) :=
    (postFetch_addr_abw_clean n hprg hpc0 hpc1 hpc2 hlt hd).1
  have hm_pc : (StateT.run mAbw (StateT.run fetch n).snd).snd.pc = n.pc + 3 := by
    rw [hm.1, h1_pc, UInt16.add_assoc]; rfl
  have hrm_ram : (StateT.run (addr .abr) (StateT.run fetch n).snd).snd.rm =
      n.ram.get! (Static.romWordAt (n.pc + 1) &&& 2047).toNat := by
    have h := addr_abr_rm_ram (StateT.run fetch n).snd h1_prg (by rw [h1_pc]; exact hpc1)
      (by rw [h1_pc, UInt16.add_assoc]; exact hpc2) (by rw [h1_pc]; exact hram)
    rwa [h1_pc, fetch_run_ram] at h
  rw [addr, StateT.run_bind, bindId, StateT.run_bind, bindId, getTa_run] at hrm_ram ⊢
  dsimp only at hrm_ram ⊢
  have hne : (StateT.run mAbw (StateT.run fetch n).snd).snd.ta ≠ 0x4015 := by
    rw [hta_m]; exact ne_4015_of_lt_2000 hram
  have hrd := rdM_clean (StateT.run mAbw (StateT.run fetch n).snd).snd.ta
    (StateT.run mAbw (StateT.run fetch n).snd).snd hne hm.2.2.2.2.2.2.2
  refine ⟨hrm_ram, hrd.1.trans (hm.2.1.trans (fetch_run_a n)),
    hrd.2.1.trans (hm.2.2.1.trans (fetch_run_y n)),
    hrd.2.2.1.trans (hm.2.2.2.1.trans (fetch_run_p n)),
    hrd.2.2.2.1.trans hm_pc,
    hrd.2.2.2.2.2.1.trans (hm.2.2.2.2.1.trans (fetch_run_ram n)),
    hrd.2.2.2.2.2.2.1.trans hm.2.2.2.2.2.1,
    hrd.2.2.2.2.2.2.2.1.trans (hm.2.2.2.2.2.2.1.trans hfc1.2.1),
    hrd.2.2.2.2.2.2.2.2⟩

private theorem branch_pres (b : Bool) (n : Nes) (hpc : n.pc ≥ 0x8000) (hd : n.dmaPending = false) :
    let n' := (StateT.run (branch b) n).snd
    n'.a = n.a ∧ n'.y = n.y ∧ n'.p = n.p ∧ n'.s = n.s ∧ n'.ram = n.ram ∧
    n'.prg = n.prg ∧ n'.frozen = n.frozen ∧ n'.dmaPending = false := by
  have hne : n.pc ≠ 0x4015 := ne_4015_of_ge_8000 hpc
  by_cases hb : b = true
  · simp only [branch, hb, ↓reduceIte]
    rw [StateT.run_bind, bindId, StateT.run_get, pureId]
    rw [StateT.run_bind, bindId, rd_run]; dsimp only
    rw [StateT.run_bind, bindId]; rcases hta : StateT.run getTa _ with ⟨t, st⟩
    have hst : st = (busRead n n.pc).fst := by rw [getTa] at hta; cases hta; rfl
    dsimp only; split
    · rw [StateT.run_bind, bindId, rd_run]; dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [hst, busRead_a, busRead_y, busRead_p, busRead_s, busRead_ram, busRead_prg,
          busRead_frozen_ne, busRead_dmaPending_pres, hd, hne]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [hst, busRead_a, busRead_y, busRead_p, busRead_s, busRead_ram, busRead_prg,
          busRead_frozen_ne, busRead_dmaPending_pres, hd, hne]
  · have hbf : b = false := Bool.eq_false_iff.mpr hb
    subst hbf; simp [branch, StateT.run_pure, hd]

private def pushStep (n : Nes) : UInt8 × Nes := (n.s, { n with s := n.s - 1 })
private theorem pushStep_eq (v : UInt8) (n : Nes) :
    StateT.run (push v) n = StateT.run (wr (256 ||| (pushStep n).fst.toUInt16) v) (pushStep n).snd := by
  dsimp only [push]; rw [StateT.run_bind, bindId, StateT.run_modifyGet]; rfl

private theorem push_clean (v : UInt8) (n : Nes) (hd : n.dmaPending = false) (hsz : n.ram.size = 2048) :
    let n' := (StateT.run (push v) n).snd
    n'.a = n.a ∧ n'.y = n.y ∧ n'.p = n.p ∧ n'.pc = n.pc ∧ n'.ta = n.ta ∧
    n'.prg = n.prg ∧ n'.frozen = n.frozen ∧ n'.dmaPending = false ∧
    n'.ram.size = 2048 ∧ n'.ram.get! 0x71F = n.ram.get! 0x71F := by
  rw [pushStep_eq, wr_run]
  dsimp only
  obtain ⟨hlt, h4014, h4015, hne⟩ := stack_slot_props n.s
  have hsp : (pushStep n).fst = n.s := rfl
  rw [hsp]
  refine ⟨rawWrite_a _ _ _, rawWrite_y _ _ _, rawWrite_p _ _ _, rawWrite_pc _ _ _, rawWrite_ta _ _ _,
    rawWrite_prg _ _ _, rawWrite_frozen_ne _ _ _ h4015, ?_, ?_, ?_⟩
  · rw [rawWrite_dmaPending_ne _ _ _ h4014]; exact hd
  · simp only [rawWrite_ram, hlt, ↓reduceIte, ByteArray.size_set!]; exact hsz
  · simp only [rawWrite_ram, hlt, ↓reduceIte]
    exact ram_get!_set!_ne n.ram hsz _ 0x71F v (by decide) hne

private def setPcToTa : M Unit := modify fun n => { n with pc := n.ta }
private theorem setPcToTa_pc (n : Nes) : (StateT.run setPcToTa n).snd.pc = n.ta := rfl
private theorem setPcToTa_a (n : Nes) : (StateT.run setPcToTa n).snd.a = n.a := rfl
private theorem setPcToTa_y (n : Nes) : (StateT.run setPcToTa n).snd.y = n.y := rfl
private theorem setPcToTa_p (n : Nes) : (StateT.run setPcToTa n).snd.p = n.p := rfl
private theorem setPcToTa_ram (n : Nes) : (StateT.run setPcToTa n).snd.ram = n.ram := rfl
private theorem setPcToTa_prg (n : Nes) : (StateT.run setPcToTa n).snd.prg = n.prg := rfl
private theorem setPcToTa_frozen (n : Nes) : (StateT.run setPcToTa n).snd.frozen = n.frozen := rfl
private theorem setPcToTa_dma (n : Nes) : (StateT.run setPcToTa n).snd.dmaPending = n.dmaPending := rfl

private theorem exec_jsr_eq (n : Nes) :
    StateT.run (exec .JSR) n =
      StateT.run (do
        let _ ← rd n.pc
        push ((n.pc - 1) >>> 8).toUInt8
        push (n.pc - 1).toUInt8
        setPcToTa) n := by
  dsimp only [exec]
  rw [StateT.run_bind, bindId, StateT.run_get, pureId]
  rw [StateT.run_bind, bindId, StateT.run_get, pureId]
  rw [StateT.run_bind, bindId, StateT.run_bind, bindId, rd_run]
  dsimp only
  rw [StateT.run_bind, bindId, StateT.run_get, pureId, busRead_pc]
  rfl

private theorem exec_jsr_clean (s : Nes) (hpc : s.pc ≥ 0x8000) (hd : s.dmaPending = false)
    (hsz : s.ram.size = 2048) :
    let s' := (StateT.run (exec .JSR) s).snd
    s'.pc = s.ta ∧ s'.a = s.a ∧ s'.y = s.y ∧ s'.p = s.p ∧ s'.prg = s.prg ∧
    s'.frozen = s.frozen ∧ s'.dmaPending = false ∧
    s'.ram.size = 2048 ∧ s'.ram.get! 0x71F = s.ram.get! 0x71F := by
  have hne : s.pc ≠ 0x4015 := ne_4015_of_ge_8000 hpc
  rw [exec_jsr_eq]
  rw [StateT.run_bind, bindId, rd_run]
  dsimp only
  have h1_a : (busRead s s.pc).fst.a = s.a := busRead_a _ _
  have h1_y : (busRead s s.pc).fst.y = s.y := busRead_y _ _
  have h1_p : (busRead s s.pc).fst.p = s.p := busRead_p _ _
  have h1_ta : (busRead s s.pc).fst.ta = s.ta := busRead_ta _ _
  have h1_ram : (busRead s s.pc).fst.ram = s.ram := busRead_ram _ _
  have h1_prg : (busRead s s.pc).fst.prg = s.prg := busRead_prg _ _
  have h1_f : (busRead s s.pc).fst.frozen = s.frozen := busRead_frozen_ne s hd s.pc hne
  have h1_d : (busRead s s.pc).fst.dmaPending = false := busRead_dmaPending_pres s hd s.pc
  rw [StateT.run_bind, bindId]
  have hp1 := push_clean ((s.pc - 1) >>> 8).toUInt8 (busRead s s.pc).fst h1_d (by rw [h1_ram]; exact hsz)
  rw [StateT.run_bind, bindId]
  have hp2 := push_clean (s.pc - 1).toUInt8 _ hp1.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setPcToTa_pc, hp2.2.2.2.2.1, hp1.2.2.2.2.1, h1_ta]
  · rw [setPcToTa_a, hp2.1, hp1.1, h1_a]
  · rw [setPcToTa_y, hp2.2.1, hp1.2.1, h1_y]
  · rw [setPcToTa_p, hp2.2.2.1, hp1.2.2.1, h1_p]
  · rw [setPcToTa_prg, hp2.2.2.2.2.2.1, hp1.2.2.2.2.2.1, h1_prg]
  · rw [setPcToTa_frozen, hp2.2.2.2.2.2.2.1, hp1.2.2.2.2.2.2.1, h1_f]
  · rw [setPcToTa_dma, hp2.2.2.2.2.2.2.2.1]
  · rw [setPcToTa_ram, hp2.2.2.2.2.2.2.2.2.1]
  · rw [setPcToTa_ram, hp2.2.2.2.2.2.2.2.2.2, hp1.2.2.2.2.2.2.2.2.2, h1_ram]

private theorem exec_cmp_pres (s : Nes) :
    (StateT.run (exec .CMP) s).snd.frozen = s.frozen ∧
    (StateT.run (exec .CMP) s).snd.dmaPending = s.dmaPending := ⟨rfl, rfl⟩

private theorem exec_tya_spec (s : Nes) :
    (StateT.run (exec .TYA) s).snd.a = s.y ∧
    (StateT.run (exec .TYA) s).snd.y = s.y ∧
    (StateT.run (exec .TYA) s).snd.frozen = s.frozen ∧
    (StateT.run (exec .TYA) s).snd.dmaPending = s.dmaPending := ⟨rfl, rfl, rfl, rfl⟩

private theorem exec_dey_spec (s : Nes) :
    (StateT.run (exec .DEY) s).snd.a = s.a ∧
    (StateT.run (exec .DEY) s).snd.y = s.y - 1 ∧
    (StateT.run (exec .DEY) s).snd.frozen = s.frozen ∧
    (StateT.run (exec .DEY) s).snd.dmaPending = s.dmaPending := ⟨rfl, rfl, rfl, rfl⟩

private theorem exec_ldy_spec (s : Nes) :
    (StateT.run (exec .LDY) s).snd.a = s.a ∧
    (StateT.run (exec .LDY) s).snd.y = s.rm ∧
    (StateT.run (exec .LDY) s).snd.p = setNZ s.p s.rm ∧
    (StateT.run (exec .LDY) s).snd.frozen = s.frozen ∧
    (StateT.run (exec .LDY) s).snd.dmaPending = s.dmaPending := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem exec_sbc_spec (s : Nes) :
    (StateT.run (exec .SBC) s).snd.a =
      (s.a.toUInt16 + (s.rm ^^^ 255).toUInt16 + if (s.p &&& Flag.C != 0) = true then 1 else 0).toUInt8 ∧
    (StateT.run (exec .SBC) s).snd.y = s.y ∧
    (StateT.run (exec .SBC) s).snd.frozen = s.frozen ∧
    (StateT.run (exec .SBC) s).snd.dmaPending = s.dmaPending := ⟨rfl, rfl, rfl, rfl⟩

private theorem exec_sty_eq (s : Nes) :
    (StateT.run (exec .STY) s).snd = rawWrite s s.ta s.y := rfl

private theorem exec_branch_eq (mn : Mn) (hbr : mn = .BCS ∨ mn = .BCC ∨ mn = .BNE) (s : Nes) :
    StateT.run (exec mn) s = StateT.run (branch (BranchCond mn s.p)) s := by
  rcases hbr with rfl | rfl | rfl <;> rfl

private theorem step_cmp_imm (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hbyte : Static.romByteAt n.pc = 0xC9) :
    let n' := (StateT.run cpuTick n).snd
    n'.pc = n.pc + 2 ∧ n'.a = n.a ∧ n'.y = n.y ∧
    n'.p = setNZ (setFlag n.p Flag.C (decide (n.a ≥ Static.romByteAt (n.pc + 1))))
      (n.a - Static.romByteAt (n.pc + 1)) ∧
    n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(Static.romByteAt n.pc).toNat]! = (.CMP, .imm) := by
    rw [hbyte]; exact opTable_0xC9
  obtain ⟨htc, hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 .CMP .imm hop rfl
  have hcmp := cpuTick_cmp_imm n hc.1 hpc0 hpc1 htc hbyte
  rcases postFetch_addr_imm_clean n hc.1 hpc0 hpc1 hc.2.2.1 with ⟨_, _, _, _, _, _, _, h2f, h2d⟩
  have hpr := exec_cmp_pres (StateT.run (addr .imm) (StateT.run fetch n).snd).snd
  have hf' : (StateT.run cpuTick n).snd.frozen = false := by
    rw [hstep, hpr.1, h2f]; exact hc.2.1
  have hd' : (StateT.run cpuTick n).snd.dmaPending = false := by
    rw [hstep, hpr.2, h2d]
  exact ⟨hcmp.1, hcmp.2.2.2.1, hcmp.2.2.2.2.2.1, hcmp.2.2.2.2.2.2, hcmp.2.1, hprg', hf', hd', hq'⟩

private theorem step_branch (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000)
    (mn : Mn) (hbr : mn = .BCS ∨ mn = .BCC ∨ mn = .BNE)
    (hop : opTable[(Static.romByteAt n.pc).toNat]! = (mn, .rel)) :
    let n' := (StateT.run cpuTick n).snd
    n'.pc = (if BranchCond mn n.p = true then n.pc + 2 + Static.signExtend (Static.romByteAt (n.pc + 1))
             else n.pc + 2) ∧
    n'.a = n.a ∧ n'.y = n.y ∧ n'.p = n.p ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hbrm : BranchMn mn = true := by rcases hbr with rfl | rfl | rfl <;> rfl
  have hnowr : writesMemMn mn = false := by rcases hbr with rfl | rfl | rfl <;> rfl
  obtain ⟨htc, hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 mn .rel hop hnowr
  have hex := cpuTick_branch_exact n hc.1 hpc0 hpc1 htc mn hbrm hop
  rcases postFetch_addr_rel_clean n hc.1 hpc0 hpc1 hc.2.2.1 with
    ⟨h2a, h2y, h2p, h2pc, _, _, h2f, h2d⟩
  have hbp := branch_pres (BranchCond mn (StateT.run (addr .rel) (StateT.run fetch n).snd).snd.p)
    (StateT.run (addr .rel) (StateT.run fetch n).snd).snd
    (by rw [h2pc]; exact hpc2) h2d
  have hse := exec_branch_eq mn hbr (StateT.run (addr .rel) (StateT.run fetch n).snd).snd
  have ha' : (StateT.run cpuTick n).snd.a = n.a := by
    rw [hstep, congrArg Prod.snd hse, hbp.1, h2a]
  have hy' : (StateT.run cpuTick n).snd.y = n.y := by
    rw [hstep, congrArg Prod.snd hse, hbp.2.1, h2y]
  have hp' : (StateT.run cpuTick n).snd.p = n.p := by
    rw [hstep, congrArg Prod.snd hse, hbp.2.2.1, h2p]
  have hf' : (StateT.run cpuTick n).snd.frozen = false := by
    rw [hstep, congrArg Prod.snd hse, hbp.2.2.2.2.2.2.1, h2f]; exact hc.2.1
  have hd' : (StateT.run cpuTick n).snd.dmaPending = false := by
    rw [hstep, congrArg Prod.snd hse, hbp.2.2.2.2.2.2.2]
  exact ⟨hex.1, ha', hy', hp', hex.2.1, hprg', hf', hd', hq'⟩

private theorem step_tya (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hbyte : Static.romByteAt n.pc = 0x98) :
    let n' := (StateT.run cpuTick n).snd
    n'.pc = n.pc + 1 ∧ n'.a = n.y ∧ n'.y = n.y ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(Static.romByteAt n.pc).toNat]! = (.TYA, .imp) := by
    rw [hbyte]; exact opTable_0x98
  obtain ⟨htc, hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 .TYA .imp hop rfl
  have hlin := cpuTick_pure_linear n hc.1 hpc0 htc .TYA .imp rfl rfl hop
  rcases postFetch_addr_imp_clean n hc.1 hpc0 hpc1 hc.2.2.1 with ⟨_, h2y, _, _, _, _, h2f, h2d⟩
  have hex := exec_tya_spec (StateT.run (addr .imp) (StateT.run fetch n).snd).snd
  have hpc' : (StateT.run cpuTick n).snd.pc = n.pc + 1 := by simpa [modeLength] using hlin.1
  refine ⟨hpc', ?_, ?_, hlin.2.1, hprg', ?_, ?_, hq'⟩
  · rw [hstep, hex.1, h2y]
  · rw [hstep, hex.2.1, h2y]
  · rw [hstep, hex.2.2.1, h2f]; exact hc.2.1
  · rw [hstep, hex.2.2.2, h2d]

private theorem step_dey (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hbyte : Static.romByteAt n.pc = 0x88) :
    let n' := (StateT.run cpuTick n).snd
    n'.pc = n.pc + 1 ∧ n'.a = n.a ∧ n'.y = n.y - 1 ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(Static.romByteAt n.pc).toNat]! = (.DEY, .imp) := by
    rw [hbyte]; exact opTable_0x88
  obtain ⟨htc, hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 .DEY .imp hop rfl
  have hlin := cpuTick_pure_linear n hc.1 hpc0 htc .DEY .imp rfl rfl hop
  rcases postFetch_addr_imp_clean n hc.1 hpc0 hpc1 hc.2.2.1 with ⟨h2a, h2y, _, _, _, _, h2f, h2d⟩
  have hex := exec_dey_spec (StateT.run (addr .imp) (StateT.run fetch n).snd).snd
  have hpc' : (StateT.run cpuTick n).snd.pc = n.pc + 1 := by simpa [modeLength] using hlin.1
  refine ⟨hpc', ?_, ?_, hlin.2.1, hprg', ?_, ?_, hq'⟩
  · rw [hstep, hex.1, h2a]
  · rw [hstep, hex.2.1, h2y]
  · rw [hstep, hex.2.2.1, h2f]; exact hc.2.1
  · rw [hstep, hex.2.2.2, h2d]

private theorem step_sbc_imm (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hbyte : Static.romByteAt n.pc = 0xE9) :
    let n' := (StateT.run cpuTick n).snd
    n'.pc = n.pc + 2 ∧
    n'.a = (n.a.toUInt16 + (Static.romByteAt (n.pc + 1) ^^^ 255).toUInt16 +
      if (n.p &&& Flag.C != 0) = true then 1 else 0).toUInt8 ∧
    n'.y = n.y ∧ n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(Static.romByteAt n.pc).toNat]! = (.SBC, .imm) := by
    rw [hbyte]; exact opTable_0xE9
  obtain ⟨htc, hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 .SBC .imm hop rfl
  have hlin := cpuTick_pure_linear n hc.1 hpc0 htc .SBC .imm rfl rfl hop
  rcases postFetch_addr_imm_clean n hc.1 hpc0 hpc1 hc.2.2.1 with ⟨h2rm, h2a, h2y, h2p, _, _, _, h2f, h2d⟩
  have hex := exec_sbc_spec (StateT.run (addr .imm) (StateT.run fetch n).snd).snd
  have hpc' : (StateT.run cpuTick n).snd.pc = n.pc + 2 := by simpa [modeLength] using hlin.1
  refine ⟨hpc', ?_, ?_, hlin.2.1, hprg', ?_, ?_, hq'⟩
  · rw [hstep, hex.1, h2rm, h2a, h2p]
  · rw [hstep, hex.2.1, h2y]
  · rw [hstep, hex.2.2.1, h2f]; exact hc.2.1
  · rw [hstep, hex.2.2.2, h2d]

private theorem step_ldy_imm (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hbyte : Static.romByteAt n.pc = 0xA0) :
    let n' := (StateT.run cpuTick n).snd
    n'.pc = n.pc + 2 ∧ n'.a = n.a ∧ n'.y = Static.romByteAt (n.pc + 1) ∧
    n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(Static.romByteAt n.pc).toNat]! = (.LDY, .imm) := by
    rw [hbyte]; exact opTable_0xA0
  obtain ⟨htc, hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 .LDY .imm hop rfl
  have hlin := cpuTick_pure_linear n hc.1 hpc0 htc .LDY .imm rfl rfl hop
  rcases postFetch_addr_imm_clean n hc.1 hpc0 hpc1 hc.2.2.1 with ⟨h2rm, h2a, _, _, _, _, _, h2f, h2d⟩
  have hex := exec_ldy_spec (StateT.run (addr .imm) (StateT.run fetch n).snd).snd
  have hpc' : (StateT.run cpuTick n).snd.pc = n.pc + 2 := by simpa [modeLength] using hlin.1
  refine ⟨hpc', ?_, ?_, hlin.2.1, hprg', ?_, ?_, hq'⟩
  · rw [hstep, hex.1, h2a]
  · rw [hstep, hex.2.1, h2rm]
  · rw [hstep, hex.2.2.2.1, h2f]; exact hc.2.1
  · rw [hstep, hex.2.2.2.2, h2d]

private theorem step_ldy_abr_ram (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hbyte : Static.romByteAt n.pc = 0xAC) (hram : Static.romWordAt (n.pc + 1) < 0x2000) :
    let n' := (StateT.run cpuTick n).snd
    n'.pc = n.pc + 3 ∧ n'.a = n.a ∧
    n'.y = n.ram.get! (Static.romWordAt (n.pc + 1) &&& 2047).toNat ∧
    n'.p = setNZ n.p (n.ram.get! (Static.romWordAt (n.pc + 1) &&& 2047).toNat) ∧
    n'.ram = n.ram ∧ LocalClean n' := by
  have hop : opTable[(Static.romByteAt n.pc).toNat]! = (.LDY, .abr) := by
    rw [hbyte]; exact opTable_0xAC
  obtain ⟨htc, hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 .LDY .abr hop rfl
  have hlin := cpuTick_pure_linear n hc.1 hpc0 htc .LDY .abr rfl rfl hop
  rcases postFetch_addr_abr_clean n hc.1 hpc0 hpc1 hpc2 hlt hram hc.2.2.1 with
    ⟨h2rm, h2a, _, h2p, _, _, _, h2f, h2d⟩
  have hex := exec_ldy_spec (StateT.run (addr .abr) (StateT.run fetch n).snd).snd
  have hpc' : (StateT.run cpuTick n).snd.pc = n.pc + 3 := by simpa [modeLength] using hlin.1
  refine ⟨hpc', ?_, ?_, ?_, hlin.2.1, hprg', ?_, ?_, hq'⟩
  · rw [hstep, hex.1, h2a]
  · rw [hstep, hex.2.1, h2rm]
  · rw [hstep, hex.2.2.1, h2rm, h2p]
  · rw [hstep, hex.2.2.2.1, h2f]; exact hc.2.1
  · rw [hstep, hex.2.2.2.2, h2d]

private theorem step_sty_abw_ram (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hbyte : Static.romByteAt n.pc = 0x8C) (hram : Static.romWordAt (n.pc + 1) < 0x2000)
    (hctrl : isPpuCtrl (Static.romWordAt (n.pc + 1)) = false) :
    let n' := (StateT.run cpuTick n).snd
    n'.pc = n.pc + 3 ∧ n'.a = n.a ∧ n'.y = n.y ∧
    n'.ram = n.ram.set! (Static.romWordAt (n.pc + 1) &&& 2047).toNat n.y ∧
    LocalClean n' := by
  rcases hc with ⟨hprg, hf, hd, hq⟩
  have hfc := fetch_clean n hprg hpc0 hd
  have hop_ft : opTable[(StateT.run fetch n).fst.toNat]! = (.STY, .abw) := by
    rw [hfc.1, hbyte]; exact opTable_0x8C
  rcases postFetch_addr_abw_clean n hprg hpc0 hpc1 hpc2 hlt hd with
    ⟨h2ta, _, _, _, _, _, _, h2f, h2d⟩
  have hsafe : NmiWriteSafe (StateT.run (addr .abw) (StateT.run fetch n).snd).snd .STY := by
    intro _
    exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by rw [h2ta]; exact hctrl)⟩))
  have htc : TickClean n := tickClean_of_nmiQuiet_safe n hf hq .STY .abw hop_ft hsafe
  obtain ⟨hq', hstep⟩ := cpuTick_nmiQuiet_step n hf hq .STY .abw hop_ft hsafe
  have hsty := cpuTick_sty_abw_ram n hprg hpc0 hpc1 hpc2 htc hbyte hram
  have h4015 : (StateT.run (addr .abw) (StateT.run fetch n).snd).snd.ta ≠ 0x4015 := by
    rw [h2ta]; exact ne_4015_of_lt_2000 hram
  have h4014 : (StateT.run (addr .abw) (StateT.run fetch n).snd).snd.ta ≠ 0x4014 := by
    rw [h2ta]; exact ne_4014_of_lt_2000 hram
  have hf' : (StateT.run cpuTick n).snd.frozen = false := by
    rw [hstep, exec_sty_eq, rawWrite_frozen_ne _ _ _ h4015, h2f, hf]
  have hd' : (StateT.run cpuTick n).snd.dmaPending = false := by
    rw [hstep, exec_sty_eq, rawWrite_dmaPending_ne _ _ _ h4014, h2d]
  exact ⟨hsty.1, hsty.2.2.2.1, hsty.2.2.2.2.2, hsty.2.1, hsty.2.2.1.trans hprg, hf', hd', hq'⟩

private theorem step_jsr (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hpc3 : n.pc + 3 ≥ 0x8000)
    (hlt : n.pc.toNat + 3 < 65536) (hsz : n.ram.size = 2048) (hbyte : Static.romByteAt n.pc = 0x20) :
    let n' := (StateT.run cpuTick n).snd
    n'.pc = Static.romWordAt (n.pc + 1) ∧ n'.a = n.a ∧ n'.y = n.y ∧
    n'.ram.size = 2048 ∧ n'.ram.get! 0x71F = n.ram.get! 0x71F ∧ LocalClean n' := by
  have hop : opTable[(Static.romByteAt n.pc).toNat]! = (.JSR, .abw) := by
    rw [hbyte]; exact opTable_0x20
  obtain ⟨_, hstep, hprg', hq'⟩ := localClean_step_nonWrite n hc hpc0 .JSR .abw hop rfl
  rcases postFetch_addr_abw_clean n hc.1 hpc0 hpc1 hpc2 hlt hc.2.2.1 with
    ⟨h2ta, h2pc, h2a, h2y, _, h2ram, _, h2f, h2d⟩
  have hjsr := exec_jsr_clean (StateT.run (addr .abw) (StateT.run fetch n).snd).snd
    (by rw [h2pc]; exact hpc3) h2d (by rw [h2ram]; exact hsz)
  refine ⟨?_, ?_, ?_, ?_, ?_, hprg', ?_, ?_, hq'⟩
  · rw [hstep, hjsr.1, h2ta]
  · rw [hstep, hjsr.2.1, h2a]
  · rw [hstep, hjsr.2.2.1, h2y]
  · rw [hstep, hjsr.2.2.2.2.2.2.2.1]
  · rw [hstep, hjsr.2.2.2.2.2.2.2.2, h2ram]
  · rw [hstep, hjsr.2.2.2.2.2.1, h2f, hc.2.1]
  · rw [hstep, hjsr.2.2.2.2.2.2.1]

/-- Local guard execution bound for `$D2E5` (`CMP #$05; BCS +$2C` at `$D2E1`):
in 2 ticks from `0xD2E1`, control enters `0xD2E5` with `a.toNat < 5` or branches to `0xD311`. -/
theorem guard_d2e5_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD2E1) :
    let n' := Bounds.tickN 2 n
    LocalClean n' ∧
    (if n.a.toNat < 5 then n'.pc = 0xD2E5 ∧ n'.a = n.a else n'.pc = 0xD311) := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := rom_d2e1_bytes
  obtain ⟨n1, hn1⟩ : ∃ n1, (NesMario.cpuTick.run n).snd = n1 := ⟨_, rfl⟩
  have h1 := step_cmp_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb0)
  rw [hn1] at h1
  have h1_pc : n1.pc = 0xD2E3 := by rw [h1.1, hpc]; decide
  have h1_imm : Static.romByteAt (n.pc + 1) = 0x05 := by rw [hpc]; exact hb1
  rw [h1_imm] at h1
  obtain ⟨n2, hn2⟩ : ∃ n2, (NesMario.cpuTick.run n1).snd = n2 := ⟨_, rfl⟩
  have hhop : opTable[(Static.romByteAt n1.pc).toNat]! = (.BCS, .rel) := by
    rw [h1_pc, hb2]; exact opTable_0xB0
  have h2 := step_branch n1 h1.2.2.2.2.2 (by rw [h1_pc]; decide) (by rw [h1_pc]; decide)
    (by rw [h1_pc]; decide) .BCS (Or.inl rfl) hhop
  rw [hn2] at h2
  have hn2_eq : Bounds.tickN 2 n = n2 := by
    rw [Bounds.tickN_succ, hn1, Bounds.tickN_succ, hn2, Bounds.tickN_zero]
  rw [hn2_eq]
  have hbc : BranchCond .BCS n1.p = decide (n.a ≥ 0x05) := by
    have hp := h1.2.2.2.1
    dsimp only [BranchCond]
    rw [hp, setNZ_C_pres, setFlag_C_test]
  have hbr_taken : (0xD2E3 : UInt16) + 2 + signExtend 0x2C = 0xD311 := by decide
  have hbr_fall : (0xD2E3 : UInt16) + 2 = 0xD2E5 := by decide
  have hrel : Static.romByteAt (n1.pc + 1) = 0x2C := by rw [h1_pc]; exact hb3
  have h5_nat : (0x05 : UInt8).toNat = 5 := rfl
  refine ⟨h2.2.2.2.2.2, ?_⟩
  by_cases hlt : n.a.toNat < 5
  · simp only [hlt, ↓reduceIte]
    have hge_f : decide (n.a ≥ 0x05) = false := by
      rw [decide_eq_false_iff_not]
      intro hge
      change (0x05 : UInt8) ≤ n.a at hge
      have := UInt8.le_iff_toNat_le.mp hge
      omega
    have hpc2 : n2.pc = 0xD2E5 := by
      have h := h2.1
      rw [hbc, hge_f, h1_pc] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact h.trans hbr_fall
    exact ⟨hpc2, h2.2.1.trans h1.2.1⟩
  · simp only [hlt, ↓reduceIte]
    have hge_t : decide (n.a ≥ 0x05) = true := by
      rw [decide_eq_true_eq]
      change (0x05 : UInt8) ≤ n.a
      rw [UInt8.le_iff_toNat_le, h5_nat]
      omega
    have hpc2 : n2.pc = 0xD311 := by
      have h := h2.1
      rw [hbc, hge_t, hrel, h1_pc] at h
      simp only [↓reduceIte] at h
      exact h.trans hbr_taken
    exact hpc2

/-- Local guard execution bound for `$BDBD` (`TYA; CMP #$09; BCC +$02; SBC #$05` at `$BDB6`):
when `n.y.toNat ≤ 13`, control enters `0xBDBD` in 3 ticks (`y < 9`) or 4 ticks (`9 ≤ y ≤ 13`)
with `a.toNat < 9` and `LocalClean` preserved. -/
theorem guard_bdbd_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xBDB6)
    (hy : n.y.toNat ≤ 13) :
    ∃ k, (k = 3 ∨ k = 4) ∧
      (Bounds.tickN k n).pc = 0xBDBD ∧
      (Bounds.tickN k n).a.toNat < 9 ∧
      LocalClean (Bounds.tickN k n) := by
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩ := rom_bdb6_bytes
  obtain ⟨n1, hn1⟩ : ∃ n1, (NesMario.cpuTick.run n).snd = n1 := ⟨_, rfl⟩
  have h1 := step_tya n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb0)
  rw [hn1] at h1
  have h1_pc : n1.pc = 0xBDB7 := by rw [h1.1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ n2, (NesMario.cpuTick.run n1).snd = n2 := ⟨_, rfl⟩
  have h2 := step_cmp_imm n1 h1.2.2.2.2 (by rw [h1_pc]; decide) (by rw [h1_pc]; decide)
    (by rw [h1_pc]; exact hb1)
  rw [hn2] at h2
  have h2_pc : n2.pc = 0xBDB9 := by rw [h2.1, h1_pc]; decide
  have h2_imm : Static.romByteAt (n1.pc + 1) = 0x09 := by rw [h1_pc]; exact hb2
  rw [h2_imm] at h2
  have h2_a : n2.a = n.y := h2.2.1.trans h1.2.1
  have h2_c : (n2.p &&& Flag.C != 0) = decide (n.y ≥ 0x09) := by
    rw [h2.2.2.2.1, setNZ_C_pres, setFlag_C_test, h1.2.1]
  obtain ⟨n3, hn3⟩ : ∃ n3, (NesMario.cpuTick.run n2).snd = n3 := ⟨_, rfl⟩
  have hhop : opTable[(Static.romByteAt n2.pc).toNat]! = (.BCC, .rel) := by
    rw [h2_pc, hb3]; exact opTable_0x90
  have h3 := step_branch n2 h2.2.2.2.2.2 (by rw [h2_pc]; decide) (by rw [h2_pc]; decide)
    (by rw [h2_pc]; decide) .BCC (Or.inr (Or.inl rfl)) hhop
  rw [hn3] at h3
  have h3_a : n3.a = n.y := h3.2.1.trans h2_a
  have h3_p : n3.p = n2.p := h3.2.2.2.1
  have hbr_rel : Static.romByteAt (n2.pc + 1) = 0x02 := by rw [h2_pc]; exact hb4
  have hbr_taken : (0xBDB9 : UInt16) + 2 + signExtend 0x02 = 0xBDBD := by decide
  have hbr_fall : (0xBDB9 : UInt16) + 2 = 0xBDBB := by decide
  have hbc : BranchCond .BCC n2.p = !decide (n.y ≥ 0x09) := by
    dsimp only [BranchCond]
    rw [h2_c]
  have h9_nat : (0x09 : UInt8).toNat = 9 := rfl
  by_cases hlt : n.y.toNat < 9
  · refine ⟨3, Or.inl rfl, ?_⟩
    have hn3_eq : Bounds.tickN 3 n = n3 := by
      rw [Bounds.tickN_succ, hn1, Bounds.tickN_succ, hn2, Bounds.tickN_succ, hn3, Bounds.tickN_zero]
    rw [hn3_eq]
    have hge_f : decide (n.y ≥ 0x09) = false := by
      rw [decide_eq_false_iff_not]
      intro hge
      change (0x09 : UInt8) ≤ n.y at hge
      have := UInt8.le_iff_toNat_le.mp hge
      omega
    have h3_pc : n3.pc = 0xBDBD := by
      have h := h3.1
      rw [hbc, hge_f, hbr_rel, h2_pc] at h
      simp only [Bool.not_false, ↓reduceIte] at h
      exact h.trans hbr_taken
    refine ⟨h3_pc, ?_, h3.2.2.2.2.2⟩
    rw [h3_a]; exact hlt
  · have hge_t : decide (n.y ≥ 0x09) = true := by
      rw [decide_eq_true_eq]
      change (0x09 : UInt8) ≤ n.y
      rw [UInt8.le_iff_toNat_le, h9_nat]
      omega
    have h3_pc : n3.pc = 0xBDBB := by
      have h := h3.1
      rw [hbc, hge_t, h2_pc] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      exact h.trans hbr_fall
    obtain ⟨n4, hn4⟩ : ∃ n4, (NesMario.cpuTick.run n3).snd = n4 := ⟨_, rfl⟩
    have h4 := step_sbc_imm n3 h3.2.2.2.2.2 (by rw [h3_pc]; decide) (by rw [h3_pc]; decide)
      (by rw [h3_pc]; exact hb5)
    rw [hn4] at h4
    have hn4_eq : Bounds.tickN 4 n = n4 := by
      rw [Bounds.tickN_succ, hn1, Bounds.tickN_succ, hn2, Bounds.tickN_succ, hn3,
          Bounds.tickN_succ, hn4, Bounds.tickN_zero]
    refine ⟨4, Or.inr rfl, ?_⟩
    rw [hn4_eq]
    have h4_pc : n4.pc = 0xBDBD := by rw [h4.1, h3_pc]; decide
    have h4_imm : Static.romByteAt (n3.pc + 1) = 0x05 := by rw [h3_pc]; exact hb6
    have h3_c : (n3.p &&& Flag.C != 0) = true := by rw [h3_p, h2_c, hge_t]
    have h4_a : n4.a = (n.y.toUInt16 + ((5 : UInt8) ^^^ 255).toUInt16 + 1).toUInt8 := by
      have ha := h4.2.1
      rw [h3_a, h4_imm, h3_c] at ha
      exact ha
    refine ⟨h4_pc, ?_, h4.2.2.2.2⟩
    rw [h4_a]
    exact sbc5_lt_9 n.y (by omega) hy

/-- Local guard execution bound for `$92C8` (`$92B0..$92BC`):
when `n.ram.size = 2048` and `(n.ram.get! 0x71F).toNat ≤ 8`, control enters `0x92C8` in
5 ticks (`ram[0x71F] ≠ 0`) or 7 ticks (`ram[0x71F] = 0`) with `a.toNat < 8`,
`(ram.get! 0x71F).toNat ≤ 8`, `ram.size = 2048`, and `LocalClean` preserved. -/
theorem guard_92c8_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x92B0)
    (hsz : n.ram.size = 2048) (hy : (n.ram.get! 0x71F).toNat ≤ 8) :
    ∃ k, (k = 5 ∨ k = 7) ∧
      (Bounds.tickN k n).pc = 0x92C8 ∧
      (Bounds.tickN k n).a.toNat < 8 ∧
      ((Bounds.tickN k n).ram.get! 0x71F).toNat ≤ 8 ∧
      (Bounds.tickN k n).ram.size = 2048 ∧
      LocalClean (Bounds.tickN k n) := by
  obtain ⟨hb0, hw1, hb3, hb4, hb5, hb6, hb7, hw8, hb10, hb11, hb12, hw13⟩ := rom_92b0_bytes
  have hpc1_b0 : (0x92B0 : UInt16) + 1 = 0x92B1 := by decide
  have hpc1_b7 : (0x92B7 : UInt16) + 1 = 0x92B8 := by decide
  have hpc1_bc : (0x92BC : UInt16) + 1 = 0x92BD := by decide
  obtain ⟨n1, hn1⟩ : ∃ n1, (NesMario.cpuTick.run n).snd = n1 := ⟨_, rfl⟩
  have h1 := step_ldy_abr_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
    (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb0)
    (by rw [hpc, hpc1_b0, hw1]; decide)
  rw [hn1] at h1
  have h1_pc : n1.pc = 0x92B3 := by rw [h1.1, hpc]; decide
  have h1_w : (Static.romWordAt (n.pc + 1) &&& 2047).toNat = 0x71F := by
    rw [hpc, hpc1_b0, hw1]; decide
  rw [h1_w] at h1
  have h1_y : n1.y = n.ram.get! 0x71F := h1.2.2.1
  have h1_ram : n1.ram = n.ram := h1.2.2.2.2.1
  obtain ⟨n2, hn2⟩ : ∃ n2, (NesMario.cpuTick.run n1).snd = n2 := ⟨_, rfl⟩
  have hhop2 : opTable[(Static.romByteAt n1.pc).toNat]! = (.BNE, .rel) := by
    rw [h1_pc, hb3]; exact opTable_0xD0
  have h2 := step_branch n1 h1.2.2.2.2.2 (by rw [h1_pc]; decide) (by rw [h1_pc]; decide)
    (by rw [h1_pc]; decide) .BNE (Or.inr (Or.inr rfl)) hhop2
  rw [hn2] at h2
  have h2_rel : Static.romByteAt (n1.pc + 1) = 0x05 := by rw [h1_pc]; exact hb4
  have h2_taken : (0x92B3 : UInt16) + 2 + signExtend 0x05 = 0x92BA := by decide
  have h2_fall : (0x92B3 : UInt16) + 2 = 0x92B5 := by decide
  have h2_bc : BranchCond .BNE n1.p = !(n.ram.get! 0x71F == 0) := by
    dsimp only [BranchCond]
    rw [h1.2.2.2.1, setNZ_Z_test]
  by_cases hne0 : n.ram.get! 0x71F ≠ 0
  · refine ⟨5, Or.inl rfl, ?_⟩
    have hbeqf : (n.ram.get! 0x71F == 0) = false := beq_false_of_ne hne0
    have h2_pc : n2.pc = 0x92BA := by
      have h := h2.1
      rw [h2_bc, hbeqf, h2_rel, h1_pc] at h
      simp only [Bool.not_false, ↓reduceIte] at h
      exact h.trans h2_taken
    have h2_y : n2.y = n.ram.get! 0x71F := h2.2.2.1.trans h1_y
    have h2_ram : n2.ram = n.ram := h2.2.2.2.2.1.trans h1_ram
    obtain ⟨n3, hn3⟩ : ∃ n3, (NesMario.cpuTick.run n2).snd = n3 := ⟨_, rfl⟩
    have h3 := step_dey n2 h2.2.2.2.2.2 (by rw [h2_pc]; decide) (by rw [h2_pc]; decide)
      (by rw [h2_pc]; exact hb10)
    rw [hn3] at h3
    have h3_pc : n3.pc = 0x92BB := by rw [h3.1, h2_pc]; decide
    have h3_y : n3.y = n.ram.get! 0x71F - 1 := by rw [h3.2.2.1, h2_y]
    have h3_ram : n3.ram = n.ram := h3.2.2.2.1.trans h2_ram
    obtain ⟨n4, hn4⟩ : ∃ n4, (NesMario.cpuTick.run n3).snd = n4 := ⟨_, rfl⟩
    have h4 := step_tya n3 h3.2.2.2.2 (by rw [h3_pc]; decide) (by rw [h3_pc]; decide)
      (by rw [h3_pc]; exact hb11)
    rw [hn4] at h4
    have h4_pc : n4.pc = 0x92BC := by rw [h4.1, h3_pc]; decide
    have h4_a : n4.a = n.ram.get! 0x71F - 1 := h4.2.1.trans h3_y
    have h4_ram : n4.ram = n.ram := h4.2.2.2.1.trans h3_ram
    obtain ⟨n5, hn5⟩ : ∃ n5, (NesMario.cpuTick.run n4).snd = n5 := ⟨_, rfl⟩
    have h5 := step_jsr n4 h4.2.2.2.2 (by rw [h4_pc]; decide) (by rw [h4_pc]; decide)
      (by rw [h4_pc]; decide) (by rw [h4_pc]; decide) (by rw [h4_pc]; decide)
      (by rw [h4_ram]; exact hsz) (by rw [h4_pc]; exact hb12)
    rw [hn5] at h5
    have hn5_eq : Bounds.tickN 5 n = n5 := by
      rw [Bounds.tickN_succ, hn1, Bounds.tickN_succ, hn2, Bounds.tickN_succ, hn3,
          Bounds.tickN_succ, hn4, Bounds.tickN_succ, hn5, Bounds.tickN_zero]
    rw [hn5_eq]
    have h5_pc : n5.pc = 0x92C8 := by rw [h5.1, h4_pc, hpc1_bc, hw13]
    have h5_a : n5.a = n.ram.get! 0x71F - 1 := h5.2.1.trans h4_a
    have h5_r : n5.ram.get! 0x71F = n.ram.get! 0x71F := by rw [h5.2.2.2.2.1, h4_ram]
    refine ⟨h5_pc, ?_, ?_, h5.2.2.2.1, h5.2.2.2.2.2⟩
    · rw [h5_a]; exact pred_lt_8 _ hne0 hy
    · rw [h5_r]; exact hy
  · refine ⟨7, Or.inr rfl, ?_⟩
    have hbeq : n.ram.get! 0x71F = 0 := Classical.not_not.mp hne0
    have hbeqt : (n.ram.get! 0x71F == 0) = true := beq_iff_eq.mpr hbeq
    have h2_pc : n2.pc = 0x92B5 := by
      have h := h2.1
      rw [h2_bc, hbeqt, h1_pc] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      exact h.trans h2_fall
    have h2_ram : n2.ram = n.ram := h2.2.2.2.2.1.trans h1_ram
    obtain ⟨n3, hn3⟩ : ∃ n3, (NesMario.cpuTick.run n2).snd = n3 := ⟨_, rfl⟩
    have h3 := step_ldy_imm n2 h2.2.2.2.2.2 (by rw [h2_pc]; decide) (by rw [h2_pc]; decide)
      (by rw [h2_pc]; exact hb5)
    rw [hn3] at h3
    have h3_pc : n3.pc = 0x92B7 := by rw [h3.1, h2_pc]; decide
    have h3_y : n3.y = 0x08 := by rw [h3.2.2.1, h2_pc]; exact hb6
    have h3_ram : n3.ram = n.ram := h3.2.2.2.1.trans h2_ram
    obtain ⟨n4, hn4⟩ : ∃ n4, (NesMario.cpuTick.run n3).snd = n4 := ⟨_, rfl⟩
    have h4 := step_sty_abw_ram n3 h3.2.2.2.2 (by rw [h3_pc]; decide) (by rw [h3_pc]; decide)
      (by rw [h3_pc]; decide) (by rw [h3_pc]; decide) (by rw [h3_pc]; exact hb7)
      (by rw [h3_pc, hpc1_b7, hw8]; decide) (by rw [h3_pc, hpc1_b7, hw8]; decide)
    rw [hn4] at h4
    have h4_pc : n4.pc = 0x92BA := by rw [h4.1, h3_pc]; decide
    have h4_y : n4.y = 0x08 := h4.2.2.1.trans h3_y
    have h4_w : (Static.romWordAt (n3.pc + 1) &&& 2047).toNat = 0x71F := by
      rw [h3_pc, hpc1_b7, hw8]; decide
    have h4_ram_eq : n4.ram = n.ram.set! 0x71F 0x08 := by
      rw [h4.2.2.2.1, h4_w, h3_y, h3_ram]
    have h4_sz : n4.ram.size = 2048 := by rw [h4_ram_eq, ByteArray.size_set!]; exact hsz
    have h4_get : n4.ram.get! 0x71F = 0x08 := by
      rw [h4_ram_eq]; exact ram_get!_set!_eq n.ram hsz 0x71F 0x08 (by decide)
    obtain ⟨n5, hn5⟩ : ∃ n5, (NesMario.cpuTick.run n4).snd = n5 := ⟨_, rfl⟩
    have h5 := step_dey n4 h4.2.2.2.2 (by rw [h4_pc]; decide) (by rw [h4_pc]; decide)
      (by rw [h4_pc]; exact hb10)
    rw [hn5] at h5
    have h5_pc : n5.pc = 0x92BB := by rw [h5.1, h4_pc]; decide
    have h5_y : n5.y = 0x07 := by rw [h5.2.2.1, h4_y]; decide
    have h5_ram : n5.ram = n4.ram := h5.2.2.2.1
    obtain ⟨n6, hn6⟩ : ∃ n6, (NesMario.cpuTick.run n5).snd = n6 := ⟨_, rfl⟩
    have h6 := step_tya n5 h5.2.2.2.2 (by rw [h5_pc]; decide) (by rw [h5_pc]; decide)
      (by rw [h5_pc]; exact hb11)
    rw [hn6] at h6
    have h6_pc : n6.pc = 0x92BC := by rw [h6.1, h5_pc]; decide
    have h6_a : n6.a = 0x07 := h6.2.1.trans h5_y
    have h6_ram : n6.ram = n4.ram := h6.2.2.2.1.trans h5_ram
    obtain ⟨n7, hn7⟩ : ∃ n7, (NesMario.cpuTick.run n6).snd = n7 := ⟨_, rfl⟩
    have h7 := step_jsr n6 h6.2.2.2.2 (by rw [h6_pc]; decide) (by rw [h6_pc]; decide)
      (by rw [h6_pc]; decide) (by rw [h6_pc]; decide) (by rw [h6_pc]; decide)
      (by rw [h6_ram]; exact h4_sz) (by rw [h6_pc]; exact hb12)
    rw [hn7] at h7
    have hn7_eq : Bounds.tickN 7 n = n7 := by
      rw [Bounds.tickN_succ, hn1, Bounds.tickN_succ, hn2, Bounds.tickN_succ, hn3,
          Bounds.tickN_succ, hn4, Bounds.tickN_succ, hn5, Bounds.tickN_succ, hn6,
          Bounds.tickN_succ, hn7, Bounds.tickN_zero]
    rw [hn7_eq]
    have h7_pc : n7.pc = 0x92C8 := by rw [h7.1, h6_pc, hpc1_bc, hw13]
    have h7_a : n7.a = 0x07 := h7.2.1.trans h6_a
    have h7_r : n7.ram.get! 0x71F = 0x08 := by rw [h7.2.2.2.2.1, h6_ram, h4_get]
    refine ⟨h7_pc, ?_, ?_, h7.2.2.2.1, h7.2.2.2.2.2⟩
    · rw [h7_a]; decide
    · rw [h7_r]; decide

#print axioms sevenDispatchSites_lengths_cert
#print axioms areaPointers_closed_cert
#print axioms enemyDispatch_cfg_and_x08_cert
#print axioms localGuards_rev_cfg_cert
#print axioms guard_d2e5_exec
#print axioms guard_bdbd_exec
#print axioms guard_92c8_exec

end NesMario.Static
