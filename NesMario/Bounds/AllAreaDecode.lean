import NesMario.Rom
import NesMario.Bounds.Level
import NesMario.Bounds.RouteGraph
import NesMario.Bounds.Load
import NesMario.Bounds.EndLevel
import NesMario.Bounds.Handoff
import NesMario.Bounds.Accel
import NesMario.Bounds.EightFour

/-!
# Full 34-area & 34-enemy-stream ROM decoder and conservative edge costs

Decodes ALL 34 area-data blobs (`$9D2C`/`$9D4E`) and ALL 34 enemy-data streams
(`$9CE4`/`$9D06`) directly from the full 32 KiB PRG image `NesMario.smbPrg`
(`NesMario/Rom.lean`), with zero hand-copied ROM byte tables.

Highlights:
1. `prgTables_eq_level` — verifies every pointer table, `PlayerStarting_X_Pos` (`$9116`),
   `WarpZoneNumbers` (`$87F2`), and `GameTimerData` (`$912D`) against `Bounds.Level` and
   `Bounds.RouteGraph`.
2. `prgAll34AreasTerminate_true` / `prgAll34EnemiesTerminate_true` — every one of the
   34 area streams ends at `$FD` and every one of the 34 enemy streams ends at `$FF`.
3. `prgDecodeArea_eq_level` / `prgRow0e_eq_level` — exact agreement on all 15 legs and
   all 4 enemy streams embedded in `Bounds.Level`.
4. `prgEnemy_2f_eq_ff` — proves `enemyDataAddr 0x2F = 0x9FFA`, `prgByte 0x9FFA = 0xFF`,
   and `prgRow0eOverrides 0x2F = []` directly from `NesMario.smbPrg` (the 4-2 warp room).
5. `prgRouteEdges_eq_graph` — proves across ALL 144 valid keys that the 30 enemy streams
   absent from `Bounds.Level.romChunks` introduce ZERO extra warp-zone overrides, so
   `RouteGraph.routeEdges` already captures the full ROM candidate graph.
6. `vineBlockTable_eq_bddf` — proves `BlockCode` (`$BDC0`) entry `5` (`$BDCA`) jumps to
   `VineBlock` (`$BDDF`).
7. `flatMinRamp_eq_rampBoundC` — pure O(1) closed form for `rampBoundC 0 2 D` (`D ≥ 27`),
   proved without `native_decide`.
8. Conservative ROM-derived edge costs `edgeCostWith` (and default `edgeCost`,
   ultra-conservative `edgeCostAllBricks`, and `edgeCostZeroPipe`), handling:
   - `areaType = 0` water speed cap `384` subpx/frame (`X_Physics` `$B51C`, `MaxRightXSpdData[1] = $18`);
   - ALL `row-$0E` sub-area shortcuts (coin rooms `$42`/`$C2`, water rooms `$00`/`$02`,
     and cloud heaven bonus rooms `$2B`/`$34`) using `ptr % 128` matching;
   - `DelayToAreaEnd` (`106`), `WorldEndTimer` (`#$06` at `$8458` → ≥ `106`),
     `ChangeAreaTimer` (`48`), short reload (`26`), and `ScreenTimer` level load (`151`).
-/

namespace NesMario.Bounds

open NesMario

/-! ## Direct reads from the full 32 KiB PRG ROM (`NesMario.smbPrg`) -/

/-- Read the PRG byte at CPU address `addr` (`$8000..$FFFF`) directly from `NesMario.smbPrg`. -/
def prgByte? (addr : Nat) : Option Nat :=
  if 0x8000 ≤ addr ∧ addr < 0x10000 then
    (smbPrg[addr - 0x8000]?).map UInt8.toNat
  else none

/-- Read the PRG byte at CPU address `addr` (`0` outside `$8000..$FFFF`). -/
def prgByte (addr : Nat) : Nat := (prgByte? addr).getD 0

/-- Read `n` contiguous bytes from `NesMario.smbPrg`. -/
def prgBytes (addr n : Nat) : List Nat := (List.range n).map fun i => prgByte (addr + i)

/-- Pointer tables read directly from `NesMario.smbPrg`. -/
def prgWorldAddrOffsets : List Nat := prgBytes 0x9CB4 8
def prgAreaAddrOffsets : List Nat := prgBytes 0x9CBC 36
def prgAreaDataHOffsets : List Nat := prgBytes 0x9D28 4
def prgAreaDataAddrLow : List Nat := prgBytes 0x9D2C 34
def prgAreaDataAddrHigh : List Nat := prgBytes 0x9D4E 34
def prgEnemyAddrHOffsets : List Nat := prgBytes 0x9CE0 4
def prgEnemyDataAddrLow : List Nat := prgBytes 0x9CE4 34
def prgEnemyDataAddrHigh : List Nat := prgBytes 0x9D06 34
def prgPlayerStartingXPos : List Nat := prgBytes 0x9116 4
def prgWarpZoneNumbers : List Nat := prgBytes 0x87F2 12
def prgGameTimerData : List Nat := prgBytes 0x912D 4

/-- CPU address of area-data blob `idx ∈ 0..33`. -/
def prgAreaAddrOfIdx (idx : Nat) : Nat :=
  prgAreaDataAddrLow.getD idx 0 + 256 * prgAreaDataAddrHigh.getD idx 0

/-- CPU address of enemy-data blob `idx ∈ 0..33`. -/
def prgEnemyAddrOfIdx (idx : Nat) : Nat :=
  prgEnemyDataAddrLow.getD idx 0 + 256 * prgEnemyDataAddrHigh.getD idx 0

/-- Area-data CPU address for an area pointer `ptr`. -/
def prgAreaAddr (ptr : Nat) : Nat :=
  prgAreaAddrOfIdx (prgAreaDataHOffsets.getD (areaType ptr) 0 + ptr % 32)

/-- Enemy-data CPU address for an area pointer `ptr`. -/
def prgEnemyAddr (ptr : Nat) : Nat :=
  prgEnemyAddrOfIdx (prgEnemyAddrHOffsets.getD (areaType ptr) 0 + ptr % 32)

/-! ## Full 34-area object decoder (`ProcessAreaData` `$9508`) -/

/-- Check whether an area-data stream at `addr` hits `$FD` within `fuel` object pairs. -/
def prgAreaTerminatesAt (addr off : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    match prgByte? (addr + off) with
    | none => false
    | some b0 =>
      if b0 = 0xFD then true
      else prgAreaTerminatesAt addr (off + 2) fuel

/-- Decode an area-data stream starting at byte offset `off` (header = bytes 0, 1). -/
def prgDecodeAreaGo (addr page off : Nat) : Nat → List Obj
  | 0 => []
  | fuel + 1 =>
    let b0 := prgByte (addr + off)
    if b0 = 0xFD then []
    else
      let b1 := prgByte (addr + off + 1)
      let row := b0 % 16
      let col := b0 / 16
      let page1 := if bit b1 7 = 1 then page + 1 else page
      if row = 0x0D && bit b1 6 = 0 then
        let p := if bit b1 7 = 1 then page1 else b1 % 32
        ⟨off, p, col, row, 5, 0, p * 256 + col * 16⟩ ::
          prgDecodeAreaGo addr p (off + 2) fuel
      else
        let ki := objKindId row b1
        ⟨off, page1, col, row, ki.1, ki.2, page1 * 256 + col * 16⟩ ::
          prgDecodeAreaGo addr page1 (off + 2) fuel

/-- Decode the area-data blob at CPU address `addr` (skipping the 2-byte header). -/
def prgDecodeAreaAt (addr : Nat) : List Obj :=
  prgDecodeAreaGo addr 0 2 200

/-- Decode the area-data blob addressed by area pointer `ptr`. -/
def prgDecodeArea (ptr : Nat) : List Obj :=
  prgDecodeAreaAt (prgAreaAddr ptr)

/-- Decode all 34 area-data blobs as `(idx, addr, objects)`. -/
def prgDecodeAll34 : List (Nat × Nat × List Obj) :=
  (List.range 34).map fun idx =>
    let addr := prgAreaAddrOfIdx idx
    (idx, addr, prgDecodeAreaAt addr)

/-! ## Full 34-enemy-stream decoder (`ParseRow0e` `$C231`) -/

/-- Check whether an enemy-data stream at `addr` hits `$FF` within `fuel` records. -/
def prgEnemyTerminatesAt (addr off : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    match prgByte? (addr + off) with
    | none => false
    | some b0 =>
      if b0 = 0xFF then true
      else
        let step := if b0 % 16 = 0x0E then 3 else 2
        prgEnemyTerminatesAt addr (off + step) fuel

/-- Read raw bytes of an enemy-data stream up to and including its `$FF` terminator. -/
def prgEnemyBytesGo (addr off : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    let b0 := prgByte (addr + off)
    if b0 = 0xFF then [0xFF]
    else if b0 % 16 = 0x0E then
      b0 :: prgByte (addr + off + 1) :: prgByte (addr + off + 2) ::
        prgEnemyBytesGo addr (off + 3) fuel
    else
      b0 :: prgByte (addr + off + 1) :: prgEnemyBytesGo addr (off + 2) fuel

/-- Read raw bytes of enemy-data blob `idx ∈ 0..33`. -/
def prgEnemyBytes (idx : Nat) : List Nat :=
  prgEnemyBytesGo (prgEnemyAddrOfIdx idx) 0 200

/-- Extract all `(world, areaPointer, entrancePage)` row-`$0E` overrides from enemy stream `addr`. -/
def prgRow0eOverridesGo (addr off : Nat) : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | fuel + 1 =>
    match prgByte? (addr + off) with
    | none => []
    | some b0 =>
      if b0 = 0xFF then []
      else if b0 % 16 = 0x0E then
        match prgByte? (addr + off + 1), prgByte? (addr + off + 2) with
        | some b1, some b2 =>
          (b2 / 32, b1, b2 % 32) :: prgRow0eOverridesGo addr (off + 3) fuel
        | _, _ => []
      else prgRow0eOverridesGo addr (off + 2) fuel

/-- All row-`$0E` overrides in the enemy stream addressed by area pointer `ptr`. -/
def prgRow0eOverrides (ptr : Nat) : List (Nat × Nat × Nat) :=
  prgRow0eOverridesGo (prgEnemyAddr ptr) 0 200

/-- All 34 enemy-data streams as `(idx, addr, bytes)`. -/
def prgDecodeAll34Enemies : List (Nat × Nat × List Nat) :=
  (List.range 34).map fun idx =>
    (idx, prgEnemyAddrOfIdx idx, prgEnemyBytes idx)

/-! ## ROM consistency certificates (directly from `NesMario.smbPrg`) -/

/-- All pointer tables, spawn table, warp-zone table, and timer table match `Bounds.Level` /
`Bounds.RouteGraph` and the documented SMB ROM constants. -/
theorem prgTables_eq_level :
    prgWorldAddrOffsets = worldAddrOffsets ∧
    prgAreaAddrOffsets = areaAddrOffsets ∧
    prgAreaDataHOffsets = areaDataHOffsets ∧
    prgAreaDataAddrLow = areaDataAddrLow ∧
    prgAreaDataAddrHigh = areaDataAddrHigh ∧
    prgEnemyAddrHOffsets = enemyAddrHOffsets ∧
    prgEnemyDataAddrLow = enemyDataAddrLow ∧
    prgEnemyDataAddrHigh = enemyDataAddrHigh ∧
    prgPlayerStartingXPos = [0x28, 0x18, 0x38, 0x28] ∧
    prgWarpZoneNumbers = warpZoneNumbers ∧
    prgGameTimerData = [0x20, 0x04, 0x03, 0x02] := by
  native_decide

/-- Every one of the 34 area-data streams terminates cleanly at `$FD` within 200 object pairs. -/
theorem prgAll34AreasTerminate_true :
    (List.range 34).all (fun i => prgAreaTerminatesAt (prgAreaAddrOfIdx i) 2 200) = true := by
  native_decide

/-- Every one of the 34 enemy-data streams terminates cleanly at `$FF` within 200 records. -/
theorem prgAll34EnemiesTerminate_true :
    (List.range 34).all (fun i => prgEnemyTerminatesAt (prgEnemyAddrOfIdx i) 0 200) = true := by
  native_decide

/-- Total decoded objects across all 34 area streams (`1,635`) and total bytes across all 34
enemy streams (`1,088`). -/
theorem prgAll34Counts :
    (prgDecodeAll34.map (fun t => t.2.2.length)).sum = 1635 ∧
    (prgDecodeAll34Enemies.map (fun t => t.2.2.length)).sum = 1088 := by
  native_decide

/-- Every leg of `Bounds.route` decodes identically from `NesMario.smbPrg` and `Bounds.Level`. -/
theorem prgDecodeArea_eq_level :
    route.all (fun l => decide (prgDecodeArea l.ptr = decodeArea l.ptr)) = true := by
  native_decide

/-- Every enemy stream embedded in `Bounds.Level.romChunks` (`$25`, `$C2`, `$41`, `$02`) decodes
identically from `NesMario.smbPrg` and `Bounds.Level`. -/
theorem prgRow0e_eq_level :
    [0x25, 0xC2, 0x41, 0x02].all (fun p => decide (prgRow0eOverrides p = row0eOverrides p)) = true := by
  native_decide

/-- The missing 4-2 warp-room fact: pointer `$2F` has enemy address `$9FFA`, whose single byte
in `NesMario.smbPrg` is `$FF` (empty stream, zero row-`$0E` overrides). -/
theorem prgEnemy_2f_eq_ff :
    prgEnemyAddr 0x2F = 0x9FFA ∧
    prgEnemyBytes 21 = [0xFF] ∧
    prgByte 0x9FFA = 0xFF ∧
    prgRow0eOverrides 0x2F = [] := by
  native_decide

/-- `BlockCode` (`$BDC0`) entry `5` (`$BDCA`) points to `VineBlock` (`$BDDF`), proving that
small-object `id = 5` is the vine block in both ground (`$56`) and non-ground (`$5B`) areas. -/
theorem vineBlockTable_eq_bddf :
    prgByte 0xBDCA = 0xDF ∧ prgByte 0xBDCB = 0xBD := by
  native_decide

/-! ## Full-ROM check of `RouteGraph.routeEdges` -/

/-- Whether an area stream decoded from `NesMario.smbPrg` contains `ScrollLockObject_Warp`. -/
def prgHasWarpObject (ptr : Nat) : Bool :=
  (prgDecodeArea ptr).any fun o => o.kind = 4 && o.id = 5

/-- Full-ROM warp pointers (scanning ALL 34 enemy streams, not only the 4 in `Bounds.Level`). -/
def prgWarpPointers (key : RouteKey) : List Nat :=
  let ptr := keyPointer key
  let initial := if prgHasWarpObject ptr then [ptr] else []
  (prgRow0eOverrides ptr).foldl (fun acc t =>
    if t.1 = key.world && prgHasWarpObject t.2.1 &&
        !(acc.any fun p => decide (p = t.2.1)) then
      acc ++ [t.2.1]
    else acc) initial

/-- Full-ROM candidate edges for `key`. -/
def prgRouteEdges (key : RouteKey) : List RouteEdge :=
  let size := worldSize key.world
  let normal :=
    if key.level < 3 && key.area + 1 < size then
      [⟨⟨key.world, key.level + 1, key.area + 1⟩, .flagpole⟩]
    else []
  let pipe :=
    if key.area + 1 < size then
      [⟨⟨key.world, key.level, key.area + 1⟩, .pipe⟩]
    else []
  let nextWorld :=
    if key.level = 3 && key.world < 7 then
      [⟨⟨key.world + 1, 0, 0⟩, .world⟩]
    else []
  normal ++ pipe ++ nextWorld ++ (prgWarpPointers key).flatMap (warpEdgesFrom key)

/-- None of the 30 enemy streams absent from `Bounds.Level.romChunks` introduces any extra
warp-zone override: across all 144 valid keys, `prgRouteEdges` agrees identically with
`RouteGraph.routeEdges`. -/
theorem prgRouteEdges_eq_graph :
    routeKeys.all (fun k => decide (prgRouteEdges k = routeEdges k)) = true := by
  native_decide

/-- Only `1-2` (`$C0`) and `4-2` (`$41` + override `$2F`) contain warp-zone objects across all
36 world-area slots. -/
theorem prgWarpKeys_exact :
    ((routeKeys.filter (fun k => !(prgWarpPointers k).isEmpty)).map (fun k =>
      (k.world, k.area, prgWarpPointers k))).eraseDups =
      [(0, 2, [0xC0]), (3, 2, [0x41, 0x2F])] := by
  native_decide

/-! ## Closed-form capped ramp (O(1), pure kernel proof) -/

/-- Closed-form value of `rampDistC 0 2 n` once the speed cap `40` is reached at `n = 20`. -/
theorem rampDistC_ge_20 : ∀ n, 20 ≤ n → rampDistC 0 2 n = 640 * n - 6080 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : rampDistC 0 2 (20 + (k + 1)) =
        rampDistC 0 2 (20 + k) + 16 * rampSpeedC 0 2 (20 + (k + 1)) := by
      rw [show 20 + (k + 1) = (20 + k) + 1 by omega]
      show 16 * rampSumC 0 2 ((20 + k) + 1) =
        16 * rampSumC 0 2 (20 + k) + 16 * rampSpeedC 0 2 ((20 + k) + 1)
      rw [rampSumC, Nat.mul_add]
    have hspd : rampSpeedC 0 2 (20 + (k + 1)) = 40 := by
      simp [rampSpeedC, spdCap, Nat.min_def]
      omega
    rw [hstep, hspd, ih (by omega)]
    omega

/-- O(1) capped-ramp frame count matching `rampBoundC 0 2 D` for every `D`. -/
def flatMinRamp (D : Nat) : Nat :=
  if D ≤ 26 then rampBoundC 0 2 D else (256 * D + 6080 + 639) / 640

/-- Exact equality `flatMinRamp D = rampBoundC 0 2 D` for all `D : Nat`. -/
theorem flatMinRamp_eq_rampBoundC (D : Nat) : flatMinRamp D = rampBoundC 0 2 D := by
  unfold flatMinRamp
  split
  · rfl
  · rename_i hgt
    have hD : 27 ≤ D := by omega
    have hcov_exact : ∀ n, 256 * D ≤ rampDistC 0 2 n ↔ (256 * D + 6080 + 639) / 640 ≤ n := by
      intro n
      by_cases h20 : 20 ≤ n
      · rw [rampDistC_ge_20 n h20]
        omega
      · have hle20 : rampDistC 0 2 n ≤ rampDistC 0 2 20 :=
          rampDistC_mono 0 2 (by omega)
        have h20val : rampDistC 0 2 20 = 6720 := by decide
        omega
    apply Nat.le_antisymm
    · -- `(256 * D + 6719) / 640 ≤ rampBoundC 0 2 D`
      have hmin : ∀ fuel m, (∀ j, j < m → ¬ (256 * D ≤ rampDistC 0 2 j)) →
          256 * D ≤ rampDistC 0 2 (m + fuel) →
          (256 * D + 6080 + 639) / 640 ≤ rampBoundCFuel fuel 0 2 D m := by
        intro fuel
        induction fuel with
        | zero =>
          intro m _ hcov
          rw [Nat.add_zero] at hcov
          exact (hcov_exact m).mp hcov
        | succ f ih =>
          intro m hlt hcov
          show (256 * D + 6080 + 639) / 640 ≤
            (if 256 * D ≤ rampDistC 0 2 m then m else rampBoundCFuel f 0 2 D (m + 1))
          split
          · rename_i hc
            exact (hcov_exact m).mp hc
          · rename_i hnc
            refine ih (m + 1) ?_ (by rwa [show m + 1 + f = m + (f + 1) by omega])
            intro j hj
            by_cases hjm : j < m
            · exact hlt j hjm
            · have : j = m := by omega
              subst this; exact hnc
      have hfuel_cov : 256 * D ≤ rampDistC 0 2 (0 + (D + 2)) := by
        rw [Nat.zero_add]
        by_cases h20 : 20 ≤ D + 2
        · rw [rampDistC_ge_20 (D + 2) h20]; omega
        · omega
      exact hmin (D + 2) 0 (fun j hj => by omega) hfuel_cov
    · -- `rampBoundC 0 2 D ≤ (256 * D + 6719) / 640`
      refine rampBoundC_le 0 2 D ((256 * D + 6080 + 639) / 640) ?_
      exact (hcov_exact _).mpr (Nat.le_refl _)

/-! ## Conservative ROM-derived per-area and per-edge frame costs -/

/-- Minimum frames to cover `D` pixels at at most `cap` subpixels/frame. -/
def flatMin (cap D : Nat) : Nat :=
  if D = 0 then 0 else (D * 256 + cap - 1) / cap

/-- Maximum horizontal advance per frame from `X_Physics` (`$B51C`) / `MaxRightXSpdData` (`$B443`):
water (`AreaType = 0`) is capped at `0x18 = 24` (`384` subpx/frame); land/underground/castle at
`0x28 = 40` (`640` subpx/frame). -/
def areaTravelCap (ptr : Nat) : Nat :=
  if areaType ptr = 0 then 384 else 640

/-- Conservative travel lower bound for `D` pixels inside area `ptr` (max of speed-cap bound and
capped-ramp bound). -/
def travelCost (ptr D : Nat) : Nat :=
  Nat.max (flatMin (areaTravelCap ptr) D) (flatMinRamp D)

/-- Minimum trigger coordinate among objects matching `pred`, minus the 16-px player box. -/
def minObjTrig? (objs : List Obj) (pred : Obj → Bool) : Option Nat :=
  let xs := (objs.filter pred).map fun o => o.x - 16
  match xs with
  | [] => none
  | x :: rest => some (rest.foldl Nat.min x)

/-- Maximum trigger coordinate among objects matching `pred`, minus the 16-px player box. -/
def maxObjTrig? (objs : List Obj) (pred : Obj → Bool) : Option Nat :=
  let xs := (objs.filter pred).map fun o => o.x - 16
  match xs with
  | [] => none
  | x :: rest => some (rest.foldl Nat.max x)

/-- `VerticalPipe` (usage-control entry pipe): `kind = 1, id = 0`. -/
def isUsagePipe (o : Obj) : Bool := o.kind = 1 && o.id = 0

/-- `ExitPipe` (sub-area exit pipe): `kind = 3, id = 4`. -/
def isExitPipe (o : Obj) : Bool := o.kind = 3 && o.id = 4

/-- `WaterPipe` (water-level exit pipe): `kind = 0, id = 9`. -/
def isWaterPipe (o : Obj) : Bool := o.kind = 0 && o.id = 9

/-- `IntroPipe`: `kind = 4, id = 0`. -/
def isIntroPipe (o : Obj) : Bool := o.kind = 4 && o.id = 0

/-- `FlagpoleObject`: `kind = 4, id = 1`. -/
def isFlagpole (o : Obj) : Bool := o.kind = 4 && o.id = 1

/-- `AxeObj`: `kind = 4, id = 2`. -/
def isAxeObj (o : Obj) : Bool := o.kind = 4 && o.id = 2

/-- `ScrollLockObject_Warp`: `kind = 4, id = 5`. -/
def isWarpLock (o : Obj) : Bool := o.kind = 4 && o.id = 5

/-- Vine-capable brick (`kind = 0, id ∈ vineIds`; exact ROM vine subtype is `[5]`). -/
def isVineBlock (vineIds : List Nat) (o : Obj) : Bool :=
  o.kind = 0 && vineIds.contains o.id

/-- Standard level-entry spawn x (`PlayerStarting_X_Pos[0] = 40`). -/
def spawn0X : Nat := prgPlayerStartingXPos.getD 0 40

/-- Minimum possible alternate-entry spawn x (`PlayerStarting_X_Pos[1] = 24`). -/
def minAltSpawnX : Nat := prgPlayerStartingXPos.getD 1 24

/-- One-way vertical/side pipe timer + short reload (`48 + 26 = 74`, conservatively omitting the
96-frame `EntrMode2` rise). -/
def pipeShortHandoff : Nat := changeAreaTimerVertical + handoffFrames

/-- Delay timer shared by `DelayToAreaEnd` (`$D399`, `#$06`) and `WorldEndTimer` (`$8458`, `#$06`):
six 21-frame interval ticks take at least `106` frames. -/
def timerSixTicks : Nat := 106

/-- Conservative minimum frames to travel from `spawn0X` to `targetX` in `(w, ptr)`, taking the
minimum over the direct run AND every `row-$0E` sub-area shortcut matching world `w` that returns
to `ptr` (compared mod `0x80` so halfway-flag bit 7 matches coin rooms `$42`/`$C2`). -/
def subAreaMinCostWith (vineIds : List Nat) (w ptr targetX : Nat) : Nat :=
  let objs := prgDecodeArea ptr
  let direct := travelCost ptr (targetX - spawn0X)
  let ovs := (prgRow0eOverrides ptr).filter fun t => t.1 = w
  ovs.foldl (fun best t =>
    let rp := t.2.1
    let rpg := t.2.2
    if rp % 128 = ptr % 128 then best
    else
      let rObjs := prgDecodeArea rp
      let rBacks := (prgRow0eOverrides rp).filter fun rt =>
        rt.1 = w && rt.2.1 % 128 = ptr % 128
      match rBacks with
      | [] => best
      | _ =>
        let maxRetPage := rBacks.foldl (fun acc rt => Nat.max acc rt.2.2) 0
        let retSpawn := maxRetPage * 256 + minAltSpawnX
        let legAfter := travelCost ptr (targetX - retSpawn)
        let subSpawn := rpg * 256 + minAltSpawnX
        let rExit? := minObjTrig? rObjs fun o =>
          (isExitPipe o || isWaterPipe o) && decide (subSpawn ≤ o.x - 16)
        let subTravel := match rExit? with
          | some ex => travelCost rp (ex - subSpawn)
          | none => 0
        let isPipeRoom := rp % 128 = 0x42 || rp % 128 = 0x00 || rp % 128 = 0x02
        let entry? :=
          if isPipeRoom then minObjTrig? objs fun o => isUsagePipe o && decide (o.x - 16 < targetX)
          else minObjTrig? objs fun o => isVineBlock vineIds o && decide (o.x - 16 < targetX)
        match entry? with
        | none => best
        | some entX =>
          let io := if isPipeRoom then pipeShortHandoff else handoffFrames
          let cand := travelCost ptr (entX - spawn0X) + io + subTravel + io + legAfter
          Nat.min best cand) direct

/-- Full `ScreenTimer` level-load cost charged at source `u`: `0` only on the four post-intro
sub-levels `1-2`, `2-2`, `4-2`, `7-2` (`DisableIntermediate = 1`, `$B095`), whose `26`-frame
reload is already charged on their incoming `pipe` edge. -/
def entryLoadCost (u : RouteKey) : Nat :=
  if (u.world, u.area) = (0, 2) || (u.world, u.area) = (1, 2) ||
     (u.world, u.area) = (3, 2) || (u.world, u.area) = (6, 2) then 0
  else levelLoadFrames

/-- Warp-zone travel + `ChangeAreaTimer` cost for `u`, minimized over all `wp ∈ prgWarpPointers u`.
For base-area warp zones (`$C0`, `$41`), warp pipes lie in `[warpX - 512, warpX)` just before
`ScrollLockObject_Warp`. For row-`$0E` warp rooms (`4-2 -> $2F`), the player must first reach a
pipe or vine block in the base area, reload (`26`), then reach the warp pipes in `$2F`. -/
def warpExitCostWith (vineIds : List Nat) (u : RouteKey) : Nat :=
  let ptr := keyPointer u
  let baseObjs := prgDecodeArea ptr
  let cands := (prgWarpPointers u).map fun wp =>
    let wObjs := prgDecodeArea wp
    let warpMax := (maxObjTrig? wObjs isWarpLock).getD 100000
    let wPipe? := minObjTrig? wObjs fun o =>
      isUsagePipe o && decide (warpMax - 512 ≤ o.x - 16) && decide (o.x - 16 < warpMax)
    if wp = ptr then
      let tgt := wPipe?.getD spawn0X
      subAreaMinCostWith vineIds u.world ptr tgt + changeAreaTimerVertical
    else
      let bEnt := (minObjTrig? baseObjs fun o =>
        isUsagePipe o || isVineBlock vineIds o).getD spawn0X
      let wTgt := wPipe?.getD minAltSpawnX
      travelCost ptr (bEnt - spawn0X) + handoffFrames +
        travelCost wp (wTgt - minAltSpawnX) + changeAreaTimerVertical
  match cands with
  | [] => changeAreaTimerVertical
  | c :: rest => rest.foldl Nat.min c

/-- Minimum frames spent loading `u`, traversing `u` (allowing all ROM sub-area shortcuts), and
completing outgoing transition `e`.

* `vineIds` — small-object IDs treated as climbable vine blocks (`[5]` exact; `[4,5,6,8]`
  over-approximate across every `BrickWithItem` subtype).
* `pipeStrict` — when `true`, non-intro/non-water areas (which have no `NextArea` pipe exit in
  SMB; `$B315` has only callers `$B2FD` flagpole and `$B098` `IntroEntr`) charge their flagpole
  cost on hypothetical `RouteGraph` `.pipe` edges; when `false`, those phantom edges charge `0`. -/
def edgeCostWith (vineIds : List Nat) (pipeStrict : Bool) (u : RouteKey) (e : RouteEdge) : Nat :=
  let ptr := keyPointer u
  let objs := prgDecodeArea ptr
  let load := entryLoadCost u
  let playExit :=
    match e.kind with
    | .flagpole =>
      match minObjTrig? objs isFlagpole with
      | some tx => subAreaMinCostWith vineIds u.world ptr tx + timerSixTicks
      | none =>
        match minObjTrig? objs isIntroPipe with
        | some tx => subAreaMinCostWith vineIds u.world ptr tx + pipeShortHandoff
        | none =>
          match minObjTrig? objs isWaterPipe with
          | some tx => subAreaMinCostWith vineIds u.world ptr tx + pipeShortHandoff
          | none =>
            match minObjTrig? objs isExitPipe with
            | some tx => subAreaMinCostWith vineIds u.world ptr tx + pipeShortHandoff
            | none => timerSixTicks
    | .world =>
      match minObjTrig? objs isAxeObj with
      | some tx => subAreaMinCostWith vineIds u.world ptr tx + timerSixTicks
      | none =>
        match minObjTrig? objs isFlagpole with
        | some tx => subAreaMinCostWith vineIds u.world ptr tx + timerSixTicks
        | none => timerSixTicks
    | .pipe =>
      match minObjTrig? objs isIntroPipe with
      | some tx => subAreaMinCostWith vineIds u.world ptr tx + pipeShortHandoff
      | none =>
        match minObjTrig? objs isWaterPipe with
        | some tx => subAreaMinCostWith vineIds u.world ptr tx + pipeShortHandoff
        | none =>
          if !pipeStrict then 0
          else
            match minObjTrig? objs isFlagpole with
            | some tx => subAreaMinCostWith vineIds u.world ptr tx + timerSixTicks
            | none =>
              match minObjTrig? objs isExitPipe with
              | some tx => subAreaMinCostWith vineIds u.world ptr tx + pipeShortHandoff
              | none => pipeShortHandoff
    | .warpLeft | .warpMiddle | .warpRight =>
      warpExitCostWith vineIds u
  load + playExit

/-- Primary ROM-derived edge cost (exact vine subtype `id = 5`, strict non-pipe exclusion). -/
def edgeCost : RouteKey → RouteEdge → Nat := edgeCostWith [5] true

/-- Ultra-conservative variant treating every `BrickWithItem` (`id ∈ {4,5,6,8}`) as a vine. -/
def edgeCostAllBricks : RouteKey → RouteEdge → Nat := edgeCostWith [4, 5, 6, 8] true

/-- Sensitivity variant charging `0` play/exit on phantom `.pipe` edges out of non-pipe areas. -/
def edgeCostZeroPipe : RouteKey → RouteEdge → Nat := edgeCostWith [5] false

/-- Final World 8-4 cost using `EightFour.eightFourBoundRampProven` (`151 + 2076 = 2227`). -/
def finalCost84Proven : Nat := levelLoadFrames + eightFourBoundRampProven

/-- Final World 8-4 cost using only raw ROM axe distance + water `$02` shortcut (`151 + 1443 = 1594`),
without assuming `EightFour.lean`'s 5-room decomposition. -/
def finalCost84Raw : Nat :=
  let ptr := findAreaPointer 7 3
  let axeX := (minObjTrig? (prgDecodeArea ptr) isAxeObj).getD 4800
  levelLoadFrames + subAreaMinCostWith [5] 7 ptr axeX

theorem finalCost84Proven_eq : finalCost84Proven = 2227 := by
  rw [finalCost84Proven, levelLoadFrames_eq, eightFourBoundRampProven_eq]

theorem finalCost84Raw_eq : finalCost84Raw = 1594 := by native_decide

/-- No 2-hop non-self sub-area chains exist outside the 8-4 self-loop (`$65`/`$E5`) and the
shared coin room (`$42`/`$C2`, whose non-matching entries belong to sibling areas in the same
world). -/
def coinRoomOrSelfOnly : Bool :=
  routeKeys.all fun k =>
    let ptr := keyPointer k
    ((prgRow0eOverrides ptr).filter fun t => t.1 = k.world && t.2.1 % 128 ≠ ptr % 128).all fun t =>
      let rp := t.2.1
      ((prgRow0eOverrides rp).filter fun rt => rt.1 = k.world && rt.2.1 % 128 ≠ ptr % 128).all
        fun _ => rp % 128 = 0x42 || (k.world = 0 && k.area = 2 && rp % 128 = 0x25)

theorem coinRoomOrSelfOnly_true : coinRoomOrSelfOnly = true := by native_decide

/-- Every reference-path edge cost is strictly below HappyLee's measured frame delta between
consecutive `movie_graph.json` key transitions (`[1943, 499, 1323, 2276, 499, 1182, 3090, 2143,
2101, 2811]`). -/
theorem edgeCost_reference_le_happylee :
    let refEdges : List (RouteKey × RouteEdge × Nat) := [
      (⟨0, 0, 0⟩, ⟨⟨0, 1, 1⟩, .flagpole⟩, 1943),
      (⟨0, 1, 1⟩, ⟨⟨0, 1, 2⟩, .pipe⟩, 499),
      (⟨0, 1, 2⟩, ⟨⟨3, 0, 0⟩, .warpLeft⟩, 1323),
      (⟨3, 0, 0⟩, ⟨⟨3, 1, 1⟩, .flagpole⟩, 2276),
      (⟨3, 1, 1⟩, ⟨⟨3, 1, 2⟩, .pipe⟩, 499),
      (⟨3, 1, 2⟩, ⟨⟨7, 0, 0⟩, .warpLeft⟩, 1182),
      (⟨7, 0, 0⟩, ⟨⟨7, 1, 1⟩, .flagpole⟩, 3090),
      (⟨7, 1, 1⟩, ⟨⟨7, 2, 2⟩, .flagpole⟩, 2143),
      (⟨7, 2, 2⟩, ⟨⟨7, 3, 3⟩, .flagpole⟩, 2101)
    ]
    refEdges.map (fun t => edgeCost t.1 t.2.1) = [1071, 277, 1175, 1685, 277, 785, 2651, 1627, 1614] ∧
    refEdges.all (fun t => decide (edgeCost t.1 t.2.1 ≤ t.2.2)) = true ∧
    finalCost84Proven ≤ 2811 := by
  native_decide

-- Print key sanity checks during build.
#eval (finalCost84Raw, finalCost84Proven)

end NesMario.Bounds

#print axioms NesMario.Bounds.prgTables_eq_level
#print axioms NesMario.Bounds.prgAll34AreasTerminate_true
#print axioms NesMario.Bounds.prgAll34EnemiesTerminate_true
#print axioms NesMario.Bounds.prgDecodeArea_eq_level
#print axioms NesMario.Bounds.prgRow0e_eq_level
#print axioms NesMario.Bounds.prgEnemy_2f_eq_ff
#print axioms NesMario.Bounds.vineBlockTable_eq_bddf
#print axioms NesMario.Bounds.prgRouteEdges_eq_graph
#print axioms NesMario.Bounds.flatMinRamp_eq_rampBoundC
#print axioms NesMario.Bounds.edgeCost_reference_le_happylee
