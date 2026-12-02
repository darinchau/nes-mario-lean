import NesMario.Bounds.RouteGraph
import NesMario.Proofs.CpuRam
import NesMario.Rom

/-!
# Post-boot route domain and validity

The route graph is intended for states reachable from the repository's hard-console
boot recipe, not arbitrary `Nes` records.  This file makes that domain explicit and
proves the boot/RAM and generic induction facts that do not depend on SMB dispatch.

The remaining game-specific obligation is still `MachineRouteStepLaw`: a valid entry
key alone cannot prove that arbitrary controller inputs preserve table-valid RAM.
-/

namespace NesMario.Bounds

open NesMario

/-- Successful iNES parsing returns the structure whose CPU RAM is zero-filled. -/
theorem ofINes_ram {rom : ByteArray} {n : Nes} (h : Nes.ofINes rom = .ok n) :
    n.ram = zeros 0x800 := by
  simp [Nes.ofINes] at h
  split at h <;> split at h <;> split at h <;> cases h <;> rfl

/-- Dummy reads change timing and peripheral state, not CPU RAM. -/
theorem dummies_ram (n : Nes) (k : Nat) : (NesMario.dummies n k).ram = n.ram := by
  have fold : ∀ (l : List Nat) (s : Nes),
      (l.foldl (fun n _ => NesMario.dummyRead n) s).ram = s.ram := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons a l ih => intro s; simpa using ih (NesMario.dummyRead s)
  exact fold (List.range k) n

set_option maxHeartbeats 1000000 in
/-- The hard-console power-on constructor has zero-filled CPU RAM. -/
theorem power_ram {rom : ByteArray} {n : Nes} (h : NesMario.power rom = .ok n) :
    n.ram = zeros 0x800 := by
  have hm := congrArg (fun x : Except String Nes => x.map (fun s => s.ram)) h
  cases hof : Nes.ofINes rom with
  | error e =>
    simp only [NesMario.power, hof, bind, pure, Except.pure, Except.map, Except.bind] at hm
    cases hm
  | ok base =>
    have hb := ofINes_ram hof
    simp only [NesMario.power, hof, bind, pure, Except.pure, Except.map, Except.bind,
      NesMario.Bounds.dummies_ram] at hm
    have heq := Except.ok.inj hm
    exact heq.symm.trans hb

/-- Reset writes APU registers and timing state, but does not write CPU RAM. -/
theorem reset_ram (n : Nes) : (NesMario.reset n).ram = n.ram := by
  simp [NesMario.reset, dummies_ram, rawWrite_ram]

set_option maxRecDepth 100000 in
/-- The route key of a successful power-on state is valid. -/
theorem power_routeKey_valid {rom : ByteArray} {n : Nes} (h : NesMario.power rom = .ok n) :
    (machineRouteKey n).Valid := by
  rw [machineRouteKey, ramRouteKey, power_ram h]
  simp only [RouteKey.Valid]
  constructor
  · decide
  constructor
  · decide
  · decide

/-- Reset preserves the route projection. -/
theorem reset_routeKey (n : Nes) : machineRouteKey (NesMario.reset n) = machineRouteKey n := by
  simp [machineRouteKey, reset_ram]

set_option maxRecDepth 100000 in
/-- Power-on RAM has the hardware's 2 KiB size. -/
theorem power_ram_size {rom : ByteArray} {n : Nes} (h : NesMario.power rom = .ok n) :
    n.ram.size = 0x800 := by
  rw [power_ram h]
  rfl

/-- Changing one in-bounds byte does not change any other byte read. -/
theorem r8_set_ne (ram : Smb.Ram) (i j : Nat) (v : UInt8)
    (hi : i < ram.size) (hj : j < ram.size) (hne : i ≠ j) :
    Smb.r8 (ram.set! i v) j = Smb.r8 ram j := by
  unfold Smb.r8
  simp [hj]
  rw [ByteArray.getElem_set! ram i j v hi hj]
  simp [hne]

/-- CPU RAM writes preserve the 2 KiB RAM size. -/
theorem rawWrite_ram_size (n : Nes) (a : UInt16) (v : UInt8) :
    (NesMario.rawWrite n a v).ram.size = n.ram.size := by
  rw [rawWrite_ram]
  split <;> simp [ByteArray.size_set!]

/-- A bus write outside the three route-byte mirrors preserves the route key. -/
theorem ramRouteKey_rawWrite_of_not_route (n : Nes) (a : UInt16) (v : UInt8)
    (hsize : n.ram.size = 0x800)
    (hnot : ¬ (a < 0x2000 ∧
      ((a &&& 0x7ff).toNat = 0x75c ∨ (a &&& 0x7ff).toNat = 0x75f ∨
       (a &&& 0x7ff).toNat = 0x760))) :
    ramRouteKey (NesMario.rawWrite n a v).ram = ramRouteKey n.ram := by
  rw [NesMario.rawWrite_ram]
  by_cases ha : a < 0x2000
  · simp only [ha, ↓reduceIte]
    have hi : (a &&& 0x7ff).toNat < n.ram.size := by
      rw [hsize, UInt16.toNat_and]
      change a.toNat &&& 0x7ff < 0x800
      have hle : a.toNat &&& 0x7ff ≤ 0x7ff := Nat.and_le_right
      omega
    have hne1 : (a &&& 0x7ff).toNat ≠ 0x75c := by
      intro heq
      apply hnot
      exact ⟨ha, Or.inl heq⟩
    have hne2 : (a &&& 0x7ff).toNat ≠ 0x75f := by
      intro heq
      apply hnot
      exact ⟨ha, Or.inr (Or.inl heq)⟩
    have hne3 : (a &&& 0x7ff).toNat ≠ 0x760 := by
      intro heq
      apply hnot
      exact ⟨ha, Or.inr (Or.inr heq)⟩
    simp only [ramRouteKey, Smb.worldNumber, Smb.levelNumber, Smb.areaNumber]
    rw [r8_set_ne _ _ _ _ hi (by omega) hne1,
      r8_set_ne _ _ _ _ hi (by omega) hne2,
      r8_set_ne _ _ _ _ hi (by omega) hne3]
  · simp only [ha, ↓reduceIte]

/-- A non-route bus write is an equality route step. -/
theorem routeStep_rawWrite_of_not_route (n : Nes) (a : UInt16) (v : UInt8)
    (hsize : n.ram.size = 0x800)
    (hnot : ¬ (a < 0x2000 ∧
      ((a &&& 0x7ff).toNat = 0x75c ∨ (a &&& 0x7ff).toNat = 0x75f ∨
       (a &&& 0x7ff).toNat = 0x760))) :
    RouteStep (machineRouteKey n) (machineRouteKey (NesMario.rawWrite n a v)) := by
  left
  exact (ramRouteKey_rawWrite_of_not_route n a v hsize hnot).symm

/-- Any frame whose complete RAM snapshot is unchanged preserves the route key. -/
theorem routeStep_step_of_ram_eq (n : Nes) (pad : UInt8)
    (h : (NesMario.step pad n).ram = n.ram) :
    RouteStep (machineRouteKey n) (machineRouteKey (NesMario.step pad n)) := by
  left
  change ramRouteKey n.ram = ramRouteKey (NesMario.step pad n).ram
  rw [h]

set_option maxRecDepth 100000 in
/-- The ROM area table has at most five areas in each valid world. -/
theorem worldSize_le_five {world : Nat} (hw : world < 8) : worldSize world ≤ 5 := by
  have hc : world = 0 ∨ world = 1 ∨ world = 2 ∨ world = 3 ∨ world = 4 ∨
      world = 5 ∨ world = 6 ∨ world = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Reading back an in-bounds byte write returns the written byte. -/
theorem r8_set_eq (ram : Smb.Ram) (i : Nat) (v : UInt8) (hi : i < ram.size) :
    Smb.r8 (ram.set! i v) i = v.toNat := by
  unfold Smb.r8
  simp [ByteArray.getElem_set! ram i i v hi hi, Nat.not_le.mpr hi]

/-- Two writes to the same in-bounds byte retain only the second value. -/
theorem byteArray_set!_set!_same (ram : ByteArray) (i : Nat) (v w : UInt8)
    (hi : i < ram.size) : (ram.set! i v).set! i w = ram.set! i w := by
  apply ByteArray.ext
  apply Array.ext
  · simp [ByteArray.size_set!]
  · intro j hj1 hj2
    have hj : j < ram.size := by simpa [ByteArray.size_set!] using hj1
    have hj1' : j < (ram.set! i v).size := by simpa [ByteArray.size_set!] using hj1
    change ((ram.set! i v).set! i w)[j] = (ram.set! i w)[j]
    rw [ByteArray.getElem_set! (ram.set! i v) i j w
      (by simpa [ByteArray.size_set!] using hi) hj1']
    rw [ByteArray.getElem_set! ram i j v hi hj]
    rw [ByteArray.getElem_set! ram i j w hi hj]
    split <;> rfl

/-- Byte effects of `NextArea` (`$b2fd` then `$b315`): increment level, then area.
This is a RAM theorem, not yet a proof that arbitrary CPU control flow reaches these writes. -/
theorem ramRouteKey_nextArea_set (ram : Smb.Ram) (hsize : ram.size = 0x800)
    (hvalid : (ramRouteKey ram).Valid)
    (hlevel : (ramRouteKey ram).level < 3)
    (harea : (ramRouteKey ram).area + 1 < worldSize (ramRouteKey ram).world) :
    ramRouteKey ((ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber ram + 1))).set!
      0x760 (UInt8.ofNat (Smb.areaNumber ram + 1))) =
      ⟨Smb.worldNumber ram, Smb.levelNumber ram + 1, Smb.areaNumber ram + 1⟩ := by
  have hlevel' : Smb.levelNumber ram < 3 := hlevel
  have harea' : Smb.areaNumber ram + 1 < worldSize (Smb.worldNumber ram) := harea
  have hwvalid : Smb.worldNumber ram < 8 := hvalid.1
  have hi1 : 0x75c < ram.size := by omega
  have hi2 : 0x760 < ram.size := by omega
  have hs1 : (ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber ram + 1))).size = 0x800 := by
    simp [ByteArray.size_set!, hsize]
  have hi2' : 0x760 < (ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber ram + 1))).size := by
    omega
  have hw1 : Smb.worldNumber (ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber ram + 1))) =
      Smb.worldNumber ram := by
    exact r8_set_ne ram 0x75c 0x75f _ hi1 (by omega) (by decide)
  have ha1 : Smb.areaNumber (ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber ram + 1))) =
      Smb.areaNumber ram := by
    exact r8_set_ne ram 0x75c 0x760 _ hi1 (by omega) (by decide)
  have hl1 : Smb.levelNumber (ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber ram + 1))) =
      (UInt8.ofNat (Smb.levelNumber ram + 1)).toNat := by
    exact r8_set_eq ram 0x75c _ hi1
  have hw2 : Smb.worldNumber ((ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber ram + 1))).set!
      0x760 (UInt8.ofNat (Smb.areaNumber ram + 1))) = Smb.worldNumber ram := by
    have hsecond : Smb.worldNumber ((ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber ram + 1))).set!
        0x760 (UInt8.ofNat (Smb.areaNumber ram + 1))) =
        Smb.worldNumber (ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber ram + 1))) := by
      exact r8_set_ne _ 0x760 0x75f _ hi2' (by omega) (by decide)
    rw [hsecond]
    exact hw1
  have hl2 : Smb.levelNumber ((ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber ram + 1))).set!
      0x760 (UInt8.ofNat (Smb.areaNumber ram + 1))) = Smb.levelNumber ram + 1 := by
    have hsecond : Smb.levelNumber ((ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber ram + 1))).set!
        0x760 (UInt8.ofNat (Smb.areaNumber ram + 1))) =
        Smb.levelNumber (ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber ram + 1))) := by
      exact r8_set_ne _ 0x760 0x75c _ hi2' (by omega) (by decide)
    rw [hsecond, hl1]
    have hl : Smb.levelNumber ram + 1 < 256 := by omega
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hl]
  have ha2 : Smb.areaNumber ((ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber ram + 1))).set!
      0x760 (UInt8.ofNat (Smb.areaNumber ram + 1))) = Smb.areaNumber ram + 1 := by
    have hsecond : Smb.areaNumber ((ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber ram + 1))).set!
        0x760 (UInt8.ofNat (Smb.areaNumber ram + 1))) =
        (UInt8.ofNat (Smb.areaNumber ram + 1)).toNat := by
      exact r8_set_eq _ 0x760 _ hi2'
    rw [hsecond]
    have ha : Smb.areaNumber ram + 1 < worldSize (Smb.worldNumber ram) := harea'
    have hw : Smb.worldNumber ram < 8 := hwvalid
    have hs : worldSize (Smb.worldNumber ram) ≤ 5 := worldSize_le_five hwvalid
    have ha256 : Smb.areaNumber ram + 1 < 256 := by omega
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha256]
  simp only [ramRouteKey]
  rw [hw2, hl2, ha2]

/-- The two `NextArea` writes form the graph's ordinary flagpole edge. -/
theorem routeStep_nextArea_set (ram : Smb.Ram) (hsize : ram.size = 0x800)
    (hvalid : (ramRouteKey ram).Valid)
    (hlevel : (ramRouteKey ram).level < 3)
    (harea : (ramRouteKey ram).area + 1 < worldSize (ramRouteKey ram).world) :
    RouteStep (ramRouteKey ram)
      (ramRouteKey ((ram.set! 0x75c (UInt8.ofNat (Smb.levelNumber ram + 1))).set!
        0x760 (UInt8.ofNat (Smb.areaNumber ram + 1)))) := by
  right
  refine ⟨⟨⟨Smb.worldNumber ram, Smb.levelNumber ram + 1, Smb.areaNumber ram + 1⟩,
    .flagpole⟩, ?_, ?_⟩
  · simp [routeEdges, ramRouteKey]
    left
    exact ⟨decide_eq_true hlevel, decide_eq_true harea⟩
  · exact (ramRouteKey_nextArea_set ram hsize hvalid hlevel harea).symm

/-- Byte effects of `PlayerEndWorld` (`$846f`, `$8472`, `$8478`): clear area and level,
then increment world.  The castle-level guard is supplied by the caller. -/
theorem ramRouteKey_nextWorld_set (ram : Smb.Ram) (hsize : ram.size = 0x800)
    (hvalid : (ramRouteKey ram).Valid) :
    ramRouteKey (((ram.set! 0x760 0).set! 0x75c 0).set!
      0x75f (UInt8.ofNat (Smb.worldNumber ram + 1))) =
      ⟨Smb.worldNumber ram + 1, 0, 0⟩ := by
  let r1 := ram.set! 0x760 (0 : UInt8)
  let r2 := r1.set! 0x75c (0 : UInt8)
  let r3 := r2.set! 0x75f (UInt8.ofNat (Smb.worldNumber ram + 1))
  have hr1size : r1.size = 0x800 := by
    dsimp [r1]
    simp [ByteArray.size_set!, hsize]
  have hr2size : r2.size = 0x800 := by
    dsimp [r2]
    simp [ByteArray.size_set!, hr1size]
  have ha1 : Smb.areaNumber r1 = 0 := by
    dsimp [r1]
    change Smb.r8 (ram.set! 0x760 0) 0x760 = 0
    rw [r8_set_eq ram 0x760 0 (by omega)]
    rfl
  have hl2 : Smb.levelNumber r2 = 0 := by
    dsimp [r2]
    change Smb.r8 (r1.set! 0x75c 0) 0x75c = 0
    rw [r8_set_eq r1 0x75c 0 (by omega)]
    rfl
  have hw3 : Smb.worldNumber r3 = Smb.worldNumber ram + 1 := by
    dsimp [r3]
    change Smb.r8 (r2.set! 0x75f (UInt8.ofNat (Smb.worldNumber ram + 1))) 0x75f = _
    rw [r8_set_eq r2 0x75f _ (by omega)]
    rw [UInt8.toNat_ofNat']
    have hw : Smb.worldNumber ram < 8 := hvalid.1
    rw [Nat.mod_eq_of_lt (by omega)]
  have ha3 : Smb.areaNumber r3 = 0 := by
    dsimp [r3]
    change Smb.r8 (r2.set! 0x75f (UInt8.ofNat (Smb.worldNumber ram + 1))) 0x760 = _
    rw [r8_set_ne r2 0x75f 0x760 _ (by omega) (by omega) (by decide)]
    dsimp [r2]
    change Smb.r8 (r1.set! 0x75c 0) 0x760 = _
    rw [r8_set_ne r1 0x75c 0x760 _ (by omega) (by omega) (by decide)]
    exact ha1
  have hl3 : Smb.levelNumber r3 = 0 := by
    dsimp [r3]
    change Smb.r8 (r2.set! 0x75f (UInt8.ofNat (Smb.worldNumber ram + 1))) 0x75c = _
    rw [r8_set_ne r2 0x75f 0x75c _ (by omega) (by omega) (by decide)]
    exact hl2
  change ramRouteKey r3 = _
  simp only [ramRouteKey]
  rw [hw3, hl3, ha3]

/-- The three `PlayerEndWorld` writes form the graph's next-world edge. -/
theorem routeStep_nextWorld_set (ram : Smb.Ram) (hsize : ram.size = 0x800)
    (hvalid : (ramRouteKey ram).Valid) (hlevel : (ramRouteKey ram).level = 3)
    (hworld : (ramRouteKey ram).world + 1 < 8) :
    RouteStep (ramRouteKey ram)
      (ramRouteKey (((ram.set! 0x760 0).set! 0x75c 0).set!
        0x75f (UInt8.ofNat (Smb.worldNumber ram + 1)))) := by
  right
  refine ⟨⟨⟨Smb.worldNumber ram + 1, 0, 0⟩, .world⟩, ?_, ?_⟩
  · simp [routeEdges, ramRouteKey]
    right
    left
    change Smb.worldNumber ram + 1 < 8 at hworld
    have hworld' : Smb.worldNumber ram < 7 := by omega
    exact ⟨decide_eq_true hlevel, decide_eq_true hworld'⟩
  · exact (ramRouteKey_nextWorld_set ram hsize hvalid).symm

/-- Byte effect of the non-warp branch of `HandlePipeEntry`: advance the area byte,
leaving world and level unchanged. -/
theorem ramRouteKey_pipe_set (ram : Smb.Ram) (hsize : ram.size = 0x800)
    (hvalid : (ramRouteKey ram).Valid)
    (harea : (ramRouteKey ram).area + 1 < worldSize (ramRouteKey ram).world) :
    ramRouteKey (ram.set! 0x760 (UInt8.ofNat (Smb.areaNumber ram + 1))) =
      ⟨Smb.worldNumber ram, Smb.levelNumber ram, Smb.areaNumber ram + 1⟩ := by
  change Smb.areaNumber ram + 1 < worldSize (Smb.worldNumber ram) at harea
  have hi : 0x760 < ram.size := by omega
  have hw : Smb.worldNumber ram < 8 := hvalid.1
  have hs : worldSize (Smb.worldNumber ram) ≤ 5 := worldSize_le_five hw
  have ha : Smb.areaNumber ram + 1 < 256 := by omega
  have hw' : Smb.worldNumber (ram.set! 0x760 (UInt8.ofNat (Smb.areaNumber ram + 1))) =
      Smb.worldNumber ram := by
    exact r8_set_ne ram 0x760 0x75f _ hi (by omega) (by decide)
  have hl' : Smb.levelNumber (ram.set! 0x760 (UInt8.ofNat (Smb.areaNumber ram + 1))) =
      Smb.levelNumber ram := by
    exact r8_set_ne ram 0x760 0x75c _ hi (by omega) (by decide)
  have ha' : Smb.areaNumber (ram.set! 0x760 (UInt8.ofNat (Smb.areaNumber ram + 1))) =
      Smb.areaNumber ram + 1 := by
    have h := r8_set_eq ram 0x760 (UInt8.ofNat (Smb.areaNumber ram + 1)) hi
    change Smb.r8 (ram.set! 0x760 (UInt8.ofNat (Smb.areaNumber ram + 1))) 0x760 = _
    rw [h, UInt8.toNat_ofNat', Nat.mod_eq_of_lt ha]
  simp only [ramRouteKey]
  rw [hw', hl', ha']

/-- The ordinary pipe write is the graph's `.pipe` edge. -/
theorem routeStep_pipe_set (ram : Smb.Ram) (hsize : ram.size = 0x800)
    (hvalid : (ramRouteKey ram).Valid)
    (harea : (ramRouteKey ram).area + 1 < worldSize (ramRouteKey ram).world) :
    RouteStep (ramRouteKey ram)
      (ramRouteKey (ram.set! 0x760 (UInt8.ofNat (Smb.areaNumber ram + 1)))) := by
  right
  refine ⟨⟨⟨Smb.worldNumber ram, Smb.levelNumber ram, Smb.areaNumber ram + 1⟩,
    .pipe⟩, ?_, ?_⟩
  · change Smb.areaNumber ram + 1 < worldSize (Smb.worldNumber ram) at harea
    simp [routeEdges, ramRouteKey]
    left
    simp [harea]
  · exact (ramRouteKey_pipe_set ram hsize hvalid harea).symm

/-- The three writes in the warp branch of `HandlePipeEntry`, parameterized by the
world byte selected from the ROM-backed warp table. -/
theorem ramRouteKey_world_reset_set (ram : Smb.Ram) (hsize : ram.size = 0x800)
    (newWorld : UInt8) :
    ramRouteKey (((ram.set! 0x75f newWorld).set! 0x760 0).set! 0x75c 0) =
      ⟨newWorld.toNat, 0, 0⟩ := by
  let r1 := ram.set! 0x75f newWorld
  let r2 := r1.set! 0x760 (0 : UInt8)
  let r3 := r2.set! 0x75c (0 : UInt8)
  have hr1size : r1.size = 0x800 := by
    dsimp [r1]
    simp [ByteArray.size_set!, hsize]
  have hr2size : r2.size = 0x800 := by
    dsimp [r2]
    simp [ByteArray.size_set!, hr1size]
  have hw3 : Smb.worldNumber r3 = newWorld.toNat := by
    dsimp [r3]
    change Smb.r8 (r2.set! 0x75c 0) 0x75f = _
    rw [r8_set_ne r2 0x75c 0x75f _ (by omega) (by omega) (by decide)]
    dsimp [r2]
    change Smb.r8 (r1.set! 0x760 0) 0x75f = _
    rw [r8_set_ne r1 0x760 0x75f _ (by omega) (by omega) (by decide)]
    dsimp [r1]
    exact r8_set_eq ram 0x75f newWorld (by omega)
  have ha3 : Smb.areaNumber r3 = 0 := by
    dsimp [r3]
    change Smb.r8 (r2.set! 0x75c 0) 0x760 = _
    rw [r8_set_ne r2 0x75c 0x760 _ (by omega) (by omega) (by decide)]
    dsimp [r2]
    change Smb.r8 (r1.set! 0x760 0) 0x760 = _
    rw [r8_set_eq r1 0x760 0 (by omega)]
    rfl
  have hl3 : Smb.levelNumber r3 = 0 := by
    dsimp [r3]
    change Smb.r8 (r2.set! 0x75c 0) 0x75c = _
    rw [r8_set_eq r2 0x75c 0 (by omega)]
    rfl
  change ramRouteKey r3 = _
  simp only [ramRouteKey]
  rw [hw3, hl3, ha3]

/-- A warp write, together with the ROM pointer/choice alignment, is a graph warp edge.
The alignment hypotheses are deliberately explicit: proving them requires the real
`HandlePipeEntry` guard and the area-pointer invariant. -/
theorem routeStep_warp_set (ram : Smb.Ram) (key : RouteKey) (ptr choice : Nat)
    (newWorld : UInt8) (dest : RouteKey) (hsize : ram.size = 0x800)
    (hchoice : choice < 3) (hram : ramRouteKey ram = key) (hptr : ptr ∈ warpPointers key)
    (hdest : warpDestination key ptr choice = some dest)
    (hworld : newWorld.toNat = dest.world) (hlevel : dest.level = 0) (harea : dest.area = 0) :
    RouteStep (ramRouteKey ram)
      (ramRouteKey (((ram.set! 0x75f newWorld).set! 0x760 0).set! 0x75c 0)) := by
  rw [hram]
  right
  refine ⟨⟨dest, warpKind choice⟩, ?_, ?_⟩
  · have hw : (⟨dest, warpKind choice⟩ : RouteEdge) ∈
        (warpPointers key).flatMap (warpEdgesFrom key) := by
      apply List.mem_flatMap.mpr
      refine ⟨ptr, hptr, ?_⟩
      simp only [warpEdgesFrom, List.mem_filterMap]
      refine ⟨choice, List.mem_range.mpr hchoice, ?_⟩
      simp [hdest]
    simp only [routeEdges, List.mem_append]
    exact Or.inr hw
  · rw [ramRouteKey_world_reset_set ram hsize newWorld]
    cases dest
    simp_all

set_option maxRecDepth 100000 in
/-- A level-reset shape is outside the forward-only graph.  Both keys are valid;
the source has level 2 and area 2, while the destination is the initial level/area.
This is a graph fact motivated by the documented death/restart reset writes, not yet
a theorem that a particular CPU instruction sequence has been reached. -/
theorem routeStep_level_reset_not_edge :
    (⟨0, 2, 2⟩ : RouteKey).Valid ∧ (⟨0, 0, 0⟩ : RouteKey).Valid ∧
      ¬ RouteStep ⟨0, 2, 2⟩ ⟨0, 0, 0⟩ := by
  refine ⟨(mem_routeKeys_iff_valid _).mp (List.contains_iff_mem.mp (by decide)),
    (mem_routeKeys_iff_valid _).mp (List.contains_iff_mem.mp (by decide)), ?_⟩
  intro h
  rcases h with heq | ⟨e, he, hdest⟩
  · cases heq
  · have hany : (routeEdges ⟨0, 2, 2⟩).any (fun e => e.dest == ⟨0, 0, 0⟩) = true := by
      apply List.any_eq_true.mpr
      refine ⟨e, he, ?_⟩
      simp [hdest]
    have hfalse : (routeEdges ⟨0, 2, 2⟩).any (fun e => e.dest == ⟨0, 0, 0⟩) = false := by decide
    rw [hfalse] at hany
    contradiction

/-- A valid predecessor and one candidate route step give a valid successor. -/
theorem routeStep_valid {before after : RouteKey}
    (hbefore : before.Valid) (hstep : RouteStep before after) : after.Valid := by
  rcases hstep with rfl | ⟨e, he, hdest⟩
  · exact hbefore
  · rw [← hdest]
    exact routeEdges_closed ((mem_routeKeys_iff_valid before).mpr hbefore) he

/-- A valid entry key and the one-frame law prove validity of every raw frame key. -/
theorem machineRouteValid_of_stepLaw (entry : Nes)
    (h0 : (machineRouteKey entry).Valid) (hlaw : MachineRouteStepLaw entry) :
    MachineRouteValid entry := by
  intro pads
  induction pads generalizing entry with
  | nil =>
    intro key hk
    have hk' : key = machineRouteKey entry := by
      simpa [machineKeyTrace, machineRams, machineRouteKey] using hk
    simpa [hk'] using h0
  | cons pad pads ih =>
    intro key hk
    have hstep : RouteStep (machineRouteKey entry)
        (machineRouteKey (NesMario.step pad entry)) := by
      exact hlaw [] pad
    have hnext : (machineRouteKey (NesMario.step pad entry)).Valid :=
      routeStep_valid h0 hstep
    have hlawnext : MachineRouteStepLaw (NesMario.step pad entry) := by
      intro qs
      exact hlaw (pad :: qs)
    simp only [machineKeyTrace, machineRams, List.map_cons, List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact h0
    · exact ih (NesMario.step pad entry) hnext hlawnext key hk

/-- The supplied ROM has a valid route key immediately after power-on. -/
theorem smb_power_routeKey_valid : (machineRouteKey smbPowerState).Valid :=
  power_routeKey_valid smb_power

/-- States reachable after the repository's `boot` constructor, including the boot
state itself and every finite controller-input suffix. -/
def BootReachable (rom : ByteArray) (entry : Nes) : Prop :=
  ∃ base, NesMario.boot rom = .ok base ∧ ∃ pads, entry = Endgame.run NesMario.step base pads

/-- The concrete fixed-ROM boot state is reachable by the empty controller suffix. -/
theorem smb_bootReachable : BootReachable smbRom smbBootState := by
  refine ⟨smbBootState, smb_boot, [], ?_⟩
  simp only [Endgame.run, List.foldl]

/-- The intended route domain: a post-boot reachable state with valid table indices.
The step law is separate because it is the remaining game-code preservation proof. -/
def RouteEntryOk (rom : ByteArray) (entry : Nes) : Prop :=
  BootReachable rom entry ∧ (machineRouteKey entry).Valid

/-- Under the intended domain, the step law discharges the complete validity invariant. -/
theorem routeEntryOk_machineRouteValid {rom : ByteArray} {entry : Nes}
    (hentry : RouteEntryOk rom entry) (hlaw : MachineRouteStepLaw entry) :
    MachineRouteValid entry :=
  machineRouteValid_of_stepLaw entry hentry.2 hlaw

end NesMario.Bounds
