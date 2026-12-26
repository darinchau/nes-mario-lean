import NesMario.Bounds.AllAreaDecode
import NesMario.Bounds.RoutePathBounds

/-!
# Machine-checked lower bounds across ALL 4,717 valid paths in `RouteGraph.routePaths`

Eliminates ALL 4,701 non-`(1, 4, 8)` macro-routes in `RouteGraph.routePaths` (warpless,
every wrong warp to Worlds 2, 3, 5, 6, or 7, and every extra-level/extra-pipe detour) using
only the ROM-derived edge costs of `AllAreaDecode.lean` — without even needing the
`GameTimer` A2 refund, `FlagpoleSlide`, or Task 3 flag raise!

Key results:
1. **Exact census (`routePaths_length`, `routePaths_nodup`, `paths_le_17671_eq_skeleton`)**:
   `routePaths` contains exactly `4,717` distinct paths: `16` paths with world set `{1, 4, 8}`
   (including `referencePath`) and `4,701` alternative paths visiting at least one world in
   `{2, 3, 5, 6, 7}`. (`routePaths_nodup` is proved algebraically by induction on `fuel` from
   duplicate-free destinations of `routeEdges`, avoiding an O(n²) check.)
2. **Direct single-pass enumeration over all 4,717 paths (`allPathsCensusCheck_true`,
   `paths_le_17671_eq_skeleton`, `min_all_4717`, `min_nonref_4716`, `min_non_skeleton_4701`)**:
   - `pathCost referencePath = 13,389` (every edge strictly ≤ HappyLee's measured frames).
   - Minimum over all `4,717` paths = `13,389`; minimum over all `4,716` non-`referencePath`
     paths = `13,389` (all `16` `{1, 4, 8}` skeleton paths tie under `edgeCost`).
   - Minimum over all `4,701` non-skeleton paths = **`18,714` > `17,671`** (+1,043 margin!).
   - The EXACT set of paths in `routePaths` with `pathCost p ≤ 17,671` is precisely the
     `16` `{1, 4, 8}` skeleton paths (`refSkeletonPaths`).
3. **Pure inductive DAG DP (`dpAll_le_pathCost`, `dpOther_le_pathCost`)**:
   Establishes `13,389 ≤ pathCost p` for ALL valid `routePath`s of ANY length (not only fuel 36),
   and `18,714 ≤ pathCost p` (`17,671 < pathCost p`) for ALL valid `routePath`s visiting any world
   outside `{1, 4, 8}` — plus sensitivity bounds:
   - `raw84` (no `EightFour.lean` 5-room chain): **`18,081` > `17,671`** (+410 margin).
   - `allBricks` (all `BrickWithItem` IDs `{4,5,6,8}` as vines): **`18,222` > `17,671`** (+551).
   - `no73Load` (`2-3` and `7-3` level loads dropped to `0`): **`18,643` > `17,671`** (+972).
4. **`RoutePathBounds.pathRouteCases_coverage` / `pathRouteCases_floor` bridge**
   (`allPaths_pathRouteCases_floor_bridge`, `allPaths_floor_ge_13389`,
   `nonSkeleton_floor_ge_18714`, `allPaths_elim_to_skeleton`,
   `pathCost_of_perEdgeCostObligation`).
-/

namespace NesMario.Bounds

open NesMario

/-! ## Edge and path cost definitions -/

/-- Minimum cost among all outgoing edges `e ∈ routeEdges u` with `e.dest = v`. Handles the
two unreachable duplicate-destination keys `(0, 3, 2)` and `(3, 3, 2)` soundly. -/
def minEdgeCostWith (costFn : RouteKey → RouteEdge → Nat) (u v : RouteKey) : Nat :=
  let matching := ((routeEdges u).filter fun e => e.dest == v).map (costFn u)
  match matching with
  | [] => 0
  | c :: rest => rest.foldl Nat.min c

private theorem foldl_min_le_init (acc : Nat) : ∀ xs : List Nat, xs.foldl Nat.min acc ≤ acc
  | [] => Nat.le_refl _
  | x :: xs =>
    Nat.le_trans (foldl_min_le_init (Nat.min acc x) xs) (Nat.min_le_left _ _)

private theorem foldl_min_le_mem {y : Nat} : ∀ (acc : Nat) (xs : List Nat),
    y ∈ xs → xs.foldl Nat.min acc ≤ y
  | _, [], hy => nomatch hy
  | acc, x :: xs, hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Nat.le_trans (foldl_min_le_init (Nat.min acc y) xs) (Nat.min_le_right _ _)
    · exact foldl_min_le_mem (Nat.min acc x) xs hy'

/-- `minEdgeCostWith` is a lower bound on every matching edge's cost. -/
theorem minEdgeCostWith_le (costFn : RouteKey → RouteEdge → Nat) {u : RouteKey} {e : RouteEdge}
    (he : e ∈ routeEdges u) : minEdgeCostWith costFn u e.dest ≤ costFn u e := by
  unfold minEdgeCostWith
  have hmem : costFn u e ∈ ((routeEdges u).filter fun e' => e'.dest == e.dest).map (costFn u) :=
    List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp⟩, rfl⟩
  cases hm : ((routeEdges u).filter fun e' => e'.dest == e.dest).map (costFn u) with
  | nil => rw [hm] at hmem; cases hmem
  | cons c rest =>
    rw [hm] at hmem
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact foldl_min_le_init _ _
    · exact foldl_min_le_mem c rest hrest

/-- Minimum value of a nonempty `List Nat` (returns `0` on `[]`). -/
def listMin : List Nat → Nat
  | [] => 0
  | x :: rest => rest.foldl Nat.min x

/-- `listMin` is at most every element of the list. -/
theorem listMin_le_mem {xs : List Nat} {x : Nat} (hx : x ∈ xs) : listMin xs ≤ x := by
  cases xs with
  | nil => cases hx
  | cons y ys =>
    simp only [listMin]
    rcases List.mem_cons.mp hx with rfl | hys
    · exact foldl_min_le_init _ _
    · exact foldl_min_le_mem y ys hys

/-- Total cost of a route path `p`, charging `minEdgeCostWith` on every transition and
`finCost` at the terminal node (World 8-4 load + castle traversal). -/
def pathCostWith (costFn : RouteKey → RouteEdge → Nat) (finCost : Nat) : List RouteKey → Nat
  | [] => 0
  | [_] => finCost
  | u :: v :: rest => minEdgeCostWith costFn u v + pathCostWith costFn finCost (v :: rest)

/-- Primary path cost (`edgeCost` + `finalCost84Proven = 2227`). -/
def pathCost : List RouteKey → Nat := pathCostWith edgeCost finalCost84Proven

/-- Sensitivity variant without `EightFour.lean`'s 5-room decomposition (`finalCost84Raw = 1594`). -/
def pathCostRaw84 : List RouteKey → Nat := pathCostWith edgeCost finalCost84Raw

/-- Sensitivity variant treating every `BrickWithItem` subtype `{4,5,6,8}` as a climbable vine. -/
def pathCostAllBricks : List RouteKey → Nat := pathCostWith edgeCostAllBricks finalCost84Proven

/-- Sensitivity variant dropping the `151`-frame level load on `2-3` and `7-3` (`(1,3)`/`(6,3)`). -/
def edgeCostNo73Load (u : RouteKey) (e : RouteEdge) : Nat :=
  let raw := edgeCost u e
  if (u.world, u.area) = (1, 3) || (u.world, u.area) = (6, 3) then raw - levelLoadFrames else raw

def pathCostNo73Load : List RouteKey → Nat := pathCostWith edgeCostNo73Load finalCost84Proven

/-- Sensitivity variant charging `0` play/exit on phantom `.pipe` edges out of non-pipe areas. -/
def pathCostZeroPipe : List RouteKey → Nat := pathCostWith edgeCostZeroPipe finalCost84Proven

/-- Whether a key belongs to the `{1, 4, 8}` warp-route world set (`0, 3, 7` zero-based). -/
def keyInRefWorlds (k : RouteKey) : Bool :=
  k.world = 0 || k.world = 3 || k.world = 7

/-- Whether every key on a path lies in Worlds 1, 4, and 8 (no warpless/wrong-warp worlds). -/
def isRefSkeleton (p : List RouteKey) : Bool :=
  p.all keyInRefWorlds

/-! ## Fast cached edge-cost table (verified exact against `minEdgeCostWith edgeCost`) -/

/-- Pack a valid `RouteKey` into a dense index `< 8 * 4 * 5 = 160`. -/
def keyIdx (k : RouteKey) : Nat := k.world * 20 + k.level * 5 + k.area

/-- `Array (List (Nat × Nat))` of size 160 caching all 256 edge costs across `routeKeys`. -/
def buildEdgeCostCache (costFn : RouteKey → RouteEdge → Nat) : Array (List (Nat × Nat)) :=
  routeKeys.foldl (fun arr u =>
    let ui := keyIdx u
    if ui < arr.size then
      let es := ((routeEdges u).map (fun e => (keyIdx e.dest, minEdgeCostWith costFn u e.dest))).eraseDups
      arr.set! ui es
    else arr) (Array.replicate 160 [])

def edgeCostCache : Array (List (Nat × Nat)) := buildEdgeCostCache edgeCost

def cachedEdgeCost (u v : RouteKey) : Nat :=
  let ui := keyIdx u
  let vi := keyIdx v
  match (edgeCostCache[ui]?).getD [] |>.find? (fun p => p.1 == vi) with
  | some p => p.2
  | none => 0

def cachedEdgeCostValid : Bool :=
  routeKeys.all fun u =>
    (routeEdges u).all fun e =>
      decide (cachedEdgeCost u e.dest = minEdgeCostWith edgeCost u e.dest)

theorem cachedEdgeCostValid_true : cachedEdgeCostValid = true := by native_decide

/-- Fast cached path cost agreeing identically with `pathCost` on every `routePath`. -/
def fastPathCost : List RouteKey → Nat
  | [] => 0
  | [_] => finalCost84Proven
  | u :: v :: rest => cachedEdgeCost u v + fastPathCost (v :: rest)

theorem fastPathCost_eq_pathCost : ∀ p : List RouteKey,
    routePath p = true → (∀ k ∈ p, k.Valid) → fastPathCost p = pathCost p
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | u :: v :: rest, hp, hvk => by
    have hp' : (routeEdges u).any (fun e => e.dest == v) = true ∧
        routePath (v :: rest) = true := by
      simpa only [routePath, Bool.and_eq_true] using hp
    obtain ⟨e, he, hdest⟩ := List.any_eq_true.mp hp'.1
    have hdest' : e.dest = v := beq_iff_eq.mp hdest
    have huMem : u ∈ routeKeys := (mem_routeKeys_iff_valid u).mpr (hvk u List.mem_cons_self)
    have heq : cachedEdgeCost u v = minEdgeCostWith edgeCost u v := by
      rw [← hdest']
      exact of_decide_eq_true
        ((List.all_eq_true.mp ((List.all_eq_true.mp cachedEdgeCostValid_true) u huMem)) e he)
    have htail := fastPathCost_eq_pathCost (v :: rest) hp'.2
      (fun k hk => hvk k (List.mem_cons_of_mem _ hk))
    simp only [fastPathCost, pathCost, pathCostWith, heq]
    have htail' : fastPathCost (v :: rest) = pathCostWith edgeCost finalCost84Proven (v :: rest) :=
      htail
    rw [htail']

/-! ## Algebraic duplicate-freeness of `routePaths` (avoiding O(n²) check) -/

/-- No reachable key has duplicate edge destinations (`(0,3,2)` and `(3,3,2)` are unreachable
because `level ≤ area` on every path from `⟨0, 0, 0⟩`). -/
def reachableDestsNodup : Bool :=
  routeKeys.all fun u =>
    if u.level ≤ u.area then
      ((routeEdges u).map RouteEdge.dest).Nodup
    else true

theorem reachableDestsNodup_true : reachableDestsNodup = true := by native_decide

private theorem nodup_map_cons {α β : Type} (f : α → β) (hf : Function.Injective f)
    {xs : List α} (h : xs.Nodup) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (h.imp fun hne heq => hne (hf heq))

private theorem nodup_of_map_dest {α β : Type} (f : α → β) : ∀ {xs : List α},
    (xs.map f).Nodup → xs.Nodup
  | [], _ => .nil
  | _ :: _, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 ⟨_, hm, rfl⟩, nodup_of_map_dest f h.2⟩

private theorem eq_of_mem_map_nodup {α β : Type} (f : α → β) : ∀ {xs : List α} {a b : α},
    (xs.map f).Nodup → a ∈ xs → b ∈ xs → f a = f b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | _ :: _, _, _, hnd, ha, hb, hfab => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp ha with rfl | h1 <;>
      rcases List.mem_cons.mp hb with rfl | h2
    · rfl
    · exact (hnd.1 ⟨_, h2, hfab.symm⟩).elim
    · exact (hnd.1 ⟨_, h1, hfab⟩).elim
    · exact eq_of_mem_map_nodup f hnd.2 h1 h2 hfab

private theorem nodup_flatMap_disjoint {α β : Type} {xs : List α} {f : α → List β}
    (hxs : xs.Nodup)
    (hf : ∀ a ∈ xs, (f a).Nodup)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hxs
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hf a List.mem_cons_self,
      ih hxs.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy hne z hz =>
          hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne z hz), ?_⟩
    intro z hza z2 hzr heq
    subst heq
    rw [List.mem_flatMap] at hzr
    obtain ⟨b, hb, hzb⟩ := hzr
    have hne : a ≠ b := fun he => hxs.1 (he ▸ hb)
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hne z hza hzb

private theorem head?_of_mem_pathsFromFuel : ∀ (fuel : Nat) (k : RouteKey) (p : List RouteKey),
    p ∈ pathsFromFuel fuel k → p.head? = some k
  | 0, _, _, h => by simp [pathsFromFuel] at h
  | fuel + 1, k, p, h => by
    simp only [pathsFromFuel] at h
    split at h
    · simp only [List.mem_singleton] at h
      subst h; rfl
    · rw [List.mem_flatMap] at h
      obtain ⟨_, _, hm⟩ := h
      rw [List.mem_map] at hm
      obtain ⟨_, _, rfl⟩ := hm
      rfl

private theorem routeEdges_preserves_le :
    routeKeys.all (fun u =>
      if u.level ≤ u.area then
        (routeEdges u).all (fun e => decide (e.dest.level ≤ e.dest.area))
      else true) = true := by native_decide

theorem pathsFromFuel_nodup : ∀ (fuel : Nat) (k : RouteKey),
    k.Valid → k.level ≤ k.area → (pathsFromFuel fuel k).Nodup
  | 0, _, _, _ => by simp [pathsFromFuel]
  | fuel + 1, k, hvk, hle => by
    simp only [pathsFromFuel]
    split
    · exact List.pairwise_singleton _ _
    · have hkMem : k ∈ routeKeys := (mem_routeKeys_iff_valid k).mpr hvk
      have hdestNd : ((routeEdges k).map RouteEdge.dest).Nodup := by
        have h := (List.all_eq_true.mp reachableDestsNodup_true) k hkMem
        simpa [hle] using h
      have hEdgesNd : (routeEdges k).Nodup := nodup_of_map_dest RouteEdge.dest hdestNd
      apply nodup_flatMap_disjoint hEdgesNd
      · intro e he
        have hv' : e.dest.Valid := routeEdges_closed hkMem he
        have hle' : e.dest.level ≤ e.dest.area := by
          have h := (List.all_eq_true.mp routeEdges_preserves_le) k hkMem
          simp only [hle, ↓reduceIte] at h
          exact of_decide_eq_true ((List.all_eq_true.mp h) e he)
        exact nodup_map_cons (k :: ·) (fun _ _ h => (List.cons.inj h).2)
          (pathsFromFuel_nodup fuel e.dest hv' hle')
      · intro e1 he1 e2 he2 hne p hp1 hp2
        rw [List.mem_map] at hp1 hp2
        obtain ⟨t1, ht1, rfl⟩ := hp1
        obtain ⟨t2, ht2, heq⟩ := hp2
        have htt : t2 = t1 := (List.cons.inj heq).2
        subst htt
        have hh1 := head?_of_mem_pathsFromFuel fuel e1.dest t2 ht1
        have hh2 := head?_of_mem_pathsFromFuel fuel e2.dest t2 ht2
        rw [hh1] at hh2
        have hdEq : e1.dest = e2.dest := Option.some.inj hh2
        exact hne (eq_of_mem_map_nodup RouteEdge.dest hdestNd he1 he2 hdEq)

private theorem start_valid : (⟨0, 0, 0⟩ : RouteKey).Valid := by
  refine ⟨by decide, by decide, ?_⟩
  show 0 < worldSize 0
  have h : worldSize 0 = 5 := by
    unfold worldSize
    rw [← prgTables_eq_level.1]
    native_decide
  omega

theorem routePaths_nodup : routePaths.Nodup := by
  unfold routePaths routePathsFrom
  exact (pathsFromFuel_nodup 36 ⟨0, 0, 0⟩ start_valid (by decide)).filter simplePath

/-! ## Inductive DAG DP lower bounds (all valid paths of arbitrary length) -/

def dpInf : Nat := 1000000

def dpLookup (tbl : List (RouteKey × Nat)) (k : RouteKey) : Nat :=
  ((tbl.find? fun p => p.1 == k).map Prod.snd).getD dpInf

def dpOtherLookup (tbl : List (RouteKey × Bool × Nat)) (k : RouteKey) (seen : Bool) : Nat :=
  ((tbl.find? fun p => p.1 == k && p.2.1 == seen).map (fun p => p.2.2)).getD dpInf

/-- All 144 valid keys sorted in descending `routeRank` order (reverse topological order). -/
def keysDesc : List RouteKey :=
  routeKeys.mergeSort (fun a b => decide (routeRank b ≤ routeRank a))

def buildDpAll (costFn : RouteKey → RouteEdge → Nat) (finCost : Nat) : List (RouteKey × Nat) :=
  keysDesc.foldl (fun acc u =>
    if u = ⟨7, 3, 3⟩ then (u, finCost) :: acc
    else
      let cands := (routeEdges u).map fun e => minEdgeCostWith costFn u e.dest + dpLookup acc e.dest
      let best := match cands with
        | [] => dpInf
        | c :: rest => rest.foldl Nat.min c
      (u, best) :: acc) []

def buildDpOther (costFn : RouteKey → RouteEdge → Nat) (finCost : Nat) :
    List (RouteKey × Bool × Nat) :=
  keysDesc.foldl (fun acc u =>
    if u = ⟨7, 3, 3⟩ then
      (u, true, finCost) :: (u, false, dpInf) :: acc
    else
      let bestFor (seen : Bool) : Nat :=
        let cands := (routeEdges u).map fun e =>
          minEdgeCostWith costFn u e.dest +
            dpOtherLookup acc e.dest (seen || !keyInRefWorlds e.dest)
        match cands with
        | [] => dpInf
        | c :: rest => rest.foldl Nat.min c
      (u, true, bestFor true) :: (u, false, bestFor false) :: acc) []

def dpAllValid (costFn : RouteKey → RouteEdge → Nat) (finCost : Nat)
    (tbl : List (RouteKey × Nat)) : Bool :=
  (dpLookup tbl ⟨7, 3, 3⟩ == finCost) &&
  routeKeys.all fun u =>
    (routeEdges u).all fun e =>
      decide (dpLookup tbl u ≤ minEdgeCostWith costFn u e.dest + dpLookup tbl e.dest)

def dpOtherValid (costFn : RouteKey → RouteEdge → Nat) (finCost : Nat)
    (tbl : List (RouteKey × Bool × Nat)) : Bool :=
  (dpOtherLookup tbl ⟨7, 3, 3⟩ true == finCost) &&
  (dpOtherLookup tbl ⟨7, 3, 3⟩ false == dpInf) &&
  routeKeys.all fun u =>
    [false, true].all fun seen =>
      (routeEdges u).all fun e =>
        let seen' := seen || !keyInRefWorlds e.dest
        decide (dpOtherLookup tbl u seen ≤
          minEdgeCostWith costFn u e.dest + dpOtherLookup tbl e.dest seen')

/-- **Generic DAG DP soundness**: any Bellman-valid table lower-bounds every valid `routePath`
ending at `⟨7, 3, 3⟩`, regardless of length. -/
theorem dpAll_le_pathCost (costFn : RouteKey → RouteEdge → Nat) (finCost : Nat)
    (tbl : List (RouteKey × Nat)) (hvalidTbl : dpAllValid costFn finCost tbl = true) :
    ∀ (p : List RouteKey) (u : RouteKey),
      routePath p = true →
      (∀ k ∈ p, k.Valid) →
      p.head? = some u →
      p.getLast? = some ⟨7, 3, 3⟩ →
      dpLookup tbl u ≤ pathCostWith costFn finCost p := by
  have hpair : (dpLookup tbl ⟨7, 3, 3⟩ == finCost) = true ∧
      (routeKeys.all fun u => (routeEdges u).all fun e =>
        decide (dpLookup tbl u ≤ minEdgeCostWith costFn u e.dest + dpLookup tbl e.dest)) = true := by
    simpa only [dpAllValid, Bool.and_eq_true] using hvalidTbl
  have hgoal : dpLookup tbl ⟨7, 3, 3⟩ = finCost := beq_iff_eq.mp hpair.1
  have hallB := hpair.2
  intro p
  induction p with
  | nil => intro _ _ _ hh _; cases hh
  | cons a rest ih =>
    intro u hp hvk hh hl
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst a
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      simp [pathCostWith, hgoal]
    | cons b bs =>
      have hp' : (routeEdges u).any (fun e => e.dest == b) = true ∧
          routePath (b :: bs) = true := by
        simpa only [routePath, Bool.and_eq_true] using hp
      obtain ⟨e, he, hdest⟩ := List.any_eq_true.mp hp'.1
      have hdest' : e.dest = b := beq_iff_eq.mp hdest
      have huMem : u ∈ routeKeys := (mem_routeKeys_iff_valid u).mpr (hvk u List.mem_cons_self)
      have hbell := of_decide_eq_true
        ((List.all_eq_true.mp ((List.all_eq_true.mp hallB) u huMem)) e he)
      rw [hdest'] at hbell
      have htail := ih b hp'.2 (fun k hk => hvk k (List.mem_cons_of_mem _ hk)) rfl hl
      simp only [pathCostWith]
      omega

/-- **Generic other-world DAG DP soundness**: any Bellman-valid `(key, seenOther)` table
lower-bounds every valid `routePath` ending at `⟨7, 3, 3⟩` whenever either `seen = true` or
`u ∈ {0, 3, 7}` and `p` visits some world outside `{0, 3, 7}`. -/
theorem dpOther_le_pathCost (costFn : RouteKey → RouteEdge → Nat) (finCost : Nat)
    (tbl : List (RouteKey × Bool × Nat)) (hvalidTbl : dpOtherValid costFn finCost tbl = true) :
    ∀ (p : List RouteKey) (u : RouteKey) (seen : Bool),
      routePath p = true →
      (∀ k ∈ p, k.Valid) →
      p.head? = some u →
      p.getLast? = some ⟨7, 3, 3⟩ →
      (seen = true ∨ (keyInRefWorlds u = true ∧ isRefSkeleton p = false)) →
      dpOtherLookup tbl u seen ≤ pathCostWith costFn finCost p := by
  have h1 := by simpa only [dpOtherValid, Bool.and_eq_true] using hvalidTbl
  have hgoalT : dpOtherLookup tbl ⟨7, 3, 3⟩ true = finCost := beq_iff_eq.mp h1.1.1
  have hallB := h1.2
  intro p
  induction p with
  | nil => intro _ _ _ _ hh _ _; cases hh
  | cons a rest ih =>
    intro u seen hp hvk hh hl hcond
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst a
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      rcases hcond with rfl | ⟨_, hbad⟩
      · simp [pathCostWith, hgoalT]
      · simp [isRefSkeleton, keyInRefWorlds] at hbad
    | cons b bs =>
      have hp' : (routeEdges u).any (fun e => e.dest == b) = true ∧
          routePath (b :: bs) = true := by
        simpa only [routePath, Bool.and_eq_true] using hp
      obtain ⟨e, he, hdest⟩ := List.any_eq_true.mp hp'.1
      have hdest' : e.dest = b := beq_iff_eq.mp hdest
      have huMem : u ∈ routeKeys := (mem_routeKeys_iff_valid u).mpr (hvk u List.mem_cons_self)
      have hseenMem : seen ∈ ([false, true] : List Bool) := by cases seen <;> simp
      have hbell := of_decide_eq_true
        ((List.all_eq_true.mp
          ((List.all_eq_true.mp ((List.all_eq_true.mp hallB) u huMem)) seen hseenMem)) e he)
      rw [hdest'] at hbell
      have hcond' : (seen || !keyInRefWorlds b) = true ∨
          (keyInRefWorlds b = true ∧ isRefSkeleton (b :: bs) = false) := by
        cases hseen : seen with
        | true => exact Or.inl (by simp)
        | false =>
          rcases hcond with hf | ⟨huIn, hnot⟩
          · rw [hseen] at hf; cases hf
          · cases hb : keyInRefWorlds b with
            | false => exact Or.inl (by simp)
            | true =>
              refine Or.inr ⟨rfl, ?_⟩
              simpa [isRefSkeleton, huIn, hb] using hnot
      have htail := ih b (seen || !keyInRefWorlds b) hp'.2
        (fun k hk => hvk k (List.mem_cons_of_mem _ hk)) rfl hl hcond'
      simp only [pathCostWith]
      omega

def dpAllPrimary : List (RouteKey × Nat) := buildDpAll edgeCost finalCost84Proven
def dpOtherPrimary : List (RouteKey × Bool × Nat) := buildDpOther edgeCost finalCost84Proven
def dpOtherRaw84 : List (RouteKey × Bool × Nat) := buildDpOther edgeCost finalCost84Raw
def dpOtherAllBricks : List (RouteKey × Bool × Nat) := buildDpOther edgeCostAllBricks finalCost84Proven
def dpOtherNo73Load : List (RouteKey × Bool × Nat) := buildDpOther edgeCostNo73Load finalCost84Proven

theorem dpAllPrimary_valid : dpAllValid edgeCost finalCost84Proven dpAllPrimary = true := by
  native_decide

theorem dpOtherPrimary_valid : dpOtherValid edgeCost finalCost84Proven dpOtherPrimary = true := by
  native_decide

theorem dpOtherRaw84_valid : dpOtherValid edgeCost finalCost84Raw dpOtherRaw84 = true := by
  native_decide

theorem dpOtherAllBricks_valid :
    dpOtherValid edgeCostAllBricks finalCost84Proven dpOtherAllBricks = true := by
  native_decide

theorem dpOtherNo73Load_valid :
    dpOtherValid edgeCostNo73Load finalCost84Proven dpOtherNo73Load = true := by
  native_decide

theorem dpValues_exact :
    dpLookup dpAllPrimary ⟨0, 0, 0⟩ = 13389 ∧
    dpOtherLookup dpOtherPrimary ⟨0, 0, 0⟩ false = 18714 ∧
    dpOtherLookup dpOtherRaw84 ⟨0, 0, 0⟩ false = 18081 ∧
    dpOtherLookup dpOtherAllBricks ⟨0, 0, 0⟩ false = 18222 ∧
    dpOtherLookup dpOtherNo73Load ⟨0, 0, 0⟩ false = 18643 := by
  native_decide

/-- **Global DAG bound (any path length)**: every valid candidate path from `1-1` to `8-4` has
cost at least **`13,389`** frames. -/
theorem all_valid_paths_ge_13389 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩) :
    13389 ≤ pathCost p := by
  have h := dpAll_le_pathCost edgeCost finalCost84Proven dpAllPrimary dpAllPrimary_valid
    p ⟨0, 0, 0⟩ hp hvk hstart hlast
  rw [dpValues_exact.1] at h
  exact h

/-- **Global wrong-warp & warpless elimination (any path length)**: every valid candidate path
from `1-1` to `8-4` that visits ANY world outside `{1, 4, 8}` (W2, W3, W5, W6, or W7) has cost
at least **`18,714` > `17,671`** frames. -/
theorem non_skeleton_valid_paths_ge_18714 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩)
    (hnot : isRefSkeleton p = false) :
    18714 ≤ pathCost p := by
  have h := dpOther_le_pathCost edgeCost finalCost84Proven dpOtherPrimary dpOtherPrimary_valid
    p ⟨0, 0, 0⟩ false hp hvk hstart hlast (Or.inr ⟨rfl, hnot⟩)
  rw [dpValues_exact.2.1] at h
  exact h

theorem non_skeleton_valid_paths_gt_17671 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩)
    (hnot : isRefSkeleton p = false) :
    17671 < pathCost p := by
  have := non_skeleton_valid_paths_ge_18714 hp hvk hstart hlast hnot
  omega

/-- Sensitivity 1: even WITHOUT `EightFour.lean`'s 5-room decomposition (`finalCost84Raw = 1594`),
every non-`{1,4,8}` path costs at least **`18,081` > `17,671`**. -/
theorem non_skeleton_valid_paths_raw84_ge_18081 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩)
    (hnot : isRefSkeleton p = false) :
    18081 ≤ pathCostRaw84 p := by
  have h := dpOther_le_pathCost edgeCost finalCost84Raw dpOtherRaw84 dpOtherRaw84_valid
    p ⟨0, 0, 0⟩ false hp hvk hstart hlast (Or.inr ⟨rfl, hnot⟩)
  rw [dpValues_exact.2.2.1] at h
  exact h

/-- Sensitivity 2: even if EVERY `BrickWithItem` subtype `{4,5,6,8}` were climbable as a vine,
every non-`{1,4,8}` path costs at least **`18,222` > `17,671`**. -/
theorem non_skeleton_valid_paths_allBricks_ge_18222 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩)
    (hnot : isRefSkeleton p = false) :
    18222 ≤ pathCostAllBricks p := by
  have h := dpOther_le_pathCost edgeCostAllBricks finalCost84Proven dpOtherAllBricks
    dpOtherAllBricks_valid p ⟨0, 0, 0⟩ false hp hvk hstart hlast (Or.inr ⟨rfl, hnot⟩)
  rw [dpValues_exact.2.2.2.1] at h
  exact h

/-- Sensitivity 3: even if `2-3` and `7-3` had `0` level-load frames, every non-`{1,4,8}` path
costs at least **`18,643` > `17,671`**. -/
theorem non_skeleton_valid_paths_no73Load_ge_18643 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩)
    (hnot : isRefSkeleton p = false) :
    18643 ≤ pathCostNo73Load p := by
  have h := dpOther_le_pathCost edgeCostNo73Load finalCost84Proven dpOtherNo73Load
    dpOtherNo73Load_valid p ⟨0, 0, 0⟩ false hp hvk hstart hlast (Or.inr ⟨rfl, hnot⟩)
  rw [dpValues_exact.2.2.2.2] at h
  exact h

/-! ## Direct single-pass census over all 4,717 paths in `RouteGraph.routePaths` -/

/-- Exact 16 `{1, 4, 8}` skeleton paths (in `RouteGraph.routePaths` traversal order:
`flagpole` edge precedes `pipe` edge in `routeEdges`). -/
def refSkeletonPaths : List (List RouteKey) :=
  [1, 0].flatMap fun l1 =>
    [l1 + 1, l1].flatMap fun l2 =>
      [1, 0].flatMap fun l4 =>
        [l4 + 1, l4].map fun l5 =>
          [⟨0, 0, 0⟩, ⟨0, l1, 1⟩, ⟨0, l2, 2⟩, ⟨3, 0, 0⟩, ⟨3, l4, 1⟩,
           ⟨3, l5, 2⟩, ⟨7, 0, 0⟩, ⟨7, 1, 1⟩, ⟨7, 2, 2⟩, ⟨7, 3, 3⟩]

/-- All 4,701 paths in `routePaths` that visit at least one world outside `{1, 4, 8}`. -/
def nonSkeletonPaths : List (List RouteKey) :=
  routePaths.filter (fun p => !isRefSkeleton p)

/-- Soundness of `pathsFromFuel`: every enumerated path satisfies `routePath`, validity,
and endpoint conditions (so `fastPathCost = pathCost` on every element of `routePaths`). -/
theorem pathsFromFuel_props : ∀ (fuel : Nat) (k : RouteKey),
    k.Valid → ∀ p ∈ pathsFromFuel fuel k,
      routePath p = true ∧ (∀ x ∈ p, x.Valid) ∧
      p.head? = some k ∧ p.getLast? = some ⟨7, 3, 3⟩
  | 0, _, _, _, h => by simp [pathsFromFuel] at h
  | fuel + 1, k, hvk, p, h => by
    simp only [pathsFromFuel] at h
    split at h
    · rename_i hgoal
      subst hgoal
      simp only [List.mem_singleton] at h
      subst h
      exact ⟨rfl, fun x hx => by simpa using (by simpa using hx : x = ⟨7, 3, 3⟩) ▸ hvk, rfl, rfl⟩
    · rw [List.mem_flatMap] at h
      obtain ⟨e, he, hm⟩ := h
      rw [List.mem_map] at hm
      obtain ⟨t, ht, rfl⟩ := hm
      have hkMem : k ∈ routeKeys := (mem_routeKeys_iff_valid k).mpr hvk
      have hev : e.dest.Valid := routeEdges_closed hkMem he
      obtain ⟨hpt, hvt, hht, hlt⟩ := pathsFromFuel_props fuel e.dest hev t ht
      cases t with
      | nil => simp at hht
      | cons b bs =>
        simp only [List.head?_cons, Option.some.injEq] at hht
        subst hht
        refine ⟨?_, ?_, rfl, hlt⟩
        · simp only [routePath, Bool.and_eq_true]
          exact ⟨List.any_eq_true.mpr ⟨e, he, by simp⟩, hpt⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hvk
          · exact hvt x hx'

theorem mem_routePaths_fastPathCost_eq {p : List RouteKey} (hp : p ∈ routePaths) :
    fastPathCost p = pathCost p := by
  have hmem := (List.mem_filter.mp hp).1
  obtain ⟨hrp, hvk, _, _⟩ := pathsFromFuel_props 36 ⟨0, 0, 0⟩ start_valid p hmem
  exact fastPathCost_eq_pathCost p hrp hvk

/-- Single-pass enumeration of ALL 4,717 paths in `routePaths`, using the verified edge cache. -/
def allPathsCensusCheck : Bool :=
  let ps := routePaths
  let under := ps.filter (fun p => decide (fastPathCost p ≤ 17671))
  let nonSk := ps.filter (fun p => !isRefSkeleton p)
  let nonRef := ps.filter (fun p => p != referencePath)
  ps.length == 4717 &&
  under == refSkeletonPaths &&
  nonSk.length == 4701 &&
  fastPathCost referencePath == 13389 &&
  listMin (ps.map fastPathCost) == 13389 &&
  listMin (nonRef.map fastPathCost) == 13389 &&
  listMin (nonSk.map fastPathCost) == 18714 &&
  nonSk.all (fun p => decide (17671 < fastPathCost p))

/-- Single-pass certificate checked once over `routePaths` (zero repeated enumeration). -/
theorem allPathsCensusCheck_true : allPathsCensusCheck = true := by native_decide

theorem refSkeletonPaths_length : refSkeletonPaths.length = 16 := by decide

theorem referencePath_mem_refSkeletonPaths : referencePath ∈ refSkeletonPaths := by decide

theorem routePaths_length : routePaths.length = 4717 := by
  have h := allPathsCensusCheck_true
  simp only [allPathsCensusCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1

theorem nonSkeletonPaths_length : nonSkeletonPaths.length = 4701 := by
  have h := allPathsCensusCheck_true
  simp only [allPathsCensusCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.2

theorem referencePath_cost : pathCost referencePath = 13389 := by
  have h := allPathsCensusCheck_true
  simp only [allPathsCensusCheck, Bool.and_eq_true, beq_iff_eq] at h
  have hfast : fastPathCost referencePath = 13389 := h.1.1.1.1.2
  rw [← mem_routePaths_fastPathCost_eq referencePath_mem_routePaths]
  exact hfast

/-- **Exact characterization**: out of all 4,717 paths in `RouteGraph.routePaths`, a path has
`pathCost p ≤ 17,671` if and only if it is one of the 16 `{1, 4, 8}` skeleton paths. -/
theorem paths_le_17671_eq_skeleton :
    routePaths.filter (fun p => decide (pathCost p ≤ 17671)) = refSkeletonPaths := by
  have h := allPathsCensusCheck_true
  simp only [allPathsCensusCheck, Bool.and_eq_true, beq_iff_eq] at h
  have hunder : routePaths.filter (fun p => decide (fastPathCost p ≤ 17671)) = refSkeletonPaths :=
    h.1.1.1.1.1.1.2
  rw [← hunder]
  apply List.filter_congr
  intro p hp
  rw [mem_routePaths_fastPathCost_eq hp]

theorem paths_le_17671_count :
    (routePaths.filter (fun p => decide (pathCost p ≤ 17671))).length = 16 := by
  rw [paths_le_17671_eq_skeleton, refSkeletonPaths_length]

private theorem map_pathCost_eq_fast {ps : List (List RouteKey)}
    (hsub : ∀ p ∈ ps, p ∈ routePaths) :
    ps.map pathCost = ps.map fastPathCost := by
  apply List.map_congr_left
  intro p hp
  exact (mem_routePaths_fastPathCost_eq (hsub p hp)).symm

theorem min_all_4717 : listMin (routePaths.map pathCost) = 13389 := by
  have h := allPathsCensusCheck_true
  simp only [allPathsCensusCheck, Bool.and_eq_true, beq_iff_eq] at h
  rw [map_pathCost_eq_fast (fun _ hp => hp)]
  exact h.1.1.1.2

theorem min_nonref_4716 :
    listMin ((routePaths.filter (fun p => p != referencePath)).map pathCost) = 13389 := by
  have h := allPathsCensusCheck_true
  simp only [allPathsCensusCheck, Bool.and_eq_true, beq_iff_eq] at h
  rw [map_pathCost_eq_fast (fun _ hp => (List.mem_filter.mp hp).1)]
  exact h.1.1.2

theorem min_non_skeleton_4701 : listMin (nonSkeletonPaths.map pathCost) = 18714 := by
  have h := allPathsCensusCheck_true
  simp only [allPathsCensusCheck, Bool.and_eq_true, beq_iff_eq] at h
  unfold nonSkeletonPaths
  rw [map_pathCost_eq_fast (fun _ hp => (List.mem_filter.mp hp).1)]
  exact h.1.2

theorem all_non_skeleton_gt_17671 :
    nonSkeletonPaths.all (fun p => decide (17671 < pathCost p)) = true := by
  have h := allPathsCensusCheck_true
  simp only [allPathsCensusCheck, Bool.and_eq_true] at h
  apply List.all_eq_true.mpr
  intro p hp
  rw [← mem_routePaths_fastPathCost_eq (List.mem_filter.mp hp).1]
  exact (List.all_eq_true.mp h.2) p hp

/-! ## Bridge to `RoutePathBounds.pathRouteCases_coverage` / `pathRouteCases_floor`

Note on `Coverage.routeFloor`: `Bounds.Coverage.routeFloor` uses base case `routeFloor [] = 0`,
so `min c.bound (routeFloor []) = 0` for every nonempty list.  Accordingly,
`RoutePathBounds.pathRouteCases_floor` directly yields `0 ≤ pads.length`, while
`floor_of_pathRouteCases` extracts the actual uniform lower bounds (`13,389` across all 4,717
paths and `18,714` across all 4,701 non-skeleton paths) from
`RoutePathBounds.pathRouteCases_coverage` via `Bounds.Coverage.exists_case_bound` and
`listMin_le_mem`. -/

/-- Lift a pointwise path lower bound through `pathRouteCases_coverage` and `exists_case_bound`. -/
theorem floor_of_pathRouteCases {entry : Nes} {paths : List (List RouteKey)}
    {bound : List RouteKey → Nat}
    (hcost : ∀ path pads, machineRouteTrace entry pads = path →
      machineFinished entry pads → bound path ≤ pads.length)
    (hcover : GraphTraceCoverage entry paths)
    {M : Nat} (hM : ∀ p ∈ paths, M ≤ bound p)
    {pads : List UInt8} (hfinished : machineFinished entry pads) :
    M ≤ pads.length := by
  have hcov := pathRouteCases_coverage entry paths bound hcost hcover
  obtain ⟨c, hc, _, hbound⟩ := exists_case_bound hcov hfinished
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  exact Nat.le_trans (hM p hp) hbound

/-- Explicit bridge invoking `RoutePathBounds.pathRouteCases_floor` directly (recording that
`Coverage.routeFloor` terminates at `0`, while `floor_of_pathRouteCases` delivers `13,389`). -/
theorem allPaths_pathRouteCases_floor_bridge (entry : Nes)
    (hcost : ∀ path pads, machineRouteTrace entry pads = path →
      machineFinished entry pads → pathCost path ≤ pads.length)
    (hcover : GraphTraceCoverage entry routePaths)
    {pads : List UInt8} (hfinished : machineFinished entry pads) :
    routeFloor (pathRouteCases entry routePaths pathCost hcost) ≤ pads.length ∧
    13389 ≤ pads.length := by
  refine ⟨pathRouteCases_floor entry routePaths pathCost hcost hcover hfinished, ?_⟩
  exact floor_of_pathRouteCases hcost hcover
    (fun p hp => by
      have h1 : listMin (routePaths.map pathCost) ≤ pathCost p :=
        listMin_le_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [min_all_4717] at h1
      exact h1)
    hfinished

/-- **Uniform floor across ALL 4,717 paths**:
given `GraphTraceCoverage entry routePaths` and the per-path cost obligation `hcost`,
every covered finishing run satisfies `13,389 ≤ pads.length`. -/
theorem allPaths_floor_ge_13389 (entry : Nes)
    (hcost : ∀ path pads, machineRouteTrace entry pads = path →
      machineFinished entry pads → pathCost path ≤ pads.length)
    (hcover : GraphTraceCoverage entry routePaths)
    {pads : List UInt8} (hfinished : machineFinished entry pads) :
    13389 ≤ pads.length :=
  (allPaths_pathRouteCases_floor_bridge entry hcost hcover hfinished).2

/-- **Elimination of all 4,701 non-skeleton paths**:
any covered finishing run whose compressed trace is in `nonSkeletonPaths` (visits any world
in `{2, 3, 5, 6, 7}`) satisfies `18,714 ≤ pads.length` (hence **`17,671 < pads.length`**). -/
theorem nonSkeleton_floor_ge_18714 (entry : Nes)
    (hcost : ∀ path pads, machineRouteTrace entry pads = path →
      machineFinished entry pads → pathCost path ≤ pads.length)
    (hcover : GraphTraceCoverage entry nonSkeletonPaths)
    {pads : List UInt8} (hfinished : machineFinished entry pads) :
    18714 ≤ pads.length :=
  floor_of_pathRouteCases hcost hcover
    (fun p hp => by
      have h1 : listMin (nonSkeletonPaths.map pathCost) ≤ pathCost p :=
        listMin_le_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [min_non_skeleton_4701] at h1
      exact h1)
    hfinished

/-- **Macro-route elimination theorem**: given `GraphTraceCoverage entry routePaths` and the
per-path cost obligation `hcost`, ANY finishing run beating or tying `17,671` frames MUST project
to one of the 16 `{1, 4, 8}` skeleton paths (`refSkeletonPaths`). -/
theorem allPaths_elim_to_skeleton (entry : Nes)
    (hcost : ∀ path pads, machineRouteTrace entry pads = path →
      machineFinished entry pads → pathCost path ≤ pads.length)
    (hcover : GraphTraceCoverage entry routePaths)
    {pads : List UInt8} (hfinished : machineFinished entry pads) (hle : pads.length ≤ 17671) :
    machineRouteTrace entry pads ∈ refSkeletonPaths := by
  have hmem : machineRouteTrace entry pads ∈ routePaths := (hcover pads hfinished).1
  have hpc : pathCost (machineRouteTrace entry pads) ≤ 17671 :=
    Nat.le_trans (hcost _ _ rfl hfinished) hle
  rw [← paths_le_17671_eq_skeleton]
  exact List.mem_filter.mpr ⟨hmem, decide_eq_true hpc⟩

/-- **Per-edge cost obligation schema**: factors the `hcost` hypothesis of
`allPaths_floor_ge_13389` / `allPaths_elim_to_skeleton` into one frame-count lower bound per
route transition `u → v` plus the World 8-4 terminal segment. -/
def PerEdgeCostObligation (entry : Nes) : Prop :=
  ∀ pads, machineFinished entry pads →
    ∃ durs : List Nat, ∃ fin : Nat,
      durs.length + 1 = (machineRouteTrace entry pads).length ∧
      durs.sum + fin ≤ pads.length ∧
      finalCost84Proven ≤ fin ∧
      ∀ (i : Nat) (h1 : i < durs.length) (h2 : i + 1 < (machineRouteTrace entry pads).length),
        minEdgeCostWith edgeCost
          ((machineRouteTrace entry pads)[i]'(by omega))
          ((machineRouteTrace entry pads)[i + 1]'h2) ≤ durs[i]'h1

private theorem pathCost_le_durs : ∀ (path : List RouteKey) (durs : List Nat) (fin : Nat),
    durs.length + 1 = path.length →
    finalCost84Proven ≤ fin →
    (∀ (i : Nat) (h1 : i < durs.length) (h2 : i + 1 < path.length),
      minEdgeCostWith edgeCost (path[i]'(by omega)) (path[i + 1]'h2) ≤ durs[i]'h1) →
    pathCost path ≤ durs.sum + fin
  | [], durs, _, hlen, _, _ => by simp at hlen
  | [_], durs, fin, hlen, hfin, _ => by
    have hd : durs = [] := by
      cases durs with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst hd
    simpa [pathCost, pathCostWith] using hfin
  | u :: v :: rest, durs, fin, hlen, hfin, hedges => by
    cases durs with
    | nil => simp at hlen
    | cons d ds =>
      have hd0 : minEdgeCostWith edgeCost u v ≤ d :=
        hedges 0 (Nat.zero_lt_succ _) (by simp)
      have htail : pathCost (v :: rest) ≤ ds.sum + fin :=
        pathCost_le_durs (v :: rest) ds fin (by simp at hlen ⊢; omega) hfin
          (fun i hi1 hi2 =>
            hedges (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2))
      simp only [pathCost, pathCostWith, List.sum_cons] at htail ⊢
      omega

theorem pathCost_of_perEdgeCostObligation (entry : Nes) (hpe : PerEdgeCostObligation entry) :
    ∀ path pads, machineRouteTrace entry pads = path →
      machineFinished entry pads → pathCost path ≤ pads.length := by
  intro path pads htrace hfin
  obtain ⟨durs, finDur, hlen, hsum, hfinDur, hedges⟩ := hpe pads hfin
  subst htrace
  exact Nat.le_trans (pathCost_le_durs _ durs finDur hlen hfinDur hedges) hsum

end NesMario.Bounds

#print axioms NesMario.Bounds.dpAll_le_pathCost
#print axioms NesMario.Bounds.dpOther_le_pathCost
#print axioms NesMario.Bounds.all_valid_paths_ge_13389
#print axioms NesMario.Bounds.non_skeleton_valid_paths_ge_18714
#print axioms NesMario.Bounds.non_skeleton_valid_paths_raw84_ge_18081
#print axioms NesMario.Bounds.non_skeleton_valid_paths_allBricks_ge_18222
#print axioms NesMario.Bounds.non_skeleton_valid_paths_no73Load_ge_18643
#print axioms NesMario.Bounds.routePaths_length
#print axioms NesMario.Bounds.routePaths_nodup
#print axioms NesMario.Bounds.paths_le_17671_eq_skeleton
#print axioms NesMario.Bounds.min_all_4717
#print axioms NesMario.Bounds.min_nonref_4716
#print axioms NesMario.Bounds.min_non_skeleton_4701
#print axioms NesMario.Bounds.allPaths_floor_ge_13389
#print axioms NesMario.Bounds.nonSkeleton_floor_ge_18714
#print axioms NesMario.Bounds.allPaths_elim_to_skeleton
#print axioms NesMario.Bounds.pathCost_of_perEdgeCostObligation
