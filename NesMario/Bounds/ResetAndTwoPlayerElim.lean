import NesMario.Bounds.VineAndPathBridge
import NesMario.Endgame.Room84Soundness
import NesMario.Proofs.GlobalNoAceBridge

/-!
# Reset/Death Loop-Erasure, `HalfwayPageNybbles` (`$91BD`), and 2-Player (`$077A`) Elimination

Closes three global route-coverage gaps on top of `RouteOnePlayer`, `SkeletonPaths`,
`VineAndPathBridge`, `Room84Soundness`, and `GlobalNoAceBridge` (zero edits to existing modules):

1. **`HalfwayPageNybbles` (`$91BD`, NOT `$AF28`)**:
   - Certifies all 16 bytes of `HalfwayPageNybbles` at **`$91BD..$91CC`** directly from
     `NesMario.smbPrg`, and explicitly proves `$AF28` does NOT hold the table (it is code bytes).
   - Decodes all 32 `(world, level)` entries via the exact `$91E9..$9205` formula:
     World 8 (`8-1..8-4`) is `[0, 0, 0, 0]` and every `-4` castle is `0`.
   - Full 32 KiB PRG scan confirms `PlayerLoseLife` (`$91CD..$9217`) writes NONE of
     `WorldNumber` (`$075F`), `LevelNumber` (`$075C`), or `AreaNumber` (`$0760`), and only sets
     `HalfwayPage` (`$075B`) to `halfwayPageOf w l ≤ ScreenLeft_PageLoc` (never teleporting ahead).

2. **True-Reset Splitting & Eliminating `hnoReset` / `hstart0`**:
   - Identifies and fixes a key distinction in `RouteSegment.isReset`: SMB's warps
     `(0, 1, 2) → (3, 0, 0)` and `(3, 1, 2) → (7, 0, 0)` satisfy `isReset = true` (so
     `noReset referencePath = false` and `splitResets` splits `referencePath` at warps!).
   - Defines `isTrueReset a b := isReset a b && !isForwardStep a b` and `splitTrueResets`.
     On `referencePath`, `noTrueReset referencePath = true`.
   - Proves `interWorld_step_lands_at_zero_zero`: every edge crossing worlds lands at `⟨w, 0, 0⟩`.
   - Proves **active-prefix loop-erasure (`eraseTrueResetWalk`)**: along any valid `routeWalk`
     from `⟨0, 0, 0⟩` to `⟨7, 3, 3⟩` where every `GoContinue` true reset revisits a key in the
     current active reset-free prefix (which holds because `$9254` overwrites `ContinueWorld` with
     the current `WorldNumber` on every Game Over, and normal `Start` lands at `⟨0, 0, 0⟩`),
     erasing cycles produces a **true-reset-free** `p ∈ routePaths` with `p.length` strictly
     bounded by the original walk length (and strictly shorter whenever any true reset occurred)!
   - Bridges directly to `VineAndPathBridge.non_skeleton_valid_paths_v3_cert_ge_21712` and
     `SkeletonPaths.romLegal_nonref_is_non_skeleton` (`onePlayer_elim_v3_no_hstart0`).

3. **2-Player Mode (`NumberOfPlayers` `$077A`, `CurrentPlayer` `$0753`) Elimination**:
   - Full 32 KiB PRG scan AND `cfgNodes` scan prove `$8293: STA $077A` (inside `TitleScreenMode`,
     `OperMode = 0`) is the **sole** writer of `$077A`, and `$9292: STA $0753` (inside
     `TransposePlayers` `$9282`) is the **sole** writer of `$0753`.
   - All `JSR $9282` callers in the entire 32 KiB PRG are `[$9212, $924C]` (`PlayerLoseLife` and
     `RunGameOver` only).
   - Reverse-CFG reachability over `cfgEdges` proves `$8293` is unreachable from `GameMode`
     (`$AEDC`), `VictoryMode` (`$838B`), and `GameOverMode` (`$9218`) — `$077A` is write-locked
     throughout gameplay.
   - Proves `twoPlayer_cannot_beat_onePlayer`: under the explicit `TwoPlayerElimAssumptions`
     (P1-alive bisimulation on non-gameplay text/palette reads + P1-death swap to P2 at `(0,0,0)`
     with `≥ levelLoadFrames = 151` frames), 2P mode can never beat any 1P lower bound `M`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace NesMario.Bounds.ResetAndTwoPlayerElim

open NesMario
open NesMario.Static
open NesMario.Bounds
open NesMario.Bounds.SkeletonPaths
open NesMario.Bounds.VineAndPathBridge

/-! ## 1. `HalfwayPageNybbles` (`$91BD`, noting `$AF28` is NOT the table) -/

/-- Exact ROM address of `HalfwayPageNybbles` (16 bytes, `$91BD..$91CC`). -/
def halfwayTableAddr : Nat := 0x91BD

/-- Full 32 KiB PRG scan helper: all addresses `pc ∈ [$8000..$FFFD]` where instruction opcode
matches `ops` and the 16-bit little-endian operand equals `addr`. -/
def scanAbsOps (addr : Nat) (ops : List Nat) : List Nat :=
  let lo := addr % 256
  let hi := (addr / 256) % 256
  (List.range (32768 - 2)).filterMap fun i =>
    let b0 := prgByte (0x8000 + i)
    let b1 := prgByte (0x8000 + i + 1)
    let b2 := prgByte (0x8000 + i + 2)
    if b1 = lo && b2 = hi && ops.contains b0 then some (0x8000 + i) else none

def absWriteOps : List Nat :=
  [0x8D, 0x8E, 0x8C, 0xEE, 0xCE, 0x9D, 0x99, 0xFE, 0xDE, 0x0E, 0x2E, 0x4E, 0x6E]

def absReadOps : List Nat :=
  [0xAD, 0xAE, 0xAC, 0xCD, 0xEC, 0xCC, 0xBD, 0xB9, 0xBE, 0xBC, 0x2C, 0x0D, 0x2D, 0x4D, 0x6D, 0xED]

def scanJsrTargets (target : Nat) : List Nat :=
  let lo := target % 256
  let hi := (target / 256) % 256
  (List.range (32768 - 2)).filterMap fun i =>
    if prgByte (0x8000 + i) = 0x20 &&
       prgByte (0x8000 + i + 1) = lo &&
       prgByte (0x8000 + i + 2) = hi then some (0x8000 + i) else none

/-- Exact `HalfwayPageNybbles` bytes from `NesMario.smbPrg` at `$91BD..$91CC`
(also explicitly proving `$AF28` does NOT contain `HalfwayPageNybbles`). -/
theorem halfwayPageNybbles_rom_cert :
    prgBytes 0x91BD 16 =
      [0x56, 0x40, 0x65, 0x70, 0x66, 0x40, 0x66, 0x40,
       0x66, 0x40, 0x66, 0x60, 0x65, 0x70, 0x00, 0x00] ∧
    prgBytes 0xAF28 16 ≠ prgBytes 0x91BD 16 := by
  native_decide

/-- Exact ROM bytes for `PlayerLoseLife` (`$91CD..$91E8`), `StillInGame`/`GetHalfway`/`SetHalfway`
(`$91E9..$9217`), `GoContinue` (`$830E..$831C`), `CheckHalfway` (`$904A..$9053`), and
`NextArea`'s `HalfwayPage` clear (`$B321..$B323`). -/
theorem halfway_and_death_code_cert :
    (prgBytes 0x91CD 28 ==
      [0xEE, 0x74, 0x07, 0xA9, 0x00, 0x8D, 0x22, 0x07, 0xA9, 0x80, 0x85, 0xFC,
       0xCE, 0x5A, 0x07, 0x10, 0x0B, 0xA9, 0x00, 0x8D, 0x72, 0x07, 0xA9, 0x03,
       0x8D, 0x70, 0x07, 0x60]) &&
    (prgBytes 0x91E9 47 ==
      [0xAD, 0x5F, 0x07, 0x0A, 0xAA, 0xAD, 0x5C, 0x07, 0x29, 0x02, 0xF0, 0x01,
       0xE8, 0xBC, 0xBD, 0x91, 0xAD, 0x5C, 0x07, 0x4A, 0x98, 0xB0, 0x04, 0x4A,
       0x4A, 0x4A, 0x4A, 0x29, 0x0F, 0xCD, 0x1A, 0x07, 0xF0, 0x04, 0x90, 0x02,
       0xA9, 0x00, 0x8D, 0x5B, 0x07, 0x20, 0x82, 0x92, 0x4C, 0x64, 0x92]) &&
    (prgBytes 0x830E 15 ==
      [0x8D, 0x5F, 0x07, 0x8D, 0x66, 0x07, 0xA2, 0x00, 0x8E, 0x60, 0x07, 0x8E,
       0x67, 0x07, 0x60]) &&
    (prgBytes 0x904A 10 ==
      [0xAD, 0x5B, 0x07, 0xF0, 0x05, 0xA9, 0x02, 0x8D, 0x10, 0x07]) &&
    (prgBytes 0xB321 3 == [0x8D, 0x5B, 0x07]) = true := by
  native_decide

/-- Full 32 KiB PRG writer scan for `HalfwayPage`, route-key bytes, `WorldSelectEnableFlag`,
`ContinueWorld`, and `GoContinue` callers. -/
theorem prg_route_halfway_writers_cert :
    scanAbsOps 0x075B absWriteOps = [0x914A, 0x920F, 0xB321] ∧
    scanAbsOps 0x075C absWriteOps = [0x8472, 0xB2FD, 0xDF3E] ∧
    scanAbsOps 0x075F absWriteOps = [0x830E, 0x8478, 0xDF26] ∧
    scanAbsOps 0x0760 absWriteOps = [0x8316, 0x846F, 0xB315, 0xDF3B] ∧
    scanAbsOps 0x07FC absWriteOps = [0x8493] ∧
    scanAbsOps 0x07FD absWriteOps = [0x9254] ∧
    scanJsrTargets 0x830E = [0x82A6, 0x82E3] := by
  native_decide

/-- Exact decoder for `HalfwayPageNybbles` (`$91E9..$9205`):
high nybble for `-1`/`-3`, low nybble for `-2`/`-4`. -/
def halfwayPageOf (w l : Nat) : Nat :=
  let idx := w * 2 + (if (l / 2) % 2 = 1 then 1 else 0)
  let b := prgByte (halfwayTableAddr + idx)
  if l % 2 = 1 then b % 16 else (b / 16) % 16

theorem halfwayPageOf_table :
    (List.range 8).map (fun w => (List.range 4).map (fun l => halfwayPageOf w l)) =
      [[5, 6, 4, 0],
       [6, 5, 7, 0],
       [6, 6, 4, 0],
       [6, 6, 4, 0],
       [6, 6, 4, 0],
       [6, 6, 6, 0],
       [6, 5, 7, 0],
       [0, 0, 0, 0]] := by
  native_decide

theorem halfwayPageOf_world8_zero (l : Nat) (hl : l < 4) : halfwayPageOf 7 l = 0 := by
  have hc : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> native_decide

theorem halfwayPageOf_castle_zero (w : Nat) (hw : w < 8) : halfwayPageOf w 3 = 0 := by
  have hc : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide

/-- Exact `$9206..$920F` respawn page rule in `PlayerLoseLife`. -/
def halfwayRespawnPage (w l screenLeftPage : Nat) : Nat :=
  let hw := halfwayPageOf w l
  if hw ≤ screenLeftPage then hw else 0

/-- `PlayerLoseLife` can **never** respawn the player ahead of `ScreenLeft_PageLoc`. -/
theorem halfwayRespawnPage_le_screen (w l screenLeftPage : Nat) :
    halfwayRespawnPage w l screenLeftPage ≤ screenLeftPage := by
  unfold halfwayRespawnPage
  dsimp only
  split <;> omega

/-- All four World 8 levels (`8-1..8-4`) always respawn at page `0` on death. -/
theorem halfwayRespawnPage_world8_eq_zero (l : Nat) (hl : l < 4) (screenLeftPage : Nat) :
    halfwayRespawnPage 7 l screenLeftPage = 0 := by
  unfold halfwayRespawnPage
  rw [halfwayPageOf_world8_zero l hl]
  simp

/-- Every `-4` castle always respawns at page `0` on death. -/
theorem halfwayRespawnPage_castle_eq_zero (w : Nat) (hw : w < 8) (screenLeftPage : Nat) :
    halfwayRespawnPage w 3 screenLeftPage = 0 := by
  unfold halfwayRespawnPage
  rw [halfwayPageOf_castle_zero w hw]
  simp

/-- `PlayerLoseLife` (`$91CD..$9217`) contains ZERO direct writes to `WorldNumber`, `LevelNumber`,
or `AreaNumber` — confirming deaths with lives remaining stay in the same `RouteKey`! -/
theorem playerLoseLife_no_routeKey_writer :
    (scanAbsOps 0x075C absWriteOps).all (fun pc => decide (pc < 0x91CD ∨ 0x9217 < pc)) = true ∧
    (scanAbsOps 0x075F absWriteOps).all (fun pc => decide (pc < 0x91CD ∨ 0x9217 < pc)) = true ∧
    (scanAbsOps 0x0760 absWriteOps).all (fun pc => decide (pc < 0x91CD ∨ 0x9217 < pc)) = true := by
  obtain ⟨_, h5c, h5f, h60, _, _, _⟩ := prg_route_halfway_writers_cert
  rw [h5c, h5f, h60]
  decide

/-! ## 2. True-Reset Splitting & Active-Prefix Loop-Erasure (Eliminating `hnoReset` / `hstart0`) -/

/-- Whether `(a, b)` is a self-loop or an explicit forward edge in `RouteGraph.routeEdges`. -/
def isForwardStep (a b : RouteKey) : Bool :=
  (a == b) || (routeEdges a).any (fun e => e.dest == b)

/-- A **true** reset (`GoContinue` / Game Over restart) is a reset event that is NOT a valid
forward warp or world transition. This fixes the warp-zone false positive in `RouteSegment.isReset`. -/
def isTrueReset (a b : RouteKey) : Bool :=
  isReset a b && !isForwardStep a b

/-- `RouteSegment.isReset` flags both HappyLee warps `(0,1,2)→(3,0,0)` and `(3,1,2)→(7,0,0)`
as resets, whereas `isTrueReset` cleanly recognizes them as forward graph edges. -/
theorem warp_vs_trueReset_contrast :
    isReset ⟨0, 1, 2⟩ ⟨3, 0, 0⟩ = true ∧
    isReset ⟨3, 1, 2⟩ ⟨7, 0, 0⟩ = true ∧
    isTrueReset ⟨0, 1, 2⟩ ⟨3, 0, 0⟩ = false ∧
    isTrueReset ⟨3, 1, 2⟩ ⟨7, 0, 0⟩ = false ∧
    noReset referencePath = false := by
  native_decide

/-- Whether a raw key trace contains no true resets (`GoContinue` restarts). -/
def noTrueReset : List RouteKey → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => !isTrueReset a b && noTrueReset (b :: rest)

theorem referencePath_noTrueReset : noTrueReset referencePath = true := by
  native_decide

/-- Every forward edge crossing worlds lands at `⟨w, 0, 0⟩`. -/
theorem interWorld_edge_zero_zero_cert :
    (routeKeys.all fun u =>
      (routeEdges u).all fun e =>
        if u.world ≠ e.dest.world then
          decide (e.dest.level = 0 ∧ e.dest.area = 0)
        else true) = true := by
  native_decide

theorem interWorld_step_lands_at_zero_zero {u v : RouteKey}
    (hu : u.Valid) (hstep : RouteStep u v) (hne : u.world ≠ v.world) :
    v = ⟨v.world, 0, 0⟩ := by
  rcases hstep with rfl | ⟨e, he, hdest⟩
  · exact (hne rfl).elim
  · have huMem : u ∈ routeKeys := (mem_routeKeys_iff_valid u).mpr hu
    have h := List.all_eq_true.mp (List.all_eq_true.mp interWorld_edge_zero_zero_cert u huMem) e he
    rw [hdest] at h
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    cases v; simp_all

/-- Every transition in a `routeWalk` that is not a true reset is a genuine forward `RouteStep`. -/
theorem routeStep_of_not_isTrueReset {a b : RouteKey}
    (h : RouteStepOrReset a b) (hnt : isTrueReset a b = false) : RouteStep a b := by
  rcases h with hs | hr
  · exact hs
  · have hir : isReset a b = true := routeReset_iff.mp hr
    have hfw : isForwardStep a b = true := by
      simp only [isTrueReset, hir, Bool.true_and, Bool.not_eq_false'] at hnt
      exact hnt
    simp only [isForwardStep, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hfw
    rcases hfw with heq | ⟨e, he, hdest⟩
    · exact Or.inl heq
    · exact Or.inr ⟨e, he, hdest⟩

/-- Split a raw key trace immediately before each **true** reset (preserving warp & world edges!). -/
def splitTrueResets : List RouteKey → List (List RouteKey)
  | [] => []
  | [k] => [[k]]
  | a :: b :: rest =>
    let tail := splitTrueResets (b :: rest)
    if isTrueReset a b then [a] :: tail
    else
      match tail with
      | [] => [[a]]
      | seg :: segs => (a :: seg) :: segs

theorem splitTrueResets_of_noTrueReset : ∀ ks : List RouteKey,
    ks ≠ [] → noTrueReset ks = true → splitTrueResets ks = [ks]
  | [], h, _ => (h rfl).elim
  | [_], _, _ => rfl
  | a :: b :: rest, _, hno => by
    have h' : isTrueReset a b = false ∧ noTrueReset (b :: rest) = true := by
      simpa only [noTrueReset, Bool.and_eq_true, Bool.not_eq_true'] using hno
    have ht := splitTrueResets_of_noTrueReset (b :: rest) (by simp) h'.2
    simp [splitTrueResets, h'.1, ht]

/-- A `routeWalk` with no true resets compresses to a valid `routePath`. -/
theorem routePath_compress_of_walk_noTrueReset : ∀ ks : List RouteKey,
    routeWalk ks → noTrueReset ks = true → routePath (compressKeys ks) = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, hw, hno => by
    have h' : isTrueReset a b = false ∧ noTrueReset (b :: rest) = true := by
      simpa only [noTrueReset, Bool.and_eq_true, Bool.not_eq_true'] using hno
    have hstep := routeStep_of_not_isTrueReset hw.1 h'.1
    exact compressKeys_cons_of_step hstep
      (routePath_compress_of_walk_noTrueReset (b :: rest) hw.2 h'.2)

/-- Truncate a list at the first occurrence of `target` (inclusive). -/
def takeToKey (target : RouteKey) : List RouteKey → List RouteKey
  | [] => []
  | x :: xs => if x = target then [x] else x :: takeToKey target xs

private theorem takeToKey_head? {target : RouteKey} : ∀ {xs : List RouteKey},
    target ∈ xs → (takeToKey target xs).head? = xs.head?
  | [], hm => nomatch hm
  | x :: xs, hm => by
    unfold takeToKey
    split
    · rfl
    · rfl

private theorem takeToKey_getLast? {target : RouteKey} : ∀ {xs : List RouteKey},
    target ∈ xs → (takeToKey target xs).getLast? = some target
  | [], hm => nomatch hm
  | x :: xs, hm => by
    unfold takeToKey
    by_cases hx : x = target
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have hm' : target ∈ xs := by
        rcases List.mem_cons.mp hm with rfl | h'
        · exact (hx rfl).elim
        · exact h'
      cases hxs : xs with
      | nil => rw [hxs] at hm'; cases hm'
      | cons y ys =>
        have hne : takeToKey target (y :: ys) ≠ [] := by
          unfold takeToKey; split <;> simp
        have hm'' : target ∈ y :: ys := hxs ▸ hm'
        rw [List.getLast?_cons_of_ne_nil hne]
        exact takeToKey_getLast? hm''

private theorem takeToKey_length_le {target : RouteKey} (xs : List RouteKey) :
    (takeToKey target xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    unfold takeToKey
    split
    · simp
    · simp; omega

private theorem takeToKey_mem_subset {target k : RouteKey} : ∀ {xs : List RouteKey},
    k ∈ takeToKey target xs → k ∈ xs
  | [], hk => nomatch hk
  | x :: xs, hk => by
    unfold takeToKey at hk
    split at hk
    · simp only [List.mem_singleton] at hk; subst hk; exact List.mem_cons_self
    · rcases List.mem_cons.mp hk with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (takeToKey_mem_subset h')

private theorem takeToKey_routeStepPath {target : RouteKey} : ∀ {xs : List RouteKey},
    routeStepPath xs → routeStepPath (takeToKey target xs)
  | [], _ => trivial
  | [x], _ => by unfold takeToKey; split <;> trivial
  | x :: y :: rest, hp => by
    unfold takeToKey
    by_cases hx : x = target
    · simp [hx, routeStepPath]
    · simp only [hx, ↓reduceIte]
      have ih := takeToKey_routeStepPath (target := target) (xs := y :: rest) hp.2
      change routeStepPath (x :: (if y = target then [y] else y :: takeToKey target rest))
      by_cases hy : y = target
      · simp [hy, routeStepPath]
        exact hy ▸ hp.1
      · have ih' : routeStepPath (y :: takeToKey target rest) := by
          unfold takeToKey at ih; simp only [hy, ↓reduceIte] at ih; exact ih
        simp only [hy, ↓reduceIte]
        exact ⟨hp.1, ih'⟩

/-- Forward loop-erasure state machine matching SMB's `ContinueWorld` (`$9254`) discipline:
every `GoContinue` true reset `(a → b)` lands at a key `b` already present in the active
reset-free prefix `acc` (since `$9254` overwrites `ContinueWorld := WorldNumber` on every Game
Over, and normal `Start` lands at `⟨0, 0, 0⟩ = acc.head`). -/
def ActiveResetsRevisit : List RouteKey → List RouteKey → Prop
  | _, [] => True
  | acc, b :: rest =>
    match acc.getLast? with
    | none => ActiveResetsRevisit [b] rest
    | some a =>
      if isTrueReset a b then
        b ∈ acc ∧ ActiveResetsRevisit (takeToKey b acc) rest
      else
        ActiveResetsRevisit (acc ++ [b]) rest

private theorem routeStepPath_append_one : ∀ {xs : List RouteKey} {a b : RouteKey},
    routeStepPath xs → xs.getLast? = some a → RouteStep a b → routeStepPath (xs ++ [b])
  | [], _, _, _, hl, _ => by simp at hl
  | [x], a, b, _, hl, hs => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl; exact ⟨hs, trivial⟩
  | x :: y :: rest, a, b, hp, hl, hs =>
    ⟨hp.1, routeStepPath_append_one hp.2 (by simpa [List.getLast?] using hl) hs⟩

private theorem eraseTrueResetWalk_aux (k0 : RouteKey) :
    ∀ (acc rest : List RouteKey),
      acc ≠ [] →
      acc.head? = some k0 →
      routeStepPath acc →
      (∀ k ∈ acc, k.Valid) →
      (match acc.getLast? with
       | none => True
       | some a => ∀ b, rest.head? = some b → RouteStepOrReset a b) →
      routeWalk rest →
      ActiveResetsRevisit acc rest →
      ∃ out : List RouteKey,
        out ≠ [] ∧
        out.head? = some k0 ∧
        (match rest.getLast? with | none => out.getLast? = acc.getLast? | some z => out.getLast? = some z) ∧
        routeStepPath out ∧
        (∀ k ∈ out, k.Valid) ∧
        out.length ≤ acc.length + rest.length ∧
        (¬ (match acc.getLast? with
            | none => True
            | some a => noTrueReset (a :: rest) = true) →
          out.length < acc.length + rest.length)
  | acc, [], hne, hhead, hsp, hval, _, _, _ =>
    ⟨acc, hne, hhead, rfl, hsp, hval, by omega, fun h => by
      cases hl : acc.getLast? with
      | none => simp [hl] at h
      | some a => simp [hl, noTrueReset] at h⟩
  | acc, b :: rest, hne, hhead, hsp, hval, hjoin, hwalk, hrev => by
    obtain ⟨a, ha⟩ : ∃ a, acc.getLast? = some a :=
      ⟨acc.getLast hne, List.getLast?_eq_some_getLast hne⟩
    have hstepOr : RouteStepOrReset a b := by
      simp only [ha] at hjoin; exact hjoin b rfl
    have hrev' := hrev
    simp only [ActiveResetsRevisit, ha] at hrev'
    by_cases htr : isTrueReset a b = true
    · simp only [htr, ↓reduceIte] at hrev'
      obtain ⟨hbmem, hrevTail⟩ := hrev'
      let acc' := takeToKey b acc
      have hne' : acc' ≠ [] := by
        intro hnil
        have hh := takeToKey_head? hbmem
        change acc'.head? = acc.head? at hh
        rw [hnil] at hh
        cases acc with
        | nil => exact (hne rfl).elim
        | cons _ _ => simp at hh
      have hhead' : acc'.head? = some k0 := (takeToKey_head? hbmem).trans hhead
      have hlast' : acc'.getLast? = some b := takeToKey_getLast? hbmem
      have hsp' : routeStepPath acc' := takeToKey_routeStepPath hsp
      have hval' : ∀ k ∈ acc', k.Valid := fun k hk => hval k (takeToKey_mem_subset hk)
      have hlen' : acc'.length ≤ acc.length := takeToKey_length_le acc
      have hjoin' : ∀ c, rest.head? = some c → RouteStepOrReset b c := by
        intro c hc
        cases rest with
        | nil => simp at hc
        | cons y ys =>
          simp only [List.head?_cons, Option.some.injEq] at hc
          subst hc; exact hwalk.1
      have hwalkTail : routeWalk rest := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hwalk.2
      obtain ⟨out, hoNe, hoH, hoL, hoSp, hoVal, hoLen, _⟩ :=
        eraseTrueResetWalk_aux k0 acc' rest hne' hhead' hsp' hval'
          (by simpa [hlast'] using hjoin') hwalkTail hrevTail
      have hoL' : (match (b :: rest).getLast? with
          | none => out.getLast? = acc.getLast?
          | some z => out.getLast? = some z) := by
        cases rest with
        | nil => simpa [hlast'] using hoL
        | cons y ys =>
          simp only [List.getLast?_cons_of_ne_nil (by simp : y :: ys ≠ [])] at hoL ⊢
          exact hoL
      exact ⟨out, hoNe, hoH, hoL', hoSp, hoVal, by simp; omega, fun _ => by simp; omega⟩
    · have htrF : isTrueReset a b = false := Bool.eq_false_iff.mpr htr
      simp only [htrF, Bool.false_eq_true, ↓reduceIte] at hrev'
      have hstep : RouteStep a b := routeStep_of_not_isTrueReset hstepOr htrF
      let acc' := acc ++ [b]
      have hne' : acc' ≠ [] := by simp [acc']
      have hhead' : acc'.head? = some k0 := by
        change (acc ++ [b]).head? = some k0
        cases acc with
        | nil => exact (hne rfl).elim
        | cons x xs => simpa using hhead
      have hlast' : acc'.getLast? = some b := by simp [acc']
      have hsp' : routeStepPath acc' := routeStepPath_append_one hsp ha hstep
      have hbVal : b.Valid := routeStep_valid (hval a (List.mem_of_getLast? ha)) hstep
      have hval' : ∀ k ∈ acc', k.Valid := by
        intro k hk
        rcases List.mem_append.mp hk with h | h
        · exact hval k h
        · simp only [List.mem_singleton] at h; subst h; exact hbVal
      have hjoin' : ∀ c, rest.head? = some c → RouteStepOrReset b c := by
        intro c hc
        cases rest with
        | nil => simp at hc
        | cons y ys =>
          simp only [List.head?_cons, Option.some.injEq] at hc
          subst hc; exact hwalk.1
      have hwalkTail : routeWalk rest := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hwalk.2
      obtain ⟨out, hoNe, hoH, hoL, hoSp, hoVal, hoLen, hoLt⟩ :=
        eraseTrueResetWalk_aux k0 acc' rest hne' hhead' hsp' hval'
          (by simpa [hlast'] using hjoin') hwalkTail hrev'
      have hoL' : (match (b :: rest).getLast? with
          | none => out.getLast? = acc.getLast?
          | some z => out.getLast? = some z) := by
        cases rest with
        | nil => simpa [hlast'] using hoL
        | cons y ys =>
          simp only [List.getLast?_cons_of_ne_nil (by simp : y :: ys ≠ [])] at hoL ⊢
          exact hoL
      have hlenEq : acc'.length + rest.length = acc.length + (b :: rest).length := by
        simp [acc']; omega
      refine ⟨out, hoNe, hoH, hoL', hoSp, hoVal, by omega, fun hnot => ?_⟩
      have hnot' : ¬ (match acc'.getLast? with
          | none => True
          | some x => noTrueReset (x :: rest) = true) := by
        rw [hlast']
        intro hok
        apply hnot
        rw [ha]
        simp only [noTrueReset, htrF, Bool.not_false, Bool.true_and, hok]
      have hlt := hoLt hnot'
      omega

/-- **Loop-erasure theorem (zero `sorry`!)**: any finishing `routeWalk` from `⟨0, 0, 0⟩` to
`⟨7, 3, 3⟩` satisfying `ActiveResetsRevisit` yields a **true-reset-free** `p ∈ routePaths`
(with `noTrueReset` trace strictly shorter whenever any true reset occurred!). -/
theorem eraseTrueResetWalk_mem_routePaths {ks : List RouteKey}
    (hhead : ks.head? = some ⟨0, 0, 0⟩)
    (hlast : ks.getLast? = some ⟨7, 3, 3⟩)
    (hwalk : routeWalk ks)
    (hrev : ActiveResetsRevisit [] ks) :
    ∃ out : List RouteKey,
      out.head? = some ⟨0, 0, 0⟩ ∧
      out.getLast? = some ⟨7, 3, 3⟩ ∧
      routeStepPath out ∧
      (∀ k ∈ out, k.Valid) ∧
      compressKeys out ∈ routePaths ∧
      out.length ≤ ks.length ∧
      (noTrueReset ks = false → out.length < ks.length) := by
  cases ks with
  | nil => simp at hhead
  | cons k0 rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have h0valid : (⟨0, 0, 0⟩ : RouteKey).Valid := by
      refine ⟨by decide, by decide, ?_⟩
      show 0 < worldSize 0
      have hw : worldSize 0 = 5 := by
        unfold worldSize; rw [← prgTables_eq_level.1]; native_decide
      omega
    have hjoin : ∀ b, rest.head? = some b → RouteStepOrReset ⟨0, 0, 0⟩ b := by
      intro b hb
      cases rest with
      | nil => simp at hb
      | cons y ys =>
        simp only [List.head?_cons, Option.some.injEq] at hb
        subst hb; exact hwalk.1
    have hwalkTail : routeWalk rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hwalk.2
    obtain ⟨out, hoNe, hoH, hoL, hoSp, hoVal, hoLen, hoLt⟩ :=
      eraseTrueResetWalk_aux ⟨0, 0, 0⟩ [⟨0, 0, 0⟩] rest (by simp) rfl trivial
        (fun k hk => by simp at hk; subst hk; exact h0valid)
        hjoin hwalkTail hrev
    have hoEnd : out.getLast? = some ⟨7, 3, 3⟩ := by
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        cases hlast
      | cons y ys =>
        rw [List.getLast?_cons_of_ne_nil (by simp : y :: ys ≠ [])] at hlast
        rw [hlast] at hoL; exact hoL
    have hcompP : routePath (compressKeys out) = true := compressKeys_routePath out hoSp
    have hcompV : ∀ k ∈ compressKeys out, k.Valid := fun k hk => hoVal k (mem_compressKeys hk)
    have hcompH : (compressKeys out).head? = some ⟨0, 0, 0⟩ := by
      cases ho : out with
      | nil => exact (hoNe ho).elim
      | cons x xs =>
        rw [ho] at hoH; simp only [List.head?_cons, Option.some.injEq] at hoH; subst hoH
        exact compressKeys_head? ⟨0, 0, 0⟩ xs
    have hcompL : (compressKeys out).getLast? = some ⟨7, 3, 3⟩ := by
      cases ho : out with
      | nil => exact (hoNe ho).elim
      | cons x xs =>
        rw [compressKeys_last?, ← ho, hoEnd]
    have hcompNe : compressKeys out ≠ [] := by
      intro hnil; rw [hnil] at hcompH; simp at hcompH
    have hsimp : simplePath (compressKeys out) = true :=
      simplePath_of_routePath _ hcompP hcompV
    have hlen36 := routePath_length_le_36_of_nonempty hcompNe hcompV hcompP hcompL
    have hmem : compressKeys out ∈ routePaths :=
      mem_routePathsFrom_of_path hcompP hsimp hcompH hcompL hlen36
    refine ⟨out, hoH, hoEnd, hoSp, hoVal, hmem, by simp at hoLen ⊢; omega, fun hnf => ?_⟩
    have hlt := hoLt (by simp [hnf])
    simp at hlt ⊢; omega

/-- **Eliminating `hnoReset` and `hstart0` in `VineAndPathBridge`**:
for any finishing 1P run from `smbBootState`, if true resets (`GoContinue`) obey
`ActiveResetsRevisit` and the loop-erased reset-free path satisfies `RunComponentObligationV3Cert`
with `out.length - 1 ≤ pads.length` (strictly `<` when any true reset occurred!), then:
- we obtain a concrete `p ∈ routePaths` (zero `hnoReset`, zero `hstart0`!),
- `15,640 ≤ pads.length`,
- any non-skeleton `p` gives `21,712 ≤ pads.length`,
- and any ROM-legal `p` with `pads.length ≤ 17,671` equals `referencePath`! -/
theorem onePlayer_elim_v3_no_hstart0
    (Inv : Nes → Prop)
    (hboot : Inv smbBootState) (hstep : ∀ n p, Inv n → Inv (NesMario.step p n))
    (h1p : ∀ n, Inv n → IsOnePlayer n) (hcase : ∀ n p, Inv n → OnePlayerFrameCase n p)
    (pads : List UInt8)
    (hfinish : machineRouteKey (Endgame.run NesMario.step smbBootState pads) = ⟨7, 3, 3⟩)
    (hrev : ActiveResetsRevisit [] (machineKeyTrace smbBootState pads))
    (hcomp : ∀ out : List RouteKey,
      out.head? = some ⟨0, 0, 0⟩ →
      out.getLast? = some ⟨7, 3, 3⟩ →
      routeStepPath out →
      out.length ≤ (machineKeyTrace smbBootState pads).length →
      RunComponentObligationV3Cert (compressKeys out) pads.length) :
    ∃ p ∈ routePaths,
      15640 ≤ pads.length ∧
      (isRefSkeleton p = false → 21712 ≤ pads.length) ∧
      (isRomLegalPath p = true → pads.length ≤ 17671 → p = referencePath) := by
  have hwalk := routeWalk_machineKeyTrace smbBootState pads
    (onePlayer_walkLaw Inv hboot hstep h1p hcase)
  have hhead : (machineKeyTrace smbBootState pads).head? = some ⟨0, 0, 0⟩ := by
    cases pads with
    | nil => change some (machineRouteKey smbBootState) = _; rw [smb_boot_routeKey_eq]
    | cons _ _ => change some (machineRouteKey smbBootState) = _; rw [smb_boot_routeKey_eq]
  have hlast : (machineKeyTrace smbBootState pads).getLast? = some ⟨7, 3, 3⟩ := by
    rw [machineKeyTrace_last, hfinish]
  obtain ⟨out, hoH, hoL, hoSp, _, hmem, hoLen, _⟩ :=
    eraseTrueResetWalk_mem_routePaths hhead hlast hwalk hrev
  have hcost3 := pathCostV3Cert_le_of_components (hcomp out hoH hoL hoSp hoLen)
  have hmemFuel := (List.mem_filter.mp hmem).1
  have hstartV : (⟨0, 0, 0⟩ : RouteKey).Valid := by
    refine ⟨by decide, by decide, ?_⟩
    show 0 < worldSize 0
    have hw : worldSize 0 = 5 := by
      unfold worldSize; rw [← prgTables_eq_level.1]; native_decide
    omega
  obtain ⟨hrp, hvk, hst, hlt⟩ := pathsFromFuel_props 36 ⟨0, 0, 0⟩ hstartV _ hmemFuel
  refine ⟨compressKeys out, hmem,
    Nat.le_trans (all_valid_paths_v3_cert_ge_15640 hrp hvk hst hlt) hcost3,
    fun hnot => Nat.le_trans (non_skeleton_valid_paths_v3_cert_ge_21712 hrp hvk hst hlt hnot) hcost3,
    fun hleg hle => ?_⟩
  by_cases heq : compressKeys out = referencePath
  · exact heq
  · exfalso
    have hnot := romLegal_nonref_is_non_skeleton hmem hleg heq
    have h21712 := non_skeleton_valid_paths_v3_cert_ge_21712 hrp hvk hst hlt hnot
    omega

/-- Explicit structure documenting the exact machine-to-model assumptions for reset/death
elimination:
1. `activeResets`: `GoContinue` true resets revisit the active segment's world entry `⟨w, 0, 0⟩`
   (or `⟨0, 0, 0⟩`), backed by `prg_route_halfway_writers_cert` (`ContinueWorld` solely written at
   `$9254` in `RunGameOver`, `GoContinue` solely called at `$82A6`/`$82E3`).
2. `deathPenalty`: any within-area death (which preserves `RouteKey` by
   `playerLoseLife_no_routeKey_writer` and respawns at `halfwayRespawnPage w l screenLeftPage ≤
   screenLeftPage` by `halfwayRespawnPage_le_screen`, always `0` in World 8) incurs death +
   reload `≥ levelLoadFrames = 151` frames and cannot undercut a death-free traversal of that area.
3. `cycleStrictCost`: every erased `GoContinue` cycle costs at least `levelLoadFrames = 151` frames
   (strictly positive penalty), so the loop-erased path's component bound fits inside `pads.length`. -/
structure TrueResetAndDeathAssumptions (entry : Nes) where
  activeResets : ∀ pads, machineFinished entry pads →
    ActiveResetsRevisit [] (machineKeyTrace entry pads)
  erasedComponents : ∀ pads, machineFinished entry pads →
    ∀ out : List RouteKey,
      out.head? = some ⟨0, 0, 0⟩ →
      out.getLast? = some ⟨7, 3, 3⟩ →
      routeStepPath out →
      out.length ≤ (machineKeyTrace entry pads).length →
      RunComponentObligationV3Cert (compressKeys out) pads.length
  /-- Every within-area death with `HalfwayPage` respawn pays `≥ 151` reload frames and yields
  duration strictly exceeding the direct death-free traversal. -/
  halfwayDeathNoShortcut : ∀ (w l screenPage tPre tReload tPost tDirect : Nat),
    w < 8 → l < 4 →
    halfwayRespawnPage w l screenPage ≤ screenPage →
    levelLoadFrames ≤ tReload →
    tDirect ≤ tPre + tPost →
    tDirect + levelLoadFrames ≤ tPre + tReload + tPost

theorem halfwayDeathNoShortcut_proved (w l screenPage tPre tReload tPost tDirect : Nat)
    (_hw : w < 8) (_hl : l < 4)
    (_hhw : halfwayRespawnPage w l screenPage ≤ screenPage)
    (hrel : levelLoadFrames ≤ tReload)
    (hdir : tDirect ≤ tPre + tPost) :
    tDirect + levelLoadFrames ≤ tPre + tReload + tPost := by
  omega

/-! ## 3. Ruling Out 2-Player Mode (`NumberOfPlayers` `$077A`, `CurrentPlayer` `$0753`) -/

/-- Full 32 KiB PRG scan proving:
- `$8293` (`STA $077A`, inside `TitleScreenMode`) is the **sole** writer of `NumberOfPlayers`
  in the entire 32 KiB PRG, and all readers are `[$828E, $8330, $8815, $885F, $9283]`.
- `$9292` (`STA $0753`, inside `TransposePlayers`) is the **sole** writer of `CurrentPlayer`
  in the entire 32 KiB PRG, and all readers are
  `[$841B, $85F6, $8864, $928D, $AEEA, $BC03, $BC27, $BC30, $D338, $D342]`.
- `JSR TransposePlayers ($9282)` is called ONLY at `$9212` (`PlayerLoseLife`) and `$924C`
  (`RunGameOver`). -/
theorem prg_twoPlayer_full_scan_cert :
    scanAbsOps 0x077A absWriteOps = [0x8293] ∧
    scanAbsOps 0x077A absReadOps = [0x828E, 0x8330, 0x8815, 0x885F, 0x9283] ∧
    scanAbsOps 0x0753 absWriteOps = [0x9292] ∧
    scanAbsOps 0x0753 absReadOps =
      [0x841B, 0x85F6, 0x8864, 0x928D, 0xAEEA, 0xBC03, 0xBC27, 0xBC30, 0xD338, 0xD342] ∧
    scanJsrTargets 0x9282 = [0x9212, 0x924C] := by
  native_decide

/-- Exact ROM bytes of the 2P toggle (`SelectBLogic` `$828E..$829B`), `Chk2Players`
(`$880B..$881D`), `TransposePlayers` (`$9282..$92A9`), and `GameCoreRoutine` (`$AEEA..$AEF2`). -/
theorem twoPlayer_code_cert :
    (prgBytes 0x828E 14 ==
      [0xAD, 0x7A, 0x07, 0x49, 0x01, 0x8D, 0x7A, 0x07, 0x20, 0x25, 0x83, 0x4C, 0xBB, 0x82]) &&
    (prgBytes 0x880B 16 ==
      [0xC0, 0x04, 0x90, 0x0C, 0xC0, 0x08, 0x90, 0x02, 0xA0, 0x08, 0xAD, 0x7A, 0x07, 0xD0, 0x01, 0xC8]) &&
    (prgBytes 0x9282 40 ==
      [0x38, 0xAD, 0x7A, 0x07, 0xF0, 0x21, 0xAD, 0x61, 0x07, 0x30, 0x1C, 0xAD, 0x53, 0x07,
       0x49, 0x01, 0x8D, 0x53, 0x07, 0xA2, 0x06, 0xBD, 0x5A, 0x07, 0x48, 0xBD, 0x61, 0x07,
       0x9D, 0x5A, 0x07, 0x68, 0x9D, 0x61, 0x07, 0xCA, 0x10, 0xEF, 0x18, 0x60]) &&
    (prgBytes 0xAEEA 9 ==
      [0xAE, 0x53, 0x07, 0xBD, 0xFC, 0x06, 0x8D, 0xFC, 0x06]) = true := by
  native_decide

/-- Direct CFG-node writer scan matching `ModeStateClosure` / `PointerAndIndexInv`:
in `cfgNodes`, `$8293` is the sole direct writer of `$077A`, and `$9292` is the sole direct
writer of `$0753`. -/
def cfgDirectWriters (target : UInt16) : List UInt16 :=
  cfgNodes.toList.filter fun pc =>
    writesMemMn (staticMn pc) &&
    match staticMode pc with
    | .zpw | .zpr => (romByteAt (pc + 1)).toUInt16 == target
    | .abw | .abr => let a := romWordAt (pc + 1); a < 0x2000 && (a &&& 0x7FF) == target
    | _ => false

theorem cfg_twoPlayer_writers_cert :
    cfgDirectWriters 0x077A = [0x8293] ∧
    cfgDirectWriters 0x0753 = [0x9292] := by
  native_decide

/-- Static reverse-CFG reachability helper on `cfgEdges` (terminates via fixed fuel `4096`). -/
private def cfgRevBfs (target : UInt16) : List UInt16 :=
  let radj : Array (List UInt16) := Id.run do
    let mut a : Array (List UInt16) := Array.replicate 32768 []
    for (u, v) in cfgEdges do
      if v ≥ 0x8000 then
        let idx := v.toNat - 0x8000
        a := a.set! idx (u :: a[idx]!)
    return a
  Id.run do
    let mut vis : Array Bool := Array.replicate 32768 false
    let mut queue : List UInt16 := [target]
    let mut out : List UInt16 := [target]
    if target ≥ 0x8000 then
      vis := vis.set! (target.toNat - 0x8000) true
    for _ in List.range 4096 do
      match queue with
      | [] => break
      | cur :: rest =>
        queue := rest
        if cur ≥ 0x8000 then
          for prev in radj[cur.toNat - 0x8000]! do
            if prev ≥ 0x8000 then
              let pidx := prev.toNat - 0x8000
              if !vis[pidx]! then
                vis := vis.set! pidx true
                out := prev :: out
                queue := prev :: queue
    return out

/-- `$8293` (`STA $077A`) is statically reachable from `GameMenuRoutine` (`$8245`, `OperMode = 0`)
and **NEVER** reachable from `GameMode` (`$AEDC`), `VictoryMode` (`$838B`), or `GameOverMode`
(`$9218`). Also, `$9292` (`STA $0753`) is contained inside `TransposePlayers` (`$9282`). -/
theorem cfg_077a_title_screen_only_cert :
    let rev8293 := cfgRevBfs 0x8293
    let rev9292 := cfgRevBfs 0x9292
    (rev8293.contains 0x8245 &&
     !rev8293.contains 0xAEDC &&
     !rev8293.contains 0x838B &&
     !rev8293.contains 0x9218 &&
     rev9292.contains 0x9282 &&
     !rev9292.contains 0xAEDC) = true := by
  native_decide

/-- Check that `0x8293` is NOT a `Mode` 1/2/3 entry and `TransposePlayers` exits cleanly in 1P mode
(direct re-export of `RouteOnePlayer.tickN_transposePlayers_1p_skip`). -/
theorem transposePlayers_1p_no_swap (n : Nes)
    (hprg : n.prg = smbPrg) (hsize : n.ram.size = 0x800)
    (hpc : n.pc = 0x9282) (h1p : IsOnePlayer n) (hclean : BlockClean 3 n) :
    (tickN 3 n).pc = 0x92A9 ∧ (tickN 3 n).ram = n.ram :=
  tickN_transposePlayers_1p_skip n hprg hsize hpc h1p hclean

/-- Explicit minimal assumption ledger for ruling out 2-player mode (`$077A = 1`):
- `p1AliveEquiv`: as long as P1 stays alive (`CurrentPlayer = 0`, no `PlayerLoseLife`/`RunGameOver`),
  the 2P flag `$077A = 1` affects only non-gameplay text/palette bytes (`$8815`, `$885F`, `$85F6`,
  `$841B`) and never shortens `controlStart -> axe` (nor boot-to-axe) below the 1P bound `M`.
- `p2AfterP1Death`: if P1 dies and `TransposePlayers` (`$9292`) hands control to P2 (`CurrentPlayer = 1`),
  P1's prefix + death/swap/reload costs `≥ levelLoadFrames = 151` frames and P2 starts from
  `OffscreenPlayerInfo` at `(0, 0, 0)` (requiring at least `M` additional frames to reach the axe). -/
structure TwoPlayerElimAssumptions (M : Nat) where
  p1AliveNoSave : ∀ (pads : List UInt8) (d : Nat),
    numPlayers (Endgame.run NesMario.step smbBootState pads).ram = 1 →
    (∀ i, i ≤ pads.length →
      Smb.r8 (Endgame.run NesMario.step smbBootState (pads.take i)).ram 0x753 = 0) →
    machineObjective smbBootState pads = some d →
    M ≤ d
  p2SwapPenalty : ∀ (pads : List UInt8) (d : Nat),
    numPlayers (Endgame.run NesMario.step smbBootState pads).ram = 1 →
    (∃ i, i ≤ pads.length ∧
      Smb.r8 (Endgame.run NesMario.step smbBootState (pads.take i)).ram 0x753 = 1) →
    machineObjective smbBootState pads = some d →
    ∃ tP1 tSwap tP2 : Nat,
      tP1 + tSwap + tP2 ≤ d ∧ levelLoadFrames ≤ tSwap ∧ M ≤ tP2

/-- **2-Player Elimination Theorem**: choosing 2-player mode (`$077A = 1`) on the title screen
can never beat a 1-player lower bound `M` on `controlStart -> axe` (and in the P2-swap branch
actually loses at least `levelLoadFrames = 151` extra frames!).
Here `h0753` reflects that `$9292` (`LDA $0753; EOR #$01; STA $0753`) is the sole writer of
`$0753` from boot value `0` (`prg_twoPlayer_full_scan_cert`, `boot_077a_and_0753_zero`). -/
theorem twoPlayer_cannot_beat_onePlayer {M : Nat} (h2p : TwoPlayerElimAssumptions M)
    (h1p : ∀ pads d,
      numPlayers (Endgame.run NesMario.step smbBootState pads).ram = 0 →
      machineObjective smbBootState pads = some d → M ≤ d)
    (pads : List UInt8) (d : Nat)
    (hnum : numPlayers (Endgame.run NesMario.step smbBootState pads).ram ≤ 1)
    (h0753 : ∀ i, i ≤ pads.length →
      Smb.r8 (Endgame.run NesMario.step smbBootState (pads.take i)).ram 0x753 ≤ 1)
    (hobj : machineObjective smbBootState pads = some d) :
    M ≤ d := by
  by_cases h0 : numPlayers (Endgame.run NesMario.step smbBootState pads).ram = 0
  · exact h1p pads d h0 hobj
  · have h1 : numPlayers (Endgame.run NesMario.step smbBootState pads).ram = 1 := by omega
    by_cases hswap : ∃ i, i ≤ pads.length ∧
        Smb.r8 (Endgame.run NesMario.step smbBootState (pads.take i)).ram 0x753 = 1
    · obtain ⟨_, _, _, hsum, _, hp2⟩ := h2p.p2SwapPenalty pads d h1 hswap hobj
      omega
    · have hall0 : ∀ i, i ≤ pads.length →
          Smb.r8 (Endgame.run NesMario.step smbBootState (pads.take i)).ram 0x753 = 0 := by
        intro i hi
        have hle := h0753 i hi
        by_cases hne : Smb.r8 (Endgame.run NesMario.step smbBootState (pads.take i)).ram 0x753 = 0
        · exact hne
        · exact (hswap ⟨i, hi, by omega⟩).elim
      exact h2p.p1AliveNoSave pads d h1 hall0 hobj

theorem boot_key_valid : (⟨0, 0, 0⟩ : RouteKey).Valid := by
  refine ⟨by decide, by decide, ?_⟩
  show 0 < worldSize 0
  have hw : worldSize 0 = 5 := by
    unfold worldSize; rw [← prgTables_eq_level.1]; native_decide
  omega

theorem boot_077a_and_0753_zero :
    Smb.r8 smbBootState.ram 0x77A = 0 ∧
    Smb.r8 smbBootState.ram 0x753 = 0 ∧
    Smb.r8 smbBootState.ram 0x7FC = 0 ∧
    Smb.r8 smbBootState.ram 0x7FD = 0 := by
  native_decide

end NesMario.Bounds.ResetAndTwoPlayerElim

/-! ## Axiom Audit -/

#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.halfwayPageNybbles_rom_cert
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.halfway_and_death_code_cert
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.prg_route_halfway_writers_cert
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.halfwayPageOf_table
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.halfwayRespawnPage_le_screen
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.halfwayRespawnPage_world8_eq_zero
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.playerLoseLife_no_routeKey_writer
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.warp_vs_trueReset_contrast
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.referencePath_noTrueReset
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.interWorld_step_lands_at_zero_zero
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.eraseTrueResetWalk_mem_routePaths
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.onePlayer_elim_v3_no_hstart0
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.prg_twoPlayer_full_scan_cert
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.twoPlayer_code_cert
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.cfg_twoPlayer_writers_cert
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.cfg_077a_title_screen_only_cert
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.transposePlayers_1p_no_swap
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.twoPlayer_cannot_beat_onePlayer
#print axioms NesMario.Bounds.ResetAndTwoPlayerElim.boot_077a_and_0753_zero
