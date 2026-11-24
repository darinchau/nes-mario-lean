import NesMario.Smb
import NesMario.Bounds.Route

/-!
# `NesMario/Endgame/Axe.lean` — the axe end: goal predicate, geometry, room-level bound

Task B1 (`notes/47-endgame-8-4.md`).  Three things live here:

1. **Where `OperMode = 2` comes from.**  The only writer of `2` to `OperMode` (`$0770`) is
   `HandleAxeMetatile` `$de0e`:

   ```
   $de0e  lda #$00 / sta OperMode_Task      ($0772)
   $de13  lda #$02 / sta OperMode           ($0770)   <- the victory state
   $de1a  lda #$18 / sta Player_X_Speed     ($0057)   <- the `$de1a` signature
          ... ErACM erases the metatile under the player
   ```

   It is reached from `ChkFootMTile` `$dd1d` (called by `DoFootCheck` `$dcf6` for the left foot
   `$dcfe` and the right foot `$dd07`, both with `BlockBufferColli_Feet` `$e3e8`: X adders
   `3`/`3`, Y adders `$20`/`$20`), which does

   ```
   $dd1d  CheckForClimbMTiles ...        (climb metatiles first)
   $dd22  ldy Player_Y_Speed / bmi DoPlayerSideCheck    (only when falling/standing, y speeds >= 0)
   $dd26  cmp #$c5 / beq HandleAxeMetatile
   ```

   `DoFootCheck` is skipped entirely when `Player_Y_Position >= $cf` (`lda #$cf / cmp
   Player_Y_Position / bcc`, `$dcf6`).

   So, at the moment of the check, victory requires **the metatile under the player's foot block
   to be `$c5`** and **`Player_Y_Speed` to be non-negative as a signed byte**.  Points 1-3 below
   make "the foot block" an explicit function of RAM (`footMetatile`), which is the exact
   geometric condition.

2. **Geometry.**  `GetBlockBufferAddr` `$9be1` maps the foot position to
   `Block_Buffer_1 $0500` (even `Player_PageLoc`) or `Block_Buffer_2 $05d0` (odd), index
   `16 * row + column` with `column = (x + adder) / 16 % 16` and
   `row = ((y + $20) / 16 * 16 - $20) / 16` (the `and #$f0 / sec / sbc #$20` sequence).

3. **The room-level time bound** `finalRoom_frames_ge`: because `|Player_X_Speed| <= 40` bounds the
   per-frame horizontal advance by 640 subpixels (`NesMario.Bounds.advance_le`), and a foot column
   on the axe's level column `300` forces `x >= 189` in page 18 (`axeColumn_necessary`), the axe
   cannot be touched earlier than 258 frames after the final-room entrance
   (`x24 = 1062912` at movie frame 17588).  The movie takes 279.

The *frame-level* backward claim ("no input sequence reaches `OperMode = 2` in fewer than `M`
frames from a given state") is stated here as `AxeOptimalFrom` and checked by exhaustive
enumeration (`tools/endgame/bfs.py` on cynes, `endgametool bfs` on this model); the enumeration
itself is not re-proved in Lean.
-/

namespace NesMario
namespace Endgame

open Smb (Ram r8 isAxe playerPageLoc playerXPosition playerYPosition)

/-! ## 1. The axe metatile and the foot block -/

/-- The axe metatile value `$c5`. -/
def axeMetatile : Nat := 0xc5

/-- `Block_Buffer_1` `$0500` for even `Player_PageLoc`, `Block_Buffer_2` `$05d0` for odd
(`GetBlockBufferAddr` `$9be1`, table at `$9bdd`). -/
def blockBufferBase (page : Nat) : Nat := 0x500 + (page % 2) * 0xd0

/-- `$0500`/`$05d0`: the parity cases of `blockBufferBase`. -/
theorem blockBufferBase_parity : blockBufferBase 0 = 0x500 ∧ blockBufferBase 1 = 0x5d0 := by
  decide

/-- Both buffers live inside the 2 KiB snapshot. -/
theorem blockBufferBase_lt (page : Nat) : blockBufferBase page + 0x100 ≤ 0x800 := by
  have h : page % 2 < 2 := Nat.mod_lt _ (by decide)
  unfold blockBufferBase
  omega

/-- `((y + $20) & $f0 - $20) / 16`, written without bitwise ops: for `y + $20 < $100` the mask
`& $f0` is `(y + $20) / 16 * 16`. -/
def footRow (y : Nat) : Nat := ((y + 0x20) / 16 * 16 - 0x20) / 16

/-- The row of the foot block is `(y + $20) / 16 - 2` in the range that `DoFootCheck` allows. -/
theorem footRow_eq (y : Nat) (hy : y ≤ 0xce) : footRow y = (y + 0x20) / 16 - 2 := by
  have h2 : 2 ≤ (y + 0x20) / 16 := by omega
  have h3 : (y + 0x20) / 16 * 16 - 0x20 = ((y + 0x20) / 16 - 2) * 16 := by omega
  unfold footRow
  rw [h3, Nat.mul_div_cancel _ (by decide : 0 < 16)]

/-- `footRow` is at most 13 for every `y` that `DoFootCheck` allows (`y ≤ $ce`). -/
theorem footRow_le (y : Nat) (hy : y ≤ 0xce) : footRow y ≤ 13 := by
  rw [footRow_eq y hy]; omega

/-- Block column of the foot inside the buffer: `(x + adder) >> 4 & %f`. -/
def footColumn (x : Nat) : Nat := (x + 3) / 16 % 16

/-- Index of the foot block inside the buffer: `16 * row + column`. -/
def footBufferIndex (x y : Nat) : Nat := 16 * footRow y + footColumn x

/-- The index stays inside one buffer (13 rows of 16). -/
theorem footBufferIndex_lt (x y : Nat) (hy : y ≤ 0xce) : footBufferIndex x y < 0x100 := by
  have h1 := footRow_le y hy
  have h2 : (x + 3) / 16 % 16 < 16 := Nat.mod_lt _ (by decide)
  unfold footBufferIndex footColumn
  omega

/-- **The metatile under the player's feet**, exactly as `GetBlockBufferAddr` + `ChkFootMTile`
read it.  `OperMode = 2` requires this to be `$c5` at the instant of the check. -/
def footMetatile (ram : Ram) : Nat :=
  r8 ram (blockBufferBase (playerPageLoc ram) +
    footBufferIndex (playerXPosition ram) (playerYPosition ram))

/-- The player's 24-bit x position with the *position* fraction (`SprObject_X_MoveForce`
`$0400`, offset 0 is the player), which advances by exactly `16 * Player_X_Speed` per frame. -/
def x24 (ram : Ram) : Nat :=
  playerPageLoc ram * 65536 + playerXPosition ram * 256 + r8 ram 0x0400

/-! ## 2. The axe column and the x window -/

/-- Level block column of the axe (`notes/47` §1, measured on the ROM). -/
def axeLevelColumn : Nat := 300

/-- Level block column of the foot: `page * 16 + (x + 3) / 16`. -/
theorem levelBlockColumn_eq (page x : Nat) :
    (page * 256 + x + 3) / 16 = page * 16 + (x + 3) / 16 := by
  have h : page * 256 + x + 3 = 16 * (page * 16) + (x + 3) := by omega
  rw [h, Nat.mul_add_div (m := 16) (by decide : 0 < 16)]

/-- **The x window of the axe.**  In page 18 a foot block on the axe column needs `x ≥ 189`
(`x + 3 ≥ 192`). -/
theorem axeColumn_necessary (page x : Nat) (hp : page = 18)
    (h : (page * 256 + x + 3) / 16 = axeLevelColumn) : 189 ≤ x := by
  subst hp
  unfold axeLevelColumn at h
  rw [levelBlockColumn_eq] at h
  omega

/-- `x24` at the entrance of the final 8-4 room (movie frame 17588: page 16, `x` 56, mf 0). -/
def roomEntryX24 : Nat := 16 * 65536 + 56 * 256

/-- The smallest `x24` with `x ≥ 189` in page 18 — the axe is untouchable below it. -/
def axeTouchX24 : Nat := 18 * 65536 + 189 * 256

theorem roomEntryX24_eq : roomEntryX24 = 1062912 := by decide

theorem axeTouchX24_eq : axeTouchX24 = 1228032 := by decide

theorem gap_eq : axeTouchX24 - roomEntryX24 = 165120 := by decide

/-- One frame of the horizontal move routine advances `x24` by at most 640 subpixels when
`Player_X_Speed ≤ 40` (`MoveObjectHorizontally` `$bf11`–`$bf45`; this is
`NesMario.Bounds.advance_le`). -/
theorem step_le_of_speed (s page x mf : Nat) (hs : s ≤ 40) (hp : page < 256) (hx : x < 256)
    (hm : mf < 256) (hnw : NesMario.Bounds.pos24 page x mf + 640 < 2 ^ 24) :
    NesMario.Bounds.movePos s page x mf ≤ NesMario.Bounds.pos24 page x mf + 640 :=
  NesMario.Bounds.advance_le s page x mf hs hp hx hm hnw

/-- **Final-room frame bound.**  If every frame advances the `x24` position by at most 640 and the
axe needs `x24 ≥ 1228032`, then at least 258 frames pass between the room entrance
(`x24 = 1062912`, movie frame 17588) and the first possible touch.  The movie spends 279. -/
theorem finalRoom_frames_ge (p : Nat → Nat) (n : Nat)
    (h0 : p 0 = roomEntryX24)
    (hstep : ∀ k, k < n → p (k + 1) ≤ p k + 640)
    (hend : roomEntryX24 + (axeTouchX24 - roomEntryX24) ≤ p n) : 258 ≤ n := by
  have h0' : p 0 + (axeTouchX24 - roomEntryX24) ≤ p n := by rw [h0]; exact hend
  have h := NesMario.Bounds.frames_ge_of_advance p n (axeTouchX24 - roomEntryX24) hstep h0'
  rw [gap_eq] at h
  omega

/-- Movie frame of the first `OperMode = 2` state (`state_at 17867`, note 46). -/
def axeFirstGoalFrame : Nat := 17867

/-- Movie frame of the final 8-4 room's entry state (note 35's milestone table). -/
def roomEntryFrame : Nat := 17588

/-- The movie plays 279 frames between the room entry state and the first `OperMode = 2` state. -/
theorem movie_room_frames : axeFirstGoalFrame - roomEntryFrame = 279 := by decide

/-- Hence the final room carries at most `279 - 258 = 21` frames of slack for a faster finish. -/
theorem room_slack_eq : axeFirstGoalFrame - roomEntryFrame - 258 = 21 := by decide

/-! ## 3. The backward-optimality claim, stated -/

/-- The state reached by playing `pads` from `s`. -/
def run {σ : Type} (step : UInt8 → σ → σ) (s : σ) (pads : List UInt8) : σ :=
  pads.foldl (fun s p => step p s) s

/-- Some input sequence of length `≤ n` reaches `OperMode = 2`. -/
def ReachesAxeWithin {σ : Type} (step : UInt8 → σ → σ) (ram : σ → Ram) (s : σ) (n : Nat) :
    Prop :=
  ∃ pads : List UInt8, pads.length ≤ n ∧ isAxe (ram (run step s pads)) = true

theorem ReachesAxeWithin_mono {σ : Type} {step : UInt8 → σ → σ} {ram : σ → Ram} {s : σ}
    {n n' : Nat} (h : ReachesAxeWithin step ram s n) (hn : n ≤ n') :
    ReachesAxeWithin step ram s n' := by
  obtain ⟨pads, hlen, hgoal⟩ := h
  exact ⟨pads, Nat.le_trans hlen hn, hgoal⟩

/-- **`AxeOptimalFrom step ram s M`** — from `s`, the axe cannot be reached in fewer than `M`
frames.  With `s = state_at(17867 - M)` of `happylee_4m54_032_official.fm2` this is "the last `M`
frames of the movie cannot be shortened". -/
def AxeOptimalFrom {σ : Type} (step : UInt8 → σ → σ) (ram : σ → Ram) (s : σ) (M : Nat) : Prop :=
  ¬ ReachesAxeWithin step ram s (M - 1)

/-- The claim is monotone in `M`: optimality for the last `M` frames implies optimality for the
last `M' ≤ M` frames. -/
theorem AxeOptimalFrom_mono {σ : Type} {step : UInt8 → σ → σ} {ram : σ → Ram} {s : σ}
    {M M' : Nat} (h : AxeOptimalFrom step ram s M) (hle : M' ≤ M) :
    AxeOptimalFrom step ram s M' := by
  intro hc
  exact h (ReachesAxeWithin_mono hc (by omega))

/-! ## 4. The RTA goal: `OperMode = 2` **in world 7**

`OperMode = 2` alone is not the RTA end (notes/46): the axe sets it while `WorldNumber = 7`, and a
real end is an *entry* into that pair.  `isAxeEnd` is the strict predicate used by every search in
`tools/endgame/` and by `endgametool`.  The BFS results in notes/47 were produced with the *loose*
predicate `isAxe` and are therefore valid for the strict one as well (`isAxeEnd_imp_isAxe`). -/
def worldNumber (ram : Ram) : Nat := if h : 0x75f < ram.size then (ram[0x75f]).toNat else 0

/-- The RTA end: `OperMode = 2` with `WorldNumber = 7` (the axe event). -/
def isAxeEnd (ram : Ram) : Bool := isAxe ram && (worldNumber ram == 7)

theorem isAxeEnd_imp_isAxe {ram : Ram} (h : isAxeEnd ram = true) : isAxe ram = true := by
  by_cases hb : isAxe ram = true
  · exact hb
  · simp [isAxeEnd, hb] at h

/-- Some input sequence of length `≤ n` reaches the RTA end. -/
def ReachesAxeEndWithin {σ : Type} (step : UInt8 → σ → σ) (ram : σ → Ram) (s : σ) (n : Nat) :
    Prop :=
  ∃ pads : List UInt8, pads.length ≤ n ∧ isAxeEnd (ram (run step s pads)) = true

theorem ReachesAxeEndWithin.toLoose {σ : Type} {step : UInt8 → σ → σ} {ram : σ → Ram} {s : σ}
    {n : Nat} (h : ReachesAxeEndWithin step ram s n) : ReachesAxeWithin step ram s n := by
  obtain ⟨pads, hlen, hgoal⟩ := h
  exact ⟨pads, hlen, isAxeEnd_imp_isAxe hgoal⟩

/-- Strict-goal form of `AxeOptimalFrom`: the RTA end cannot be reached in fewer than `M` frames. -/
def AxeEndOptimalFrom {σ : Type} (step : UInt8 → σ → σ) (ram : σ → Ram) (s : σ) (M : Nat) : Prop :=
  ¬ ReachesAxeEndWithin step ram s (M - 1)

/-- **No loose goal ⇒ no strict goal**: an exhaustive search that rules out `OperMode = 2`
altogether (as `tools/endgame/bfs.py` does) also rules out the RTA end. -/
theorem AxeOptimalFrom.strict {σ : Type} {step : UInt8 → σ → σ} {ram : σ → Ram} {s : σ} {M : Nat}
    (h : AxeOptimalFrom step ram s M) : AxeEndOptimalFrom step ram s M :=
  fun hc => h hc.toLoose

end Endgame
end NesMario
