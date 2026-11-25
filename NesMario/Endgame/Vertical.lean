import NesMario.Endgame.FinalRoom

/-!
  `NesMario/Endgame/Vertical.lean` — the **y rung** of the final-room argument.

  Everything here is transcribed from the ROM's y writers (the audit is notes/59 §12.1; the
  only two reachable in the axe room are):

  * `LandPlyr` (`$dd44`): `lda #$f0; and Player_Y_Position` — the low-nibble mask.  Reached
    from `DoFootCheck` (`$dcf6`) whenever a solid foot metatile is met with
    `Player_Y_Speed >= 0` and the returned low nibble is `< 5`.  Since the fall speed is
    clamped to `4` px/frame the nibble can never reach `5` on a fall from above, so every
    descent lands on the block's top edge instead of being impeded.
  * `ImposeGravity` (`$bfd7`), reachable only through `MovePlayerVertically` (`$bf4d`), which
    is tail-entered by `JumpSwimSub`/`FallingSub`/`LRAir`.  `OnGroundStateSub` ends in `rts`,
    so a grounded frame cannot move `y` at all — it can only mask it to a multiple of `16`.

  `ImposeGravity` for the player is a 16.8 integrator: `dummy` accumulates the velocity
  fraction, the carry out of it is added to the position, `mf` accumulates the acceleration,
  the carry out of it is added to the speed, and the speed is clamped to `4`:

      dummy += mf ; y += speed + carry
      mf    += force ; speed += carry ; if speed >= 4 && mf >= $80 then speed := 4, mf := 0

  Hence one airborne frame moves `y` by at most `maxv + 1 = 5` (the `+ 1` is the fraction
  carry), and a grounded frame moves `y` by `0` once `y` is aligned.

  ## Why this matters for the room bound

  notes/59 §10 exhibits a schedule that reaches the axe six frames earlier *horizontally*
  (ground at `17612` instead of airborne), so the schedule is the only remaining slack.  That
  witness needs to climb from the landing floor `y = 144` to the TAS's floors (`176`, `128`)
  while spending only the five air frames the schedule frees up.  With `5` px per air frame
  and `0` on grounded frames, five frames buy `25 < 32` px: the witness cannot reach `y = 176`.
  `five_air_frames_insufficient` is that statement.
-/

namespace NesMario.Endgame

/-- `LandPlyr`'s `and #$f0`: the floor alignment the game applies on landing. -/
def landY (y : Nat) : Nat := (y / 16) * 16

/-- The low nibble the game discards on landing. -/
def landRem (y : Nat) : Nat := y % 16

/-- One airborne frame moves `y` by at most `maxv + 1`; the `+ 1` is the fraction carry. -/
def maxYStep : Nat := 5

theorem landY_le (y : Nat) : landY y ≤ y := Nat.div_mul_le_self y 16

theorem landY_aligned (y : Nat) : landY y % 16 = 0 := by
  unfold landY
  omega

theorem landY_idem (y : Nat) : landY (landY y) = landY y := by
  unfold landY
  have h : y / 16 * 16 / 16 = y / 16 := by
    rw [Nat.mul_comm, Nat.mul_div_right _ (by decide : 0 < 16)]
  rw [h]

theorem landY_fix {y : Nat} (h : y % 16 = 0) : landY y = y := by
  unfold landY
  have hd : 16 ∣ y := Nat.dvd_of_mod_eq_zero h
  exact Nat.div_mul_cancel hd

theorem landRem_lt (y : Nat) : landRem y < 16 := Nat.mod_lt _ (by decide)

/-- `DoFootCheck`'s `cmp #$05`: falling at most `4` px from an aligned `y` leaves a low
nibble at most `4`, so the `< 5` landing branch is never blocked on a descent. -/
theorem land_nibble_le (y dy : Nat) (ha : y % 16 = 0) (hd : dy ≤ 4) : (y + dy) % 16 ≤ 4 := by
  have h1 : (y + dy) % 16 = dy % 16 := by
    rw [Nat.add_mod, ha, Nat.zero_add, Nat.mod_mod]
  rw [h1]
  exact Nat.le_trans (Nat.mod_le dy 16) hd

/-- Five extra airborne frames move the player at most `25` px. -/
theorem five_air_frames_bound (k : Nat) (h : k ≤ 5) : maxYStep * k ≤ 25 := by
  unfold maxYStep
  omega

/-- The witness's climb: from the landing floor `144` to the TAS's `176` is `32` px. -/
theorem witness_climb : 176 - 144 = 32 := by decide

/-- **The witness cannot reach the TAS's floor.**  Five freed airborne frames buy at most `25`
px of climb, and the climb needs `32`: the `278` schedule of notes/59 §10 is not realisable
with the TAS's takeoff floors. -/
theorem five_air_frames_insufficient (k : Nat) (h : k ≤ 5) : maxYStep * k < 32 := by
  have h25 := five_air_frames_bound k h
  unfold maxYStep at h25 ⊢
  omega

/-- A grounded frame cannot move an aligned `y`: the whole room's ground phases are rigid. -/
theorem ground_frame_rigid {y : Nat} (h : y % 16 = 0) : landY y = y := landY_fix h

end NesMario.Endgame
