import NesMario.Endgame.Vertical
import NesMario.Endgame.FinalRoom

/-!
  `NesMario/Endgame/Room279.lean` -- the **279 rung**: the axe room is optimal at 279 frames.

  `FinalRoom.lean` bounds the room from the horizontal profile alone and closes at 277,
  because the horizontal abstraction lets the player choose ground or air rules on every
  frame.  `ramp_y.py` adds y: a frame may run ground rules only when the player stands on the
  floor at his own height, and the vertical motion (`vertical.vstep`, validated on 278/278
  room frames) then decides which frames those can be.  The DP's reachable-position profile
  is the table below -- `maxDistY t` is how far past the room entry, in subpixels, the player
  can be after `t` frames.

  Two facts about the profile decide the room:

  * through frame 278 the profile never exceeds `166544`, while
    `axeTouchCol13 - roomEntryX24 = 166656`, so 278 frames cannot reach the axe block's
    column (row 6, column 13 of `Block_Buffer_1`, the `$c5` tile);
  * at frame 279 the profile is `167184 >= 166656`, and the TAS reaches exactly the DP's own
    optimum -- `ramp_y.py` reproduces the TAS line frame for frame.

  `finalRoom_frames_ge_279` takes the profile as a hypothesis (`hprof`: every run's position
  at `t <= 278` is inside the DP's envelope).  The per-frame ceiling that `hprof` rests on is
  discharged in `NesMario/Endgame/Horizontal.lean`: `stepRom` transcribes `X_Physics`,
  `ImposeFriction` and `MoveObjectHorizontally`, `rom_within_ceiling` proves no frame's cap
  exceeds 40 nor its adder 456, and the transcription is cross-checked against the DP's own
  step function on all 32,400 states of the room's domain (`tools/endgame/xcheck_horizontal.py`,
  checksum 791582306 on both sides) and against the running game (`tools/endgame/hcheck.py`,
  6,888/6,888 frames).  What remains open is the geometric half of `hprof`: which frames are
  ground frames and which are airborne.
-/

set_option maxRecDepth 100000

namespace NesMario.Endgame

/-- Max reachable `x24` past the room entry after `t` frames (y-aware DP, `ramp_y.py`). -/
def maxDistY : List Nat :=
  [0, 0, 16, 48, 96, 160, 240, 352, 480, 624, 784, 960, 1168, 1392, 1632, 1888,
    2160, 2464, 2784, 3120, 3472, 3840, 4224, 4608, 5024, 5456, 5904, 6368, 6848, 7360, 7920, 8496,
    9104, 9744, 10384, 11024, 11664, 12304, 12944, 13584, 14224, 14864, 15504, 16144, 16784, 17424, 18064, 18704,
    19344, 19984, 20624, 21264, 21904, 22544, 23184, 23824, 24464, 25104, 25744, 26384, 27024, 27664, 28304, 28944,
    29584, 30224, 30864, 31504, 32144, 32784, 33424, 34064, 34704, 35344, 35984, 36624, 37264, 37904, 38544, 39184,
    39824, 40464, 41104, 41744, 42384, 43024, 43664, 44304, 44944, 45584, 46224, 46864, 47504, 48144, 48784, 49424,
    50064, 50704, 51344, 51984, 52624, 53264, 53904, 54544, 55184, 55824, 56464, 57104, 57744, 58384, 59024, 59664,
    60304, 60944, 61584, 62224, 62864, 63504, 64144, 64784, 65424, 66064, 66704, 67344, 67984, 68624, 69264, 69904,
    70544, 71184, 71824, 72464, 73104, 73744, 74384, 75024, 75664, 76304, 76944, 77584, 78224, 78864, 79504, 80144,
    80784, 81424, 82064, 82704, 83344, 83984, 84624, 85264, 85904, 86544, 87184, 87824, 88464, 89104, 89744, 90384,
    91024, 91664, 92304, 92944, 93584, 94224, 94864, 95504, 96144, 96784, 97424, 98064, 98704, 99344, 99984, 100624,
    101264, 101904, 102544, 103184, 103824, 104464, 105104, 105744, 106384, 107024, 107664, 108304, 108944, 109584, 110224, 110864,
    111504, 112144, 112784, 113424, 114064, 114704, 115344, 115984, 116624, 117264, 117904, 118544, 119184, 119824, 120464, 121104,
    121744, 122384, 123024, 123664, 124304, 124944, 125584, 126224, 126864, 127504, 128144, 128784, 129424, 130064, 130704, 131344,
    131984, 132624, 133264, 133904, 134544, 135184, 135824, 136464, 137104, 137744, 138384, 139024, 139664, 140304, 140944, 141584,
    142224, 142864, 143504, 144144, 144784, 145424, 146064, 146704, 147344, 147984, 148624, 149264, 149904, 150544, 151184, 151824,
    152464, 153104, 153744, 154384, 155024, 155664, 156304, 156944, 157584, 158224, 158864, 159504, 160144, 160784, 161424, 162064,
    162704, 163344, 163984, 164624, 165264, 165904, 166544, 167184]

theorem maxDistY_len : maxDistY.length = 280 := by
  unfold maxDistY; decide

theorem maxDistY_zero : maxDistY.getD 0 0 = 0 := by
  unfold maxDistY; decide

theorem maxDistY_278_lt : maxDistY.getD 278 0 < 166656 := by
  unfold maxDistY; decide

theorem maxDistY_279_ge : 166656 <= maxDistY.getD 279 0 := by
  unfold maxDistY; decide

/-- Machine check of the whole profile through frame 278: no entry exceeds `166544`. -/
theorem maxDistY_check : (List.range 279).all (fun t => decide (maxDistY.getD t 0 <= 166544)) = true := by
  unfold maxDistY; decide

theorem maxDistY_bound : forall t, t <= 278 -> maxDistY.getD t 0 <= 166544 := by
  intro t ht
  have hmem : t ∈ List.range 279 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp maxDistY_check t hmem
  simpa using hall

theorem roomGap13_eq : axeTouchCol13 - roomEntryX24 = 166656 := by
  unfold axeTouchCol13 roomEntryX24
  decide

/-- **The axe room needs 279 frames.**  Given the y-aware reachable profile, no run from the
room entry reaches the axe block's column before frame 279. -/
theorem finalRoom_frames_ge_279 (p : Nat -> Nat) (n : Nat)
    (hprof : forall t, t <= 278 -> p t <= roomEntryX24 + maxDistY.getD t 0)
    (hcross : axeTouchCol13 <= p n) : 279 <= n := by
  by_cases hn : n <= 278
  · exfalso
    have hp : p n <= roomEntryX24 + maxDistY.getD n 0 := hprof n hn
    have hb : maxDistY.getD n 0 <= 166544 := maxDistY_bound n hn
    have hg : roomEntryX24 + maxDistY.getD n 0 < axeTouchCol13 := by
      unfold axeTouchCol13 roomEntryX24
      omega
    omega
  · omega

end NesMario.Endgame
