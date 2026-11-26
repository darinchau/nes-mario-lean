# 68 — 8-4 room 4: the 24 px/frame cap, proved, and the certified floor of 690

Room 4 of 8-4 (`16718`-`17415` in the TAS, water area: `AreaType $074E = 0`) is the one room in
the run where a frame saved at the end would already be a frame saved overall — the room ends at a
side-pipe collision and everything after it is a fixed-length script (notes/54, notes/scratch/prop84.md
§1: collision → blackout 52, → room load +26, → room-5 control +96, all input-independent).

Handoff L2 asked two questions:

1. does a frame saved inside room 4 survive the room transition?  — **yes**, 1:1 (notes/scratch/prop84.md §3);
2. can the horizontal speed exceed 24 sixteenths of a pixel per frame in water? — **no**, and this note
   proves it from the ROM instead of sampling pads.

## 1. Target statement

> Given the TAS entry RAM state at frame `16719` (`GameEngineSubroutine $000E = 8`, `AreaType $074E = 0`,
> `x24 = 14336`, `Player_X_Speed $0057 = 0`), no input sequence inside the room can make the pipe
> collision (`$000E = 2`) latch before frame 17415 (696 frames), **or** it can be shown exactly how
> many frames are left open.

Reduction: after the collision, the exit is a fixed script (`$06DE` countdown, blackout, room-5 load,
96-frame vertical exit), so room-4 optimality ⇔ earliest collision frame.

## 2. Units (this is where notes/47-48 went wrong)

* `Player_X_Speed $0057` is in 1/16 px per frame (`$BF09`: `s << 4` into the `$0400` sub-pixel byte).
* `x24 = $006D·65536 + $0086·256 + $0400`, i.e. 256 units per px — so speed 24 = 1.5 px/frame = 384 units.
* `$0057 = 24` is *not* "40 px/frame"; the old "336 frames of slack" in the handoff was cap-40 arithmetic
  (40·16 = 640 units/frame) applied to a cap-24 room. Correct cap: 384.

The TAS's own numbers, measured (`bound84.py --tas`), confirm the reduction is purely horizontal:

    TAS: 696 frames, sum(s) = 16325 s-frames = 261200 x24 units (1020.3 px)
      mean s = 23.455 (1.4660 px/frame);  player state histogram {0: 25, 1: 671}

16325 · 16 = 261200 = 275536 − 14336, exactly the distance from the entry x to the collision x.

## 3. The cap, proved

Claim: in room 4, `|$0057| ≤ 24` on every frame, for every input sequence.

(a) `$0057` is written by exactly these instructions (whole-ROM scan):
`$B02C` (KeepOnscr, 0), `$B221`/`$B22B` (EnterSidePipe, 8 or 0), `$B5C0` (skid, 0),
`$B5ED`/`$B5F7`/`$B60B`/`$B615` (ImposeFriction, clamped), `$D958` (KillPlayer, dead),
`$DE1A`/`$DE8E` (axe/victory, after the room), `$DF6D` (block-impede, 0). None writes 24+.

(b) The clamps are `MaximumLeftSpeed $0450` / `MaximumRightSpeed $0456`, written only in
`GetXPhy $B55E` from `MaxLeftXSpdData $B440` / `MaxRightXSpdData $B443`:

| row `Y` | why this row | left | right | gate |
|---|---|---|---|---|
| 0 | airborne and `\|$0700\| ≥ $19` (25) | −40 | +40 | needs speed ≥ 25 |
| 1 | airborne, `\|$0700\| < 25` (ChkRFast) | −24 | **+24** | water |
| 2 | grounded in water (ProcPRun → ChkRFast) | −16 | **+16** | water |
| 3 | `GameEngineSubroutine = 7` (room entry) | −24 | **+12** (`$B446`) | entry only |

(c) `$0700` (`Player_XSpeedAbsolute`) is written only by `SetAbsSpd $B620` = `|$0057|`.

So row 0 — the only ±40 row — is gated by `$0700 ≥ 25`, i.e. by `|$0057| ≥ 25`. Take the induction
hypothesis `|s_k| ≤ 24` and `|$0700_k| ≤ 24`. Then in water `X_Physics` can select row 0 only if
`|$0700| ≥ 25`, contradiction, so it selects row 1 (cap 24) or row 2 (cap 16) or row 3 (cap 12);
`ImposeFriction` maps `s ∈ [−cap, +cap]` into `[−cap, +cap]`, and `SetAbsSpd` keeps `$0700 = |s| ≤ 24`.
The base case is the room entry: `EnterSidePipe $B21F` (*"lda #$08; sta Player_X_Speed"*) forces
`s ∈ {0, 8}`, and while `GameEngineSubroutine = 7` row 3 caps `s ≤ 12`. Hence `|s| ≤ 24` throughout. ∎

Two corollaries:

* `Δx24 = 16·s ≤ 384` per frame from the player's own motion.
* Other writers of `Player_X_Position $0086` cannot help: the whirlpool pulls (`$B81F/$B833`) are dead
  in this room (`Whirlpool_Flag $047D = 0` on every frame, measured), `KeepOnscr $B013` only clamps,
  `ImpedePlayer $DF75` pushes *against* the motion, `$9134/$B410/$DEAD` are load/entrance/axe code.
  So `Δx24 ≤ 384` holds for the whole room.

## 4. Certified floor: 690 frames (6 below the TAS)

With the cap proved, the only remaining freedom is how fast `s` grows. The largest per-frame growth the
ROM can produce for a rightward run is `FrictionData[1] = $98 = 152/256 ⇒ 0.594`, doubled to **1.1875**
when `PlayerFacingDir ≠ Player_MovingDir` (the 16-bit `asl/rol` at `$B584/$B586`; pressing L+R sets
facing `= 3` while moving right, which is exactly why the TAS's ramp frames are `$03`).

`tools/endgame/bound84.py` maximises `Σ s_k` under `s_{k+1} ≤ min(24, s_k + F)`:

    F = 0.5940 -> 700 frames      F = 0.8125 -> 695
    F = 0.7270 -> 697             F = 1.0000 -> 692
    F = 1.1875 -> 690  <- code-proven maximum

TAS = 696. So the horizontal rules give a **sound floor of 690 frames**, and 696 is inside the 6-frame
window that the relaxation leaves open. Anything at `F ≤ 0.727` would already prove 696 optimal.

### What 690 is conditional on (and what it is not)

The *physics* in §3 (`|s| ≤ 24`, `Δx24 = 16·s`, `Δs ≤ 1.1875`) is unconditional: it holds for every
input sequence from every entry state with `|s| ≤ 24`. Only the *arithmetic* has inputs:

| input to the 690 | value used | where it comes from | sensitivity |
|---|---|---|---|
| entry speed `s_0` | 0 | measured at 16719; *forced* by the 96-frame GES-7 entrance (no direction held ⇒ `ImposeFriction` decelerates to 0) | `s_0 = 8 → 685`, `s_0 = 12 → 683`, `s_0 = 24 → 681` |
| entry `x24` | 14336 (56 px) | scripted by the entrance (pipe exit position) | ±16 px ⇒ ∓1 frame |
| target `x24` | 275536 (1076.3125 px) | pipe latch `$DDC6` is a *tile* test (`$6C`/`$1F`), so the latch happens on the first frame with `x ≥ 1076` px, i.e. `x24 ∈ [275456, 275840)` | floor is 690 over that whole range |

So: **690 is unconditional over inputs inside the room, given the TAS's entry state** (which is exactly
the scope of L2). The handoff's old `681` is the `s_0 = 24` row — the bound you get if the room could be
entered already at cap speed, which it cannot: `EnterSidePipe` forces 8 or 0 and row 3 caps 12.

## 5. Chasing the 6 frames (measured, cynes)

`tools/endgame/ramp84.py` (A-timing and direction sweeps, all from the frame-16719 savestate, all
pads otherwise the TAS's own; collision = `$000E = 2`):

| variant | stroke / window | collision | note |
|---|---|---|---|
| TAS | one stroke at 16741 | **17415** | `s` hits 24 at 16748 |
| one-frame stroke at `t0` | **16741…16745 all give 17415** | 17415 | 5-frame plateau, no gain |
| one-frame stroke at any other `t0` (22 values) | — | **none** | stalls, x24 0…156160 (0…610 px) |
| A held every frame from `t0` (27 values, 16719…16745) | — | **none** (27/27) | stalls |
| `$01` forced into the ramp frames | — | 17415 | no change (R already held) |
| `$03` forced, 16719-16761 | — | **none** | stalls at x24 15 968 (62 px) |

Interpretation: the lever that matters is *not* horizontal at all. Accelerating harder (`$03`, i.e.
1.1875/frame) or swimming earlier both move the player into a different vertical lane and the corridor
stalls them. The stroke must land in the 16741-16745 window (5 frames of slack, zero gain), and every
stroke outside it dies. That is a **geometry** constraint, and it is what has to be modelled to get
690 → 696.

## 6. What a 696 proof needs (plan, wt1-style)

1. **Done** — horizontal model: `Δx24 = 16·s`, `|s| ≤ 24`, `Δs ≤ 1.1875` (§3, §4).
2. **To do** — vertical model: `ProcJumping $B48B` → `InitJS $B4A0` (`JumpSwimTimer = $20`,
   `Player_State = 1`, `VerticalForce` from `JumpMForceData[5..6]`, gravity `FallMForceData[5]`,
   `PlayerYSpdData[5] = −2`), plus the `$B4F0` clamp (`y < $14 ⇒ Player_Y_Speed = 0`).
3. **To do** — room geometry: the water section's tile data (area `$65`… the level header decoded in
   notes/54 §4) → the corridor's solid cells as a function of x, and the through-lane it forces.
4. **Then** — a reachability bound: with `|s| ≤ 24` and the lane constraint, `s` cannot exceed ~0.727/frame
   average over the 29-frame ramp, which puts the floor at 697 ≥ 696.

Steps 2-4 are the same shape as the final-room model; nothing in §3/§4 blocks them.

## 7. Status

* cap 24 in room 4: **proved** (induction, §3);
* `Δx24 = 16·s ≤ 384`: **proved** given the cap (§3 corollaries);
* certified lower bound: **690 frames** from the TAS entry state;
* stroke window: 16741-16745 all give the TAS's 17415 — no gain, no loss (measured, §5);
* room-4 optimality at 696: **open**, gap 6 frames, gap is vertical/geometry (measured, §5);
* L2's original "at most 5 frames" question: the cap-24 correction stands (notes/67), and the frame
  saved inside the room does reach the axe 1:1 (prop84 §3).
