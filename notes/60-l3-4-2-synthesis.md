# 60 — 4-2: what the four worker results say together

Worker branches: `NesMario/Bounds/Jump.lean` + `tools/lemtest/` (vertical physics), `notes/57b-sprite-2e.md`
(sprite `$2e`), `notes/57-obstruction.md` (the obstruction), `notes/58-vine-scope.md` (vine present vs
absent). This note is the combination, and it changes what the negative evidence is allowed to say.

## 1. The four verdicts

| worker | question | verdict | artifact |
| --- | --- | --- | --- |
| jump | vertical physics | **proved**, axioms `[propext, Quot.sound]`, 0 `sorry`: `Y_Speed ∈ [-5,4]` px/frame; vertical move **≤ 6 px/frame** (`ymove_per_frame_le`, 1535 subpx); apex of a jump **≤ 82.5 px** (`jump_apex_le` 21120 subpx, 87.5 px with an impulse-frame warm-up); ceiling hit sets `Y_Speed := 1`, i.e. you fall on the bump frame (`ceilingHit_falls`); **airborne horizontal advance ≤ 640 subpx/frame** (`jump_advance_le`) | `NesMario/Bounds/Jump.lean` |
| sprite2e | what is sprite `$2e`? | `PowerUpObject` in slot 5 (the mushroom from the bumped brick at f = 6779): a pickup, never solid, never carrying; `PlatformCollisionFlag` is `$00` for all of 6740..6920; the area's 7 lift objects (`$26`×2, `$27`×5) first spawn at f = 6932, ≥ 180 px ahead | `notes/57b-sprite-2e.md` |
| obstruction | what stops Mario? | a **tile** collision: brick/pipe column at `x 480..511` with solid `y 32..95` and `y 144..207`, leaving a **48-px one-lane tunnel at `y 96..143`**; strict stall 15 frames (6786..6803), the rest is the climb and the traverse | `notes/57-obstruction.md` |
| vine | does 4-2 have a vine, and is it cheaper? | **exactly one** vine brick (`ptr 0x41`, ROM `0xad08` = `03 85`, page 4 col 0 row 3 → `x = 1024`, `y = 80`); the `Vine_AutoClimb` exit re-enters the warp room through `AreaPointer $2f` as an **alt-2 entrance**, and `VineEntr $b0ac` needs `VineHeight == $60` *in that room*: **316 frames**, vs the pipe's **25**. Dominated by ≥ 267 | `notes/58-vine-scope.md` |

## 2. What combines cleanly

* **The horizontal bound survives jumps.** The 525-frame underground floor used `advance ≤ 640` per frame;
  `jump_advance_le` gives the same cap while airborne, so no frame of the leg can beat 640 subpx, on the
  ground or in the air. The 1584-frame bound is therefore unaffected by the vertical model.
* **The warp-room leg is now unconditional.** Every route to 8-1 through 4-2 must pass through the warp
  room, and the only two ways in are the pipe (25 frames) and the vine (316 frames). The vine is priced
  out, so the 1080.5-px path inside the room is part of any competitive solution. The one remaining
  condition on the 442-frame warp bound is unchanged and local: whether the third pipe is enterable from
  its left. (The result also kills the "TAS author does redundant, entertaining things" hypothesis *for
  the vine*: the vine route exists, is well-formed, and is 267 frames slower.)
* **The stall is a door, not a wall.** The 15-frame strict stall is a side collision with the column at
  `x 480`; passing the column requires the box to be in `y 96..143` while crossing it, i.e. a rise of
  ≈ 65 px. `jump_apex_le` says 82.5 px is available, so the door is **passable**, but only near apex.
* **The sprite and the lifts are not the mechanism** at the stall: `PlatformCollisionFlag = 0` throughout,
  and no lift is within 300 px of it. That closes the "sprite carry" loophole in the 525-frame argument
  from the data side (the bound never needed it closed, but a carry would have *loosened* nothing and a
  ride could have loosened the entry cost).

## 3. What does **not** combine — the honest part

The 63-frame underground slack is **not certified as forced**. The certified split is

    617 (ROM) + 525 (underground floor) + 442 (warp room) = 1584    vs the TAS 1681

and the 63 underground frames sit in a **coupled** manoeuvre: rise ≈ 65 px into a 48-px lane (13+ frames
of vertical motion, at ≤ 6 px/frame) while horizontal progress through `x 480..735` is capped by the
column. Every component of that sentence is now either proved (`Jump.lean`) or measured (`obs42.py`), but
the *coupling* — "you cannot be at `v = 40` in the lane before frame k because the rise costs k frames
and the lane is only 48 px tall" — needs block collision and depenetration in the step function, which no
branch has yet (`PlayerBGCollision $dc64`, `BlockBufferColli_Head/Feet`, `ImpedePlayerMove $df4b` are all
absent; `notes/56` §2 lists them).

Consequence, stated plainly:

* **Certified:** 4-2 ≥ 1584 frames; the TAS is within 97 frames of optimal. The slack is **diffuse**: the
  door is worth at most 22 of the 63 underground frames (§6), the rest is spread over the acceleration
  ramp (48 frames of ramp where the bound allows a 20-frame one) and the 26 one-pixel hop frames.
* **Not certified:** "no 4-2 gain of ≥ 13 frames exists". The 31 118 exhaustive/local probes
  (`notes/55` § searches) found nothing, but they inherit the TAS's tail, so they establish *no small
  local improvement*, not optimality.
* **What would close it:** a step function with terrain + collision + depenetration, then an entry-cost
  lemma at the door. Budget: raise the Lean tree from `Bounds/` to `Step/` (as scoped in `notes/56` §3).

## 4. Next actions

1. Fix `tools/route/rommap.py`'s object decode with the rules verified in `tools/trace/enemydata.py`
   (`Inc2B` = +2 bytes, page control = 3 bytes, row `$0e` = 3-byte area pointer, `b0 & 0x0f == 0x0f` =
   page control). Its "nothing solid at `x 480..511`" line is currently wrong and misled one round.
2. Port `Jump.lean`'s vocabulary into the step function: `PlayerBGCollision $dc64` head/feet cases and
   `ImpedePlayerMove $df4b` (the `+1 px`, `X_Speed := 0`, `SideCollisionTimer := $10` triple is already
   specified in `notes/57` §5).
3. Then the door lemma: from any state at `x ≤ 480` with the column ahead, reaching `x ≥ 736` costs at
   least (rise frames) + (traverse frames), and compare against 588 − (frame of first contact).

## 5. Scope note: ACE is not a threat to this bound

The SMB1 "game end glitch" (arbitrary code execution) is a **Second-Quest** route — the published TAS
(TASVideos #10297, 5:29.957, console-verified) plays the second quest, dies on purpose, kills Bowser and
touches the axe before ending the game through ACE, and it is *slower* than the natural any% route
(Kosmic's own framing, polygon.com 2026-04-02). The trigger needs enemy-slot manipulation, not a 4-2
locality. So a 4-2 sub-lower-bound does not have to be conditioned on ACE being unreachable there: ACE
is a different objective, not a shortcut on this one. (`tools/route/ace_scope.py` was an attempt to
replay `SMB_GameEndGlitch_ACE_TAS.bk2` through cynes; it desyncs against the NES ROM for the
Second-Quest reason above and was removed rather than shipped broken.)

## 6. Round 2 — the door lemma (`notes/61-l3-door-lean.md`, `NesMario/Bounds/Door.lean`)

Proved, axioms `[propext, Quot.sound]`, `lake build` clean:

| theorem | statement | frames |
| --- | --- | --- |
| `door_cost_floor` | from `v = 0` to cap speed on any run | **≥ 20** |
| `crawlMeasured_floor` | the measured 13-px crawl + re-acceleration | **33** |
| `doorMinLocal_eq` | local door minimum (`decide`) | **33** |
| `modeA_total` | clip a 76-px column (`76` crawl) + re-accel | **≥ 96** |
| `modeB_seq` | rise 9 + cross `D = 268` above the lane | **≥ 117** |

Measured reference: the TAS's door region is **55** frames (first blocked frame 6785 → first cap-speed
frame 6843; the coordinator's earlier table said 6840, the trace says 6843 — 3 frames, reconciled here).

What the lemma buys, in order of strength:

1. **A route family is dead by proof, not by search.** "Get above the lane and stay above it" costs
   `≥ 117`, i.e. `≥ 59` worse than the TAS's 55. No search is needed to dismiss it.
2. **The door cannot be free.** Any transit clips the column, and re-acceleration is `≥ 20` frames.
3. **The door is worth at most 22 frames** (55 − 33), and all of it is in the 13-frame crawl; the 20-frame
   re-acceleration is proved forced. So a ≥ 13-frame gain is **not excluded** by this bound, but it would
   have to be a near-total elimination of the crawl — i.e. contact later and higher, not faster recovery.
4. The leg bound itself stays **1584**: the crawl is only 13 px, so the distance term already covers it.

Honest limit: `door_step` is conditional ("if the push fires then advance ≤ 256 subpx"); the "it fires"
bridge is the observation plus `PlatformCollisionFlag = 0`, not a proof. `PlayerBGCollision $dc64` is
still the missing organ.
