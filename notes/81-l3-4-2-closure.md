# 81 — L3 round closure: 4-2 from frame budget to closed negative evidence

This note is the index and the verdict for the whole L3 4-2 round. Detail lives in `notes/71`–`notes/80`;
this page is what a reader should take away, and what the next round should not redo.

## 1. The claim under test

TAS speedrunning lore says a 4-2 improvement of about 13 frames exists (speedrun.com thread `ftyuh`,
video `4a36nWISWdE`). Our measurement: the TAS reaches the 8-1 warping pipe 8 frames before the frame-rule
boundary, so a 4-2 gain of ≤ 8 changes nothing and ≥ 13 would move the objective by one frame rule. The
question is therefore exactly: **does 4-2 admit a gain of ≥ 13 frames?**

## 2. What is certified

    4-2 ≥ 617 (ROM-forced) + 525 (underground) + 442 (warp room) = 1584        TAS = 1681        slack = 97

Hypotheses H1–H5 and where each is discharged are in `notes/79` §1. Machine-checked pieces
(`NesMario/Bounds/`, 0 `sorry`):

| lemma | statement |
| --- | --- |
| `accel_step` | `\|X_Speed\|` rises ≤ 2/frame from a stop, cap 40 |
| `advance_le` / `jump_advance_le` | every player frame advances ≤ 640 subpx, airborne included |
| `door_step` *(conditional)* | if the collision push fires, the frame advances ≤ 256 subpx |
| `door_cost_floor` | back to cap speed after a stop: ≥ 20 frames |
| `crawlMeasured_floor` | the measured 13-px crawl + re-acceleration: ≥ 33 frames |
| `modeB_seq` | rise 9 + cross above the lane: ≥ 117 frames (so "stay above" is ≥ 59 *worse*) |
| vine (notes/75) | the vine entrance costs 316 vertical vs the pipe's 25 (≥ 267 worse) |

## 3. Why the claim cannot be certified from the bound

Structural items capture at most `22 (door) + 34 (warp) = 56` of the 97-frame slack, so the best case is
**1640** against a threshold of **1669** (= `1681 − 12`). The best case is **29 frames short**. Restated:
"no ≥ 13-frame gain" is equivalent to "the TAS is within 12 frames of optimal on this leg", and those 12
frames are not structural — they are the 48-frame acceleration ramp (a 20-frame ramp is allowed), 26
one-pixel hop frames, and per-frame drift. Getting there needs per-frame optimality proofs, not another
lemma.

## 4. What the searches did and did not do

| campaign | runs | improvements |
| --- | --- | --- |
| single-frame sweeps (stall 6700–7000, warp room 7247–7722, tail 7650–7712) | 276 + 7056 + 5712 | 0 |
| pad families around the door and the pipe (delay / advance / hold-A / jump / no-jump) | 2184 + 2688 | 0 |
| tail re-anchoring after a prefix change (`resync42.py`) | 13 202 | 0 |
| jump-arc planner at the door (`arc42.py`, four families) | 12 915 | 0 |

**44 033 probes, zero improvements.** All of them keep the TAS's tail, so this establishes *local*
optimality only. It is still the strongest empirical statement available and it is what the write-up arms
the negative claim with.

## 5. The geometry that closed the door

The 58-frame stall is a tile collision with a **one-lane tunnel**: free space only for `Y_Pos ≤ 127`
(box bottom ≤ 143), and the terrace he is pushed onto is at `176`. The approach corridor's ceiling ends at
`x ≈ 457`, the column face is at `466.75`, so there are exactly **four frames at 40 px/frame** to descend
`140 → 127`. The best of 12 915 arcs arrives **one pixel too high** (`Y = 126`), the contact zeroes `vx`,
and the collision resolves *upward* onto the column top — into a high corridor that is faster to the door
(**6920 vs 6995**) and **dead-ends at `x ≈ 788`**, dumping him on the terrace at speed 0 (810 at frame
7005 against the TAS's 888.6). Minimum wedge over all runs: **12** against the TAS's **28**. There is no
clean pass in this corridor, so the TAS's crawl is not a mistake — it is the only continuation.

## 6. Conventions for future legs

* **`A` held on the ground caps the walk at 24 and never recovers** — a whole arc family is dead on
  arrival if `A` is left held.
* **`B` held in the air truncates the arc at `Y = 140`** — release to `A+RIGHT` when searching arcs.
* **`Y_HighPos` (`$00b5`) is the y high byte**: a falling player wraps `Y_Pos` through 0–127, so a
  "reached the lane" test must require `Y_HighPos < 2` and `GES ∉ {6,11}`. This produced a false 25-frame
  "gain" at frame 6706 before it was caught.
* **State amplification is huge**: 13 runs with an *identical* 40-frame arc end up 30 px apart at frame
  6900. Any prefix-only search must budget for tail re-synchronisation, and `resync42` says
  re-anchoring the existing tail will not do it.
* **Block buffers are prefetch**: `Block_Buffer_1 = $0500` (even pages), `Block_Buffer_2 = $05d0` (odd
  pages) — *not* `$0600`; `GetBlockBufferAddr` is `$9be1`.

## 7. Verdict and next

* 4-2 is **closed as negative evidence**: certified bound, both alternate route families excluded by
  proof, the one arc-sized window tested and closed, and 44 033 probes with no improvement.
* The ≤ 8-frame possibility is untouched and *cannot* be closed by this instrument; a genuine gain, if it
  exists, is in the diffuse slack and needs the per-frame optimality programme.
* Reproduce: `recheck55.py` (always `ALL CLAIMS OK`), `lemtest/` (12 673/12 673 model-vs-ROM states,
  195/195 door frames), `arc42.py`, `lake build` clean.
