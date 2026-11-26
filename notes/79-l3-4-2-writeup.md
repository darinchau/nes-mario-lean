# 79 — 4-2: what is proved, what is measured, what is open (write-up draft)

Scope: the 4-2 segment, movie frames 6043 (4-2 area 1 loads) → 7723 (the frame whose inputs, applied in the
warp room, make `WorldNumber` become 7, i.e. 8-1). The question under test is the forum claim that a 4-2
gain of **≥ 13 frames** exists — the TAS reaches the 8-1 warping pipe 8 frames before the frame-rule
boundary, so ≤ 8 changes nothing and ≥ 13 would move the objective by one frame rule.

## 1. Certified lower bound

    4-2 ≥ 617 (ROM-forced) + 525 (underground) + 442 (warp room) = 1584      TAS = 1681      slack = 97

Hypotheses, and where each is discharged:

| # | hypothesis | where |
| --- | --- | --- |
| H1 | the underground leg covers ≥ 1288 px of ground | `notes/71` §3 (measured both ways) |
| H2 | the warp room requires ≥ 1080.5 px of travel | `notes/71` §3 + `notes/75` (the vine is the only alternative entrance and is dominated) |
| H3 | every player-driven frame advances ≤ 640 subpx (`16·16·40`), airborne included | `NesMario/Bounds/Physics.lean` (`advance_le`), `Jump.lean` (`jump_advance_le`, `airCap_le_40`) |
| H4 | `\|X_Speed\|` rises by ≤ 2 per frame from a stop, cap 40 | `Physics.lean` (`accel_step`) |
| H5 | the collision push advances 1 px (= 256 subpx), never more | `Door.lean` (`door_step`) — *conditional*, see §5 |

The one unresolved condition inside H2 is local: whether the third pipe of the warp room can be entered
from its **left** (which would delete the 90-frame rightward excursion). A block-buffer read says the pipe
occupies the floor at `x = 800..831` up to `y = 287`, leaving the lane `y = 288..303`, i.e. the entry is
from the left *along the floor*; what is not yet proved is whether some other route through the room beats
the excursion.

## 2. The two structural items, quantified

| item | TAS | certified floor | improvement available |
| --- | --- | --- | --- |
| the underground door (contact → cap speed, frames 6785..6843) | **55** | **33** (`crawlMeasured_floor`, `doorMinLocal_eq`) | ≤ 22, all of it in the 13-frame crawl |
| the warp-room excursion (`x 958 → 810 → 831`) | **90** | distance-bound (included in 442) | ≤ 34 for the whole warp leg |
| "rise above the lane and fly over" | — | **≥ 117** (`modeB_seq`) | −59: dead by proof |
| vertical climb of the vine route | — | 316 vs the pipe's 25 | −267: dead by proof |

So the structural lemmas capture at most `22 + 34 = 56` of the 97-frame slack, leaving the bound at
`≤ 1640`. The threshold for the claim is `1669 = 1681 − 12`. **The best case from the structural lemmas
alone is 29 frames short.**

That is the decisive arithmetic of this note: "no 4-2 gain of ≥ 13 exists" is equivalent to "the TAS is
within 12 frames of optimal on this leg", and the remaining 29+ frames are *diffuse* — the 48-frame
acceleration ramp (a 20-frame ramp is allowed by `accel_step`), 26 one-pixel hop frames, and per-frame
drift. Capturing them needs per-frame optimality proofs along the whole leg, i.e. a full step-function
model and a hand-verified optimality argument — not one more structural lemma.

## 3. Negative evidence (empirical)

31 118 exhaustive/local probes, zero improvements: full single-frame sweeps of the warp room (5712) and
the underground (7056), delay/advance/hold-A pads around the pipe and the door (2184 + 2688), and tail
re-anchoring after a prefix change (13 202). All evaluate the true objective (`WorldNumber == 7`).
Because every probe keeps the TAS's tail, this establishes **local optimality**, not optimality.

## 4. The one window, tested and closed

The only window large enough was the door's 22 frames, and it was entirely in the 13-frame crawl: a gain
would need contact later and *higher*, i.e. a box that passes above the column top instead of descending
into it (the TAS arrives at frame 6785 with `Y_Pos = 151`, feet 167, `vy = +4`). `tools/route/arc42.py`
tested that as an approach-planning problem: **12,915 runs** over four arc families, zero commits
(`notes/80`). The geometry explains it:

* the approach corridor has a **ceiling at `Y_Pos = 140` whose right edge is `x ≈ 457`**, and the column
  face is at `466.75`, so there are **4 frames at 40 px/frame** to descend `140 → 127` (ten px);
* the best arc arrives **one pixel too high** (`Y = 126` at `x = 466.75`), the contact forces `vx = 0`, and
  it resolves **upwards onto the column top** (`Y = 112`) — the high corridor, not a pass; the minimum
  wedge over all runs is **12** against the TAS's **28**, so no clean pass exists in this window;
* the high corridor is a **dead end**: with one post-window jump it does reach the door early (**6920**
  against 6995) at 40 px/frame, then runs into a wall at `x ≈ 788` and drops to the terrace at **speed 0**
  (810 at frame 7005 against the TAS's 888.6).

Two structural facts fell out and are worth keeping: family A (`A` held on the ground) is **dead** — the
walk caps at 24 and never recovers; and **`B` held in the air truncates the arc at `Y = 140`**, a trap for
any future arc search. So the door is worth ≤ 22 on paper, ~0 in practice, and the reason is a four-frame
vertical slot against a one-pixel overshoot — not a phase or a pad choice.

## 5. Honest limits

* `door_step` is conditional: "**if** the push fires **then** advance ≤ 256". The bridge is the observation
  (14 exact 1-px pushes, `PlatformCollisionFlag = 0` throughout) plus `notes/73`'s code reading, not a
  proof. `PlayerBGCollision $dc64` and the overlap test remain unmodelled.
* The 13-px crawl length is measured, not proved, so `≤ 22` inherits that.
* The 617 ROM-forced frames are measured over 12 `(GES, task)` spans (`tools/route/recheck55.py`), and the
  transitions are empirically non-quantized (`notes/72` §1, 16/16 commits with `commit = 7723 + k + (t−7173)`).
* The vine's 316 frames are measured, not proved.

## 6. Reproduce

```
python tools/route/arc42.py --help       # the 12,915-run door arc planner (notes/80)
python tools/route/recheck55.py          # every number in notes/71 (prints ALL CLAIMS OK)
python tools/lemtest/runall.py           # Lean model vs cynes, 12673/12673 states
python tools/lemtest/door.py             # 195/195 door frames matched
lake build && grep -c sorry NesMario/Bounds/*.lean   # 0
```

## 7. Verdict

* **Certified:** 4-2 ≥ 1584; the TAS is within 97 frames; the stay-above and vine route families are worse
  by ≥ 59 and ≥ 267 respectively.
* **Not certified:** no ≥ 13-frame gain exists. The bound cannot reach the threshold by structural means
  (29 frames short in the best case), and the probes are local. The one arc-sized window (§4) is now
  tested and closed too, so the residual risk is diffuse per-frame slack rather than a single missed spot.
* **Consequence for the objective:** if a ≥ 13-frame gain is found in that window, the 4:54.032 time moves,
  and the negative claim in the forum is wrong for a reason a search can demonstrate but a bound here
  cannot rule out.
