# 57 — 8-4 room 4: segment ledger, and where the 6 frames can and cannot be

Follow-up to notes/56. Question: room 4's certified floor is 690 but the TAS takes 696 — which parts of
those 696 frames are already provably optimal, and where can the 6 frames possibly live?

## 1. The reduction that makes this answerable

`Δx24 = 16·s` and `|s| ≤ 24` (notes/56 §3). After frame 16748 the TAS runs at exactly `s = 24` for every
remaining step (measured: the distinct speeds on 16749-17415 are `{24}`), i.e. at the proven per-frame
maximum. Two states therefore keep their relative lead from 16749 onward: no state can gain 1 unit on a
state that is already moving at 384 units/frame.

> **Lemma (sound).** If no reachable state at frame 16749 has `x24` greater than the TAS's, then the TAS's
> pipe-collision frame 17415 is optimal. (Everything after the ramp is cap-locked travel.)

## 2. Segment ledger

| segment | frames | content | status |
|---|---|---|---|
| **S1 ramp** `16719-16748` | 30 | `s: 0 → 24`, `x24 14336 → 19408`, `Σs = 317` | **frontier-tight** (§3): no state ahead at any of the 30 depths. Not yet a proof. |
| **S2 cap run** `16749-17415` | 667 | `s ≡ 24`, `Σs = 16008`, `x24 19408 → 275536` (`Δ = 256128 = 16·16008`) | **provably optimal**: every step is at the proven maximum 384 units (§1). |
| **S3 pipe wait + blackout** `17416-17467` | 52 | countdown to 0 at 17467 | fixed length, input-independent (prop84 §4: pads `$00/$01/$04/$80/$03/$0F` all identical) |
| **S4 room-5 load + exit** `17468-17589` | 122 | +26 to load, +96 vertical exit | fixed (prop84 §1) |
| **S5 room-5 tail** `17590-17867` | 278 | attack → axe state | 1:1 with the entry frame, PRNG phase carried (prop84 §5) |

So S2 cannot hide a frame — it is exactly at the proven cap — and S3-S5 are input-independent scripts.
**All 6 frames, if they exist, are in S1**, the 30-frame ramp.

## 3. Frontier: nothing is ahead of the TAS in S1

`tools/endgame/frontier84.py` does a BFS over 16719-16749, deduplicating on the full 2 KiB of RAM, keeping
the best 400 states per depth by `x24`:

| depth (frame) | states | max x24 | TAS x24 | lead |
|---|---|---|---|---|
| 2 (16721) | 64 | 14384 | 14384 | +0 |
| 5 (16724) | 1738 | 14528 | 14528 | +0 |
| 10 (16729) | 1698 | 14960 | 14960 | +0 |
| 15 (16734) | 1986 | 15632 | 15632 | +0 |
| 20 (16739) | 2304 | 16576 | 16576 | +0 |
| 25 (16744) | 1872 | 17968 | 17968 | +0 |
| 30 (16749) | 1488 | 19792 | 19792 | +0 |

Narrow alphabet `{00,01,02,03}×{–,A}` (8 pads) and wide (17 pads, adds B/up/down combos) give the same
final frontier point, `x24 = 19792` at frame 16749, with `s = 24` already reached — i.e. **the TAS is the
frontier**, not merely on it, for every frame of the ramp. By §1 that would settle 696.

Caveat: this is a *capped* BFS (400 states/depth) over a pad subset, so it is strong evidence, not a proof.

## 4. Where the 6 frames come from arithmetically

The 690 floor assumes `s` may use the ±24 row from frame 0 and ramp at `F = 1.1875`:
21 frames to reach 24 (`Σs = 273.375`), then 669 cap frames → 690.

The code caps the **grounded** water row at **16** (`MaxRightXSpdData[2] = $10`, `X_Physics` row 2). Re-run
`bound84.py`'s recurrence with "first `g` frames capped at 16, then 24":

| `g` (frames limited to the grounded row) | certified floor |
|---|---|
| 0 | 690 |
| 13 | 690 |
| 22 | 693 |
| 25 | 694 |
| **30** | **696** |

`g = 30` — the whole ramp — reproduces the TAS exactly. Reading it the other way: **the 6 frames are worth
exactly 9 ramp frames of early ±24-row access.** To prove 696 it suffices to prove that the ±24 row cannot
be held, on average, more than ~0.727/frame of speed gain before 16749 — the frontier says no input
sequence manages it, and the sweep in notes/56 §5 says why: every stroke outside 16741-16745 puts the
player in a lane where the corridor stops him.

## 5. What is left to prove

Single remaining lemma for room 4:

> **L4.** Starting from the TAS entry state at 16719, no input sequence reaches `x24 > 19792` by frame 16749.

L4 + §1 ⇒ 696 is optimal for the room. L4 is exactly the kind of statement notes/47 proved for the final
room (full-savestate BFS, TAS on the frontier at all 279 depths), so the machinery exists; the missing
ingredient is the same one as there: a *provable* state-space key that does not merge distinct physical
states (notes/54 L4: `$074A` bits 4-5 are live), which is what makes a BFS exhaustive rather than a beam.

## 6. Status

* S2 (667 frames, 96% of the room) — **provably optimal**;
* S3-S5 (452 frames) — fixed scripts, no frames available;
* S1 (30 frames) — frontier-tight empirically (8- and 17-pad alphabets), floor 690 as a relaxation,
  **696 if the grounded-row lemma holds for the ramp**;
* room-4 optimality at 696: reduced to **L4**, a 30-frame, single-room claim.
