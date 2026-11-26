# 90 — Task brief: `$0400` in 8-4 room 4, searched *and* closed

Written as a work-package brief for an isolated worktree. Read this file first, then
[89](89-water-pipe-proof.md) (correction section at the end), [49](49-vram-overflow.md),
[85](85-room4-optimal.md), [84](84-consolidation.md).

## 1. Why this package exists

`notes/85` closed 8-4 room 4 at **gap 0** using a *conditional* lower bound: the water-room DP
(`NesMario/Endgame/L4DP.lean`, `tools/endgame/model84.py --dp`) requires the pipe contact position
`x24 ≥ 275536` (`T` in `275152 < T ≤ 275536`), and the room's travel requirement `16325` units
against a DP maximum of `16325` at 696 frames. The remaining hole in the *unconditional* claim is
the premise that the player's X advances only by `16·Σ$57` — the "no other displacement" premise —
which is exactly what the VRAM-buffer primitive in note 89 would violate if it could write
`SprObject_X_MoveForce $0400` (slot 0 = the player's horizontal sub-pixel) during room 4.

Two arms, in this order. **Arm A can refute the whole question cheaply; Arm B is the thing we
actually want to keep.**

## 2. Established facts — do not re-derive

Memory map and the primitive (`notes/49` §1, verified by `tools/vram/static.py --check`):

* `VRAM_Buffer1_Offset $0300` (1 B), `VRAM_Buffer1 $0301..$033f` (63 B),
  `VRAM_Buffer2_Offset $0340` (1 B), `VRAM_Buffer2 $0341..$0362` (35 B).
* Buffer-1 appenders store at `$0301 + $0300` with **no bounds check**
  (`PrintStatusBarNumbers $8f06` up to 16 B, `GetPlayerColors $85f1` 8 B, `PutBlockMetatile $8a88` 11 B, …).
  The **64th byte queued lands on `$0340`**.
* The next column sweep writes `$0341+b .. $0341+b+29` (`RenderAreaGraphics $88ae`, 30 B) and
  `$0341+b .. $0341+b+28` (`RenderAttributeTables $896a`, 29 B), where `b = $0340`.
  A full sweep is `4×29 + 28 = 144` bytes, so it reaches `$0400` iff **`b ≥ 48`**, and the 8-bit
  index caps every buffer-2 store at `$0440`.
* `WriteBufferToScreen $8e92` is a *read* path only (`lda ($00),y` / `sta PPUDATA`); it can read
  `$0400` into VRAM but never writes it. Do not confuse the two directions.
* `SprObject_X_MoveForce $0400` has exactly **two** store sites in the whole ROM:
  `$bf34 lda/sta SprObject_X_MoveForce,x` in `MoveObjectHorizontally $bf0f`, plus the indirect
  carry add `$bf3e` into `SprObject_X_Position,x`. Nothing else writes the page — so any other
  `$0400` write must come from an 8-bit-indexed buffer store running off its page.
* Frame-620 forced-offset probe (`tools/vram/exp.py render --frame 620 --vals 56 62 63 64`):
  a sweep at `b = 56/62/63/64` writes `$0400 ← 23 / e0 / 23 / 01`. **The value is whatever the
  column writer emits**, one of a small set of tile/attribute bytes — not a free choice.
* The route's own two overflows (frames 5553 and 12480) put a *score digit* in byte 63, giving
  `b = 2` and `b = 7`. Nowhere near 48.

Room 4 (`notes/85` §2, `.cache/cynes_ram_17868.npy`):

* Room 4 = frames **16719 … 17414**; `GameEngineSubroutine` becomes 2 (pipe) during frame 17414.
* Buffer 1 peaks at **21** bytes in room 4; `$0400` is the player's live accumulator there.
* At the *frame of* each area load `$0400` holds the previous room's accumulator; from the next
  frame on it is 0 (player object reinitialised). So a write has to happen inside room 4 to count.
* Poking `$0400` wholesale at 17300/17413 did nothing helpful: no earlier pipe entry for any of
  `0x00`/`0x30`/`0x60`/`0xff`, and **values ≥ `$80` freeze Mario** (`GES` stays 8, `x` stuck at
  `$0432` for 8+ frames, axe never reached). So "just add sub-pixel" is wrong as a model of the
  gain — the value must be one the sweep actually produces, and it must not trip a side collision
  with the pipe rim.

## 3. Arm A — search room 4 for a reachable `b ≥ 48`

Question: **within frames 16719…17414, can pads make byte 63 of the queued buffer-1 data be ≥ 48
while a column render is pending, and does the resulting `$0400` value move the pipe entry
earlier?**

1. Extend the existing hill-climb in `tools/vram/reach.py` (currently maximises `$0300`/`$0340` over
   a window) into a variant that scores two things per candidate run:
   * **reach**: the largest `b = $0340` value actually consumed by a sweep inside room 4, and
   * **landing**: which of `$0400..$0408` that sweep wrote and with what byte values.
   The target is not occupancy per se — occupancy ≥ 64 is necessary, `b ≥ 48` is the real gate.
2. Only *then* price it: the queue has to be built while `VRAM_Buffer_AddrCtrl $0773 == 6`, i.e.
   during a pending column render (longest observed run 12 frames on the route; `UpdScrollVar
   $af6f` returns early while `$0773 == 6`, and it is the only place `$0340` is reset to 0, `$af8a`).
   Each appended entry needs a real scoring event, so state the frame cost of building the queue
   and compare it against the 3-subtick (≈ 0.19 px) shortfall the bound leaves.
3. If a `b ≥ 48` landing exists, replay the room from that state **with the TAS pads** and report
   the pipe frame. A gain only counts if the entry frame drops below 17415 *and* the queue-building
   time is smaller than the frames saved — report both numbers, not just the second.

## 4. Arm B — formalise the closure (the deliverable worth keeping)

`NesMario/Bounds/Vram.lean` (new file):

1. **Span lemma.** From the ROM's store sites, prove: every buffer-1 append writes within
   `[$0301+off, $0301+off+15]` for `off = $0300 < 256`, every buffer-2 claim/attribute write
   within `[$0341+b, $0341+b+29]` for `b < 256` — hence **no VRAM-subsystem store outside
   `$0300..$0440`**, and in particular none at `$0400` unless `b ≥ 48`. This is a static statement
   about 8-bit indexing; it should be `by decide` over the small index domains, in the style of
   `NesMario/Bounds/Blocks.lean` and `NesMario/Bounds/Scenery.lean`.
2. **Occupancy lemma, conditional then discharged.** Prove `B1len ≤ 63 ∧ b ≤ 47` ⇒ no `$0400`
   write. Then attempt the discharge for room 4 specifically: the frame-4 occupancy bound
   `B1len ≤ 47` (say) over `16719…17414`, proved from "each append is a status-bar event and the
   drain window is ≤ 12 frames". If the discharge needs an assumption you cannot prove from the
   ROM, say so explicitly and leave it as a named `Prop` hypothesis — a conditional lemma with an
   honest hypothesis is worth more than an `axiom`.
3. **Compose with `L4DP`.** State the room-4 result as: *if* the only writes to `$0400` in the room
   are accumulator integration (`$bf34`, `$bf3e`) — now a corollary of (1)+(2) rather than an
   observation — *then* the DP's `16325` bound and the `275536` threshold give 696 frames
   unconditionally. Keep `NesMario/Endgame/L4DP.lean` as-is; import and use it.

Gates for the Lean side: `lake build` green, `lake build` output has no `sorry`, and
`#print axioms` on each new theorem shows only `propext`/`Classical.choice`/`Quot.sound` — the repo's
convention is kernel `decide`, **not** `native_decide` (see the L1 fix in `notes/84`).

## 5. Rules for this worktree

* Additive only: new files under `NesMario/Bounds/`, `tools/vram/`, one note `notes/90-*.md`
  (this brief) plus your results appended to a new `notes/91-*.md`; a README index row.
* **Do not touch** `NesMario/Machine.lean`, `NesMario/Ppu.lean`, `NesMario/Cpu.lean`,
  `NesMario/Nes.lean`, or anything under `NesMario/Gen/` — the generated model is kept in sync by
  hand and a subagent edit there costs a full G2/G3 re-verification.
* Every number in the note must be reproducible by a committed script under `tools/vram/`, run
  from the repo root with `PYTHONUTF8=1`.
* Commit in scoped pieces on the worktree branch; do not merge to `main` yourself.

## 6. Report back

State, in this order: (a) whether Arm A found a `b ≥ 48` landing in room 4 and its frame cost;
(b) which Lean lemmas are proved, which are conditional, and on what hypothesis; (c) the exact
commands that reproduce both; (d) anything that would change the `16325`/`275536` numbers.

---

## 7. Journal — round `8-4-room-4-scan` (this worktree)

*Hypothesis P is refuted, and neither arm is needed for the room-4 frame count; the package's
remaining value is the Vram.lean closure as a reusable lemma. See notes/91 and notes/92.*

* **The question changed.** `$0400` is not the lever. The pipe entry is the block-buffer side check
  (`ChkPBtm $ddbb`), which reads a *cell* whose column comes from `$86 + 13` only — the sub-pixel
  `$0400` never enters the collision (`$e3f7`–`$e3ff`). So the earlier framing ("can a `$0340`
  overflow steer a `$0400` write that buys the entry early?") is closed as *impossible in principle*:
  a `$0400` write cannot move the tested column. The real blocker is the player's *landing* `x24`
  against the pipe's column 68 (threshold `x24 >= 275200`; `notes/92` §1).
* **Hypothesis P (notes/69 §4 "position window vs scroll phase") refuted.** Freezing the scroll
  "removes the constraint" only in the 32 px cell window; the level column stays at `x24 +/- 32`,
  and the WP's landing window is 4.4 px wide (`notes/69` §4), so every schedule that lands there
  has `x24` within that 4.4 px — the window cannot be widened by the scroll phase. The `k*` "double
  count" of `notes/69` is the same 3: the guarantee is `3(10.67 + 0.33) = 33` px, not 32, which is
  exactly why the `b >= 48` budget in §2 is the wrong yardstick for the *position* question.
* **Arm A (`b >= 48`) status.** Still unexplored *as a search*, and no longer load-bearing for room 4:
  the run's own `$0340` never exceeds a few bytes there, and even a full sweep to `$0400` could not
  change `$86`. Keep it for the Lean arm only.
* **Arm B (formalisation) status.** The premise to formalise is now narrower and cleaner: (i) the
  collision's column is `($86 + 13)` with the page LSB (no `$0400`), (ii) the buffer cell is
  `buffer1[0x60+4]` = level column 68, (iii) the renderer is at or ahead of the player's page.
  §1–§5 of notes/92 are the paper proof; `NesMario/Bounds/Vram.lean` is the home for it.

