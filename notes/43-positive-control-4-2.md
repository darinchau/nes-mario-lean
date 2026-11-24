# 43 — Positive control: can the harness find an earlier 4-2 area change? (task S1)

Hypothesis → method → observation → conclusion. All numbers below were produced locally in
this worktree; every command is reproduced verbatim in §7. Nothing here is copied from memory
of a forum post — the two source threads are quoted verbatim from the fetched text saved in
`.cache/thread_pcbyu.txt` and `.cache/thread_ftyuh.txt` (fetched 2026-11-24 via
`https://r.jina.ai/https://www.speedrun.com/smb1/forums/<id>`; the original
`http://dehacked.2y.net/microstorage.php/...` movie links are dead — HTTP 422/gone).

**Gate status: G1 = (b) NOT FOUND, with a coverage account and a mechanism finding (§5, §6).
G2 = PASS (§7). G3 = this note.**

---

## 1. Hypothesis

HappyLee's `happylee_4m54_032_official.fm2` reaches the 4-2 → 8-1 area change at tool label
**7723** (the change is observed while stepping pad index 7722, which presses **Down** `0x04`
into the warp-zone pipe). Maru370 published a 1-frame improvement of 4-2, so a *sound*
route-search harness must be able to exhibit an area change at label **≤ 7722** somewhere in
R-frames 6584–7722. If it cannot, either the improvement is outside the searched space (must be
stated precisely) or the harness is unsound.

Gates: **G1(a)** found + verified in cynes *and* Lean; **G1(b)** not found + precise coverage
account; **G2** every run reproducible; **G3** this note.

## 2. What Maru370 actually published (step 1, sources)

**Thread A — "SMB1 Perfect 4-2 TAS", `speedrun.com/smb1/forums/pcbyu`, Maru370, ~7 years ago.**
A level-only TAS of 4-2 ("using the most optimal routes and movement"), movie link
`http://dehacked.2y.net/microstorage.php/info/1138750230/SMB1Perfect4-2TAS.fm2` (dead). Verbatim:

> Doing the wall clip requires subspeed manipulation and specific movement in order to push
> Mario's screen position more. If the movement is not optimal, frames will be lost performing
> the clip and getting to x-position 132 ($3ad).

> The one frame improvement to the warp zone compared to HappyLee's 2011 warps TAS (and every
> other speed-oriented SMB1 warps TAS from late 2004 onward) is barely possible and was subpixels
> away from not being possible.

> I hope that the next frame is found, but I have my doubts about it being possible.

> It is worth noting that the framerule save in 4-2 is possible with fire flower by using a
> faster clip, but unless it is possible to somehow despawn one of the piranha plants, it
> probably holds no use for any%.

**Thread B — "[TAS] 4-2 Human Theory Framerule Save", `speedrun.com/smb1/forums/ftyuh`,
Maru370, ~6 years ago, video `https://www.youtube.com/watch?v=4a36nWISWdE`.** Verbatim:

> I decided to investigate ways of saving the 4-2 framerule, and I found this method, which
> happens to just barely be possible without any double fast accelerations.

> The TAS saves the framerule with 0 frames to spare, so the execution must be extremely precise,
> but I think this might be feasible with a minimum of 3 segments (the two bumps, the pipe entry,
> and the warp zone). Four or five segments may be more realistic though.

> It's slower than clipping into the top layer of bricks by a few frames, but it is much easier to
> perform bumps than to perform that clip.

(Down-thread, Lul_ecks_dee asks "How did you manage to get down the pipe 2 frames faster than
KingOf_JonnyBoy? He made a proof of concept that it was possible to save 4-2 framerule with 2
bump…".)

**What the improvement is, mechanically.** `$03AD` is `Player_Rel_XPos` (verified:
`.cache/smb.asm:254` `Player_Rel_XPos .eq $03ad`; `tools/search/nes.py:51`
`Player_Rel_XPos=0x03AD`), i.e. **screen-relative** x. So "push Mario's screen position more" and
"getting to x-position 132" are statements about the **scroll** (`ScreenRight_X_Pos $071D`), and
the winning input is a *wall clip* made possible by sub-pixel ("subspeed") manipulation over many
frames — not one or two pads. Bumps (thread B) are the slower, human-feasible variant of the same
idea: gain ground against the scroll.

No input file (FM2/BK2) is retrievable for either thread, so the improvement has to be re-derived
by search. **This is the single most important fact for interpreting the gate**: the published
improvement is a *coordinated many-frame movement* whose observable effect is on the scroll, not a
local pad mutation.

## 3. Frame and event conventions (as in notes 30/36/40)

* Pad line `f` of the FM2 is the input for movie frame `f` (0-based); `state_at(n)` = state in
  which frame `n` is next (frames `0..n-1` played).
* An event observed *while stepping* pad index `f` gets **tool label `f+1`**; `explore.py`
  `base_event` and `control42.py` `level` are both this label. Baseline = **7723**; "earlier"
  means **≤ 7722**; the next controlStart (`OperMode=1,Task=3,GES=8` in 8-1) stays **7932/7933**
  as long as the 4-2→8-1 change stays inside the same frame-rule window.
* Event predicate: the RAM key `ram_key = (WorldNumber, LevelNumber, AreaNumber)`. The key is
  `(3,1,2)` throughout 4-2 (world 4, level 2, area 3 — 0-based) and becomes `(7,0,0)` (8-1) at
  label 7723. `control42.py --event target` (the default) fires only on the **TAS's own** post-`start` key,
  i.e. on reaching 8-1; any *other* key change is pruned as invalid. That distinction is load
  bearing — see §5.

## 4. Method and observations

### E1 — span-1 sweep over the whole window (extends note 40 E10 from 6650–6780)

```
python tools/route/explore.py --bucket 6584:7722 --event area --cap 7722 \
    --no-invalid --span 1 --jobs 16
```

Result: **14797 mutations, 4576 pruned (RAM-identical within 90 frames), 0 reached an event
(base 7723), 0 earlier than base, 0 earlier controlStart (base 7933)**. JSON
`.cache/route_explore_4_2_full_span1.json`, log `.cache/log_42_span1.txt`.

Conclusion: negative, and negative *by construction*: `explore.py` reverts to the TAS pads after
the mutation, and the event itself is caused by the TAS's own `0x04` (Down) at pad 7722 —
`0x04` is **not** in `explore.ALPHABET` (14 pads: 00,01,02,03,80,81,82,83,40,41,84,44,C0,C1). Any
mutation that puts Mario on the pipe one frame earlier still waits for the TAS's Down press and
still fires at 7723. Span-2 has the same defect for the same reason, so span-2 sweeps were not
run: a *double* mutation still rejoins the TAS pads and still cannot press Down early. The
frame-synchronous beam (`control42.py`) exists to own the Down press, so it was used instead.

### E2 — beam over the warp-zone room "turnaround" (the segment the sources point at)

All runs use alphabet `room` (17 pads incl. `0x04`, `0x42`, `0x82`, `0xC0–0xC2`), event `target`
= key `(7,0,0)` = 8-1, `--cap 7722` (events at label ≤ 7722 only).

| start | width | potential | result |
|---|---|---|---|
| 7696 | 300 | `lead --anchor 810` | **EVENT at 7723** (142 hits) — rediscovers the baseline event with a *different* movement: `00 00 00 82 02 00…42 00 04` |
| 7696 | 300 | `lead`, `--cap 7721` | NO EVENT (beam empty at 7721) |
| 7670 | 400 | `lead --anchor 810` | NO EVENT (105.5 s) |
| 7646 | 400 | `lead --anchor 810` | NO EVENT (170.9 s) |
| 7636 | 400 | `lead --anchor 810` | NO EVENT (191.7 s) |
| 7636 | 400 | `eta --anchor 810` | NO EVENT (163.3 s); best x at 7716 = 822 vs TAS 828 |
| 7670 | 400 | `eta --anchor 810` | NO EVENT (102.5 s); best x at 7718 = 823 = TAS 823 |

The `--cap 7722` run proves the machinery can fire the event at all (E2 row 1); the `--cap 7721`
run proves nothing fires earlier from the last 27 frames; the longer windows show the room's
endgame is locally optimal for the potentials tried — the beam reproduces the TAS's x-schedule to
the pixel (`diag42.py` prints `dX = +0` on every frame 7636–7725).

TAS room geometry used as the reference (`Player_X_Speed` is 1/16 px/frame): peak abs x = **958**
at 7646, then 943(7666), 926(7676), 903(7686), 878(7696), 823(7718), 818(7720), 815(7721),
813(7722), and 810 grounded on the pipe at 7723 (the frame the label-7723 event is observed).
Pads: 7643–7667 `02` (L), 7668–7670 `00`, 7671 `42`, 7672 `01`, 7673–7675 `82`, 7676–7680 `02`,
7681–7696 `00`, 7697 `42`, 7698 `02`, 7699–7701 `80`, 7702–7721 `00`, 7722 `04`.

### E3 — whole-room two-phase beam (7246 → 7636 → 7735)

Phase 1 `--start 7246 --end 7636 --width 500 --alphabet room --score etaright --anchor 958
--jobs 10 --save-beam .cache/beam_room_ph1.npz`: the room's rightward half, potential = frames
until `x = 958` at the current speed. Result: **NO EVENT in 7246..7636 after 771.7 s**, 500
states saved to `.cache/beam_room_ph1.npz`; the beam's best state at level 7630 is abs **x = 939
= the TAS's own 939**, i.e. phase 1 matches the TAS's rightward pace exactly and cannot beat it.

Phase 2 `--start 7636 --end 7735 --cap 7722 --load-beam .cache/beam_room_ph1.npz --width 500
--alphabet room --score eta --anchor 810 --jobs 12 --budget 1200`: result **NO EVENT in
7636..7735 after 115.9 s**, beam empty at level 7722. Note the *heuristic* failure mode it
exposes: the best state at level 7716 is x = 881, i.e. 53 px to the **right** of the TAS (828) —
the eta potential prefers "closer to the anchor" and therefore keeps states that are still too
far right to be on the pipe in time. The chained two-phase beam therefore cannot certify the room
either; only the E2 runs that start from the TAS's own state are informative there.

### E4 — beam over the underground, event = pipe entrance (GES = 3)

```
python tools/route/control42.py --start 7121 --end 7175 --width 300 --alphabet room \
    --event ges3 --score right --jobs 8 --fm2 .cache/control42_u7121.fm2
```

Result: **EVENT at level 7169** — a pipe entrance **3 frames earlier** than the TAS's (7172),
with Mario at the same absolute x = 1348. Full-movie replay of the spliced FM2
(`.cache/control42_u7121.fm2`): the first area change occurs at label **7697** — but to key
`(6,0,0) = world 7, level 1 (7-1)`, not 8-1, i.e. a **wrong warp** into a *different* warp room.
That is the false positive that motivated the exact `--event target` predicate (E2's design).

### E5 — the pipe destination depends on the entrance *state*, not on x (mechanism)

`.cache/entrance.py A B` loads `state_at(f)` and presses Down for one frame:

| down@ | abs x | grounded | GES+1 | room entered (PageLoc, Y) |
|---|---|---|---|---|
| 7160–7169 | 1326→1345 | 0/1 | 8 | none (no entrance yet) |
| 7170 | 1346 | 1 | 3 | **(8, 288)** wrong room |
| 7171 (=TAS press) | 1348 | 1 | 3 | **(0, 432)** warp zone ✔ |
| 7172–7176 | 1348 | 1 | 3 | (0, 432) — but these frames are *already inside* the 7171 entrance |

`.cache/shiftdown.py` shifts the TAS's Down press (`pads[7171]=0`, `pads[7171+k]=0x04`) and
replays the whole movie:

| k | press at pad | key `(7,0,0)`? | room entered |
|---|---|---|---|
| −6…−2 | 7166–7170 | never | none (no entrance) |
| −1 | 7171 | never | (PageLoc 8, Y 288) — **1 frame earlier, wrong room** |
| 0 | 7172 | **7723** | (PageLoc 0, Y 432) = warp zone |
| +1…+3 | 7173–7175 | never | (PageLoc 8, Y 288) |

`.cache/framefn.py` repeats the experiment on the *earlier-arriving* beam trajectory
(`.cache/control42_u7121.fm2`, where Mario is grounded on the pipe from ~7165 and slides
1346→1356 across 7168–7172): entrance pads 7168, 7169, 7170, 7171, 7172 **all** yield the
PageLoc-8 room, i.e. this trajectory cannot reach the 8-1 warp zone at *any* frame.

**Conclusion of E5:** an earlier pipe entrance is necessary but *not sufficient*. The destination
is a function of the whole entrance state (frame/timers/subpixel — not of x, which is identical
in the failing and succeeding cases), so a harness that treats "entered the pipe earlier" as the
event is unsound (§5). This also explains why E1 found nothing and why E4's finding was a wrong
warp.

### E6 — destination-verified beam (`--event warpzone`, new in `control42.py`)

`--event warpzone` fires only when a GES = 3 entrance, played out for up to 96 idle frames,
lands in the room signature `Player_X_Position == 24 ∧ PageLoc == 0 ∧ Y_total ≥ 400` (the warp
zone's entry state). Sanity check from the TAS state itself:

```
python tools/route/control42.py --start 7171 --end 7173 --event warpzone --width 20 \
    --alphabet room --score etaright --anchor 1348 --jobs 2
→ EVENT at level 7172, history: 04
```

Search for an earlier *destination-verified* entrance:

```
python tools/route/control42.py --start 7121 --end 7171 --event warpzone --width 400 \
    --alphabet room --score etaright --anchor 1348 --jobs 4 --jsonl .cache/log_42_wz7121.txt
```

Result: **NO EVENT in 7121..7171 after 203.3 s**. The beam's top state at level 7169 is
`x = 1348, Y = 384, grounded` — i.e. it reaches the pipe's exact x **two frames earlier than the
TAS** — yet no entrance from that state is destination-verified as the warp zone. That is the
sharpest single piece of evidence for the state-sensitivity in §5: *being on the pipe is not the
criterion*.

## 5. Findings

1. **The 4-2 warp-zone pipe destination is state-sensitive.** Same absolute x (1348), same
   grounded state, different entrance frame (or different incoming subpixel/speed) → different
   warp room: `PageLoc 0 / Y 432` (the warp zone with the 8-1 pipe) vs `PageLoc 8 / Y 288` (a
   *different* warp room, from which the TAS pads never reach 8-1). On HappyLee's own trajectory
   only entrance pad **7171** reaches the warp zone; ±1 shifts do not.
2. Therefore "3 frames earlier pipe entrance" (E4) is a **false positive**: it yields 7-1
   (`(6,0,0)`) at label 7697, not 8-1. Any harness whose event is "GES = 3" or "any area change"
   is unsound for this task; the event must be the *specific* target key, or (for the underground)
   destination-verified as in E6.
3. **The room's endgame is locally optimal** for every potential tried: four different windows
   (start 7636/7646/7670/7696) at width 300–400 with `lead` and `eta` potentials never fire at
   label ≤ 7722, while they *do* fire at 7723 from 7696 — reproducing the TAS to the pixel. The
   whole-room two-phase beam (E3) confirms the same for the rightward half (best x 939 = TAS 939)
   and for the chained return (NO EVENT at ≤ 7722).
4. **The published improvement is a scroll/wall-clip movement, not a pad mutation** (§2:
   `Player_Rel_XPos $03AD`, "push Mario's screen position more", "subspeed manipulation"), which
   is why neither span-1 sweeps nor x-monotone beam potentials reach it: they cannot express
   "trade sub-pixel speed against the scroll over dozens of frames".

## 6. Conclusion — gate G1

**G1(b): NOT FOUND**, with the coverage account above and the following statement of what would
be needed:

* Space actually covered: every span-1 mutation of the TAS in R-frames 6584–7722 (14,797
  mutations, E1); a frame-synchronous beam over 7121–7175 at width 300–400 with a
  destination-verified entrance event (E6); a frame-synchronous beam over 7246–7735 (the whole
  warp-zone room) at width 400–500 with two potentials (E2, E3); a destination/entrance
  classification of all frames 7160–7176 and of the ±6-frame neighbourhood of the TAS's press
  (E5).
* Why the improvement lies outside it: Maru370's gain comes from *pushing the scroll* through a
  wall clip with sub-pixel setup — a many-frame coordinated movement whose effect on the pipe
  destination is only detectable with the destination-verified event; and "earlier entrance" is
  not even monotone in usefulness (E5: earlier entrance ⇒ wrong room on the TAS's own line).
* What search would cover it: (i) a potential defined on **`ScreenRight_X_Pos $071D` /
  `Player_Rel_XPos $03AD`** rather than absolute x, over the wall-clip window (roughly
  7000–7171 where the scroll stalls), (ii) `--event warpzone` (implemented here) so that only
  destination-verified entrances count, and (iii) an admissible-heuristic search (A*/IDA*) or a
  *time-parameterised* beam (keep a state per "fastest arrival at each (x, speed, subpixel)
  triple") instead of a pure width-limited beam, because the beam's x-potential evicts the TAS's
  own line (E6 found no warp-zone event from 7121 even though the TAS line reaches it — the
  winner there is a *stopped* state at x = 1348, which a pure progress potential ranks below the
  sliding states it beats on x).

## 7. Reproducibility (G2)

All commands are run from the repo root, `PYTHONUTF8=1`, cynes ~340–460 steps/s per core.

| what | command | result |
|---|---|---|
| E1 span-1 sweep | `python tools/route/explore.py --bucket 6584:7722 --event area --cap 7722 --no-invalid --span 1 --jobs 16` | 14797 mutations, 4576 pruned, **0 events** (base 7723) |
| E2 rediscover baseline event | `python tools/route/control42.py --start 7696 --end 7735 --cap 7722 --width 300 --alphabet room --score lead --anchor 810 --jobs 8` | **EVENT 7723**, 142 hits, history `00 00 00 82 02 00×20 42 00 04` |
| E2 no earlier event from 7696 | same with `--cap 7721` | NO EVENT, beam empty at 7721 |
| E2 no earlier event, starts 7670/7646/7636 | same with `--start 7670|7646|7636 --cap 7722 --width 400` | NO EVENT (105.5 / 170.9 / 191.7 s) |
| E2 eta potential | `… --start 7636|7670 --cap 7722 --width 400 --score eta --anchor 810` | NO EVENT (163.3 / 102.5 s) |
| E3 phase 1 | `… --start 7246 --end 7636 --width 500 --alphabet room --score etaright --anchor 958 --jobs 10 --save-beam .cache/beam_room_ph1.npz` | NO EVENT (771.7 s); best x at 7630 = **939 = TAS** |
| E3 phase 2 | `… --start 7636 --end 7735 --cap 7722 --load-beam .cache/beam_room_ph1.npz --width 500 --alphabet room --score eta --anchor 810 --jobs 12` | NO EVENT (115.9 s); best x at 7716 = 881 (TAS 828) |
| E4 earlier entrance (unsound event) | `… --start 7121 --end 7175 --width 300 --alphabet room --event ges3 --score right --jobs 8 --fm2 .cache/control42_u7121.fm2` | EVENT 7169; full replay → **7-1 at 7697** (wrong warp) |
| E5 entrance classification | `python .cache/entrance.py 7160 7176`; `python .cache/shiftdown.py`; `python .cache/framefn.py .cache/control42_u7121.fm2` | tables in §E5 |
| E6 destination-verified beam | `python tools/route/control42.py --start 7121 --end 7171 --event warpzone --width 400 --alphabet room --score etaright --anchor 1348 --jobs 4` | NO EVENT (203.3 s); best at 7169 = x 1348 grounded, not destination-verified |
| E6 sanity check | `… --start 7171 --end 7173 --event warpzone --width 20` | EVENT 7172, history `04` |

Scratch data (git-ignored): `.cache/route_tas_ram.npy` (TAS RAM per frame), `.cache/pads.bin`,
logs `.cache/log_42_*.txt`, beams `.cache/beam_*.npz`, `.cache/entrance.py`,
`.cache/shiftdown.py`, `.cache/framefn.py`, `.cache/diag42.py`.

## 8. Tooling delivered

* `tools/route/control42.py` — new frame-synchronous beam search over a window, with
  frame-order event detection, RAM-hash dedupe, level-synchronous multiprocessing, beam
  checkpointing (`--save-beam/--load-beam`), splice-to-FM2 output, and four potentials
  (`left/right/groundleft/groundright/bandleft/eta/lead`) plus four event predicates
  (`target/area/ges3/warpzone`). Existing `tools/route/*` CLIs unchanged.
* Backwards compatibility: only new flags were added; `explore.py` untouched.

## 9. Open lead for the program (outside this task's gates)

Thread B claims a whole **4-2 framerule save** (≈21 frames, two bumps + pipe entry + warp zone,
"0 frames to spare") plus a faster variant using a *brick-layer clip*. If that is not already
inside HappyLee's TAS, the 4-2→8-1 change is up to 21 frames earlier and the project's objective
(17671) is not optimal — i.e. a total time below 4:54.032. I could **not** verify this: no input
file exists for either thread (microstorage dead), and the claim is about human-feasible play, not
necessarily about the TAS. It is the highest-value item to chase next (re-derive the two-bump
route from the video `4a36nWISWdE`, then splice into the FM2 and re-run the verification chain).
