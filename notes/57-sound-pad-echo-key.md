# 57 — A sound pad-echo merge key, and how to go past 4 frames

Status: fix landed and validated; M=3 re-proved; M=6 with the fixed key running.
Scope: `tools/endgame/bfs2.py`, `tools/endgame/common.py`, new `tools/endgame/keycheck.py`.

## TL;DR

* The 4-frame backward BFS keyed on `(savestate minus SavedJoypad1Bits/SavedJoypad2Bits/JoypadBitMask)`.
  That is **unsound**: `ReadJoypads` *reads* `JoypadBitMask,x` (`$8E81`) before it conditionally
  rewrites it (`$8E8E`), implementing Start/Select edge detection. Bits 4–5 of `$074A`/`$074B`
  are live RAM.
* Fix: keep exactly those two bits (`$074A & $30`) and still drop `$06FC/$06FD`. The key version is
  bumped so old caches are not reused.
* **M=4 is now PROVED with the sound key** (244 s): terminal level 2,203,648 successors → 58,688
  distinct, 0 goal, `x24max` 1,229,456. The "last 4 frames are optimal" claim no longer rests on the
  dead-pad-echo assumption, only on the read/write audit of §1 plus the differential fuzz of §3.
* M=3 re-proves in 19 s with 8608 distinct depth-2 states (27812 before — the old key was also
  *over-fine*: it kept the unobservable dpad/A/B bits of `$074A` in the key).
* The bug is now reproducible on demand (`keycheck.py --mode control`) and the fix is
  measured: with the legacy key, 16/150 random merge pairs diverge within 4 frames (9/100 within 8);
  with the fixed key, 0/150 and 0/100.
* Bonus: the old key was *also* over-fine. It kept the dpad/A/B bits of `$074A` in the key, which are
  unobservable. Distinct depth-2 states drop 27812 → 8608, i.e. the fixed key is both safer and
  3.2× coarser.
* Generalisation: the cost of one more frame is exactly `256 · |R_{m-2}|` expansions, so
  "5, 8, 12 frames?" is a question about the growth rate of the reachable-set size `|R_d|`, not about
  `m`. Section 5 lists the techniques (bit-level liveness masks, fuzz-validated keys, the
  `Σframe`-projection key from the Lean model, a predicate terminal test, and the axe-time prune).

## 1. Why `$074A` is live and `$06FC` is dead

`decompiled.html`, `ReadJoypads $8E5C`:

```
8e5c: a9 01        ReadJoypads     lda     #$01                    ;reset and clear strobe of joypad ports
8e5e: 8d 16 40                     sta     JOY1
...
8e7b: 9d fc 06                     sta     SavedJoypad1Bits,x      ;save controller status here always
8e7e: 48                           pha
8e7f: 29 30                        and     #%00110000              ;check for select or start
8e81: 3d 4a 07                     and     JoypadBitMask,x         ;if neither saved state nor current state
8e84: f0 07                        beq     Save8Bits               ; have any of these two set, branch
8e86: 68                           pla
8e87: 29 cf                        and     #%11001111              ;otherwise store without select
8e89: 9d fc 06                     sta     SavedJoypad1Bits,x      ; or start bits and leave
8e8c: 60                           rts
8e8d: 68           Save8Bits       pla
8e8e: 9d 4a 07                     sta     JoypadBitMask,x         ;save with all bits in another place and leave
8e91: 60                           rts
```

Two different stories for the two bytes:

* `SavedJoypad1Bits $06FC` / `SavedJoypad2Bits $06FD`: the store at `$8E7B` is **unconditional** and
  happens **before** any read of those bytes. Every reader is later in the frame —
  `$819D` (ChkStart), `$8247`, `$8487`, `$923C`, `$AEED` (`GameCoreRoutine`), `$B0E6`, `$B101`,
  `$B104`, `$B10B`, `$B112` (`PlayerCtrlRoutine`/`AutoControlPlayer`), `$B59E` (ChkSkid) — and the
  NMI body `$8082-$8181` is the whole frame, with `jsr ReadJoypads` at `$80E7` ahead of all of them
  (before it there is only `InitScroll`/`UpdateScreen`/`SoundEngine`/DMA, none of which touch the
  echoes). So the incoming value is unobservable: safe to drop from the key.
* `JoypadBitMask $074A` / `$074B`: the *read* at `$8E81` happens **before** the only write at `$8E8E`,
  and that write is **skipped** on the branch at `$8E84`. So bits 4–5 survive into the next frame as
  Start/Select edge state and change whether `ReadJoypads` strips Start/Select out of `$06FC`. It is
  live. Bits 0–3 and 6–7 are dead: the only read in the whole ROM is `and #$30` (`$8E7F`+`$8E81`), and
  `JoypadBitMask+1 ($074B)` is never read at all (`$8FE4 ldy #$4b` is an immediate). Exact live
  mask: `0x30`.

The general rule this illustrates (used in §5.1): **an echo byte is droppable iff every read of it in
the horizon is dominated by a write of the same bits; a read-before-(conditional-)write makes the old
value part of the state.**

## 2. The change

`tools/endgame/bfs2.py`:

```python
JBM_KEEP = 0x30                     # $074A/$074B: Start/Select edge state is live
KEY_VER = {'full': 1, 'pad1': 1, 'pad2': 2}   # bump on key change -> new cache dir
...
def key_pad2(st):                   # SavedJoypad echoes dead, $074A/$074B only via bits 4-5
    ba = bytearray(st.tobytes())
    ba[_S1] = 0; ba[_S2] = 0
    ba[_JBM] &= JBM_KEEP; ba[_JBM + 1] &= JBM_KEEP
    return blake2b(bytes(ba), digest_size=16).digest()
```

`tools/endgame/common.py`: `masked_key` now keeps `$074A & 0x30` (`EDGE_KEEP`, `EDGE_OFF`), and
`masked_key_legacy` keeps the old behaviour so pre-fix results stay reproducible.

## 3. Validation

### 3.1 Negative control (deterministic, reproduces the bug)

Take the state at frame `A-2`; set `$074A |= 0x30` in copy *a*, `$074A &= ~0x30` in copy *b*; press
Start (`0x10`) for one frame; compare `GamePauseStatus $0776`:

```
$ python tools/endgame/keycheck.py --mode control
legacy        merge_root=True  merge_after=False pause after Start: 00 vs 81  UNSOUND (merged states diverge)
keep32        merge_root=False merge_after=False pause after Start: 00 vs 81  ok
drop_bitmask  merge_root=True  merge_after=False pause after Start: 00 vs 81  UNSOUND (merged states diverge)
```

`legacy` is the pre-fix key: it merges the pair (`merge_root=True`), yet the next frame pauses in one
copy and not the other (`0x00` vs `0x81`). `keep32` is the fix: the pair never merges. `drop_bitmask`
(keep the `$06FC` fix but drop `$074A` entirely) is still unsound, which isolates bits 4–5 as the
responsible ones rather than the rest of the byte.

### 3.2 Merge-differential fuzz (randomised, per horizon)

Sample a state from `A-32…A`, perturb only the bits the candidate key ignores, then play `k` random
pads on both copies and compare the key plus `(OperMode, WorldNumber, x24, GamePauseStatus)`:

```
$ python tools/endgame/keycheck.py --mode fuzz --k 4 --samples 150 --jobs 6
legacy   tested=150 merged=150 diverged=16 | first: frame 17853 pads [46, 0, 0, 0]     # 0x2E = Start+...
keep32   tested=150 merged=150 diverged=0
$ python tools/endgame/keycheck.py --mode fuzz --k 8 --samples 100 --jobs 6
legacy   tested=100 merged=100 diverged=9  | first: frame 17855 pads [32, 0, 0, 208, 0, 247, 200, 0]
keep32   tested=100 merged=100 diverged=0
```

So roughly one in ten merged pairs under the old key was actually a different state; the fixed key
survived an 8-frame horizon with no mismatch. Reports land in `.cache/endgame/keycheck/keycheck_k*.json`.

## 4. Re-run with the fixed key (M ≤ 6)

Log `.cache/endgame/logs/m5_pad2_verify.log` (clean output dir), command
`python tools/endgame/bfs2.py --m 5 --jobs 20 --key pad2`:

```
M=2: PROVED   [0s]                     (key-independent)
M=3: PROVED   [0s]     depth2 8608 distinct,  terminal 65536 succ / 8608 distinct / 0 goal
M=4: PROVED   [4s]     depth2 8608 distinct,  terminal 2203648 succ / 58688 distinct
                                       / 0 goal / x24max=1229456
M=5: PROVED   [1740s]  depth2 8512 distinct (base A-5), depth3 2179072 succ / 58944 distinct,
                       terminal 15089664 succ / 189632 distinct / 0 goal / x24max=1229456
```

The M<=4 lines were resumed from the checkpoints of the immediately preceding clean `--m 4` run
(`python tools/endgame/bfs2.py --m 4 --jobs 20 --key pad2`, fresh directory: 5 m 25 s, depth 2 =
8 608, terminal = 2 203 648 / 58 688 / 0 goal — same numbers), so the only wall-clock figure here
that measures emulation rather than checkpoint I/O is the 1 740 s M=5 line. The M=5 line was produced
twice, from two different output dirs (`m6_pad2_v2.log` at 2021 s under heavier load,
`m5_pad2_verify.log` at 1740 s): same 189 632 / 0 goal / x24max, so the terminal pass is reproducible
and the checkpoint caches agree with a from-scratch computation.

M=4 is the L4 deliverable: with the corrected key the four-frame negative is a real negative (no
prune, no ACE assumption, only the key audit). It also *bounds* the next level: the terminal pass
already enumerates the whole of `R_3`, so `|R_3| = 58688` is known exactly (see §5.1).

## 5. Generalising to `m = 5, 6, …`

### 5.1 The cost model (where the exponential actually lives)

The search builds `R_d` = the set of distinct states reachable from `A-d` in `d` frames, for
`d = 1 … m-1`, and at `d = m-1` it evaluates all 256 successors of every `R_{m-2}` state as the
terminal test. Hence

```
cost(m) = 256 · (|R_0| + |R_1| + … + |R_{m-2}|),      cost(m+1) - cost(m) = 256 · |R_{m-2}|
```

with `|R_0| = 1`, `|R_1| = 256`, `|R_2| = 8608`, `|R_3| = 58688`, `|R_4| = 189632` (each from the
terminal count of the run that reaches it). One extra frame is *exactly* one more level of size
`|R_{m-2}|`. `256^m` never appears: the dedupe key is what turns a tree into a DAG. So the answer to
"can we do 5, or 8, or 12?" is entirely: **how fast does `|R_d|` grow?** Measure it, do not guess it
— every run prints the distinct count per level.

| `d` | `|R_d|` | growth | source |
|---|---|---|---|
| 1 | 256 | — | every run |
| 2 | 8608 / 8512 | ×33.6 | base `A-4` / base `A-5` |
| 3 | 58944 | ×6.85 | M=5 depth 3 (base `A-5`) |
| 4 | 189632 | ×3.22 | M=5 terminal (base `A-5`) |
| 5 | ~0.5-0.6 M | ×2.5-3 (predicted) | M=6 terminal, not run |

Projection at the measured 10.3 k expansions/s (20 jobs): `cost(6) = 256·(1+256+8512+58944+189632)
= 65.9 M ≈ 1.8 h`, and `cost(7) ≈ 65.9 M + 256·|R_5| ≈ 220 M ≈ 6 h`. That is the practical wall:
5 frames is a coffee break, 6 is an evening, 7 is overnight, 8 needs the frontier growth to keep
falling or the `hist` key (below).

Predicted shape: from a frozen base, the state after `d` frames is a function of the last couple of
input frames plus the animation phase (the base pins the PPU/APU phase). The `2^(8d)` input words
collapse onto that manifold; the measured factors 33.6 → 6.8 are already decelerating, the signature
of that collapse. If the factor keeps shrinking, cost per frame tends to `256·|R|_sat ≈ 10^7`
expansions (~20–30 min at today's 9.5k exp/s) and `m = 8` is a handful of levels rather than an
exponent.

### 5.2 Technique 1 — derive keys by bit-level liveness, not by byte

The `$074A & 0x30` mask is the output of a *dominance* analysis, and that analysis generalises:
for each byte/bit in the savestate, ask whether every read reachable within `m` frames is dominated
by a write of that bit. `tools/endgame/padcheck.py` is the intended tool (NMI-rooted, context-
sensitive walk with a stack, must-write fixpoint), but it is **WIP and currently unusable as a
verdict**: its parser leaves symbolic operands (`JoypadBitMask,x`) at `val=None`, so `$8E81` never
enters the `$074A` hit list; it crashes on branch operands that are labels; and it counts every
indirect `(zp),Y` / `AreaData,Y` as a possible reader, so the strict verdict is FAIL regardless.
The audit of §1 was therefore done by hand (grep for all direct references + program-order argument).
Repairing padcheck (symbol table, `and`-as-reader on abs,X, separate strict/direct verdicts) is the
first item of Technique 1 because a working per-bit liveness checker is how the *next* `$074A` gets
found instead of by luck.

### 5.3 Technique 2 — validate keys by differential fuzz (cheap oracle)

`keycheck.py --mode fuzz --k m` costs seconds and gives a soundness signal for the exact horizon you
are about to search. Keep the negative control: it is what makes a "0 diverged" result meaningful
(a key that separates everything trivially also reports 0). For `m ≥ 6`, run the fuzz *at that m*
before every big search; a key that is sound for 3 frames is not automatically sound for 8.

### 5.4 Technique 3 — the projection key (the real answer for `m ≥ 6`)

Raw-RAM keys can never be made much coarser than the RAM they keep, so `|R_d|` eventually grows with
the number of RAM bytes the horizon can reach. The Lean model already gives the projection that
matters: `lean/NesMario/Frame/abs.lean` defines `Σframe` as the relevant part of the write set
(foot position, metatile, speeds, `$06FC` bits via the `and`), and `notes/50-*` shows
`Σframe_congr`/`abs` are usable. Keying the BFS on the *projected* difference instead of raw bytes:

* is sound by proof, not by fuzz (any two states merged by the projection have the same `Σframe`
  future as far as the model is concerned);
* makes `|R_d|` the size of the *projected* reachable set, which is what the physics actually
  distinguishes, and is far smaller than the 2 KB-RAM product;
* makes `m` independent of how much RAM the horizon touches.

This is the L4→L5 bridge: L5 is already building the `Frame`/`abs` layer, so the natural next step is
one engine that emits BFS keys as `(Σframe difference, x24, edge bits)`. Do it after the current M=6
numbers are in — the raw-RAM run is the baseline the projection must beat.

### 5.5 Technique 4 — terminal test as a predicate, not an enumeration

Today the last level costs `256 · |R_{m-2}|` because it expands all pads. With the L6 no-ACE
characterisation, "can reach the goal in one frame" is a Lean-checkable predicate on
`(x24, y, foot metatile, OperMode, GamePauseStatus)` rather than a 256-way emulator sweep, which is a
256× saving on the most expensive level and therefore roughly one free extra frame. Do this after
L6's `NesMario.Axe` + no-ACE lemma exist; until then, the axe-touch predicate is a *sufficient*
terminal test (it can only add false positives, not lose solutions), so it is safe to prototype now.

### 5.6 Technique 5 — prune with the axe-time bound (sound only with L6)

`bfs2.py --prune` is still off. It becomes sound when (i) goal ⟹ axe metatile touched (needs no-ACE,
`notes/54` L6) and (ii) the remaining-frame lower bound holds. With those, only states that can still
reach the axe in time survive to deeper levels, which is what makes `m = 10+` cheap. Keep it off
until no-ACE is committed, so the current bound does not assume what it is trying to prove.

### 5.7 Technique 6 — alphabet reduction

256 pads → distinct-effect classes. For a given state, many pads produce the same next key (e.g. all
pads whose only difference is a button with no effect in that animation frame). Measure the class
count per level (one line: group the 256 successors by key); if it is ~20 instead of 256, every level
gets 10× cheaper at no cost to soundness. `padcheck.py` already enumerates a pad table, so this is an
easy instrumented run.

### 5.8 What NOT to do

Meet-in-the-middle / bidirectional expansion is not needed: the DAG already beats `256^m`, and the
backward direction has no computable predecessor set worth the complexity. The leverage is all in
`|R_d|` (keys) and in the terminal test.

## 6. Commands

```bash
python tools/endgame/keycheck.py --mode control                 # reproduce the bug, verify the fix
python tools/endgame/keycheck.py --mode fuzz --k 8 --samples 100 --jobs 6
python tools/endgame/bfs2.py --m 3 --jobs 8 --key pad2         # 19 s, PROVED
python tools/endgame/bfs2.py --m 6 --jobs 20 --key pad2        # > .cache/endgame/logs/m6_pad2_v2.log
```

## 7. What this does and does not prove

Sound now: the merge (given the read/write dominance argument of §1 and the fuzz of §3), for the
exact horizon measured. Not yet: that the goal predicate (`OperMode == 2 ∧ WorldNumber == 7`) is
game end (L6), and that the no-prune bound is tight. M=4 with the corrected key is therefore a
*true* negative only for the four frames it inspects; the broader claim still needs L6.
