# 49 — S7: can the VRAM buffer overflow save time?

**Verdict: no — the primitive is real and *is* exercised on the route, but it cannot reach any
control-relevant byte, and even where it does fire it buys nothing.**

Two independent reasons, both measured below:

1. **Reach.** Buffer 1 overflows into `VRAM_Buffer2_Offset` (`$0340`) on the two level-tally
   frames and steers the column queue (confirmed byte-exactly, §3). A render sweep then writes
   `$0341+off .. $0341+off+143` (144 bytes for a full sweep). To touch `SprObject_X_MoveForce`
   (`$0400`) needs `off ≥ 48`; the route only ever reaches `off = 2`/`7` that way, and its own
   maximum write address is
   `$0343` (buffer 1) / `$03d0` (buffer 2). **[Lead correction, B1/note 47 + note 42: `$0400` (slot x=0) IS
   the player's horizontal sub-pixel — `MovePlayerHorizontally $BF09` does `tax` with A=0 and falls through
   into `MoveObjectHorizontally $BF0F`; `$0705 Player_X_MoveForce` is a friction scratch value. The
   reach result is unaffected: `$0400` needs `off ≥ 48` and the route never gets there.]** Y sub-pixel:
   `Player_Y_MoveForce $0433` — 98 offset units out of reach.
2. **Value.** Poking the bytes the hypothesis wants (`$0400`-`$0408`, `$0433`) into the route
   moves nothing: 0/24 endgame replays changed the objective frame, 0/160 milestone replays
   moved an area load, and 8,227 local-search evaluations (including all 256 pad bytes per
   frame, `U+D`/`L+R` included) never raised either buffer offset above the TAS value. The
   whole analysis runs on a trace that Lean reproduces byte-for-byte (0/17,868 frames differ,
   `OBJ control=195 axe=17866 frames=17671`; §4.5).

Related: [42](42-smb1explained-review.md) (the smb1explained chapter claim this note quantifies),
[36](36-search-harness.md), [40](40-route-mutation-sweeps.md), [43](43-pipe-4-2-control.md),
[46](46-timing-ruleset.md).

---

## 1. Static characterisation (G1)

Sources: `.cache/smb.asm` (text copy of `decompiled.html`). Reproduce:

```bash
PYTHONUTF8=1 python tools/vram/static.py --check
```

`--check` re-parses the disassembly and cross-checks every annotated writer site:

```
== asm check: 87 stores into VRAM_Buffer1/2 (data bytes) found in .cache/smb.asm ==
  12 annotated entry/aux addresses are not data stores (by design): 85f1 865a 8a56 8a58
     8a88 8a8b 8a8c 8a8f 8a90 8a92 8f06 d4c7
  annotated data-store sites missing from the asm: none (PASS)
```

### 1.1 Buffer 1 (`$0301`, 63 bytes) — the append path

Every writer appends at `$0301 + VRAM_Buffer1_Offset` and stores the new offset. **No bounds
check exists anywhere**, so the append path can write `$0301+off .. $0301+off+span-1` for any
`off ∈ 0..255`.

| writer | span | delta | first offset that hits `$0340` | …that hits `$0400` |
|---|---|---|---|---|
| `GetPlayerColors` `$85f1` | 8 | +7 | 56 | 248 |
| `PrintStatusBarNumbers` `$8f06` (score/coin/timer) | **16** | +15 | 48 | **240** |
| `WriteBottomStatusLine` `$865a` | 7 | +6 | 57 | 249 |
| `PutBlockMetatile` `$8a88` (block hit) | 11 | +10 | 53 | 245 |
| `PutBlockMetatile` coin variant `$8a56` | 11 | +10 | 53 | 245 |
| `Rope` `$d4c7` (guarded: `cpy #$20`, and no ropes on the route) | 11 | +10 | 53 | 245 |
| `WriteGameText` `$8808` | 256 (whole message) | – | 0 | 0 |
| `InitializeNameTables` `$82ac` (power-on/title only) | 256 | – | 0 | 0 |
| `ClearBuffers` `$8732` (**OperMode == 0 only**): `$0300`-`$03ff` **and `$0400`-`$04ff` = 0** | 512 | 0 | 0 | 0 |
| `InitGameVram` `$8e47` (`$0300 := 0`) | 2 | 0 | 62 | 254 |

Two entries matter:

* `PrintStatusBarNumbers` appends up to **two** entries per call (timer = 3+3, score = 3+9…),
  max span **16 B** when a timer and a score update coincide — this is the widest gameplay
  append, and the offset needed for it to touch `$0400` is `≥ 240`.
* `ClearBuffers` at `$8739`-`$873c` *does* write `$0400`-`$04ff` — but only while
  `OperMode == 0` (title screen / game-over), which note 46 shows is free (title wait does not
  count toward RTA) and which zeroes the bytes rather than planting values.

### 1.2 Flush dispatch: exactly one offset survives each NMI (`$80b6`-`$80db`)

```
80b6  ldx VRAM_Buffer_AddrCtrl     ; $0773
80b9/bd  source := VRAM_AddrTable_{Low,High},x     ($805a/$806d)
80c3  jsr UpdateScreen             ; stream source until a 0 terminator
80c6  ldy #$00
80c8  ldx VRAM_Buffer_AddrCtrl
80cb  cpx #$06 / 80cd bne InitBuffer / 80cf iny      ; y = 1 iff AddrCtrl == 6
80d0  ldx VRAM_Buffer_Offset,y     ; $8080 = $00 -> $0300 ; $8081 = $40 -> $0340
80d3-80d5  sta VRAM_Buffer1_Offset,x ; clear that offset
80d8  sta VRAM_Buffer1,x             ; and its first byte
80db  sta VRAM_Buffer_AddrCtrl       ; $0773 := 0
```

| `AddrCtrl` | streamed from | offset cleared | offset that carries |
|---|---|---|---|
| 0 | `$0301` (buffer 1) | `$0300` | `$0340` |
| 1-5, 8, 9, 11, 12 | palette/message tables | `$0300` | `$0340` |
| **6** | `$0341` (buffer 2) | `$0340` | **`$0300`** |

So `$0300` accumulates exactly across runs of consecutive `AddrCtrl == 6` frames (a column
render is pending), and `$0340` cannot accumulate across an NMI at all unless the previous
frame ended with `AddrCtrl != 6`.

### 1.3 Buffer 2 render spans as a function of `VRAM_Buffer2_Offset`

`RenderAreaGraphics` `$88ae` (`88b5 ldy $0340` … `894a sta VRAM_Buffer2,y` with `y = off+29`,
`894d sty $0340`, `89bd sta $0773 := 6`) writes 30 bytes at `[$0341+off, $0341+off+29]`.
`RenderAttributeTables` `$896a` (`898d ldy $0340`) writes 29 bytes at `[$0341+off, $0341+off+28]`.

Both use an **8-bit index** into `$0341`, so no buffer-2 store can address past `$0341+$ff =
$0440` regardless of the offset — an architectural ceiling that no overflow can lift.

Per-span thresholds (computed by `static.py`):

| writer | span end | reaches `$0400` at | reaches `$0433` at | reaches `$0705` at |
|---|---|---|---|---|
| `RenderAreaGraphics` | `$0341+off+29` | off ≥ 162 | off ≥ 213 | off ≥ 935 (impossible, 8-bit) |
| `RenderAttributeTables` | `$0341+off+28` | off ≥ 163 | off ≥ 214 | off ≥ 936 (impossible) |

### 1.4 The queue grows 144 bytes per sweep — and the route always starts it from 0

`AreaParserTaskHandler` `$92b0` with `AreaParserTaskNum $071f == 0` installs 8 tasks and
`AreaParserTaskControl $86e6`'s `TaskLoop` (`jsr AreaParserTaskHandler; lda $071f; bne TaskLoop`)
drains all eight in one frame: `IncrementColumnPos`, RAG, RAG, `AreaParserCore`,
`IncrementColumnPos`, RAG, RAG, `AreaParserCore`, then `RenderAttributeTables`. That is
**4 × 29 + 28 = 144 bytes per sweep** — which is exactly the maximum `$0340` ever takes.

`UpdScrollVar $af6f` (once per gameplay tick) returns immediately if `$0773 == 6`, otherwise —
when `ScrollThirtyTwo $073d ≥ $20` — subtracts `$20` and does `lda #$00 / sta $0340` (`$af8a`)
before a *single* `AreaParserTaskHandler` call: the scroll path starts from 0 and never extends
a live queue.

---

## 2. Route occupancy (G2)

```bash
PYTHONUTF8=1 python tools/vram/occupancy.py              # summary
PYTHONUTF8=1 python tools/vram/occupancy.py --frames     # per-frame table for offset > 40
```

`tools/vram/occupancy.py` decodes both buffers from the cached verified route trace
(`.cache/cynes_ram_17868.npy`, 17 868 frames × 2 KiB). Key output:

```
$0300 (buffer1 offset): min 0 max 67 mean 3.04
$0300 >= 40: [713, 714, 3719, 5552, 5553, 7606, 12479, 12480]
$0300 >= 63: [5553, 12480]
growth of $0300 per frame: max 44 (frame 3719)
$0340 (buffer2 offset): min 0 max 144 ; nonzero frames 5212
$0340 histogram: {0:12656, 2:489, 7:476, 10:1, 28:806, 29:3224, 144:216}
growth of $0340 per frame: max 144, values seen [10, 28, 29, 144]
frames whose $0340 grows by more than one full sweep (>144): []
frames whose $0340 grows to a span end past $0400 (off2 >= 162): []
$0773 histogram: {0:13510, 1:1, 2:10, 3:20, 4:4, 5:1, 6:4320, 8:1, 11:1}
longest runs with a column render pending: (5550,6041,492) (12477,12955,479) (14,25,12) …
```

Two facts from the trace that pin the ceiling:

```
o2 == 144 frames with ctrl != 6: []            # every 144 is flushed by the next NMI
frames where growth > 0 and o2[f-1] > 0: []    # no sweep ever starts from a nonzero offset
```

So the largest address the route writes through either buffer is (tool output):

```
largest $0340 write address on the route: $03d0 (last byte of the biggest sweep)
smallest $0340 that would touch $0400: 48 (a 144-byte sweep) / 99 to touch $0433
largest $0300 write address on the route: $0343 (last byte of the biggest append)
smallest $0300 that would touch $0400: 240 (16-byte HUD entry) / 254 (2 B entry)
```

`$0400` is never reached; `$03d1`-`$0448` are untouched by the subsystem for the whole
17 868-frame run. Buffer 2 stops 48 addresses below `$0400` (`$03d0`), buffer 1 stops 189
(`$0343`).

Per-level maxima (with the engine's `GameEngineSubroutine` at that frame):

```
per-level max $0300:
  level key 0: max 42 at frame 713 (GES 8)       # 1-1
  level key 1: max 44 at frame 3719 (GES 8)      # 1-2
  level key 12: max 67 at frame 5553 (GES 5)     # 4-1
  level key 13: max 44 at frame 7606 (GES 8)     # 4-2
  level key 28: max 27 at frame 8076 (GES 8)     # 8-1
  level key 29: max 67 at frame 12480 (GES 5)    # 8-2
  level key 30: max 31 at frame 14335 (GES 8)    # 8-3
  level key 31: max 21 at frame 17700 (GES 8)    # 8-4
high run grouping (>40): [(713,714,2), (3719,3719,1), (5552,5553,2), (7606,7606,1), (12479,12480,2)]
```

### 2.1 Which events make the offsets big

From `--frames` (per-frame table with decoded buffer-1 headers):

```
frame  off1 off2 ctrl om ges wld-lvl-area  buffer1 entries
  713   42    0    6  1   8  1-1-0   206d/2(coins) 2062/6(score) ×3
 3719   44    0    0  1   8  1-2-2   2584/21(?) 2625/1(?) 262d/1(?) 2635/1(?) 27d9/6(?)
 5552   52   28    6  1   5  4-1-0   timer,score ×2, 3f0c/4(palette), timer,score
 5553   67    2    0  1   5  4-1-0   timer,score ×2, 3f0c/4(palette), timer,score ×2
 7606   44    0    0  1   8  4-2-2   2584/21(?) 2625/1(?) 262d/1(?) 2635/1(?) 27d9/6(?)
12479   52   28    6  1   5  8-2-1   timer,score ×2, 3f0c/4(palette), timer,score
12480   67    7    0  1   5  8-2-1   timer,score ×2, 3f0c/4(palette), timer,score ×2
```

The offsets come from *status-bar* traffic only: score entries (3+3..15 B), coin entries (5 B),
timer digits (6 B), one 4-byte palette entry (`$3f0c`) and a 21-byte PPU row (the `2584/21`
entry at 1-2-2 / 4-2-2). No gameplay frame gets past 44, and 44 is already a 5-entry burst
(21 + 1 + 1 + 1 + 6 data bytes + 5 headers), not accumulation over time: only the two tally
frames sustain growth on top of an already-large offset.

How far away a "manufactured" overflow would be: from the 1-1 maximum (`off = 44`) touching
`$0340` needs **+8 bytes** (one extra coin entry with its header), and touching `$0400` needs
**+196 bytes** — about 24 extra coin entries or 13 extra score entries, every one of them an
in-game event that costs at least a frame. Since offset growth is bounded by the length of the
unflushed window (longest gameplay run of `AddrCtrl == 6` is 12 frames, at most ~44 B/frame),
and each appended entry requires an actual coin/score/timer event, the tally frames are the only
place where the sum can cross 63 at all — which is what the route does and all it does.

---

## 3. The overflow *is* realised on the route — and this is what it does

Frame 5553, `$0300 = 52` before the append: the 14-byte coin+score entry is written at
`$0301+52 = $0335`, so it ends at `$0342` and its tail lands **inside the buffer-2 queue**.
Raw trace (`$0330`-`$034c`):

```
5552 o1=52 o2=28 ctrl=6   ...  [0330] 00 00 00 00 00 | queue: 1c 27 ca 01 00 27 d2 01 00 27 da 01 ...
5553 o1=67 o2= 2 ctrl=0   ...  [0330] 00 02 09 00 05 | 0335: 20 7a 03 03 03 06 20 62 06 24 00 02 09 01 |
                                                          0343: 00  0344: 00 27 d2 01 ...
12480 o1=67 o2=7 ctrl=0   ...   [0330] 00 07 03 04 00 | 0335: 20 7a 03 03 03 03 20 62 06 24 00 07 03 04 05 |
                                                          0344: 00 23 d3 01 ...
```

Byte `$0340` becomes **02** (frame 12480: **07**) — the 12th byte of the appended entry — i.e. the
hypothesis' mechanism fires: buffer 1 overflows `VRAM_Buffer2_Offset` and steers the next column
render. The steered value is 2/7, so the next sweep *begins* at `$0343`; even a full 144-byte
sweep from there ends at `$03d2`, still 46 addresses short of `$0400`. Nothing else in
`$0341`-`$034f` is a live variable: it is the queue itself, and what gets written over it is
another PPU directive, so the visible effect is a corrupted status-bar tile at worst (§5).

This is the "overflow during gameplay" the task asked for, found in two places (5553, 12480):
the engine's own tally overflow. There is no route window where an *input-triggered* extra
event could do better — see the search results in §4.4.

---

## 4. Experiments (G3)

All of them run the project's deterministic cynes boot (`tools/replay.py: boot()` via
`tools/search/harness.py: TasHarness`) and the verified TAS pads.

### 4.1 Reach table: `$0340` → which bytes the sweep writes (measured, not derived)

```bash
PYTHONUTF8=1 python tools/vram/exp.py render --frame 620 \
    --vals 0 40 46 47 48 49 54 55 60 98 99 100 140 144 162 191 213 233 240 255
```

Frame 620 is where 1-1's column queue is built: the poke of `$0340` in the frame's savestate is
picked up by that frame's parser sweep, which appends **144 bytes** starting at the offset it
finds (`$0341+off … $0341+off+143`); the tool diffs RAM against the un-poked run. Measured
(sweep end = `$0341+off+143`, clipped only by the diff window `$0340`-`$044f`):

| `$0340` | sweep covers | touches `$0400`? | bytes written at `$0400`+ |
|---|---|---|---|
| 0 (route) | `$0341`-`$03d0` | no | none |
| 40 | …`$03f8` | no | none |
| 47 | …`$03ff` | no (1 byte short) | none |
| **48** | …**`$0400`** | **yes** | `0400←05` |
| 49 | …`$0401` | yes | `0400←01 0401←f8` |
| 54 | …`$0406` | yes | `0400←f0 0401←01 0402←11 0403←23 0404←f8 0405←01 0406←23` |
| 55 | …`$0407` | yes | `0400←23 0401←f0 0402←01 0403←01 0404←23 0405←f8 0406←01 0407←e8` |
| 60 | …`$040c` | yes | `0400←11 0401←23 0402←e8 0403←01 0404←23 0405←23 0406←f0 0407←01 0408←e0 …` |
| 98 | …`$0432` | yes | none in `$0433`+ yet (1 byte short) |
| **99** | …**`$0433`** | yes | `$0433` reached |
| 100 | …`$0434` | yes | `0400`-`040b` all ← `24` (a tile id) |
| 140 | …`$0440` | yes | `0400←47 0401←47 0402←47 0403←b5 0404←b7 0405←b5 0406←b7 0407←20 0408←82 0409←9a` |
| 144 | …`$0444` | yes | `0400`-`0406←47 0407←b5 0408←b7 0409←b5 040a←b7 040b←20` |
| 162 | …`$0444`+ | yes | `0400←20 0401←81 0402←9a 0403`-`040b←47` |
| 191 | … | yes | `0400←20 0401←80 0402←9a 0403`-`040b←47` |
| 213 | … | yes | `0416←20 0417←80 0418←9a` — grazes `Player_YMF_Dummy $0416` |
| 233 | … | yes | `042a←20 042b←80 042c←9a 042d`-`0435←47`, i.e. **`$0433←47`, `$0434←47`** |
| 240 | … | yes | `0431←20 0432←80 0433←9a 0434`-`043c←47` → `Player_Y_MoveForce $0433←9a`, `Block_Y_MoveForce $043c←47` |
| 255 | …`$0444`+ | yes | `0440←20 0441←80 0442←9a 0443←47 0444←47` |

So the exact thresholds are **`off ≥ 48`** to touch `$0400` and **`off ≥ 99`** to touch
`Player_Y_MoveForce $0433` (a full sweep is 144 bytes, and `$0400 − $0341 − 143 = 48`); the
route's tally-steered values are 2 and 7. Written values are queue bytes (`$20`-`$24` high-low
PPU address pairs, `$9a`/`$01` length bytes, tile ids, `$47`/`$b5`/`$b7` from `AttributeBuffer`)
— structured, not free-form, which is why `$0400`-`$040b` land on repeated constants (`24`) at
some offsets and on address pairs at others.

### 4.2 Value sweep: poke the bytes the hypothesis wants, replay to the axe

```bash
PYTHONUTF8=1 python tools/vram/exp.py value --flist 17750-17860 --step 10 --vals 0 255 \
    --addr 0x400,0x401,0x402,0x403,0x404,0x405,0x406,0x407,0x408,0x433
```
```
value sweep: 12 frames x 2 values = 24 replays, baseline axe frame 17866 (objective 17671)
  improvements: 0
```

### 4.3 Milestone sweep: does the poke pull an area load earlier?

```bash
PYTHONUTF8=1 python tools/vram/exp.py milestones --max-loads 20 --back 3 --look 10
```
```
milestone sweep: 20 loads x 4 back-steps x 2 values = 160 replays; earlier loads: 0
```
Each probe injects 0x00/0xff into `$0400`-`$0408` + `$0433` at `L`, `L-1`, `L-2`, `L-3` for the
20 wholesale-RAM-change frames `L` and asks whether the load fires before its baseline frame.
0/160 did.

### 4.4 Local search: can inputs push either offset higher?

```bash
PYTHONUTF8=1 python tools/vram/reach.py --list-high
PYTHONUTF8=1 python tools/vram/reach.py --start 690  --frames 26 --target off1
PYTHONUTF8=1 python tools/vram/reach.py --start 3700 --frames 22 --target off1
PYTHONUTF8=1 python tools/vram/reach.py --start 5540 --frames 16 --target off1
PYTHONUTF8=1 python tools/vram/reach.py --start 177  --frames 14 --target off2
PYTHONUTF8=1 python tools/vram/reach.py --start 5545 --frames 14 --target off2
PYTHONUTF8=1 python tools/vram/reach.py --start 5540 --frames 16 --target off1 --alpha 256 --sweeps 1
PYTHONUTF8=1 python tools/vram/reach.py --start 177  --frames 14 --target off2 --alpha 256 --sweeps 1
```

| window | TAS value | best found | evals |
|---|---|---|---|
| 690 +26 (`off1`) | 42 | 42 | 158 |
| 3700 +22 (`off1`) | 44 | 44 | 150 |
| 5540 +16 (`off1`) | 67 | 67 | 97 |
| 177 +14 (`off2`) | 144 | 144 | 85 |
| 5545 +14 (`off2`) | 29 | 29 | 85 |
| **5540 +16 (`off1`), `--alpha 256`** | 67 | 67 | **4081** |
| **177 +14 (`off2`), `--alpha 256`** | 144 | 144 | **3571** |

The `--alpha 256` runs enumerate every one of the 256 pad bytes per frame, so the widened
ruleset (`U+D`, `L+R`, mid-frame combos) does not open a new append source. The plateau is
structural: offsets are set by *which* status-bar events fire, and no single-frame input change
creates an extra coin/score/block-hit event that the engine bakes in the same frame.

### 4.5 Lean cross-check of every number in this note

No improvement means there is nothing to verify as a *positive*, so the verification target is
the baseline: the whole analysis runs on a RAM trace that Lean reproduces exactly.

```bash
./.lake/build/bin/nesmario replay super-mario.nes .cache/pads.bin .cache/vram_lean_ram.bin
./.lake/build/bin/smbtool objective .cache/vram_lean_ram.bin
```
```
17868 frames in 227456 ms, cycles 532143058
OBJ control=195 axe=17866 frames=17671

frames where Lean and cynes RAM differ: 0          # all 17868 frames, all 2048 bytes
5553  lean 0300/0340/0773 = 67/2/0   cynes 67/2/0   bytes $0335-$0346 identical
12480 lean 0300/0340/0773 = 67/7/0   cynes 67/7/0   bytes $0335-$0346 identical
max lean off1 67   max lean off2 144              # identical to occupancy.py
```

So the trace `occupancy.py`/`exp.py` analyse is the Lean state trajectory, and the objective is
the expected 17671. (A `Bounds` lemma formalising the 144-byte sweep would live in
`NesMario/Bounds/`, which is not this task's file scope — see §6 item 1 for the shape it should take.)

### 4.6 Methodology caveat (why the offsets were not themselves poked for a *route* run)

A savestate taken at frame boundary *f* sits at a different phase than the trace sample: at
`state_at(325)` the savestate has `$0300 = 1`, `$0773 = 0`, while the trace at 325 has
`$0300 = 7`, `$0773 = 6`. A poke into `$0300`/`$0340` is therefore usually erased by the frame's
own NMI before any writer runs (verified: poking `$0300 = 240` at frames 322-328 never survives).
The sabotage experiments above are consequently built at the two points where the phase is
unambiguous and the effect is directly observable — the render it feeds (§4.1) and the physics
bytes it would clobber (§4.2-4.3) — rather than by faking a queue that the real entry point
would wipe.

---

## 5. Why it helps even in principle: the bytes in range are scratch, the ones that matter are out of range

* **[SUPERSEDED — wrong, see the correction in §0: `$0400` is the player's X sub-pixel (x=0 slot of
  `SprObject_X_MoveForce`, reached via the `MovePlayerHorizontally` fall-through).]** Original text:
  `decompiled.html`'s `.eq` block:
  `Player_X_MoveForce = $0705`, `Player_Y_MoveForce = $0433` (= `SprObject_Y_MoveForce`),
  `Player_YMF_Dummy = $0416`. `SprObject_X_MoveForce = $0400` / `Enemy_X_MoveForce = $0401` are
  the shared *object-slot* accumulators (enemies, platforms, block bounce) — the hypothesis'
  "$0400 = player's horizontal sub-pixel" is not what the ROM does, and `$0705` needs
  `off ≥ 935`, i.e. it is unreachable for any 8-bit offset.
* **The reachable band is recomputed or scratch.** The route already overwrites
  `$0363`-`$03d0` (`BowserBodyControls`, `FirebarSpinSpeed`, `VineFlagOffset`/`VineHeight`,
  `BalPlatformAlignment`, `Player_Rel_XPos`, `Player_SprAttrib`, `Enemy_SprAttrib`,
  `SprObject_OffscrBits`) on 216 frames with no effect, because each is rewritten by the
  sprite/level code before use. That is the empirical form of "the queue region is scratch".
* **Frame rules are out of reach.** `IntervalTimerControl $077f`, `AreaParserTaskNum $071f`,
  `ScrollThirtyTwo $073d` sit above `$0700`; 8-bit offsets cannot address them.
* **Even the endgame bytes do not pay.** `$0400`-`$0408` and `$0433` poked to 0x00/0xff at 24
  endgame frames and 160 milestone frames changed nothing (0 improvements) — so even a
  hypothetical primitive with this exact reach would not cross a pipe-entry, flag-grab or axe
  boundary on this route.

## 6. What this buys the project

1. **A closed glitch class for the optimality proof.** In the Lean model the VRAM subsystem can
   be abstracted as "writes `$0300`-`$03d0`, and every byte there is rewritten before it is read
   as a control value". The 144-byte bound is a static consequence of the parser drain (8 task
   slots, of which 4 are `RenderAreaGraphics` 29-byte spans and 1 is `RenderAttributeTables`
   28 bytes), so a `NesMario/Bounds/Vram.lean` lemma of the form
   `∀ σ, vramSpan σ ⊆ Icc $0300 $03d0` (plus "control values in that range are recomputed") is
   provable from the ROM rather than merely observed. Note the architectural ceiling first:
   all buffer-2 stores are `$0341,y` / `$0341,x` with an **8-bit** index, so no buffer-2 write can
   ever exceed `$0440`; buffer-1 stores are `$0301,x`, so `$0400` is the absolute ceiling there.
2. **A reusable harness.** `tools/vram/{static,occupancy,exp,reach}.py` reproduce every number in
   this note from the ROM plus the cached trace; `static.py --check` pins the asm facts (87
   store sites, none missing) so later work cannot silently drift.
3. **A cheap calibration recipe.** "Would this byte, if I could write it, buy a frame?" (§4.2,
   §4.3) is answerable independently of "can I write it?" — useful for the ACE/stack-corruption
   work in notes 37/41, where the write primitive is real but the *target* must be chosen.

## 7. Open questions / risks

- **Two sweeps in one frame.** The 144-byte ceiling assumes one parser drain per frame. A second
  full sweep would take `$0340` to 288, which the 8-bit `sty` wraps to 32 — and in any case every
  buffer-2 store is `$0341,y` with `y ≤ 255`, so a buffer-2 write **cannot exceed `$0440`** by
  construction. No route frame grows by more than 144 (`growth > 144`: none) and every `off = 144`
  occurs at `ctrl = 6`, i.e. flushed before use.
- **Trace/`$0300`-surviving windows are long** (492 and 479 consecutive frames with a pending
  render at 5550-6041 and 12477-12955). If a future route reaches a level load inside such a run
  with a live buffer-2 queue, the append could start from a nonzero offset; today no frame in
  those runs grows from a nonzero offset, and the two longest runs sit in tally/ending states.
- **`WriteBufferToPPU` reads past the buffer** until a 0 terminator. With `$0300 = 67` the stream
  reads `$0301`-`$0353`, so garbage tile/attribute bytes reach the PPU (cosmetic corruption of
  the status bar). It writes no RAM, consumes no frames — not exploitable, not timed.
- **Not investigated:** the `AddrCtrl ∈ {1,2,3,4,5,8,9,11,12}` palette/message streams (they
  read `$0301` only) and the `$8a56` coin-variant block metatile on the route (no coin blocks
  are hit in the tally window).

## Repro summary

```bash
PYTHONUTF8=1 python tools/vram/static.py --check                 # G1 + asm cross-check
PYTHONUTF8=1 python tools/vram/occupancy.py                      # G2 summary
PYTHONUTF8=1 python tools/vram/occupancy.py --frames             # G2 per-frame table
PYTHONUTF8=1 python tools/vram/exp.py render --frame 620 \
    --vals 0 40 46 47 48 49 54 55 60 98 99 100 140 144 162 191 213 233 240 255
PYTHONUTF8=1 python tools/vram/exp.py value --flist 17750-17860 --step 10 --vals 0 255 \
    --addr 0x400,0x401,0x402,0x403,0x404,0x405,0x406,0x407,0x408,0x433
PYTHONUTF8=1 python tools/vram/exp.py milestones --max-loads 20 --back 3 --look 10
PYTHONUTF8=1 python tools/vram/reach.py --list-high
PYTHONUTF8=1 python tools/vram/reach.py --start 5540 --frames 16 --target off1
```
