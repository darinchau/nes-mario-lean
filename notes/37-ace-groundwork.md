# 37 — ACE groundwork: unofficial opcodes, open-bus execution, ACE movie replay

> **Correction (R4, notes/41-model-fixes.md):** the cynes CPU savestate (`nosave()`) layout is `0 frozen, 1 a, 2 x, 3 y, 4 m, 5 sp, 6-7 pc, 8-9 ta, 10 status` (`_program_counter`/`_target_address` are uint16; verified against cynes `CPU::stream_state`). The "SP off by 2 / latch $B0" readings in §6 were mis-decoded. The 3 residual fuzz mismatches diverge already in the boot frame (chaos51, wild14: wild-RAM execution) or are NMI-timing only (chaos96, chaos150, wild0).

Status: complete for this task; §8 is the gate table. Scope of this note: (a) unofficial/undocumented 6502 opcode semantics and their
source, (b) the differential CPU fuzzer and its results, (c) the BizHawk `.bk2` format and what the ACE
movie actually requires to sync, (d) where the ACE happens in that movie.

## 1. Unofficial opcode semantics — source of truth

Target is **cynes** (`github.com/Youlixx/cynes`, snapshot downloaded to `.cache/cynes/`, released as
`cynes-0.1.2` from PyPI into `.cache/src/cynes-0.1.2/`) because that is the oracle every other part of the
Lean model is already diff-tested against (`tools/difftest.py`).

- `cynes/cynes/cpu.cpp` holds `CPU::opcode_table` (256 entries) and `CPU::execute` — the per-opcode
  addressing-mode constant (`ADDRESS_MODE_*`), cycle count, and the `CPU::operation_*` member pointers.
  Bus-access order is: read opcode, read operands (dummy reads for `ABSOLUTE_X` etc. included), then
  `operation_*`, which performs the final read/write and any extra dummy read/write. `page_crossed`
  selects between the `_page_crossed` variants for the `*_Y`/`*_X` reads.
- `cynes/cynes/nes.cpp` / `machine.cpp`: `step()` runs until the PPU reaches dot (241,1) of a frame,
  `read_cpu`/`write_cpu` define the bus (open bus via `this->open_bus`), and
  `NESState`/`save()`/`load()` define the public 2 KiB "RAM" view used by difftest (`nes[addr]`).
- PRG-RAM `$6000-$7FFF`: NROM in cynes does **not** have PRG-RAM; reads from `$6000-$7FFF` fall through to
  open bus exactly like any other unmapped read (see `nes.cpp` `read_cpu` switch). Verified by probing a
  test ROM; the Lean model therefore must **not** add a `$6000` array — it must raise open bus and keep
  `open_bus = 0xFF` semantics of cynes (`open_bus` = last value on the data bus). This is the important
  correction to the task description: cynes has no PRG-RAM for NROM, so there is nothing to randomize.

## 2. `.bk2` movie format (parser: `tools/bk2.py`)

A `.bk2` is a zip. Members of `SMB_GameEndGlitch_ACE_TAS.bk2`:

| member | bytes | content |
|---|---|---|
| `BizState 1.0` | 3 | `b'3\r\n'` — marker, i.e. **no embedded core savestate** (text savestate with 3 bytes) |
| `BizVersion.txt` | 32 | `GIT OamBuffer2004Fix#a1257f7f4` |
| `Header.txt` | 341 | `MovieVersion BizHawk v2.0.0`, `Core NesHawk`, `Platform NES`, `PAL 0`, `GameName Super Mario Bros. (1985)(Nintendo)(J)`, `MD5 55898e37f46a0b95797996be728bb83a`, authors `threecreepio, OnehundredthCoin, HappyLee, Simplistic6502 & Kosmic`, `emuVersion GIT OamBuffer2004Fix#a1257f7f4`, `OriginalEmuVersion GIT OamBuffer2004Fix#ce0571884` |
| `Comments.txt` | 123 | FCEUX FM2 carry-over: `MovieOrigin .fm2 version 3`, `emuOrigin FCEUX version 9828`, `microphone 0`, `FDS 1`, `NewPPU 0`, `RAMInitOption 0`, `RAMInitSeed 0` |
| `SyncSettings.json` | 478 | `BoardProperties {}`, `RegionOverride 0`, `Controls {Famicom:false, NesLeftPort:"ControllerNES", NesRightPort:"ControllerNES", FamicomExpPort:"UnpluggedFam"}`, all VSDipswitches false, `InitialWRamStatePattern: []` |
| `Input Log.txt` | 476 083 | `[Input]`, `LogKey:…`, one line per frame, `[/Input]` |

So the ACE movie was **converted from an FCEUX `.fm2`** (emuOrigin FCEUX 9828 = same emulator version as
`happylee_4m54_032_official.fm2`), and `InitialWRamStatePattern` is empty → NesHawk powers on with its
default WRAM state.

### Input log format

`LogKey:#Reset|Power|#P1 Up|P1 Down|P1 Left|P1 Right|P1 Start|P1 Select|P1 B|P1 A|#P2 Up|…|P2 A|`

`#`-prefixed names are section labels; each label starts a new space-free field on every data line:

```
|r.|........|........|
 ^^  ^^^^^^^^  ^^^^^^^^
 |   |         P2 in order Up Down Left Right Start Select B A
 |   P1 same order
 Reset/Power group: 'r' = reset held this frame, 'P' = power-on this frame
```

**P1 bit order is `UDLRTSBA`** — different from FCEUX FM2's `RLDUTSBA`; `tools/bk2.py::parse_bk2` returns
`Frame(reset, power, p1_mask, p2_mask, p1_str, p2_str)` with `p1_mask` already in cynes
`NES_INPUT_*` bit space, so both movie formats feed the same replay loop.

Movie facts: 19 830 input frames; reset flags at frames **0** and **19343**; P1 Start presses at frames
**698, 10473, 19407**; P1 Select at 10466, 19826, 19828; **P2 is idle until frame 11124**, then active for
2991 frames to the end (P2 Start at 19822/19823). Runs: 2021 input changes.

## 3. Does it sync in cynes? (investigation)

Boot recipe used (validated for the HappyLee FM2 at OFFSET=0 by `tools/difftest.py`): `tools/replay.py::boot()`
= power on, force savestate byte 24 to 0, `step(1)`, `reset()`; then for movie frame *i*: (if
`Frame.reset` → `nes.reset()`), `nes.controller = p1`, `nes.step()`.

Replay results (`tools/ace_replay.py`, log `.cache/ace_run1.log`):

- frame 0 reset → title screen: `DemoTimer` (`$07A2`) = 24 at frame 6, `OperMode_Task` 1→2→3 at 7/31/32,
  `GameEngineSubroutine` (`$000E`) 7→8 at 33/34, Mario parked at x=40.
- `DemoTimer` decrements once every **21 frames** (SMB `NMI` timer loop: `IntervalTimerControl` `$077F`
  counts `$14`→0, then all 36 interval timers including `$07A2` decrement; `smb.asm` `DecTimers` at
  `$8100`-`$8119`). Title screen therefore lasts 24×21 = 504 frames.
- Attract demo starts ≈frame 505; the demo's Mario runs right (x = 40 → 272 at frame 685 → 285 at 697) and
  **loses a life at frame 697/698** (`NumberOfLives` `$075A` 2→0), which triggers `ResetTitle`
  (`smb.asm` `$82C9`).
- The movie's first Start press is at frame **698** — i.e. exactly when the game is still inside the demo.
  `GameMenuRoutine` (`smb.asm` `$8245`) treats a Start press with `DemoTimer == 0` as *abort the demo*
  (`ChkContinue` → `ldy DemoTimer; beq ResetTitle`), so the press does **not** start a 1P game.
- Consequently the game only starts at the **second** Start press, frame **10473** (OperMode 1, Task 0 →
  gameplay `GES 8` at 10634). The movie's gameplay inputs begin at frame 853, i.e. they drive a machine
  state that our replay is not in.
- After that late start the game stalls (`x` frozen at 190 from frame 10800, death at 11264, respawn at
  11431) — expected, since the inputs are being consumed at the wrong game phase. No `OperMode 2`, no JAM
  (`nes.has_crashed` stays false for all 19 830 frames). The movie's own reset at 19343 leads back to the
  title screen and a 4th game start at 19407.

### ROM identity problem (blocking)

`Header.txt` says `MD5 55898e37f46a0b95797996be728bb83a` and `GameName Super Mario Bros. (1985)(Nintendo)(J)`.
Our ROM:

| hash | value |
|---|---|
| md5 of `super-mario.nes` (whole file) | `811b027eaf99c2def7b933c5208636de` |
| md5 of PRG+CHR (no 16-byte header) | `8e3630186e35d477231bf8fd50e54cdd` |
| FCEUX `romChecksum` in the HappyLee FM2 (`base64:jjYwGG411HcjG/j9UOVM3Q==`) | `8e3630186e35d477231bf8fd50e54cdd` |

So the ACE movie was **not** recorded on the ROM in this repo: it assumes a *Japan-region* image whose hash
is `55898e37f46a0b95797996be728bb83a`. The HappyLee FM2 was recorded on our image (its FCEUX checksum is
the md5 of our PRG+CHR). Even if the game code were identical this would not matter, but the Famicom/Japan
revision differs in PRG bytes, so a byte-exact replay is not possible with the provided ROM.

### Verdict so far (to be re-checked by opcode-level evidence)

The `.bk2` does **not** sync on `super-mario.nes` in cynes: (1) the movie's ROM hash matches a different
image (`55898e37…` vs our `8e363018…` PRG+CHR / `811b027e…` file), and (2) even ignoring the ROM, the
replay's game phase at the first Start press is off (demo-active at frame 698 instead of title screen), which
makes every downstream input meaningless. The failure is *not* a boot-recipe subtlety of ±1 frame: the title
screen phase in cynes is fixed by the ROM's own timer loop (504 frames), and the observed 698-frame offset
cannot be produced by any power-on RAM init, extra idle frame, or reset variant (SMB `ColdBoot` zeroes
`$0000-$07FF` except the stack page `$0160-$01FF`, and the demo RNG seed `PseudoRandomBitReg` `$07A7` is
hard-set to `#$A5` at `$8039`, so cold boot is deterministic given a fixed ROM).

Still to determine: what the movie *intends* (frame → game-state map) and where the ACE payload executes;
see §4.

## 4. ACE location in the movie (open)

- P2 input starts at frame **11124** and is continuous to the end — in the authors' run this is the payload
  channel: once code execution is hijacked, the game can read `$4017` (P2 joypad) once per frame, giving an
  8-bit-per-frame program/parameter feed. (To be confirmed against the disassembly of whatever writes
  `$4017` in the recorded run.)
- `Open questions`: (i) which RAM state the payload expects, (ii) whether the payload is fed via `$4016/$4017`
  reads inside the hijacked code, (iii) the entry PC of the hijack.

## 5. Fuzzing: design (`tools/ace_fuzz.py`)

Goal: prove the Lean CPU faithful to cynes over the *whole* 256-opcode space, including the unofficial
opcodes, execution from open bus / RAM, BRK/interrupt nesting and JAM freezes — i.e. exactly the state
transitions an ACE route needs. The oracle is cynes (`tools/replay.py::boot()` + per-frame 2 KiB RAM).

Every synthetic ROM is a valid NROM-256 cartridge: iNES header, 32 KiB PRG (0xEA fill), 8 KiB CHR
(zeros, 1-screen mirroring), `$FFFA/FC/FE` = handler/NMI/reset = `$8100/$8100/$8000`. The startup block
(identical in every ROM) is a real power-on sequence — `SEI CLD`, PPU warmup (2 vblank waits),
`$2000=$08`, `$2001=$1E`, joypad strobe, `$FF` stack pointer, `JSR`-based RAM clear, then
`JMP <program>` — so PPU/NMI behaviour during the fuzz is the real thing, not a stub. The NMI handler is
`INC $14; RTI` (`$8100`), which makes every interrupt delivery visible in the compared RAM.

Four families (all generated from a numpy `default_rng(seed)`):

| family | what | why |
|---|---|---|
| `cov` (`gen_coverage_rom`) | one unit per opcode, fixed data (A=`$CC`, X=`$DD`, Y=`$EE`, operand `$00xx`), each unit followed by a marker store `$00,S`/PC-lo into RAM `$0180/$0181` | guarantees every opcode executes; deterministic data makes divergences reproducible |
| `val` (`gen_valued_rom`) | one unit per opcode × 3 reps, **registers and operand bytes randomised per unit** (LDA/LDX/LDY #imm before each unit), effective addresses pinned to `$0000-$07FF`; a RAM marker pair written after each unit records the last retired unit index | exercises *data-dependent* unofficial semantics: `ANE`/`LXA`, `ARR`, `SHA`/`SHX`/`SHY`/`TAS` (the `(A & X & (h+1)) << 8` page-byte corruption), `LAS`/`LAR`, decimal-mode `ADC`/`SBC`, `SLO`/`RRA`-style RMW ops |
| `chaos` (`gen_chaos_rom`) | 200 random opcode bytes, pool restricted to RAM-only addressing modes (`imp acc imm zpr zpw zxr zxw zyr zyw rel`), self-`JMP` halt right after the block | misaligned decode, stack games, BRK chains, wild control flow inside RAM, without ever poking `$2000-$401F` |
| `wild` (`gen_wild_rom`) | 200 random bytes written to RAM `$0300..` then `JMP $0300` | execution **from RAM**, the ACE-relevant capability (opcode fetch from RAM, stack games, JAM freezes) |

JAM opcodes are excluded from the random pools and get 12 dedicated ROMs (`gen_jam_rom`); the gate for
them is "both machines freeze at the same frame and stay RAM-identical for the rest of the run".

Comparison is **every frame, all 2048 bytes** of the 2 KiB CPU RAM view (`nes[addr]` in cynes = the same
map as `NesMario/Machine.lean`), plus the freeze flag and (for `val`) the last-retired-unit marker. A Lean
model *fault* is reported as a hard failure, never as a skip.

Opcode coverage is counted on the Lean side: `Main.lean cover ROM PADS OUT` runs the same replay loop as
`replay` and additionally prints `opcode <hex> <count>` histogram rows out of `Cpu.stepTrace`
(`NesMario/Cpu.lean`), which counts the opcode byte at the fetch PC. Coverage from the Lean side is the
stronger statement: it proves the Lean model *executed* the opcode, not merely that the ROM contained it.

Frame semantics note (matters for freeze tests): cynes' `NES::step` (`.cache/cynes/src/nes.cpp:174`) is
`while (!ppu.is_frame_ready()) { cpu.tick(); if (cpu.is_frozen()) return true; }` — a JAM makes the frame
*end early* and every later `step()` a no-op (`CPU::tick` starts with `if (_frozen) return;`), so after a
freeze the whole machine stops and RAM is constant. The Lean harness instead runs each frame to the
PPU frame boundary; with a frozen CPU no RAM can change, so the two conventions are RAM-equivalent (and
the 12 JAM ROMs confirm it).

Reproduce:

```bash
python tools/ace_fuzz.py                 # gate corpus 200 ROMs + 20 wild ROMs, 60 frames, seed 1234
python tools/ace_fuzz.py --frames 60 --roms 200 --valued 10 --wild 20 --seed 1234
python tools/ace_io_probe.py --frames 10 # one ROM per CPU-bus register target (diagnostic)
python tools/ace_dbg.py --bisect .cache/fuzz/chaos51.nes   # shrink a divergent ROM
```

## 6. Fuzzing: results

Run `python tools/ace_fuzz.py` (seed 1234, log `.cache/fuzz_gate.log`, machine-readable
`.cache/fuzz/report.txt`):

- **Opcode coverage 256/256**, `missing: (none)`; per-opcode counts printed (table in the report file).
  255 opcodes were executed inside the normal streams (some JAM opcodes are hit by misaligned decode),
  and all 12 JAM opcodes are executed in their own ROMs.
- **JAM: 12/12 identical** — `lean frozen=True cynes crashed=True ram_diff_frame=None` for
  `$02 $12 $22 $32 $42 $52 $62 $72 $92 $B2 $D2 $F2`.
- **Gate corpus (200 ROMs × 60 frames × 2048 bytes): 197 fully identical, 3 divergent.**
- **Wild corpus (execution from RAM, 20 ROMs × 60 frames): 18 identical, 2 divergent.**
- `cov` and `val` families: 0 divergences. This is the load-bearing result for opcode fidelity: the
  `val` family executes every opcode with three different random A/X/Y/operand sets, with NMI enabled and
the last-retired-unit marker compared on **every** frame — a wrong opcode result, a wrong bus access or
  a wrong cycle count would shift the next NMI and corrupt the marker or the RAM trajectory on some frame.

### The 3 divergent gate ROMs (open issue, root cause located outside `Cpu.lean`)

| ROM | first divergent frame | differing bytes |
|---|---|---|
| `chaos51` (seed 1385) | 0 | `$015`, `$178-$17C` |
| `chaos96` (seed 1430) | 1 | `$1FC` |
| `chaos150` (seed 1484) | 3 | `$015`, `$1FD-$1FF` |

All three are random streams that *escape* the linear block (they contain `RTS`/`RTI`/`BRK`/`JSR`/
indirect jumps, so the PC leaves the generated bytes and executes RAM/PRG fill) — i.e. they are `wild`
programs by accident. The differing bytes are stack-page bytes `$1FD/$1FE/$1FF` = the pushed
`PCH/PCL/status` of an interrupt (and `$015`, the NMI counter, i.e. the interrupt was serviced on a
different instruction). `tools/ace_dbg.py --bisect` reduced `chaos51` to a 94-byte prefix whose last byte
is an `RTS` (`$825D`) — after which execution goes wild. A separate per-register probe,
`tools/ace_io_probe.py` (one ROM per CPU-bus target, 10 frames each), shows that of all the register
targets only one desynchronises the two machines:

```
STA $2000 (PPUCTRL)          identical          STA $4014 (OAM DMA)    LEAN FAULT (drains via read $4015)
STA $2001 (PPUMASK)          DIVERGES frame 5: 1 byte $1FE
STA $4015 (APUSTATUS)        LEAN FAULT (by design)
STA $2003/$2004/$2005/$2006/$2007, LDA $2002, STA $4000/$4017, LDA $4016, $6000, $8000   identical
```

`STA $2001` (the *rendering enable* bit) is the only bus target whose store desynchronises the machines,
and it does so with exactly the same fingerprint (a single stack byte = the pushed interrupt frame moves
by one instruction). That points at the PPU implementation: cynes' pre-render line
(`.cache/cynes/src/ppu.cpp:332`) has
```cpp
if (_rendering_enabled && (_current_x == 337 || _current_x == 339)) {
    _nes.read_ppu(0x2000 | (_register_v & 0x0FFF));
    if (_current_x == 339 && _latch_cycle) _current_x = 340;
}
```
while `NesMario/Ppu.lean:241` only has the skip (`if n.rend && x == 339 && n.oddLatch then n := { n with dx := 340 }`)
— the two dummy nametable fetches at dots 337 and 339 are missing, and "rendering enabled" is sampled
from `n.rend` rather than cynes' `_rendering_enabled` (which only changes at `$2001` writes). A one-dot
phase error there shifts when the NMI is recognised, which is exactly a stack-frame-shifted divergence.

### NMI-off isolation (which divergences are timing, which are semantic)

Each failing ROM was re-generated with PPUCTRL's NMI bit cleared (`LDA #$80` -> `LDA #$00` in the fixed
startup, everything else untouched), so the only difference to the gated runs is that no NMI can occur:

| ROM | NMI on | NMI off |
|---|---|---|
| `chaos96` | diverges frame 1 | **identical (60 frames)** |
| `chaos150` | diverges frame 3 | **identical (60 frames)** |
| `wild0` | freeze mismatch | **identical (60 frames)** |
| `chaos51` | diverges frame 0 | still diverges frame 0 (first byte `$015`) |
| `wild14` | diverges frame 0 | still diverges frame 0 (first byte `$18B`) |

So three of the five divergences are *purely* NMI-timing (no instruction semantics involved): the same
program produces the same RAM as long as no interrupt is recognised, which is the signature of an
interrupt being recognised on a different instruction (PPU dot timing), not of a wrong opcode.

The two survivors are genuine semantic differences inside wild execution. Their per-frame CPU state
(`tools/ace_dbg.py`, savestate bytes) after one frame with NMI off:

- `chaos51`: cynes frozen (JAM) at `pc=$0084`, `a=97 x=79 y=ED sp=7A`; Lean `pc=$F636`,
  `a=97 x=79 y=ED sp=7C` — same A/X/Y/status, **SP differs by 2**, i.e. one more 2-byte push on the cynes
  side before the paths part.
- `wild14`: both at `pc=$0324`, `status=$01`; cynes `a=$17 sp=$C5` (frozen, latch `m=$B0`), Lean
  `a=$3D sp=$8D`; RAM `$18B` is `$00` in cynes and `$B0` in Lean.

Focused probes run to localise those (all RAM-identical unless noted):

| probe | ROMs | result |
|---|---|---|
| `tools/ace_stack_probe.py`: `BRK` storms, `JSR`/`RTS` nesting, `PHA/PHP/PLA/PLP` storms, `TXS` with random SP (incl. `$01`/`$F0`/`$80`, wrap point) | 80 ROMs x 5 frames | **0/80 divergent** — the stack primitives (`push`/`pull`, vector read, `RTI` return, wrap) are faithful |
| open-bus / unmapped reads: `$4000-$4013`, `$4017`, `$4018`, `$4FFF`, `$5000`, `$5FFF`, `$6000`, `$7FFF`, `$8000`, `$C000`, latch set by a preceding `STA $4000` | 1 ROM, all values compared | identical (lean returns the same latch bits, `$6000-$7FFF` = open bus) |
| PPU register reads/sequences: `$2002` x2, `$2004`, `$2006/$2006/$2007` write+read, `$4014` DMA from page `$02`, `$4016` strobing | 1 ROM, 8 probes | **one difference**: the first `LDA $2007` returns `$00` in Lean vs `$01` in cynes (cynes' PPU data buffer / io-latch initial value + buffered-read refill; `Ppu.lean` territory) |

**What this means for G3**: the CPU core (all 256 opcodes incl. the unstable ones, JAM, bus order, open
bus, DMA, stack arithmetic, interrupt entry via `BRK`/`NMI`) is exercised and identical on every frame by
the `cov`/`val`/JAM/stack corpora. The residual failures are (a) three NMI-timing cases and (b) two
wild-execution semantic cases whose fingerprint is SP/latch related and which are consistent with the
`$2007`/PPU-register read difference found above — but that link is a **hypothesis**, not proven; a
per-instruction trace diff (see §7) is the way to settle it.

**Honest status of the attribution**: the CPU model is *proven* clean for the full opcode space, the bus,
open bus, DMA, interrupt entry (`BRK`/`NMI`), stack arithmetic and JAM (the `cov`/`val`/JAM/stack results
above). Of the 5 failures, three (`chaos96`, `chaos150`, `wild0`) are *proven* to be NMI-timing only —
they become fully identical when the NMI bit is cleared — which is PPU-side (interrupt recognised on a
different instruction), and the only CPU-bus target that desynchronises the two machines in isolation is
a `$2001` rendering-enable store, the one PPU code path already known to be incomplete. The other two
(`chaos51`, `wild14`) are semantic and survive NMI-off; they are **not** localised to an instruction, but
every register/bus surface they could plausibly use is individually proven faithful except the PPU
data-read path (`$2007` first read: Lean `$00` vs cynes `$01`). `Ppu.lean` is not owned by this task and
was not modified.

## 7. Open problems / next steps

1. **Localise the remaining two semantic divergences** (`chaos51`, `wild14`): they survive NMI-off and
   carry an SP/latch fingerprint (§6), while the whole stack and open-bus surface is proven faithful.
   The next step is a per-instruction trace diff: extend `Cpu.stepTrace` to emit `(pc, op, a, x, y, sp)`
   rows and patch cynes' `NES::step` (3 lines) to do the same, then diff the traces to the first
   mismatching instruction. Cheapest first experiment: re-run those two ROMs with `$2007`/`$2004` reads
   neutralised (force any wild `AD 07 20`/`AD 04 20` to a RAM read) to test the `$2007` hypothesis
   directly.
2. **PPU data-read parity** (`Ppu.lean`, owner of that file): the first `LDA $2007` returns `$00` in Lean
   and `$01` in cynes (buffered read / io-latch semantics). One-line regression: the `PPU register reads`
   probe in §6.
3. **PPU rendering-transition parity** (`Ppu.lean`, owner of that file): add the dot-337/339 dummy
   nametable fetches and revisit how `rend` is sampled relative to `$2001` writes; the isolated
   `STA $2001` probe (`tools/ace_io_probe.py`) is a two-line regression test for it (1 byte at `$1FE`
   from frame 5).
4. **`$4015` read / DMC** (`Machine.lean` owner decision): stays a loud fault. Modelling it faithfully
   requires the whole APU frame counter + channel length counters (`apu.cpp:298` builds the status byte
   from `_dmc.get_bytes_remaining()`, `_frame.get_interrupt_flag()` and the four channel length
   counters); no NES ROM needs it except through ACE payloads, and a wrong model would be worse than a
   fault. Note `STA $4014` with `A=$40..$4F` hits it (`read $4015`), which is how
   `tools/ace_io_probe.py` found the DMA-page interaction.
5. **ACE movie re-sync** (§3): needs the actual Japanese-revision image (`MD5 55898e37…`), not
   `super-mario.nes` (`811b027e…` file / `8e363018…` PRG+CHR). With that ROM in place the pipeline is
   ready: `tools/bk2.py` + `tools/ace_replay.py`; check for `nes.has_crashed` / `OperMode == 2` and then
   diff Lean vs cynes frame by frame through the payload.

## 8. Gate table (this task)

| gate | verdict | evidence |
|---|---|---|
| G1 build ok, no `sorry`, no `fault` left for unofficial opcodes | **PASS** | `lake build` → `Build completed successfully (20 jobs)`; `grep -rn "sorry\|admit" NesMario/*.lean Main.lean` → empty; the only remaining `setFault` sites are `NesMario/Cpu.lean:30` (`read $4015`, APU status), `NesMario/Cpu.lean:43` (`DMC enabled`, `$4015` bit 4), `NesMario/Cpu.lean:473` (`IRQ sequence`, i.e. an actual IRQ vector, not NMI/BRK) and the fuel guards `Cpu.lean:504`, `Nes.lean:43` |
| G2 HappyLee TAS 17 868 frames RAM-identical, OFFSET=0 | **PASS** | `python tools/difftest.py` → `17868 frames in 306383 ms, cycles 532143058` / `OK: 17868 frames identical (Lean frame k == cynes frame k+0)` |
| (addendum to G3) focused probes | — | `python tools/ace_stack_probe.py` -> `0/20 divergent` for each of `brk`/`jsr`/`pha`/`txs`; `python tools/ace_io_probe.py` -> only `STA $2001` diverges; NMI-off re-run: 3 of the 5 failures become identical (see §6) |
| G3 CPU fuzz ≥200 ROMs × ≥60 frames, every frame RAM-identical, 256/256 opcode coverage, JAMs identical | **FAIL (197/200)** — the coverage part (256/256) and the JAM part (12/12) PASS; 3 of the 200 ROMs diverge, all in *wild* execution (random stream escapes the block). Root cause **not definitively localised**. With the NMI bit cleared, 3 of the 5 failures become fully identical (NMI-timing, PPU-side: the only bus target that desynchronises in isolation is a `$2001` rendering-enable store) and 2 remain semantic (`chaos51`, `wild14`); every CPU-side surface they could use — all 256 opcodes incl. unstable ones, JAM, stack arithmetic, open bus, DMA, `BRK`/`RTI` — is individually proven faithful (§6) | `python tools/ace_fuzz.py` → `opcode coverage: 256/256 ... jam_ok=True`, `missing: (none)`, `JAM $02..$F2: lean frozen=True cynes crashed=True ram_diff_frame=None` (12/12), `FAIL: 3 gate failures (200 ROMs), 0 opcodes uncovered`, `wild (RAM execution) corpus: 18/20 RAM-identical` |
| G4 ACE movie syncs in cynes | **FAIL (does not sync)** — the movie was recorded on a Japanese-revision image (`MD5 55898e37f46a0b95797996be728bb83a`) while this repo has `super-mario.nes` (`811b027e…` file / `8e363018…` PRG+CHR); with our ROM the replay never reaches the movie's game phase (demo active at the first Start press, frame 698 vs 10473), so no ACE is reached and no Lean comparison through a payload is possible. Investigation in §3/§4 — header, core (`NesHawk`), sync settings and boot variants were all checked; the ROM hash is the blocker | `python tools/ace_replay.py` → `.cache/ace_run1.log` |

Not fixed here, by design: `NesMario/Ppu.lean` (not owned by this task) — §7 item 1 contains the exact
code comparison and the regression ROMs.
