# 162 — US-ROM (`super-mario.nes`) ACE Barrier & JP-ROM `.bk2` Analysis

Formalizes the US-ROM (`super-mario.nes`) control-flow / ACE / `OperMode = 2` barriers in
[`NesMario/Proofs/UsRomAceBarrier.lean`](../NesMario/Proofs/UsRomAceBarrier.lean) and
cross-checks them against `super-mario.nes`, `NesMario/Static/CfgData.lean`,
`NesMario/Bounds/Dispatch.lean`, `cynes`, and `SMB_GameEndGlitch_ACE_TAS.bk2` via
[`tools/ace/ace_barrier_analysis.py`](../tools/ace/ace_barrier_analysis.py) (`0` diffs).

## 1. Status & Pre-Handoff Gates

- **Lean build**: `lake build NesMario.Proofs.UsRomAceBarrier` — exit **`0`** (`147` jobs, `0` errors, `0` warnings in owned file; `1,582` lines).
- **Collision check** (UTF-8 no-BOM `import NesMario.All` + `import NesMario.Proofs.UsRomAceBarrier`): `COLL_EXIT=0`.
- **Hygiene scan** (comments stripped): `0` `sorry`, `0` `axiom `, `0` `unsafe `, `0` `admit`, `0` `partial `.
- **Axioms (`#print axioms`, `15/15` headline theorems)**: `0` `sorryAx`, `0` `ofReduceBool`, `0` `trustCompiler`, `0` unexpected axioms (only standard `[propext, Classical.choice, Quot.sound]` + named `._native.native_decide.ax_*` witnesses matching `StackInv` / `ModeDispatchGuards` / `GlobalResidualShrink`).
- **Python cross-check**: `python tools/ace/ace_barrier_analysis.py` — exit **`0`**, **`0` diffs**.

| Theorem | Std | Named `native_decide` | Bad |
|---|---:|---:|---:|
| `usRom_nonAce_of_stackClosureInv` | 3 | 4 | 0 |
| `usRom_nonAce_pc_in_cfgNodes` | 3 | 4 | 0 |
| `usRom_no_bad_exec_tickN` | 3 | 61 | 0 |
| `usRom_jumpEngine_sites_complete` | 3 | 1 | 0 |
| `usRom_jumpEngine_2304_census` | 3 | 2 | 0 |
| `usRom_jumpEngine_tight_18` | 3 | 2 | 0 |
| `usRom_jumpEngine_collision_census` | 3 | 1 | 0 |
| `usRom_jumpEngine_14ticks_target` | 3 | 7 | 0 |
| `usRom_ace_entry_iff` | 3 | 9 | 0 |
| `usRom_0770_full_prg_scan` | 3 | 1 | 0 |
| `usRom_de13_to_de18_exec` | 3 | 3 | 0 |
| `usRom_non_de15_writers_ne_2` | 3 | 3 | 0 |
| `usRom_sole_operMode2_writer_DE15` | 3 | 11 | 0 |
| `usRom_no_operMode2_without_DE15_or_ace` | 3 | 11 | 0 |
| `usRom_no_gameEndGlitch_without_ace` | 3 | 11 | 0 |

## 2. Group 1 — Non-ACE Control-Flow Lock

`usRom_nonAce_of_stackClosureInv` and `usRom_nonAce_pc_in_cfgNodes` prove that under
`StackClosureInv n` or `GlobalSafeInv n`:
- `n.pc ∈ cfgNodes.toList` (no misaligned mid-instruction ROM gadgets),
- `0x8000 ≤ n.pc` (neither work-RAM `pc < 0x2000` nor I/O/expansion/open-bus `0x2000 ≤ pc < 0x8000`),
- `n.frozen = false` and `staticMn n.pc ≠ .JAM` (no JAM freeze),
- `OfficialMn (staticMn n.pc) = true`.

`usRom_no_bad_exec_tickN` lifts this inductively from `smbBootState` across `k` ticks under
`GlobalResidualV2`.

## 3. Group 2 — Complete `18 × 128 = 2,304` `JumpEngine` ACE Surface Census

Scanning the full 32 KiB `NesMario.smbPrg` for `20 04 8E` (`JSR $8E04`) yields **exactly `18`**
sites (matching `dispatchSites` with `0` hidden sites); scanning `cfgNodes` for `6C` (`JMP (ind)`)
yields **only `[$8E16]`** (`usRom_jumpEngine_sites_complete`).

All `18 × 128 = 2,304` `(site, idx < 128)` targets computed directly from `NesMario.smbPrg`
(modeling the real 6502 8-bit `INY` wrap at `a = 127` via `smbTarget`, agreeing with
`Static.siteTarget` for all `a < 127` via `smbTarget_eq_siteTarget`):

| Class | Slots | Share | Notes |
|---|---:|---:|---|
| Intended (`idx < len`) | **247** | 10.7% | `247/247` have `t ≥ $8000` and `t ∈ cfgNodes`; matches `NesMario.Dispatch.entries` |
| Work RAM — Zero Page (`$0000..$00FF`) | **103** | 4.5% | Part of `410` total work-RAM slots |
| Work RAM — Stack (`$0100..$01FF`) | **30** | 1.3% | Part of `410` total work-RAM slots |
| Work RAM — OAM (`$0200..$02FF`) | **22** | 1.0% | Listed exhaustively below |
| Work RAM — Pages `$03..$07` (`$0300..$07FF`) | **255** | 11.1% | `$03xx`: 41, `$04xx`: 32, `$05xx`: 12, `$06xx`: 46, `$07xx`: 124 |
| RAM Mirror (`$0800..$1FFF`) | **189** | 8.2% | Non-ROM mirror execution |
| I/O & Expansion (`$2000..$7FFF`) | **492** | 21.4% | PPU/APU/controller/open-bus |
| Non-intended ROM `≥ $8000`, `∈ cfgNodes` | **334** | 14.5% | Includes unique collision `($C27F, 56 -> $C30E)` |
| Non-intended ROM `≥ $8000`, `∉ cfgNodes` | **632** | 27.4% | Misaligned mid-instruction ROM gadgets / data |
| **Total** | **2,304** | **100.0%** | Non-ROM = `1,091`; Non-intended ROM = `966`; Work RAM = `410` |

> **Correction vs `notes/55`**: `notes/55` reported `251` intended and `962` ROM garbage; exact
> `.dd2` lengths give `$9743 = 3` (not `5`) and `$C7A8 = 6` (not `8`), matching
> `NesMario/Bounds/Dispatch.lean` (`247` intended, `966` non-intended ROM).

### Tight off-by-one witnesses (`idx = len`, `18/18` sites)

`usRom_jumpEngine_tight_18` certifies that `A = len` escapes the intended target table at all
`18/18` sites: `16/18` leave ROM immediately (`< $8000`), while `$9743` (`len = 3 -> $BB20 ∈ cfgNodes`)
and `$C7A8` (`len = 6 -> $A060 ∉ cfgNodes`) stay in ROM:
- `$8215` (4) `-> $00A0`, `$8234` (4) `-> $2004`, `$83A3` (5) `-> $1BAE`, `$856A` (15) `-> $2020`,
- `$921B` (3) `-> $00A9`, `$92C8` (8) `-> $26EE`, `$9664` (47) `-> $2DBC`, `$9743` (3) `-> $BB20` (ROM/cfg),
- `$AEDF` (4) `-> $53AE`, `$B04C` (13) `-> $52AD`, `$B34E` (4) `-> $2060`, `$BDBD` (9) `-> $00A9`,
- `$C27F` (55) `-> $2060`, `$C7A8` (6) `-> $A060` (ROM/non-cfg), `$C88F` (34) `-> $2060`, `$C907` (21) `-> $2060`,
- `$C987` (7) `-> $00A9`, `$D2E5` (5) `-> $05A0`.

### Controllable OAM (`$0200..$02FF`) OOB slots (all `22`)

| Site | `A` (hex) | Target | Site | `A` (hex) | Target |
|---|---:|---|---|---:|---|
| `$8215` | 8 (`0x08`) | `$0200` | `$92C8` | 94 (`0x5E`) | `$0201` |
| `$83A3` | 55 (`0x37`) | `$02C9` | `$B34E` | 7 (`0x07`) | `$02F0` |
| `$856A` | 39 (`0x27`) | `$0201` | `$BDBD` | 49 (`0x31`) | `$02A4` |
| `$856A` | 70 (`0x46`) | `$02F0` | `$BDBD` | 53 (`0x35`) | `$0285` |
| `$856A` | 125 (`0x7D`) | `$029D` | `$BDBD` | 100 (`0x64`) | `$0269` |
| `$921B` | 7 (`0x07`) | `$02A9` | `$BDBD` | 115 (`0x73`) | `$02B0` |
| `$921B` | 119 (`0x77`) | `$0201` | `$C7A8` | 19 (`0x13`) | `$02A9` |
| `$92C8` | 33 (`0x21`) | `$0202` | `$C7A8` | 70 (`0x46`) | `$02D0` |
| `$92C8` | 57 (`0x39`) | `$0201` | `$C987` | 106 (`0x6A`) | `$02D0` |
| `$92C8` | 66 (`0x42`) | `$0202` | `$D2E5` | 76 (`0x4C`) | `$0202` |
| `$92C8` | 85 (`0x55`) | `$0201` | `$D2E5` | 81 (`0x51`) | `$0203` |

Page-7 (`$0700..$07FF`) contributes `124` OOB slots across `16` sites (only `$BDBD` and `$C7A8` have `0`), including `$8215`: `13->$0772`, `90->$0770`; `$8234`: `19/32/81/101->$07A2`, `76->$0772`, `94->$0770`, `119->$07A0`; `$856A`: `65->$073C`; `$921B`: `11/46->$0772`, `19/32->$07A0`, `61->$075A`.

### Entry iff (`usRom_jumpEngine_14ticks_target` & `usRom_ace_entry_iff`)

Executing `14` `cpuTick`s from any `JSR $8E04` site through `$8E04..$8E16` lands at
`smbTarget site (n.a.toNat % 128)`:
- Because `ASL A` shifts modulo `256`, `n.a ≥ 0x80` wraps bit 7 to `n.a - 128`.
- The dispatched slot index escapes the intended table **iff** `len ≤ n.a.toNat % 128`
  (on `n.a < 128`: `len ≤ n.a.toNat`; on `n.a ≥ 128`: `128 + len ≤ n.a.toNat`).
- The target PC value escapes the intended target list **iff** `len ≤ idx ∧ ¬(site = 0xC27F ∧ idx = 56)`
  (`usRom_jumpEngine_collision_census` certifies `($C27F, 55, 56, $C30E)` is the sole collision
  among all `2,057` OOB slots).

## 4. Group 3 — Full 32 KiB `$0770` Audit & Sole `OperMode = 2` Writer (`$DE15`)

`usRom_0770_full_prg_scan` scans all `32,767` adjacent byte pairs in `NesMario.smbPrg` for
`{0x0770, 0x0F70, 0x1770, 0x1F70}`:
- **Exactly `19` hits**, all `0x0770` (**`0` mirror hits**, all `19` in `cfgNodes`):
  - **`11` reads** (`AD` × 10 `LDA $0770`, `AC` × 1 `LDY $0770`),
  - **`8` writers** matching `w0770DirectSites` exactly:
    - `$8031` `8D 70 07` (`STA $0770`, cold boot after `InitializeMemory`, `A = 0`),
    - `$82CB` `8D 70 07` (`STA $0770`, preceded by `$82C9: LDA #$00`),
    - `$82F2` `EE 70 07` (`INC $0770`, `StartGame`, CFG-reachable only from Title Task 3 `$8245`; `0 -> 1`),
    - `$8483` `8D 70 07` (`STA $0770`, preceded by `$8481: LDA #$01`),
    - `$91E5` `8D 70 07` (`STA $0770`, preceded by `$91E3: LDA #$03`),
    - `$9260` `8D 70 07` (`STA $0770`, preceded by `$9257: LDA #$00; ASL A`),
    - `$927E` `8D 70 07` (`STA $0770`, preceded by `$927C: LDA #$01`),
    - **`$DE15` `8D 70 07`** (`STA $0770`, operand bytes at `$DE16..$DE17`, preceded by `$DE13: LDA #$02` inside `HandleAxeMetatile`).

`usRom_sole_operMode2_writer_DE15` proves that under `GlobalSafeInv n`, `ModeStateResidualIdxSafe n`,
`IywPtrSafeWeak n`, and `OperMode2SafePre n`, `ram[0x770]` transitions from `≠ 2` to `2` in a single
`cpuTick` **only at `n.pc = 0xDE15` (with `n.a = 2`)**. `usRom_no_gameEndGlitch_without_ace` lifts
this over arbitrary `cpuTick` traces starting from `OperMode ≠ 2`: reaching `Endgame.isAxeEnd`
(`OperMode = 2 ∧ WorldNumber = 7`) requires either executing `$DE15` or violating the non-ACE /
memory-safety boundary.

> **No unexpected `$0770` writer found** in the full 32 KiB US-ROM PRG scan (`0` hidden or mirror writers).

## 5. `SMB_GameEndGlitch_ACE_TAS.bk2` Analysis & US-vs-JP Barriers

### ROM Identity & Frame-698 `DemoTimer` Desync (`cynes`)

| Image | Size | MD5 |
|---|---:|---|
| `super-mario.nes` (whole file) | 40,976 B | `811b027eaf99c2def7b933c5208636de` |
| `super-mario.nes` (PRG+CHR) | 40,960 B | `8e3630186e35d477231bf8fd50e54cdd` |
| `bk2` `Header.txt` (`Super Mario Bros. (1985)(Nintendo)(J)`) | — | `55898e37f46a0b95797996be728bb83a` |

Confirmed in `cynes` on `super-mario.nes`:
- `DemoTimer` (`$07A2`) loads `24` at frame `6` (`ITC = 20`), takes its first partial decrement at
  frame `28` (`+22f`), then decrements strictly every **`21` frames** (`23 × 21f`) to `0` at frame `511`
  (matching the `24 × 21 = 504`-frame title loop).
- At frame `698` (first `Start`), `mode = 0`, `DemoTimer = 0`, `lives = 2`, `px = 285` (still inside
  the attract demo), so the press resets the title (`lives: 2 -> 0` at `699`, `DemoTimer: 24` at `700`)
  instead of starting 1P gameplay.

### Complete `19,830`-Frame Timeline (`5:29.96` NTSC, `+1,962f` vs HappyLee `17,868f`)

- **Metadata**: BizHawk `v2.0.0`, `NesHawk`, `rerecordCount 17053`, authors `threecreepio, OnehundredthCoin, HappyLee, Simplistic6502 & Kosmic`, `emuOrigin FCEUX 9828`, `InitialWRamStatePattern: []`.
- **Resets**: frames `0` and `19343` (`power = []`).
- **P1 `Start`**: `[698, 10473, 19407]`; **P1 `Select`**: `[10466, 19826, 19828]`.
- **Run 1 (1P Mario, `698..10437`)**: `Start = 698`, first input `853` (`+155f`, matching HappyLee `41 -> 196`), `13/13` byte-exact opening match to HappyLee (`03 81 01 ...`), `9,585f` span (`16` unique bytes, `H = 2.124 b/f`), idle transition gaps `282f`, `1180f`, `205f`, `566f`, `559f`, `563f`.
- **Run 2 (2P game, `10466..19341`)**: `Select = 10466` (switch to 2P), `Start = 10473`, P1 moves `10628..10751` (`+155f` start delay, stops at `10751`), then **`P1 = 0x00` for `8,622f` (`10752..19373`)** while **P2 (Luigi) plays `11124..19341` (`8,218f`)**.
- **Reset + B hold (`19342..19817`)**: `P2 = 0x00` for all `476f`, soft reset at `19343`, P1 holds `B` (`0x40`) for `21f` (`19374..19394`).
- **Run 3 (1P Mario, `19407..19817`)**: `Start = 19407`, first input `19562` (`+155f`), `256f` gameplay (`19562..19817`) whose first **`31` frames** match P2's opening (`11124..11154`) byte-for-byte.
- **Tail burst (`19818..19829`, `12f` = `24` controller bytes)**: the **only** frames in the entire movie with `U+D` (`P1: 19818..19824`, `P2: 19818..19821`), P2 `Start` (`19822..19823`), and tail P1 `Select` (`19826, 19828`).

### Critical Finding on the P2 `$4017` Stream (`11124..19829`)

`notes/37` §4 hypothesized that `11124..19829` might be a continuous 8-bit/frame `$4017` payload feed.
Measured byte analysis refutes that for `11124..19817` and isolates the anomalous input burst to the
final **`12` frames (`19818..19829`)**:
1. **`11124..19341` (`8,218f`) is 2P Luigi gameplay**: only `20` unique bytes, entropy `2.107 b/f` (vs Run 1 `2.124 b/f`), **`0` `U+D` presses**, **`0` `Start`/`Select`**, `2,435/4,000` frames identical to Run 1 ignoring `B`, and matching level-transition idle gaps (`282f`, `1175f`, `207f` vs Run 1 `282f`, `1180f`, `205f`). Printable ASCII runs `≥ 4` are purely repeated button-combo bytes (`0x40='@'`×751, `0x41='A'`×396, `0x42='B'`×83, `0x43='C'`×58) — no text strings or multi-hundred-byte 6502 loader.
2. **`19342..19817` (`476f`) is completely idle** (`P2 = 0x00` throughout).
3. **`19818..19829` (`12f`) is the sole impossible-input dual-controller burst**:
   - `P1`: `CE 4E 8C 4E 8C 4E 8C 81 E3 03 E3 03` (`H = 2.459 b/f`, alternating `8C/4E` and `E3/03`)
   - `P2`: `8C 8F 8D 8D 90 90 87 8A 87 87 87 81` (`H = 2.585 b/f`, bit 7 `A` held all `12f`)
   - Full `ABSTUDLR` / bit-reversed / `RLDUTSBA` / `UDLRTSBA` decodings are printed by `tools/ace/ace_barrier_analysis.py`. Because the JP-ROM (`55898e37…`) is absent from this repo, the exact CPU state at frame `19818` cannot be executed locally; what is proven is why the movie takes `19,830` frames (`5:29.96`, `+1,962f` longer than HappyLee `4:54.032`): it executes two full multi-stage runs (`Run 1` + `2P Luigi`) plus a reset and `256f` opening before the `12f` dual-controller tail burst, rather than a short single-stage GEG run.

## 6. Reproduce

```powershell
$env:PYTHONUTF8="1"
lake build NesMario.Proofs.UsRomAceBarrier
python tools/ace/ace_barrier_analysis.py
```
