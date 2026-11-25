# S9 — "pc not in RAM" as the weaker no-ACE obligation (lead L6, part 2)

*Follow-up to `notes/55-no-ace-scoping.md`, which scoped L6 into "two run hypotheses" (W: pc never
enters RAM; S: pc is always an instruction start). The reader's point, and the starting point of this
note: **W is the cheaper of the two, so it should be developed as a variant in its own right**, not
just as the observational shadow of S.*

## 0. Answer in one paragraph

W (`pc < $2000` never happens) is the *right* weaker variant, but for a sharper reason than "it is
easier to check": **ROM is immutable, so byte-level ACE requires pc in RAM.** You cannot execute a
byte the game wrote unless pc is in $0000-$1FFF (or a cartridge-RAM page, and NROM has none). So W is
*necessary* for "execute written bytes", while S ("every pc is an instruction start") is neither
necessary nor sufficient for it (S can hold while the game writes to a RAM buffer it never runs, and
can fail while nothing dangerous happens). Cheapness is a bonus: W is one band invariant on one
register, and — as shown in §2 — at the only indirect jump in the ROM it collapses to a single
*byte* test (`hi < $20`), which is where a corrupted dispatch index lands.

The honest price, made explicit in §5: W alone is **not sufficient** for "no ACE", because
(i) executing `$00`-filled RAM is a BRK detour into ROM data (`$FFF0`), not self-written code, and
(ii) an address in `allRamPcs` can be reached with a byte the game *did* write but did not intend to
run. So the theorem to aim at is a *conjunction*: W, plus "no pc in the enumerated RAM set is
executed", plus the stack/return half (§5.4).

## 1. The three pc classes (why W and S fail in different places)

| class | example | writable? | W | S |
|---|---|---|---|---|
| `$8000-$FFFF`, an instruction start | `$8E04` | no | pass | pass |
| `$8000-$FFFF`, mid-instruction | `$D3A2` entry (site `$D2E5`, `A=4`) | no | **pass** | fail |
| `$2000-$7FFF` (PPU/APU/cartridge space; NROM: unmapped) | `$2020` | no | **pass** | fail |
| `$0000-$1FFF` (RAM + mirrors) | `$00A9`, `$0747` | **yes** | fail | fail |

So W is *strictly* weaker than S (`W_of_S` in §3), and its blind spot is precisely "run ROM garbage",
which is unwritable and therefore cannot be *chosen* by the player — the property the no-ACE argument
actually needs. The reverse inclusion fails (`W_not_S`), which is what makes W worth having as a
separate target.

## 2. The arithmetic: at the dispatch, W is one byte test

`JumpEngine` (`$8E04-$8E16`, the ROM's only indirect jump) sets `pc = lo + 256*hi` for two ROM bytes
read as `base+2A+1` / `base+2A+2`. With `lo < 256`:

* `pc < $2000` ⟺ **`hi < $20`** (`target_ram_iff_hi`);
* `pc < $8000` ⟺ `hi < $80` (the "left the ROM" test used in `notes/55`).

These are different boundaries: `$20 ≤ hi < $80` is the *unwritable* gap. W does **not** flag it, and
that is correct for ACE purposes — it is where `ScreenRoutineTask = $0F` sends pc (`$2020`).

The ACE-critical case is `hi = $00`: the pc becomes the page-0 address `lo` (`target_ram_hi_zero`),
i.e. exactly the "dispatch index corrupts a pointer into variable space" shape. A wild store reaching
page 7 does the same one page up (`target_ram_page7`), and §4 shows that is *not* theoretical: 75 of
the 333 RAM successors are page-7 addresses.

## 3. Machine-checked: `NesMario/Bounds/RamPc.lean`

8 theorems, `by decide`/`omega` only, no `sorry`; `#print axioms` shows `propext`, `Quot.sound` and
(for the `omega`/`↔` proofs) `Classical.choice`, while pure-`decide` facts such as `allRamPcs_lt` are
axiom-free. `lake build NesMario.Bounds.DispatchRam` passes (31 s):

| theorem | statement |
|---|---|
| `inRam_iff` | `inRam pc = true ↔ pc < 0x2000` |
| `target_ram_iff_hi` | `lo < 256 → hi < 256 → (inRam (target lo hi) = true ↔ hi < 32)` |
| `target_not_ram_of_hi_ge` | `32 ≤ hi → inRam (target lo hi) = false` |
| `target_ram_hi_zero` | `lo < 256 → inRam (target lo 0) = true` |
| `target_ram_page7` | `lo < 256 → inRam (target lo 7) = true` |
| `inRam_imp_not_inRom` | `inRam pc = true → inRom pc = false` |
| `W_of_S` | S ⟹ W, given instruction starts are ROM addresses |
| `W_not_S` | the converse fails (witness `$D3A2`) |

`W`/`S` are predicates on an executed-pc list; the run-level link to `Machine` is the same open
interface as note 55's I1 (`traceOf` / "pc sequence of the ROM run"), so these are the *arithmetic*
facts a W-proof needs, not yet a statement about `NesMario.Machine`.

## 4. Machine-checked: the RAM half of the dispatch map (`NesMario/Bounds/DispatchRam.lean`)

`tools/jumpengine_ram_lean.py` enumerates all 18 sites × all 128 dispatch values (2304 slots) and
emits, per site, the full 128-entry pc list, `sXXXX_ramIdx` (the `A` whose successor is in RAM), and
`sXXXX_ramPcs` (the distinct RAM successors), with

* `sXXXX_ram_iff (A : Fin 128) : inRam (sXXXX_pc A) = true ↔ A ∈ sXXXX_ramIdx`
* `sXXXX_ram_mem : inRam (sXXXX_pc A) = true → sXXXX_pc A ∈ sXXXX_ramPcs`
* `allRamPcs` — the union, `allRamPcs_lt : allLt allRamPcs 0x2000 = true`, `allRamPcs_len = 333`
* page classes `allRamPcs_p0 .. allRamPcs_p7` with `_eq/_len/_lt/_band`, and
  `allRamPcs_parts_mem : ∀ pc ∈ allRamPcs, pc ∈ allRamPcs_p0 ∨ ... ∨ pc ∈ allRamPcs_p7`
* mirror collapse `allRamPcs_eff` (`allRamPcs_eff_len = 280`), and the `BRK`-vector facts
  (`romVecFFFE`, `romVecFFFE_rom`, `romVecFFFE_not_rampc`, `romVecFFFE_inRomRom`)

152 theorems, `by decide`, 31 s to build, regenerated byte-identically by
`tools/jumpengine_ram_lean.py` (checked: `--out` diff empty).

**Totals.** 599 of 2304 dispatch slots land in RAM, at **333 distinct addresses**: 199 below `$0800`
and 134 in the `$0800-$1FFF` mirrors, i.e. **280 distinct effective addresses**. By page after
mirroring:

| page | 0 | 1 (stack) | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| addresses | 68 | 37 | 30 | 31 | 38 | 14 | 40 | 75 |

Per site (`ram`/`io` = slots of 128 landing in `$0000-$1FFF` / `$2000-$7FFF`):

| site | index | entries | ram | io | site | index | entries | ram | io |
|---|---|---|---|---|---|---|---|---|---|
| `$8215` | `OperMode` | 4 | 33 | 24 | `$B04C` | `GameEngineSubroutine` | 13 | 49 | 20 |
| `$8234` | `OperMode_Task` | 4 | 47 | 27 | `$B34E` | `Y` (climb/slide) | 4 | 45 | 23 |
| `$83A3` | `OperMode_Task` | 5 | 35 | 26 | `$BDBD` | block number | 9 | 25 | 34 |
| `$856A` | `ScreenRoutineTask` | 15 | 34 | 33 | `$C27F` | `Y` (enemy type) | 55 | 16 | 18 |
| `$921B` | `OperMode_Task` | 3 | 43 | 29 | `$C7A8` | `Enemy_ID-$12` | 8 | 26 | 34 |
| `$92C8` | `AreaParserTaskNum-1` | 8 | 73 | 14 | `$C88F` | `Enemy_ID-$14` | 34 | 4 | 36 |
| `$9664` | page-0 scratch | 47 | 22 | 21 | `$C907` | `Enemy_ID,x` | 21 | 23 | 29 |
| `$9743` | `AreaStyle` | 5 | 25 | 43 | `$C987` | enemy slot | 7 | 40 | 21 |
| `$AEDF` | `OperMode_Task` | 4 | 29 | 33 | `$D2E5` | `StarFlagTaskControl` | 5 | 30 | 27 |

Two useful extremes: `$C88F` (`Enemy_ID-$14`) has only four RAM successors (`$00A9`, `$03D0`,
`$0747`, `$16B5`), so a "W for this index is easy" argument is cheap; `$92C8` has 73, so it is the
site to attack first if the enumeration is extended to a reachability proof.

**The page-7 list is largely the game's own variables** (`$0706`, `$0708-$0709`, `$071C`, `$071F`,
`$0722-$0723`, `$0725-$0727`, `$0729`, `$0730`, `$0733`, `$0736`, `$073C-$073D`, `$0747`,
`$0770-$0775`, ...). That is the "dispatch to the address of the index byte itself" shape: the read
`lo hi` bytes come from *other* routines' opcodes/operands, so `$07 xx` pairs are common. It also
means the page-7 bound from `notes/55` §4 (clear loop `InitializeMemory $90CC` at load, not per NMI —
that premise was wrong) cannot be reused as-is; the page-7 addresses are live, and 125/256 bytes in
the band are not `{0,1,2}`-band-compatible.

## 4b. Guard census: the guards do not help where they exist

`tools/guard_census.py` extracts, for every site, the *index source* (last instruction before the
`jsr` that writes `A`) and any upper-bound guard (`cmp #imm` followed by a branch that skips the
dispatch), and classifies the site:

| class | meaning | sites |
|---|---|---|
| `code` | `cmp #imm ; bcs` bounds `A ≤ imm-1` | 3 |
| `data` | index is a game variable, no code bound | 11 |
| `computed` | `sbc`/`adc` index: wraps mod 256, any `A` possible | 4 |

Code-bounded sites: `$92C8` (`ldy #$08; dey` ⇒ `A ≤ 7`), `$C27F` (`cmp #$15; bcs` ⇒ `A ≤ $14`),
`$D2E5` (`cmp #$05; bcs` ⇒ `A ≤ 4`).  The script re-finds the instructions it cites and aborts if
the listing disagrees, so the bounds cannot rot silently.

**The result is the interesting part:** all three code-bounded sites contribute **zero** reachable
RAM slots — their guards keep `A` inside the table (`$92C8` 8 entries, `$C27F` 55, `$D2E5` 5).  So

* slots: 599 → **480**, addresses: 333 → **288** (page split `52/29/23/27/36/12/36/73`);
* every remaining RAM exposure comes from **data or computed** indices: `OperMode_Task`,
  `ScreenRoutineTask`, `GameEngineSubroutine`, `Enemy_ID,x`, `Player_State`, `$00+$07`,
  `Enemy_ID-$12/$14/$24`;
* so "no ACE" cannot be bought from code guards at all — it needs bounds on the game's own
  variables (or on the tables those indices are supposed to index), which is exactly where the
  page-0 (52 addresses) and page-1 stack (29) classes bite.

**Correction (note 64 §3).** `$C27F`'s `cmp #$15/bcs` does **not** bound `A` (the branch
label is the `jsr` itself, so it skips `tay` and dispatches the stale `Y`).  Hence 2/18
code-bounded sites, `allRamPcsReach` = **294** (page split `53/30/24/28/38/12/36/73`) and
`ram_slots_reach` is regenerated accordingly; the "three sites have zero reachable RAM slots"
reading below is superseded, and the measured in-table envelope is in note 64 §2.

Machine-checked: `allRamPcsReach` (+`_len`, `_lt`, `_sub`, `_page_counts`),
`ram_slots_reach = 480`, and per site `sXXXX_reachIdx`, `sXXXX_ramPcsReach`, `sXXXX_reach_iff`
(`A ≤ maxA → inRam pc → A ∈ reachIdx`).

## 5. What W still has to prove (and where W alone is not enough)

### 5.1 The forbidden set is finite and small

**Machine-checked** in `NesMario/Bounds/RamPcRefine.lean` (15 theorems, `propext`/`Quot.sound` only):

| theorem | statement |
|---|---|
| `ram_of_mem_allRamPcs` | `pc ∈ allRamPcs → inRam pc = true` (no side conditions) |
| `W_eq_false_of_mem` | one member of `allRamPcs` in the trace already gives `W tr = false` |
| `W_iff_avoids` | `W tr = true ↔ ∀ pc ∈ tr, pc ∉ allRamPcs` (given the dispatch-map premise `hcov`) |
| `W_of_avoids` | the directed form used by the class proofs |
| `avoid_of_parts` | avoiding `allRamPcs_p0..p7` avoids `allRamPcs` |
| `page7_in_cleared_band` | `pc ∈ allRamPcs_p7 → $700 ≤ pc % $800 ≤ $7FF` |
| `page1_in_stack_band` | `pc ∈ allRamPcs_p1 → $100 ≤ pc % $800 ≤ $1FF` |
| `sC88F_ramPcs_subset` | the narrowest site's four successors, spelled out |
| `mem_of_subset` | `subset a b = true → a ∈ a → a ∈ b` (bridge for the generated `decide` facts) |
| `mem_allRamPcs_of_mem_reach` | `allRamPcsReach ⊆ allRamPcs` |
| `W_iff_avoidsReach` | `W tr = true ↔ tr` avoids the **288** reachable addresses, given `hcov` and the census premise `hguard` |
| `W_of_avoidsReach` | the directed form a class proof uses |

Given `Dispatch.lean` (in-table entries are ROM) and `DispatchRam.lean`, a W-proof therefore reduces to:

> no executed pc is a member of `allRamPcs` (333 addresses, 280 effective), or of the analogous
> out-of-ROM set for S (`$2000-$7FFF`), or is a stack-derived return address (§5.4).

That is a much better target than "every pc is an instruction start": it is a per-address
freedom-from-interference statement, and the addresses are known constants. The one hypothesis
`W_iff_avoids` needs is `hcov` — "every RAM pc in the run is a dispatch successor" — i.e. exactly the
RTS/BRK half of §5.4; without it a non-dispatch RAM pc could violate W while avoiding `allRamPcs`.

### 5.2 Wild pc into cleared page 7 is a BRK detour, not ACE

The NMI's clear loop zeroes page 7, and `$00` is `BRK`. `BRK` ignores `I` (unlike IRQ), pushes 3
bytes and vectors through `$FFFE` = `$FFF0`, which is **data** (`$FFF0: 19 19 1a 1a 1c 1d ...`), so
execution continues into ROM garbage. Consequences:

**Measured** (4:54 pads, one poke at frame 30, `tools/pc_audit.py --poke`): `$073C=$1B` sends pc to
`$00A9`, which executes *one* instruction and then hits `$FFF0` — the `prev` ring reads
`$8E16, $00A9, $FFF0` and `sp` drops `$F9 → $F6` (the three `BRK` pushes). `$073C=$0F` gives
`$2020 → $2032 → $2044 → ... → $208F → $FFF0`, i.e. the unwritable `$2000-$7FFF` gap is itself a
dead end that ends in the same `BRK` vector. So the two non-ROM classes *both* fall into `$FFF0`
data, which is the §5.2 claim observed rather than argued.

* a W-violation that lands in the cleared band cannot execute written bytes (the byte is `$00`), so it
  is a *robustness* bug, not an ACE primitive;
* it corrupts three stack bytes and clobbers `sp`, which is why such excursions show up as S-*
and* W-violations in the audit (§6) while still ending back in ROM;
* the dangerous class is therefore **nonzero RAM bytes at `allRamPcs`**, i.e. the page-0/2-6 variables
  and the page-1 stack data — not page 7.

### 5.3 "pc in RAM" is necessary, not sufficient

A dispatch index can land on a *variable* address whose value is a live game quantity (not attacker
chosen). W then fails while no ACE happened. This is the mirror image of S's blind spot and is why the
note 55/56 pairing is the right formulation: W catches "pc entered RAM", S catches "pc is nonsense";
no-ACE needs *both* readings of a RAM entry, i.e. §5.2's case split on the byte actually executed.

### 5.4 The return half (open)

RTS takes its target from the stack, so W also needs: every pushed return address is a ROM address.
The stack page is in `allRamPcs`-adjacent space (37 page-1 addresses are dispatch-reachable), and
SMB uses `$0100-$01FF` as scratch in places (note 50's open `chaos99` frozen-path stack word), so this
is a real obligation, not a formality. Cheap route: bound the two bytes pushed (`pc` of a `jsr` is
always in ROM by the ROM layout) and show no game code writes a low byte above `$1F` into the active
stack word; experimental route: the audit's S-check already covers it for every replayed movie.

## 6. Runtime oracle: `tools/pc_audit.py` + `tools/cynes_trace/pc_audit.cpp`

Streaming audit of a movie on the native cynes tracer (no per-instruction log):

* three violation classes — `ram` (`pc < $2000`), `io` (`$2000-$7FFF`), `offmap` (ROM address that is
  not an instruction start, from `tools/pc_map.py`, 10701 starts in `$8000-$F90C`);
* `AUDIT_POKE=frame:addr:value` applies RAM pokes before a frame (positive controls);
* `CYNES_FILL` pins cynes' random mapper fill so a movie replays identically across processes;
* honours the movie's reset frames (the ACE `.bk2` resets at 0 and 19343), ignores FM2 command columns
  (the verified `tools/replay.py` recipe replays the 4:54 movie without them).

**Measured on the 4:54.032 TAS** (`happylee_4m54_032_official.fm2`, 17,868 frames, 171,367,607
executed instructions): `min_pc=8000 max_pc=F90C ram=0 io=0 offmap=0 frozen_f=-1`. Both W and S hold on
the fastest known route, with the wrap-around at the end of PRG (`$F90C`) and no JAM. The instruction
count reproduces to the unit across runs once `CYNES_FILL` pins cynes' mapper fill, so the audit is a
deterministic function of the movie (this was re-checked on the `5c292d2` base after the branch split,
together with a from-scratch `lake clean && lake build NesMario.Bounds.DispatchRam`: 7 jobs, green).

**Positive controls** (same pads, one poke at frame 30):

| poke | result |
|---|---|
| `$073C = $0F` (`ScreenRoutineTask`) | `io` violation at `pc=$2020` (the note 55 worked example) |
| `$073C = $1B` | `ram` violation at `pc=$00A9`; the `prev` ring shows `$8E0A`-`$8E16` (`JumpEngine`), i.e. the dispatch target |
| `$0746 = 4` (`StarFlagTaskControl`, guard `cmp #$05/bcs`) | `pc=$D3A2` — ROM, an instruction start, but the *fifth* index of a four-pair table: W and S both pass, semantics do not |

**On the ACE movie.** `SMB_GameEndGlitch_ACE_TAS.bk2` is BizHawk `BizState 1.0`/`NesHawk` and, per
`notes/37`, needs the JP revision ROM (MD5 `55898e37...`); on this ROM the replay desyncs (it loops
1-1). The audit's `ram=0 io=0 offmap=0` on 19,830 frames therefore says nothing about the real ACE
route — treating it as evidence would be a mistake. The tooling is ready for the JP ROM or a
US-synced input log; until then the 4:54 TAS is the only clean positive datapoint.

## 7. Next steps (ranked)

1. **W2 (in progress)**: the reduction is proven, and the guard census (§4b) shows the guards
   contribute nothing, so the residue is 288 addresses driven by *variables*.  What remains per
   class is the byte/variable invariant — page 7 (`$00` ⇒ `BRK` ⇒ `$FFF0`), page 1 (stack
   contents), page 0 (which variable is live) — plus `hcov` (§5.4).  Next concrete targets:
   `$C88F`'s four addresses (`$00A9`, `$03D0`, `$0747`, `$16B5`), the page-7 band (no dynamic
   facts needed), and a bounds lemma for the `sbc`-indexed enemy sites
   (`Enemy_ID-$12/$14/$24` with `Enemy_ID < $15` from the `$C27F` guard family).
2. **JP ROM**: re-run the ACE audit on the revision the `.bk2` was made for (or transcribe the route);
   this is the only way to get a real ACE positive datapoint, and it validates §5.2 empirically.
3. **RTS integrity** (§5.4): prove the pushed return address is in ROM; fuzz the stack page with pokes
   to see whether an RTS into RAM is reachable at all in practice.
4. **Connect to `Machine`**: the trace interface for `W`/`S` on `NesMario.Machine` (same open interface
   as note 55's I1) so these become theorems about the ROM run rather than about a pc list.

## 8. Artifacts added

| path | what |
|---|---|
| `NesMario/Bounds/RamPc.lean` | W/S predicates + 8 arithmetic theorems (§3) |
| `NesMario/Bounds/RamPcRefine.lean` | the reduction `W ↔ avoids allRamPcs` (and `↔ avoids allRamPcsReach`), page-band invariants, `$C88F` set (15 theorems) |
| `tools/guard_census.py` | per-site index source + `cmp/bcs` guard census, with instruction-level verification (§4b) |
| `NesMario/Bounds/DispatchRam.lean` | generated: 18 sites × 128 slots, per-site RAM sets + guard-bounded reach sets, page classes, `allRamPcs`/`allRamPcsReach`/`allRamPcs_eff` (229 theorems) |
| `tools/jumpengine_ram_lean.py` | generator for the above (prints the per-site table in §4) |
| `tools/pc_audit.py` | movie → streaming W/S audit, resets honoured, `AUDIT_POKE` controls |
| `tools/cynes_trace/pc_audit.cpp` | the native auditor (`ram`/`io`/`offmap`, ring of previous pcs) |
| `tools/pc_map.py` | instruction-start map from `.cache/smb.txt` (10701 starts, `$8000-$F90C`) |
