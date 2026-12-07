# 130 — `hdyn` / `hstore` / `hrmw` refuted as stated; dispatch-closed CFG and route-store census

## Scope

Items 1–3 from note 129: prove `hdyn`, prove `hoff`/`hstore`/`hrmw`, and discharge the 1P
`Inv`/`OnePlayerFrameCase` premises of `onePlayerFrameRouteInvariant`. The finding is that
`hdyn` and the store/RMW premises **cannot be proved as stated: they are false on reachable
states**. This note records formal counterexamples, the corrected CFG and obligations, and
the full-TAS evidence that the corrected obligations hold on the reference run. No
unconditional `hdyn`, `hstore`, `hrmw` or `OnePlayerFrameCase` theorem is claimed.

## 1. `hdyn` is false against the direct CFG

**Hypothesis.** `hdyn` (premise of `Static.tickReachable_pc_mem_cfgNodes`): every
`TickReachable smbRom` state at a `cfgUnresolved` site steps to a `cfgNodes` PC.

**Method.** Compared `cfgNodes` with `Dispatch.lean` and the TAS coverage bitmap. Then
scanned the Lean CPU model forward from `smbBootState` with pure `cpuTick`s (scratch
`#eval`), looking for an unresolved site whose successor is not a node.

**Observation.**

- The old `cfgNodes` had 1,084 nodes: the vector closure under *direct* control flow only.
  It contained **0 of the 173** distinct intended `JumpEngine` targets.
- The 4:54.032 TAS executes 8,240 distinct PCs, and **7,309 of them are outside** the old
  `cfgNodes` (cynes coverage bitmap `.cache/cover.bin`).
- Lean model: after **45,718** boot ticks (no input, no frame boundary) the PC is `$8E16`
  (`jmp ($0006)`), and the next tick lands at **`$8231`** (`OperMode` entry 0), which is not a node.

**Conclusion (kernel-checked, commit `ec3d1bf`).** `NesMario/Static/HdynRefute.lean` proved
`not_hdyn` and `not_tickReachable_pc_mem_cfgNodes` against the 1,084-node graph. The only
axioms beyond `[propext, Classical.choice, Quot.sound]` were the `native_decide` witness
evaluations (`hdynWitness_pc`, `hdynWitness_succ_pc`, `pc_8e16_mem_cfgUnresolved`,
`pc_8231_not_mem_cfgNodes`); **no `sorryAx`**. After the graph was regenerated (§3), the file
now states the graph-independent forms `not_hdyn_of_missing` and
`not_reachable_pc_mem_of_missing` (any node set without `$8231`), plus
`hdynWitness_succ_mem_cfgNodes` for the new graph.

## 2. Unrelativized `hstore` and `hrmw` are false

**Hypothesis.** `hstore`/`hrmw` (premises of `Bounds.boot_machineRouteWalkLaw_of_official`):
no `TickDecodeReachable` store/RMW has an effective address at `$075C`/`$075F`/`$0760`.

**Observation.**

- Lean model: after **25,836** boot ticks, `InitializeMemory` executes `$90DC: sta ($06),y`
  (opcode `$91`) with effective address **`$0760`**, on a state with valid route key and
  2 KiB RAM.
- TAS (cynes): `$B2FD: INC $075C` (an RMW of a route byte) executes, first at frame 1,944.

**Conclusion.** `not_hstore` is kernel-checked (`HdynRefute.lean`). Its extra axioms are
only the `native_decide` witnesses `hstoreOpc_eq`, `hstoreDecoded_ta`, `hstoreFrame_size`
and `hstoreFrame_valid`; **no `sorryAx`**. `hrmw` fails on the TAS trajectory. A formal
Lean witness would need emulating about 1,944 input frames, which was not attempted. Note
128 already showed `MachineRouteAtomic` (the other premise of that theorem) is too strong.
The `boot_machineRouteWalkLaw_of_official` pipeline is therefore unusable for SMB. The
block-relativized `RouteOnePlayer` path (note 129) is the right one.

Engineering note: the first `not_hstore` attempt hit a **kernel deterministic timeout**.
Stating the decode witness through `def`s made the kernel whnf a projection of
`tickN 25836 …`. Stating the decode closure over a *variable* state
(`tickDecodeReachable_of_frame`) avoids evaluating it.

## 3. Corrected CFG: closed under the 247 dispatch entries

`tools/route/static_cfg.py --dispatch-seeds` now:

- seeds the 247 intended `JumpEngine` entries (173 distinct targets, exact `.dd2` lengths);
- gives `jsr JumpEngine` (`$8E04`) **no return edge**, because `JumpEngine` pops that return
  address to find its table. The old rule decoded the 18 tables as code, which produced 3
  out-of-ROM "exits" (`$8240→$0173`, `$858C→$2082`, `$9746→$7897`). `Cfg.staticSuccessors`
  has the same exception, and `CfgJump.cpuTick_jsr_staticSuccessors` is updated;
- adds the PC after each `JAM` as a node. The CPU model advances past `JAM` before freezing,
  and `CfgLinear.linearCfgSafe` failed on `$D965` until this was added.

Result (`NesMario/Static/CfgData.lean`, regenerated): **10,712 nodes, 12,531 edges, 0 exits,
338 unresolved** (336 `RTS`, 1 `RTI`, 1 `jmp ($0006)`), 3 `JAM` terminals (`$D965`, `$D96C`,
`$F34A`). All 8,240 PCs the TAS executes are nodes.

With this graph, `hdyn` is no longer refuted by the dispatch witness. It reduces to three
run-time transfer invariants, which are the corrected item 1:

| obligation | statement | TAS evidence (17,868 frames) |
|---|---|---|
| (D) dispatch | at `$8E16`, the word at `$0006` is one of the 247 intended entries (index in range at all 18 sites) | `dispatch_hist.py`: `off-table sites: 0` (note 129) |
| (R) return | every `RTS` pulls a `jsr`-pushed pair, so it returns to a JSR fall-through | `stack_audit.py`: `rts=2371840 rts_odd=0 rts_target_bad=0 sp_bad=0 shadow_bad=0 sp=E6..FF` |
| (I) interrupt | every `RTI` returns to the interrupted node | `stack_audit.py`: `rti=17844 interrupts=17844 brk=0` |

## 4. Corrected store/RMW obligations: static census

`tools/route/store_census.py` classifies every memory write at a node: 1,725 stores and
240 RMWs. A write is "watched" if it can reach `$075C`/`$075F`/`$0760` or `$077A`
(NumberOfPlayers), including mirrors. `NesMario/Static/RouteStoreCensus.lean` certifies the
lists with `native_decide`: `route_store_census` (completeness) and `route_store_sites_exact`.

- **11 direct** (absolute operand is a watched byte): `$8293` (`sta $077A`), plus the ten
  route-writer instructions `$830E $8316 $846F $8472 $8478 $B2FD $B315 $DF26 $DF3B $DF3E`.
  These are exactly the blocks proved in `RouteOnePlayer.lean`.
- **40 indexed** (`abs,X`/`abs,Y` window contains a watched byte), e.g. `$929E sta $075A,X`
  (2P `SwapPlayers`, skipped in 1P), `$9578 dec $0730,X`, `$9757 sta $0730,X`,
  27 `sta $06A1,X/Y` area-parser buffer writes, and `$FFF7` (vector data reached only via
  the BRK seed).
- **10 indirect** (`(zp),Y`): `$871C $90DC $94F7 $B9B5 $BD4B $BE35 $BEF4 $DE20 $E007 $F3BD`.
- Every other memory write (1,904 sites, zero-page modes or absolute windows that miss all
  four bytes) cannot reach a watched byte for any register or RAM value.

So corrected `hstore`/`hrmw` (item 2) mean: outside the writer blocks and the
`InitializeMemory` reset clear, the 40 indexed sites keep their index and the 10 indirect
sites keep their pointer away from the four watched bytes.

**TAS evidence.** I added `AUDIT_WATCH=1` to `tools/cynes_trace/pc_audit.cpp`. It records
every PC whose execution *changes* a watched byte. Over all 17,868 frames:

| addr | pc | changes | first frame |
|---|---|---|---|
| `$075C` | `$B2FD` | 5 | 1944 |
| `$075C` | `$DF3E` | 2 | 3766 |
| `$075F` | `$DF26` | 2 | 3766 |
| `$0760` | `$B315` | 7 | 1944 |
| `$0760` | `$DF3B` | 2 | 3766 |

`$077A` never changes. **No indexed or indirect site changes a watched byte.**
`stack_audit.py` also reports `PTR total=61389 bad=0`. The only indirect-store pointers
in page 7 are at `$90DC` (`InitializeMemory`, `init=34375 init_bad=0`).

`hoff` (official opcodes only) is not refuted. The corrected graph still has 3 `JAM` nodes
and the unofficial `$F3BD SHA`. `$D965`, `$F34A` and `$F3BD` lie beyond the constant
always-taken branches of note 128. `$D96C` only entered the graph through the post-`JAM`
node `$D966`. Proving these unreachable needs flag invariants at `$D963`/`$F3AF`, which
also depend on (R).

## 5. Item 3: discharging `Inv` / `OnePlayerFrameCase`

This was not done. The route-preserving disjunct of `OnePlayerFrameCase` needs a predicate
`P` closed under every `cpuTick` that never changes the route key. That is exactly the
corrected `hstore`/`hrmw` over all reachable states. The block disjunct also needs "at most
one writer block per frame" and `BlockClean`. Both rest on (D), (R), (I) and the 50
index/pointer bounds above. These are whole-program invariants, about one per dispatch site
and indexed site. They are not single lemmas.

## Verification

- `lake build NesMario.Static.HdynRefute` against the 1,084-node graph: passed (113 jobs).
  `#print axioms`: no `sorryAx` (§1, §2). Committed `ec3d1bf`.
- Regenerated graph: `lake build NesMario.Static.CfgStep NesMario.Static.HdynRefute
  NesMario.Static.RouteStoreCensus` passed (115 jobs, 5m24s; `CfgData` 76 s, `Cfg` 90 s).
  `route_store_census` and `route_store_sites_exact` depend only on
  `[propext, Classical.choice, Quot.sound]` plus their own `native_decide` certificate.
  Full `lake build` passed (369 jobs), and there are no `sorry` matches in the two new files.
- TAS audits (17,868 frames, 171,367,607 instructions): `pc_audit` `ram=0 io=0 offmap=0`;
  `stack_audit` CLEAN; route-byte watch as tabled.

## Next

1. Prove the Lean reduction `hdyn ⇐ (D) ∧ (R) ∧ (I)` from `cpuTick_rts_pc`, `cpuTick_rti_pc`
   and `cpuTick_jumpEngine_pc`, with `dispatchTargets ⊆ cfgNodes` and
   `jsrReturnSites ⊆ cfgNodes` by `native_decide`.
2. Prove the effective-address bridge: a node outside `routeStoreSites` writing memory has
   a route-safe `ta`, using `addr_*_ta` lemmas per mode.
3. Attack (R) as a shadow-stack invariant, then (D) per site, starting with `OperMode` (`$8215`).
