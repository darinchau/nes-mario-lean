# 103 — How far is 696-optimality from "entry state only"?

Follow-up to [102](102-room4-optimality-ledger.md): what exactly still separates the current
theorem chain from a statement whose **only** hypothesis is a byte predicate on the room-4 entry
snapshot (frame 16719, `$6d = 0`, `$86 = 56`, `$0400 = 0`, …).

## 1. The target statement

```lean
theorem room4_entry_only (entry : Nes) (pad : Nat → UInt8) {n pos i row : Nat}
    (hR : Smb.r8 entry.ram 0x57 = 0) (hF : Smb.r8 entry.ram 0x705 = 0)   -- entry snapshot bytes
    (hX : X24 entry < 14384)                                            -- window top (proved)
    (b  : FrameBounds (machine entry pad) n)                            -- 3 speed-law fields
    (ledger : pos ≤ X24 entry + 16 * score (machine entry pad) n)        -- ROM ledger
    (hi : SideIndex i) (hit : (… , row) ∈ pipeBottoms) : 696 ≤ n
```

Everything else in the entry state is *already* absent from the statement: Y, page, camera, timers,
RNG, objects and the scroll buffer do not occur, because the trigger is a function of `x24` and the
ledger is a displacement sum from the entry position (`notes/98` §1, `notes/102` §2 row 6).

## 2. What is already closed (no work left)

| ingredient | theorem |
|---|---|
| window `X0 < 14384` ⇒ 695 frames short | `Room4EntryState.no_entry_before_696_of_x0` |
| window edges `14384`/`14383`, `14000` | `needFrom_14384/14383/14000`, `window_width` |
| ramp `v ≤ 341`, tight | `Room4Ramp.ramp_30`, `ramp_341_attained`, `ramp_constant_least` |
| trigger cell + row (`$6c`, row `0x60`, slot `($86+13)>>4`) | notes/92 (decoded + kill-poke) |
| cell is live (ring buffer, never ahead) | notes/92 §3/§6 |
| `Δx24 = 16·$57`, no losses observed on any frame | notes/91 §1, `tools/vram/room4_probe.py` |
| entry state's unused bytes | notes/98 §2 |

## 3. What is still a hypothesis — 5 groups, all ROM-local

| # | premise | asserts | what closes it | est. |
|---|---|---|---|---|
| 1 | `rest : velocity (m 0) = 0` | `$57 = $705 = 0` at entry | it *is* an entry-byte conjunct (`hR`,`hF`); one rewrite | done in the statement |
| 2 | `cap : velocity (m (t+1)) / 256 ≤ 24` | the speed byte never exceeds 24 | `$b5ef` clamp at `MaximumRightSpeed`, `$d6`-tap-jump clamp at `MaxRightXSpdData`, `$d6b2` zeroing | 3–5 d |
| 3 | `gain : … ≤ max 304 (v + credit + 152)` | at most one adder per frame | split by `$d6 ∈ {1,2}` / tap-jump: friction block vs swim adder; `credit` fires exactly on a `$33 = $45` frame | 2–4 d |
| 4 | `skid : … ≤ max (min 559 (152(t+2))) v` | the 17-frame skid/arrest start | `$d6 = 2` skid path + `ImposeFriction` clamp | 2–3 d |
| 5 | `ledger : pos ≤ X24 entry + 16·score` | position never gains on the ledger | `ImpedePlayerMove`/`BGCollision` arithmetic (`$dca8`, adder 13/2) + the `$0400` accumulator rule | 3–5 d |
| 6 | `hit` | the side-check cell is in `pipeBottoms` | encode the room's 3-row metatile map + `ChkPBtm` in Lean | 2 d |

Total ≈ **2–3 weeks** of ROM-local work; none of it touches the entry state, and **none of it needs
the 696-frame `Cpu.cpuTick` induction**.  That induction (notes/97 §4, the dispatch route) is an
*alternative* to groups 2–5 for the "no other writer interferes" worry, not a prerequisite: the
per-frame `FrameBounds` route is local because each field quantifies over a single frame `t < n` and
`score` is a per-frame sum.

## 4. Reading of "how far"

- The entry state itself is **fully absorbed** apart from two snapshot bytes (`$57 = $705 = 0`).
  The 32-unit margin question is answered exactly: `X0 < 14384` (window top), `X0 ≥ 14000`
  (window bottom), movie at `14336`.
- The remaining distance is a *machine-dynamics* distance, not an entry-state distance: the ROM's
  horizontal speed law (groups 2–4) and the position ledger (group 5) are currently hypotheses
  measured on one movie, not theorems about the code.
- In one sentence: **696-optimality is proved conditional on the entry state modulo the ROM speed
  law and the trigger-cell glue — five ROM-local obligations, roughly two to three weeks, with no
  global induction required.**
