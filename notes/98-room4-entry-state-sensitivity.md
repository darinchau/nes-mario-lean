# 98 — How much of the frame-16719 entry state does room 4 actually need?

**Question.** `notes/91`/`92` prove "696 is optimal" with the ledger anchored at the movie's own
entry position (`14336`) and with the whole entry tuple assumed. Which parts of that frame's
~2 KB of RAM are load-bearing, and how far can each be relaxed?

Tooling: `NesMario/Endgame/Room4EntryState.lean` (new), `WaterRoom.speed_envelope` (new public
form of the private envelope). Everything below is `lake build`-checked; the only axioms are
`propext`, `Classical.choice`, `Quot.sound` (`#print axioms`, see §5).

## 1. The chain, as a function of the entry position

Let `X0` be the entry `x24`, `T = 275200` the decoded trigger (`notes/92`), and

* `U(X0) = ⌈(T − X0)/16⌉` — the units of `$57` the room demands;
* `M(n) = 341 + 24·(n − 30)` — the most any controller sequence can carry in `n` frames
  (`WaterRoom.speed_envelope`, from `step_cap` + the 30-frame `ramp_bound`).

`N*(X0)` is monotone in `U`, so the whole room is a step function of `X0`:

| `X0` | `U(X0)` | verdict |
|---|---|---|
| `< 14000` | `> 16325` | 696 is not even enough (`M(696) = 16325`) |
| `[14000, 14384)` | `16302 … 16325` | **N\* = 696** |
| `≥ 14384` | `≤ 16301` | 695 is not excluded by arithmetic (`M(695) = 16301`) |

The window is **384 `x24` units wide = 24 units of `$57`** — exactly one frame at the cap.
The movie enters at `14336`, i.e. **48 units below the top edge** (`14384`).

This is the sharp statement: the position enters only through the inequalities

* `X0 < 14384` — what rules out 695 frames (`short_of_695_frames`);
* `14000 ≤ X0` — what keeps 696 inside the room (`in_room_of_x0_ge`).

Both are linear and `omega`-provable; nothing about `14336` specifically is used.

### Measured-threshold variant

The measured window is `275153 ≤ T ≤ 275200` (`notes/92` §6). Substituting the weakest value
gives the guaranteed-696 interval `[14000 − 47, 14384 − 47] = [13953, 14337]`; intersecting over
the whole measured window leaves `[14000, 14336]`. So under *any* threshold consistent with the
measurement, the movie's entry position is inside the 696 window — and it is exactly on the top
boundary of the intersection, which is the tightest form the conditioning can take.

## 2. Which bytes are used, and what they may be relaxed to

| entry datum | used by | may be relaxed to |
|---|---|---|
| `x24 = 14336` | ledger base (`hpos`) | `14000 ≤ X0 < 14384` (§1) |
| `$57:$0705 = 0` (speed) | the 341 ramp constant | any motion state whose 30-frame ramp is `≤ 341` — the ramp is proved for the *whole* `Run` relation, so this is a constant, not a tuple condition |
| `$0700 = 0` | `Guarded` (excludes the ±40 rows) | `≤ 24`, consistent with `$57` (`Inv`) |
| `$33 = 1`, `$45 = 0` | the `single = 152` adder | `$33 = $45` (a mismatch doubles the adder to `304`) |
| `$0703 = 0` | `single = 152` (`208` when running) | `0` — a non-zero flag is a *faster* ramp, not covered |
| `GES $0e = 8` | dispatch (`PlayerCtrlRoutine`) | `8` only (the entrance routine writes speeds itself) |
| `$0704 = 1` | AreaType → water caps `16/24` | `1` (non-water caps differ) |
| `$1d ∈ {0,1}` | `ChkPBtm` needs `0` at the trigger frame; water handler | `{0,1}` |
| `$070e = 0` | jumpspring gate on `MovePlayerHorizontally` | `0` |

**Unused.** `y`, the page/`$6d`, camera/`$071a..`, timer, RNG, object slots, VRAM/scroll-buffer
contents, score/coins, `$03xx` stack. Two of these deserve a note: `y` is irrelevant because the
trigger reads one row (`buffer1[0x60]`, the object's row) and the player's `y` only has to make
the cell live; the buffer contents are level data, not state, so they are not part of the
conditioning at all (they are the provenance hypothesis `hit`, `notes/92` §2).

## 3. Consequence for the framing of the theorem

The room-4 theorem is a statement about a **region** of the state space, not a point: every state
whose entry `x24` is in `[14000, 14384)` — with the row guards of §2 — has the same optimality
answer. So the result transfers to any nearby movie state (an extracted-room savestate, a
different router into room 4) without redoing the DP, and the *entire* room reduces to one
scalar: `Σ$57` from entry.

## 4. What is still assumed

Unchanged by this note:

* the decoded threshold `T = 275200` (hand-derived, `notes/92` §1; measured window §6);
* the 341 ramp constant — now `ramp_bound` over `Run`, still fed by the `l4_dp_max` table;
* dispatch coverage (`notes/95` §4);
* the `696` upper side (attainability) — the movie, not this note.

## 5. Formal artefacts

| file | theorem | meaning |
|---|---|---|
| `NesMario/Endgame/WaterRoom.lean` | `speed_envelope` | public `v ≤ 24n` and `30 ≤ n → v ≤ 341 + 24(n−30)` |
| `NesMario/Endgame/Room4EntryState.lean` | `no_entry_before_696_of_x0` | position-only conditioning of `frames_to_pipe`: `X0 < 14384 → 696 ≤ n` |
| | `short_of_695_frames` | `X0 < 14384 → 16301·16 < 275200 − X0` |
| | `unblocked_of_x0_ge` | `14384 ≤ X0 → 275200 − X0 ≤ 16301·16` |
| | `out_of_room_of_x0_lt` | `X0 < 14000 → 16325·16 < 275200 − X0` |
| | `in_room_of_x0_ge` | `14000 ≤ X0 → 275200 − X0 ≤ 16325·16` |
| | `needFrom_{14000,14383,14384}` | the demand at the three edges: `16325`, `16302`, `16301` |
| | `entry_in_window`, `window_width` | `14336 ∈ [14000, 14384)`, width `384` |

Reproduce:

```
lake build NesMario.Endgame.Room4EntryState
lake env lean /tmp/ax98.lean      # #print axioms on the six theorems above
```
