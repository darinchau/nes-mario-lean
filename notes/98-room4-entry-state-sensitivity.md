# 98 — How much of the frame-16719 entry state does room 4 actually need?

**Question.** `notes/91`/`92` prove "696 is optimal" with the ledger anchored at the movie's own
entry position (`14336`) and with the whole entry tuple assumed. Which parts of that frame's
~2 KB of RAM are load-bearing, and how far can each be relaxed?

Tooling: `NesMario/Endgame/Room4EntryState.lean` (new), `WaterRoom.speed_envelope` (new public
form of the private envelope), `tools/vram/room4_dispatch_check.py` (corroboration, §6). Everything below is `lake build`-checked; the only axioms are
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

### 1.1 Measured tightness of the 695-frame maximum

`tools/vram/room4_window_edge.py` replays the movie's own pads from the entry state with `x24`
poked (the fraction byte `$0400` carries the shift, so the ledger base moves by exactly the poke):

| `X0` | `U(X0)` | first fire (elapsed room-4 frames) |
|---|---|---|
| `14336` (movie) | 16304 | **696** |
| `14383` | 16302 | **696** |
| `14384` | 16301 | no fire — the shifted run wall-stops |

The `14383` row is the informative one: with one unit *more* demand than `16301` the movie's own
pads still need 696 frames, i.e. they carry **exactly `16301` units in 695 frames** — the
`M(695)` in §1 is not merely an upper bound, it is attained by the movie's own schedule. So the
695-frame impossibility at `X0 = 14336` has a real margin of 3 units, while the window's top edge
(`14384`) is where one more unit of entry position would put a 695-frame contact *inside* the
bound.

The `14384` row is **not** a counterexample to anything: from `16805` on, the shifted trajectory
freezes (`x24 = 41472`, `$57 = 0`) because a 48-subpixel entry shift moves the whole route three
block columns right in screen-relative coordinates and the route wall-stops. The window edges are
statements about the bound, not replay properties; the threshold itself is tested by the frozen
single-frame kill-poke (`room4_exit.py`, `notes/92` §6).

### The movie sits exactly on the bound

Replaying the 4:54 movie's own pads from the room-4 entry and summing `$57` *after* each step:

```
Σ$57 over frames 16719..17413 (695 frames)  = 16301  = M(695)
Σ$57 over frames 16719..17414 (696 frames)  = 16325  = M(696)
final x24 = 275536 = 14336 + 16·16325, remainder 0
speeds    = 1,2,2,3,4,4,5,5, … reaching 24 during frame 16748 (index 29)
```

So the movie attains `M(696)` exactly, and (because post-30 speeds are capped at 24) its prefix
sum at 30 frames is `M(30) = 341`.  The ramp constant is therefore not slack: it is *attained*
by the movie, i.e. `341` cannot be replaced by anything smaller, and the DP envelope
`M(n) = 341 + 24(n − 30)` is exact on the trajectory the theorem is applied to.  This is the
machine side of the `ramp_bound` premise (§4).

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

## 6. Machine corroboration for the premise `notes/97` isolates

`notes/97` shows the bytes `L4DP` actually consumes (`$86`/`$6d`/`$0400`) have eight writer
families outside `PlayerCtrlRoutine` (vine `$b410`, whirlpool `$b81f`, platform `$d619`, climb
`$dead`, impede `$df79`, scroll clamp `$b01a`, area init `$9168`, respawn `$c091`), so §2's
"unused" rows are unused *provided none of those families fires*.  That is checkable on the
machine over the whole room:

```
PYTHONUTF8=1 python tools/vram/room4_dispatch_check.py
frames 16719..17414
  Player_State values seen : [0, 1]        # no climbing/platform/spring states
  abs speed ($0700) values : [1..24]       # never above the cap
  state violations         : 0
  ledger violations        : 0             # x24(+1) - x24 = 16 * $57 on every frame
  abs > 24 violations      : 0
  verdict: no override-writer evidence
```

The ledger identity is the sharp part: each of the eight families writes `$86`/`$6d`/`$0400`
*directly*, so any one of them firing would break `Δx24 = 16·$57` on that frame.  Over the
696 frames it never breaks, and `$57` stays inside `[-24, 24]` (so `$0700`/`$0705` never carry
an absolute that friction did not produce).  This does not *prove* unreachability of the eight
families from an arbitrary entry state — that is the remaining work `notes/97` §3 names — but it
shows the premise holds on the only trajectory the theorem is applied to.

Reproduce:

```
lake build NesMario.Endgame.Room4EntryState
lake env lean /tmp/ax98.lean      # #print axioms on the six theorems above
```
