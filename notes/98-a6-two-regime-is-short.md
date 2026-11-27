# Note 98 — A6 cannot be a two-regime profile (§7 is one frame short)

Status: **negative result, machine-checked** (`NesMario/Endgame/Prof.lean`).

Note 96 §7 proposed to discharge `hprof` in two pieces: a 24-frame vertical prefix in which only
`|V| < 25` is reachable, followed by a `y`-free cap-phase recurrence with the regimes

    |V| ≤ 24, adder ≤ 304   (`t < 24`)
    |V| ≤ 40, adder ≤ 456   (`t ≥ 24`)

Both regimes are sound consequences of `Horizontal.rom_le_profile` (`rom_within_ceiling`,
`profileCap_le_40`, `profileAdd_le_456`), and the shape is a one-dimensional recurrence, so the
whole thing is decidable.  `Prof.lean` runs it:

| profile | distance at t=277 | 278 | 279 | first crossing |
|---|---|---|---|---|
| no prefix (the `FinalRoom` rung) | 170240 | 170880 | 171520 | 272 |
| prefix 20 / 21 / 22 | 167200 / 166976 / 166720 | — | — | 277 |
| prefix 23 / 24 | 166464 / 166208 | 167104 / **166848** | — | **278** |
| prefix 25 / 26 | 165952 / 165696 | **166592** / 166336 | 167232 / 166976 | **279** |

with the gate at `166656` (`Room279.roomGap13`):

* `Prof.prof24_crosses_278 : gateGap ≤ profD 24 278` — the 24-frame split reaches the axe column
  at `t = 278`, i.e. it only reproves the **278** rung (which §21's `any16` DP already gave). The
  `279` rung is out of reach for this architecture, by construction.
* `Prof.prof25_crosses_279 : profD 25 278 < gateGap ∧ gateGap ≤ profD 25 279` — a 25-frame prefix
  does give 279, but it is **not sound**: the prefix ceiling `|V| ≤ 24` must hold for `t ≤ 24`, and
  the fastest trajectory is already at `V = 26` by `t = 24` (the TAS's own ramp: 24, 26, 27, 29,
  31, 33, 35, 36, 38, 40 over `t = 22..31`).

## Why the split is short, and what replaces it

The cap regime's ceiling `456` is not the issue; the *ramp* is.  `456 = 1·256 + 200`, so with the
wide adder the moveforce carries every other frame and the speed steps **+1, +2, +1, +2, …**
(`Horizontal.bandStep`).  A recurrence without the moveforce fraction (`v := min cap (v + add)`,
which is what §7's `maxSpeedStep` computes) takes the speed from 24 to 40 in *one frame fewer* than
the ROM does, and one frame of `V = 40` is 640 subpixels — more than the 448-subpixel slack between
`maxDistY 278 = 166544` and the gate.  So the whole `279` becomes `278`.

The fix is to keep the moveforce in the abstract state, i.e. a DP over `(V, mf)` (plus the mode
flags that select the cap and the adder), with `x` entering only through the weighted sum
`Σ 16·(V_k / 256)`.  That is exactly `ramp_y.py`'s state projection — and `maxDistY`'s own
increments (`Δ = 16·V`, i.e. 384, 384, 416, 432, 464, …, 640) *are* that ramp.  A6 therefore has
to be stated as "the abstract DP's envelope is `maxDistY`", not as "a two-regime ceiling".

Three consequences for the ledger:

1. **A6's statement changes shape.**  `hprof` stays as it is in `Room279.lean:87-93`; what changes
   is the *certificate*: a `decide`-checked abstract DP over `(V, mf, flags)` (sound because each
   abstract step over-approximates `Horizontal.stepRom`), not a profile.
2. **The vertical prefix is still needed, but for the *mode* flags** (which frames can be grounded,
   which can be airborne, and hence which cap/adder is available) — not for the speed ceiling.
   Its length is not 24; the TAS is airborne at `t = 34..37` and grounded again at `t = 38`.
3. **`FinalRoom`'s 278 and the DP's 279 now have a clean explanation**: they differ exactly by the
   moveforce ramp in the first ten cap-phase frames.

## Reproduce

```
lake build NesMario.Endgame.Prof
python notes/scratch/profile_experiment.py   # the same numbers, from the python side
```

## The prefix sweep: 25 is impossible, and 24 is unsound too

`notes/scratch/prefix_sweep.py` enumerates **every** pad sequence over the 8 pad classes that
`X_Physics` distinguishes (`lr = pad & 3`, `B = pad & 0x40`; nothing else reaches the horizontal
step), carrying the full 16.8 `V` via `ramp.step_map`, from the entry state `(V, facing, md) =
(0, 1, 0)`.

| sweep | `t=20` | 21 | 22 | 23 | **24** | first `|V| > 24` | first `V = 40` |
|---|---|---|---|---|---|---|---|
| air only | 12 | 13 | 13 | 14 | **14** | never (cap 24) | never |
| ground only | 21 | 22 | 23 | **24** | **26** | `t = 24` | — |
| free (either mode per frame) | **24** | 25 | 26 | 27 | **28** | `t = 21` | `t = 31` |

So `|V| ≤ 24` is a sound premise only

* through `t = 23` if the run is grounded every frame (it reaches `V = 26` at `t = 24`), and
* through `t = 20` for arbitrary runs (the free sweep is at `25` by `t = 21`).

Feeding those back into the two-regime recurrence:

| prefix | sound? | `t=278` | `t=279` | crossing |
|---|---|---|---|---|
| 20 (all runs) | yes | 167840 | 168480 | 277 |
| 23 (grounded runs only) | yes for those | 167104 | 167744 | 278 |
| 24 | **no** (`V = 26` at `t = 24`) | 166848 | 167488 | 278 |
| 25 | **no** (worse) | 166592 | 167232 | 279 |

**A 25-frame prefix cannot be triggered**, and a 24-frame prefix is not sound either: the fastest
grounded ramp is already at `26` when the prefix would have to still cap it at `24`.  The `279`
that `profD 25` produces is therefore an artefact of an unsatisfiable premise, and the best a
two-regime profile can honestly certify is **278** (grounded runs) or **277** (all runs) — both
below the `279` the DP table already encodes.  Note 98's conclusion stands with two independent
margins, not one.
