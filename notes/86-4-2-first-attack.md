# 86 — 4-2 first attack: the door is worth ≤ 2.9 frames, and the warp room's left approach is walled

Status: two measurements, one negative and one that narrows the warp-room question. Neither
crosses the 13-frame bar that a frame-rule step costs, so **no objective change yet**.

## 1. Why the door, and what a beam can say that a bound cannot

`notes/77` §3 is the honest state of 4-2: the 63-frame underground slack is *coupled*, and the
coupling (rise ≈ 65 px into a 48-px lane while crossing `x 480..511`) needs block collision and
depenetration in the step function, which no branch has. The one instrument that does not need that
is a search with the emulator as the oracle.

`tools/route/door_beam.py` is that search: forward beam from a chosen frame, all 9 useful pads,
dedup on a coarse `(x24//64, y//4, $57, $9F, $1D)` key, prune to the best `--beam` by `x24`, and
report the best `x24` per depth next to the TAS's own. Depth is frames, so the output is a direct
frames comparison.

```
python tools/route/door_beam.py --start 6750 --depth 78 --beam 250
best gain over the TAS: 7.25 px = 2.90 frames
```

The beam leads the TAS from f ≈ 6805 (the frame the TAS's ground re-acceleration starts) peaking at
**+2.90 frames** around f = 6820–6830, then the lead decays to ~0.5 px once both are at the 40 cap.
So the door is not where 13 frames live: the beam finds a slightly better ground re-acceleration
after the failed jump, not a tunnel pass. It never finds a crossing inside the `y 96..143` lane,
which is the second independent instrument (after `notes/77`'s 44,033 probes) saying the lane route
is not available to a beam that includes every A/B/direction combination.

Reading: **the door contributes ≤ 3 frames.** The TAS's 58-frame door cost is within 3 frames of the
best line this beam can find, and `notes/77` §6 already capped the *tunnel* credit at 22 frames of
which the TAS spends 58 — i.e. even a perfect tunnel pass is dominated by what the beam finds.

## 2. The warp room: the pipe cannot be reached from the left along the floor

The warp room is the biggest single block in 4-2: **476 frames, floor 442** by the distance bound
(`notes/71`), and the TAS's path is `x 24 → 958.75 → 810.5`, i.e. it runs 148 px past the pipe
(x ≈ 810.5) and comes back. If that excursion were avoidable the room would shrink by ~120 frames,
which would smash the objective. `notes/77` §2 left exactly this open ("whether the third pipe is
enterable from its left").

Measured, holding B+right from four entry frames (each at a different height, so four different
shelves):

| from frame | TAS `x` there | `y` reached | where it stops | `v` at the stop | lives |
|---|---|---|---|---|---|
| 7330 | 192.1 | 432 (ground) | **626.2 – 626.9** | 0 → 4 | 2 (no death) |
| 7360 | 267.1 | 432 | **626.2 – 626.9** | 1 → 4 | 2 |
| 7391 | 344.6 | 432 | **626.1 – 626.4** | 0 → 3 | 2 |
| 7415 | 404.6 | 416 | **642.0 – 643.6** | 0 → 4 | 2 |

So the floor route dead-ends at `x ≈ 626.4` on the ground (`y = 432`) and at `x ≈ 643` one shelf up
(`y = 416`), with the speed decaying to 0 and the player pushed back — the `ImpedePlayerMove`
signature from `notes/73`. Nobody dies, nothing is triggered, and the pipe at `x ≈ 810.5` is never
reached. That is why the TAS climbs to `y = 288` and crosses the wall **above** it: the wall spans
`x 626..643` at every height the floor route can occupy.

The excursion is therefore not redundant authoring. What remains open is only the *drop*: the TAS
leaves the upper ledge at `x = 958.75` (`v = 9`, i.e. it hits something), falls to `y ≈ 320..384`,
and runs back left. The question is whether a drop to the pipe's level exists anywhere in
`x 810..958` — if the ledge is continuous to 958 there is none and the landmark is optimal up to the
turn-around (the `notes/71` floor of 442 already charges the turn ≥ 20 frames by the same
acceleration argument).

## 3. Next actions for 4-2, in order of expected value

1. **Terrain map of the warp room** (`x 0..1000`, all rows) from the block buffer, the way
   `notes/73` did the door: this decides the drop question in one artifact instead of a search.
   If a hole exists in `x 810..958`, search from the hole; if not, the 442 floor plus the turn is
   tight and the warp room is done.
2. **Turn-around cost**: the TAS turns at 958.75 and re-accelerates leftward; `notes/71` charges
   ≥ 20 frames by the acceleration argument, but the measured cost is ~40 (7643 → 7683 for `v` to
   reach −40). Worth bounding properly — that is 20 frames of the 34-frame warp-room slack.
3. **The ramp**: 48 frames of ramp where the bound allows 20 (`notes/71`), 28 frames of real loss,
   physical in the horizontal model. Only a *vertical* argument (jumping breaks the ramp) can price
   it, and that is the same block-collision work item.

## 4. Reproduce

```bash
python tools/route/door_beam.py --start 6750 --depth 78 --beam 250   # +2.90 frames
PYTHONUTF8=1 python - <<'EOF'
import sys; sys.path.insert(0, 'tools')
import endgame.common as C
from search.nes import Emu, RAM_OFF, RAM_LEN
ps, states, em = C.pads(), {}, Emu()
for f in range(7735):
    if f >= 7330: states[f] = em.save()
    em.step(ps[f])
for f0 in (7330, 7360, 7391, 7415):
    e = Emu(); e.load(states[f0]); mx = 0
    for _ in range(300):
        e.step(0x41)
        s = e.save(); ram = bytes(s[RAM_OFF:RAM_OFF+RAM_LEN])
        mx = max(mx, ram[0x6D]*65536 + ram[0x86]*256 + ram[0x400])
    print(f0, mx/256)      # 626.9 626.9 626.9 643.6
EOF
```
