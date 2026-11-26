# 85 — The 8-4 room-4 frame does not exist: the water room is optimal at 696

Status: **L2 closed at 0 frames, not 1.** `notes/84`'s gap table listed 8-4 room 4 as
`floor 695 / TAS 696 / gap 1` — that 1 was an artefact of comparing two different instruments.
The finer instrument puts the floor at 696, which is exactly what the TAS spends.

## 1. The two instruments

| instrument | floor | what it allows |
|---|---|---|
| `tools/endgame/l4.py --bound` | **695** | the direction bytes `(facing, movingdir)` quantised *freely* per frame, so every frame may take the doubled friction `$98·2` |
| `tools/endgame/model84.py --dp`, `NesMario/Endgame/L4DP.lean` | **696** | the three-writer automaton on `($57, $0705, $45, $33)`: the pad drives `facing` (`LRWater` `$b3aa`), `movingdir` (`SetMoveDir` `$b14a`), and a skid under `|$0700| < $0b` zeroes `$57` (`GetPlayerAnimSpeed` `$b5b3`) |

`l4.py --bound`'s gate table is sound as an upper bound on one-frame gain but it is a *relaxation*:
it forces the direction bytes rather than deriving them, so its `Δv = 304` (doubled) at **every**
`s = 0..23` is unreachable — `notes/70` §6 records that and §7 replaces it with the automaton.
The 695 was never a schedule; it was the relaxation's fixed point.  `model84.py --dp` prints

    695 frames: 16301 units vs room 16325 -> SHORT
    696 frames: 16325 units vs room 16325 -> OK

## 2. The number the DP could not supply

Both figures above compare against `ROOM = 16325`, which is *the TAS's own* `Σ $57` — circular as a
requirement.  What room 4 actually demands is a position, so the missing link is the pipe's
threshold.  Measured from the TAS (`.cache` window, `endgame.common.trace`):

| frame | `x24` | `$57` | `yabs` | `GES` |
|---|---|---|---|---|
| 16719 (room-4 entry) | `14336` | 0 | — | 8 |
| 17413 | `274768` | 24 | 368 | 8 |
| 17414 | `275152` | 24 | 368 | 8 |
| 17415 | `275536` | 24 | 368 | **2** |

So the pipe enters during frame 17414, moving at the cap, and the trigger threshold `T` satisfies

    275152 < T <= 275536        (y = 368 on both frames: the same row, so it is a position test)

and the travel accumulated by the start of that frame is

    (275152 - 14336) / 16 = 16301        -- exactly the DP's 695-frame maximum

with zero remainder: the TAS sits *exactly* on the automaton's 695-frame optimum (16301 units,
`x24 = 14336 + 16 * 16301 = 275152`) and that position does not trigger the pipe.  One more
movement frame at the cap gives `275536`, which does.

**Therefore the room needs at least 16302 units of travel, no 695-frame schedule can produce more
than 16301, and the minimum is 696 frames — the TAS's own spend.** Room 4 is optimal.

## 3. What this changes

* `notes/84`'s gap table: 8-4 room 4 goes from gap 1 to **gap 0**, and `notes/70` §7's "L4 closed"
  now has the requirement side as well as the achievability side.
* The TAS's `Σ $57` over the room equals the automaton's maximum to the unit, which is a strong
  independent validation of `model84.py` and of `L4DP.lean`'s `dpMax 30 = 341` + cap-locked tail.
* The other room-4 segments were already input-independent: the pipe wait and blackout (52 frames,
  `notes/69` S3, all pads identical) and the room-5 load + exit (122 frames, S4).  So 8-4 has no
  frames left anywhere in the water room.

## 4. Residual obligation

`T > 275152` is a **measurement** at `y = 368`, not a theorem from the ROM.  The formal statement
would be: "the side pipe at tile column 67 (`x24` 274432..278527) does not enter unless the
player's `x24 >= T'` with `T' > 275152", derived from the block-collision code
(`BlockBufferChk` and the side-pipe handler).  Everything else in the chain is machine-checked
(`L4DP.l4_dp_max`, `Ramp84.l4_tight`, `Ramp84.l4_last_frame`, kernel `decide`, no `native_decide`).

Note that `Ramp84.l4_last_frame` currently concludes `s + 695·24 < 16325`; the sharper statement the
measurement licenses is `s + 695·24 < 16302`, i.e. short of the *trigger* rather than short of the
TAS's travel.  Same proof, tighter reading — worth restating when the pipe threshold is formalised.

## 5. Reproduce

```bash
PYTHONUTF8=1 python - <<'EOF'
import sys; sys.path.insert(0, 'tools')
import endgame.common as C
ps, emu, x0 = C.pads(), C.Emu(), None
for f in range(17500):
    d = C.trace(emu.save())
    if f == 16719: x0 = d['x24']
    if 16719 <= f <= 17420 and d['ges'] == 8: last = (f, d['x24'], d['yabs'])
    emu.step(ps[f])
print(x0, last, (last[1] - x0) // 16)      # 14336 (17414, 275152, 368) 16301
EOF
python tools/endgame/model84.py --dp       # 695 SHORT / 696 OK
```
