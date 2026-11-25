# 61 — The end-of-level tail: three negative results

Status: **closed as negative** — none of the three candidate rungs after B2 is a usable lower bound.
The headline stays at **13,322** (gap 4,349). This note exists so the three candidates are not
re-investigated.

## 1. The title/`Start` wait is *not* forced

`GameMenuRoutine` (`$8245`) accepts `Start` on any frame where `DemoTimer ≠ 0`:

```
8245  GameMenuRoutine: lda SavedJoypad1Bits; ora SavedJoypad2Bits; cmp #Start_Button; beq StartGame
       ...                                  cmp #Select_Button; beq SelectBLogic
8295  ldx DemoTimer; bne ChkWorldSel        ; start still accepted
8298  jsr DemoEngine
82d8  ChkContinue: ldy DemoTimer; beq ResetTitle   ; start ignored only when DemoTimer = 0
```

`DemoTimer` (`$07a2`) is **written but never decremented** in the whole 6502 program:

| site | code |
|---|---|
| `$8fdc/$8fde` | `lda #$18; sta DemoTimer` (`InitializeGame`) |
| `$827d` | `lda #$18; sta DemoTimer` (demo restart) |
| `$8291`, `$8300` | `sty DemoTimer` (zeroed only by the `ResetTitle`/world-select paths) |

So the `beq ResetTitle` branch is unreachable from the menu (only reached with `DemoTimer` already
zeroed by the title *reset* path), and `Start` works as soon as the menu routine runs.

The TAS's title phase (rows 41–1943 of `.cache/trace.csv`, ~1,750 frames before the 1-1 load) is
therefore **frame-rule alignment padding**, not a forced cost. The only forced part of the
pre-game is boot (rows 0–40) plus the 152-frame title ladder (rows 42–193) — a rung of ~190 frames,
too small and too boot-dependent to be worth a theorem.

## 2. The castle walk is not forced either

`PlayerEndLevel` (`$b2ca`) advances the level-end state machine when the player is blocked:

```
b2ca  PlayerEndLevel: lda #$01; jsr AutoControlPlayer    ; hold Right
       lda Player_Y_Position; cmp #$ae; bcc ChkStop
       ... ScrollLock ≠ 0 -> win music, clear ScrollLock
       ChkStop: lda Player_CollisionBits; lsr; bcs RdyNextA
                lda StarFlagTaskControl; bne InCastle; inc StarFlagTaskControl
       InCastle: lda #%00100000; sta Player_SprAttrib
       RdyNextA: lda StarFlagTaskControl; cmp #$05; bne ExitNA
```

The walk stops when `Player_CollisionBits` bit 0 is set (the castle wall), so its length is the
flagpole→castle distance. Measured across the five flagpoles the walk is
**126 / 126 / 126 / 1 / 112** frames — 8-2 takes **one** frame, so the walk can be (effectively)
instantaneous and yields no positive lower bound.

The geometry explains it: in 1-1's area (`$a68e`) the decoder (`tools/bounds_level.py`) finds
`FlagpoleObject x = 3168` and `CastleObject x = 3232` — **64 px apart**, far less than the ~190 px
the 126-frame walks cover. The 126s are waits/state-machine intervals, not distance.

## 3. The flagpole slide (`ges 4`) occurs once in the whole run

`.cache/trace.csv` has exactly **one** `GameEngineSubroutine = 4` window:

| rows | frames | `pl_y` | max `pl_yspd` | `sftask` |
|---|---|---|---|---|
| 14488–14548 | 61 | 17 → 137 | 4 | 0 throughout |

Every other flagpole grab goes straight to `ges 5`: `FlagpoleSlide` (`$b2a4`) only holds the player
in `ges 4` while `Player_Y_Position < $9e`; the TAS grabs low enough on four of the five poles that
the routine immediately does `inc GameEngineSubroutine`. A slide rung would be worth at most ~30
frames (`ceil(120/4)`) and **zero** for four flagpoles.

## 4. Consequence

The only unconditional end-of-level rungs are the ones already proven: `DelayToAreaEnd`'s six
`IntervalTimerControl` ticks (530 frames, notes/58) and the `ScreenRoutineTask` ladder pieces used by
B1/B2. Nothing else in the tail is input-independent in a way that yields a positive bound.

Remaining real work is structural, as listed in `notes/60` §6:

1. **`hK`** — route canonicity (the decomposition hypothesis that all bounds are conditional on);
2. **L5** — the per-frame physics facts (`hadv`, `hstep`, `hcap`, `hfrozen`, `hcover`) as
   consequences of `Step` rather than hypotheses.

## 5. Reproduction

```bash
grep -n "DemoTimer" .cache/smb.asm                     # writes only, no dec
python tools/bounds_level.py                           # leg table; castle/flagpole x via decode_area
PYTHONUTF8=1 python - <<'EOF'
import csv; r=list(csv.reader(open('.cache/trace.csv'))); h=r[0]; d=r[1:]
i={k:n for n,k in enumerate(h)}
ges=lambda x:int(x[i['ges']] or 0)
w=[n for n,x in enumerate(d) if ges(x)==4]; print(w[0], w[-1], w[-1]-w[0]+1)
EOF
```
