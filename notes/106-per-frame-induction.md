# 106 — Per-frame induction: the pad bridge lemma, and what it costs

*Opening question: "Can we do induction on CPU ticks to prove lower bounds?" Follow-up: "a per-frame induction
makes more sense if we don't consider ACE/NMI boundaries, since it is proven somewhere that without ACE the system
only polls controller input once every frame."*

**Short answer.** Yes, and the per-frame level is the only feasible one. The pad lemma the follow-up invokes is
already identified as a TODO (`notes/46-timing-and-end-state.md:22`), not an open research question, and it is
small: a single machine-level bridge from a cycle-indexed input stream to `GameState.next`. Once that has it, no
proof above it ever mentions a tick again.

## 1. The static fact (why one byte per frame is complete)

`$4016` is touched at exactly four sites in the whole ROM, all inside `ReadJoypads $8E5C`:

| site | insn | role |
|---|---|---|
| `$8E5E` | `sta JOY1` (`A=#$01`) | strobe high |
| `$8E63` | `sta JOY1` (`A=#$00`) | strobe **low** — latches buttons into the shifters |
| `$8E6D` | `lda JOY1,x` ×8 | read, shifts the shifter |

Call sites: exactly one, `$80E7: jsr ReadJoypads`, inside the NMI body `$8082-$8181`. `notes/55` §1 shows the NMI
body is the entire frame (main thread idles at `EndlessLoop: jmp $8057`), and `$4017` is written once with `#$FF`
(`$F2DB`, `SndOn`), setting the APU frame-IRQ inhibit. Model side: `$4016`-write with bit 0 clear copies `pad1`
into `sh1` (`NesMario/Cpu.lean:42`); the 8 reads only shift.

So: **one latch cycle per frame ⇒ the frame's input is one byte**, and the abstraction in `NesMario/Frame.lean` —
`GameState.next (pad : UInt8) (g : GameState)` (line 269) — is the honest interface.

## 2. The lemma to prove

```
-- given: exactly one $4016 bit-0-clear write occurs in the frame
stepFrameC (σ : Nat → UInt8) n = stepFrame (fun _ => σ (strobeCycle n)) n
```

Hypothesis must be stated on `GameState`, **not** on `Nes.pad1`: `ReadJoypads` reads `JoypadBitMask,x` (`$8E81`)
*before* conditionally rewriting it (`notes/57`), so last frame's mask is a real input to this frame. It lives in
`GameState`, so this costs nothing, but it is the reason the lemma has to be restated per abstraction function.

Scoping hypothesis: **no ACE** — every `$4016` access happens in exactly one `ReadJoypads` call per frame, which
needs `pc` never in RAM (obligation W, `notes/56`) so that no wild jump can re-enter `ReadJoypads` mid-frame.

## 3. The induction shape (it is already the ladder's shape)

`∀ k < K, ¬ end` is the wrong statement; the ladder is a potential with a 256-frame anti-stall clause:

| obligation | statement | where it lives now |
|---|---|---|
| per frame, all pads | `p (next g pa) ≥ p g - 1` for all 256 `pa` | the leg lemmas' `hcover`/`hstep` |
| no long stall | `p l 0 + legD l * 256 ≤ p l (n l)` | `Assembled.lean:52`, `:151` (`legBoundRampFrozen_le`) |
| endpoints | `p end = 0`, `p start = 17671` | `total_of_parts`, `headline_bound` |

Per-frame burden is 256 pad values per state — ~4 orders of magnitude below the 29,780 cycles/frame (532,143,058
cycles / 17,868 frames), and that ratio is the entire argument for choosing this level.

## 4. The direction that needs care (lag, late NMI, sub-frame input)

- Lag frame (`$09` unchanged, `isLag`): zero `GameState.next` steps, full wall clock ⇒ only adds time.
- Late NMI (`nmiCount = 2` in `StepTrace`): two `ReadJoypads` calls and two handler passes in one wall frame ⇒
  also only adds wall clock, and in game-frame terms it is `≤ 1` step.
- Hence `wallFrames ≥ gameFrames`: a lower bound on game frames transfers upward for free. This is a cheap
  monotonicity lemma worth naming explicitly rather than arguing in prose in seven different notes.
- The single case that can *buy* progress is a sub-frame input that lands between two reads — ruled out by §2.

## 5. Consequence for the open 4,349-frame gap

Nothing above the bridge lemma needs a cycle argument. A tick-indexed statement is only unavoidable for
(a) 1–2 frame sub-frame timing tricks, (b) ACE routes (`SMB_GameEndGlitch_ACE_TAS.bk2`), (c) NMI `$8175`
boundary races. Each of those is *bounded* work (≈3–10k instructions inside one frame, not 532M), so they are
Lean-checkable in a way a whole-game tick walk never is.

## 6. Open items

1. Prove §2 for `GameState` (and re-state for any future abstraction) — currently a TODO with no Lean.
2. Name the `wallFrames ≥ gameFrames` monotonicity lemma; check `StepTrace`/`nmiCount` are the right hooks.
3. `notes/55:30` corrected: `$4017` *is* written (`$F2DB`), with the IRQ-inhibit bit set — conclusion holds,
   evidence now correct.
4. Verify `hcover`'s 256-way clause is genuinely `∀ pad` and not restricted to a "sane pad" subset — a restricted
   clause would be a soundness hole in `legBoundRampFrozen_le`.
