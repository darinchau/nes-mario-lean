import NesMario.Proofs.GlobalNoAceBridge

/-!
# Direct `NesMario.cpuTick` Refinement of SMB Core Timing & Endgame Routines (`PhysicsTickRefinement`)

Proves exact 6502 execution theorems directly from `NesMario.cpuTick` + `NesMario.smbPrg` (under
explicit `LocalClean`, i.e., `prg = smbPrg`, `frozen = false`, `dmaPending = false`, `NmiQuiet` —
no NMI interruption during these short basic blocks):

1. **`DecTimers` (`$8100..$8119`, 25 bytes)** — verified `16,765/16,765` gameplay frames (`0` diffs)
   against `cynes` on `happylee_4m54_032_official.fm2` in `tools/route/residual_shrink_audit.py`:
   - `decTimersLoop_exec`: full inductive proof of `DecTimersLoop` (`$810E..$8118`) for any `X ≤ 0x23`.
   - `decTimers_reload_exec`: when `ram[0x77F] = 0`, reloads `IntervalTimerControl ($077F) := 0x14` (`20`)
     and decrements all active frame + interval timers (`$0780..$07A3`, incl. `GameTimerCtrlTimer`
     `$0787`, `EnemyIntervalTimer` `$0796`, and `ScreenTimer` `$07A0`).
   - `decTimers_step_exec`: when `1 ≤ ram[0x77F] ≤ 0x14`, decrements `ram[0x77F]` by `1`, decrements
     active frame timers (`$0780..$0794`, incl. `$0787`), and leaves ALL interval timers
     (`$0795..$07A3`, incl. `$0796` and `$07A0`) untouched!
   - `decTimers_21frame_period`: establishes the exact 21-frame (`20 → ... → 0 → 20`) rule period.
2. **`PauseRoutine` (`$8182..$81C5`, 68 bytes)** — verified `46/46` frames (`0` diffs) against `cynes`:
   - `pauseRoutine_start_toggle_exec`: in Victory mode (`$0770 = 2`) or active gameplay
     (`$0770 = 1 ∧ $0772 = 3`), with `GamePauseTimer ($0777) = 0`, Start pressed (`$06FC & 0x10 ≠ 0`),
     and timer flag clear (`$0776 & 0x80 = 0`), sets `GamePauseTimer ($0777) := 0x2B` (`43`), toggles
     `GamePauseStatus ($0776)` bit 0 while setting bit 7 (`(old ^^^ 1) ||| 0x80`), and queues
     `PauseSoundQueue ($FA) := old + 1`.
   - `pauseRoutine_countdown_exec`: when `$0777 ≠ 0`, decrements `$0777` by `1` and returns at `$819C`.
   - `pauseRoutine_clear_d7_exec`: when `$0777 = 0` and Start is released, clears bit 7 of `$0776`
     (`old &&& 0x7F`) and returns at `$81C5`.
   - `pauseRoutine_44frame_lockout`: proves the exact 43-frame countdown + 1 clear frame = **44-frame**
     minimum lockout before the next pause/unpause Start toggle (bridging `grid-v4`'s pause penalty).
3. **Endgame single-frame refinement**:
   - `delayToAreaEnd_exec` (`$D3A5..$D3AF` / `$D39E..$D3A1`): exact step proving `StarFlagTaskControl`
     (`$0746`) increments iff `EnemyIntervalTimer,X ($0796 + X) = 0 ∧ EventMusicBuffer ($07B1) = 0`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option Elab.async false

namespace NesMario.Proofs

open NesMario NesMario.Static NesMario.Bounds

/-! ## Section 1: Minimal `LocalClean` Helpers for Timing/Endgame Opcodes -/

private theorem ppu3pre_frozen_t (n : Nes) : (ppu3pre n).frozen = n.frozen := by
  rw [ppu3pre, Ppu_tick_frozen, Ppu_tick_frozen]
private theorem ppu3pre_dmaPending_t (n : Nes) : (ppu3pre n).dmaPending = n.dmaPending := by
  rw [ppu3pre, Ppu_tick_dmaPending, Ppu_tick_dmaPending]

private theorem busRead_frozen_ne_t (n : Nes) (hd : n.dmaPending = false) (a : UInt16) (ha : a ≠ 0x4015) :
    (busRead n a).1.frozen = n.frozen := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_frozen]
    have h1 := readCpu_frozen_ne (ppu3pre (apuTick n)) a ha; rw [hrc] at h1
    simpa [ppu3pre_frozen_t, apuTick] using h1

private theorem busRead_dmaPending_pres_t (n : Nes) (hd : n.dmaPending = false) (a : UInt16) :
    (busRead n a).1.dmaPending = false := by
  simp only [busRead, hd, Bool.false_eq_true, ↓reduceIte]; dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    dsimp [poll]; rw [Ppu_tick_dmaPending]
    have h1 := readCpu_dmaPending (ppu3pre (apuTick n)) a; rw [hrc] at h1
    simpa [ppu3pre_dmaPending_t, apuTick, hd] using h1

private theorem fetch_clean_t (n : Nes) (hprg : n.prg = smbPrg) (hpc : n.pc ≥ 0x8000)
    (hf : n.frozen = false) (hd : n.dmaPending = false) :
    (fetch.run n).1 = romByteAt n.pc ∧ (fetch.run n).2.pc = n.pc + 1 ∧
    (fetch.run n).2.prg = smbPrg ∧ (fetch.run n).2.frozen = false ∧
    (fetch.run n).2.dmaPending = false := by
  refine ⟨fetch_eq_romByteAt n hpc hprg, fetch_run_pc n, (fetch_run_prg n).trans hprg, ?_, ?_⟩
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.frozen = false
    rw [busRead_frozen_ne_t { n with pc := n.pc + 1 } hd n.pc (ModeStep.ne_4015_of_ge_8000 hpc)]; exact hf
  · change (busRead { n with pc := n.pc + 1 } n.pc).1.dmaPending = false
    exact busRead_dmaPending_pres_t { n with pc := n.pc + 1 } hd n.pc

private theorem rawWrite_frozen_ne_t (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4015) :
    (rawWrite n a v).frozen = n.frozen := by
  rw [rawWrite]; dsimp [poll]; rw [Ppu_tick_frozen, writeCpu_frozen_ne _ a v ha, ppu3pre_frozen_t]; rfl

private theorem rawWrite_dmaPending_ne_t (n : Nes) (a : UInt16) (v : UInt8) (ha : a ≠ 0x4014) :
    (rawWrite n a v).dmaPending = n.dmaPending := by
  rw [rawWrite]; dsimp [poll]; rw [Ppu_tick_dmaPending, writeCpu_dmaPending_ne _ a v ha, ppu3pre_dmaPending_t]; rfl

private theorem mode_eq_t {a b : Mode} (h : (a == b) = true) : a = b := by
  cases b <;> cases a <;> first | rfl | contradiction

private theorem op_pair_eq_t {a b : Mn} {c d : Mode}
    (ha : (a == b) = true) (hc : (c == d) = true) : (a, c) = (b, d) := by
  have h1 : a = b := by cases b <;> cases a <;> first | rfl | contradiction
  exact Prod.ext h1 (mode_eq_t hc)

private def extraOpsT : List (UInt8 × Mn × Mode) :=
  [(0xCA, .DEX, .imp), (0xCE, .DEC, .abr), (0xBD, .LDA, .axr), (0xDE, .DEC, .axm),
   (0xAD, .LDA, .abr), (0x29, .AND, .imm), (0xC8, .INY, .imp), (0x09, .ORA, .imm),
   (0x49, .EOR, .imm), (0xD0, .BNE, .rel)]

private theorem extraOpsT_cert :
    (extraOpsT.all fun (opc, mn, md) =>
      opTable[opc.toNat]!.fst == mn && opTable[opc.toNat]!.snd == md) = true := by
  native_decide

private theorem extraOp_of_mem_t {opc : UInt8} {mn : Mn} {md : Mode}
    (hm : (opc, mn, md) ∈ extraOpsT) : opTable[opc.toNat]! = (mn, md) := by
  have h := List.all_eq_true.mp extraOpsT_cert (opc, mn, md) hm
  simp only [Bool.and_eq_true] at h
  rcases hp : opTable[opc.toNat]! with ⟨x, y⟩
  rw [hp] at h
  exact op_pair_eq_t h.1 h.2

private theorem mAbsIdx_run_t (fix : Bool) (s0 : Nes) (lo hi : UInt8) (s2 s3 : Nes)
    (hf2 : fetch.run s0 = (lo, s2)) (hf3 : fetch.run s2 = (hi, s3))
    (tr : UInt16) (htr : tr = lo.toUInt16 + s0.x.toUInt16)
    (ta0 : UInt16) (hta0 : ta0 = (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8))
    (s4 : Nes) (hs4 : ((rdM ta0).run s3).2 = s4) :
    ((mAbsIdx s0.x fix).run s0).2 =
      if tr &&& (0xFF00 : UInt16) != 0 then
        if fix then ((rdM (ta0 + 0x100)).run { s4 with ta := ta0 + 0x100 }).2
        else { s4 with ta := ta0 + 0x100 }
      else { s4 with ta := ta0 } := by
  subst htr hta0 hs4
  dsimp [mAbsIdx, setTa]; simp only [hf2, hf3]
  cases ((lo.toUInt16 + s0.x.toUInt16) &&& (0xFF00 : UInt16) != 0) <;> cases fix <;>
    simp [StateT.run_bind, bindId, pureId]

private theorem rdM_run_eq_t (s : Nes) (a : UInt16) :
    ((rdM a).run s).2 = { (busRead s a).1 with rm := (busRead s a).2 } := by
  rw [rdM, StateT.run_bind, bindId, rd, StateT.run_modifyGet, setRm, StateT.run_modify]
  rfl

private theorem step_dex_t (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000) (hpc1 : n.pc + 1 ≥ 0x8000)
    (hb : romByteAt n.pc = 0xCA) :
    let m := (cpuTick.run n).2
    m.pc = n.pc + 1 ∧ m.a = n.a ∧ m.x = n.x - 1 ∧ m.y = n.y ∧
    m.p = setNZ n.p (n.x - 1) ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_t n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  have hop : opTable[o1.toNat]! = (.DEX, .imp) := by rw [h1.1, hb]; exact extraOp_of_mem_t (by simp [extraOpsT])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw; cases hw)
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have hs1_eq : ((addr .imp).run s0).2 = { (busRead s0 s0.pc).1 with rm := (busRead s0 s0.pc).2 } :=
    rdM_run_eq_t s0 s0.pc
  rw [hs1_eq] at hstep
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hstep] at hprg' hq' ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hprg', ?_, ?_, hq'⟩
  · change (busRead s0 s0.pc).1.pc = _; rw [busRead_pc, h1.2.1]
  · change (busRead s0 s0.pc).1.a = _; rw [busRead_a]; have := fetch_run_a n; rw [hf1] at this; exact this
  · change (busRead s0 s0.pc).1.x - 1 = _; rw [busRead_x]; have := fetch_run_x n; rw [hf1] at this; rw [this]
  · change (busRead s0 s0.pc).1.y = _; rw [busRead_y]; have := fetch_run_y n; rw [hf1] at this; exact this
  · change setNZ (busRead s0 s0.pc).1.p ((busRead s0 s0.pc).1.x - 1) = _
    rw [busRead_p, busRead_x]; have p1 := fetch_run_p n; have x1 := fetch_run_x n; rw [hf1] at p1 x1; rw [p1, x1]
  · change (busRead s0 s0.pc).1.ram = _; rw [busRead_ram]; have := fetch_run_ram n; rw [hf1] at this; exact this
  · change (busRead s0 s0.pc).1.frozen = false
    rw [busRead_frozen_ne_t s0 h1.2.2.2.2 s0.pc (by rw [h1.2.1]; exact ModeStep.ne_4015_of_ge_8000 hpc1)]; exact h1.2.2.2.1
  · change (busRead s0 s0.pc).1.dmaPending = false; exact busRead_dmaPending_pres_t s0 h1.2.2.2.2 s0.pc

private theorem step_dec_abr_t (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hsz : n.ram.size = 2048) (hb : romByteAt n.pc = 0xCE) (hram : romWordAt (n.pc + 1) < 0x2000) :
    let m := (cpuTick.run n).2
    let idx := (romWordAt (n.pc + 1) &&& 0x7FF).toNat
    let nv := n.ram.get! idx - 1
    m.pc = n.pc + 3 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y ∧
    m.p = setNZ n.p nv ∧ m.ram = n.ram.set! idx nv ∧ LocalClean m := by
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_t n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  obtain ⟨lo, s2, hf2⟩ : ∃ l s, fetch.run s0 = (l, s) := ⟨_, _, rfl⟩
  have h2 := fetch_clean_t s0 h1.2.2.1 (by rw [h1.2.1]; exact hpc1) h1.2.2.2.1 h1.2.2.2.2; rw [hf2] at h2; dsimp only at h2
  obtain ⟨hi, s3, hf3⟩ : ∃ h s, fetch.run s2 = (h, s) := ⟨_, _, rfl⟩
  have h3 := fetch_clean_t s2 h2.2.2.1
    (by rw [h2.2.1, h1.2.1, show n.pc + 1 + 1 = n.pc + 2 by rw [UInt16.add_assoc]; rfl]; exact hpc2)
    h2.2.2.2.1 h2.2.2.2.2; rw [hf3] at h3; dsimp only at h3
  have hw : (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) = romWordAt (n.pc + 1) := by
    have := postFetch_addr_abw_ta n hc.1 hpc0 (by simpa [modeLength] using hlt)
    rw [hf1] at this
    change ((do let l ← fetch; let h ← fetch; setTa (l.toUInt16 ||| (h.toUInt16 <<< 8))).run s0).2.ta = _ at this
    rw [StateT.run_bind, bindId, hf2] at this; dsimp only at this
    rw [StateT.run_bind, bindId, hf3] at this; dsimp only at this; exact this
  let a := romWordAt (n.pc + 1)
  have hs1_eq : ((addr .abr).run s0).2 =
      { (busRead { s3 with ta := a } a).1 with rm := (busRead { s3 with ta := a } a).2 } := by
    change ((do let l ← fetch; let h ← fetch; setTa (l.toUInt16 ||| (h.toUInt16 <<< 8)); let t ← getTa; rdM t).run s0).2 = _
    rw [StateT.run_bind, bindId, hf2]; dsimp only
    rw [StateT.run_bind, bindId, hf3]; dsimp only; rw [hw]
    exact rdM_run_eq_t { s3 with ta := a } a
  have hop : opTable[o1.toNat]! = (.DEC, .abr) := by rw [h1.1, hb]; exact extraOp_of_mem_t (by simp [extraOpsT])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by
    rw [hf1]; dsimp only; rw [hop]; intro _
    exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
      by rw [hs1_eq]; dsimp only; rw [busRead_ta]; exact ModeStep.isPpuCtrl_of_lt_2000 hram⟩)))
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  obtain ⟨s1, hs1⟩ : ∃ x, ((addr .abr).run s0).2 = x := ⟨_, rfl⟩
  have hram3 : s3.ram = n.ram := by
    have r3 := fetch_run_ram s2; rw [hf3] at r3; have r2 := fetch_run_ram s0; rw [hf2] at r2
    have r1 := fetch_run_ram n; rw [hf1] at r1; exact r3.trans (r2.trans r1)
  have ha3 : s3.a = n.a := by
    have r3 := fetch_run_a s2; rw [hf3] at r3; have r2 := fetch_run_a s0; rw [hf2] at r2
    have r1 := fetch_run_a n; rw [hf1] at r1; exact r3.trans (r2.trans r1)
  have hx3 : s3.x = n.x := by
    have r3 := fetch_run_x s2; rw [hf3] at r3; have r2 := fetch_run_x s0; rw [hf2] at r2
    have r1 := fetch_run_x n; rw [hf1] at r1; exact r3.trans (r2.trans r1)
  have hy3 : s3.y = n.y := by
    have r3 := fetch_run_y s2; rw [hf3] at r3; have r2 := fetch_run_y s0; rw [hf2] at r2
    have r1 := fetch_run_y n; rw [hf1] at r1; exact r3.trans (r2.trans r1)
  have hp3 : s3.p = n.p := by
    have r3 := fetch_run_p s2; rw [hf3] at r3; have r2 := fetch_run_p s0; rw [hf2] at r2
    have r1 := fetch_run_p n; rw [hf1] at r1; exact r3.trans (r2.trans r1)
  have hs1_ta : s1.ta = a := by rw [← hs1, hs1_eq]; dsimp only; exact busRead_ta _ _
  have hs1_ram : s1.ram = n.ram := by rw [← hs1, hs1_eq]; dsimp only; rw [busRead_ram, hram3]
  have hs1_rm : s1.rm = n.ram.get! (a &&& 0x7FF).toNat := by
    rw [← hs1, hs1_eq]; dsimp only; rw [busRead_ram_val _ _ hram, hram3]
  have hs1_pc : s1.pc = n.pc + 3 := by
    rw [← hs1, hs1_eq]; dsimp only; rw [busRead_pc, h3.2.1, h2.2.1, h1.2.1, UInt16.add_assoc, UInt16.add_assoc]; rfl
  have hs1_a : s1.a = n.a := by rw [← hs1, hs1_eq]; dsimp only; rw [busRead_a, ha3]
  have hs1_x : s1.x = n.x := by rw [← hs1, hs1_eq]; dsimp only; rw [busRead_x, hx3]
  have hs1_y : s1.y = n.y := by rw [← hs1, hs1_eq]; dsimp only; rw [busRead_y, hy3]
  have hs1_p : s1.p = n.p := by rw [← hs1, hs1_eq]; dsimp only; rw [busRead_p, hp3]
  have hs1_fz : s1.frozen = false := by
    rw [← hs1, hs1_eq]; dsimp only
    exact (busRead_frozen_ne_t { s3 with ta := a } h3.2.2.2.2 a (ModeStep.ne_4015_of_lt_2000 hram)).trans h3.2.2.2.1
  have hs1_dp : s1.dmaPending = false := by
    rw [← hs1, hs1_eq]; dsimp only
    exact busRead_dmaPending_pres_t { s3 with ta := a } h3.2.2.2.2 a
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hs1] at hstep; rw [hstep] at hprg' hq' ⊢
  let w1 := rawWrite s1 s1.ta s1.rm
  let w2 := { w1 with p := setNZ w1.p (s1.rm - 1), rm := s1.rm - 1 }
  have hrmw_eq : ((exec .DEC).run s1).2 = rawWrite w2 s1.ta (s1.rm - 1) := by
    dsimp [exec, rmw, wr, modP, getTa, flag, setRm]
  have hrmw_ram := Bounds.rmw_ram_eq (fun v _ => (v - 1, none)) s1 (by rw [hs1_ram, hsz])
  have hw1_p : w1.p = n.p := by dsimp [w1]; rw [rawWrite_p, hs1_p]
  refine ⟨by rw [hrmw_eq, rawWrite_pc]; dsimp [w2, w1]; rw [rawWrite_pc, hs1_pc],
          by rw [hrmw_eq, rawWrite_a]; dsimp [w2, w1]; rw [rawWrite_a, hs1_a],
          by rw [hrmw_eq, rawWrite_x]; dsimp [w2, w1]; rw [rawWrite_x, hs1_x],
          by rw [hrmw_eq, rawWrite_y]; dsimp [w2, w1]; rw [rawWrite_y, hs1_y],
          by rw [hrmw_eq, rawWrite_p]; dsimp [w2]; rw [hw1_p, hs1_rm],
          by change ((rmw (fun v _ => (v - 1, none))).run s1).2.ram = _
             rw [hrmw_ram, hs1_ta, ite_eq_left hram]; dsimp only; rw [hs1_ram, hs1_rm],
          hprg',
          by rw [hrmw_eq, rawWrite_frozen_ne_t _ _ _ (by rw [hs1_ta]; exact ModeStep.ne_4015_of_lt_2000 hram)]
             dsimp [w2, w1]; rw [rawWrite_frozen_ne_t _ _ _ (by rw [hs1_ta]; exact ModeStep.ne_4015_of_lt_2000 hram), hs1_fz],
          by rw [hrmw_eq, rawWrite_dmaPending_ne_t _ _ _ (by rw [hs1_ta]; exact ModeStep.ne_4014_of_lt_2000 hram)]
             dsimp [w2, w1]; rw [rawWrite_dmaPending_ne_t _ _ _ (by rw [hs1_ta]; exact ModeStep.ne_4014_of_lt_2000 hram), hs1_dp],
          hq'⟩

private theorem step_lda_axr_ram_t (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hb : romByteAt n.pc = 0xBD) (hram : romWordAt (n.pc + 1) + n.x.toUInt16 < 0x2000)
    (hnw : (romWordAt (n.pc + 1)).toNat + 0x100 < 0x2000) :
    let m := (cpuTick.run n).2
    let idx := ((romWordAt (n.pc + 1) + n.x.toUInt16) &&& 0x7FF).toNat
    m.pc = n.pc + 3 ∧ m.a = n.ram.get! idx ∧ m.x = n.x ∧ m.y = n.y ∧
    m.p = setNZ n.p (n.ram.get! idx) ∧ m.ram = n.ram ∧ LocalClean m := by
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_t n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  obtain ⟨lo, s2, hf2⟩ : ∃ l s, fetch.run s0 = (l, s) := ⟨_, _, rfl⟩
  have h2 := fetch_clean_t s0 h1.2.2.1 (by rw [h1.2.1]; exact hpc1) h1.2.2.2.1 h1.2.2.2.2; rw [hf2] at h2; dsimp only at h2
  obtain ⟨hi, s3, hf3⟩ : ∃ h s, fetch.run s2 = (h, s) := ⟨_, _, rfl⟩
  have h3 := fetch_clean_t s2 h2.2.2.1
    (by rw [h2.2.1, h1.2.1, show n.pc + 1 + 1 = n.pc + 2 by rw [UInt16.add_assoc]; rfl]; exact hpc2)
    h2.2.2.2.1 h2.2.2.2.2; rw [hf3] at h3; dsimp only at h3
  have hw : (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) = romWordAt (n.pc + 1) := by
    have := postFetch_addr_abw_ta n hc.1 hpc0 (by simpa [modeLength] using hlt)
    rw [hf1] at this
    change ((do let l ← fetch; let h ← fetch; setTa (l.toUInt16 ||| (h.toUInt16 <<< 8))).run s0).2.ta = _ at this
    rw [StateT.run_bind, bindId, hf2] at this; dsimp only at this
    rw [StateT.run_bind, bindId, hf3] at this; dsimp only at this; exact this
  have hop : opTable[o1.toNat]! = (.LDA, .axr) := by rw [h1.1, hb]; exact extraOp_of_mem_t (by simp [extraOpsT])
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw'; cases hw')
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  obtain ⟨s1, hs1⟩ : ∃ x, ((addr .axr).run s0).2 = x := ⟨_, rfl⟩
  have hx0 : s0.x = n.x := by have := fetch_run_x n; rw [hf1] at this; exact this
  have hx3 : s3.x = n.x := by have r3 := fetch_run_x s2; rw [hf3] at r3; have r2 := fetch_run_x s0; rw [hf2] at r2; exact r3.trans (r2.trans hx0)
  have ha3 : s3.a = n.a := by have r3 := fetch_run_a s2; rw [hf3] at r3; have r2 := fetch_run_a s0; rw [hf2] at r2; have r1 := fetch_run_a n; rw [hf1] at r1; exact r3.trans (r2.trans r1)
  have hy3 : s3.y = n.y := by have r3 := fetch_run_y s2; rw [hf3] at r3; have r2 := fetch_run_y s0; rw [hf2] at r2; have r1 := fetch_run_y n; rw [hf1] at r1; exact r3.trans (r2.trans r1)
  have hp3 : s3.p = n.p := by have r3 := fetch_run_p s2; rw [hf3] at r3; have r2 := fetch_run_p s0; rw [hf2] at r2; have r1 := fetch_run_p n; rw [hf1] at r1; exact r3.trans (r2.trans r1)
  have hr3 : s3.ram = n.ram := by have r3 := fetch_run_ram s2; rw [hf3] at r3; have r2 := fetch_run_ram s0; rw [hf2] at r2; have r1 := fetch_run_ram n; rw [hf1] at r1; exact r3.trans (r2.trans r1)
  have hs3_pc : s3.pc = n.pc + 3 := by rw [h3.2.1, h2.2.1, h1.2.1, UInt16.add_assoc, UInt16.add_assoc]; rfl
  let tr : UInt16 := lo.toUInt16 + n.x.toUInt16
  let ta0 : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
  have hta0_lt : ta0 < 0x2000 := by
    have hlo_eq : (tr &&& (0xFF : UInt16)) = (lo + n.x).toUInt16 := by
      apply UInt16.toNat.inj; rw [UInt16.toNat_and, UInt8.toNat_toUInt16, UInt8.toNat_add, UInt16.toNat_add, UInt8.toNat_toUInt16]
      change ((lo.toNat + n.x.toNat) % 65536) &&& (2 ^ 8 - 1) = (lo.toNat + n.x.toNat) % 256
      rw [Nat.and_two_pow_sub_one_eq_mod _ 8]; have := lo.toNat_lt; have := n.x.toNat_lt; omega
    have hw_n : (romWordAt (n.pc + 1)).toNat = lo.toNat + hi.toNat * 256 := by rw [← hw]; exact ModeStep.u16_lo_hi_toNat _ _
    exact UInt16.lt_iff_toNat_lt.mpr (by
      rw [show ta0.toNat = (lo + n.x).toNat + hi.toNat * 256 by dsimp [ta0]; rw [hlo_eq]; exact ModeStep.u16_lo_hi_toNat _ _]
      have := (lo + n.x).toNat_lt; change _ < 0x2000; omega)
  have hta_eq : s1.ta = romWordAt (n.pc + 1) + n.x.toUInt16 := by
    rw [← hs1, show s0 = (fetch.run n).2 by rw [hf1]]
    exact postFetch_addr_absX_ta n .axr (Or.inr (Or.inl rfl)) hc.1 hpc0 (by simpa [modeLength] using hlt)
  have hmid : ∀ (x : Nes) (a : UInt16),
      x.prg = smbPrg → x.frozen = false → x.dmaPending = false → a < 0x2000 →
      let z := ((rdM a).run x).2
      z.pc = x.pc ∧ z.a = x.a ∧ z.x = x.x ∧ z.y = x.y ∧ z.p = x.p ∧ z.ram = x.ram ∧
      z.prg = smbPrg ∧ z.frozen = false ∧ z.dmaPending = false ∧ z.rm = x.ram.get! (a &&& 0x7FF).toNat :=
    fun x a hxp hxf hxd ha =>
    ⟨busRead_pc x a, busRead_a x a, busRead_x x a, busRead_y x a, busRead_p x a, busRead_ram x a,
     by change (busRead x a).1.prg = _; rw [busRead_prg, hxp],
     by change (busRead x a).1.frozen = false; rw [busRead_frozen_ne_t x hxd a (ModeStep.ne_4015_of_lt_2000 ha)]; exact hxf,
     busRead_dmaPending_pres_t x hxd a,
     by change (busRead x a).2 = _; exact busRead_ram_val x a ha⟩
  have hm_run : s1 = if tr &&& 0xFF00 != 0 then
      ((rdM (ta0 + 0x100)).run { ((rdM ta0).run s3).2 with ta := ta0 + 0x100 }).2
    else { ((rdM ta0).run s3).2 with ta := ta0 } := by
    rw [← hs1]; change ((mAbsIdx s0.x true).run s0).2 = _
    have h := mAbsIdx_run_t true s0 lo hi s2 s3 hf2 hf3 tr (by rw [hx0]) ta0 rfl ((rdM ta0).run s3).2 rfl
    simpa using h
  have hs1_p : s1.pc = n.pc + 3 ∧ s1.a = n.a ∧ s1.x = n.x ∧ s1.y = n.y ∧ s1.p = n.p ∧
      s1.ram = n.ram ∧ s1.prg = smbPrg ∧ s1.frozen = false ∧ s1.dmaPending = false ∧
      s1.rm = n.ram.get! ((romWordAt (n.pc + 1) + n.x.toUInt16) &&& 0x7FF).toNat := by
    obtain ⟨s4, hs4⟩ : ∃ x, ((rdM ta0).run s3).2 = x := ⟨_, rfl⟩
    have h4 := hmid s3 ta0 h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2 hta0_lt; rw [hs4] at h4
    cases hc_b : (tr &&& 0xFF00 != 0)
    · rw [hc_b] at hm_run; simp only [Bool.false_eq_true, ↓reduceIte] at hm_run; rw [hs4] at hm_run
      have ht_eq : ta0 = romWordAt (n.pc + 1) + n.x.toUInt16 := by rw [hm_run] at hta_eq; exact hta_eq
      rw [hm_run]
      exact ⟨h4.1.trans hs3_pc, h4.2.1.trans ha3, h4.2.2.1.trans hx3, h4.2.2.2.1.trans hy3,
        h4.2.2.2.2.1.trans hp3, h4.2.2.2.2.2.1.trans hr3, h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1,
        h4.2.2.2.2.2.2.2.2.1, by rw [h4.2.2.2.2.2.2.2.2.2, hr3, ht_eq]⟩
    · rw [hc_b] at hm_run; simp only [↓reduceIte] at hm_run; rw [hs4] at hm_run
      have ht_eq : ta0 + 0x100 = romWordAt (n.pc + 1) + n.x.toUInt16 := by
        have ht' : s1.ta = ta0 + 0x100 := by rw [hm_run]; dsimp [rdM, setRm]; exact busRead_ta _ _
        exact ht'.symm.trans hta_eq
      have h5 := hmid { s4 with ta := ta0 + 0x100 } (ta0 + 0x100) h4.2.2.2.2.2.2.1 h4.2.2.2.2.2.2.2.1
        h4.2.2.2.2.2.2.2.2.1 (by rw [ht_eq]; exact hram)
      rw [hm_run]
      exact ⟨h5.1.trans (h4.1.trans hs3_pc), h5.2.1.trans (h4.2.1.trans ha3),
        h5.2.2.1.trans (h4.2.2.1.trans hx3), h5.2.2.2.1.trans (h4.2.2.2.1.trans hy3),
        h5.2.2.2.2.1.trans (h4.2.2.2.2.1.trans hp3), h5.2.2.2.2.2.1.trans (h4.2.2.2.2.2.1.trans hr3),
        h5.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.1,
        by rw [h5.2.2.2.2.2.2.2.2.2, h4.2.2.2.2.2.1, hr3, ht_eq]⟩
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hs1] at hstep; rw [hstep] at hprg' hq' ⊢
  exact ⟨hs1_p.1, hs1_p.2.2.2.2.2.2.2.2.2, hs1_p.2.2.1, hs1_p.2.2.2.1,
    by change setNZ s1.p s1.rm = _; rw [hs1_p.2.2.2.2.1, hs1_p.2.2.2.2.2.2.2.2.2],
    hs1_p.2.2.2.2.2.1, hprg', hs1_p.2.2.2.2.2.2.2.1, hs1_p.2.2.2.2.2.2.2.2.1, hq'⟩

private theorem step_dec_axm_t (n : Nes) (hc : LocalClean n) (hpc0 : n.pc ≥ 0x8000)
    (hpc1 : n.pc + 1 ≥ 0x8000) (hpc2 : n.pc + 2 ≥ 0x8000) (hlt : n.pc.toNat + 3 < 65536)
    (hsz : n.ram.size = 2048) (hb : romByteAt n.pc = 0xDE)
    (hram : romWordAt (n.pc + 1) + n.x.toUInt16 < 0x2000)
    (hnw : (romWordAt (n.pc + 1)).toNat + 0x100 < 0x2000) :
    let m := (cpuTick.run n).2
    let idx := ((romWordAt (n.pc + 1) + n.x.toUInt16) &&& 0x7FF).toNat
    let nv := n.ram.get! idx - 1
    m.pc = n.pc + 3 ∧ m.a = n.a ∧ m.x = n.x ∧ m.y = n.y ∧
    m.p = setNZ n.p nv ∧ m.ram = n.ram.set! idx nv ∧ LocalClean m := by
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  have h1 := fetch_clean_t n hc.1 hpc0 hc.2.1 hc.2.2.1; rw [hf1] at h1; dsimp only at h1
  obtain ⟨lo, s2, hf2⟩ : ∃ l s, fetch.run s0 = (l, s) := ⟨_, _, rfl⟩
  have h2 := fetch_clean_t s0 h1.2.2.1 (by rw [h1.2.1]; exact hpc1) h1.2.2.2.1 h1.2.2.2.2; rw [hf2] at h2; dsimp only at h2
  obtain ⟨hi, s3, hf3⟩ : ∃ h s, fetch.run s2 = (h, s) := ⟨_, _, rfl⟩
  have h3 := fetch_clean_t s2 h2.2.2.1
    (by rw [h2.2.1, h1.2.1, show n.pc + 1 + 1 = n.pc + 2 by rw [UInt16.add_assoc]; rfl]; exact hpc2)
    h2.2.2.2.1 h2.2.2.2.2; rw [hf3] at h3; dsimp only at h3
  have hw : (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) = romWordAt (n.pc + 1) := by
    have := postFetch_addr_abw_ta n hc.1 hpc0 (by simpa [modeLength] using hlt)
    rw [hf1] at this
    change ((do let l ← fetch; let h ← fetch; setTa (l.toUInt16 ||| (h.toUInt16 <<< 8))).run s0).2.ta = _ at this
    rw [StateT.run_bind, bindId, hf2] at this; dsimp only at this
    rw [StateT.run_bind, bindId, hf3] at this; dsimp only at this; exact this
  have hop : opTable[o1.toNat]! = (.DEC, .axm) := by rw [h1.1, hb]; exact extraOp_of_mem_t (by simp [extraOpsT])
  obtain ⟨s1, hs1⟩ : ∃ x, ((addr .axm).run s0).2 = x := ⟨_, rfl⟩
  have hx0 : s0.x = n.x := by have := fetch_run_x n; rw [hf1] at this; exact this
  have hta_eq : s1.ta = romWordAt (n.pc + 1) + n.x.toUInt16 := by
    rw [← hs1, show s0 = (fetch.run n).2 by rw [hf1]]
    exact postFetch_addr_absX_ta n .axm (Or.inr (Or.inr rfl)) hc.1 hpc0 (by simpa [modeLength] using hlt)
  obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by
    rw [hf1]; dsimp only; rw [hop]; intro _
    exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
      by rw [hs1, hta_eq]; exact ModeStep.isPpuCtrl_of_lt_2000 hram⟩)))
  have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
  have ha3 : s3.a = n.a := by have r3 := fetch_run_a s2; rw [hf3] at r3; have r2 := fetch_run_a s0; rw [hf2] at r2; have r1 := fetch_run_a n; rw [hf1] at r1; exact r3.trans (r2.trans r1)
  have hx3 : s3.x = n.x := by have r3 := fetch_run_x s2; rw [hf3] at r3; have r2 := fetch_run_x s0; rw [hf2] at r2; exact r3.trans (r2.trans hx0)
  have hy3 : s3.y = n.y := by have r3 := fetch_run_y s2; rw [hf3] at r3; have r2 := fetch_run_y s0; rw [hf2] at r2; have r1 := fetch_run_y n; rw [hf1] at r1; exact r3.trans (r2.trans r1)
  have hp3 : s3.p = n.p := by have r3 := fetch_run_p s2; rw [hf3] at r3; have r2 := fetch_run_p s0; rw [hf2] at r2; have r1 := fetch_run_p n; rw [hf1] at r1; exact r3.trans (r2.trans r1)
  have hr3 : s3.ram = n.ram := by have r3 := fetch_run_ram s2; rw [hf3] at r3; have r2 := fetch_run_ram s0; rw [hf2] at r2; have r1 := fetch_run_ram n; rw [hf1] at r1; exact r3.trans (r2.trans r1)
  have hs3_pc : s3.pc = n.pc + 3 := by rw [h3.2.1, h2.2.1, h1.2.1, UInt16.add_assoc, UInt16.add_assoc]; rfl
  let tr : UInt16 := lo.toUInt16 + n.x.toUInt16
  let ta0 : UInt16 := (tr &&& (0xFF : UInt16)) ||| (hi.toUInt16 <<< 8)
  have hta0_lt : ta0 < 0x2000 := by
    have hlo_eq : (tr &&& (0xFF : UInt16)) = (lo + n.x).toUInt16 := by
      apply UInt16.toNat.inj; rw [UInt16.toNat_and, UInt8.toNat_toUInt16, UInt8.toNat_add, UInt16.toNat_add, UInt8.toNat_toUInt16]
      change ((lo.toNat + n.x.toNat) % 65536) &&& (2 ^ 8 - 1) = (lo.toNat + n.x.toNat) % 256
      rw [Nat.and_two_pow_sub_one_eq_mod _ 8]; have := lo.toNat_lt; have := n.x.toNat_lt; omega
    have hw_n : (romWordAt (n.pc + 1)).toNat = lo.toNat + hi.toNat * 256 := by rw [← hw]; exact ModeStep.u16_lo_hi_toNat _ _
    exact UInt16.lt_iff_toNat_lt.mpr (by rw [show ta0.toNat = (lo + n.x).toNat + hi.toNat * 256 by dsimp [ta0]; rw [hlo_eq]; exact ModeStep.u16_lo_hi_toNat _ _]; have := (lo + n.x).toNat_lt; change _ < 0x2000; omega)
  have h1_mid : ((rdM ta0).run s3).2.frozen = false ∧ ((rdM ta0).run s3).2.dmaPending = false ∧
      ((rdM ta0).run s3).2.ram = n.ram ∧ ((rdM ta0).run s3).2.pc = n.pc + 3 ∧
      ((rdM ta0).run s3).2.a = n.a ∧ ((rdM ta0).run s3).2.x = n.x ∧
      ((rdM ta0).run s3).2.y = n.y ∧ ((rdM ta0).run s3).2.p = n.p :=
    ⟨by change (busRead s3 ta0).1.frozen = false; rw [busRead_frozen_ne_t s3 h3.2.2.2.2 ta0 (ModeStep.ne_4015_of_lt_2000 hta0_lt)]; exact h3.2.2.2.1,
     busRead_dmaPending_pres_t s3 h3.2.2.2.2 ta0,
     by rw [show ((rdM ta0).run s3).2.ram = s3.ram from busRead_ram s3 ta0, hr3],
     by rw [show ((rdM ta0).run s3).2.pc = s3.pc from busRead_pc s3 ta0, hs3_pc],
     by rw [show ((rdM ta0).run s3).2.a = s3.a from busRead_a s3 ta0, ha3],
     by rw [show ((rdM ta0).run s3).2.x = s3.x from busRead_x s3 ta0, hx3],
     by rw [show ((rdM ta0).run s3).2.y = s3.y from busRead_y s3 ta0, hy3],
     by rw [show ((rdM ta0).run s3).2.p = s3.p from busRead_p s3 ta0, hp3]⟩
  have hs1_p : s1.pc = n.pc + 3 ∧ s1.a = n.a ∧ s1.x = n.x ∧ s1.y = n.y ∧ s1.p = n.p ∧
      s1.ram = n.ram ∧ s1.frozen = false ∧ s1.dmaPending = false ∧
      s1.rm = n.ram.get! ((romWordAt (n.pc + 1) + n.x.toUInt16) &&& 0x7FF).toNat := by
    obtain ⟨sm, hsm⟩ : ∃ x, ((mAbsIdx s0.x false).run s0).2 = x := ⟨_, rfl⟩
    have hbind : addr .axm = (do let s ← get; mAbsIdx s.x false; let t ← getTa; rdM t) := rfl
    have hms := mAbsIdx_run_t false s0 lo hi s2 s3 hf2 hf3 tr (by rw [hx0]) ta0 rfl ((rdM ta0).run s3).2 rfl
    rw [hsm] at hms
    have hmf_eq : sm = { ((rdM ta0).run s3).2 with ta := sm.ta } := by
      rw [hms]; cases (tr &&& (0xFF00 : UInt16) != 0) <;> rfl
    have hs1_rd : s1 = ((rdM sm.ta).run sm).2 := by
      rw [← hs1, hbind, StateT.run_bind, StateT.run_get, bindId, pureId, StateT.run_bind, bindId, hsm]; rfl
    have hta_m : sm.ta = romWordAt (n.pc + 1) + n.x.toUInt16 := by
      have hta_rd : s1.ta = sm.ta := by
        rw [hs1_rd, rdM_run_eq_t]; exact busRead_ta _ _
      exact hta_rd.symm.trans hta_eq
    have hs1_f : s1 = { (busRead { ((rdM ta0).run s3).2 with ta := romWordAt (n.pc + 1) + n.x.toUInt16 }
        (romWordAt (n.pc + 1) + n.x.toUInt16)).1 with
      rm := (busRead { ((rdM ta0).run s3).2 with ta := romWordAt (n.pc + 1) + n.x.toUInt16 }
        (romWordAt (n.pc + 1) + n.x.toUInt16)).2 } := by
      rw [hs1_rd, hmf_eq, hta_m, rdM_run_eq_t]
    rw [hs1_f]; dsimp only
    exact ⟨by rw [busRead_pc, h1_mid.2.2.2.1],
      by rw [busRead_a, h1_mid.2.2.2.2.1],
      by rw [busRead_x, h1_mid.2.2.2.2.2.1],
      by rw [busRead_y, h1_mid.2.2.2.2.2.2.1],
      by rw [busRead_p, h1_mid.2.2.2.2.2.2.2],
      by rw [busRead_ram, h1_mid.2.2.1],
      (busRead_frozen_ne_t { ((rdM ta0).run s3).2 with ta := romWordAt (n.pc + 1) + n.x.toUInt16 }
        h1_mid.2.1 (romWordAt (n.pc + 1) + n.x.toUInt16) (ModeStep.ne_4015_of_lt_2000 hram)).trans h1_mid.1,
      busRead_dmaPending_pres_t { ((rdM ta0).run s3).2 with ta := romWordAt (n.pc + 1) + n.x.toUInt16 }
        h1_mid.2.1 (romWordAt (n.pc + 1) + n.x.toUInt16),
      by rw [busRead_ram_val _ _ hram, h1_mid.2.2.1]⟩
  have hprg' : (cpuTick.run n).2.prg = smbPrg := by rw [cpuTick_prg, hc.1]
  rw [hs1] at hstep; rw [hstep] at hprg' hq' ⊢
  let w1 := rawWrite s1 s1.ta s1.rm
  let w2 := { w1 with p := setNZ w1.p (s1.rm - 1), rm := s1.rm - 1 }
  have hrmw_eq : ((exec .DEC).run s1).2 = rawWrite w2 s1.ta (s1.rm - 1) := by
    dsimp [exec, rmw, wr, modP, getTa, flag, setRm]
  have hrmw_ram := Bounds.rmw_ram_eq (fun v _ => (v - 1, none)) s1 (by rw [hs1_p.2.2.2.2.2.1, hsz])
  have hw1_p : w1.p = n.p := by dsimp [w1]; rw [rawWrite_p, hs1_p.2.2.2.2.1]
  refine ⟨by rw [hrmw_eq, rawWrite_pc]; dsimp [w2, w1]; rw [rawWrite_pc, hs1_p.1],
          by rw [hrmw_eq, rawWrite_a]; dsimp [w2, w1]; rw [rawWrite_a, hs1_p.2.1],
          by rw [hrmw_eq, rawWrite_x]; dsimp [w2, w1]; rw [rawWrite_x, hs1_p.2.2.1],
          by rw [hrmw_eq, rawWrite_y]; dsimp [w2, w1]; rw [rawWrite_y, hs1_p.2.2.2.1],
          by rw [hrmw_eq, rawWrite_p]; dsimp [w2]; rw [hw1_p, hs1_p.2.2.2.2.2.2.2.2],
          by change ((rmw (fun v _ => (v - 1, none))).run s1).2.ram = _
             rw [hrmw_ram, hta_eq, ite_eq_left hram]; dsimp only
             rw [hs1_p.2.2.2.2.2.1, hs1_p.2.2.2.2.2.2.2.2],
          hprg',
          by rw [hrmw_eq, rawWrite_frozen_ne_t _ _ _ (by rw [hta_eq]; exact ModeStep.ne_4015_of_lt_2000 hram)]
             dsimp [w2, w1]; rw [rawWrite_frozen_ne_t _ _ _ (by rw [hta_eq]; exact ModeStep.ne_4015_of_lt_2000 hram), hs1_p.2.2.2.2.2.2.1],
          by rw [hrmw_eq, rawWrite_dmaPending_ne_t _ _ _ (by rw [hta_eq]; exact ModeStep.ne_4014_of_lt_2000 hram)]
             dsimp [w2, w1]; rw [rawWrite_dmaPending_ne_t _ _ _ (by rw [hta_eq]; exact ModeStep.ne_4014_of_lt_2000 hram), hs1_p.2.2.2.2.2.2.2.1],
          hq'⟩

private theorem setNZ_Z_iff_zero (p v : UInt8) : (setNZ p v &&& Flag.Z != 0) = (v == 0) := by
  have hc : ((List.range 256).all fun i => (List.range 256).all fun j =>
    ((setNZ i.toUInt8 j.toUInt8 &&& Flag.Z != 0) == (j.toUInt8 == 0))) = true := by native_decide
  have h1 := List.all_eq_true.mp hc p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  have h2 := List.all_eq_true.mp h1 v.toNat (List.mem_range.mpr v.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8, ModeStep.toNat_toUInt8] at h2; exact beq_iff_eq.mp h2

private theorem setNZ_N_iff_ge128 (p v : UInt8) : (setNZ p v &&& Flag.N != 0) = decide (0x80 ≤ v.toNat) := by
  have hc : ((List.range 256).all fun i => (List.range 256).all fun j =>
    ((setNZ i.toUInt8 j.toUInt8 &&& Flag.N != 0) == decide (0x80 ≤ j.toUInt8.toNat))) = true := by native_decide
  have h1 := List.all_eq_true.mp hc p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  have h2 := List.all_eq_true.mp h1 v.toNat (List.mem_range.mpr v.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8, ModeStep.toNat_toUInt8] at h2; exact beq_iff_eq.mp h2

/-! ## Section 2: `DecTimers` (`$8100..$8119`) — Exact 21-Frame Interval Timer Refinement -/

private theorem romSlice_decTimers_cert :
    ModeStep.romSliceEq 0x8100
      [0xA2, 0x14, 0xCE, 0x7F, 0x07, 0x10, 0x07, 0xA9, 0x14, 0x8D, 0x7F, 0x07, 0xA2, 0x23,
       0xBD, 0x80, 0x07, 0xF0, 0x03, 0xDE, 0x80, 0x07, 0xCA, 0x10, 0xF5] &&
    (romWordAt 0x8103 == 0x077F) && (romWordAt 0x810A == 0x077F) &&
    (romWordAt 0x810F == 0x0780) && (romWordAt 0x8114 == 0x0780) := by
  native_decide

/-- Pure functional specification of one `DecTimersLoop` timer decrement step at offset `i`
(`$0780 + i`). -/
def decTimerAt (ram : ByteArray) (i : Nat) : ByteArray :=
  let v := ram.get! (0x780 + i)
  if v = 0 then ram else ram.set! (0x780 + i) (v - 1)

/-- Pure functional specification of `DecTimersLoop` from `X = i` down to `0`. -/
def decTimerLoop : Nat → ByteArray → ByteArray
  | 0, ram => decTimerAt ram 0
  | i + 1, ram => decTimerLoop i (decTimerAt ram (i + 1))

theorem decTimerLoop_size (i : Nat) (ram : ByteArray) (hsz : ram.size = 2048) :
    (decTimerLoop i ram).size = 2048 := by
  induction i generalizing ram with
  | zero => dsimp [decTimerLoop, decTimerAt]; split <;> simp [hsz]
  | succ m ih =>
    apply ih; dsimp [decTimerAt]; split <;> simp [hsz]

theorem decTimerLoop_get!_outside (i : Nat) (hi : i ≤ 0x23) (ram : ByteArray) (hsz : ram.size = 2048)
    (a : Nat) (ha : a < 2048) (hout : a < 0x780 ∨ 0x780 + i < a) :
    (decTimerLoop i ram).get! a = ram.get! a := by
  induction i generalizing ram with
  | zero =>
    dsimp [decTimerLoop, decTimerAt]; split
    · rfl
    · exact ModeStep.ram_get!_set!_ne ram hsz 0x780 a _ ha (by omega)
  | succ m ih =>
    dsimp [decTimerLoop]
    have hstep_eq : (decTimerAt ram (m + 1)).get! a = ram.get! a := by
      dsimp [decTimerAt]; split
      · rfl
      · exact ModeStep.ram_get!_set!_ne ram hsz (0x780 + (m + 1)) a _ ha (by omega)
    have hsz' : (decTimerAt ram (m + 1)).size = 2048 := by dsimp [decTimerAt]; split <;> simp [hsz]
    rw [ih (by omega) _ hsz' (by omega), hstep_eq]

theorem decTimerLoop_get!_inside (i : Nat) (hi : i ≤ 0x23) (ram : ByteArray) (hsz : ram.size = 2048)
    (j : Nat) (hj : j ≤ i) :
    (decTimerLoop i ram).get! (0x780 + j) =
      if ram.get! (0x780 + j) = 0 then 0 else ram.get! (0x780 + j) - 1 := by
  induction i generalizing ram with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; dsimp [decTimerLoop, decTimerAt]
    split
    · next hz => simp [hz]
    · next hnz => rw [ModeStep.ram_get!_set!_eq ram hsz 0x780 _ (by omega)]
  | succ m ih =>
    dsimp [decTimerLoop]
    have hsz' : (decTimerAt ram (m + 1)).size = 2048 := by dsimp [decTimerAt]; split <;> simp [hsz]
    by_cases heq : j = m + 1
    · subst heq
      rw [decTimerLoop_get!_outside m (by omega) _ hsz' (0x780 + (m + 1)) (by omega) (Or.inr (by omega))]
      dsimp [decTimerAt]; split
      · next hz => simp [hz]
      · next hnz => rw [ModeStep.ram_get!_set!_eq ram hsz (0x780 + (m + 1)) _ (by omega)]
    · rw [ih (by omega) _ hsz' (by omega)]
      have hne : (decTimerAt ram (m + 1)).get! (0x780 + j) = ram.get! (0x780 + j) := by
        dsimp [decTimerAt]; split
        · rfl
        · exact ModeStep.ram_get!_set!_ne ram hsz (0x780 + (m + 1)) (0x780 + j) _ (by omega) (by omega)
      rw [hne]

/-- Exact `cpuTick` execution theorem for `DecTimersLoop` (`$810E..$8118 → $8119`):
for ANY starting offset `X ≤ 0x23`, decrements every nonzero timer in `$0780..$0780+X`. -/
theorem decTimersLoop_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x810E)
    (hsz : n.ram.size = 2048) (hx : n.x.toNat ≤ 0x23) :
    ∃ k, 1 ≤ k ∧
      let m := Bounds.tickN k n
      m.pc = 0x8119 ∧ m.ram = decTimerLoop n.x.toNat n.ram ∧
      m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_decTimers_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.1.1.1.1
  have hw80 := hs.1.2
  have hw80' := hs.2
  have hb := fun i (hi : i < 25) => ModeStep.romByteAt_of_slice hsl i hi
  -- Induct on `i = n.x.toNat`
  suffices h : ∀ (i : Nat) (s : Nes), i ≤ 0x23 → LocalClean s → s.pc = 0x810E →
      s.ram.size = 2048 → s.x.toNat = i →
      ∃ k, 1 ≤ k ∧
        let m := Bounds.tickN k s
        m.pc = 0x8119 ∧ m.ram = decTimerLoop i s.ram ∧ m.ram.size = 2048 ∧ LocalClean m from
    h n.x.toNat n hx hc hpc hsz rfl
  intro i
  induction i with
  | zero =>
    intro s _ hcs hps hszs hxs
    have hlt_a : romWordAt (s.pc + 1) + s.x.toUInt16 < 0x2000 := by
      rw [hps, show (0x810E : UInt16) + 1 = 0x810F by decide, hw80]
      change (0x0780 + s.x.toUInt16) < 0x2000
      have hx0 : s.x = 0 := UInt8.toNat.inj (show s.x.toNat = (0 : UInt8).toNat from hxs); rw [hx0]; decide
    have hidx : ((romWordAt (s.pc + 1) + s.x.toUInt16) &&& 0x7FF).toNat = 0x780 := by
      rw [hps, show (0x810E : UInt16) + 1 = 0x810F by decide, hw80,
          show s.x = 0 from UInt8.toNat.inj (show s.x.toNat = (0 : UInt8).toNat from hxs)]; decide
    obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run s).2 = x := ⟨_, rfl⟩
    obtain ⟨p1, a1, x1, _, pp1, r1, c1⟩ :=
      step_lda_axr_ram_t s hcs (by rw [hps]; decide) (by rw [hps]; decide) (by rw [hps]; decide)
        (by rw [hps]; decide) (by rw [hps]; exact hb 14 (by decide)) hlt_a
        (by rw [hps, show (0x810E : UInt16) + 1 = 0x810F by decide, hw80]; decide)
    rw [hn1] at p1 a1 x1 pp1 r1 c1; have p1' : n1.pc = 0x8111 := by rw [p1, hps]; decide
    rw [hidx] at a1 pp1
    obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
    have hop2 : opTable[(romByteAt n1.pc).toNat]! = (.BEQ, .rel) := by
      rw [p1', show romByteAt 0x8111 = 0xF0 from hb 17 (by decide)]
      exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
    obtain ⟨p2, _, x2, _, _, _, r2, c2⟩ :=
      ModeStep.step_branch n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) .BEQ rfl hop2
    rw [hn2] at p2 x2 r2 c2
    have hfinish : ∀ (q : Nes), LocalClean q → q.pc = 0x8116 → q.x = 0 →
        q.ram = decTimerAt s.ram 0 →
        ∃ k, 1 ≤ k ∧ (Bounds.tickN k q).pc = 0x8119 ∧ (Bounds.tickN k q).ram = decTimerLoop 0 s.ram ∧
          (Bounds.tickN k q).ram.size = 2048 ∧ LocalClean (Bounds.tickN k q) := by
      intro q hcq hpq hxq hrq
      obtain ⟨q1, hq1⟩ : ∃ x, (cpuTick.run q).2 = x := ⟨_, rfl⟩
      obtain ⟨pq1, _, xq1, _, ppq1, rq1, cq1⟩ :=
        step_dex_t q hcq (by rw [hpq]; decide) (by rw [hpq]; decide) (by rw [hpq]; exact hb 22 (by decide))
      rw [hq1] at pq1 xq1 ppq1 rq1 cq1; have pq1' : q1.pc = 0x8117 := by rw [pq1, hpq]; decide
      have hop_bpl : opTable[(romByteAt q1.pc).toNat]! = (.BPL, .rel) := by
        rw [pq1', show romByteAt 0x8117 = 0x10 from hb 23 (by decide)]
        exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
      obtain ⟨pq2, _, _, _, _, _, rq2, cq2⟩ :=
        ModeStep.step_branch q1 cq1 (by rw [pq1']; decide) (by rw [pq1']; decide) (by rw [pq1']; decide) .BPL rfl hop_bpl
      have hneg : BranchCond .BPL q1.p = false := by
        dsimp [BranchCond]; rw [ppq1, hxq, setNZ_N_iff_ge128]; decide
      rw [hneg, pq1'] at pq2; simp only [Bool.false_eq_true, ↓reduceIte] at pq2
      refine ⟨2, by decide, ?_, ?_, ?_, by rw [tickN_succ, hq1, tickN_succ, tickN_zero]; exact cq2⟩
      · rw [tickN_succ, hq1, tickN_succ, tickN_zero]; exact pq2.trans (by decide)
      · rw [tickN_succ, hq1, tickN_succ, tickN_zero, rq2, rq1, hrq]; rfl
      · rw [tickN_succ, hq1, tickN_succ, tickN_zero, rq2, rq1, hrq]
        dsimp [decTimerAt]; split <;> simp [hszs]
    by_cases hz : s.ram.get! 0x780 = 0
    · have hbc : BranchCond .BEQ n1.p = true := by
        dsimp [BranchCond]; rw [pp1, setNZ_Z_iff_zero, beq_iff_eq.mpr hz]
      have p2' : n2.pc = 0x8116 := by
        rw [hbc, p1', show romByteAt (0x8111 + 1) = 0x03 from hb 18 (by decide)] at p2; exact p2.trans (by decide)
      obtain ⟨k, _, hk1, hk2, hk3, hk4⟩ := hfinish n2 c2 p2' (by rw [x2, x1]; exact UInt8.toNat.inj (show s.x.toNat = (0 : UInt8).toNat from hxs))
        (by rw [r2, r1]; dsimp [decTimerAt]; simp [hz])
      refine ⟨2 + k, by omega, ?_⟩
      have htk : Bounds.tickN (2 + k) s = Bounds.tickN k n2 := by
        rw [show 2 + k = k + 1 + 1 by omega, tickN_succ, hn1, tickN_succ, hn2]
      rw [htk]; exact ⟨hk1, hk2, hk3, hk4⟩
    · have hbc : BranchCond .BEQ n1.p = false := by
        dsimp [BranchCond]; rw [pp1, setNZ_Z_iff_zero, beq_false_of_ne hz]
      have p2' : n2.pc = 0x8113 := by
        rw [hbc, p1'] at p2; simp only [Bool.false_eq_true, ↓reduceIte] at p2; exact p2.trans (by decide)
      have hidx2 : ((romWordAt (n2.pc + 1) + n2.x.toUInt16) &&& 0x7FF).toNat = 0x780 := by
        rw [p2', show (0x8113 : UInt16) + 1 = 0x8114 by decide, hw80', x2, x1,
            show s.x = 0 from UInt8.toNat.inj (show s.x.toNat = (0 : UInt8).toNat from hxs)]; decide
      obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
      obtain ⟨p3, _, x3, _, _, r3, c3⟩ :=
        step_dec_axm_t n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
          (by rw [p2']; decide) (by rw [r2, r1, hszs]) (by rw [p2']; exact hb 19 (by decide))
          (by rw [p2', show (0x8113 : UInt16) + 1 = 0x8114 by decide, hw80', x2, x1,
              show s.x = 0 from UInt8.toNat.inj (show s.x.toNat = (0 : UInt8).toNat from hxs)]; decide)
          (by rw [p2', show (0x8113 : UInt16) + 1 = 0x8114 by decide, hw80']; decide)
      rw [hn3] at p3 x3 r3 c3; rw [hidx2, r2, r1] at r3
      obtain ⟨k, _, hk1, hk2, hk3, hk4⟩ := hfinish n3 c3 (by rw [p3, p2']; decide)
        (by rw [x3, x2, x1]; exact UInt8.toNat.inj (show s.x.toNat = (0 : UInt8).toNat from hxs))
        (by rw [r3]; dsimp [decTimerAt]; simp [hz])
      refine ⟨3 + k, by omega, ?_⟩
      have htk : Bounds.tickN (3 + k) s = Bounds.tickN k n3 := by
        rw [show 3 + k = (k + 1) + 1 + 1 by omega, tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3]
      rw [htk]; exact ⟨hk1, hk2, hk3, hk4⟩
  | succ m ih =>
    intro s hm hcs hps hszs hxs
    have hxm : s.x = (m + 1).toUInt8 := UInt8.toNat.inj (by rw [hxs]; exact (Nat.mod_eq_of_lt (by omega)).symm)
    have hlt_a : romWordAt (s.pc + 1) + s.x.toUInt16 < 0x2000 := by
      rw [hps, show (0x810E : UInt16) + 1 = 0x810F by decide, hw80, hxm]
      apply UInt16.lt_iff_toNat_lt.mpr; rw [UInt16.toNat_add, UInt8.toNat_toUInt16]
      have : (m + 1).toUInt8.toNat = m + 1 := Nat.mod_eq_of_lt (by omega)
      change (0x0780 + (m + 1).toUInt8.toNat) % 65536 < 0x2000; omega
    have hidx : ((romWordAt (s.pc + 1) + s.x.toUInt16) &&& 0x7FF).toNat = 0x780 + (m + 1) := by
      rw [hps, show (0x810E : UInt16) + 1 = 0x810F by decide, hw80, UInt16.toNat_and, UInt16.toNat_add, UInt8.toNat_toUInt16, hxs]
      change ((0x0780 + (m + 1)) % 65536) &&& (2 ^ 11 - 1) = 0x780 + (m + 1)
      rw [Nat.and_two_pow_sub_one_eq_mod _ 11]; omega
    obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run s).2 = x := ⟨_, rfl⟩
    obtain ⟨p1, _, x1, _, pp1, r1, c1⟩ :=
      step_lda_axr_ram_t s hcs (by rw [hps]; decide) (by rw [hps]; decide) (by rw [hps]; decide)
        (by rw [hps]; decide) (by rw [hps]; exact hb 14 (by decide)) hlt_a
        (by rw [hps, show (0x810E : UInt16) + 1 = 0x810F by decide, hw80]; decide)
    rw [hn1] at p1 x1 pp1 r1 c1; have p1' : n1.pc = 0x8111 := by rw [p1, hps]; decide
    rw [hidx] at pp1
    obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
    have hop2 : opTable[(romByteAt n1.pc).toNat]! = (.BEQ, .rel) := by
      rw [p1', show romByteAt 0x8111 = 0xF0 from hb 17 (by decide)]
      exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
    obtain ⟨p2, _, x2, _, _, _, r2, c2⟩ :=
      ModeStep.step_branch n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) .BEQ rfl hop2
    rw [hn2] at p2 x2 r2 c2
    have hstep_ih : ∀ (q : Nes), LocalClean q → q.pc = 0x8116 → q.x.toNat = m + 1 →
        q.ram = decTimerAt s.ram (m + 1) →
        ∃ k, 1 ≤ k ∧ (Bounds.tickN k q).pc = 0x8119 ∧
          (Bounds.tickN k q).ram = decTimerLoop (m + 1) s.ram ∧
          (Bounds.tickN k q).ram.size = 2048 ∧ LocalClean (Bounds.tickN k q) := by
      intro q hcq hpq hxq hrq
      obtain ⟨q1, hq1⟩ : ∃ x, (cpuTick.run q).2 = x := ⟨_, rfl⟩
      obtain ⟨pq1, _, xq1, _, ppq1, rq1, cq1⟩ :=
        step_dex_t q hcq (by rw [hpq]; decide) (by rw [hpq]; decide) (by rw [hpq]; exact hb 22 (by decide))
      rw [hq1] at pq1 xq1 ppq1 rq1 cq1; have pq1' : q1.pc = 0x8117 := by rw [pq1, hpq]; decide
      have hxq1_n : q1.x.toNat = m := by
        rw [xq1, UInt8.toNat_sub_of_le q.x 1 (by show (1 : UInt8).toNat ≤ q.x.toNat; change 1 ≤ q.x.toNat; omega)]
        change q.x.toNat - 1 = m; omega
      have hpos : BranchCond .BPL q1.p = true := by
        dsimp [BranchCond]; rw [ppq1, ← xq1, setNZ_N_iff_ge128]
        have : ¬ (0x80 ≤ q1.x.toNat) := by omega
        simp [this]
      have hop_bpl : opTable[(romByteAt q1.pc).toNat]! = (.BPL, .rel) := by
        rw [pq1', show romByteAt 0x8117 = 0x10 from hb 23 (by decide)]
        exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
      obtain ⟨q2, hq2⟩ : ∃ x, (cpuTick.run q1).2 = x := ⟨_, rfl⟩
      obtain ⟨pq2, _, xq2, _, _, _, rq2, cq2⟩ :=
        ModeStep.step_branch q1 cq1 (by rw [pq1']; decide) (by rw [pq1']; decide) (by rw [pq1']; decide) .BPL rfl hop_bpl
      rw [hq2] at pq2 xq2 rq2 cq2
      have pq2' : q2.pc = 0x810E := by
        rw [hpos, pq1', show romByteAt (0x8117 + 1) = 0xF5 from hb 24 (by decide)] at pq2; exact pq2.trans (by decide)
      have hszq : q2.ram.size = 2048 := by rw [rq2, rq1, hrq]; dsimp [decTimerAt]; split <;> simp [hszs]
      obtain ⟨k, _, hk1, hk2, hk3, hk4⟩ := ih q2 (by omega) cq2 pq2' hszq (by rw [xq2, hxq1_n])
      refine ⟨2 + k, by omega, ?_⟩
      have htk : Bounds.tickN (2 + k) q = Bounds.tickN k q2 := by
        rw [show 2 + k = k + 1 + 1 by omega, tickN_succ, hq1, tickN_succ, hq2]
      rw [htk]; exact ⟨hk1, by rw [hk2, rq2, rq1, hrq]; rfl, hk3, hk4⟩
    by_cases hz : s.ram.get! (0x780 + (m + 1)) = 0
    · have hbc : BranchCond .BEQ n1.p = true := by
        dsimp [BranchCond]; rw [pp1, setNZ_Z_iff_zero, beq_iff_eq.mpr hz]
      have p2' : n2.pc = 0x8116 := by
        rw [hbc, p1', show romByteAt (0x8111 + 1) = 0x03 from hb 18 (by decide)] at p2; exact p2.trans (by decide)
      obtain ⟨k, _, hk1, hk2, hk3, hk4⟩ := hstep_ih n2 c2 p2' (by rw [x2, x1, hxs])
        (by rw [r2, r1]; dsimp [decTimerAt]; simp [hz])
      refine ⟨2 + k, by omega, ?_⟩
      have htk : Bounds.tickN (2 + k) s = Bounds.tickN k n2 := by
        rw [show 2 + k = k + 1 + 1 by omega, tickN_succ, hn1, tickN_succ, hn2]
      rw [htk]; exact ⟨hk1, hk2, hk3, hk4⟩
    · have hbc : BranchCond .BEQ n1.p = false := by
        dsimp [BranchCond]; rw [pp1, setNZ_Z_iff_zero, beq_false_of_ne hz]
      have p2' : n2.pc = 0x8113 := by
        rw [hbc, p1'] at p2; simp only [Bool.false_eq_true, ↓reduceIte] at p2; exact p2.trans (by decide)
      have hidx2 : ((romWordAt (n2.pc + 1) + n2.x.toUInt16) &&& 0x7FF).toNat = 0x780 + (m + 1) := by
        rw [p2', show (0x8113 : UInt16) + 1 = 0x8114 by decide, hw80', x2, x1,
            UInt16.toNat_and, UInt16.toNat_add, UInt8.toNat_toUInt16, hxs]
        change ((0x0780 + (m + 1)) % 65536) &&& (2 ^ 11 - 1) = 0x780 + (m + 1)
        rw [Nat.and_two_pow_sub_one_eq_mod _ 11]; omega
      obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
      obtain ⟨p3, _, x3, _, _, r3, c3⟩ :=
        step_dec_axm_t n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
          (by rw [p2']; decide) (by rw [r2, r1, hszs]) (by rw [p2']; exact hb 19 (by decide))
          (by rw [p2', show (0x8113 : UInt16) + 1 = 0x8114 by decide, hw80', x2, x1]; rw [hps, show (0x810E : UInt16) + 1 = 0x810F by decide, hw80] at hlt_a; exact hlt_a)
          (by rw [p2', show (0x8113 : UInt16) + 1 = 0x8114 by decide, hw80']; decide)
      rw [hn3] at p3 x3 r3 c3; rw [hidx2, r2, r1] at r3
      obtain ⟨k, _, hk1, hk2, hk3, hk4⟩ := hstep_ih n3 c3 (by rw [p3, p2']; decide)
        (by rw [x3, x2, x1, hxs])
        (by rw [r3]; dsimp [decTimerAt]; simp [hz])
      refine ⟨3 + k, by omega, ?_⟩
      have htk : Bounds.tickN (3 + k) s = Bounds.tickN k n3 := by
        rw [show 3 + k = (k + 1) + 1 + 1 by omega, tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3]
      rw [htk]; exact ⟨hk1, hk2, hk3, hk4⟩

/-- **Exact `DecTimers` reload theorem (`$8100 → $8119`)**:
when `IntervalTimerControl ($077F) = 0`, `DecTimers` reloads `$077F := 0x14` (`20`) and decrements
every nonzero timer in `$0780..$07A3` (including `GameTimerCtrlTimer` `$0787`, `EnemyIntervalTimer`
`$0796`, and `ScreenTimer` `$07A0`). -/
theorem decTimers_reload_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8100)
    (hsz : n.ram.size = 2048) (hitc0 : n.ram.get! 0x77F = 0) :
    ∃ k, 1 ≤ k ∧
      let m := Bounds.tickN k n
      m.pc = 0x8119 ∧
      m.ram.get! 0x77F = 0x14 ∧
      (∀ i ≤ 0x23, m.ram.get! (0x780 + i) =
        if n.ram.get! (0x780 + i) = 0 then 0 else n.ram.get! (0x780 + i) - 1) ∧
      m.ram.get! 0x7A0 = (if n.ram.get! 0x7A0 = 0 then 0 else n.ram.get! 0x7A0 - 1) ∧
      m.ram.get! 0x787 = (if n.ram.get! 0x787 = 0 then 0 else n.ram.get! 0x787 - 1) ∧
      m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_decTimers_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.1.1.1.1; have hw7f1 := hs.1.1.1.2; have hw7f2 := hs.1.1.2
  have hb := fun i (hi : i < 25) => ModeStep.romByteAt_of_slice hsl i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, _, x1, _, _, r1, c1⟩ :=
    ModeStep.step_ldx_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 x1 r1 c1; have p1' : n1.pc = 0x8102 := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, _, _, _, pp2, r2, c2⟩ :=
    step_dec_abr_t n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [r1, hsz]) (by rw [p1']; exact hb 2 (by decide))
      (by rw [p1', show (0x8102 : UInt16) + 1 = 0x8103 by decide, hw7f1]; decide)
  rw [hn2] at p2 pp2 r2 c2; have p2' : n2.pc = 0x8105 := by rw [p2, p1']; decide
  have hidx7f : (romWordAt (n1.pc + 1) &&& 0x7FF).toNat = 0x77F := by
    rw [p1', show (0x8102 : UInt16) + 1 = 0x8103 by decide, hw7f1]; decide
  rw [hidx7f, r1, hitc0] at pp2 r2
  have hneg : BranchCond .BPL n2.p = false := by
    dsimp [BranchCond]; rw [pp2, setNZ_N_iff_ge128]; decide
  have hop3 : opTable[(romByteAt n2.pc).toNat]! = (.BPL, .rel) := by
    rw [p2', show romByteAt 0x8105 = 0x10 from hb 5 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  obtain ⟨p3, _, _, _, _, _, r3, c3⟩ :=
    ModeStep.step_branch n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) .BPL rfl hop3
  rw [hn3] at p3 r3 c3
  have p3' : n3.pc = 0x8107 := by rw [hneg, p2'] at p3; simp only [Bool.false_eq_true, ↓reduceIte] at p3; exact p3.trans (by decide)
  obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
  obtain ⟨p4, a4, _, _, _, r4, c4⟩ :=
    ModeStep.step_lda_imm n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 7 (by decide))
  rw [hn4] at p4 a4 r4 c4; have p4' : n4.pc = 0x8109 := by rw [p4, p3']; decide
  have ha4 : n4.a = 0x14 := by rw [a4, p3']; exact hb 8 (by decide)
  obtain ⟨n5, hn5⟩ : ∃ x, (cpuTick.run n4).2 = x := ⟨_, rfl⟩
  obtain ⟨p5, _, _, _, _, _, r5, c5⟩ :=
    ModeStep.step_sta_abw_ram n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; decide)
      (by rw [p4']; exact hb 9 (by decide))
      (by rw [p4', show (0x8109 : UInt16) + 1 = 0x810A by decide, hw7f2]; decide)
  rw [hn5] at p5 r5 c5; have p5' : n5.pc = 0x810C := by rw [p5, p4']; decide
  have hsz4 : n4.ram.size = 2048 := by rw [r4, r3, r2, ByteArray.size_set!, hsz]
  have hsz5 : n5.ram.size = 2048 := by rw [r5, ByteArray.size_set!, hsz4]
  have hr5_7f : n5.ram.get! 0x77F = 0x14 := by
    rw [r5, p4', show (0x8109 : UInt16) + 1 = 0x810A by decide, hw7f2, ha4]
    exact ModeStep.ram_get!_set!_eq _ hsz4 0x77F 0x14 (by omega)
  have hr5_t : ∀ i ≤ 0x23, n5.ram.get! (0x780 + i) = n.ram.get! (0x780 + i) := fun i hi => by
    rw [r5, p4', show (0x8109 : UInt16) + 1 = 0x810A by decide, hw7f2,
        show (0x077F &&& 0x7FF : UInt16).toNat = 0x77F by decide,
        ModeStep.ram_get!_set!_ne _ hsz4 0x77F (0x780 + i) _ (by omega) (by omega),
        r4, r3, r2, ModeStep.ram_get!_set!_ne _ hsz 0x77F (0x780 + i) _ (by omega) (by omega)]
  obtain ⟨n6, hn6⟩ : ∃ x, (cpuTick.run n5).2 = x := ⟨_, rfl⟩
  obtain ⟨p6, _, x6, _, _, r6, c6⟩ :=
    ModeStep.step_ldx_imm n5 c5 (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; exact hb 12 (by decide))
  rw [hn6] at p6 x6 r6 c6; have p6' : n6.pc = 0x810E := by rw [p6, p5']; decide
  have hx6 : n6.x = 0x23 := by rw [x6, p5']; exact hb 13 (by decide)
  obtain ⟨k, _, hk1, hk2, hk3, hk4⟩ := decTimersLoop_exec n6 c6 p6' (by rw [r6, hsz5]) (by rw [hx6]; decide)
  refine ⟨6 + k, by omega, ?_⟩
  have htk : Bounds.tickN (6 + k) n = Bounds.tickN k n6 := by
    rw [show 6 + k = ((((k + 1) + 1) + 1) + 1) + 1 + 1 by omega,
        tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5, tickN_succ, hn6]
  rw [htk]
  have hfin_eq : (Bounds.tickN k n6).ram = decTimerLoop 0x23 n5.ram := by rw [hk2, hx6, r6]; rfl
  have hall : ∀ i ≤ 0x23, (Bounds.tickN k n6).ram.get! (0x780 + i) =
      if n.ram.get! (0x780 + i) = 0 then 0 else n.ram.get! (0x780 + i) - 1 := fun i hi => by
    rw [hfin_eq, decTimerLoop_get!_inside 0x23 (by decide) n5.ram hsz5 i hi, hr5_t i hi]
  refine ⟨hk1, ?_, hall, hall 0x20 (by decide), hall 0x07 (by decide), hk3, hk4⟩
  rw [hfin_eq, decTimerLoop_get!_outside 0x23 (by decide) n5.ram hsz5 0x77F (by omega) (Or.inl (by omega)), hr5_7f]

/-- **Exact `DecTimers` decrement theorem (`$8100 → $8119`)**:
when `1 ≤ IntervalTimerControl ($077F) ≤ 0x14` (`20`), decrements `$077F` by `1`, decrements active
frame timers (`$0780..$0794`, incl. `GameTimerCtrlTimer` `$0787`), and leaves ALL interval timers
(`$0795..$07A3`, incl. `EnemyIntervalTimer` `$0796` and `ScreenTimer` `$07A0`) untouched! -/
theorem decTimers_step_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8100)
    (hsz : n.ram.size = 2048) (hlo : 1 ≤ (n.ram.get! 0x77F).toNat)
    (hhi : (n.ram.get! 0x77F).toNat ≤ 0x14) :
    ∃ k, 1 ≤ k ∧
      let m := Bounds.tickN k n
      m.pc = 0x8119 ∧
      m.ram.get! 0x77F = n.ram.get! 0x77F - 1 ∧
      (∀ i ≤ 0x14, m.ram.get! (0x780 + i) =
        if n.ram.get! (0x780 + i) = 0 then 0 else n.ram.get! (0x780 + i) - 1) ∧
      (∀ i, 0x15 ≤ i → i ≤ 0x23 → m.ram.get! (0x780 + i) = n.ram.get! (0x780 + i)) ∧
      m.ram.get! 0x7A0 = n.ram.get! 0x7A0 ∧
      m.ram.get! 0x787 = (if n.ram.get! 0x787 = 0 then 0 else n.ram.get! 0x787 - 1) ∧
      m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_decTimers_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.1.1.1.1; have hw7f1 := hs.1.1.1.2
  have hb := fun i (hi : i < 25) => ModeStep.romByteAt_of_slice hsl i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, _, x1, _, _, r1, c1⟩ :=
    ModeStep.step_ldx_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 0 (by decide))
  rw [hn1] at p1 x1 r1 c1; have p1' : n1.pc = 0x8102 := by rw [p1, hpc]; decide
  have hx1 : n1.x = 0x14 := by rw [x1, hpc]; exact hb 1 (by decide)
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, _, x2, _, pp2, r2, c2⟩ :=
    step_dec_abr_t n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [r1, hsz]) (by rw [p1']; exact hb 2 (by decide))
      (by rw [p1', show (0x8102 : UInt16) + 1 = 0x8103 by decide, hw7f1]; decide)
  rw [hn2] at p2 x2 pp2 r2 c2; have p2' : n2.pc = 0x8105 := by rw [p2, p1']; decide
  have hidx7f : (romWordAt (n1.pc + 1) &&& 0x7FF).toNat = 0x77F := by
    rw [p1', show (0x8102 : UInt16) + 1 = 0x8103 by decide, hw7f1]; decide
  rw [hidx7f, r1] at pp2 r2
  have hnv_lt : (n.ram.get! 0x77F - 1).toNat < 0x14 := by
    rw [UInt8.toNat_sub_of_le _ 1 (by show (1 : UInt8).toNat ≤ (n.ram.get! 0x77F).toNat; change 1 ≤ _; omega)]
    change (n.ram.get! 0x77F).toNat - 1 < 0x14; omega
  have hpos : BranchCond .BPL n2.p = true := by
    dsimp [BranchCond]; rw [pp2, setNZ_N_iff_ge128]
    have : ¬ (0x80 ≤ (n.ram.get! 0x77F - 1).toNat) := by omega
    simp [this]
  have hop3 : opTable[(romByteAt n2.pc).toNat]! = (.BPL, .rel) := by
    rw [p2', show romByteAt 0x8105 = 0x10 from hb 5 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  obtain ⟨p3, _, x3, _, _, _, r3, c3⟩ :=
    ModeStep.step_branch n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) .BPL rfl hop3
  rw [hn3] at p3 x3 r3 c3
  have p3' : n3.pc = 0x810E := by
    rw [hpos, p2', show romByteAt (0x8105 + 1) = 0x07 from hb 6 (by decide)] at p3; exact p3.trans (by decide)
  have hx3 : n3.x = 0x14 := by rw [x3, x2, hx1]
  have hsz3 : n3.ram.size = 2048 := by rw [r3, r2, ByteArray.size_set!, hsz]
  obtain ⟨k, _, hk1, hk2, hk3, hk4⟩ := decTimersLoop_exec n3 c3 p3' hsz3 (by rw [hx3]; decide)
  refine ⟨3 + k, by omega, ?_⟩
  have htk : Bounds.tickN (3 + k) n = Bounds.tickN k n3 := by
    rw [show 3 + k = (k + 1) + 1 + 1 by omega, tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3]
  rw [htk]
  have hfin_eq : (Bounds.tickN k n3).ram = decTimerLoop 0x14 n3.ram := by rw [hk2, hx3]; rfl
  have hr3_7f : n3.ram.get! 0x77F = n.ram.get! 0x77F - 1 := by
    rw [r3, r2]; exact ModeStep.ram_get!_set!_eq n.ram hsz 0x77F _ (by omega)
  have hr3_t : ∀ i ≤ 0x23, n3.ram.get! (0x780 + i) = n.ram.get! (0x780 + i) := fun i hi => by
    rw [r3, r2]; exact ModeStep.ram_get!_set!_ne n.ram hsz 0x77F (0x780 + i) _ (by omega) (by omega)
  have hall_f : ∀ i ≤ 0x14, (Bounds.tickN k n3).ram.get! (0x780 + i) =
      if n.ram.get! (0x780 + i) = 0 then 0 else n.ram.get! (0x780 + i) - 1 := fun i hi => by
    rw [hfin_eq, decTimerLoop_get!_inside 0x14 (by decide) n3.ram hsz3 i hi, hr3_t i (by omega)]
  have hall_i : ∀ i, 0x15 ≤ i → i ≤ 0x23 → (Bounds.tickN k n3).ram.get! (0x780 + i) = n.ram.get! (0x780 + i) :=
    fun i hlo_i hhi_i => by
      rw [hfin_eq, decTimerLoop_get!_outside 0x14 (by decide) n3.ram hsz3 (0x780 + i) (by omega) (Or.inr (by omega)), hr3_t i hhi_i]
  refine ⟨hk1, ?_, hall_f, hall_i, hall_i 0x20 (by decide) (by decide), hall_f 0x07 (by decide), hk3, hk4⟩
  rw [hfin_eq, decTimerLoop_get!_outside 0x14 (by decide) n3.ram hsz3 0x77F (by omega) (Or.inl (by omega)), hr3_7f]

/-- Pure 21-frame period corollary matching `DecTimers`: starting from `IntervalTimerControl = 0x14`,
20 `decTimers_step` frames reach `0`, and the 21st `decTimers_reload` frame reloads `0x14` and
triggers the interval timers (e.g., `ScreenTimer` `$07A0`). -/
def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterN f k (f x)

private theorem iterN_succ_right {α : Type} (f : α → α) (k : Nat) (x : α) :
    iterN f (k + 1) x = f (iterN f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ m ih => exact ih (f x)

def itcStep (itc : UInt8) : UInt8 := if itc = 0 then 0x14 else itc - 1

theorem itc_21frame_period :
    iterN itcStep 21 0x14 = 0x14 ∧
    (∀ j, 1 ≤ j → j ≤ 20 → iterN itcStep j 0x14 = (20 - j).toUInt8) := by
  have hstep : ∀ (j : Nat), j ≤ 20 → iterN itcStep j 0x14 = (20 - j).toUInt8 := by
    intro j hj
    induction j with
    | zero => decide
    | succ m ih =>
      rw [iterN_succ_right, ih (by omega)]
      dsimp [itcStep]
      have hne : (20 - m).toUInt8 ≠ 0 := by
        intro he
        have h1 := congrArg UInt8.toNat he
        have h2 : (20 - m).toUInt8.toNat = 20 - m := Nat.mod_eq_of_lt (by omega)
        change (20 - m).toUInt8.toNat = 0 at h1; omega
      rw [ite_eq_right hne]
      apply UInt8.toNat.inj
      rw [UInt8.toNat_sub_of_le _ 1 (by
        show (1 : UInt8).toNat ≤ (20 - m).toUInt8.toNat
        rw [show (20 - m).toUInt8.toNat = 20 - m from Nat.mod_eq_of_lt (by omega)]; change 1 ≤ _; omega)]
      rw [show (20 - m).toUInt8.toNat = 20 - m from Nat.mod_eq_of_lt (by omega),
          show (20 - (m + 1)).toUInt8.toNat = 20 - (m + 1) from Nat.mod_eq_of_lt (by omega)]
      change (20 - m) - 1 = 20 - (m + 1); omega
  refine ⟨?_, fun j _ hj20 => hstep j hj20⟩
  rw [iterN_succ_right, hstep 20 (by omega)]
  decide

/-! ## Section 3: `PauseRoutine` (`$8182..$81C5`) — Exact 43-Frame Lockout Refinement -/

private theorem romSlice_pause_cert :
    ModeStep.romSliceEq 0x8182
      [0xAD, 0x70, 0x07, 0xC9, 0x02, 0xF0, 0x0B, 0xC9, 0x01, 0xD0, 0x38,
       0xAD, 0x72, 0x07, 0xC9, 0x03, 0xD0, 0x31,
       0xAD, 0x77, 0x07, 0xF0, 0x04, 0xCE, 0x77, 0x07, 0x60,
       0xAD, 0xFC, 0x06, 0x29, 0x10, 0xF0, 0x19,
       0xAD, 0x76, 0x07, 0x29, 0x80, 0xD0, 0x1A,
       0xA9, 0x2B, 0x8D, 0x77, 0x07,
       0xAD, 0x76, 0x07, 0xA8, 0xC8, 0x84, 0xFA, 0x49, 0x01, 0x09, 0x80, 0xD0, 0x05,
       0xAD, 0x76, 0x07, 0x29, 0x7F, 0x8D, 0x76, 0x07, 0x60] &&
    (romWordAt 0x8183 == 0x0770) && (romWordAt 0x818E == 0x0772) &&
    (romWordAt 0x8195 == 0x0777) && (romWordAt 0x819A == 0x0777) &&
    (romWordAt 0x819E == 0x06FC) && (romWordAt 0x81A5 == 0x0776) &&
    (romWordAt 0x81AE == 0x0777) && (romWordAt 0x81B1 == 0x0776) &&
    (romWordAt 0x81BE == 0x0776) && (romWordAt 0x81C3 == 0x0776) := by
  native_decide

private theorem pause_mode_gate_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8182)
    (hmode : n.ram.get! 0x770 = 2 ∨ (n.ram.get! 0x770 = 1 ∧ n.ram.get! 0x772 = 3)) :
    ∃ k, (k = 3 ∨ k = 8) ∧
      let m := Bounds.tickN k n
      m.pc = 0x8194 ∧ m.ram = n.ram ∧ LocalClean m := by
  have hs := romSlice_pause_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.1.1.1.1.1.1.1.1.1.1
  have hw70 := hs.1.1.1.1.1.1.1.1.1.2
  have hw72 := hs.1.1.1.1.1.1.1.1.2
  have hb := fun i (hi : i < 68) => ModeStep.romByteAt_of_slice hsl i hi
  have hcmp_z : ∀ (p a c : UInt8), (cmpP p a c &&& Flag.Z != 0) = (a == c) := fun p a c => by
    dsimp [cmpP]; rw [setNZ_Z_iff_zero]
    have hc' : ((List.range 256).all fun i => (List.range 256).all fun j =>
      ((i.toUInt8 - j.toUInt8 == 0) == (i.toUInt8 == j.toUInt8))) = true := by native_decide
    have h1 := List.all_eq_true.mp hc' a.toNat (List.mem_range.mpr a.toBitVec.isLt)
    have h2 := List.all_eq_true.mp h1 c.toNat (List.mem_range.mpr c.toBitVec.isLt)
    rw [ModeStep.toNat_toUInt8, ModeStep.toNat_toUInt8] at h2; exact beq_iff_eq.mp h2
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_abr_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact hb 0 (by decide)) (by rw [hpc, show (0x8182 : UInt16) + 1 = 0x8183 by decide, hw70]; decide)
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x8185 := by rw [p1, hpc]; decide
  have ha1 : n1.a = n.ram.get! 0x770 := by rw [a1, hpc, show (0x8182 : UInt16) + 1 = 0x8183 by decide, hw70]; rfl
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, pp2, _, r2, c2⟩ :=
    ModeStep.step_cmp_imm n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 3 (by decide))
  rw [hn2] at p2 a2 pp2 r2 c2; have p2' : n2.pc = 0x8187 := by rw [p2, p1']; decide
  have hop3 : opTable[(romByteAt n2.pc).toNat]! = (.BEQ, .rel) := by
    rw [p2', show romByteAt 0x8187 = 0xF0 from hb 5 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  obtain ⟨p3, a3, _, _, _, _, r3, c3⟩ :=
    ModeStep.step_branch n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) .BEQ rfl hop3
  rw [hn3] at p3 a3 r3 c3
  rcases hmode with hm2 | ⟨hm1, ht3⟩
  · have hbc : BranchCond .BEQ n2.p = true := by
      dsimp [BranchCond]; rw [pp2, p1', show romByteAt (0x8185 + 1) = 0x02 from hb 4 (by decide), hcmp_z, ha1, hm2]; rfl
    refine ⟨3, Or.inl rfl, ?_⟩
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_zero]
    rw [hbc, p2', show romByteAt (0x8187 + 1) = 0x0B from hb 6 (by decide)] at p3
    exact ⟨p3.trans (by decide), r3.trans (r2.trans r1), c3⟩
  · have hbc3 : BranchCond .BEQ n2.p = false := by
      dsimp [BranchCond]; rw [pp2, p1', show romByteAt (0x8185 + 1) = 0x02 from hb 4 (by decide), hcmp_z, ha1, hm1]; rfl
    have p3' : n3.pc = 0x8189 := by rw [hbc3, p2'] at p3; simp only [Bool.false_eq_true, ↓reduceIte] at p3; exact p3.trans (by decide)
    obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
    obtain ⟨p4, _, _, _, pp4, _, r4, c4⟩ :=
      ModeStep.step_cmp_imm n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 7 (by decide))
    rw [hn4] at p4 pp4 r4 c4; have p4' : n4.pc = 0x818B := by rw [p4, p3']; decide
    have hop5 : opTable[(romByteAt n4.pc).toNat]! = (.BNE, .rel) := by
      rw [p4', show romByteAt 0x818B = 0xD0 from hb 9 (by decide)]
      exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
    obtain ⟨n5, hn5⟩ : ∃ x, (cpuTick.run n4).2 = x := ⟨_, rfl⟩
    obtain ⟨p5, _, _, _, _, _, r5, c5⟩ :=
      ModeStep.step_branch n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; decide) .BNE rfl hop5
    rw [hn5] at p5 r5 c5
    have hbc5 : BranchCond .BNE n4.p = false := by
      dsimp [BranchCond]; rw [pp4, p3', show romByteAt (0x8189 + 1) = 0x01 from hb 8 (by decide), hcmp_z, a3, a2, ha1, hm1]; rfl
    have p5' : n5.pc = 0x818D := by rw [hbc5, p4'] at p5; simp only [Bool.false_eq_true, ↓reduceIte] at p5; exact p5.trans (by decide)
    obtain ⟨n6, hn6⟩ : ∃ x, (cpuTick.run n5).2 = x := ⟨_, rfl⟩
    obtain ⟨p6, a6, _, _, _, r6, c6⟩ :=
      ModeStep.step_lda_abr_ram n5 c5 (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; decide)
        (by rw [p5']; exact hb 11 (by decide)) (by rw [p5', show (0x818D : UInt16) + 1 = 0x818E by decide, hw72]; decide)
    rw [hn6] at p6 a6 r6 c6; have p6' : n6.pc = 0x8190 := by rw [p6, p5']; decide
    have ha6 : n6.a = 3 := by
      rw [a6, p5', show (0x818D : UInt16) + 1 = 0x818E by decide, hw72, r5, r4, r3, r2, r1]; exact ht3
    obtain ⟨n7, hn7⟩ : ∃ x, (cpuTick.run n6).2 = x := ⟨_, rfl⟩
    obtain ⟨p7, _, _, _, pp7, _, r7, c7⟩ :=
      ModeStep.step_cmp_imm n6 c6 (by rw [p6']; decide) (by rw [p6']; decide) (by rw [p6']; exact hb 14 (by decide))
    rw [hn7] at p7 pp7 r7 c7; have p7' : n7.pc = 0x8192 := by rw [p7, p6']; decide
    have hop8 : opTable[(romByteAt n7.pc).toNat]! = (.BNE, .rel) := by
      rw [p7', show romByteAt 0x8192 = 0xD0 from hb 16 (by decide)]
      exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
    obtain ⟨n8, hn8⟩ : ∃ x, (cpuTick.run n7).2 = x := ⟨_, rfl⟩
    obtain ⟨p8, _, _, _, _, _, r8, c8⟩ :=
      ModeStep.step_branch n7 c7 (by rw [p7']; decide) (by rw [p7']; decide) (by rw [p7']; decide) .BNE rfl hop8
    rw [hn8] at p8 r8 c8
    have hbc8 : BranchCond .BNE n7.p = false := by
      dsimp [BranchCond]; rw [pp7, p6', show romByteAt (0x8190 + 1) = 0x03 from hb 15 (by decide), hcmp_z, ha6]; rfl
    have p8' : n8.pc = 0x8194 := by rw [hbc8, p7'] at p8; simp only [Bool.false_eq_true, ↓reduceIte] at p8; exact p8.trans (by decide)
    refine ⟨8, Or.inr rfl, ?_⟩
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4,
        tickN_succ, hn5, tickN_succ, hn6, tickN_succ, hn7, tickN_succ, hn8, tickN_zero]
    exact ⟨p8', r8.trans (r7.trans (r6.trans (r5.trans (r4.trans (r3.trans (r2.trans r1)))))), c8⟩

/-- **`PauseRoutine` countdown (`$8194 → $819C`)**: when `GamePauseTimer ($0777) ≠ 0`,
decrements `$0777` by `1` and stops at `$819C` (`RTS`). -/
theorem pauseRoutine_countdown_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8194)
    (hsz : n.ram.size = 2048) (hpt : n.ram.get! 0x777 ≠ 0) :
    let m := Bounds.tickN 3 n
    m.pc = 0x819C ∧ m.ram = n.ram.set! 0x777 (n.ram.get! 0x777 - 1) ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_pause_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hsl := hs.1.1.1.1.1.1.1.1.1.1; have hw77a := hs.1.1.1.1.1.1.1.2; have hw77b := hs.1.1.1.1.1.1.2
  have hb := fun i (hi : i < 68) => ModeStep.romByteAt_of_slice hsl i hi
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨o1, s0, hf1⟩ : ∃ o s, fetch.run n = (o, s) := ⟨_, _, rfl⟩
  -- Extract `LDA $0777`'s exact NZ flag update cleanly
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_abr_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact hb 18 (by decide)) (by rw [hpc, show (0x8194 : UInt16) + 1 = 0x8195 by decide, hw77a]; decide)
  have h1c := fetch_clean_t n hc.1 (by rw [hpc]; decide) hc.2.1 hc.2.2.1; rw [hf1] at h1c; dsimp only at h1c
  have h1_p : (cpuTick.run n).2.p = setNZ n.p (n.ram.get! 0x777) := by
    have hop : opTable[o1.toNat]! = (.LDA, .abr) := by
      rw [h1c.1, hpc, show romByteAt 0x8194 = 0xAD from hb 18 (by decide)]; exact extraOp_of_mem_t (by simp [extraOpsT])
    obtain ⟨_, heq⟩ := cpuTick_nmiQuiet n hc.2.2.2 (by rw [hf1]; dsimp only; rw [hop]; intro hw; cases hw)
    have hstep := heq hc.2.1; rw [hf1] at hstep; dsimp only at hstep; rw [hop] at hstep; dsimp only at hstep
    rw [hstep]
    change setNZ ((addr .abr).run s0).2.p ((addr .abr).run s0).2.rm = _
    have hp_e : ((addr .abr).run s0).2.p = n.p := by
      rw [show s0 = (fetch.run n).2 by rw [hf1], addr_run_p, fetch_run_p]
    have hrm_e : ((addr .abr).run s0).2.rm = n.ram.get! 0x777 := by
      rw [show s0 = (fetch.run n).2 by rw [hf1]]
      have hbind : addr .abr = (addr .abw >>= fun _ => do let a ← getTa; rdM a) := rfl
      rw [hbind, StateT.run_bind, bindId]
      have hta := postFetch_addr_abw_ta n hc.1 (by rw [hpc]; decide) (by rw [hpc]; decide)
      have hram_e : ((addr .abw).run (fetch.run n).2).2.ram = n.ram := by rw [addr_run_ram, fetch_run_ram]
      dsimp [getTa, rdM, setRm]; change (busRead _ _).2 = _
      rw [hta, hpc, show (0x8194 : UInt16) + 1 = 0x8195 by decide, hw77a, busRead_ram_val _ _ (by decide), hram_e]; rfl
    rw [hp_e, hrm_e]
  rw [hn1] at p1 a1 r1 c1 h1_p; have p1' : n1.pc = 0x8197 := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  have hop2 : opTable[(romByteAt n1.pc).toNat]! = (.BEQ, .rel) := by
    rw [p1', show romByteAt 0x8197 = 0xF0 from hb 21 (by decide)]
    exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_branch n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) .BEQ rfl hop2
  rw [hn2] at p2 r2 c2
  have hbc : BranchCond .BEQ n1.p = false := by
    dsimp [BranchCond]; rw [h1_p, setNZ_Z_iff_zero, beq_false_of_ne hpt]
  have p2' : n2.pc = 0x8199 := by rw [hbc, p1'] at p2; simp only [Bool.false_eq_true, ↓reduceIte] at p2; exact p2.trans (by decide)
  obtain ⟨p3, _, _, _, _, r3, c3⟩ :=
    step_dec_abr_t n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
      (by rw [r2, r1, hsz]) (by rw [p2']; exact hb 23 (by decide))
      (by rw [p2', show (0x8199 : UInt16) + 1 = 0x819A by decide, hw77b]; decide)
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, tickN_zero]
  rw [p2', show (0x8199 : UInt16) + 1 = 0x819A by decide, hw77b, r2, r1] at r3
  exact ⟨by rw [p3, p2']; decide, r3, by rw [r3, ByteArray.size_set!, hsz], c3⟩

private theorem pause_step_ops_cert :
    opTable[0x49]! = (.EOR, .imm) ∧ opTable[0x09]! = (.ORA, .imm) ∧ opTable[0xD0]! = (.BNE, .rel) :=
  ⟨extraOp_of_mem_t (opc := 0x49) (by simp [extraOpsT]),
   extraOp_of_mem_t (opc := 0x09) (by simp [extraOpsT]),
   extraOp_of_mem_t (opc := 0xD0) (by simp [extraOpsT])⟩

private theorem pause_eor_ora_80_cert :
    ((List.range 256).all fun i =>
      let v := (i.toUInt8 ^^^ 0x01) ||| 0x80
      v != 0x00 && ((v &&& 0x80) != 0) &&
      (((v &&& 0x01) == (if (i.toUInt8 &&& 0x01) == 0 then 1 else 0)))) = true := by
  native_decide

/-- **`PauseRoutine` Start toggle (`$819D → $81C5`)**: when `GamePauseTimer = 0`, Start is pressed
(`$06FC & 0x10 ≠ 0`), and timer flag is clear (`$0776 & 0x80 = 0`), sets:
- **`GamePauseTimer ($0777) := 0x2B` (`43`)**,
- **`GamePauseStatus ($0776) := (old ^^^ 1) ||| 0x80`** (flips pause bit `d0` on pause & unpause),
- **`PauseSoundQueue ($FA) := old + 1`**,
and exits cleanly at `$81C5` (`RTS`). -/
theorem pauseRoutine_start_toggle_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x819D)
    (hsz : n.ram.size = 2048)
    (hstart : n.ram.get! 0x6FC &&& 0x10 ≠ 0)
    (hflag : n.ram.get! 0x776 &&& 0x80 = 0) :
    let m := Bounds.tickN 16 n
    m.pc = 0x81C5 ∧
    m.ram.get! 0x777 = 0x2B ∧
    m.ram.get! 0x776 = ((n.ram.get! 0x776 ^^^ 0x01) ||| 0x80) ∧
    m.ram.get! 0xFA = n.ram.get! 0x776 + 1 ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_pause_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsl, _⟩, _⟩, _⟩, _⟩, hwfc⟩, hw76a⟩, hw77⟩, hw76b⟩, _⟩, hw76c⟩
  have hb := fun i (hi : i < 68) => ModeStep.romByteAt_of_slice hsl i hi
  -- Helper for `AND #imm` NZ update & `ORA #imm` / `EOR #imm`
  have hstep_and_p : ∀ (s : Nes) (hcs : LocalClean s) (hp0 : s.pc ≥ 0x8000) (hp1 : s.pc + 1 ≥ 0x8000),
      romByteAt s.pc = 0x29 → (cpuTick.run s).2.p = setNZ s.p (s.a &&& romByteAt (s.pc + 1)) := by
    intro s hcs hp0 hp1 hbo
    obtain ⟨o, s0, hf⟩ : ∃ o s0, fetch.run s = (o, s0) := ⟨_, _, rfl⟩
    have hc1 := fetch_clean_t s hcs.1 hp0 hcs.2.1 hcs.2.2.1; rw [hf] at hc1; dsimp only at hc1
    obtain ⟨v, s2, hf2⟩ : ∃ v s2, fetch.run s0 = (v, s2) := ⟨_, _, rfl⟩
    have hc2 := fetch_clean_t s0 hc1.2.2.1 (by rw [hc1.2.1]; exact hp1) hc1.2.2.2.1 hc1.2.2.2.2; rw [hf2] at hc2; dsimp only at hc2
    have hop : opTable[o.toNat]! = (.AND, .imm) := by rw [hc1.1, hbo]; exact extraOp_of_mem_t (by simp [extraOpsT])
    obtain ⟨_, heq⟩ := cpuTick_nmiQuiet s hcs.2.2.2 (by rw [hf]; dsimp only; rw [hop]; intro hw; cases hw)
    have hst := heq hcs.2.1; rw [hf] at hst; dsimp only at hst; rw [hop] at hst; dsimp only at hst
    rw [hst]
    have ha2_1 := fetch_run_a s0; rw [hf2] at ha2_1
    have ha2_2 := fetch_run_a s; rw [hf] at ha2_2
    have ha2 : s2.a = s.a := ha2_1.trans ha2_2
    have hp2_1 := fetch_run_p s0; rw [hf2] at hp2_1
    have hp2_2 := fetch_run_p s; rw [hf] at hp2_2
    have hp2 : s2.p = s.p := hp2_1.trans hp2_2
    have hs1_eq : ((addr .imm).run s0).2 = { s2 with rm := v } := by
      change ((do let z ← fetch; setRm z).run s0).2 = _; rw [StateT.run_bind, bindId, hf2]; rfl
    rw [hs1_eq]; change setNZ s2.p (s2.a &&& v) = _; rw [hp2, ha2, hc2.1, hc1.2.1]
  have hstep_alu_imm : ∀ (s : Nes) (hcs : LocalClean s) (hp0 : s.pc ≥ 0x8000) (hp1 : s.pc + 1 ≥ 0x8000)
      (isOra : Bool), romByteAt s.pc = (if isOra then 0x09 else 0x49) →
      let m := (cpuTick.run s).2
      m.pc = s.pc + 2 ∧ m.a = (if isOra then s.a ||| romByteAt (s.pc + 1) else s.a ^^^ romByteAt (s.pc + 1)) ∧
      m.p = setNZ s.p m.a ∧ m.ram = s.ram ∧ LocalClean m := by
    intro s hcs hp0 hp1 isOra hbo
    obtain ⟨o, s0, hf⟩ : ∃ o s0, fetch.run s = (o, s0) := ⟨_, _, rfl⟩
    have hc1 := fetch_clean_t s hcs.1 hp0 hcs.2.1 hcs.2.2.1; rw [hf] at hc1; dsimp only at hc1
    obtain ⟨v, s2, hf2⟩ : ∃ v s2, fetch.run s0 = (v, s2) := ⟨_, _, rfl⟩
    have hc2 := fetch_clean_t s0 hc1.2.2.1 (by rw [hc1.2.1]; exact hp1) hc1.2.2.2.1 hc1.2.2.2.2; rw [hf2] at hc2; dsimp only at hc2
    have ha2_1 := fetch_run_a s0; rw [hf2] at ha2_1
    have ha2_2 := fetch_run_a s; rw [hf] at ha2_2
    have ha2 : s2.a = s.a := ha2_1.trans ha2_2
    have hp2_1 := fetch_run_p s0; rw [hf2] at hp2_1
    have hp2_2 := fetch_run_p s; rw [hf] at hp2_2
    have hp2 : s2.p = s.p := hp2_1.trans hp2_2
    have hr2_1 := fetch_run_ram s0; rw [hf2] at hr2_1
    have hr2_2 := fetch_run_ram s; rw [hf] at hr2_2
    have hr2 : s2.ram = s.ram := hr2_1.trans hr2_2
    have hs1_eq : ((addr .imm).run s0).2 = { s2 with rm := v } := by
      change ((do let z ← fetch; setRm z).run s0).2 = _; rw [StateT.run_bind, bindId, hf2]; rfl
    cases isOra
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbo ⊢
      have hop : opTable[o.toNat]! = (.EOR, .imm) := by rw [hc1.1, hbo]; exact pause_step_ops_cert.1
      obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet s hcs.2.2.2 (by rw [hf]; dsimp only; rw [hop]; intro hw; cases hw)
      have hst := heq hcs.2.1; rw [hf] at hst; dsimp only at hst; rw [hop] at hst; dsimp only at hst
      have hprg' : (cpuTick.run s).2.prg = smbPrg := by rw [cpuTick_prg, hcs.1]
      rw [hst, hs1_eq] at hprg' hq' ⊢
      exact ⟨by change s2.pc = _; rw [hc2.2.1, hc1.2.1, UInt16.add_assoc]; rfl,
        by change s2.a ^^^ v = _; rw [ha2, hc2.1, hc1.2.1],
        by change setNZ s2.p (s2.a ^^^ v) = setNZ s.p (s2.a ^^^ v); rw [hp2],
        hr2, hprg', hc2.2.2.2.1, hc2.2.2.2.2, hq'⟩
    · simp only [↓reduceIte] at hbo ⊢
      have hop : opTable[o.toNat]! = (.ORA, .imm) := by rw [hc1.1, hbo]; exact pause_step_ops_cert.2.1
      obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet s hcs.2.2.2 (by rw [hf]; dsimp only; rw [hop]; intro hw; cases hw)
      have hst := heq hcs.2.1; rw [hf] at hst; dsimp only at hst; rw [hop] at hst; dsimp only at hst
      have hprg' : (cpuTick.run s).2.prg = smbPrg := by rw [cpuTick_prg, hcs.1]
      rw [hst, hs1_eq] at hprg' hq' ⊢
      exact ⟨by change s2.pc = _; rw [hc2.2.1, hc1.2.1, UInt16.add_assoc]; rfl,
        by change s2.a ||| v = _; rw [ha2, hc2.1, hc1.2.1],
        by change setNZ s2.p (s2.a ||| v) = setNZ s.p (s2.a ||| v); rw [hp2],
        hr2, hprg', hc2.2.2.2.1, hc2.2.2.2.2, hq'⟩
  have hstep_iny : ∀ (s : Nes) (hcs : LocalClean s) (hp0 : s.pc ≥ 0x8000) (hp1 : s.pc + 1 ≥ 0x8000),
      romByteAt s.pc = 0xC8 →
      let m := (cpuTick.run s).2
      m.pc = s.pc + 1 ∧ m.a = s.a ∧ m.y = s.y + 1 ∧ m.ram = s.ram ∧ LocalClean m := by
    intro s hcs hp0 hp1 hbo
    obtain ⟨o, s0, hf⟩ : ∃ o s0, fetch.run s = (o, s0) := ⟨_, _, rfl⟩
    have hc1 := fetch_clean_t s hcs.1 hp0 hcs.2.1 hcs.2.2.1; rw [hf] at hc1; dsimp only at hc1
    have hop : opTable[o.toNat]! = (.INY, .imp) := by rw [hc1.1, hbo]; exact extraOp_of_mem_t (by simp [extraOpsT])
    obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet s hcs.2.2.2 (by rw [hf]; dsimp only; rw [hop]; intro hw; cases hw)
    have hst := heq hcs.2.1; rw [hf] at hst; dsimp only at hst; rw [hop] at hst; dsimp only at hst
    have hs1_eq : ((addr .imp).run s0).2 = { (busRead s0 s0.pc).1 with rm := (busRead s0 s0.pc).2 } :=
      rdM_run_eq_t s0 s0.pc
    have hprg' : (cpuTick.run s).2.prg = smbPrg := by rw [cpuTick_prg, hcs.1]
    rw [hst, hs1_eq] at hprg' hq' ⊢
    refine ⟨by change (busRead s0 s0.pc).1.pc = _; rw [busRead_pc, hc1.2.1],
      by change (busRead s0 s0.pc).1.a = _; rw [busRead_a]; have := fetch_run_a s; rw [hf] at this; exact this,
      by change (busRead s0 s0.pc).1.y + 1 = _; rw [busRead_y]; have := fetch_run_y s; rw [hf] at this; rw [this],
      by change (busRead s0 s0.pc).1.ram = _; rw [busRead_ram]; have := fetch_run_ram s; rw [hf] at this; exact this,
      hprg',
      by change (busRead s0 s0.pc).1.frozen = false
         rw [busRead_frozen_ne_t s0 hc1.2.2.2.2 s0.pc (by rw [hc1.2.1]; exact ModeStep.ne_4015_of_ge_8000 hp1)]; exact hc1.2.2.2.1,
      busRead_dmaPending_pres_t s0 hc1.2.2.2.2 s0.pc, hq'⟩
  -- Execute 18 ticks from $819D to $81C5!
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ := ModeStep.step_lda_abr_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 27 (by decide)) (by rw [hpc, show (0x819D : UInt16) + 1 = 0x819E by decide, hwfc]; decide)
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x81A0 := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, _, r2, c2⟩ := ModeStep.step_and_imm n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 30 (by decide))
  have pp2 := hstep_and_p n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 30 (by decide))
  rw [hn2] at p2 a2 r2 c2 pp2; have p2' : n2.pc = 0x81A2 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  have hop3 : opTable[(romByteAt n2.pc).toNat]! = (.BEQ, .rel) := by rw [p2', show romByteAt 0x81A2 = 0xF0 from hb 32 (by decide)]; exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨p3, _, _, _, _, _, r3, c3⟩ := ModeStep.step_branch n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) .BEQ rfl hop3
  rw [hn3] at p3 r3 c3
  have hbc3 : BranchCond .BEQ n2.p = false := by
    dsimp [BranchCond]; rw [pp2, setNZ_Z_iff_zero, a1, hpc, show (0x819D : UInt16) + 1 = 0x819E by decide, hwfc, p1', show romByteAt (0x81A0 + 1) = 0x10 from hb 31 (by decide)]
    exact beq_false_of_ne hstart
  have p3' : n3.pc = 0x81A4 := by rw [hbc3, p2'] at p3; simp only [Bool.false_eq_true, ↓reduceIte] at p3; exact p3.trans (by decide)
  obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
  obtain ⟨p4, a4, _, _, _, r4, c4⟩ := ModeStep.step_lda_abr_ram n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 34 (by decide)) (by rw [p3', show (0x81A4 : UInt16) + 1 = 0x81A5 by decide, hw76a]; decide)
  rw [hn4] at p4 a4 r4 c4; have p4' : n4.pc = 0x81A7 := by rw [p4, p3']; decide
  obtain ⟨n5, hn5⟩ : ∃ x, (cpuTick.run n4).2 = x := ⟨_, rfl⟩
  obtain ⟨p5, a5, _, _, _, r5, c5⟩ := ModeStep.step_and_imm n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hb 37 (by decide))
  have pp5 := hstep_and_p n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hb 37 (by decide))
  rw [hn5] at p5 a5 r5 c5 pp5; have p5' : n5.pc = 0x81A9 := by rw [p5, p4']; decide
  obtain ⟨n6, hn6⟩ : ∃ x, (cpuTick.run n5).2 = x := ⟨_, rfl⟩
  have hop6 : opTable[(romByteAt n5.pc).toNat]! = (.BNE, .rel) := by rw [p5', show romByteAt 0x81A9 = 0xD0 from hb 39 (by decide)]; exact pause_step_ops_cert.2.2
  obtain ⟨p6, _, _, _, _, _, r6, c6⟩ := ModeStep.step_branch n5 c5 (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; decide) .BNE rfl hop6
  rw [hn6] at p6 r6 c6
  have hbc6 : BranchCond .BNE n5.p = false := by
    dsimp [BranchCond]; rw [pp5, setNZ_Z_iff_zero, a4, p3', show (0x81A4 : UInt16) + 1 = 0x81A5 by decide, hw76a, r3, r2, r1, p4', show romByteAt (0x81A7 + 1) = 0x80 from hb 38 (by decide)]
    change (!((n.ram.get! 0x776 &&& 0x80) == 0)) = false; rw [beq_iff_eq.mpr hflag]; rfl
  have p6' : n6.pc = 0x81AB := by rw [hbc6, p5'] at p6; simp only [Bool.false_eq_true, ↓reduceIte] at p6; exact p6.trans (by decide)
  obtain ⟨n7, hn7⟩ : ∃ x, (cpuTick.run n6).2 = x := ⟨_, rfl⟩
  obtain ⟨p7, a7, _, _, _, r7, c7⟩ := ModeStep.step_lda_imm n6 c6 (by rw [p6']; decide) (by rw [p6']; decide) (by rw [p6']; exact hb 41 (by decide))
  rw [hn7] at p7 a7 r7 c7; have p7' : n7.pc = 0x81AD := by rw [p7, p6']; decide
  have ha7 : n7.a = 0x2B := by rw [a7, p6']; exact hb 42 (by decide)
  obtain ⟨n8, hn8⟩ : ∃ x, (cpuTick.run n7).2 = x := ⟨_, rfl⟩
  obtain ⟨p8, _, _, _, _, _, r8, c8⟩ := ModeStep.step_sta_abw_ram n7 c7 (by rw [p7']; decide) (by rw [p7']; decide) (by rw [p7']; decide) (by rw [p7']; decide) (by rw [p7']; exact hb 43 (by decide)) (by rw [p7', show (0x81AD : UInt16) + 1 = 0x81AE by decide, hw77]; decide)
  rw [hn8] at p8 r8 c8; have p8' : n8.pc = 0x81B0 := by rw [p8, p7']; decide
  have hr8_eq : n8.ram = n.ram.set! 0x777 0x2B := by
    rw [r8, p7', show (0x81AD : UInt16) + 1 = 0x81AE by decide, hw77, ha7, r7, r6, r5, r4, r3, r2, r1]; rfl
  have hsz8 : n8.ram.size = 2048 := by rw [hr8_eq, ByteArray.size_set!, hsz]
  obtain ⟨n9, hn9⟩ : ∃ x, (cpuTick.run n8).2 = x := ⟨_, rfl⟩
  obtain ⟨p9, a9, _, _, _, r9, c9⟩ := ModeStep.step_lda_abr_ram n8 c8 (by rw [p8']; decide) (by rw [p8']; decide) (by rw [p8']; decide) (by rw [p8']; decide) (by rw [p8']; exact hb 46 (by decide)) (by rw [p8', show (0x81B0 : UInt16) + 1 = 0x81B1 by decide, hw76b]; decide)
  rw [hn9] at p9 a9 r9 c9; have p9' : n9.pc = 0x81B3 := by rw [p9, p8']; decide
  have ha9 : n9.a = n.ram.get! 0x776 := by
    rw [a9, p8', show (0x81B0 : UInt16) + 1 = 0x81B1 by decide, hw76b, hr8_eq]
    exact ModeStep.ram_get!_set!_ne n.ram hsz 0x777 0x776 0x2B (by omega) (by decide)
  obtain ⟨n10, hn10⟩ : ∃ x, (cpuTick.run n9).2 = x := ⟨_, rfl⟩
  obtain ⟨p10, a10, _, y10, _, r10, c10⟩ := ModeStep.step_tay n9 c9 (by rw [p9']; decide) (by rw [p9']; decide) (by rw [p9']; exact hb 49 (by decide))
  rw [hn10] at p10 a10 y10 r10 c10; have p10' : n10.pc = 0x81B4 := by rw [p10, p9']; decide
  obtain ⟨n11, hn11⟩ : ∃ x, (cpuTick.run n10).2 = x := ⟨_, rfl⟩
  obtain ⟨p11, a11, y11, r11, c11⟩ := hstep_iny n10 c10 (by rw [p10']; decide) (by rw [p10']; decide) (by rw [p10']; exact hb 50 (by decide))
  rw [hn11] at p11 a11 y11 r11 c11; have p11' : n11.pc = 0x81B5 := by rw [p11, p10']; decide
  obtain ⟨n12, hn12⟩ : ∃ x, (cpuTick.run n11).2 = x := ⟨_, rfl⟩
  obtain ⟨p12, a12, _, _, _, _, r12, c12⟩ := ModeStep.step_sty_zpw n11 c11 (by rw [p11']; decide) (by rw [p11']; decide) (by rw [p11']; exact hb 51 (by decide))
  rw [hn12] at p12 a12 r12 c12; have p12' : n12.pc = 0x81B7 := by rw [p12, p11']; decide
  have hr12_eq : n12.ram = (n.ram.set! 0x777 0x2B).set! 0xFA (n.ram.get! 0x776 + 1) := by
    rw [r12, p11', show romByteAt (0x81B5 + 1) = 0xFA from hb 52 (by decide), y11, y10, ha9, r11, r10, r9, hr8_eq]; rfl
  have hsz12 : n12.ram.size = 2048 := by rw [hr12_eq, ByteArray.size_set!, ByteArray.size_set!, hsz]
  obtain ⟨n13, hn13⟩ : ∃ x, (cpuTick.run n12).2 = x := ⟨_, rfl⟩
  obtain ⟨p13, a13, _, r13, c13⟩ := hstep_alu_imm n12 c12 (by rw [p12']; decide) (by rw [p12']; decide) false (by rw [p12']; exact hb 53 (by decide))
  rw [hn13] at p13 a13 r13 c13; have p13' : n13.pc = 0x81B9 := by rw [p13, p12']; decide
  obtain ⟨n14, hn14⟩ : ∃ x, (cpuTick.run n13).2 = x := ⟨_, rfl⟩
  obtain ⟨p14, a14, pp14, r14, c14⟩ := hstep_alu_imm n13 c13 (by rw [p13']; decide) (by rw [p13']; decide) true (by rw [p13']; exact hb 55 (by decide))
  rw [hn14] at p14 a14 pp14 r14 c14; have p14' : n14.pc = 0x81BB := by rw [p14, p13']; decide
  have ha14 : n14.a = ((n.ram.get! 0x776 ^^^ 0x01) ||| 0x80) := by
    simp only [Bool.false_eq_true, ↓reduceIte] at a13 a14
    rw [a14, p13', show romByteAt (0x81B9 + 1) = 0x80 from hb 56 (by decide),
        a13, p12', show romByteAt (0x81B7 + 1) = 0x01 from hb 54 (by decide),
        a12, a11, a10, ha9]
  have hne0 : ((n.ram.get! 0x776 ^^^ 0x01) ||| 0x80) ≠ 0 := by
    have hc' := List.all_eq_true.mp pause_eor_ora_80_cert (n.ram.get! 0x776).toNat (List.mem_range.mpr (n.ram.get! 0x776).toBitVec.isLt)
    rw [ModeStep.toNat_toUInt8] at hc'
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc'; exact hc'.1.1
  obtain ⟨n15, hn15⟩ : ∃ x, (cpuTick.run n14).2 = x := ⟨_, rfl⟩
  have hop15 : opTable[(romByteAt n14.pc).toNat]! = (.BNE, .rel) := by rw [p14', show romByteAt 0x81BB = 0xD0 from hb 57 (by decide)]; exact pause_step_ops_cert.2.2
  obtain ⟨p15, a15, _, _, _, _, r15, c15⟩ := ModeStep.step_branch n14 c14 (by rw [p14']; decide) (by rw [p14']; decide) (by rw [p14']; decide) .BNE rfl hop15
  rw [hn15] at p15 a15 r15 c15
  have hbc15 : BranchCond .BNE n14.p = true := by
    dsimp [BranchCond]; rw [pp14, setNZ_Z_iff_zero, ha14, beq_false_of_ne hne0]; rfl
  have p15' : n15.pc = 0x81C2 := by rw [hbc15, p14', show romByteAt (0x81BB + 1) = 0x05 from hb 58 (by decide)] at p15; exact p15.trans (by decide)
  obtain ⟨n16, hn16⟩ : ∃ x, (cpuTick.run n15).2 = x := ⟨_, rfl⟩
  obtain ⟨p16, _, _, _, _, _, r16, c16⟩ := ModeStep.step_sta_abw_ram n15 c15 (by rw [p15']; decide) (by rw [p15']; decide) (by rw [p15']; decide) (by rw [p15']; decide) (by rw [p15']; exact hb 64 (by decide)) (by rw [p15', show (0x81C2 : UInt16) + 1 = 0x81C3 by decide, hw76c]; decide)
  rw [hn16] at p16 r16 c16
  have hr16_eq : n16.ram = ((n.ram.set! 0x777 0x2B).set! 0xFA (n.ram.get! 0x776 + 1)).set! 0x776
      ((n.ram.get! 0x776 ^^^ 0x01) ||| 0x80) := by
    rw [r16, p15', show (0x81C2 : UInt16) + 1 = 0x81C3 by decide, hw76c, a15, ha14, r15, r14, r13, hr12_eq]; rfl
  have htk : Bounds.tickN 16 n = n16 := by
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4,
        tickN_succ, hn5, tickN_succ, hn6, tickN_succ, hn7, tickN_succ, hn8,
        tickN_succ, hn9, tickN_succ, hn10, tickN_succ, hn11, tickN_succ, hn12,
        tickN_succ, hn13, tickN_succ, hn14, tickN_succ, hn15, tickN_succ, hn16, tickN_zero]
  rw [htk]
  have hsz16 : n16.ram.size = 2048 := by rw [hr16_eq, ByteArray.size_set!, ByteArray.size_set!, ByteArray.size_set!, hsz]
  refine ⟨by rw [p16, p15']; decide, ?_, ?_, ?_, hsz16, c16⟩
  · rw [hr16_eq, ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, ByteArray.size_set!, hsz]) 0x776 0x777 _ (by omega) (by decide),
        ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, hsz]) 0xFA 0x777 _ (by omega) (by decide),
        ModeStep.ram_get!_set!_eq _ hsz 0x777 0x2B (by omega)]
  · rw [hr16_eq, ModeStep.ram_get!_set!_eq _ (by rw [ByteArray.size_set!, ByteArray.size_set!, hsz]) 0x776 _ (by omega)]
  · rw [hr16_eq, ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, ByteArray.size_set!, hsz]) 0x776 0xFA _ (by omega) (by decide),
        ModeStep.ram_get!_set!_eq _ (by rw [ByteArray.size_set!, hsz]) 0xFA _ (by omega)]

/-- **`PauseRoutine` clear timer-flag (`$819D → $81C5`)**: when `GamePauseTimer = 0` and Start
is NOT pressed (`$06FC & 0x10 = 0`), clears bit 7 of `GamePauseStatus ($0776)` and exits at `$81C5`. -/
theorem pauseRoutine_clear_d7_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x819D)
    (hsz : n.ram.size = 2048) (hnostart : n.ram.get! 0x6FC &&& 0x10 = 0) :
    let m := Bounds.tickN 6 n
    m.pc = 0x81C5 ∧ m.ram = n.ram.set! 0x776 (n.ram.get! 0x776 &&& 0x7F) ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_pause_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsl, _⟩, _⟩, _⟩, _⟩, hwfc⟩, _⟩, _⟩, _⟩, hw76d⟩, hw76c⟩
  have hb := fun i (hi : i < 68) => ModeStep.romByteAt_of_slice hsl i hi
  have hstep_and_p : ∀ (s : Nes) (hcs : LocalClean s) (hp0 : s.pc ≥ 0x8000) (hp1 : s.pc + 1 ≥ 0x8000),
      romByteAt s.pc = 0x29 → (cpuTick.run s).2.p = setNZ s.p (s.a &&& romByteAt (s.pc + 1)) := by
    intro s hcs hp0 hp1 hbo
    obtain ⟨o, s0, hf⟩ : ∃ o s0, fetch.run s = (o, s0) := ⟨_, _, rfl⟩
    have hc1 := fetch_clean_t s hcs.1 hp0 hcs.2.1 hcs.2.2.1; rw [hf] at hc1; dsimp only at hc1
    obtain ⟨v, s2, hf2⟩ : ∃ v s2, fetch.run s0 = (v, s2) := ⟨_, _, rfl⟩
    have hc2 := fetch_clean_t s0 hc1.2.2.1 (by rw [hc1.2.1]; exact hp1) hc1.2.2.2.1 hc1.2.2.2.2; rw [hf2] at hc2; dsimp only at hc2
    have hop : opTable[o.toNat]! = (.AND, .imm) := by rw [hc1.1, hbo]; exact extraOp_of_mem_t (by simp [extraOpsT])
    obtain ⟨_, heq⟩ := cpuTick_nmiQuiet s hcs.2.2.2 (by rw [hf]; dsimp only; rw [hop]; intro hw; cases hw)
    have hst := heq hcs.2.1; rw [hf] at hst; dsimp only at hst; rw [hop] at hst; dsimp only at hst
    rw [hst]
    have ha2_1 := fetch_run_a s0; rw [hf2] at ha2_1
    have ha2_2 := fetch_run_a s; rw [hf] at ha2_2
    have ha2 : s2.a = s.a := ha2_1.trans ha2_2
    have hp2_1 := fetch_run_p s0; rw [hf2] at hp2_1
    have hp2_2 := fetch_run_p s; rw [hf] at hp2_2
    have hp2 : s2.p = s.p := hp2_1.trans hp2_2
    have hs1_eq : ((addr .imm).run s0).2 = { s2 with rm := v } := by
      change ((do let z ← fetch; setRm z).run s0).2 = _; rw [StateT.run_bind, bindId, hf2]; rfl
    rw [hs1_eq]; change setNZ s2.p (s2.a &&& v) = _; rw [hp2, ha2, hc2.1, hc1.2.1]
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ := ModeStep.step_lda_abr_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; exact hb 27 (by decide)) (by rw [hpc, show (0x819D : UInt16) + 1 = 0x819E by decide, hwfc]; decide)
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x81A0 := by rw [p1, hpc]; decide
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, _, r2, c2⟩ := ModeStep.step_and_imm n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 30 (by decide))
  have pp2 := hstep_and_p n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 30 (by decide))
  rw [hn2] at p2 a2 r2 c2 pp2; have p2' : n2.pc = 0x81A2 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
  have hop3 : opTable[(romByteAt n2.pc).toNat]! = (.BEQ, .rel) := by rw [p2', show romByteAt 0x81A2 = 0xF0 from hb 32 (by decide)]; exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  obtain ⟨p3, _, _, _, _, _, r3, c3⟩ := ModeStep.step_branch n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) .BEQ rfl hop3
  rw [hn3] at p3 r3 c3
  have hbc3 : BranchCond .BEQ n2.p = true := by
    dsimp [BranchCond]; rw [pp2, setNZ_Z_iff_zero, a1, hpc, show (0x819D : UInt16) + 1 = 0x819E by decide, hwfc, p1', show romByteAt (0x81A0 + 1) = 0x10 from hb 31 (by decide)]
    exact beq_iff_eq.mpr hnostart
  have p3' : n3.pc = 0x81BD := by rw [hbc3, p2', show romByteAt (0x81A2 + 1) = 0x19 from hb 33 (by decide)] at p3; exact p3.trans (by decide)
  obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
  obtain ⟨p4, a4, _, _, _, r4, c4⟩ := ModeStep.step_lda_abr_ram n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; exact hb 59 (by decide)) (by rw [p3', show (0x81BD : UInt16) + 1 = 0x81BE by decide, hw76d]; decide)
  rw [hn4] at p4 a4 r4 c4; have p4' : n4.pc = 0x81C0 := by rw [p4, p3']; decide
  obtain ⟨n5, hn5⟩ : ∃ x, (cpuTick.run n4).2 = x := ⟨_, rfl⟩
  obtain ⟨p5, a5, _, _, _, r5, c5⟩ := ModeStep.step_and_imm n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hb 62 (by decide))
  rw [hn5] at p5 a5 r5 c5; have p5' : n5.pc = 0x81C2 := by rw [p5, p4']; decide
  obtain ⟨p6, _, _, _, _, _, r6, c6⟩ := ModeStep.step_sta_abw_ram n5 c5 (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; decide) (by rw [p5']; exact hb 64 (by decide)) (by rw [p5', show (0x81C2 : UInt16) + 1 = 0x81C3 by decide, hw76c]; decide)
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5, tickN_succ, tickN_zero]
  have hr6_eq : (cpuTick.run n5).2.ram = n.ram.set! 0x776 (n.ram.get! 0x776 &&& 0x7F) := by
    rw [r6, p5', show (0x81C2 : UInt16) + 1 = 0x81C3 by decide, hw76c, a5, p4',
        show romByteAt (0x81C0 + 1) = 0x7F from hb 63 (by decide), a4, p3',
        show (0x81BD : UInt16) + 1 = 0x81BE by decide, hw76d, r5, r4, r3, r2, r1]; rfl
  exact ⟨by rw [p6, p5']; decide, hr6_eq, by rw [hr6_eq, ByteArray.size_set!, hsz], c6⟩

/-- **`PauseRoutine` 44-frame lockout corollary** (bridging `grid-v4`'s pause penalty directly to
`NesMario.cpuTick`). -/
def pauseTimerStep (pt : UInt8) : UInt8 := if pt = 0 then 0 else pt - 1

theorem pauseRoutine_44frame_lockout :
    (∀ j < 43, iterN pauseTimerStep j 0x2B = (43 - j).toUInt8 ∧
               iterN pauseTimerStep j 0x2B ≠ 0) ∧
    iterN pauseTimerStep 43 0x2B = 0 := by
  have hstep : ∀ j ≤ 43, iterN pauseTimerStep j 0x2B = (43 - j).toUInt8 := by
    intro j hj
    induction j with
    | zero => decide
    | succ m ih =>
      rw [iterN_succ_right, ih (by omega)]
      dsimp [pauseTimerStep]
      have hne : (43 - m).toUInt8 ≠ 0 := by
        intro he
        have h1 := congrArg UInt8.toNat he
        have h2 : (43 - m).toUInt8.toNat = 43 - m := Nat.mod_eq_of_lt (by omega)
        change (43 - m).toUInt8.toNat = 0 at h1; omega
      rw [ite_eq_right hne]
      apply UInt8.toNat.inj
      rw [UInt8.toNat_sub_of_le _ 1 (by
        show (1 : UInt8).toNat ≤ (43 - m).toUInt8.toNat
        rw [show (43 - m).toUInt8.toNat = 43 - m from Nat.mod_eq_of_lt (by omega)]; change 1 ≤ _; omega)]
      rw [show (43 - m).toUInt8.toNat = 43 - m from Nat.mod_eq_of_lt (by omega),
          show (43 - (m + 1)).toUInt8.toNat = 43 - (m + 1) from Nat.mod_eq_of_lt (by omega)]
      change (43 - m) - 1 = 43 - (m + 1); omega
  refine ⟨fun j hj => ⟨hstep j (by omega), ?_⟩, ?_⟩
  · rw [hstep j (by omega)]
    intro he
    have h1 := congrArg UInt8.toNat he
    have h2 : (43 - j).toUInt8.toNat = 43 - j := Nat.mod_eq_of_lt (by omega)
    change (43 - j).toUInt8.toNat = 0 at h1; omega
  · rw [hstep 43 (by omega)]; decide

/-! ## Section 4: Endgame Single-Frame Refinement (`DelayToAreaEnd`) -/

private theorem romSlice_endgame_cert :
    ModeStep.romSliceEq 0xD39E [0xEE, 0x46, 0x07, 0x60] && (romWordAt 0xD39F == 0x0746) &&
    ModeStep.romSliceEq 0xD3A5 [0xBD, 0x96, 0x07, 0xD0, 0x05, 0xAD, 0xB1, 0x07, 0xF0, 0xEF, 0x60] &&
    (romWordAt 0xD3A6 == 0x0796) && (romWordAt 0xD3AB == 0x07B1) := by
  native_decide

/-- **`DelayToAreaEnd` (`$D3A5..$D3AF` / `$D39E..$D3A1`)**: exact single-frame `cpuTick` step
proving `StarFlagTaskControl ($0746)` increments by `1` iff `EnemyIntervalTimer,X ($0796 + X) = 0`
and `EventMusicBuffer ($07B1) = 0`. -/
theorem delayToAreaEnd_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD3A5)
    (hsz : n.ram.size = 2048) (hx : n.x.toNat ≤ 6) :
    (n.ram.get! (0x796 + n.x.toNat) ≠ 0 →
      let m := Bounds.tickN 2 n
      m.pc = 0xD3AF ∧ m.ram = n.ram ∧ LocalClean m) ∧
    (n.ram.get! (0x796 + n.x.toNat) = 0 → n.ram.get! 0x7B1 ≠ 0 →
      let m := Bounds.tickN 4 n
      m.pc = 0xD3AF ∧ m.ram = n.ram ∧ LocalClean m) ∧
    (n.ram.get! (0x796 + n.x.toNat) = 0 → n.ram.get! 0x7B1 = 0 →
      let m := Bounds.tickN 5 n
      m.pc = 0xD3A1 ∧ m.ram = n.ram.set! 0x746 (n.ram.get! 0x746 + 1) ∧
      m.ram.size = 2048 ∧ LocalClean m) := by
  have hs := romSlice_endgame_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  have hslI := hs.1.1.1.1; have hw46 := hs.1.1.1.2
  have hslD := hs.1.1.2; have hw96 := hs.1.2; have hwb1 := hs.2
  have hbD := fun i (hi : i < 11) => ModeStep.romByteAt_of_slice hslD i hi
  have hlt_a : romWordAt (n.pc + 1) + n.x.toUInt16 < 0x2000 := by
    rw [hpc, show (0xD3A5 : UInt16) + 1 = 0xD3A6 by decide, hw96]
    apply UInt16.lt_iff_toNat_lt.mpr; rw [UInt16.toNat_add, UInt8.toNat_toUInt16]
    change (0x0796 + n.x.toNat) % 65536 < 0x2000; omega
  have hidx : ((romWordAt (n.pc + 1) + n.x.toUInt16) &&& 0x7FF).toNat = 0x796 + n.x.toNat := by
    rw [hpc, show (0xD3A5 : UInt16) + 1 = 0xD3A6 by decide, hw96, UInt16.toNat_and, UInt16.toNat_add, UInt8.toNat_toUInt16]
    change ((0x0796 + n.x.toNat) % 65536) &&& (2 ^ 11 - 1) = 0x796 + n.x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod _ 11]; omega
  have hlda_b1_p : ∀ (s : Nes) (hcs : LocalClean s) (hps : s.pc = 0xD3AA),
      (cpuTick.run s).2.p = setNZ s.p (s.ram.get! 0x7B1) := fun s hcs hps => by
    obtain ⟨o, s0, hf⟩ : ∃ o s0, fetch.run s = (o, s0) := ⟨_, _, rfl⟩
    have h1 := fetch_clean_t s hcs.1 (by rw [hps]; decide) hcs.2.1 hcs.2.2.1; rw [hf] at h1; dsimp only at h1
    have hop : opTable[o.toNat]! = (.LDA, .abr) := by
      rw [h1.1, hps, show romByteAt 0xD3AA = 0xAD from hbD 5 (by decide)]; exact extraOp_of_mem_t (by simp [extraOpsT])
    obtain ⟨_, heq⟩ := cpuTick_nmiQuiet s hcs.2.2.2 (by rw [hf]; dsimp only; rw [hop]; intro hw; cases hw)
    have hst := heq hcs.2.1; rw [hf] at hst; dsimp only at hst; rw [hop] at hst; dsimp only at hst
    rw [hst]; change setNZ ((addr .abr).run s0).2.p ((addr .abr).run s0).2.rm = _
    have hs0 : s0 = (fetch.run s).2 := by rw [hf]
    rw [hs0, addr_run_p, fetch_run_p]
    have hbind : addr .abr = (addr .abw >>= fun _ => do let a ← getTa; rdM a) := rfl
    rw [hbind, StateT.run_bind, bindId]
    have hta := postFetch_addr_abw_ta s hcs.1 (by rw [hps]; decide) (by rw [hps]; decide)
    have hr_e : ((addr .abw).run (fetch.run s).2).2.ram = s.ram := by rw [addr_run_ram, fetch_run_ram]
    dsimp [getTa, rdM, setRm]; change setNZ _ (busRead _ _).2 = _
    rw [hta, hps, show (0xD3AA : UInt16) + 1 = 0xD3AB by decide, hwb1, busRead_ram_val _ _ (by decide), hr_e]; rfl
  obtain ⟨n1, hn1⟩ : ∃ x, (cpuTick.run n).2 = x := ⟨_, rfl⟩
  obtain ⟨p1, _, _, _, pp1, r1, c1⟩ :=
    step_lda_axr_ram_t n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact hbD 0 (by decide)) hlt_a
      (by rw [hpc, show (0xD3A5 : UInt16) + 1 = 0xD3A6 by decide, hw96]; decide)
  rw [hn1] at p1 pp1 r1 c1; have p1' : n1.pc = 0xD3A8 := by rw [p1, hpc]; decide
  rw [hidx] at pp1
  obtain ⟨n2, hn2⟩ : ∃ x, (cpuTick.run n1).2 = x := ⟨_, rfl⟩
  have hop2 : opTable[(romByteAt n1.pc).toNat]! = (.BNE, .rel) := by
    rw [p1', show romByteAt 0xD3A8 = 0xD0 from hbD 3 (by decide)]; exact pause_step_ops_cert.2.2
  obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_branch n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide) .BNE rfl hop2
  rw [hn2] at p2 r2 c2
  refine ⟨fun hnz => ?_, fun hz hbnz => ?_, fun hz hbz => ?_⟩
  · have hbc : BranchCond .BNE n1.p = true := by dsimp [BranchCond]; rw [pp1, setNZ_Z_iff_zero, beq_false_of_ne hnz]; rfl
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_zero]
    rw [hbc, p1', show romByteAt (0xD3A8 + 1) = 0x05 from hbD 4 (by decide)] at p2
    exact ⟨p2.trans (by decide), r2.trans r1, c2⟩
  · have hbc : BranchCond .BNE n1.p = false := by dsimp [BranchCond]; rw [pp1, setNZ_Z_iff_zero, beq_iff_eq.mpr hz]; rfl
    have p2' : n2.pc = 0xD3AA := by rw [hbc, p1'] at p2; simp only [Bool.false_eq_true, ↓reduceIte] at p2; exact p2.trans (by decide)
    obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
    obtain ⟨p3, _, _, _, _, r3, c3⟩ :=
      ModeStep.step_lda_abr_ram n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
        (by rw [p2']; exact hbD 5 (by decide)) (by rw [p2', show (0xD3AA : UInt16) + 1 = 0xD3AB by decide, hwb1]; decide)
    have pp3 := hlda_b1_p n2 c2 p2'
    rw [hn3] at p3 r3 c3 pp3; have p3' : n3.pc = 0xD3AD := by rw [p3, p2']; decide
    have hop4 : opTable[(romByteAt n3.pc).toNat]! = (.BEQ, .rel) := by
      rw [p3', show romByteAt 0xD3AD = 0xF0 from hbD 8 (by decide)]; exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
    obtain ⟨p4, _, _, _, _, _, r4, c4⟩ :=
      ModeStep.step_branch n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide) .BEQ rfl hop4
    have hbc4 : BranchCond .BEQ n3.p = false := by
      dsimp [BranchCond]; rw [pp3, r2, r1, setNZ_Z_iff_zero, beq_false_of_ne hbnz]
    rw [hbc4, p3'] at p4; simp only [Bool.false_eq_true, ↓reduceIte] at p4
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, tickN_zero]
    exact ⟨p4.trans (by decide), r4.trans (r3.trans (r2.trans r1)), c4⟩
  · have hbc : BranchCond .BNE n1.p = false := by dsimp [BranchCond]; rw [pp1, setNZ_Z_iff_zero, beq_iff_eq.mpr hz]; rfl
    have p2' : n2.pc = 0xD3AA := by rw [hbc, p1'] at p2; simp only [Bool.false_eq_true, ↓reduceIte] at p2; exact p2.trans (by decide)
    obtain ⟨n3, hn3⟩ : ∃ x, (cpuTick.run n2).2 = x := ⟨_, rfl⟩
    obtain ⟨p3, _, _, _, _, r3, c3⟩ :=
      ModeStep.step_lda_abr_ram n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
        (by rw [p2']; exact hbD 5 (by decide)) (by rw [p2', show (0xD3AA : UInt16) + 1 = 0xD3AB by decide, hwb1]; decide)
    have pp3 := hlda_b1_p n2 c2 p2'
    rw [hn3] at p3 r3 c3 pp3; have p3' : n3.pc = 0xD3AD := by rw [p3, p2']; decide
    have hop4 : opTable[(romByteAt n3.pc).toNat]! = (.BEQ, .rel) := by
      rw [p3', show romByteAt 0xD3AD = 0xF0 from hbD 8 (by decide)]; exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
    obtain ⟨n4, hn4⟩ : ∃ x, (cpuTick.run n3).2 = x := ⟨_, rfl⟩
    obtain ⟨p4, _, _, _, _, _, r4, c4⟩ :=
      ModeStep.step_branch n3 c3 (by rw [p3']; decide) (by rw [p3']; decide) (by rw [p3']; decide) .BEQ rfl hop4
    rw [hn4] at p4 r4 c4
    have hbc4 : BranchCond .BEQ n3.p = true := by
      dsimp [BranchCond]; rw [pp3, r2, r1, setNZ_Z_iff_zero, beq_iff_eq.mpr hbz]
    have p4' : n4.pc = 0xD39E := by
      rw [hbc4, p3', show romByteAt (0xD3AD + 1) = 0xEF from hbD 9 (by decide)] at p4; exact p4.trans (by decide)
    obtain ⟨p5, _, _, _, _, r5, c5⟩ :=
      ModeStep.step_inc_abr_ram n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; decide)
        (by rw [r4, r3, r2, r1, hsz]) (by rw [p4']; exact ModeStep.romByteAt_of_slice hslI 0 (by decide))
        (by rw [p4', show (0xD39E : UInt16) + 1 = 0xD39F by decide, hw46]; decide)
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, tickN_zero]
    rw [p4', show (0xD39E : UInt16) + 1 = 0xD39F by decide, hw46, r4, r3, r2, r1] at r5
    exact ⟨by rw [p5, p4']; decide, r5, by rw [r5, ByteArray.size_set!, hsz], c5⟩

end NesMario.Proofs

#print axioms NesMario.Proofs.decTimersLoop_exec
#print axioms NesMario.Proofs.decTimers_reload_exec
#print axioms NesMario.Proofs.decTimers_step_exec
#print axioms NesMario.Proofs.itc_21frame_period
#print axioms NesMario.Proofs.pauseRoutine_start_toggle_exec
#print axioms NesMario.Proofs.pauseRoutine_clear_d7_exec
#print axioms NesMario.Proofs.pauseRoutine_44frame_lockout
#print axioms NesMario.Proofs.delayToAreaEnd_exec
