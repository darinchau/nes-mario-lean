import NesMario.Endgame.Room42Cert

/-!
  `NesMario/Endgame/Room42Bridge.lean` — Eliminating `W6` from the 4-2 Warp Room (`f = 7246..7722`):

  1. **`warpChamber_from_7642_ge_80`**: Unconditional proof (all `256` controller bytes, zero `W6`,
     zero beam cap, zero `optA` boundary lemmas) that from `entry7642` (after `f = 7642`, `396` frames
     elapsed from room entry), reaching `warpPipeGoal` (`yhi = 1, y = 128, state = 0, x24 ≤ 208127`)
     takes `≥ 80` frames.
     Uses a single `safeFrontier 33 = []` certificate (`native_decide`, peak `292`, empty at `dt = 33`)
     whose complement `safeExitP` is unconditionally closed under `stepWarp`:
     - **Case A**: `warpPipeX24Max < runMonoL (79 - k) s.x24 (v0Of s) 40 456` (preserved forever by `runMonoL_step_ge`).
     - **Case B**: mid-shaft drop (`state = 2, vfd = 0x90, yhi = 1, 37 ≤ y < 128, x24 < 250880,
       0 ≤ s8 s.vy, -24*256 ≤ v0Of s, 2 ≤ k`, `warpPipeX24Max < runMonoLDrop ...`). Cannot land on
       `r02` roof or `col 62` wall (`stepWarp_state2_step_safe`); crossing `x24 ≥ 250880` or `y ≥ 128`
       transitions straight into Case A!
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace NesMario.Endgame.Room42Bridge

open NesMario
open NesMario.Endgame
open NesMario.Endgame.Vertical
open NesMario.Endgame.Room42Warp
open NesMario.Endgame.FinalRoomCert
open NesMario.Endgame.Room42Cert

/-! ### 1. Pure Velocity & `runMonoL` / `runMonoLDrop` Helpers -/

def v0Of (s : FState) : Int :=
  if 0 ≤ s8 s.vx then 0 else s8 s.vx * 256 + s.xmf.toNat

private theorem s8_b8_band {z : Int} (h1 : -128 ≤ z) (h2 : z ≤ 127) : s8 (b8 z) = z := by
  unfold s8 b8
  by_cases hz : 0 ≤ z
  · have hm : z % 256 = z := by omega
    rw [hm]
    have htn : (UInt8.ofNat z.toNat).toNat = z.toNat := by change z.toNat % 256 = z.toNat; omega
    rw [htn]; split <;> omega
  · have hm : z % 256 = z + 256 := by omega
    rw [hm]
    have htn : (UInt8.ofNat (z + 256).toNat).toNat = (z + 256).toNat := by
      change (z + 256).toNat % 256 = (z + 256).toNat; omega
    rw [htn]; split <;> omega

private theorem v0Of_nonpos (s : FState) : v0Of s ≤ 0 := by
  unfold v0Of; have := s.xmf.toNat_lt; split <;> omega

private theorem v0Of_canon (s : FState) : v0Of (canonFinal s) = v0Of s := by
  unfold canonFinal v0Of
  by_cases h0 : s.state = 0
  · simp [h0]
  · by_cases h2 : s.state = 2 ∨ 0 ≤ s8 s.vy <;> simp [h0, h2]

private theorem x24_canon (s : FState) : (canonFinal s).x24 = s.x24 := by
  unfold canonFinal
  by_cases h0 : s.state = 0
  · simp [h0]
  · by_cases h2 : s.state = 2 ∨ 0 ≤ s8 s.vy <;> simp [h0, h2]

private theorem velStepMonoL_mono {v1 v2 cap : Int} {add : Nat} (hv : v1 ≤ v2) :
    velStepMonoL v1 cap add ≤ velStepMonoL v2 cap add := by
  unfold velStepMonoL; split <;> split <;> omega

private theorem velStepMonoL_nonpos {v cap : Int} {add : Nat} (hcap : 0 ≤ cap) (hv : v ≤ 0) :
    velStepMonoL v cap add ≤ 0 := by
  unfold velStepMonoL; split <;> omega

private theorem runMonoL_mono : ∀ (k : Nat) {x1 x2 v1 v2 : Int} {cap add : Nat},
    x1 ≤ x2 → v1 ≤ v2 → runMonoL k x1 v1 cap add ≤ runMonoL k x2 v2 cap add
  | 0, _, _, _, _, _, _, hx, _ => hx
  | k + 1, x1, x2, v1, v2, cap, add, hx, hv => by
    unfold runMonoL
    have hv' := velStepMonoL_mono (cap := cap) (add := add) hv
    have hdiv : velStepMonoL v1 cap add / 256 ≤ velStepMonoL v2 cap add / 256 :=
      Int.ediv_le_ediv (by decide : (0 : Int) < 256) hv'
    exact runMonoL_mono k (by omega) hv'

private theorem runMonoL_le_x : ∀ (k : Nat) {x v : Int} {cap add : Nat},
    v ≤ 0 → runMonoL k x v cap add ≤ x
  | 0, _, _, _, _, _ => Int.le_refl _
  | k + 1, x, v, cap, add, hv => by
    unfold runMonoL
    have hv' : velStepMonoL v (cap : Int) add ≤ 0 := velStepMonoL_nonpos (Int.natCast_nonneg cap) hv
    have hdiv : velStepMonoL v (cap : Int) add / 256 ≤ 0 := by omega
    have ih := runMonoL_le_x k (x := x + 16 * (velStepMonoL v (cap : Int) add / 256))
      (v := velStepMonoL v (cap : Int) add) (cap := cap) (add := add) hv'
    exact Int.le_trans ih (by omega)

private theorem runMonoLDrop_zero_eq : ∀ (k : Nat) (x v : Int) (addAir : Nat),
    runMonoLDrop k x v 0 addAir = runMonoL k x v 40 456
  | 0, _, _, _ => rfl
  | k + 1, x, v, addAir => by
    unfold runMonoLDrop runMonoL; simp only [Nat.lt_irrefl, false_and, ↓reduceIte, Nat.zero_sub]
    exact runMonoLDrop_zero_eq k _ _ addAir

private theorem runMonoLDrop_mono : ∀ (k : Nat) {x1 x2 v1 v2 : Int} {d addAir : Nat},
    addAir ≤ 456 → x1 ≤ x2 → v1 ≤ v2 →
    runMonoLDrop k x1 v1 d addAir ≤ runMonoLDrop k x2 v2 d addAir
  | 0, _, _, _, _, _, _, _, hx, _ => hx
  | k + 1, x1, x2, v1, v2, d, addAir, ha, hx, hv => by
    unfold runMonoLDrop
    have hv' : velStepMonoL v1 (if 0 < d ∧ -24 * 256 ≤ v1 then 24 else 40)
                 (if 0 < d ∧ -24 * 256 ≤ v1 then addAir else 456) ≤
               velStepMonoL v2 (if 0 < d ∧ -24 * 256 ≤ v2 then 24 else 40)
                 (if 0 < d ∧ -24 * 256 ≤ v2 then addAir else 456) := by
      unfold velStepMonoL; split <;> split <;> split <;> split <;> omega
    exact runMonoLDrop_mono k ha (by omega) hv'

private theorem runMonoLDrop_le_x : ∀ (k : Nat) {x v : Int} {d addAir : Nat},
    v ≤ 0 → runMonoLDrop k x v d addAir ≤ x
  | 0, _, _, _, _, _ => Int.le_refl _
  | k + 1, x, v, d, addAir, hv => by
    unfold runMonoLDrop
    have hv' : velStepMonoL v (if 0 < d ∧ -24 * 256 ≤ v then 24 else 40)
        (if 0 < d ∧ -24 * 256 ≤ v then addAir else 456) ≤ 0 := by
      apply velStepMonoL_nonpos _ hv; split <;> omega
    have hdiv : velStepMonoL v (if 0 < d ∧ -24 * 256 ≤ v then 24 else 40)
        (if 0 < d ∧ -24 * 256 ≤ v then addAir else 456) / 256 ≤ 0 := by omega
    have ih := runMonoLDrop_le_x k
      (x := x + 16 * (velStepMonoL v (if 0 < d ∧ -24 * 256 ≤ v then 24 else 40)
        (if 0 < d ∧ -24 * 256 ≤ v then addAir else 456) / 256)) (d := d - 1) (addAir := addAir) hv'
    exact Int.le_trans ih (by omega)

/-! ### 2. `stepWarp` Velocity Lower Bound & `runMonoL` / `state = 2` Safety -/

private theorem stepWarp_v_step_ge' (s : FState) (p : Nat) (hinv : WarpInv s)
    (capMax : Int) (addMax : Nat)
    (hcap0 : 0 ≤ capMax) (hcap_le : capMax ≤ 40) (hadd_le : addMax ≤ 456)
    (hsp_cap : -capMax ≤ s8 s.vx)
    (hphys : ∀ (vj_st lr rtmr0 ab : Nat), (s.state ≠ 0 → vj_st = s.state) →
      (s.state = 0 → vj_st = 0 ∨ vj_st = 1) →
      capR (xPhysIdx vj_st lr s.md (s8 s.vx).natAbs s.rspd ab rtmr0).1 ≤ capMax ∧
      (if s.facing = s.md then fric (xPhysIdx vj_st lr s.md (s8 s.vx).natAbs s.rspd ab rtmr0).2
       else 2 * fric (xPhysIdx vj_st lr s.md (s8 s.vx).natAbs s.rspd ab rtmr0).2) ≤ addMax) :
    let s' := stepWarp s p
    let v1 := velStepMonoL (v0Of s) capMax addMax
    v1 ≤ 0 ∧ v1 ≤ s8 s'.vx * 256 + s'.xmf.toNat ∧
    v1 ≤ v0Of s' ∧
    (s.x24 : Int) + 16 * (v1 / 256) ≤ (s'.x24 : Int) := by
  have hlo := hinv.1.2.1; have hhi := hinv.1.2.2.1
  have hv0_np : v0Of s ≤ 0 := v0Of_nonpos s
  have hv1_np : velStepMonoL (v0Of s) capMax addMax ≤ 0 := velStepMonoL_nonpos hcap0 hv0_np
  unfold stepWarp; dsimp only
  let pv0 : VState :=
    ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
     p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
  let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
  let vj := if pji then initJump pv0 else pv0
  let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
  let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
  let maxR := capR yi
  let add := if s.facing = s.md then fric zi else 2 * fric zi
  let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
  let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
  have hst_ne : s.state ≠ 0 → vj.state = s.state := by intro hne; dsimp [vj, pji, pv0]; simp [hne]
  have hst_0 : s.state = 0 → vj.state = 0 ∨ vj.state = 1 := by
    intro h0; dsimp only [vj]
    by_cases hj : pji
    · right; rw [ite_eq_left hj, initJump_state]
    · left; rw [ite_eq_right hj]; exact h0
  obtain ⟨hc_le, ha_le⟩ := hphys vj.state lr rtmr0 (p &&& 0xC0) hst_ne hst_0
  have hvx1 := vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
  have hvx1_ge : v0Of s ≤ (if 0 ≤ s8 vx1t.1 then (0 : Int) else s8 vx1t.1 * 256 + vx1t.2.1.toNat) := by
    rcases hvx1.2.2 with ⟨hv, hm⟩ | ⟨hv, hm⟩
    · rw [hv, hm]; exact Int.le_refl _
    · rw [hv, hm]
      have h00 : (if 0 ≤ s8 0 then (0 : Int) else s8 0 * 256 + (0 : UInt8).toNat) = 0 := by decide
      rw [h00]; exact hv0_np
  have hsp1_cap : -capMax ≤ s8 vx1t.1 := by
    rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
    · rw [hv]; exact hsp_cap
    · rw [hv, show s8 0 = 0 by decide]; omega
  have hmaxB := capR_bounds yi
  have hh := horizStep_ge_monoL vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
    capMax addMax ha_le hadd_le (by omega) hmaxB.1 hmaxB.2 hc_le hcap0 (UInt8.toNat_lt _) hvx1.1 hvx1.2.1 hsp1_cap
  have hv2_ge : velStepMonoL (v0Of s) capMax addMax ≤ sp2t.1 * 256 + sp2t.2 :=
    Int.le_trans (velStepMonoL_mono hvx1_ge) hh.1
  have hmf2_lt : sp2t.2 < 256 := by
    dsimp only [sp2t]; unfold horizStep
    split
    · split
      · exact Nat.mod_lt _ (by decide)
      · split
        · exact Nat.mod_lt _ (by decide)
        · exact UInt8.toNat_lt _
    · exact UInt8.toNat_lt _
  have hs8_vx2 : s8 (b8 sp2t.1) = sp2t.1 :=
    s8_b8_band (Int.le_trans (by decide) hh.2.1) (Int.le_trans hh.2.2 (by decide))
  have hmf2_eq : (UInt8.ofNat sp2t.2).toNat = sp2t.2 := by change sp2t.2 % 256 = sp2t.2; omega
  have hv2_full : velStepMonoL (v0Of s) capMax addMax ≤ s8 (b8 sp2t.1) * 256 + (UInt8.ofNat sp2t.2).toNat := by
    rw [hs8_vx2, hmf2_eq]; exact hv2_ge
  have hx_ge : (s.x24 : Int) + 16 * (velStepMonoL (v0Of s) capMax addMax / 256) ≤
      (((s.x24 : Int) + 16 * sp2t.1).toNat : Int) := by omega
  have h_col_v : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
      {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat} {x24' : Nat} {v1 : Int},
      v1 ≤ 0 → v1 ≤ s8 vx2 * 256 + xmf2.toNat → (s.x24 : Int) + 16 * (v1 / 256) ≤ x24' →
      let t := if c1 then if c2 then (y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
               else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
               else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
      v1 ≤ 0 ∧ v1 ≤ s8 t.2.2.2.2.1 * 256 + t.2.2.2.2.2.1.toNat ∧
        v1 ≤ (if 0 ≤ s8 t.2.2.2.2.1 then 0 else s8 t.2.2.2.2.1 * 256 + t.2.2.2.2.2.1.toNat) ∧
        (s.x24 : Int) + 16 * (v1 / 256) ≤ x24' := by
    intro c1 c2 _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3
    by_cases hc1 : c1
    · by_cases hc2 : c2
      · simp only [hc1, hc2, ↓reduceIte]
        exact ⟨h1, h2, by split; exact h1; exact h2, h3⟩
      · simp only [hc1, hc2, ↓reduceIte]
        have h00 : s8 0 * 256 + (0 : UInt8).toNat = 0 := by decide
        have hs0 : (0 ≤ s8 0) := by decide
        refine ⟨h1, by rw [h00]; exact h1, by simp [hs0, h1], h3⟩
    · simp only [hc1, ↓reduceIte]
      exact ⟨h1, h2, by split; exact h1; exact h2, h3⟩
  exact h_col_v hv1_np hv2_full hx_ge

private theorem horizStep_nonneg_of_big (vj_st lr lrA : Nat) (sp1 : Int) (mf1 : Nat) (maxR : Int) (add : Nat)
    (hsp1 : 2 ≤ sp1) (hadd : add ≤ 456) (hmax0 : 0 ≤ maxR) (hmf : mf1 < 256) :
    0 ≤ (horizStep vj_st lr lrA sp1 mf1 maxR add).1 := by
  have hdiv : add / 256 ≤ 1 := by omega
  have hmod : add % 256 ≤ 255 := Nat.lt_succ_iff.mp (Nat.mod_lt add (by decide))
  unfold horizStep
  by_cases hrun : vj_st = 0 ∨ lr ≠ 0
  · simp only [hrun, ↓reduceIte]
    by_cases hA : lrA &&& 1 ≠ 0 ∨ (lrA = 0 ∧ sp1 < 0)
    · simp only [hA, ↓reduceIte]
      by_cases hsp : maxR ≤ sp1 + ((mf1 + add) / 256 : Nat) <;> simp only [hsp, ↓reduceIte] <;> omega
    · simp only [hA, ↓reduceIte]
      by_cases hB : lrA &&& 2 ≠ 0 ∨ (lrA = 0 ∧ 0 < sp1)
      · simp only [hB, ↓reduceIte]
        by_cases hneg : add % 256 > mf1
        · simp only [hneg, ↓reduceIte]
          by_cases hsp : sp1 - ((add / 256 : Nat) : Int) - 1 < -maxR <;> simp only [hsp, ↓reduceIte] <;> omega
        · simp only [hneg, ↓reduceIte]
          by_cases hsp : sp1 - ((add / 256 : Nat) : Int) - 0 < -maxR <;> simp only [hsp, ↓reduceIte] <;> omega
      · simp only [hB, ↓reduceIte]; omega
  · simp only [hrun, ↓reduceIte]; omega

private theorem stepWarp_vx_nonneg_of_x_inc (s : FState) (p : Nat) (hinv : WarpInv s)
    (hinc : s.x24 < (stepWarp s p).x24) : 0 ≤ s8 (stepWarp s p).vx := by
  have hlo := hinv.1.2.1; have hhi := hinv.1.2.2.1
  let pv0 : VState :=
    ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
     p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
  let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
  let vj := if pji then initJump pv0 else pv0
  let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
  let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
  let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
  let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat
    (capR yi) (if s.facing = s.md then fric zi else 2 * fric zi)
  have hcap := capR_bounds yi
  have hvx1 := vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
  have hband := horizStep_band vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat
    (capR yi) (if s.facing = s.md then fric zi else 2 * fric zi) hcap.1 hcap.2 hvx1.1 hvx1.2.1
  have hs8_vx2 : s8 (b8 sp2t.1) = sp2t.1 :=
    s8_b8_band (Int.le_trans (by decide) hband.1) (Int.le_trans hband.2 (by decide))
  have hx_eq : (stepWarp s p).x24 = ((s.x24 : Int) + 16 * sp2t.1).toNat := rfl
  have h_col_nn : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
      {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
      0 ≤ s8 vx2 →
      let t := if c1 then if c2 then (y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
               else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
               else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
      0 ≤ s8 t.2.2.2.2.1 := by
    intro c1 c2 _ _ _ _ _ _ _ _ _ hnn
    by_cases hc1 : c1
    · by_cases hc2 : c2
      · simp [hc1, hc2, hnn]
      · simp only [hc1, hc2, ↓reduceIte]; decide
    · simp [hc1, hnn]
  unfold stepWarp; dsimp only
  exact h_col_nn (by rw [hs8_vx2]; omega)

private theorem stepWarp_rspd_of_ne0 (s : FState) (p : Nat) (hne : s.state ≠ 0) :
    (stepWarp s p).rspd = s.rspd := by
  unfold stepWarp; dsimp only
  have hpji : ¬(s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1) := by
    simp [hne]
  simp only [hpji, ↓reduceIte]
  have hvx_r : ∀ (st lr md xabs : Nat) (rspd : Bool) (vx xmf : UInt8) (fac p' : Nat),
      st ≠ 0 → (vx1Step st lr md xabs rspd vx xmf fac p').2.2.2.1 = rspd := by
    intros st lr md xabs rspd vx xmf fac p' hne'; unfold vx1Step; simp [hne']
  exact hvx_r _ _ _ _ _ _ _ _ _ hne

private theorem stepWarp_state2_ge_drop1 (s : FState) (p : Nat) (hinv : WarpInv s)
    (hst2 : s.state = 2) (hv_lo : -24 * 256 ≤ v0Of s) :
    let aa := if s.rspd then 416 else 304
    let v1 := velStepMonoL (v0Of s) 24 aa
    v1 ≤ 0 ∧ -24 * 256 ≤ v1 ∧ v1 ≤ v0Of (stepWarp s p) ∧
    (s.x24 : Int) + 16 * (v1 / 256) ≤ ((stepWarp s p).x24 : Int) := by
  let aa := if s.rspd then 416 else 304
  have haa_le : aa ≤ 456 := by dsimp [aa]; cases s.rspd <;> decide
  have hv_ge24 : -24 ≤ s8 s.vx := by unfold v0Of at hv_lo; have := s.xmf.toNat_lt; split at hv_lo <;> omega
  by_cases hbig : 25 ≤ s8 s.vx
  · have hv0_eq : v0Of s = 0 := by unfold v0Of; rw [ite_eq_left (by omega)]
    have hv1_eq : velStepMonoL (v0Of s) 24 aa = -(aa : Int) := by
      rw [hv0_eq]; dsimp [aa]; cases s.rspd <;> decide
    have hlo := hinv.1.2.1; have hhi := hinv.1.2.2.1
    let pv0 : VState :=
      ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
       p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
    let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
    let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
    let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
    let vj := if pji then initJump pv0 else pv0
    let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
    let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
    let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
    let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat
      (capR yi) (if s.facing = s.md then fric zi else 2 * fric zi)
    have hvst : vj.state = 2 := by dsimp [vj, pji, pv0]; simp [hst2]
    have hv1eq : vx1t.1 = s.vx := by dsimp [vx1t]; unfold vx1Step; simp [hvst]
    have hadd_le : (if s.facing = s.md then fric zi else 2 * fric zi) ≤ 456 := by
      have hf228 : fric zi ≤ 228 := by dsimp only [zi]; unfold fric; split <;> omega
      by_cases hfm : s.facing = s.md
      · rw [ite_eq_left hfm]; omega
      · rw [ite_eq_right hfm]; omega
    have hcapB := capR_bounds yi
    have hsp2_nn : 0 ≤ sp2t.1 :=
      horizStep_nonneg_of_big vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat (capR yi)
        (if s.facing = s.md then fric zi else 2 * fric zi) (by rw [hv1eq]; omega) hadd_le hcapB.1 (UInt8.toNat_lt _)
    have hvx1 := vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
    have hband := horizStep_band vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat
      (capR yi) (if s.facing = s.md then fric zi else 2 * fric zi) hcapB.1 hcapB.2 hvx1.1 hvx1.2.1
    have hs8_eq : s8 (b8 sp2t.1) = sp2t.1 :=
      s8_b8_band (Int.le_trans (by decide) hband.1) (Int.le_trans hband.2 (by decide))
    have hx_ge_s : (s.x24 : Int) ≤ ((stepWarp s p).x24 : Int) := by
      have hx_eq : (stepWarp s p).x24 = ((s.x24 : Int) + 16 * sp2t.1).toNat := rfl
      rw [hx_eq]; omega
    have hv0_nn : 0 ≤ s8 (stepWarp s p).vx := by
      have h_col_nn : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
          {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
          0 ≤ s8 vx2 →
          0 ≤ s8 (if c1 then if c2 then (y &&& 0xF0, (0 : UInt8), (0 : UInt8), 0, vx2, xmf2, 0xFF)
                  else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
                  else (y, vy, ymf, st2, vx2, xmf2, 0xFF)).2.2.2.2.1 := by
        intro c1 c2 _ _ _ _ _ _ _ _ _ hnn
        by_cases hc1 : c1
        · by_cases hc2 : c2
          · simp [hc1, hc2, hnn]
          · simp only [hc1, hc2, ↓reduceIte]; decide
        · simp [hc1, hnn]
      unfold stepWarp; dsimp only
      exact h_col_nn (by rw [hs8_eq]; exact hsp2_nn)
    have hv0_ge0 : v0Of (stepWarp s p) = 0 := by unfold v0Of; rw [ite_eq_left hv0_nn]
    dsimp only; rw [hv1_eq, hv0_ge0]
    refine ⟨by omega, by dsimp [aa]; cases s.rspd <;> decide, by omega, ?_⟩
    have : -(aa : Int) / 256 ≤ 0 := by dsimp [aa]; cases s.rspd <;> decide
    omega
  · have hxabs : (s8 s.vx).natAbs < 0x19 := by omega
    have h := stepWarp_v_step_ge' s p hinv 24 aa (by decide) (by decide) haa_le hv_ge24
      (fun vj_st lr rtmr0 ab hst_ne _ => by
        have hvj : vj_st = 2 := by rw [hst_ne (by omega), hst2]
        rw [hvj]; unfold xPhysIdx
        have hlt25 : ¬((s8 s.vx).natAbs ≥ 0x19) := by omega
        have hlt33 : ¬((s8 s.vx).natAbs ≥ 0x21) := by omega
        simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, hlt25, hlt33, or_false]
        refine ⟨by show capR 1 ≤ 24; decide, ?_⟩
        dsimp [aa]; cases s.rspd <;> by_cases hf : s.facing = s.md <;> simp [hf, fric] <;> decide)
    dsimp only at h
    have hv1_lo : -24 * 256 ≤ velStepMonoL (v0Of s) 24 aa := by unfold velStepMonoL; split <;> omega
    exact ⟨h.1, hv1_lo, h.2.2.1, h.2.2.2⟩

theorem runMonoL_step_ge (s : FState) (p dt : Nat) (hinv : WarpInv s) (hdt : dt < 79) :
    runMonoL (79 - dt) s.x24 (v0Of s) 40 456 ≤
    runMonoL (79 - (dt + 1)) (canonFinal (stepWarp s p)).x24 (v0Of (canonFinal (stepWarp s p))) 40 456 := by
  rw [x24_canon, v0Of_canon]
  have h := stepWarp_v_step_ge' s p hinv 40 456 (by decide) (by decide) (by decide)
    (by have := hinv.1.2.1; omega)
    (fun vj_st lr rtmr0 ab _ _ => ⟨(capR_bounds _).2, by
      have : fric (xPhysIdx vj_st lr s.md (s8 s.vx).natAbs s.rspd ab rtmr0).2 ≤ 228 := by
        unfold fric; split <;> omega
      split <;> omega⟩)
  dsimp only at h
  rw [show 79 - dt = (79 - (dt + 1)) + 1 by omega, runMonoL]
  exact runMonoL_mono _ h.2.2.2 h.2.2.1

theorem runMonoL_250880_gt_pipe :
    ∀ dt, 3 ≤ dt → dt ≤ 79 → (warpPipeX24Max : Int) < runMonoL (79 - dt) 250880 0 40 456 := by
  have h : (List.range 77).all (fun i =>
      decide ((warpPipeX24Max : Int) < runMonoL (79 - (i + 3)) 250880 0 40 456)) = true := by
    decide
  intro dt h3 h79
  have := List.all_eq_true.mp h (dt - 3) (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq, show dt - 3 + 3 = dt by omega] at this
  exact this

/-! ### 3. `state = 2` No-Landing & `dropSteps90` Exact Decrement -/

private theorem imposeGravity_state' (v : VState) : (imposeGravity v).state = v.state := by
  unfold imposeGravity; dsimp only; split <;> rfl

private theorem imposeGravity_forceDown' (v : VState) : (imposeGravity v).forceDown = v.forceDown := by
  unfold imposeGravity; dsimp only; split <;> rfl

private theorem dropStepsAux_lt_35 (v : VState)
    (hvy : VyOk v.spd v.mf 0x90) (hyhi : v.yhi = 1) (hy32 : 32 ≤ v.y.toNat) (hnn : 0 ≤ s8 v.spd) :
    dropStepsAux 35 v < 35 := by
  have hge4 : ∀ (f : Nat) (w : VState),
      VyOk w.spd w.mf 0x90 → w.yhi = 1 → 32 ≤ w.y.toNat → 4 ≤ s8 w.spd →
      128 - w.y.toNat ≤ 4 * f → dropStepsAux (f + 1) w ≤ f := by
    intro f
    induction f with
    | zero =>
      intro w _ hyw _ _ hle
      unfold dropStepsAux; simp [hyw, show 128 ≤ w.y.toNat by omega]
    | succ f' ih =>
      intro w hvyw hyw hy32w h4w hle
      by_cases hdone : 128 ≤ w.y.toNat
      · unfold dropStepsAux; simp [hyw, hdone]
      · unfold dropStepsAux; rw [ite_eq_right (by simp [hyw, hdone])]
        let w' := imposeGravity { w with force := 0x90 }
        have hvy' : VyOk w'.spd w'.mf 0x90 := by
          have h := imposeGravity_vyOk { w with force := 0x90, forceDown := 0x90 } hvyw (Or.inr rfl)
          have heq : w'.spd = (imposeGravity { w with force := 0x90, forceDown := 0x90 }).spd ∧
              w'.mf = (imposeGravity { w with force := 0x90, forceDown := 0x90 }).mf := by
            dsimp [w']; unfold imposeGravity; dsimp only; split <;> exact ⟨rfl, rfl⟩
          rwa [heq.1, heq.2]
        have hmf_lt := w.mf.toNat_lt; have hdum_lt := w.dum.toNat_lt
        have wsp_lt : w.spd.toNat < 128 := by
          have := w.spd.toNat_lt; unfold s8 at h4w; split at h4w <;> omega
        have wsp_eq : s8 w.spd = (w.spd.toNat : Int) := by unfold s8; simp [wsp_lt]
        have hsp_le6 : w.spd.toNat ≤ 6 := by rcases hvyw.2 with h4 | ⟨h5, _⟩ | ⟨h6, _, _⟩ <;> omega
        have hy'_eq : w'.y.toNat = w.y.toNat + w.spd.toNat + (w.dum.toNat + w.mf.toNat) / 256 := by
          dsimp [w']; unfold imposeGravity; dsimp only
          split <;> (change ((w.spd.toNat + w.y.toNat + (w.dum.toNat + w.mf.toNat) / 256) % 256) % 256 = _; omega)
        have hyhi'_eq : w'.yhi = 1 := by
          dsimp [w']; unfold imposeGravity; dsimp only
          have hneg : ¬(Vertical.s8 w.spd < 0) := by unfold Vertical.s8; unfold s8 at h4w; omega
          have hc2 : (w.spd.toNat + w.y.toNat + (w.dum.toNat + w.mf.toNat) / 256) / 256 = 0 := by omega
          split <;> (simp only [hyw, hc2]; rfl)
        have h4w' : 4 ≤ s8 w'.spd := by
          dsimp [w']; unfold imposeGravity; dsimp only
          have hht : (w.mf.toNat + (0x90 : UInt8).toNat) / 256 ≤ 1 := by
            change (w.mf.toNat + 144) / 256 ≤ 1; omega
          split
          · show 4 ≤ s8 4; decide
          · unfold s8
            have htn : (UInt8.ofNat ((w.spd.toNat + (w.mf.toNat + (0x90 : UInt8).toNat) / 256) % 256)).toNat =
                w.spd.toNat + (w.mf.toNat + (0x90 : UInt8).toNat) / 256 := by
              change ((w.spd.toNat + (w.mf.toNat + 144) / 256) % 256) % 256 = w.spd.toNat + (w.mf.toNat + 144) / 256; omega
            rw [htn]; split <;> omega
        have hrec := ih w' hvy' hyhi'_eq (by omega) h4w' (by omega)
        show 1 + dropStepsAux (f' + 1) w' ≤ f' + 1; omega
  have hrise : ∀ (r f : Nat) (w : VState),
      VyOk w.spd w.mf 0x90 → w.yhi = 1 → 32 ≤ w.y.toNat → 0 ≤ s8 w.spd →
      1024 - (256 * w.spd.toNat + w.mf.toNat) ≤ 144 * r →
      128 - w.y.toNat ≤ 4 * f → dropStepsAux (r + f + 1) w ≤ r + f := by
    intro r
    induction r with
    | zero =>
      intro f w hvyw hyw hy32w hnnw hvr hle
      have wsp_lt : w.spd.toNat < 128 := by
        have := w.spd.toNat_lt; unfold s8 at hnnw; split at hnnw <;> omega
      have h4w : 4 ≤ s8 w.spd := by have := w.mf.toNat_lt; unfold s8; simp [wsp_lt]; omega
      simpa only [Nat.zero_add] using hge4 f w hvyw hyw hy32w h4w hle
    | succ r' ih =>
      intro f w hvyw hyw hy32w hnnw hvr hle
      by_cases hdone : 128 ≤ w.y.toNat
      · unfold dropStepsAux; simp [hyw, hdone]
      · by_cases h4w : 4 ≤ s8 w.spd
        · rw [show r' + 1 + f + 1 = (r' + 1 + f) + 1 by omega]
          exact hge4 (r' + 1 + f) w hvyw hyw hy32w h4w (by omega)
        · rw [show r' + 1 + f + 1 = (r' + f + 1) + 1 by omega]
          unfold dropStepsAux; rw [ite_eq_right (by simp [hyw, hdone])]
          let w' := imposeGravity { w with force := 0x90 }
          have hvy' : VyOk w'.spd w'.mf 0x90 := by
            have h := imposeGravity_vyOk { w with force := 0x90, forceDown := 0x90 } hvyw (Or.inr rfl)
            have heq : w'.spd = (imposeGravity { w with force := 0x90, forceDown := 0x90 }).spd ∧
                w'.mf = (imposeGravity { w with force := 0x90, forceDown := 0x90 }).mf := by
              dsimp [w']; unfold imposeGravity; dsimp only; split <;> exact ⟨rfl, rfl⟩
            rwa [heq.1, heq.2]
          have hnn' : 0 ≤ s8 w'.spd := by
            have h := s8_imposeGravity_nonneg { w with force := 0x90, forceDown := 0x90 } hvyw rfl hnnw
            have heq : w'.spd = (imposeGravity { w with force := 0x90, forceDown := 0x90 }).spd := by
              dsimp [w']; unfold imposeGravity; dsimp only; split <;> rfl
            rwa [heq]
          have hmf_lt := w.mf.toNat_lt; have hdum_lt := w.dum.toNat_lt
          have wsp_lt : w.spd.toNat < 128 := by
            have := w.spd.toNat_lt; unfold s8 at hnnw; split at hnnw <;> omega
          have wsp_eq : s8 w.spd = (w.spd.toNat : Int) := by unfold s8; simp [wsp_lt]
          have hy'_eq : w'.y.toNat = w.y.toNat + w.spd.toNat + (w.dum.toNat + w.mf.toNat) / 256 := by
            dsimp [w']; unfold imposeGravity; dsimp only
            split <;> (change ((w.spd.toNat + w.y.toNat + (w.dum.toNat + w.mf.toNat) / 256) % 256) % 256 = _; omega)
          have hyhi'_eq : w'.yhi = 1 := by
            dsimp [w']; unfold imposeGravity; dsimp only
            have hneg : ¬(Vertical.s8 w.spd < 0) := by unfold Vertical.s8; omega
            have hc2 : (w.spd.toNat + w.y.toNat + (w.dum.toNat + w.mf.toNat) / 256) / 256 = 0 := by omega
            split <;> (simp only [hyw, hc2]; rfl)
          have hv'_ge : 256 * w.spd.toNat + w.mf.toNat + 144 ≤ 256 * w'.spd.toNat + w'.mf.toNat ∨
              4 ≤ w'.spd.toNat := by
            dsimp [w']; unfold imposeGravity; dsimp only
            have hdm := Nat.div_add_mod (w.mf.toNat + 144) 256
            have hmd := Nat.mod_lt (w.mf.toNat + 144) (by decide : 0 < 256)
            split
            · right; show 4 ≤ (4 : UInt8).toNat; decide
            · left
              have hm' : (UInt8.ofNat ((w.mf.toNat + (0x90 : UInt8).toNat) % 256)).toNat = (w.mf.toNat + 144) % 256 := by
                change ((w.mf.toNat + 144) % 256) % 256 = (w.mf.toNat + 144) % 256; omega
              have hs' : (UInt8.ofNat ((w.spd.toNat + (w.mf.toNat + (0x90 : UInt8).toNat) / 256) % 256)).toNat =
                  w.spd.toNat + (w.mf.toNat + 144) / 256 := by
                change ((w.spd.toNat + (w.mf.toNat + 144) / 256) % 256) % 256 = w.spd.toNat + (w.mf.toNat + 144) / 256; omega
              rw [hs', hm']; omega
          have hrec := ih f w' hvy' hyhi'_eq (by omega) hnn' (by rcases hv'_ge with _ | _ <;> omega) (by omega)
          show 1 + dropStepsAux (r' + f + 1) w' ≤ r' + 1 + f; omega
  have h33 : dropStepsAux 33 v ≤ 32 := hrise 8 24 v hvy hyhi hy32 hnn (by omega) (by omega)
  have h34 : dropStepsAux 34 v = dropStepsAux 33 v := dropStepsAux_succ_eq 33 v (by omega)
  have h35 : dropStepsAux 35 v = dropStepsAux 34 v := dropStepsAux_succ_eq 34 v (by omega)
  omega

private theorem F_warp_mid_empty (col row : Nat)
    (hc1 : 51 ≤ col) (hc2 : col ≤ 61) (hr1 : 3 ≤ row) (hr2 : row ≤ 7) :
    F_warp col row = 0 := by
  unfold F_warp
  simp [show ¬(col < 48 ∨ 64 ≤ col ∨ 13 ≤ row) by omega,
        show ¬(62 ≤ col) by omega, show row ≠ 2 by omega,
        show ¬(11 ≤ row) by omega, show row ≠ 8 by omega,
        show ¬(row = 9 ∨ row = 10) by omega, show col ≠ 48 by omega]

private theorem y_and_f0_toNat (y : UInt8) : (y &&& 0xF0).toNat = (y.toNat / 16) * 16 := by
  have h : (List.range 256).all (fun n => decide ((UInt8.ofNat n &&& 0xF0).toNat = (n / 16) * 16)) = true := by
    decide
  have hlt := y.toNat_lt
  have hthis := List.all_eq_true.mp h y.toNat (List.mem_range.mpr hlt)
  simp only [decide_eq_true_eq] at hthis
  have hof : UInt8.ofNat y.toNat = y := by
    cases y with
    | ofBitVec bv =>
      exact congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt bv.isLt))
  rwa [hof] at hthis

private theorem stepWarp_state2_step_safe (s : FState) (p : Nat)
    (hinv : WarpInv s)
    (hst2 : s.state = 2) (hvfd : s.vfd = 0x90)
    (hvy_nn : 0 ≤ s8 s.vy) (hyhi : s.yhi = 1) (hy37 : 37 ≤ s.y.toNat) (hy_lt : s.y.toNat < 128)
    (hx_gt : warpPipeX24Max < (stepWarp s p).x24) (hx_lt : (stepWarp s p).x24 < 250880) :
    let ns := stepWarp s p
    ns.yhi = 1 ∧ 37 ≤ ns.y.toNat ∧ 0 ≤ s8 ns.vy ∧ ns.vfd = 0x90 ∧
    (ns.y.toNat < 128 → ns.state = 2 ∧ dropSteps90 ns = dropSteps90 s - 1) ∧
    (128 ≤ ns.y.toNat → dropSteps90 s = 1 ∧ dropSteps90 ns = 0) := by
  let v0 : VState :=
    { y := s.y, yhi := s.yhi, spd := s.vy, mf := s.ymf, dum := s.dum,
      force := 0x90, forceDown := 0x90, state := 2, xabs := 0,
      ab := 0, abPrev := 0, orig := 0, diff := 0, swim := false, whirl := false }
  let v1 := imposeGravity v0
  have hvyok90 : VyOk s.vy s.ymf 0x90 := by have := hinv.1.2.2.2.2; rwa [hvfd] at this
  have hd_lt : dropStepsAux 35 v0 < 35 := dropStepsAux_lt_35 v0 hvyok90 hyhi (by dsimp [v0]; omega) hvy_nn
  have hd_eq : dropSteps90 s = dropStepsAux 35 v0 := by
    unfold dropSteps90
    simp only [v0, hst2, show ¬((2 : Nat) = 0) by decide, hyhi, show ¬(128 ≤ s.y.toNat) by omega, and_false, or_false, ↓reduceIte]
  have hd_succ : dropSteps90 s = 1 + dropStepsAux 34 v1 := by
    rw [hd_eq]
    change (if v0.yhi = 1 ∧ 128 ≤ v0.y.toNat then 0
            else 1 + dropStepsAux 34 (imposeGravity { v0 with force := 0x90 })) = 1 + dropStepsAux 34 v1
    simp only [v0, hyhi, show ¬(128 ≤ s.y.toNat) by omega, and_false, ↓reduceIte]
    rw [← hyhi]
  have hd34_lt : dropStepsAux 34 v1 < 34 := by omega
  have h35_eq : dropStepsAux 35 v1 = dropStepsAux 34 v1 := dropStepsAux_succ_eq 34 v1 hd34_lt
  have hvy1_nn : 0 ≤ s8 v1.spd := s8_imposeGravity_nonneg v0 hvyok90 rfl hvy_nn
  have hmf_lt := s.ymf.toNat_lt; have hdum_lt := s.dum.toNat_lt
  have hsp_lt : s.vy.toNat < 128 := by
    have := s.vy.toNat_lt; unfold s8 at hvy_nn; split at hvy_nn <;> omega
  have hsp_le6 : s.vy.toNat ≤ 6 := by
    rcases hvyok90.2 with h4 | ⟨h5, _⟩ | ⟨h6, _, _⟩
    · have : s.vy.toNat ≤ 4 := by unfold s8 at h4; split at h4 <;> omega
      omega
    · have : s.vy.toNat = 5 := by unfold s8 at h5; split at h5 <;> omega
      omega
    · have : s.vy.toNat = 6 := by unfold s8 at h6; split at h6 <;> omega
      omega
  have hy1_eq : v1.y.toNat = s.y.toNat + s.vy.toNat + (s.dum.toNat + s.ymf.toNat) / 256 := by
    dsimp [v1, v0]; unfold imposeGravity; dsimp only
    split <;> (change ((s.vy.toNat + s.y.toNat + (s.dum.toNat + s.ymf.toNat) / 256) % 256) % 256 = _; omega)
  have hyhi1 : v1.yhi = 1 := by
    dsimp [v1, v0]; unfold imposeGravity; dsimp only
    have hneg : ¬(Vertical.s8 s.vy < 0) := by unfold Vertical.s8; unfold s8 at hvy_nn; omega
    have hc2 : (s.vy.toNat + s.y.toNat + (s.dum.toNat + s.ymf.toNat) / 256) / 256 = 0 := by omega
    split <;> (simp only [hyhi, hc2]; rfl)
  have hvp_eq : vPostStep
      { y := s.y, yhi := s.yhi, spd := s.vy, mf := s.ymf, dum := s.dum,
        force := s.vf, forceDown := s.vfd, state := s.state, xabs := (s8 s.vx).natAbs,
        ab := p &&& 0xC0, abPrev := s.abPrev, orig := s.orig, diff := s.diff,
        swim := false, whirl := false } false =
      { v1 with xabs := (s8 s.vx).natAbs, ab := p &&& 0xC0, abPrev := s.abPrev, orig := s.orig, diff := s.diff } := by
    unfold vPostStep forceOf
    simp only [hst2, show (2 : Nat) ≠ 0 by decide, ne_eq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, hvfd]
    dsimp [v1, v0]; unfold imposeGravity; dsimp only; split <;> rfl
  have hpji : ¬(s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1) := by
    simp [hst2]
  have hst2_eq : (if v1.state = 0 then 2 else v1.state) = 2 := by
    have : v1.state = 2 := imposeGravity_state' v0; simp [this]
  have hfd_eq : v1.forceDown = 0x90 := imposeGravity_forceDown' v0
  have hpx_lo : 813 ≤ (stepWarp s p).x24 / 256 := by unfold warpPipeX24Max at hx_gt; omega
  have hpx_hi : (stepWarp s p).x24 / 256 ≤ 979 := by omega
  have hno_land_px : ∀ (px : Nat), 813 ≤ px → px ≤ 979 → v1.y.toNat < 128 →
      let row := Vertical.footRow v1.y.toNat / 16
      let fl0 := if v1.yhi = 1 then F_warp ((px + 3) / 16) row else 0
      let fr0 := if v1.yhi = 1 then F_warp ((px + 12) / 16) row else 0
      let fl := if fl0 = 0xC2 ∨ fl0 = 0xC3 then 0 else fl0
      let fr := if fr0 = 0xC2 ∨ fr0 = 0xC3 then 0 else fr0
      let m := if fl.toNat ≠ 0 then fl else fr
      ¬(v1.yhi = 1 ∧ m.toNat ≠ 0 ∧ !(isClimbRom m.toNat) = true ∧ 0 ≤ s8 v1.spd ∧ v1.y.toNat % 16 < 5) := by
    intro px hpx1 hpx2 hy1lt
    dsimp only
    by_cases hy48 : v1.y.toNat < 48
    · intro ⟨_, _, _, _, hmod⟩; omega
    · have hrow : 3 ≤ Vertical.footRow v1.y.toNat / 16 ∧ Vertical.footRow v1.y.toNat / 16 ≤ 7 := by
        have hfr : Vertical.footRow v1.y.toNat = ((v1.y.toNat + 32) &&& 0xF0) - 0x20 := rfl
        have hval : (List.range 80).all (fun i =>
            let y := i + 48
            let r := (((y + 32) &&& 0xF0) - 0x20) / 16
            decide (3 ≤ r ∧ r ≤ 7)) = true := by decide
        have := List.all_eq_true.mp hval (v1.y.toNat - 48) (List.mem_range.mpr (by omega))
        simp only [decide_eq_true_eq, show v1.y.toNat - 48 + 48 = v1.y.toNat by omega] at this
        rwa [hfr]
      have hfL := F_warp_mid_empty ((px + 3) / 16) (Vertical.footRow v1.y.toNat / 16) (by omega) (by omega) hrow.1 hrow.2
      have hfR := F_warp_mid_empty ((px + 12) / 16) (Vertical.footRow v1.y.toNat / 16) (by omega) (by omega) hrow.1 hrow.2
      rw [hfL, hfR]; simp
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
  let yi := (xPhysIdx s.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
  let zi := (xPhysIdx s.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
  let vx1t := vx1Step s.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
  let sp2t := horizStep s.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat
    (capR yi) (if s.facing = s.md then fric zi else 2 * fric zi)
  have hx24_eq : (stepWarp s p).x24 = ((s.x24 : Int) + 16 * sp2t.1).toNat := by
    unfold stepWarp; dsimp only; rw [ite_eq_right hpji]
  have hnl := hno_land_px (((s.x24 : Int) + 16 * sp2t.1).toNat / 256)
    (by rwa [← hx24_eq]) (by rwa [← hx24_eq])
  unfold stepWarp; dsimp only
  rw [ite_eq_right hpji]
  have hd_false : decide (s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1) = false :=
    decide_eq_false hpji
  rw [hd_false]
  rw [hvp_eq]; dsimp only; rw [hst2_eq]
  have hv1_to_v1 : VState.mk v1.y v1.yhi v1.spd v1.mf v1.dum (0x90 : UInt8) (0x90 : UInt8) 2 0 0 0 0 0 false false = v1 := by
    have hf : v1.force = 0x90 := by dsimp [v1, v0]; unfold imposeGravity; dsimp only; split <;> rfl
    have hfd := hfd_eq
    have hst : v1.state = 2 := imposeGravity_state' v0
    have hxa : v1.xabs = 0 := by dsimp [v1, v0]; unfold imposeGravity; dsimp only; split <;> rfl
    have hab : v1.ab = 0 := by dsimp [v1, v0]; unfold imposeGravity; dsimp only; split <;> rfl
    have habp : v1.abPrev = 0 := by dsimp [v1, v0]; unfold imposeGravity; dsimp only; split <;> rfl
    have hor : v1.orig = 0 := by dsimp [v1, v0]; unfold imposeGravity; dsimp only; split <;> rfl
    have hdi : v1.diff = 0 := by dsimp [v1, v0]; unfold imposeGravity; dsimp only; split <;> rfl
    have hsw : v1.swim = false := by dsimp [v1, v0]; unfold imposeGravity; dsimp only; split <;> rfl
    have hwh : v1.whirl = false := by dsimp [v1, v0]; unfold imposeGravity; dsimp only; split <;> rfl
    rcases v1 with ⟨vy, vyhi, vsp, vmf, vdum, vf, vfd, vst, vxa, vab, vabp, vor, vdi, vsw, vwh⟩
    dsimp only at hf hfd hst hxa hab habp hor hdi hsw vwh
    subst hf; subst hfd; subst hst; subst hxa; subst hab; subst habp; subst hor; subst hdi; subst hsw; subst hwh; rfl
  have hcl_gen : ∀ (m : UInt8) (x24' rtmr1 fac abP : Nat) (rspd1 : Bool) (vx2 xmf2 orig' diff' : UInt8) (md2 : Nat),
      (v1.y.toNat < 128 → ¬(v1.yhi = 1 ∧ m.toNat ≠ 0 ∧ !(isClimbRom m.toNat) = true ∧ 0 ≤ s8 v1.spd ∧ v1.y.toNat % 16 < 5)) →
      let t := if v1.yhi = 1 ∧ m.toNat ≠ 0 ∧ !(isClimbRom m.toNat) = true ∧ 0 ≤ s8 v1.spd then
                 if v1.y.toNat % 16 < 5 then (v1.y &&& 0xF0, (0 : UInt8), (0 : UInt8), 0, vx2, xmf2, 0xFF)
                 else (v1.y, v1.spd, v1.mf, 2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
               else (v1.y, v1.spd, v1.mf, 2, vx2, xmf2, 0xFF)
      let ns : FState :=
        { x24 := x24', vx := t.2.2.2.2.1, xmf := t.2.2.2.2.2.1, rspd := rspd1, rtmr := rtmr1,
          y := t.1, yhi := v1.yhi, vy := t.2.1, ymf := t.2.2.1, dum := v1.dum,
          vf := v1.force, vfd := v1.forceDown, orig := orig', diff := diff',
          state := t.2.2.2.1, facing := fac, md := md2, abPrev := abP, col := t.2.2.2.2.2.2 }
      ns.yhi = 1 ∧ 37 ≤ ns.y.toNat ∧ 0 ≤ s8 ns.vy ∧ ns.vfd = 0x90 ∧
      (ns.y.toNat < 128 → ns.state = 2 ∧ dropSteps90 ns = dropSteps90 s - 1) ∧
      (128 ≤ ns.y.toNat → dropSteps90 s = 1 ∧ dropSteps90 ns = 0) := by
    intro m x24' rtmr1 fac abP rspd1 vx2 xmf2 orig' diff' md2 hno
    dsimp only
    by_cases h1 : v1.yhi = 1 ∧ m.toNat ≠ 0 ∧ !(isClimbRom m.toNat) = true ∧ 0 ≤ s8 v1.spd
    · by_cases h2 : v1.y.toNat % 16 < 5
      · rw [ite_eq_left h1, ite_eq_left h2]; dsimp only
        have hge128 : 128 ≤ v1.y.toNat := by
          by_cases hlt : v1.y.toNat < 128
          · exfalso; exact hno hlt ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2⟩
          · omega
        have hand : 128 ≤ (v1.y &&& 0xF0).toNat := by rw [y_and_f0_toNat]; omega
        have hd0 : dropStepsAux 34 v1 = 0 := by unfold dropStepsAux; simp [hyhi1, hge128]
        refine ⟨hyhi1, Nat.le_trans (by decide : 37 ≤ 128) hand, by show (0 : Int) ≤ s8 0; decide, hfd_eq,
          fun hlt => absurd (Nat.lt_of_le_of_lt hand hlt) (Nat.lt_irrefl _),
          fun _ => ⟨by omega, by unfold dropSteps90; simp⟩⟩
      · rw [ite_eq_left h1, ite_eq_right h2]; dsimp only
        refine ⟨hyhi1, by omega, hvy1_nn, hfd_eq, fun hlt => ?_, fun hge => ?_⟩
        · refine ⟨rfl, ?_⟩
          rw [hd_succ]; unfold dropSteps90
          simp only [hyhi1, show ¬(128 ≤ v1.y.toNat) by omega, and_false, or_false,
            show ¬((2 : Nat) = 0) by decide, ↓reduceIte]
          rw [← hyhi1, hv1_to_v1, h35_eq]; omega
        · have hd0 : dropStepsAux 34 v1 = 0 := by unfold dropStepsAux; simp [hyhi1, hge]
          exact ⟨by omega, by unfold dropSteps90; simp [hyhi1, hge]⟩
    · rw [ite_eq_right h1]; dsimp only
      refine ⟨hyhi1, by omega, hvy1_nn, hfd_eq, fun hlt => ?_, fun hge => ?_⟩
      · refine ⟨rfl, ?_⟩
        rw [hd_succ]; unfold dropSteps90
        simp only [hyhi1, show ¬(128 ≤ v1.y.toNat) by omega, and_false, or_false,
          show ¬((2 : Nat) = 0) by decide, ↓reduceIte]
        rw [← hyhi1, hv1_to_v1, h35_eq]; omega
      · have hd0 : dropStepsAux 34 v1 = 0 := by unfold dropStepsAux; simp [hyhi1, hge]
        exact ⟨by omega, by unfold dropSteps90; simp [hyhi1, hge]⟩
  exact hcl_gen _ _ _ _ _ _ _ _ s.orig s.diff _ hnl

/-! ### 4. Direct `safeFrontier 33 = []` Certificate & `warpChamber_from_7642_ge_80` -/

/-- Exact safe-exit predicate (closed under `stepWarp` for all `256` controller bytes!). -/
def safeExitP (k : Nat) (s : FState) : Prop :=
  ((warpPipeX24Max : Int) < runMonoL (79 - k) s.x24 (v0Of s) 40 456) ∨
  (2 ≤ k ∧ s.state = 2 ∧ s.vfd = 0x90 ∧ s.yhi = 1 ∧ 37 ≤ s.y.toNat ∧ s.y.toNat < 128 ∧
   s.x24 < 250880 ∧ 0 ≤ s8 s.vy ∧ -24 * 256 ≤ v0Of s ∧
   (warpPipeX24Max : Int) < runMonoLDrop (79 - k) s.x24 (v0Of s) (dropSteps90 s)
     (if s.rspd then 416 else 304))

def safeExitB (k : Nat) (s : FState) : Bool :=
  decide ((warpPipeX24Max : Int) < runMonoL (79 - k) s.x24 (v0Of s) 40 456) ||
  decide (2 ≤ k ∧ s.state = 2 ∧ s.vfd = 0x90 ∧ s.yhi = 1 ∧ 37 ≤ s.y.toNat ∧ s.y.toNat < 128 ∧
          s.x24 < 250880 ∧ 0 ≤ s8 s.vy ∧ -24 * 256 ≤ v0Of s ∧
          (warpPipeX24Max : Int) < runMonoLDrop (79 - k) s.x24 (v0Of s) (dropSteps90 s)
            (if s.rspd then 416 else 304))

theorem safeExitP_of_bool {k : Nat} {s : FState} (h : safeExitB k s = true) : safeExitP k s := by
  unfold safeExitB at h; unfold safeExitP
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h; exact h

theorem safeExitP_canon {k : Nat} {s : FState} (h : safeExitP k s) : safeExitP k (canonFinal s) := by
  unfold safeExitP at h ⊢
  rcases h with hA | ⟨hk2, hst2, hvfd, hyhi, hy37, hy128, hxlt, hvy_nn, hvlo, hdrop⟩
  · left; rwa [x24_canon, v0Of_canon]
  · right
    have hcs : canonFinal s = { s with vf := s.vfd, orig := 0, diff := 0, state := 2, abPrev := 0 } := by
      unfold canonFinal; simp [hst2]
    rw [hcs]
    have hd_eq : dropSteps90 { s with vf := s.vfd, orig := 0, diff := 0, state := 2, abPrev := 0 } = dropSteps90 s := by
      unfold dropSteps90; simp [hst2]
    have hv_eq : v0Of { s with vf := s.vfd, orig := 0, diff := 0, state := 2, abPrev := 0 } = v0Of s := by
      unfold v0Of; rfl
    rw [hd_eq, hv_eq]
    exact ⟨hk2, rfl, hvfd, hyhi, hy37, hy128, hxlt, hvy_nn, hvlo, hdrop⟩

theorem safeExitP_step (s : FState) (p k : Nat) (hinv : WarpInv s) (hk : k < 79)
    (h : safeExitP k s) : safeExitP (k + 1) (stepWarp s p) := by
  rcases h with hA | ⟨hk2, hst2, hvfd, hyhi, hy37, hy128, hxlt, hvy_nn, hvlo, hdrop⟩
  · left
    have hs := runMonoL_step_ge s p k hinv hk
    rw [x24_canon, v0Of_canon] at hs
    exact Int.lt_of_lt_of_le hA hs
  · let aa := if s.rspd then 416 else 304
    have haa_le : aa ≤ 456 := by dsimp [aa]; cases s.rspd <;> decide
    have hd_pos : 0 < dropSteps90 s := by
      unfold dropSteps90; simp only [hst2, show ¬((2 : Nat) = 0) by decide,
        show ¬(128 ≤ s.y.toNat) by omega, and_false, or_false, ↓reduceIte]
      unfold dropStepsAux; simp only [hyhi, show ¬(128 ≤ s.y.toNat) by omega, and_false, ↓reduceIte]
      omega
    have hrem : 79 - k = (79 - (k + 1)) + 1 := by omega
    rw [hrem, runMonoLDrop] at hdrop
    simp only [hd_pos, hvlo, and_self, ↓reduceIte] at hdrop
    have hg := stepWarp_state2_ge_drop1 s p hinv hst2 hvlo
    dsimp only at hg
    have hle_x1 : runMonoLDrop (79 - (k + 1))
        (s.x24 + 16 * (velStepMonoL (v0Of s) 24 aa / 256))
        (velStepMonoL (v0Of s) 24 aa) (dropSteps90 s - 1) aa ≤
        (s.x24 : Int) + 16 * (velStepMonoL (v0Of s) 24 aa / 256) :=
      runMonoLDrop_le_x (79 - (k + 1)) hg.1
    have hx_gt : (warpPipeX24Max : Int) < (stepWarp s p).x24 :=
      Int.lt_of_lt_of_le (Int.lt_of_lt_of_le hdrop hle_x1) hg.2.2.2
    by_cases hwall : 250880 ≤ (stepWarp s p).x24
    · left
      have hv_nn : 0 ≤ s8 (stepWarp s p).vx := stepWarp_vx_nonneg_of_x_inc s p hinv (by omega)
      have hv0_eq : v0Of (stepWarp s p) = 0 := by unfold v0Of; rw [ite_eq_left hv_nn]
      rw [hv0_eq]
      exact Int.lt_of_lt_of_le (runMonoL_250880_gt_pipe (k + 1) (by omega) (by omega))
        (runMonoL_mono _ (by omega) (Int.le_refl 0))
    · have hst := stepWarp_state2_step_safe s p hinv hst2 hvfd hvy_nn hyhi hy37 hy128 (by omega) (by omega)
      dsimp only at hst
      have hmono := runMonoLDrop_mono (79 - (k + 1)) (d := dropSteps90 s - 1) haa_le hg.2.2.2 hg.2.2.1
      have hgt' : (warpPipeX24Max : Int) <
          runMonoLDrop (79 - (k + 1)) (stepWarp s p).x24 (v0Of (stepWarp s p)) (dropSteps90 s - 1) aa :=
        Int.lt_of_lt_of_le hdrop hmono
      have hrspd_eq : (stepWarp s p).rspd = s.rspd := stepWarp_rspd_of_ne0 s p (by omega)
      by_cases hy_next : (stepWarp s p).y.toNat < 128
      · obtain ⟨hst2', hd'⟩ := hst.2.2.2.2.1 hy_next
        right
        exact ⟨by omega, hst2', hst.2.2.2.1, hst.1, hst.2.1, hy_next, by omega, hst.2.2.1,
          Int.le_trans hg.2.1 hg.2.2.1,
          by rwa [hd', show (if (stepWarp s p).rspd then 416 else 304) = aa by simp [aa, hrspd_eq]]⟩
      · obtain ⟨hd1, _⟩ := hst.2.2.2.2.2 (by omega)
        left
        have hzero : dropSteps90 s - 1 = 0 := by omega
        rwa [hzero, runMonoLDrop_zero_eq] at hgt'

theorem safeExitP_gt_pipe {k : Nat} {s : FState} (h : safeExitP k s) :
    warpPipeX24Max < s.x24 := by
  rcases h with hA | ⟨_, _, _, _, _, _, _, _, _, hdrop⟩
  · have := runMonoL_le_x (79 - k) (x := s.x24) (v := v0Of s) (cap := 40) (add := 456) (v0Of_nonpos s)
    omega
  · have := runMonoLDrop_le_x (79 - k) (x := s.x24) (v := v0Of s) (d := dropSteps90 s)
      (addAir := if s.rspd then 416 else 304) (v0Of_nonpos s)
    omega

def expandSafeStep (dtNext : Nat) (front : List FState) : List FState :=
  let raw := front.foldl (fun acc s =>
    (padsFor s).foldl (fun acc' p =>
      let ns := canonFinal (stepWarp s p)
      if safeExitB dtNext ns then acc' else ns :: acc') acc) []
  dedupSort raw

def safeFrontier : Nat → List FState
  | 0 => [canonFinal entry7642]
  | k + 1 => expandSafeStep (k + 1) (safeFrontier k)

/-- **Exact safe-frontier emptiness certificate (`peak = 292`, empty at `dt = 33`, zero `W6`):** -/
theorem safeFrontier_empty_at_33 : safeFrontier 33 = [] := by
  native_decide

private theorem foldl_expandSafe_mem (dtNext : Nat) (s0 : FState) (p0 : Nat)
    (front init : List FState)
    (hs0 : s0 ∈ front) (hp0 : p0 ∈ padsFor s0)
    (hkeep : safeExitB dtNext (canonFinal (stepWarp s0 p0)) = false) :
    canonFinal (stepWarp s0 p0) ∈
      front.foldl (fun acc s =>
        (padsFor s).foldl (fun acc' p =>
          let ns := canonFinal (stepWarp s p)
          if safeExitB dtNext ns then acc' else ns :: acc') acc) init := by
  have hinner : ∀ (ps : List Nat) (acc : List FState) (a : FState),
      (a ∈ acc ∨ (p0 ∈ ps ∧ a = canonFinal (stepWarp s0 p0))) →
      a ∈ ps.foldl (fun acc' p =>
        let ns := canonFinal (stepWarp s0 p)
        if safeExitB dtNext ns then acc' else ns :: acc') acc := by
    intro ps
    induction ps with
    | nil => intro acc a ha; rcases ha with h | ⟨hp, _⟩; exact h; cases hp
    | cons p rest ih =>
      intro acc a ha; simp only [List.foldl_cons]; apply ih
      rcases ha with hacc | ⟨hp, rfl⟩
      · left; split; exact hacc; exact List.mem_cons_of_mem _ hacc
      · cases List.mem_cons.mp hp with
        | inl heq => subst heq; left; simp only [hkeep, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self ..
        | inr hrest => exact Or.inr ⟨hrest, rfl⟩
  have hmono : ∀ (l acc : List FState) (a : FState),
      a ∈ acc → a ∈ l.foldl (fun acc s =>
        (padsFor s).foldl (fun acc' p =>
          let ns := canonFinal (stepWarp s p)
          if safeExitB dtNext ns then acc' else ns :: acc') acc) acc := by
    have hin : ∀ (s : FState) (ps : List Nat) (acc : List FState) (a : FState),
        a ∈ acc → a ∈ ps.foldl (fun acc' p =>
          let ns := canonFinal (stepWarp s p)
          if safeExitB dtNext ns then acc' else ns :: acc') acc := by
      intro s ps
      induction ps with
      | nil => intro acc a ha; exact ha
      | cons p rest ih =>
        intro acc a ha; simp only [List.foldl_cons]; apply ih
        split; exact ha; exact List.mem_cons_of_mem _ ha
    intro l
    induction l with
    | nil => intro acc a ha; exact ha
    | cons s rest ih => intro acc a ha; simp only [List.foldl_cons]; exact ih _ _ (hin s _ _ _ ha)
  induction front generalizing init with
  | nil => cases hs0
  | cons s rest ih =>
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hs0 with
    | inl heq => subst heq; exact hmono rest _ _ (hinner (padsFor s0) init _ (Or.inr ⟨hp0, rfl⟩))
    | inr hrest => exact ih _ hrest

/-- **Headline Theorem (4-2 Warp Chamber suffix, ZERO `W6`, all 256 controller bytes):**
Starting from `entry7642` (after `f = 7642`, `396` frames elapsed from room entry),
reaching `warpPipeGoal` (`yhi = 1, y = 128, state = 0, x24 ≤ 208127`) requires `≥ 80` frames. -/
theorem warpChamber_from_7642_ge_80 (ps : Nat → Nat) (hps : ∀ k, ps k < 256) (n : Nat)
    (hgoal : warpPipeGoal (runWarp7642 ps n)) : 80 ≤ n := by
  by_cases h80 : 80 ≤ n
  · exact h80
  · exfalso
    have hn79 : n ≤ 79 := by omega
    have hinv_or : ∀ k, k ≤ 79 →
        (k < 33 ∧ canonFinal (runWarp7642 ps k) ∈ safeFrontier k) ∨
        safeExitP k (canonFinal (runWarp7642 ps k)) := by
      intro k hk
      induction k with
      | zero => left; exact ⟨by decide, List.mem_cons_self ..⟩
      | succ k' ih =>
        rcases ih (by omega) with ⟨hk33, hmem⟩ | hsafe
        · let sc := canonFinal (runWarp7642 ps k')
          have hinv := runWarp7642_warpInv ps k'
          have hstep_eq : canonFinal (stepWarp sc (normPad sc (ps k'))) =
              canonFinal (runWarp7642 ps (k' + 1)) := by
            rw [stepWarp_normPad sc (ps k') (hps k')]
            exact stepWarp_canon (runWarp7642 ps k') (ps k') hinv.1.1 hinv.1.2.2.2.2
          cases hb : safeExitB (k' + 1) (canonFinal (stepWarp sc (normPad sc (ps k'))))
          · have hmem' : canonFinal (runWarp7642 ps (k' + 1)) ∈ safeFrontier (k' + 1) := by
              unfold safeFrontier expandSafeStep
              apply mem_dedupSort
              rw [← hstep_eq]
              exact foldl_expandSafe_mem (k' + 1) sc (normPad sc (ps k')) (safeFrontier k') []
                hmem (normPad_mem sc (ps k') (hps k')) hb
            have hlt33 : k' + 1 < 33 := by
              by_cases hlt : k' + 1 < 33
              · exact hlt
              · exfalso
                have h33 : k' + 1 = 33 := by omega
                rw [h33, safeFrontier_empty_at_33] at hmem'
                cases hmem'
            left; exact ⟨hlt33, hmem'⟩
          · right
            rw [← hstep_eq]
            exact safeExitP_of_bool hb
        · right
          have hinv := runWarp7642_warpInv ps k'
          have hinv_c : WarpInv (canonFinal (runWarp7642 ps k')) := by
            have h1 := hinv.1; have hst0 := h1.1; have hlo := h1.2.1; have hhi := h1.2.2.1
            have hsle := h1.2.2.2.1; have hvyok := h1.2.2.2.2
            have hcol0 := hinv.2.1; have hcolvx := hinv.2.2.1
            have hmdn := hinv.2.2.2.1; have hmdp := hinv.2.2.2.2
            unfold canonFinal
            by_cases h0 : (runWarp7642 ps k').state = 0
            · simp only [h0, ↓reduceIte]
              exact ⟨⟨fun _ => ⟨rfl, rfl⟩, hlo, hhi, Nat.zero_le 2, ⟨hvyok.1, Or.inl (by show s8 0 ≤ 4; decide)⟩⟩,
                fun _ => hcol0 h0, hcolvx, hmdn, hmdp⟩
            · by_cases h2 : (runWarp7642 ps k').state = 2 ∨ 0 ≤ s8 (runWarp7642 ps k').vy
              · simp only [h0, h2, ↓reduceIte]
                exact ⟨⟨fun h => by simp at h, hlo, hhi, Nat.le_refl 2, hvyok⟩,
                  fun h => by simp at h, hcolvx, hmdn, hmdp⟩
              · simp only [h0, h2, ↓reduceIte]; exact hinv
          have hstep_c := safeExitP_step (canonFinal (runWarp7642 ps k')) (ps k') k' hinv_c (by omega) hsafe
          have hcan := safeExitP_canon hstep_c
          rwa [stepWarp_canon (runWarp7642 ps k') (ps k') hinv.1.1 hinv.1.2.2.2.2] at hcan
    rcases hinv_or n hn79 with ⟨hn33, _⟩ | hsafe
    · have hx := runWarp7642_x24_ge_sub ps 0 n
      simp only [Nat.zero_add, runWarp7642, entry7642] at hx
      have hgoal_x := hgoal.2.2.2
      unfold warpPipeX24Max at hgoal_x
      omega
    · have hx := safeExitP_gt_pipe hsafe
      rw [x24_canon] at hx
      have hgoal_x := hgoal.2.2.2
      omega

/-! ### 5. Entry `f = 7246` Prefix (`t = 0..32`), `tCross`-Coupled `ALL-456` Soundness & `warpRoom_frames_ge_472..476` -/

/-- Entry RAM state at `f = 7246` (`4-2` Warp Room `$2f` spawn: `x = 24, y = 176, state = 0`). -/
def entry7246 : FState :=
  { x24 := warpEntryX24, vx := 0, xmf := 0, rspd := false, rtmr := 0,
    y := 176, yhi := 1, vy := 0, ymf := 0, dum := 0,
    vf := 0, vfd := 0x28, orig := 0, diff := 0,
    state := 0, facing := 1, md := 0, abPrev := 0, col := 0xFF }

theorem entry7246_warpInv : WarpInv entry7246 := by
  refine ⟨⟨fun _ => ⟨rfl, rfl⟩,
           by decide, by decide, by decide,
           ⟨by decide, Or.inl (by decide)⟩⟩,
          fun _ => rfl,
          fun h => absurd rfl h,
          fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩

def runWarp7246 (ps : Nat → Nat) : Nat → FState
  | 0 => entry7246
  | k + 1 => stepWarp (runWarp7246 ps k) (ps k)

private theorem stepWarp_warpInv (s : FState) (p : Nat) (h : WarpInv s) :
    WarpInv (stepWarp s p) := by
  have h1 := h.1
  have hlo := h1.2.1; have hhi := h1.2.2.1
  have hsame : stepWarp s p =
      stepFinal (fun c r =>
        let m := F_warp c r
        if m = 0xC2 ∨ m = 0xC3 ∨ m = 0xC5 ∨ m = 0x5F ∨ m = 0x60 then 0 else m) s p := by
    have hnc : ∀ c r : Nat, F_warp c r ≠ 0xC5 ∧ F_warp c r ≠ 0x5F ∧ F_warp c r ≠ 0x60 := by
      have hval : (List.range 16).all (fun dc => (List.range 13).all (fun r =>
          let m := F_warp (48 + dc) r
          decide (m ≠ 0xC5 ∧ m ≠ 0x5F ∧ m ≠ 0x60))) = true := by decide
      intro c r
      by_cases h1 : c < 48 ∨ 64 ≤ c ∨ 13 ≤ r
      · unfold F_warp; simp only [h1, ↓reduceIte]; decide
      · have := List.all_eq_true.mp (List.all_eq_true.mp hval (c - 48) (List.mem_range.mpr (by omega)))
          r (List.mem_range.mpr (by omega))
        simp only [decide_eq_true_eq, show 48 + (c - 48) = c by omega] at this
        exact this
    have hcell : ∀ c r : Nat,
        (if F_warp c r = 0xC2 ∨ F_warp c r = 0xC3 then (0 : UInt8) else F_warp c r) =
        (if F_warp c r = 0xC2 ∨ F_warp c r = 0xC3 ∨ F_warp c r = 0xC5 ∨ F_warp c r = 0x5F ∨ F_warp c r = 0x60
          then (0 : UInt8) else F_warp c r) := by
      intro c r; have ⟨a, b, d⟩ := hnc c r
      by_cases hc : F_warp c r = 0xC2 ∨ F_warp c r = 0xC3
      · rw [ite_eq_left hc, ite_eq_left (by rcases hc with h' | h' <;> simp [h'])]
      · rw [ite_eq_right hc, ite_eq_right (by intro hor; rcases hor with h' | h' | h' | h' | h' <;> simp_all)]
    have hcomm : ∀ (yhi x : UInt8),
        (if (if yhi = 1 then x else 0) = 0xC2 ∨ (if yhi = 1 then x else 0) = 0xC3 then (0 : UInt8) else if yhi = 1 then x else 0) =
        (if yhi = 1 then (if x = 0xC2 ∨ x = 0xC3 then 0 else x) else 0) := by
      intro yhi x; by_cases hb : yhi = 1 <;> simp [hb]
    have hcl_ok : ∀ (yhi : UInt8) (c1 r1 c2 r2 : Nat),
        let fl := if yhi = 1 then (if F_warp c1 r1 = 0xC2 ∨ F_warp c1 r1 = 0xC3 then (0 : UInt8) else F_warp c1 r1) else 0
        let fr := if yhi = 1 then (if F_warp c2 r2 = 0xC2 ∨ F_warp c2 r2 = 0xC3 then (0 : UInt8) else F_warp c2 r2) else 0
        let m := if fl.toNat ≠ 0 then fl else fr
        m.toNat ≠ 0xC5 ∧ m.toNat ≠ 0x5F ∧ m.toNat ≠ 0x60 := by
      have hu : ∀ {a b : UInt8}, a.toNat = b.toNat → a = b := by
        intro a b hab; cases a; cases b; congr; exact BitVec.eq_of_toNat_eq hab
      have h1' : ∀ (yhi : UInt8) (c r : Nat),
          let v := if yhi = 1 then (if F_warp c r = 0xC2 ∨ F_warp c r = 0xC3 then (0 : UInt8) else F_warp c r) else 0
          v.toNat ≠ 0xC5 ∧ v.toNat ≠ 0x5F ∧ v.toNat ≠ 0x60 := by
        intro yhi c r; have ⟨a, b, d⟩ := hnc c r; dsimp only
        by_cases hy : yhi = 1
        · rw [ite_eq_left hy]; by_cases hc : F_warp c r = 0xC2 ∨ F_warp c r = 0xC3
          · rw [ite_eq_left hc]; decide
          · rw [ite_eq_right hc]; exact ⟨fun e => a (hu e), fun e => b (hu e), fun e => d (hu e)⟩
        · rw [ite_eq_right hy]; decide
      intro yhi c1 r1 c2 r2; dsimp only
      by_cases hfl : (if yhi = 1 then (if F_warp c1 r1 = 0xC2 ∨ F_warp c1 r1 = 0xC3 then (0 : UInt8) else F_warp c1 r1) else 0).toNat ≠ 0
      · rw [ite_eq_left hfl]; exact h1' yhi c1 r1
      · rw [ite_eq_right hfl]; exact h1' yhi c2 r2
    have hstep_eq : ∀ (x24' rtmr1 fac abP : Nat) (rspd1 : Bool)
        (y yhi vy ymf dum vf vfd orig diff vx2 xmf2 : UInt8) (st2 md2 : Nat) (fl fr : UInt8),
        (let m := if fl.toNat ≠ 0 then fl else fr; m.toNat ≠ 0xC5 ∧ m.toNat ≠ 0x5F ∧ m.toNat ≠ 0x60) →
        (let m := if fl.toNat ≠ 0 then fl else fr
         let (y3, vy3, ymf3, st3, vx3, xmf3, col3) :=
           if yhi = 1 ∧ m.toNat ≠ 0 ∧ !(isClimbRom m.toNat) = true ∧ 0 ≤ s8 vy then
             if y.toNat % 16 < 5 then (y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
             else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
           else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
         ({ x24 := x24', vx := vx3, xmf := xmf3, rspd := rspd1, rtmr := rtmr1,
            y := y3, yhi := yhi, vy := vy3, ymf := ymf3, dum := dum,
            vf := vf, vfd := vfd, orig := orig, diff := diff,
            state := st3, facing := fac, md := md2, abPrev := abP, col := col3 } : FState)) =
        (let m := if fl.toNat ≠ 0 then fl else fr
         let (y3, vy3, ymf3, st3, vx3, xmf3, col3) :=
           if yhi = 1 ∧ m.toNat ≠ 0 ∧ !(isClimbRom m.toNat) = true ∧ 0 ≤ s8 vy ∧
               m.toNat ≠ 0xC5 ∧ m.toNat ≠ 0x5F ∧ m.toNat ≠ 0x60 then
             if y.toNat % 16 < 5 then (y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
             else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
           else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
         ({ x24 := x24', vx := vx3, xmf := xmf3, rspd := rspd1, rtmr := rtmr1,
            y := y3, yhi := yhi, vy := vy3, ymf := ymf3, dum := dum,
            vf := vf, vfd := vfd, orig := orig, diff := diff,
            state := st3, facing := fac, md := md2, abPrev := abP, col := col3 } : FState)) := by
      intro x24' rtmr1 fac abP rspd1 y yhi vy ymf dum vf vfd orig diff vx2 xmf2 st2 md2 fl fr hcl
      dsimp only at hcl ⊢
      by_cases hc : yhi = 1 ∧ (if fl.toNat ≠ 0 then fl else fr).toNat ≠ 0 ∧
          !(isClimbRom (if fl.toNat ≠ 0 then fl else fr).toNat) = true ∧ 0 ≤ s8 vy
      · have hq : yhi = 1 ∧ (if fl.toNat ≠ 0 then fl else fr).toNat ≠ 0 ∧
            !(isClimbRom (if fl.toNat ≠ 0 then fl else fr).toNat) = true ∧ 0 ≤ s8 vy ∧
            (if fl.toNat ≠ 0 then fl else fr).toNat ≠ 0xC5 ∧
            (if fl.toNat ≠ 0 then fl else fr).toNat ≠ 0x5F ∧
            (if fl.toNat ≠ 0 then fl else fr).toNat ≠ 0x60 :=
          ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hcl.1, hcl.2.1, hcl.2.2⟩
        rw [ite_eq_left hc, ite_eq_left hq]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩)]
    unfold stepWarp stepFinal; simp only [hcomm, ← hcell]
    exact hstep_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcl_ok _ _ _ _ _)
  refine ⟨by rw [hsame]; exact stepFinal_stateInv _ s p h1, ?_, ?_, ?_, ?_⟩
  · have h_st_col : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
        {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
        st2 ≠ 0 →
        (if c1 then if c2 then (y &&& 0xF0, (0 : UInt8), (0 : UInt8), 0, vx2, xmf2, 0xFF)
         else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
         else (y, vy, ymf, st2, vx2, xmf2, 0xFF)).2.2.2.1 = 0 →
        (if c1 then if c2 then (y &&& 0xF0, (0 : UInt8), (0 : UInt8), 0, vx2, xmf2, 0xFF)
         else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
         else (y, vy, ymf, st2, vx2, xmf2, 0xFF)).2.2.2.2.2.2 = 0xFF := by
      intro c1 c2 _ _ _ _ _ _ _ _ _ hne; by_cases hc1 : c1 <;> (try by_cases hc2 : c2) <;> simp [hc1, hne] <;> simp [hc2, hne]
    unfold stepWarp; dsimp only; apply h_st_col
    by_cases hst : (vPostStep (if s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1 then
      initJump { y := s.y, yhi := s.yhi, spd := s.vy, mf := s.ymf, dum := s.dum,
                 force := s.vf, forceDown := s.vfd, state := s.state, xabs := (s8 s.vx).natAbs,
                 ab := p &&& 0xC0, abPrev := s.abPrev, orig := s.orig, diff := s.diff, swim := false, whirl := false }
      else { y := s.y, yhi := s.yhi, spd := s.vy, mf := s.ymf, dum := s.dum,
             force := s.vf, forceDown := s.vfd, state := s.state, xabs := (s8 s.vx).natAbs,
             ab := p &&& 0xC0, abPrev := s.abPrev, orig := s.orig, diff := s.diff, swim := false, whirl := false })
      (decide (s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1))).state = 0
    · rw [ite_eq_left hst]; decide
    · rw [ite_eq_right hst]; exact hst
  · have h_vx_col : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
        {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
        (if c1 then if c2 then (y &&& 0xF0, (0 : UInt8), (0 : UInt8), 0, vx2, xmf2, 0xFF)
         else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
         else (y, vy, ymf, st2, vx2, xmf2, 0xFF)).2.2.2.2.1 ≠ 0 →
        (if c1 then if c2 then (y &&& 0xF0, (0 : UInt8), (0 : UInt8), 0, vx2, xmf2, 0xFF)
         else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
         else (y, vy, ymf, st2, vx2, xmf2, 0xFF)).2.2.2.2.2.2 = 0xFF := by
      intro c1 c2 _ _ _ _ _ _ _ _ _; by_cases hc1 : c1 <;> (try by_cases hc2 : c2) <;> simp [hc1, hc2]
    unfold stepWarp; dsimp only; exact h_vx_col
  · unfold stepWarp; dsimp only
    let v0 : VState :=
      ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
       p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
    let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
    let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
    let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
    let vj := if pji then initJump v0 else v0
    let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
    let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
    let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
    let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat
      (capR yi) (if s.facing = s.md then fric zi else 2 * fric zi)
    have hcap := capR_bounds yi
    have hvx1 := vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
    have hband := horizStep_band vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat
      (capR yi) (if s.facing = s.md then fric zi else 2 * fric zi) hcap.1 hcap.2 hvx1.1 hvx1.2.1
    have hs8_vx2 : s8 (b8 sp2t.1) = sp2t.1 :=
      s8_b8_band (Int.le_trans (by decide) hband.1) (Int.le_trans hband.2 (by decide))
    have h_md_neg : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
        {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
        (s8 vx2 < 0 → md2 = 2) →
        s8 (if c1 then if c2 then (y &&& 0xF0, (0 : UInt8), (0 : UInt8), 0, vx2, xmf2, 0xFF)
            else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
            else (y, vy, ymf, st2, vx2, xmf2, 0xFF)).2.2.2.2.1 < 0 → md2 = 2 := by
      intro c1 c2 _ _ _ _ _ _ _ _ _ hm h
      by_cases h1 : c1
      · by_cases h2 : c2
        · simp only [h1, h2, ↓reduceIte] at h; exact hm h
        · simp only [h1, h2, ↓reduceIte] at h; exact absurd h (by decide)
      · simp only [h1, ↓reduceIte] at h; exact hm h
    exact h_md_neg (fun hneg => by
      have hn : sp2t.1 < 0 := by rwa [hs8_vx2] at hneg
      have hne : sp2t.1 ≠ 0 := by omega
      have hnp : ¬(0 < sp2t.1) := by omega
      change (if sp2t.1 ≠ 0 then (if 0 < sp2t.1 then 1 else 2) else vx1t.2.2.1) = 2
      rw [ite_eq_left hne, ite_eq_right hnp])
  · unfold stepWarp; dsimp only
    let v0 : VState :=
      ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
       p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
    let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
    let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
    let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
    let vj := if pji then initJump v0 else v0
    let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
    let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
    let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
    let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat
      (capR yi) (if s.facing = s.md then fric zi else 2 * fric zi)
    have hcap := capR_bounds yi
    have hvx1 := vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
    have hband := horizStep_band vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat
      (capR yi) (if s.facing = s.md then fric zi else 2 * fric zi) hcap.1 hcap.2 hvx1.1 hvx1.2.1
    have hs8_vx2 : s8 (b8 sp2t.1) = sp2t.1 :=
      s8_b8_band (Int.le_trans (by decide) hband.1) (Int.le_trans hband.2 (by decide))
    have h_md_pos : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
        {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
        (0 < s8 vx2 → md2 = 1) →
        0 < s8 (if c1 then if c2 then (y &&& 0xF0, (0 : UInt8), (0 : UInt8), 0, vx2, xmf2, 0xFF)
                else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
                else (y, vy, ymf, st2, vx2, xmf2, 0xFF)).2.2.2.2.1 → md2 = 1 := by
      intro c1 c2 _ _ _ _ _ _ _ _ _ hm h
      by_cases h1 : c1
      · by_cases h2 : c2
        · simp only [h1, h2, ↓reduceIte] at h; exact hm h
        · simp only [h1, h2, ↓reduceIte] at h; exact absurd h (by decide)
      · simp only [h1, ↓reduceIte] at h; exact hm h
    exact h_md_pos (fun hpos => by
      have hp : 0 < sp2t.1 := by rwa [hs8_vx2] at hpos
      have hne : sp2t.1 ≠ 0 := by omega
      change (if sp2t.1 ≠ 0 then (if 0 < sp2t.1 then 1 else 2) else vx1t.2.2.1) = 1
      rw [ite_eq_left hne, ite_eq_left hp])

def WarpInv72 (s : FState) : Prop :=
  WarpInv s ∧ s.facing ≠ 0 ∧ (s.md = 0 → s.vx = 0 ∧ s.xmf = 0) ∧ s.facing ≤ 3 ∧ s.md ≤ 3

theorem entry7246_warpInv72 : WarpInv72 entry7246 :=
  ⟨entry7246_warpInv, by decide, fun _ => ⟨rfl, rfl⟩, by decide, by decide⟩

private theorem stepWarp_warpInv72 (s : FState) (p : Nat) (h : WarpInv72 s) :
    WarpInv72 (stepWarp s p) := by
  obtain ⟨hinv, hfac, hmd0, hfac_le3, hmd_le3⟩ := h
  have hlo := hinv.1.2.1
  have hhi := hinv.1.2.2.1
  have hinv' := stepWarp_warpInv s p hinv
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
  let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
  let v0 : VState :=
    ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
     p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
  let vj := if pji then initJump v0 else v0
  let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
  let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
  let maxR := capR yi
  let add := if s.facing = s.md then fric zi else 2 * fric zi
  let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
  let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
  have hfac' : (stepWarp s p).facing ≠ 0 := by
    change vx1t.2.2.2.2 ≠ 0
    dsimp [vx1t]; unfold vx1Step
    by_cases hst : vj.state = 0
    · simp only [hst, ↓reduceIte]
      by_cases hlr : lr ≠ 0 <;> simp [hlr, hfac]
    · simp [hst, hfac]
  have hmd0' : (stepWarp s p).md = 0 → (stepWarp s p).vx = 0 ∧ (stepWarp s p).xmf = 0 := by
    intro h0
    have hmd2_0 : (if sp2t.1 ≠ 0 then (if 0 < sp2t.1 then 1 else 2) else vx1t.2.2.1) = 0 := h0
    have hsp2_0 : sp2t.1 = 0 := by
      by_cases hne : sp2t.1 = 0
      · exact hne
      · rw [ite_eq_left hne] at hmd2_0
        split at hmd2_0 <;> omega
    rw [hsp2_0] at hmd2_0
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hmd2_0
    have hsmd0 : s.md = 0 := by
      dsimp [vx1t] at hmd2_0; unfold vx1Step at hmd2_0
      by_cases hst : vj.state = 0
      · simp only [hst, ↓reduceIte] at hmd2_0
        by_cases h28 : (s8 s.vx).natAbs ≥ 28
        · simpa [h28] using hmd2_0
        · simp only [h28, ↓reduceIte] at hmd2_0
          by_cases hp7 : p &&& 0x7F ≠ 0
          · rw [ite_eq_left hp7] at hmd2_0
            by_cases hlm : lr = s.md
            · rw [ite_eq_left hlm] at hmd2_0; exact hmd2_0
            · rw [ite_eq_right hlm] at hmd2_0
              by_cases h11 : (s8 s.vx).natAbs < 0x0B
              · rw [ite_eq_left h11] at hmd2_0; exact absurd hmd2_0 hfac
              · rw [ite_eq_right h11] at hmd2_0; exact hmd2_0
          · rw [ite_eq_right hp7] at hmd2_0; exact hmd2_0
      · simpa [hst] using hmd2_0
    obtain ⟨hvx0, hxmf0⟩ := hmd0 hsmd0
    have hvx1_0 : vx1t.1 = 0 ∧ vx1t.2.1 = 0 := by
      dsimp [vx1t]; unfold vx1Step
      simp only [hvx0, hxmf0, show s8 0 = 0 by decide]
      by_cases hst : vj.state = 0
      · rw [ite_eq_left hst]; dsimp only
        have h28 : ¬((0 : Int).natAbs ≥ 28) := by decide
        rw [ite_eq_right h28]
        by_cases hp7 : p &&& 0x7F ≠ 0
        · rw [ite_eq_left hp7]
          by_cases hlm : lr = s.md
          · rw [ite_eq_left hlm]; exact ⟨rfl, rfl⟩
          · rw [ite_eq_right hlm]; rw [ite_eq_left (by decide : (0 : Int).natAbs < 0x0B)]; exact ⟨rfl, rfl⟩
        · rw [ite_eq_right hp7]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hst]; exact ⟨rfl, rfl⟩
    have hmf2_0 : sp2t.2 = 0 := by
      by_cases hst : vj.state = 0
      · have hstS : s.state = 0 := by
          dsimp [vj] at hst; by_cases hj : pji
          · rw [ite_eq_left hj, initJump_state] at hst; cases hst
          · rwa [ite_eq_right hj] at hst
        have hcolF : s.col = 0xFF := hinv.2.1 hstS
        have hlr_lt : lr < 256 := by
          dsimp [lr]; split
          · decide
          · have : p &&& 0x03 ≤ 0x03 := Nat.and_le_right; omega
        have hlrA : lr &&& s.col = lr := by
          rw [hcolF, show (0xFF : Nat) = 2 ^ 8 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlr_lt]
        have hadd_ge : 304 ≤ add := by
          dsimp [add]
          rw [ite_eq_right (by rw [hsmd0]; exact hfac)]
          have : 152 ≤ fric zi := by dsimp [zi]; unfold fric; split <;> decide
          omega
        have hmax_ge : 1 ≤ maxR := by dsimp [maxR, yi, capR]; split <;> decide
        by_cases hlr0 : lr = 0
        · dsimp [sp2t]; unfold horizStep
          simp [hst, hlrA, hlr0, hvx1_0.1, hvx1_0.2, show s8 0 = 0 by decide]
        · exfalso
          have hlr_le3 : lr ≤ 3 := by
            dsimp [lr]; split
            · decide
            · exact Nat.and_le_right
          dsimp [sp2t] at hsp2_0; unfold horizStep at hsp2_0
          simp only [Or.inl hst, hlrA, hvx1_0.1, hvx1_0.2, show s8 0 = 0 by decide,
            UInt8.toNat_zero, ↓reduceIte] at hsp2_0
          have hdiv_ge : 1 ≤ (0 + add) / 256 := by omega
          by_cases hA : lr &&& 1 ≠ 0 ∨ (lr = 0 ∧ (0 : Int) < 0)
          · simp only [hA, ↓reduceIte] at hsp2_0
            split at hsp2_0 <;> omega
          · have hlr2 : lr = 2 := by
              have hnz : lr ≠ 0 := hlr0
              have hne1 : lr &&& 1 = 0 := by
                by_cases h1 : lr &&& 1 ≠ 0
                · exact absurd (Or.inl h1) hA
                · omega
              have hle3 : lr ≤ 3 := by
                dsimp [lr]; split
                · decide
                · exact Nat.and_le_right
              have hcases : lr = 0 ∨ lr = 1 ∨ lr = 2 ∨ lr = 3 := by omega
              rcases hcases with hl | hl | hl | hl
              · exact absurd hl hnz
              · rw [hl] at hne1; cases hne1
              · exact hl
              · rw [hl] at hne1; cases hne1
            have hB : lr &&& 2 ≠ 0 ∨ (lr = 0 ∧ (0 : Int) < 0) := Or.inl (by rw [hlr2]; decide)
            simp only [hA, hB, ↓reduceIte] at hsp2_0
            have hda := Nat.div_add_mod add 256
            by_cases hneg : add % 256 > 0
            · simp only [hneg, ↓reduceIte] at hsp2_0; split at hsp2_0 <;> omega
            · simp only [hneg, ↓reduceIte] at hsp2_0; split at hsp2_0 <;> omega
      · have hadd_ge : 304 ≤ add := by
          dsimp [add]
          rw [ite_eq_right (by rw [hsmd0]; exact hfac)]
          have : 152 ≤ fric zi := by dsimp [zi]; unfold fric; split <;> decide
          omega
        have hmax_ge : 1 ≤ maxR := by dsimp [maxR, yi, capR]; split <;> decide
        have hda := Nat.div_add_mod add 256
        dsimp [sp2t] at hsp2_0 ⊢; unfold horizStep at hsp2_0 ⊢
        by_cases hrun : vj.state = 0 ∨ lr ≠ 0
        · simp only [hrun, ↓reduceIte, hvx1_0.1, hvx1_0.2, show s8 0 = 0 by decide, UInt8.toNat_zero] at hsp2_0 ⊢
          by_cases hA : (lr &&& s.col) &&& 1 ≠ 0 ∨ (lr &&& s.col = 0 ∧ (0 : Int) < 0)
          · exfalso; simp only [hA, ↓reduceIte] at hsp2_0; split at hsp2_0 <;> omega
          · simp only [hA, ↓reduceIte] at hsp2_0 ⊢
            by_cases hB : (lr &&& s.col) &&& 2 ≠ 0 ∨ (lr &&& s.col = 0 ∧ (0 : Int) < 0)
            · exfalso; simp only [hB, ↓reduceIte] at hsp2_0
              by_cases hng : add % 256 > 0
              · simp only [hng, ↓reduceIte] at hsp2_0; split at hsp2_0 <;> omega
              · simp only [hng, ↓reduceIte] at hsp2_0; split at hsp2_0 <;> omega
            · simp only [hB, ↓reduceIte]
        · simp only [hrun, ↓reduceIte, hvx1_0.2, UInt8.toNat_zero]
    have hg : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
        {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
        vx2 = 0 → xmf2 = 0 →
        let t := if c1 then if c2 then (y &&& 0xF0, (0 : UInt8), (0 : UInt8), 0, vx2, xmf2, 0xFF)
                 else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
                 else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
        t.2.2.2.2.1 = 0 ∧ t.2.2.2.2.2.1 = 0 := by
      intro c1 c2 _ _ _ _ _ _ _ _ _ h1 h2
      by_cases hc1 : c1
      · by_cases hc2 : c2 <;> simp [hc1, hc2, h1, h2]
      · simp [hc1, h1, h2]
    unfold stepWarp; dsimp only
    exact hg (by change b8 sp2t.1 = 0; rw [hsp2_0]; decide)
             (by change UInt8.ofNat sp2t.2 = 0; rw [hmf2_0]; decide)
  have hfac_le3' : (stepWarp s p).facing ≤ 3 := by
    change vx1t.2.2.2.2 ≤ 3
    have hlr_le3 : lr ≤ 3 := by
      dsimp [lr]; split
      · decide
      · exact Nat.and_le_right
    dsimp [vx1t]; unfold vx1Step
    by_cases hst : vj.state = 0
    · simp only [hst, ↓reduceIte]
      by_cases hlr : lr ≠ 0 <;> simp [hlr, hfac_le3, hlr_le3]
    · simp [hst, hfac_le3]
  have hmd_le3' : (stepWarp s p).md ≤ 3 := by
    change (if sp2t.1 ≠ 0 then (if 0 < sp2t.1 then 1 else 2) else vx1t.2.2.1) ≤ 3
    by_cases hne : sp2t.1 ≠ 0
    · rw [ite_eq_left hne]; split <;> decide
    · rw [ite_eq_right hne]
      dsimp [vx1t]; unfold vx1Step
      by_cases hst : vj.state = 0
      · simp only [hst, ↓reduceIte]
        by_cases h28 : (s8 s.vx).natAbs ≥ 28
        · simp [h28, hmd_le3]
        · simp only [h28, ↓reduceIte]
          by_cases hp7 : p &&& 0x7F ≠ 0
          · rw [ite_eq_left hp7]
            by_cases hlm : lr = s.md
            · rw [ite_eq_left hlm]; exact hmd_le3
            · rw [ite_eq_right hlm]
              by_cases h11 : (s8 s.vx).natAbs < 0x0B
              · rw [ite_eq_left h11]; exact hfac_le3
              · rw [ite_eq_right h11]; exact hmd_le3
          · rw [ite_eq_right hp7]; exact hmd_le3
      · simp [hst, hmd_le3]
  exact ⟨hinv', hfac', hmd0', hfac_le3', hmd_le3'⟩

theorem runWarp7246_warpInv72 (ps : Nat → Nat) : ∀ k, WarpInv72 (runWarp7246 ps k)
  | 0 => entry7246_warpInv72
  | k + 1 => stepWarp_warpInv72 (runWarp7246 ps k) (ps k) (runWarp7246_warpInv72 ps k)

theorem runWarp7246_warpInv (ps : Nat → Nat) (k : Nat) : WarpInv (runWarp7246 ps k) :=
  (runWarp7246_warpInv72 ps k).1

def signedV (s : FState) : Int := s8 s.vx * 256 + s.xmf.toNat

private theorem stepWarp_signedV_abs_le (s : FState) (p : Nat) (hinv : WarpInv s) :
    (signedV (stepWarp s p)).natAbs ≤ (signedV s).natAbs + 456 := by
  have hlo := hinv.1.2.1; have hhi := hinv.1.2.2.1
  let pv0 : VState :=
    ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
     p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
  let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
  let vj := if pji then initJump pv0 else pv0
  let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
  let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
  let maxR := capR yi
  let add := if s.facing = s.md then fric zi else 2 * fric zi
  let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
  let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
  have hmaxB := capR_bounds yi
  have hmax_ge1 : 1 ≤ maxR := by dsimp [maxR, yi, capR]; split <;> decide
  have hadd_le : add ≤ 456 := by
    have hf : fric zi ≤ 228 := by dsimp [zi]; unfold fric; split <;> decide
    dsimp [add]; split <;> omega
  have hvx1 := vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
  have hband := horizStep_band vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
    hmaxB.1 hmaxB.2 hvx1.1 hvx1.2.1
  have hs8_eq : s8 (b8 sp2t.1) = sp2t.1 :=
    s8_b8_band (Int.le_trans (by decide) hband.1) (Int.le_trans hband.2 (by decide))
  have hsp1_abs : (s8 vx1t.1 * 256 + vx1t.2.1.toNat).natAbs ≤ (signedV s).natAbs := by
    unfold signedV
    rcases hvx1.2.2 with ⟨hv, hm⟩ | ⟨hv, hm⟩
    · rw [hv, hm]; exact Nat.le_refl _
    · rw [hv, hm]; simp [show s8 0 = 0 by decide]
  have hmf1_lt := vx1t.2.1.toNat_lt
  have hsp2_abs : (sp2t.1 * 256 + sp2t.2).natAbs ≤ (signedV s).natAbs + 456 ∧ sp2t.2 < 256 := by
    have hdm := Nat.div_add_mod (vx1t.2.1.toNat + add) 256
    have hmod := Nat.mod_lt (vx1t.2.1.toNat + add) (by decide : 0 < 256)
    have hdm_a := Nat.div_add_mod add 256
    have hmd2 := Nat.mod_lt (vx1t.2.1.toNat + 256 - add % 256) (by decide : 0 < 256)
    dsimp [sp2t]; unfold horizStep
    by_cases hrun : vj.state = 0 ∨ lr ≠ 0
    · simp only [hrun, ↓reduceIte]
      by_cases hA : (lr &&& s.col) &&& 1 ≠ 0 ∨ ((lr &&& s.col) = 0 ∧ s8 vx1t.1 < 0)
      · simp only [hA, ↓reduceIte]
        by_cases hsp : maxR ≤ s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat)
        · simp only [hsp, ↓reduceIte]; exact ⟨by omega, hmod⟩
        · simp only [hsp, ↓reduceIte]; exact ⟨by omega, hmod⟩
      · simp only [hA, ↓reduceIte]
        by_cases hB : (lr &&& s.col) &&& 2 ≠ 0 ∨ ((lr &&& s.col) = 0 ∧ 0 < s8 vx1t.1)
        · simp only [hB, ↓reduceIte]
          by_cases hneg : add % 256 > vx1t.2.1.toNat
          · simp only [hneg, ↓reduceIte]
            by_cases hsp : s8 vx1t.1 - ((add / 256 : Nat) : Int) - 1 < -maxR
            · simp only [hsp, ↓reduceIte]; exact ⟨by omega, hmd2⟩
            · simp only [hsp, ↓reduceIte]
              have hlo' : (vx1t.2.1.toNat + 256 - add % 256) % 256 = vx1t.2.1.toNat + 256 - add % 256 := by omega
              rw [hlo']; exact ⟨by omega, by omega⟩
          · simp only [hneg, ↓reduceIte]
            by_cases hsp : s8 vx1t.1 - ((add / 256 : Nat) : Int) - 0 < -maxR
            · simp only [hsp, ↓reduceIte]; exact ⟨by omega, hmd2⟩
            · simp only [hsp, ↓reduceIte]
              have hlo' : (vx1t.2.1.toNat + 256 - add % 256) % 256 = vx1t.2.1.toNat - add % 256 := by omega
              rw [hlo']; exact ⟨by omega, by omega⟩
        · simp only [hB, ↓reduceIte]; exact ⟨by omega, hmf1_lt⟩
    · simp only [hrun, ↓reduceIte]; exact ⟨by omega, hmf1_lt⟩
  have hmf2_eq : (UInt8.ofNat sp2t.2).toNat = sp2t.2 := by
    change sp2t.2 % 256 = sp2t.2; omega
  have hcol : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
      {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
      vx2 = b8 sp2t.1 → xmf2 = UInt8.ofNat sp2t.2 →
      let t := if c1 then if c2 then (y &&& 0xF0, (0 : UInt8), (0 : UInt8), 0, vx2, xmf2, 0xFF)
               else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
               else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
      (s8 t.2.2.2.2.1 * 256 + t.2.2.2.2.2.1.toNat).natAbs ≤ (signedV s).natAbs + 456 := by
    intro c1 c2 _ _ _ _ _ _ _ _ _ hvxE hmfE
    subst hvxE; subst hmfE
    have hok : (s8 (b8 sp2t.1) * 256 + (UInt8.ofNat sp2t.2).toNat).natAbs ≤ (signedV s).natAbs + 456 := by
      rw [hs8_eq, hmf2_eq]; exact hsp2_abs.1
    have h0ok : (s8 (0 : UInt8) * 256 + (0 : UInt8).toNat).natAbs ≤ (signedV s).natAbs + 456 := by
      have h0 : s8 0 = 0 := by decide
      have hm0 : (0 : UInt8).toNat = 0 := rfl
      rw [h0, hm0]; exact Nat.zero_le _
    by_cases hc1 : c1
    · by_cases hc2 : c2
      · simp only [hc1, hc2, ↓reduceIte]; exact hok
      · simp only [hc1, hc2, ↓reduceIte]; exact h0ok
    · simp only [hc1, ↓reduceIte]; exact hok
  unfold stepWarp signedV; dsimp only; exact hcol rfl rfl

theorem runWarp7246_signedV_abs_le (ps : Nat → Nat) : ∀ k,
    (signedV (runWarp7246 ps k)).natAbs ≤ k * 456
  | 0 => by simp [runWarp7246, entry7246, signedV, s8]
  | k + 1 => by
    have ih := runWarp7246_signedV_abs_le ps k
    have hs := stepWarp_signedV_abs_le (runWarp7246 ps k) (ps k) (runWarp7246_warpInv ps k)
    change (signedV (stepWarp (runWarp7246 ps k) (ps k))).natAbs ≤ (k + 1) * 456
    omega

private theorem runWarp7246_abs_lt_28_of_le_15 (ps : Nat → Nat) (k : Nat) (hk : k ≤ 15) :
    (s8 (runWarp7246 ps k).vx).natAbs < 28 := by
  have hb := runWarp7246_signedV_abs_le ps k
  unfold signedV at hb
  have hm := (runWarp7246 ps k).xmf.toNat_lt
  omega

private theorem stepWarp_rspd_le_of_abs_lt_28 (s : FState) (p : Nat)
    (hlt : (s8 s.vx).natAbs < 28) (hr : (stepWarp s p).rspd = true) :
    s.rspd = true := by
  let v0 : VState :=
    { y := s.y, yhi := s.yhi, spd := s.vy, mf := s.ymf, dum := s.dum,
      force := s.vf, forceDown := s.vfd, state := s.state, xabs := (s8 s.vx).natAbs,
      ab := p &&& 0xC0, abPrev := s.abPrev, orig := s.orig, diff := s.diff,
      swim := false, whirl := false }
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let vj := if s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1 then initJump v0 else v0
  have hr' : (vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p).2.2.2.1 = true := hr
  unfold vx1Step at hr'
  by_cases hst : vj.state = 0
  · rw [ite_eq_left hst] at hr'
    dsimp only at hr'
    have h28 : ¬((s8 s.vx).natAbs ≥ 28) := by omega
    rw [ite_eq_right h28] at hr'
    by_cases hp7 : p &&& 0x7F ≠ 0
    · rw [ite_eq_left hp7] at hr'
      by_cases hlm : lr = s.md
      · rw [ite_eq_left hlm] at hr'; cases hr'
      · rw [ite_eq_right hlm] at hr'
        by_cases h11 : (s8 s.vx).natAbs < 0x0B
        · rwa [ite_eq_left h11] at hr'
        · rwa [ite_eq_right h11] at hr'
    · rwa [ite_eq_right hp7] at hr'
  · rwa [ite_eq_right hst] at hr'

def v0ROf (s : FState) : Nat :=
  if s8 s.vx < 0 then 0 else (s8 s.vx).toNat * 256 + s.xmf.toNat

def fnmOf (s : FState) : Bool := decide (s.facing ≠ s.md)

/-- Sound monotone rightward-velocity abstraction `(v, rspd, rtmr, fnm, m3, max_x)`. -/
structure XNode where
  v : Nat
  rspd : Bool
  rtmr : Nat
  fnm : Bool
  m3 : Bool
  x : Nat
deriving DecidableEq, BEq, Repr

def xNodeKey (n : XNode) : Nat :=
  n.v * 128 + n.rtmr * 8 + (if n.rspd then 4 else 0) + (if n.fnm then 2 else 0) + (if n.m3 then 1 else 0)

def XLe (s : FState) (n : XNode) : Prop :=
  s.x24 ≤ n.x ∧ v0ROf s ≤ n.v ∧ (s.rspd = true → n.rspd = true) ∧
  s.rtmr ≤ n.rtmr ∧ (fnmOf s = true → n.fnm = true) ∧ (s.md = 3 → n.m3 = true)

def runMonoRSimple : Nat → Nat → Nat → Nat
  | 0, x, _ => x
  | k + 1, x, v =>
    let v' := Nat.min (40 * 256 + 255) (v + 456)
    runMonoRSimple k (x + 16 * (v' / 256)) v'

private theorem runMonoRSimple_mono : ∀ (k : Nat) {x1 x2 v1 v2 : Nat},
    x1 ≤ x2 → v1 ≤ v2 → runMonoRSimple k x1 v1 ≤ runMonoRSimple k x2 v2
  | 0, _, _, _, _, hx, _ => hx
  | k + 1, x1, x2, v1, v2, hx, hv => by
    unfold runMonoRSimple
    have hv' : Nat.min (40 * 256 + 255) (v1 + 456) ≤ Nat.min (40 * 256 + 255) (v2 + 456) := by
      simp only [Nat.min_def]; split <;> split <;> omega
    have hdiv : Nat.min (40 * 256 + 255) (v1 + 456) / 256 ≤ Nat.min (40 * 256 + 255) (v2 + 456) / 256 :=
      Nat.div_le_div_right hv'
    exact runMonoRSimple_mono k (by omega) hv'

/-- Sound monotone transition list covering **all `256` controller bytes** of `stepWarp`,
including `s.md = 0` (`B`), `s.md = 3` (`L+R`), and `s.vx ≤ -28` (`rspd` latch only possible for `k ≥ 16`). -/
def xNodeStep (allowR : Bool) (n : XNode) : List XNode :=
  let rtmr0 := if 0 < n.rtmr then n.rtmr - 1 else 0
  let vx := n.v / 256
  let frG := if n.rspd || decide (33 ≤ vx) then 208 else 152
  let mk (cap fr : Nat) (rspd2 : Bool) (rtmr2 : Nat) (fnm2 : Bool) : XNode :=
    let add := if n.fnm then 2 * fr else fr
    let v2 := Nat.min (cap * 256 + 255) (n.v + add)
    { v := v2, rspd := rspd2, rtmr := rtmr2, fnm := fnm2, m3 := false, x := n.x + 16 * (v2 / 256) }
  let cap0 := if 0 < rtmr0 then 40 else 24
  let fr0 := if 0 < rtmr0 then 228 else frG
  let rG := decide (28 ≤ vx)
  let rA := if 28 ≤ vx then true else n.rspd
  let gB0 := mk cap0 fr0 rG rtmr0 false
  let gB1 := mk 40 228 rG 10 false
  let capA := if 25 ≤ vx then 40 else 24
  let frA := if 25 ≤ vx then 228 else frG
  let air := mk capA frA rA rtmr0 n.fnm
  let extraR : List XNode :=
    if allowR && !n.rspd then [{ v := 0, rspd := true, rtmr := 10, fnm := true, m3 := false, x := n.x }]
    else []
  let extraV0 : List XNode :=
    [{ v := 0, rspd := n.rspd, rtmr := 10, fnm := true, m3 := false, x := n.x }]
  let extraM3 : List XNode :=
    if n.m3 then
      [{ v := 255, rspd := n.rspd, rtmr := 10, fnm := true, m3 := true, x := n.x },
       { v := if n.fnm then 711 else 483, rspd := n.rspd, rtmr := 10, fnm := true, m3 := false,
         x := n.x + (if n.fnm then 32 else 16) }]
    else
      [{ v := 0, rspd := n.rspd, rtmr := rtmr0, fnm := false, m3 := true, x := n.x }]
  let core : List XNode :=
    if !n.fnm then
      let gLR0 : XNode := { v := frG, rspd := n.rspd, rtmr := rtmr0, fnm := true, m3 := false, x := n.x }
      let vAir2 := Nat.min 463 (n.v + frG)
      let airFlip : XNode := { v := vAir2, rspd := n.rspd, rtmr := rtmr0, fnm := true, m3 := false, x := n.x + 16 * (vAir2 / 256) }
      if 11 ≤ vx then
        let gLR := mk 24 frG rA rtmr0 true
        let vD := if 152 ≤ n.v then n.v - 152 else 0
        let gL : XNode := { v := vD, rspd := rA, rtmr := rtmr0, fnm := true, m3 := false, x := n.x + 16 * (vD / 256) }
        [gB0, gB1, air, gLR0, gLR, gL, airFlip]
      else
        [gB0, gB1, air, gLR0, airFlip]
    else if 28 ≤ vx then
      let gLR := mk 24 frG true rtmr0 true
      let vD := if 152 ≤ n.v then n.v - 152 else 0
      let gL : XNode := { v := vD, rspd := true, rtmr := rtmr0, fnm := true, m3 := false, x := n.x + 16 * (vD / 256) }
      [gB0, gB1, air, gLR, gL]
    else
      [gB0, gB1, air]
  core ++ extraR ++ extraV0 ++ extraM3

def dedupMaxXGo : List XNode → List XNode
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
    if xNodeKey a = xNodeKey b then
      dedupMaxXGo ((if a.x ≤ b.x then b else a) :: rest)
    else a :: dedupMaxXGo (b :: rest)
termination_by l => l.length

def dedupMaxX (xs : List XNode) : List XNode :=
  dedupMaxXGo (xs.mergeSort (fun a b => decide (xNodeKey a ≤ xNodeKey b)))

def soundXFrontier : Nat → List XNode
  | 0 => [{ v := 0, rspd := false, rtmr := 0, fnm := true, m3 := false, x := warpEntryX24 }]
  | k + 1 =>
    let allowR := decide (16 ≤ k)
    let raw := (soundXFrontier k).foldl (fun acc n =>
      (xNodeStep allowR n).foldl (fun acc' m =>
        if runMonoRSimple (32 - (k + 1)) m.x m.v ≤ 16208 then acc' else m :: acc') acc) []
    dedupMaxX raw

/-- **Exact `t = 0..32` sound-abstraction emptiness certificate (`peak = 468`, empty at `t = 32`):** -/
theorem soundXFrontier_empty_at_32 : soundXFrontier 32 = [] := by
  native_decide

private theorem runMonoRSimple_ge_x : ∀ (k x v : Nat), x ≤ runMonoRSimple k x v
  | 0, _, _ => Nat.le_refl _
  | k + 1, x, v => by
    unfold runMonoRSimple
    exact Nat.le_trans (Nat.le_add_right _ _) (runMonoRSimple_ge_x k _ _)

private theorem mem_dedupMaxXGo {a : XNode} : ∀ {l : List XNode},
    a ∈ l → ∃ m ∈ dedupMaxXGo l, xNodeKey m = xNodeKey a ∧ a.x ≤ m.x
  | [], h => by cases h
  | [x], h => by
    simp only [List.mem_singleton] at h; subst h
    exact ⟨a, by simp [dedupMaxXGo], rfl, Nat.le_refl _⟩
  | x :: y :: rest, h => by
    rw [dedupMaxXGo]
    by_cases hk : xNodeKey x = xNodeKey y
    · simp only [hk, ↓reduceIte]
      have hmem' : ∃ z ∈ (if x.x ≤ y.x then y else x) :: rest, xNodeKey z = xNodeKey a ∧ a.x ≤ z.x := by
        cases List.mem_cons.mp h with
        | inl heq =>
          subst heq
          by_cases hxy : a.x ≤ y.x
          · exact ⟨y, by simp [hxy], hk.symm, hxy⟩
          · exact ⟨a, by simp [hxy], rfl, Nat.le_refl _⟩
        | inr hrest =>
          cases List.mem_cons.mp hrest with
          | inl heq =>
            subst heq
            by_cases hxy : x.x ≤ a.x
            · exact ⟨a, by simp [hxy], rfl, Nat.le_refl _⟩
            · exact ⟨x, by simp [hxy], hk, by omega⟩
          | inr hr => exact ⟨a, List.mem_cons_of_mem _ hr, rfl, Nat.le_refl _⟩
      obtain ⟨z, hz, hkz, hxz⟩ := hmem'
      obtain ⟨m, hm, hkm, hzm⟩ := mem_dedupMaxXGo hz
      exact ⟨m, hm, hkm.trans hkz, Nat.le_trans hxz hzm⟩
    · simp only [hk, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hrest
      · exact ⟨a, List.mem_cons_self .., rfl, Nat.le_refl _⟩
      · obtain ⟨m, hm, hkm, hxm⟩ := mem_dedupMaxXGo hrest
        exact ⟨m, List.mem_cons_of_mem _ hm, hkm, hxm⟩
termination_by l => l.length

private theorem mem_dedupMaxX {xs : List XNode} {a : XNode} (h : a ∈ xs) :
    ∃ m ∈ dedupMaxX xs, xNodeKey m = xNodeKey a ∧ a.x ≤ m.x := by
  unfold dedupMaxX
  have hm : a ∈ xs.mergeSort (fun x y => decide (xNodeKey x ≤ xNodeKey y)) :=
    (List.Perm.mem_iff (List.mergeSort_perm xs _)).mpr h
  exact mem_dedupMaxXGo hm

private theorem xNodeKey_eq_fields {a b : XNode}
    (ha : a.rtmr ≤ 10) (hb : b.rtmr ≤ 10)
    (h : xNodeKey a = xNodeKey b) :
    a.v = b.v ∧ a.rspd = b.rspd ∧ a.rtmr = b.rtmr ∧ a.fnm = b.fnm ∧ a.m3 = b.m3 := by
  unfold xNodeKey at h
  cases hr1 : a.rspd <;> cases hr2 : b.rspd <;>
  cases hf1 : a.fnm <;> cases hf2 : b.fnm <;>
  cases hm1 : a.m3 <;> cases hm2 : b.m3 <;>
    simp only [hr1, hr2, hf1, hf2, hm1, hm2, ↓reduceIte, Bool.false_eq_true] at h <;>
    first | exact ⟨by omega, rfl, by omega, rfl, rfl⟩ | omega

private theorem xNodeStep_rtmr_le {allowR : Bool} {n m : XNode}
    (hr : n.rtmr ≤ 10) (hm : m ∈ xNodeStep allowR n) :
    m.rtmr ≤ 10 := by
  have hrt0 : (if 0 < n.rtmr then n.rtmr - 1 else 0) ≤ 10 := by
    by_cases h : 0 < n.rtmr
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; decide
  unfold xNodeStep at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hcore | hR) | hV0) | hM3
  · by_cases hf : n.fnm = false
    · simp only [hf, Bool.not_false, ↓reduceIte] at hcore
      by_cases h11 : 11 ≤ n.v / 256
      · simp only [h11, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcore
        rcases hcore with h | h | h | h | h | h | h <;> (subst h; first | exact hrt0 | exact Nat.le_refl 10)
      · simp only [h11, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcore
        rcases hcore with h | h | h | h | h <;> (subst h; first | exact hrt0 | exact Nat.le_refl 10)
    · have hfT : n.fnm = true := by cases h' : n.fnm <;> simp_all
      simp only [hfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcore
      by_cases h28 : 28 ≤ n.v / 256
      · simp only [h28, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcore
        rcases hcore with h | h | h | h | h <;> (subst h; first | exact hrt0 | exact Nat.le_refl 10)
      · simp only [h28, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcore
        rcases hcore with h | h | h <;> (subst h; first | exact hrt0 | exact Nat.le_refl 10)
  · by_cases hA : (allowR && !n.rspd) = true
    · rw [ite_eq_left hA, List.mem_singleton] at hR; rw [hR]; exact Nat.le_refl 10
    · rw [ite_eq_right hA] at hR; cases hR
  · rw [List.mem_singleton] at hV0; rw [hV0]; exact Nat.le_refl 10
  · by_cases hm3 : n.m3 = true
    · rw [ite_eq_left hm3] at hM3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM3
      rcases hM3 with h | h <;> (rw [h]; exact Nat.le_refl 10)
    · rw [ite_eq_right hm3, List.mem_singleton] at hM3; rw [hM3]; exact hrt0

private theorem dedupMaxXGo_rtmr_le : ∀ (len : Nat) (ll : List XNode),
    ll.length ≤ len → (∀ x ∈ ll, x.rtmr ≤ 10) → ∀ m ∈ dedupMaxXGo ll, m.rtmr ≤ 10
  | 0, [], _, _, _, h => by simp [dedupMaxXGo] at h
  | 0, _ :: _, hlen, _, _, _ => by simp at hlen
  | len' + 1, [], _, _, _, h => by simp [dedupMaxXGo] at h
  | len' + 1, [x], _, hall, m, h => by
    simp only [dedupMaxXGo, List.mem_singleton] at h; rw [h]; exact hall x (List.mem_cons_self ..)
  | len' + 1, x :: y :: r, hlen, hall, m, h => by
    rw [dedupMaxXGo] at h
    by_cases hk : xNodeKey x = xNodeKey y
    · simp only [hk, ↓reduceIte] at h
      apply dedupMaxXGo_rtmr_le len' ((if x.x ≤ y.x then y else x) :: r) (by simp at hlen ⊢; omega) _ m h
      intro z hz
      cases List.mem_cons.mp hz with
      | inl heq =>
        rw [heq]; by_cases hxy : x.x ≤ y.x
        · rw [ite_eq_left hxy]; exact hall y (by simp)
        · rw [ite_eq_right hxy]; exact hall x (by simp)
      | inr hr => exact hall z (by simp [hr])
    · simp only [hk, ↓reduceIte] at h
      cases List.mem_cons.mp h with
      | inl heq => rw [heq]; exact hall x (by simp)
      | inr hr => exact dedupMaxXGo_rtmr_le len' (y :: r) (by simp at hlen ⊢; omega)
                    (fun z hz => hall z (by simp [hz])) m hr

private theorem soundXFrontier_rtmr_le : ∀ k n, n ∈ soundXFrontier k → n.rtmr ≤ 10
  | 0, n, h => by simp [soundXFrontier] at h; subst h; decide
  | k + 1, n, h => by
    unfold soundXFrontier at h
    apply dedupMaxXGo_rtmr_le _ _ (Nat.le_refl _) _ n h
    intro x hx
    have hperm := (List.Perm.mem_iff (List.mergeSort_perm _ _)).mp hx
    have hfold : ∀ (front init : List XNode),
        (∀ y ∈ init, y.rtmr ≤ 10) → (∀ y ∈ front, y.rtmr ≤ 10) →
        ∀ z ∈ front.foldl (fun acc n' =>
          (xNodeStep (decide (16 ≤ k)) n').foldl (fun acc' m =>
            if runMonoRSimple (32 - (k + 1)) m.x m.v ≤ 16208 then acc' else m :: acc') acc) init,
        z.rtmr ≤ 10 := by
      have hin : ∀ (ms init : List XNode),
          (∀ m ∈ ms, m.rtmr ≤ 10) → (∀ y ∈ init, y.rtmr ≤ 10) →
          ∀ z ∈ ms.foldl (fun acc' m =>
            if runMonoRSimple (32 - (k + 1)) m.x m.v ≤ 16208 then acc' else m :: acc') init,
          z.rtmr ≤ 10 := by
        intro ms
        induction ms with
        | nil => intro init _ hi z hz; exact hi z hz
        | cons m rest ih =>
          intro init hms hi z hz; simp only [List.foldl_cons] at hz
          apply ih _ (fun y hy => hms y (List.mem_cons_of_mem _ hy)) _ z hz
          intro y hy; split at hy
          · exact hi y hy
          · cases List.mem_cons.mp hy with
            | inl heq => rw [heq]; exact hms m (List.mem_cons_self ..)
            | inr hy' => exact hi y hy'
      intro front
      induction front with
      | nil => intro init hi _ z hz; exact hi z hz
      | cons n' rest ih =>
        intro init hi hf z hz; simp only [List.foldl_cons] at hz
        apply ih _ _ (fun y hy => hf y (List.mem_cons_of_mem _ hy)) z hz
        exact hin (xNodeStep (decide (16 ≤ k)) n') init
          (fun m hm => xNodeStep_rtmr_le (hf n' (List.mem_cons_self ..)) hm) hi
    exact hfold (soundXFrontier k) [] (fun _ hy => by cases hy) (soundXFrontier_rtmr_le k) x hperm

private theorem foldl_soundX_mem (k : Nat) (n0 m0 : XNode) (front init : List XNode)
    (hn0 : n0 ∈ front) (hm0 : m0 ∈ xNodeStep (decide (16 ≤ k)) n0)
    (hkeep : 16208 < runMonoRSimple (32 - (k + 1)) m0.x m0.v) :
    m0 ∈ front.foldl (fun acc n =>
      (xNodeStep (decide (16 ≤ k)) n).foldl (fun acc' m =>
        if runMonoRSimple (32 - (k + 1)) m.x m.v ≤ 16208 then acc' else m :: acc') acc) init := by
  have hinner : ∀ (ms acc : List XNode) (a : XNode),
      (a ∈ acc ∨ (m0 ∈ ms ∧ a = m0)) →
      a ∈ ms.foldl (fun acc' m =>
        if runMonoRSimple (32 - (k + 1)) m.x m.v ≤ 16208 then acc' else m :: acc') acc := by
    intro ms
    induction ms with
    | nil => intro acc a ha; rcases ha with h | ⟨hm, _⟩; exact h; cases hm
    | cons m rest ih =>
      intro acc a ha; simp only [List.foldl_cons]; apply ih
      rcases ha with ha' | ⟨hm, rfl⟩
      · left; split; exact ha'; exact List.mem_cons_of_mem _ ha'
      · cases List.mem_cons.mp hm with
        | inl heq => subst heq; left; rw [ite_eq_right (by omega)]; exact List.mem_cons_self ..
        | inr hr => exact Or.inr ⟨hr, rfl⟩
  have hmono : ∀ (l acc : List XNode) (a : XNode), a ∈ acc →
      a ∈ l.foldl (fun acc n =>
        (xNodeStep (decide (16 ≤ k)) n).foldl (fun acc' m =>
          if runMonoRSimple (32 - (k + 1)) m.x m.v ≤ 16208 then acc' else m :: acc') acc) acc := by
    have hin : ∀ (ms acc : List XNode) (a : XNode), a ∈ acc →
        a ∈ ms.foldl (fun acc' m =>
          if runMonoRSimple (32 - (k + 1)) m.x m.v ≤ 16208 then acc' else m :: acc') acc := by
      intro ms
      induction ms with
      | nil => intro acc a ha; exact ha
      | cons m rest ih => intro acc a ha; simp only [List.foldl_cons]; apply ih; split; exact ha; exact List.mem_cons_of_mem _ ha
    intro l
    induction l with
    | nil => intro acc a ha; exact ha
    | cons n rest ih => intro acc a ha; simp only [List.foldl_cons]; exact ih _ _ (hin _ _ _ ha)
  induction front generalizing init with
  | nil => cases hn0
  | cons n rest ih =>
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hn0 with
    | inl heq => subst heq; exact hmono rest _ _ (hinner (xNodeStep (decide (16 ≤ k)) n0) init _ (Or.inr ⟨hm0, rfl⟩))
    | inr hr => exact ih _ hr

private theorem horizStep_r_le (vj_st lr lrA : Nat) (sp1 : Int) (mf1 : Nat) (maxR : Int) (add : Nat)
    (cap addMax vN : Nat)
    (hmax_ge1 : 1 ≤ maxR) (hmax_le : maxR ≤ cap) (hadd_le : add ≤ addMax)
    (hlrA : lrA ≤ 3) (hA_or_cap : lrA &&& 1 ≠ 0 ∨ sp1 ≤ cap)
    (hzero_lrA : lr = 0 → lrA = 0)
    (hmf : mf1 < 256) (hv1_le : sp1 * 256 + mf1 ≤ (vN : Int)) :
    let r := horizStep vj_st lr lrA sp1 mf1 maxR add
    r.1 * 256 + r.2 ≤ ((Nat.min (cap * 256 + 255) (vN + addMax) : Nat) : Int) ∧
    r.2 < 256 := by
  have hmod : (mf1 + add) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hdm := Nat.div_add_mod (mf1 + add) 256
  have hmd2 := Nat.mod_lt (mf1 + 256 - add % 256) (by decide : 0 < 256)
  have hdm_a := Nat.div_add_mod add 256
  have hmin_of : ∀ z : Int, z ≤ cap * 256 + 255 → z ≤ (vN : Int) + addMax →
      z ≤ ((Nat.min (cap * 256 + 255) (vN + addMax) : Nat) : Int) := by
    intro z h1 h2; by_cases hm : cap * 256 + 255 ≤ vN + addMax <;> simp only [Nat.min_def, hm, ↓reduceIte] <;> omega
  unfold horizStep
  by_cases hrun : vj_st = 0 ∨ lr ≠ 0
  · simp only [hrun, ↓reduceIte]
    by_cases hA : lrA &&& 1 ≠ 0 ∨ (lrA = 0 ∧ sp1 < 0)
    · simp only [hA, ↓reduceIte]
      by_cases hsp : maxR ≤ sp1 + ((mf1 + add) / 256 : Nat)
      · simp only [hsp, ↓reduceIte]; exact ⟨hmin_of _ (by omega) (by omega), hmod⟩
      · simp only [hsp, ↓reduceIte]; exact ⟨hmin_of _ (by omega) (by omega), hmod⟩
    · simp only [hA, ↓reduceIte]
      have hsp_cap : sp1 ≤ cap := by rcases hA_or_cap with h1 | h2; exact absurd (Or.inl h1) hA; exact h2
      by_cases hB : lrA &&& 2 ≠ 0 ∨ (lrA = 0 ∧ 0 < sp1)
      · simp only [hB, ↓reduceIte]
        by_cases hneg : add % 256 > mf1
        · simp only [hneg, ↓reduceIte]
          by_cases hsp : sp1 - ((add / 256 : Nat) : Int) - 1 < -maxR
          · simp only [hsp, ↓reduceIte]; exact ⟨hmin_of _ (by omega) (by omega), hmd2⟩
          · simp only [hsp, ↓reduceIte]
            have hlo : (mf1 + 256 - add % 256) % 256 = mf1 + 256 - add % 256 := by omega
            rw [hlo]; exact ⟨hmin_of _ (by omega) (by omega), by omega⟩
        · simp only [hneg, ↓reduceIte]
          by_cases hsp : sp1 - ((add / 256 : Nat) : Int) - 0 < -maxR
          · simp only [hsp, ↓reduceIte]; exact ⟨hmin_of _ (by omega) (by omega), hmd2⟩
          · simp only [hsp, ↓reduceIte]
            have hlo : (mf1 + 256 - add % 256) % 256 = mf1 - add % 256 := by omega
            rw [hlo]; exact ⟨hmin_of _ (by omega) (by omega), by omega⟩
      · simp only [hB, ↓reduceIte]; exact ⟨hmin_of _ (by omega) (by omega), hmf⟩
  · simp only [hrun, ↓reduceIte]
    have hsp_cap : sp1 ≤ cap := by
      rcases hA_or_cap with h1 | h2
      · have hlr0 : lr = 0 := by omega
        rw [hzero_lrA hlr0] at h1; exact absurd h1 (by decide)
      · exact h2
    exact ⟨hmin_of _ (by omega) (by omega), hmf⟩

private theorem horizStep_decel_le (vj_st lr lrA : Nat) (sp1 : Int) (mf1 : Nat) (maxR : Int) (add : Nat)
    (vN : Nat) (hmax_ge1 : 1 ≤ maxR) (hadd_ge : 152 ≤ add) (hmf : mf1 < 256)
    (hB : lrA &&& 2 ≠ 0 ∨ (lrA = 0 ∧ 0 < sp1))
    (hnotA : ¬(lrA &&& 1 ≠ 0 ∨ (lrA = 0 ∧ sp1 < 0)))
    (hrun : vj_st = 0 ∨ lr ≠ 0)
    (hv1_le : sp1 * 256 + mf1 ≤ (vN : Int)) :
    let r := horizStep vj_st lr lrA sp1 mf1 maxR add
    r.1 * 256 + r.2 ≤ ((if 152 ≤ vN then vN - 152 else 0 : Nat) : Int) ∨ r.1 < 0 := by
  have hdm_a := Nat.div_add_mod add 256
  have hmd2 := Nat.mod_lt (mf1 + 256 - add % 256) (by decide : 0 < 256)
  unfold horizStep
  simp only [hrun, hnotA, hB, ↓reduceIte]
  by_cases hneg : add % 256 > mf1
  · simp only [hneg, ↓reduceIte]
    by_cases hsp : sp1 - ((add / 256 : Nat) : Int) - 1 < -maxR
    · simp only [hsp, ↓reduceIte]; right; omega
    · simp only [hsp, ↓reduceIte]
      by_cases hge0 : sp1 - ((add / 256 : Nat) : Int) - 1 < 0
      · right; exact hge0
      · left; have hlo : (mf1 + 256 - add % 256) % 256 = mf1 + 256 - add % 256 := by omega
        rw [hlo]; split <;> omega
  · simp only [hneg, ↓reduceIte]
    by_cases hsp : sp1 - ((add / 256 : Nat) : Int) - 0 < -maxR
    · simp only [hsp, ↓reduceIte]; right; omega
    · simp only [hsp, ↓reduceIte]
      by_cases hge0 : sp1 - ((add / 256 : Nat) : Int) - 0 < 0
      · right; exact hge0
      · left; have hlo : (mf1 + 256 - add % 256) % 256 = mf1 - add % 256 := by omega
        rw [hlo]; split <;> omega

private theorem stepWarp_x24_le_of_v (s : FState) (p : Nat) (hinv : WarpInv s) :
    let v2 := v0ROf (stepWarp s p)
    v2 ≤ Nat.min (40 * 256 + 255) (v0ROf s + 456) ∧
    (stepWarp s p).x24 ≤ s.x24 + 16 * (Nat.min (40 * 256 + 255) (v0ROf s + 456) / 256) := by
  have hlo := hinv.1.2.1; have hhi := hinv.1.2.2.1
  let pv0 : VState :=
    ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
     p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
  let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
  let vj := if pji then initJump pv0 else pv0
  let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
  let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
  let maxR := capR yi
  let add := if s.facing = s.md then fric zi else 2 * fric zi
  let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
  let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
  have hmaxB := capR_bounds yi
  have hadd_le : add ≤ 456 := by
    have hf : fric zi ≤ 228 := by dsimp [zi]; unfold fric; split <;> decide
    dsimp [add]; split <;> omega
  have hvx1 := vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
  have hband := horizStep_band vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
    hmaxB.1 hmaxB.2 hvx1.1 hvx1.2.1
  have hs8_eq : s8 (b8 sp2t.1) = sp2t.1 :=
    s8_b8_band (Int.le_trans (by decide) hband.1) (Int.le_trans hband.2 (by decide))
  have hsp1_le : s8 vx1t.1 * 256 + vx1t.2.1.toNat ≤ (v0ROf s : Int) := by
    have := hvx1.1; have := hvx1.2.1; have := s.xmf.toNat_lt; unfold v0ROf
    rcases hvx1.2.2 with ⟨hv, hm⟩ | ⟨hv, hm⟩
    · rw [hv, hm]; split <;> omega
    · rw [hv, hm]; simp [show s8 0 = 0 by decide]
  have hcap_ge1 : 1 ≤ maxR := by dsimp [maxR, yi, capR]; split <;> decide
  have hcap_ge12 : 12 ≤ maxR := by dsimp [maxR, yi, capR]; split <;> decide
  have hp7_of_bit : ∀ m, (0x7F &&& m = m) → p &&& m ≠ 0 → p &&& 0x7F ≠ 0 := by
    intro m hm hne h0; apply hne
    have := congrArg (· &&& m) h0
    simpa [Nat.and_assoc, hm] using this
  have hlr_le3 : lr ≤ 3 := by
    dsimp [lr]; split
    · decide
    · exact Nat.and_le_right
  have hlrA_le3 : lr &&& s.col ≤ 3 := Nat.le_trans Nat.and_le_left hlr_le3
  have hr := horizStep_r_le vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
    40 456 (v0ROf s) hcap_ge1 hmaxB.2 hadd_le hlrA_le3 (Or.inr hvx1.2.1)
    (fun h0 => by simp [h0]) (UInt8.toNat_lt _) hsp1_le
  have hmf2_eq : (UInt8.ofNat sp2t.2).toNat = sp2t.2 := by
    change sp2t.2 % 256 = sp2t.2; exact Nat.mod_eq_of_lt hr.2
  have hcol : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
      {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
      vx2 = b8 sp2t.1 → xmf2 = UInt8.ofNat sp2t.2 →
      let t := if c1 then if c2 then (y &&& 0xF0, (0 : UInt8), (0 : UInt8), 0, vx2, xmf2, 0xFF)
               else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
               else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
      (if s8 t.2.2.2.2.1 < 0 then 0 else (s8 t.2.2.2.2.1).toNat * 256 + t.2.2.2.2.2.1.toNat) ≤
        Nat.min (40 * 256 + 255) (v0ROf s + 456) := by
    intro c1 c2 _ _ _ _ _ _ _ _ _ hvxE hmfE
    subst hvxE; subst hmfE
    have hok : (if s8 (b8 sp2t.1) < 0 then 0 else (s8 (b8 sp2t.1)).toNat * 256 + (UInt8.ofNat sp2t.2).toNat) ≤
        Nat.min (40 * 256 + 255) (v0ROf s + 456) := by
      have h1 : sp2t.1 * 256 + sp2t.2 ≤ ((Nat.min (40 * 256 + 255) (v0ROf s + 456) : Nat) : Int) := hr.1
      rw [hs8_eq, hmf2_eq]
      by_cases hneg : sp2t.1 < 0
      · rw [ite_eq_left hneg]; exact Nat.zero_le _
      · rw [ite_eq_right hneg]
        have hnn : 0 ≤ sp2t.1 := by omega
        have hcast : ((sp2t.1.toNat * 256 + sp2t.2 : Nat) : Int) ≤ ((Nat.min (40 * 256 + 255) (v0ROf s + 456) : Nat) : Int) := by
          rw [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg hnn]; exact h1
        exact Int.ofNat_le.mp hcast
    have h0ok : (if s8 (0 : UInt8) < 0 then 0 else (s8 (0 : UInt8)).toNat * 256 + (0 : UInt8).toNat) ≤
        Nat.min (40 * 256 + 255) (v0ROf s + 456) := by
      have h0 : s8 0 = 0 := by decide
      rw [h0]; simp only [show ¬((0 : Int) < 0) by decide, ↓reduceIte]; exact Nat.zero_le _
    by_cases hc1 : c1
    · by_cases hc2 : c2
      · simp only [hc1, hc2, ↓reduceIte]; exact hok
      · simp only [hc1, hc2, ↓reduceIte]; exact h0ok
    · simp only [hc1, ↓reduceIte]; exact hok
  refine ⟨by unfold stepWarp v0ROf; dsimp only; exact hcol rfl rfl, ?_⟩
  have hx_eq : (stepWarp s p).x24 = ((s.x24 : Int) + 16 * sp2t.1).toNat := rfl
  have h1 := hr.1; have h2 := hr.2
  rw [hx_eq]
  have h1 : sp2t.1 * 256 + sp2t.2 ≤ ((Nat.min (40 * 256 + 255) (v0ROf s + 456) : Nat) : Int) := hr.1
  have hdm := Nat.div_add_mod (Nat.min (40 * 256 + 255) (v0ROf s + 456)) 256
  have hsp : sp2t.1 ≤ ((Nat.min (40 * 256 + 255) (v0ROf s + 456) / 256 : Nat) : Int) := by
    have hm_le : (Nat.min (40 * 256 + 255) (v0ROf s + 456)) % 256 ≤ 255 :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 256))
    have hnn_b : (0 : Int) ≤ sp2t.2 := Int.natCast_nonneg _
    omega
  omega

private theorem x24_step_le {x y : Nat} {a : Int} {q : Nat} (hxy : x ≤ y) (ha : a ≤ (q : Int)) :
    ((x : Int) + 16 * a).toNat ≤ y + 16 * q := by
  rw [Int.toNat_le]
  have h1 : (x : Int) ≤ (y : Int) := Int.ofNat_le.mpr hxy
  have h2 : 16 * a ≤ 16 * (q : Int) := Int.mul_le_mul_of_nonneg_left ha (by decide)
  rw [Int.natCast_add, Int.natCast_mul]
  exact Int.add_le_add h1 h2

private theorem x24_step_le0 {x y : Nat} {a : Int} (hxy : x ≤ y) (ha : a ≤ 0) :
    ((x : Int) + 16 * a).toNat ≤ y := by
  simpa using x24_step_le (q := 0) hxy ha

/-- **Unconditional `t = 0..32` `stepWarp` prefix soundness (`x24 ≤ 16208` for all 256 bytes, zero `W6`):** -/
theorem stepWarp_xle_xNodeStep (s : FState) (p : Nat) (n : XNode) (allowR : Bool)
    (hinv72 : WarpInv72 s) (hle : XLe s n) (hnrt : n.rtmr ≤ 10)
    (hnoR : allowR = false → (stepWarp s p).rspd = true → s.rspd = true) :
    ∃ m ∈ xNodeStep allowR n, XLe (stepWarp s p) m := by
  obtain ⟨hinv, hfac_nz, hmd0_zero, _, hmd_le3⟩ := hinv72
  have hlo := hinv.1.2.1; have hhi := hinv.1.2.2.1
  have hcol0 := hinv.2.1
  have hmd_neg := hinv.2.2.2.1; have hmd_pos := hinv.2.2.2.2
  obtain ⟨hx_le, hv_le, hr_le, hrt_le, hfnm_le, hm3_le⟩ := hle
  let pv0 : VState :=
    ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
     p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
  let rtmr0N := if 0 < n.rtmr then n.rtmr - 1 else 0
  have hrt0_le : rtmr0 ≤ rtmr0N := by
    by_cases h1 : 0 < s.rtmr <;> by_cases h2 : 0 < n.rtmr <;> simp [rtmr0, rtmr0N, h1, h2] <;> omega
  let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
  let vj := if pji then initJump pv0 else pv0
  let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
  let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
  let maxR := capR yi
  let add := if s.facing = s.md then fric zi else 2 * fric zi
  let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
  let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
  have hcapB := capR_bounds yi
  have hcap_ge1 : 1 ≤ maxR := by dsimp [maxR, yi, capR]; split <;> decide
  have hcap_ge12 : 12 ≤ maxR := by dsimp [maxR, yi, capR]; split <;> decide
  have hp7_of_bit : ∀ m, (0x7F &&& m = m) → p &&& m ≠ 0 → p &&& 0x7F ≠ 0 := by
    intro m hm hne h0; apply hne
    have := congrArg (· &&& m) h0
    simpa [Nat.and_assoc, hm] using this
  have hlr_le3 : lr ≤ 3 := by
    dsimp [lr]; split
    · decide
    · exact Nat.and_le_right
  have hlrA_le3 : lr &&& s.col ≤ 3 := Nat.le_trans Nat.and_le_left hlr_le3
  have hvx1 := vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
  have hband := horizStep_band vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
    hcapB.1 hcapB.2 hvx1.1 hvx1.2.1
  have hs8_vx2 : s8 (b8 sp2t.1) = sp2t.1 :=
    s8_b8_band (Int.le_trans (by decide) hband.1) (Int.le_trans hband.2 (by decide))
  have hsp1_le : s8 vx1t.1 * 256 + vx1t.2.1.toNat ≤ (n.v : Int) := by
    have := hvx1.1; have := hvx1.2.1; have := s.xmf.toNat_lt; unfold v0ROf at hv_le
    rcases hvx1.2.2 with ⟨hv, hm⟩ | ⟨hv, hm⟩
    · rw [hv, hm]; split at hv_le <;> omega
    · rw [hv, hm]; simp [show s8 0 = 0 by decide]
  have h_rtmr_eq : (stepWarp s p).rtmr =
      (if vj.state = 0 ∧ lr = s.md ∧ (p &&& 0xC0) &&& 0x40 ≠ 0 then 10 else rtmr0) := rfl
  have h_rspd_eq : (stepWarp s p).rspd = vx1t.2.2.2.1 := rfl
  have h_fnm_eq : fnmOf (stepWarp s p) =
      decide (vx1t.2.2.2.2 ≠ (if sp2t.1 ≠ 0 then (if 0 < sp2t.1 then 1 else 2) else vx1t.2.2.1)) := rfl
  have h_md_eq : (stepWarp s p).md =
      (if sp2t.1 ≠ 0 then (if 0 < sp2t.1 then 1 else 2) else vx1t.2.2.1) := rfl
  have h_x24_eq : (stepWarp s p).x24 = ((s.x24 : Int) + 16 * sp2t.1).toNat := rfl
  have hst0_of_vj0 : vj.state = 0 → s.state = 0 := by
    intro hvj0; dsimp [vj] at hvj0
    by_cases hj : pji
    · rw [ite_eq_left hj, initJump_state] at hvj0; cases hvj0
    · rw [ite_eq_right hj] at hvj0; exact hvj0
  have hlrA_eq_lr : vj.state = 0 → lr &&& s.col = lr := by
    intro hvj0
    rw [hcol0 (hst0_of_vj0 hvj0)]
    have hff : (0xFF : Nat) = 2 ^ 8 - 1 := rfl
    have hlr_lt : lr < 2 ^ 8 := by omega
    rw [hff, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlr_lt]
  have hcol_v : ∀ (bound : Nat), sp2t.1 * 256 + sp2t.2 ≤ (bound : Int) → sp2t.2 < 256 →
      v0ROf (stepWarp s p) ≤ bound := by
    intro bound hb hlt
    have hmf2_eq : (UInt8.ofNat sp2t.2).toNat = sp2t.2 := by change sp2t.2 % 256 = sp2t.2; omega
    have hok : (if s8 (b8 sp2t.1) < 0 then 0 else (s8 (b8 sp2t.1)).toNat * 256 + (UInt8.ofNat sp2t.2).toNat) ≤ bound := by
      rw [hs8_vx2, hmf2_eq]
      by_cases hn : sp2t.1 < 0
      · rw [ite_eq_left hn]; exact Nat.zero_le _
      · rw [ite_eq_right hn]
        have hnn : 0 ≤ sp2t.1 := by omega
        have hcast : ((sp2t.1.toNat * 256 + sp2t.2 : Nat) : Int) ≤ (bound : Int) := by
          rw [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg hnn]; exact hb
        exact Int.ofNat_le.mp hcast
    have hg : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
        {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
        vx2 = b8 sp2t.1 → xmf2 = UInt8.ofNat sp2t.2 →
        let t := if c1 then if c2 then (y &&& 0xF0, (0 : UInt8), (0 : UInt8), 0, vx2, xmf2, 0xFF)
                 else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
                 else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
        (if s8 t.2.2.2.2.1 < 0 then 0 else (s8 t.2.2.2.2.1).toNat * 256 + t.2.2.2.2.2.1.toNat) ≤ bound := by
      intro c1 c2 _ _ _ _ _ _ _ _ _ hvxE hmfE
      subst hvxE; subst hmfE
      have h0ok : (if s8 (0 : UInt8) < 0 then 0 else (s8 (0 : UInt8)).toNat * 256 + (0 : UInt8).toNat) ≤ bound := by
        have h0 : s8 0 = 0 := by decide
        rw [h0]; simp only [show ¬((0 : Int) < 0) by decide, ↓reduceIte]; exact Nat.zero_le _
      by_cases hc1 : c1
      · by_cases hc2 : c2
        · simp only [hc1, hc2, ↓reduceIte]; exact hok
        · simp only [hc1, hc2, ↓reduceIte]; exact h0ok
      · simp only [hc1, ↓reduceIte]; exact hok
    unfold stepWarp v0ROf; dsimp only; exact hg rfl rfl
  have hnot_md3_of_sp2_ne0 : sp2t.1 ≠ 0 → (stepWarp s p).md ≠ 3 := by
    intro hne; rw [h_md_eq, ite_eq_left hne]; split <;> decide
  have hmk_out : ∀ {cap fr : Nat} {rspd2 : Bool} {rtmr2 : Nat} {fnm2 : Bool},
      maxR ≤ cap → add ≤ (if n.fnm then 2 * fr else fr) →
      (lr &&& s.col &&& 1 ≠ 0 ∨ s8 vx1t.1 ≤ cap) →
      (vx1t.2.2.2.1 = true → rspd2 = true) →
      ((if vj.state = 0 ∧ lr = s.md ∧ (p &&& 0xC0) &&& 0x40 ≠ 0 then 10 else rtmr0) ≤ rtmr2) →
      (fnmOf (stepWarp s p) = true → fnm2 = true) →
      (stepWarp s p).md ≠ 3 →
      let v2 := Nat.min (cap * 256 + 255) (n.v + (if n.fnm then 2 * fr else fr))
      XLe (stepWarp s p) { v := v2, rspd := rspd2, rtmr := rtmr2, fnm := fnm2, m3 := false, x := n.x + 16 * (v2 / 256) } := by
    intro cap fr rspd2 rtmr2 fnm2 hcap_le hadd_le hAc hr2 hrt2 hfnm2 hnm3
    have hr := horizStep_r_le vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
      cap (if n.fnm then 2 * fr else fr) n.v hcap_ge1 hcap_le hadd_le hlrA_le3 hAc
      (fun h0 => by simp [h0]) (UInt8.toNat_lt _) hsp1_le
    refine ⟨by
      rw [h_x24_eq]
      have h1 : sp2t.1 * 256 + sp2t.2 ≤ ((Nat.min (cap * 256 + 255) (n.v + (if n.fnm then 2 * fr else fr)) : Nat) : Int) := hr.1
      have hdm := Nat.div_add_mod (Nat.min (cap * 256 + 255) (n.v + (if n.fnm then 2 * fr else fr))) 256
      have hml := Nat.mod_lt (Nat.min (cap * 256 + 255) (n.v + (if n.fnm then 2 * fr else fr))) (by decide : 0 < 256)
      have hsp : sp2t.1 ≤ ((Nat.min (cap * 256 + 255) (n.v + (if n.fnm then 2 * fr else fr)) / 256 : Nat) : Int) := by
        have hnn_b : (0 : Int) ≤ sp2t.2 := Int.natCast_nonneg _
        omega
      exact x24_step_le hx_le hsp, hcol_v _ hr.1 hr.2, hr2,
            by rw [h_rtmr_eq]; exact hrt2, hfnm2, fun h3 => absurd h3 hnm3⟩
  let vxN := n.v / 256
  let frGN := if n.rspd || decide (33 ≤ vxN) then 208 else 152
  have hfrGN_ge152 : 152 ≤ frGN := by dsimp [frGN]; split <;> decide
  have hfrGN_le208 : frGN ≤ 208 := by dsimp [frGN]; split <;> decide
  have hadd_le_fnm : ∀ (fr : Nat), fric zi ≤ fr → add ≤ (if n.fnm then 2 * fr else fr) := by
    intro fr hf; dsimp [add]
    by_cases hfm : s.facing = s.md
    · rw [ite_eq_left hfm]; split <;> omega
    · rw [ite_eq_right hfm, ite_eq_left (hfnm_le (decide_eq_true hfm))]; omega
  have hfr_not_zero : zi ≠ 0 → 0 ≤ s8 s.vx → (s8 s.vx).natAbs ≤ vxN → fric zi ≤ frGN := by
    intro hznz _ hleN
    have hfric_le208 : ∀ z : Nat, z ≠ 0 → fric z ≤ 208 := by
      intro z hz; cases z with
      | zero => exact absurd rfl hz
      | succ z' => cases z' with
        | zero => simp [fric]
        | succ z'' => cases z'' <;> simp [fric]
    dsimp [zi] at hznz ⊢; dsimp [frGN]
    by_cases hrS : s.rspd = true
    · rw [hr_le hrS]; simp only [Bool.true_or, ↓reduceIte]
      exact hfric_le208 _ hznz
    · by_cases h33S : (s8 s.vx).natAbs ≥ 0x21
      · have h33N : 33 ≤ vxN := by omega
        simp only [h33N, decide_true, Bool.or_true, ↓reduceIte]
        exact hfric_le208 _ hznz
      · have hf_val : fric (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2 = 152 := by
          unfold xPhysIdx
          by_cases hst : vj.state = 0
          · simp only [hst, ↓reduceIte]
            by_cases hlm : lr = s.md
            · simp only [hlm, ↓reduceIte]
              by_cases hB : (p &&& 0xC0) &&& 0x40 ≠ 0 ∨ rtmr0 ≠ 0
              · exfalso; apply hznz; simp [xPhysIdx, hst, hlm, hB]
              · simp [hB, hrS, h33S]; decide
            · simp [hlm, hrS, h33S]; decide
          · simp only [hst, ↓reduceIte]
            by_cases h25 : (s8 s.vx).natAbs ≥ 0x19
            · exfalso; apply hznz; simp [xPhysIdx, hst, h25]
            · simp [h25, hrS, h33S]; decide
        rw [hf_val]
        by_cases hcond : (n.rspd || decide (33 ≤ vxN)) = true
        · rw [ite_eq_left hcond]; decide
        · rw [ite_eq_right hcond]; decide
  have hcap_air_le : vj.state ≠ 0 → 0 ≤ s8 s.vx → (s8 s.vx).natAbs ≤ vxN →
      maxR ≤ (if 25 ≤ vxN then 40 else 24) := by
    intro hne _ hleN; dsimp [maxR, yi]; unfold xPhysIdx
    rw [ite_eq_right hne]
    by_cases h25 : (s8 s.vx).natAbs ≥ 0x19
    · rw [ite_eq_left h25, ite_eq_left (by omega : 25 ≤ vxN)]; decide
    · rw [ite_eq_right h25]
      by_cases h25N : 25 ≤ vxN
      · rw [ite_eq_left h25N]; simp [capR]
      · rw [ite_eq_right h25N]; simp [capR]
  have hfr_air_le : vj.state ≠ 0 → 0 ≤ s8 s.vx → (s8 s.vx).natAbs ≤ vxN →
      fric zi ≤ (if 25 ≤ vxN then 228 else frGN) := by
    intro hne hnn hleN
    by_cases h25N : 25 ≤ vxN
    · rw [ite_eq_left h25N]; dsimp [zi]; unfold fric; split <;> decide
    · rw [ite_eq_right h25N]
      have hzi_nz : zi ≠ 0 := by
        dsimp [zi]; unfold xPhysIdx
        simp only [hne, show ¬((s8 s.vx).natAbs ≥ 0x19) by omega, ↓reduceIte]
        split <;> decide
      exact hfr_not_zero hzi_nz hnn hleN
  have hadd_le456 : add ≤ 456 := by
    have hf : fric zi ≤ 228 := by dsimp [zi]; unfold fric; split <;> decide
    dsimp [add]; split <;> omega
  have hadd_ge152 : 152 ≤ add := by
    have hf : 152 ≤ fric zi := by dsimp [zi]; unfold fric; split <;> decide
    dsimp [add]; split <;> omega
  -- Membership helpers for `xNodeStep allowR n`
  have hair_mem : (let rtmr0' := if 0 < n.rtmr then n.rtmr - 1 else 0
    let vx' := n.v / 256
    let frG' := if n.rspd || decide (33 ≤ vx') then 208 else 152
    let rA' := if 28 ≤ vx' then true else n.rspd
    let capA' := if 25 ≤ vx' then 40 else 24
    let frA' := if 25 ≤ vx' then 228 else frG'
    let v2 := Nat.min (capA' * 256 + 255) (n.v + (if n.fnm then 2 * frA' else frA'))
    ({ v := v2, rspd := rA', rtmr := rtmr0', fnm := n.fnm, m3 := false, x := n.x + 16 * (v2 / 256) } : XNode)) ∈
    xNodeStep allowR n := by
    unfold xNodeStep; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    by_cases h1 : n.fnm = false
    · simp only [h1, Bool.not_false, ↓reduceIte]
      by_cases h2 : 11 ≤ n.v / 256
      · rw [ite_eq_left h2]; simp only [List.mem_cons]; right; right; left; simp [h1]
      · rw [ite_eq_right h2]; simp only [List.mem_cons]; right; right; left; simp [h1]
    · have h1T : n.fnm = true := by cases h' : n.fnm <;> simp_all
      simp only [h1T, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : 28 ≤ n.v / 256
      · rw [ite_eq_left h2]; simp only [List.mem_cons]; right; right; left; simp [h1T]
      · rw [ite_eq_right h2]; simp only [List.mem_cons]; right; right; left; simp [h1T]
  have hgB1_mem : (let vx' := n.v / 256
    let rG' := decide (28 ≤ vx')
    let v2 := Nat.min (40 * 256 + 255) (n.v + (if n.fnm then 2 * 228 else 228))
    ({ v := v2, rspd := rG', rtmr := 10, fnm := false, m3 := false, x := n.x + 16 * (v2 / 256) } : XNode)) ∈
    xNodeStep allowR n := by
    unfold xNodeStep; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    by_cases h1 : n.fnm = false
    · simp only [h1, Bool.not_false, ↓reduceIte]
      by_cases h2 : 11 ≤ n.v / 256
      · rw [ite_eq_left h2]; simp only [List.mem_cons]; right; left; simp [h1]
      · rw [ite_eq_right h2]; simp only [List.mem_cons]; right; left; simp [h1]
    · have h1T : n.fnm = true := by cases h' : n.fnm <;> simp_all
      simp only [h1T, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : 28 ≤ n.v / 256
      · rw [ite_eq_left h2]; simp only [List.mem_cons]; right; left; simp [h1T]
      · rw [ite_eq_right h2]; simp only [List.mem_cons]; right; left; simp [h1T]
  have hgB0_mem : (let rtmr0' := if 0 < n.rtmr then n.rtmr - 1 else 0
    let vx' := n.v / 256
    let frG' := if n.rspd || decide (33 ≤ vx') then 208 else 152
    let cap0 := if 0 < rtmr0' then 40 else 24
    let fr0 := if 0 < rtmr0' then 228 else frG'
    let rG' := decide (28 ≤ vx')
    let v2 := Nat.min (cap0 * 256 + 255) (n.v + (if n.fnm then 2 * fr0 else fr0))
    ({ v := v2, rspd := rG', rtmr := rtmr0', fnm := false, m3 := false, x := n.x + 16 * (v2 / 256) } : XNode)) ∈
    xNodeStep allowR n := by
    unfold xNodeStep; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    by_cases h1 : n.fnm = false
    · simp only [h1, Bool.not_false, ↓reduceIte]
      by_cases h2 : 11 ≤ n.v / 256
      · rw [ite_eq_left h2]; simp only [List.mem_cons]; left; simp [h1]
      · rw [ite_eq_right h2]; simp only [List.mem_cons]; left; simp [h1]
    · have h1T : n.fnm = true := by cases h' : n.fnm <;> simp_all
      simp only [h1T, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : 28 ≤ n.v / 256
      · rw [ite_eq_left h2]; simp only [List.mem_cons]; left; simp [h1T]
      · rw [ite_eq_right h2]; simp only [List.mem_cons]; left; simp [h1T]
  have hextraR_mem : allowR = true → n.rspd = false →
      ({ v := 0, rspd := true, rtmr := 10, fnm := true, m3 := false, x := n.x } : XNode) ∈ xNodeStep allowR n := by
    intro hA hrf; unfold xNodeStep
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
    simp [hA, hrf]
  have hextraV0_mem :
      ({ v := 0, rspd := n.rspd, rtmr := 10, fnm := true, m3 := false, x := n.x } : XNode) ∈ xNodeStep allowR n := by
    unfold xNodeStep; apply List.mem_append_left; apply List.mem_append_right; simp
  have hm3_stay_mem : n.m3 = true →
      ({ v := 255, rspd := n.rspd, rtmr := 10, fnm := true, m3 := true, x := n.x } : XNode) ∈ xNodeStep allowR n := by
    intro hm3; unfold xNodeStep; apply List.mem_append_right; simp [hm3]
  have hm3_exit_mem : n.m3 = true →
      ({ v := if n.fnm then 711 else 483, rspd := n.rspd, rtmr := 10, fnm := true, m3 := false,
         x := n.x + (if n.fnm then 32 else 16) } : XNode) ∈ xNodeStep allowR n := by
    intro hm3; unfold xNodeStep; apply List.mem_append_right; simp [hm3]
  have hm3_enter_mem : n.m3 = false →
      ({ v := 0, rspd := n.rspd, rtmr := rtmr0N, fnm := false, m3 := true, x := n.x } : XNode) ∈ xNodeStep allowR n := by
    intro hm3; unfold xNodeStep; apply List.mem_append_right; simp [hm3, rtmr0N]
  have hlr0_mem : n.fnm = false →
      ({ v := frGN, rspd := n.rspd, rtmr := rtmr0N, fnm := true, m3 := false, x := n.x } : XNode) ∈ xNodeStep allowR n := by
    intro h1; unfold xNodeStep
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    simp only [h1, Bool.not_false, ↓reduceIte]
    by_cases h2 : 11 ≤ n.v / 256 <;> simp [h2, frGN, rtmr0N, vxN]
  have hairFlip_mem : n.fnm = false →
      let v2 := Nat.min 463 (n.v + frGN)
      ({ v := v2, rspd := n.rspd, rtmr := rtmr0N, fnm := true, m3 := false, x := n.x + 16 * (v2 / 256) } : XNode) ∈
      xNodeStep allowR n := by
    intro h1; unfold xNodeStep
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    simp only [h1, Bool.not_false, ↓reduceIte]
    by_cases h2 : 11 ≤ n.v / 256
    · rw [ite_eq_left h2]; simp only [List.mem_cons]; right; right; right; right; right; right; left; simp [frGN, rtmr0N, vxN]
    · rw [ite_eq_right h2]; simp only [List.mem_cons]; right; right; right; right; left; simp [frGN, rtmr0N, vxN]
  have hlr_mem : n.fnm = false → 11 ≤ vxN →
      let v2 := Nat.min (24 * 256 + 255) (n.v + frGN)
      ({ v := v2, rspd := (if 28 ≤ vxN then true else n.rspd), rtmr := rtmr0N, fnm := true, m3 := false, x := n.x + 16 * (v2 / 256) } : XNode) ∈
      xNodeStep allowR n := by
    intro h1 h2; unfold xNodeStep
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    simp only [h1, Bool.not_false, ↓reduceIte, show 11 ≤ n.v / 256 from h2, List.mem_cons]
    right; right; right; right; left; simp [h1, frGN, rtmr0N, vxN]
  have hL_mem : n.fnm = false → 11 ≤ vxN →
      let vD := if 152 ≤ n.v then n.v - 152 else 0
      ({ v := vD, rspd := (if 28 ≤ vxN then true else n.rspd), rtmr := rtmr0N, fnm := true, m3 := false, x := n.x + 16 * (vD / 256) } : XNode) ∈
      xNodeStep allowR n := by
    intro h1 h2; unfold xNodeStep
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    simp only [h1, Bool.not_false, ↓reduceIte, show 11 ≤ n.v / 256 from h2, List.mem_cons]
    right; right; right; right; right; left; simp [rtmr0N, vxN]
  have h_rA_pos : 0 ≤ s8 s.vx → (s8 s.vx).natAbs ≤ vxN →
      vx1t.2.2.2.1 = true → (if 28 ≤ vxN then true else n.rspd) = true := by
    intro _ hleN hr
    dsimp [vx1t] at hr; unfold vx1Step at hr
    by_cases hst : vj.state = 0
    · simp only [hst, ↓reduceIte] at hr
      by_cases h28 : (s8 s.vx).natAbs ≥ 28
      · rw [ite_eq_left (by omega : 28 ≤ vxN)]
      · simp only [h28, ↓reduceIte] at hr
        by_cases hp7 : p &&& 0x7F ≠ 0
        · rw [ite_eq_left hp7] at hr
          by_cases hlm : lr = s.md
          · simp only [hlm, ↓reduceIte] at hr; cases hr
          · simp only [hlm, ↓reduceIte] at hr
            by_cases h11 : (s8 s.vx).natAbs < 0x0B
            · simp only [h11, ↓reduceIte] at hr
              by_cases h28N : 28 ≤ vxN
              · rw [ite_eq_left h28N]
              · rw [ite_eq_right h28N]; exact hr_le hr
            · simp only [h11, ↓reduceIte] at hr
              by_cases h28N : 28 ≤ vxN
              · rw [ite_eq_left h28N]
              · rw [ite_eq_right h28N]; exact hr_le hr
        · simp only [hp7, ↓reduceIte] at hr
          by_cases h28N : 28 ≤ vxN
          · rw [ite_eq_left h28N]
          · rw [ite_eq_right h28N]; exact hr_le hr
    · simp only [hst, ↓reduceIte] at hr
      by_cases h28N : 28 ≤ vxN
      · rw [ite_eq_left h28N]
      · rw [ite_eq_right h28N]; exact hr_le hr
  -- First handle the rare `s.md = 3` (`s.vx = 0`) state directly via `hm3_stay_mem` / `hm3_exit_mem`!
  by_cases hmd3 : s.md = 3
  · have hm3N : n.m3 = true := hm3_le hmd3
    have hvx0 : s8 s.vx = 0 := by
      by_cases h1 : s8 s.vx < 0
      · have := hmd_neg h1; omega
      · by_cases h2 : 0 < s8 s.vx
        · have := hmd_pos h2; omega
        · omega
    have hsp1_0 : s8 vx1t.1 = 0 ∧ vx1t.2.1.toNat ≤ 255 := by
      rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
      · rw [hv, hvx0]; exact ⟨rfl, Nat.le_of_lt_succ (UInt8.toNat_lt _)⟩
      · rw [hv]; exact ⟨by decide, Nat.le_of_lt_succ (UInt8.toNat_lt _)⟩
    have hadd_m3 : add ≤ (if n.fnm then 456 else 228) := by
      dsimp [add]
      have hf : fric zi ≤ 228 := by dsimp [zi]; unfold fric; split <;> decide
      by_cases hfm : s.facing = s.md
      · rw [ite_eq_left hfm]; split <;> omega
      · rw [ite_eq_right hfm, ite_eq_left (hfnm_le (decide_eq_true hfm))]; omega
    have hsp2_bnd : (sp2t.1 * 256 + sp2t.2 ≤ (if n.fnm then 711 else 483 : Int)) ∧
        sp2t.1 ≤ (if n.fnm then 2 else 1) ∧ sp2t.2 < 256 := by
      have hdm := Nat.div_add_mod (vx1t.2.1.toNat + add) 256
      have hmod := Nat.mod_lt (vx1t.2.1.toNat + add) (by decide : 0 < 256)
      have hdm_a := Nat.div_add_mod add 256
      have hmd2 := Nat.mod_lt (vx1t.2.1.toNat + 256 - add % 256) (by decide : 0 < 256)
      have hadd_le_int : add ≤ 456 ∧ (n.fnm = false → add ≤ 228) := by
        by_cases hnf : n.fnm = true
        · rw [ite_eq_left hnf] at hadd_m3; exact ⟨hadd_m3, fun h => by rw [hnf] at h; cases h⟩
        · have hnfF : n.fnm = false := by cases h' : n.fnm <;> simp_all
          rw [ite_eq_right hnf] at hadd_m3; exact ⟨by omega, fun _ => hadd_m3⟩
      have hfin : ∀ (p1 : Int) (p2 : Nat), p1 * 256 + p2 ≤ 255 + add → p2 < 256 →
          p1 * 256 + p2 ≤ (if n.fnm then 711 else 483 : Int) ∧ p1 ≤ (if n.fnm then 2 else 1) ∧ p2 < 256 := by
        intro p1 p2 h1 h2
        by_cases hnf : n.fnm = true
        · simp only [hnf, ↓reduceIte] at hadd_m3 ⊢; omega
        · have hnfF : n.fnm = false := by cases h' : n.fnm <;> simp_all
          have ha := hadd_le_int.2 hnfF
          simp only [hnfF, Bool.false_eq_true, ↓reduceIte]; omega
      dsimp [sp2t]; unfold horizStep
      by_cases hrun : vj.state = 0 ∨ lr ≠ 0
      · simp only [hrun, ↓reduceIte]
        by_cases hA : (lr &&& s.col) &&& 1 ≠ 0 ∨ ((lr &&& s.col) = 0 ∧ s8 vx1t.1 < 0)
        · simp only [hA, ↓reduceIte]
          by_cases hsp : maxR ≤ s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat)
          · simp only [hsp, ↓reduceIte]; exact hfin _ _ (by omega) hmod
          · simp only [hsp, ↓reduceIte]; exact hfin _ _ (by omega) hmod
        · simp only [hA, ↓reduceIte]
          by_cases hB : (lr &&& s.col) &&& 2 ≠ 0 ∨ ((lr &&& s.col) = 0 ∧ 0 < s8 vx1t.1)
          · simp only [hB, ↓reduceIte]
            by_cases hng : add % 256 > vx1t.2.1.toNat
            · simp only [hng, ↓reduceIte]; split <;> exact hfin _ _ (by omega) hmd2
            · simp only [hng, ↓reduceIte]; split <;> exact hfin _ _ (by omega) hmd2
          · simp only [hB, ↓reduceIte]; exact hfin _ _ (by omega) (UInt8.toNat_lt _)
      · simp only [hrun, ↓reduceIte]; exact hfin _ _ (by omega) (UInt8.toNat_lt _)
    have hr_m3 : vx1t.2.2.2.1 = true → n.rspd = true := by
      intro hr; dsimp [vx1t] at hr; unfold vx1Step at hr
      by_cases hst : vj.state = 0
      · rw [ite_eq_left hst] at hr; dsimp only at hr
        have hlt28 : ¬((s8 s.vx).natAbs ≥ 28) := by omega
        rw [ite_eq_right hlt28] at hr
        by_cases hp7 : p &&& 0x7F ≠ 0
        · rw [ite_eq_left hp7] at hr
          by_cases hlm : lr = s.md
          · rw [ite_eq_left hlm] at hr; cases hr
          · rw [ite_eq_right hlm] at hr; split at hr <;> exact hr_le hr
        · rw [ite_eq_right hp7] at hr; exact hr_le hr
      · rw [ite_eq_right hst] at hr; exact hr_le hr
    have hrt10 : (stepWarp s p).rtmr ≤ 10 := by
      rw [h_rtmr_eq]
      by_cases hc : vj.state = 0 ∧ lr = s.md ∧ (p &&& 0xC0) &&& 0x40 ≠ 0
      · rw [ite_eq_left hc]; exact Nat.le_refl 10
      · rw [ite_eq_right hc]; dsimp [rtmr0]; split <;> omega
    by_cases hsp2_pos : 0 < sp2t.1
    · refine ⟨_, hm3_exit_mem hm3N, ?_⟩
      have hxb : sp2t.1 ≤ if n.fnm then 2 else 1 := hsp2_bnd.2.1
      have hvb : sp2t.1 * 256 + sp2t.2 ≤ if n.fnm then 711 else 483 := hsp2_bnd.1
      refine ⟨by rw [h_x24_eq]; cases hnf : n.fnm <;> simp [hnf] at hxb ⊢ <;> omega,
              hcol_v _ (by cases hnf : n.fnm <;> simp [hnf] at hvb ⊢ <;> exact hvb) hsp2_bnd.2.2,
              hr_m3, hrt10, fun _ => rfl,
              fun h3 => absurd h3 (hnot_md3_of_sp2_ne0 (by omega))⟩
    · refine ⟨_, hm3_stay_mem hm3N, ?_⟩
      have hnp : sp2t.1 ≤ 0 := by omega
      refine ⟨by rw [h_x24_eq]; exact x24_step_le0 hx_le hnp,
              hcol_v 255 (by have := hsp2_bnd.2.2; omega) hsp2_bnd.2.2,
              hr_m3, hrt10, fun _ => rfl, fun _ => rfl⟩
  -- Next handle entering `s.md' = 3` from `s.md ≠ 3`!
  by_cases hmd3' : (stepWarp s p).md = 3
  · have hsp2_0 : sp2t.1 = 0 := by
      by_cases hne : sp2t.1 = 0
      · exact hne
      · exact absurd hmd3' (hnot_md3_of_sp2_ne0 hne)
    have hmd1_3 : vx1t.2.2.1 = 3 := by
      rw [h_md_eq, hsp2_0] at hmd3'; simpa using hmd3'
    have hst0 : vj.state = 0 := by
      by_cases hne : vj.state = 0
      · exact hne
      · have : vx1t.2.2.1 = s.md := by dsimp [vx1t]; unfold vx1Step; simp [hne]
        omega
    have hlt28 : ¬((s8 s.vx).natAbs ≥ 28) := by
      intro h28
      have : vx1t.2.2.1 = s.md := by dsimp [vx1t]; unfold vx1Step; simp [hst0, h28]
      omega
    have hp7 : p &&& 0x7F ≠ 0 := by
      intro h0
      have : vx1t.2.2.1 = s.md := by dsimp [vx1t]; unfold vx1Step; simp [hst0, hlt28, h0]
      omega
    have hlm : lr ≠ s.md := by
      intro heq
      have : vx1t.2.2.1 = s.md := by dsimp [vx1t]; unfold vx1Step; simp [hst0, hlt28, hp7, heq]
      omega
    have h11 : (s8 s.vx).natAbs < 0x0B := by
      by_cases hge : (s8 s.vx).natAbs < 0x0B
      · exact hge
      · have : vx1t.2.2.1 = s.md := by dsimp [vx1t]; unfold vx1Step; simp [hst0, hlt28, hp7, hlm, hge]
        omega
    have hv1_fac : vx1t.1 = 0 ∧ vx1t.2.1 = 0 ∧ s.facing = 3 ∧ vx1t.2.2.2.1 = s.rspd := by
      dsimp [vx1t] at hmd1_3 ⊢; unfold vx1Step at hmd1_3 ⊢
      have hp7' : p &&& 127 ≠ 0 := hp7
      simp only [hst0, hlt28, hp7', hlm, h11, ↓reduceIte] at hmd1_3 ⊢
      rw [ite_eq_left hp7'] at hmd1_3 ⊢
      exact ⟨rfl, rfl, hmd1_3, rfl⟩
    have hlr0 : lr = 0 := by
      by_cases hne : lr = 0
      · exact hne
      · exfalso
        have hlrA := hlrA_eq_lr hst0
        have hadd304 : 304 ≤ add := by
          dsimp [add]; rw [ite_eq_right (by rw [hv1_fac.2.2.1]; omega)]
          have : 152 ≤ fric zi := by dsimp [zi]; unfold fric; split <;> decide
          omega
        have hda := Nat.div_add_mod add 256
        dsimp [sp2t] at hsp2_0; unfold horizStep at hsp2_0
        simp only [Or.inl hst0, hlrA, hv1_fac.1, hv1_fac.2.1, show s8 0 = 0 by decide,
          UInt8.toNat_zero, ↓reduceIte] at hsp2_0
        by_cases h1 : lr &&& 1 ≠ 0
        · simp only [Or.inl h1, ↓reduceIte] at hsp2_0; split at hsp2_0 <;> omega
        · have hcases : lr = 0 ∨ lr = 1 ∨ lr = 2 ∨ lr = 3 := by omega
          have hlr2 : lr = 2 := by
            rcases hcases with hl | hl | hl | hl
            · exact absurd hl hne
            · rw [hl] at h1; exact absurd (by decide : (1 : Nat) &&& 1 ≠ 0) h1
            · exact hl
            · rw [hl] at h1; exact absurd (by decide : (3 : Nat) &&& 1 ≠ 0) h1
          have h2 : lr &&& 2 ≠ 0 := by rw [hlr2]; decide
          simp only [show ¬(lr &&& 1 ≠ 0 ∨ (lr = 0 ∧ (0 : Int) < 0)) by
                       intro hor; rcases hor with ha | ⟨hb, _⟩; exact h1 ha; exact hne hb,
                     Or.inl h2, ↓reduceIte] at hsp2_0
          by_cases hneg : add % 256 > 0
          · simp only [hneg, ↓reduceIte] at hsp2_0; split at hsp2_0 <;> omega
          · simp only [hneg, ↓reduceIte] at hsp2_0; split at hsp2_0 <;> omega
    have hmf2_0 : sp2t.2 = 0 := by
      dsimp [sp2t]; unfold horizStep
      simp [hst0, hlrA_eq_lr hst0, hlr0, hv1_fac.1, hv1_fac.2.1, show s8 0 = 0 by decide]
    have hfac_eq3 : vx1t.2.2.2.2 = 3 := by
      dsimp [vx1t]; unfold vx1Step; simp [hst0, hlr0, hv1_fac.2.2.1]
    have hfnm_f : fnmOf (stepWarp s p) = false := by
      rw [h_fnm_eq, hsp2_0, hfac_eq3, hmd1_3]; decide
    have hrt_eq : (stepWarp s p).rtmr = rtmr0 := by rw [h_rtmr_eq]; simp [hlm]
    by_cases hm3N : n.m3 = true
    · refine ⟨_, hm3_stay_mem hm3N, ?_⟩
      exact ⟨by rw [h_x24_eq, hsp2_0]; simpa using hx_le,
             hcol_v 255 (by rw [hsp2_0, hmf2_0]; decide) (by rw [hmf2_0]; decide),
             fun hr => hr_le (by rwa [h_rspd_eq, hv1_fac.2.2.2] at hr),
             by rw [hrt_eq]; dsimp [rtmr0]; by_cases h1 : 0 < s.rtmr <;> simp [h1] <;> omega, fun _ => rfl, fun _ => rfl⟩
    · have hm3F : n.m3 = false := by cases h' : n.m3 <;> simp_all
      refine ⟨_, hm3_enter_mem hm3F, ?_⟩
      exact ⟨by rw [h_x24_eq, hsp2_0]; simpa using hx_le,
             hcol_v 0 (by rw [hsp2_0, hmf2_0]; decide) (by rw [hmf2_0]; decide),
             fun hr => hr_le (by rwa [h_rspd_eq, hv1_fac.2.2.2] at hr),
             by rw [hrt_eq]; exact hrt0_le,
             (fun hfn => by rw [hfnm_f] at hfn; cases hfn), fun _ => rfl⟩
  -- From here on, `(stepWarp s p).md ≠ 3` AND `s.md ≠ 3`!
  -- Negative speed (`s8 s.vx < 0`):
  by_cases hneg : s8 s.vx < 0
  · have hmd2 : s.md = 2 := hmd_neg hneg
    have h_neg_sp2 : sp2t.1 * 256 + sp2t.2 ≤ (if n.fnm then 416 else 208 : Int) ∧ sp2t.2 < 256 := by
      have hsp1_neg : s8 vx1t.1 ≤ 0 := by
        rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
        · rw [hv]; omega
        · rw [hv]; decide
      have hmf1_lt := vx1t.2.1.toNat_lt
      have h_add_sp1 : s8 vx1t.1 = -1 →
          ((lr &&& s.col) &&& 1 ≠ 0 ∨ (lr &&& s.col = 0 ∧ s8 vx1t.1 < 0)) →
          add ≤ (if n.fnm then 416 else 208) := by
        intro h1 hAh
        have hzi_nz : zi ≠ 0 := by
          dsimp [zi]; unfold xPhysIdx
          by_cases hst0 : vj.state = 0
          · rw [ite_eq_left hst0]
            have hlm : lr ≠ s.md := by
              intro heq
              have hlr2 : lr = 2 := by rw [heq, hmd2]
              rw [hlrA_eq_lr hst0, hlr2] at hAh
              rcases hAh with ha | ⟨hb, _⟩
              · exact absurd ha (by decide)
              · cases hb
            rw [ite_eq_right hlm]; split <;> decide
          · rw [ite_eq_right hst0]
            have hxlt25 : ¬((s8 s.vx).natAbs ≥ 0x19) := by
              have hs1 : s8 vx1t.1 = s8 s.vx := by
                rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
                · rw [hv]
                · rw [hv] at h1; cases h1
              omega
            rw [ite_eq_right hxlt25]; split <;> decide
        have hf208 : fric zi ≤ 208 := by
          cases hzv : zi with
          | zero => exact absurd hzv hzi_nz
          | succ z' => cases z' with
            | zero => simp [fric]
            | succ z'' => cases z'' <;> simp [fric]
        exact hadd_le_fnm 208 hf208
      have h_add_456 : add ≤ 456 := hadd_le456
      have hdm := Nat.div_add_mod (vx1t.2.1.toNat + add) 256
      have hmod := Nat.mod_lt (vx1t.2.1.toNat + add) (by decide : 0 < 256)
      have hdm_a := Nat.div_add_mod add 256
      have hmd2' := Nat.mod_lt (vx1t.2.1.toNat + 256 - add % 256) (by decide : 0 < 256)
      have hnonpos : ∀ (p1 : Int) (p2 : Nat), (p1 ≤ -1 ∨ (p1 = 0 ∧ p2 ≤ 208)) → p2 < 256 →
          p1 * 256 + p2 ≤ (if n.fnm then 416 else 208 : Int) ∧ p2 < 256 := by
        intro p1 p2 hp1 hp2
        rcases hp1 with hm1 | ⟨h0, hz⟩
        · by_cases hnf : n.fnm = true <;> (simp only [hnf, Bool.false_eq_true, ↓reduceIte]; omega)
        · subst h0; by_cases hnf : n.fnm = true <;> (simp only [hnf, Bool.false_eq_true, ↓reduceIte]; omega)
      dsimp [sp2t]; unfold horizStep
      by_cases hrun : vj.state = 0 ∨ lr ≠ 0
      · simp only [hrun, ↓reduceIte]
        by_cases hA : (lr &&& s.col) &&& 1 ≠ 0 ∨ (lr &&& s.col = 0 ∧ s8 vx1t.1 < 0)
        · simp only [hA, ↓reduceIte]
          by_cases h1 : s8 vx1t.1 = -1
          · have hbd : s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat) ≤ 0 ∨
                (s8 vx1t.1 = -1 ∧ (lr &&& s.col) &&& 1 ≠ 0 ∨ (lr &&& s.col = 0 ∧ s8 vx1t.1 < 0)) := Or.inr (by
                  rcases hA with ha | hb; exact Or.inl ⟨h1, ha⟩; exact Or.inr hb)
            -- Even simpler: when `s8 vx1t.1 = -1` and `hA` holds, `add ≤ if n.fnm then 416 else 208`!
            have ha := h_add_sp1 h1 hA
            have hadd_le_fnm' : (vx1t.2.1.toNat : Int) + add ≤ 255 + (if n.fnm then 416 else 208) := by
              by_cases hnf : n.fnm = true <;> (simp only [hnf, Bool.false_eq_true, ↓reduceIte] at ha ⊢; omega)
            by_cases hsp : maxR ≤ s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat)
            · simp only [hsp, ↓reduceIte]; by_cases hnf : n.fnm = true <;> (simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hadd_le_fnm' ⊢; omega)
            · simp only [hsp, ↓reduceIte]; by_cases hnf : n.fnm = true <;> (simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hadd_le_fnm' ⊢; omega)
          · by_cases h0 : s8 vx1t.1 = 0
            · -- Impossible: `hA` requires `lrA &&& 1 ≠ 0` (since `sp1 = 0` is not `< 0`), and `s8 vx1t.1 = 0` from `s8 s.vx < 0` only happens if `vj.state = 0 ∧ xabs < 11 ∧ lr ≠ s.md ∧ p&0x7F != 0`!
              -- Wait: that case has `lr = 1` or `3`, `add ≤ 2*208 = 416`! (Since `zi ≠ 0` when `lr ≠ s.md`!)
              have hadd416 : add ≤ (if n.fnm then 416 else 208) := by
                have hzi_nz : zi ≠ 0 := by
                  have hst0 : vj.state = 0 := by
                    by_cases hs : vj.state = 0
                    · exact hs
                    · exfalso; rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
                      · rw [hv] at h0; omega
                      · have : s8 vx1t.1 = s8 s.vx := by
                          dsimp [vx1t]; unfold vx1Step; rw [ite_eq_right hs]
                        omega
                  dsimp [zi]; unfold xPhysIdx; rw [ite_eq_left hst0]
                  have hlm : lr ≠ s.md := by
                    intro heq; dsimp [vx1t] at h0; unfold vx1Step at h0
                    rw [ite_eq_left hst0] at h0; dsimp only at h0
                    by_cases h28 : (s8 s.vx).natAbs ≥ 28
                    · rw [ite_eq_left h28] at h0; dsimp only at h0; omega
                    · rw [ite_eq_right h28] at h0
                      by_cases hp7 : p &&& 0x7F ≠ 0
                      · rw [ite_eq_left (show p &&& 127 ≠ 0 from hp7), ite_eq_left heq] at h0; dsimp only at h0; omega
                      · rw [ite_eq_right (show ¬(p &&& 127 ≠ 0) from hp7)] at h0; dsimp only at h0; omega
                  rw [ite_eq_right hlm]; split <;> decide
                have hf208 : fric zi ≤ 208 := by
                  cases hzv : zi with
                  | zero => exact absurd hzv hzi_nz
                  | succ z' => cases z' with
                    | zero => simp [fric]
                    | succ z'' => cases z'' <;> simp [fric]
                exact hadd_le_fnm 208 hf208
              have hm0 : vx1t.2.1.toNat = 0 := by
                rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨_, hm⟩
                · rw [hv] at h0; omega
                · rw [hm]; rfl
              by_cases hsp : maxR ≤ s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat)
              · simp only [hsp, ↓reduceIte]; by_cases hnf : n.fnm = true <;> (simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hadd416 ⊢; omega)
              · simp only [hsp, ↓reduceIte]; by_cases hnf : n.fnm = true <;> (simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hadd416 ⊢; omega)
            · by_cases hsp : maxR ≤ s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat)
              · simp only [hsp, ↓reduceIte]; exact hnonpos _ _ (Or.inl (by omega)) hmod
              · simp only [hsp, ↓reduceIte]
                exact hnonpos _ _ (if h : s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat) ≤ -1 then Or.inl h else Or.inr ⟨by omega, by omega⟩) hmod
        · simp only [hA, ↓reduceIte]
          by_cases hB : (lr &&& s.col) &&& 2 ≠ 0 ∨ (lr &&& s.col = 0 ∧ 0 < s8 vx1t.1)
          · simp only [hB, ↓reduceIte]
            by_cases hng : add % 256 > vx1t.2.1.toNat
            · simp only [hng, ↓reduceIte]
              by_cases hsp : s8 vx1t.1 - ((add / 256 : Nat) : Int) - 1 < -maxR
              · simp only [hsp, ↓reduceIte]; exact hnonpos _ _ (Or.inl (by omega)) hmd2'
              · simp only [hsp, ↓reduceIte]; exact hnonpos _ _ (Or.inl (by omega)) hmd2'
            · simp only [hng, ↓reduceIte]
              by_cases hsp : s8 vx1t.1 - ((add / 256 : Nat) : Int) - 0 < -maxR
              · simp only [hsp, ↓reduceIte]; exact hnonpos _ _ (Or.inl (by omega)) hmd2'
              · simp only [hsp, ↓reduceIte]
                exact hnonpos _ _ (if h : s8 vx1t.1 - ((add / 256 : Nat) : Int) - 0 ≤ -1 then Or.inl h else Or.inr ⟨by omega, by omega⟩) hmd2'
          · simp only [hB, ↓reduceIte]
            rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, hm⟩
            · have hv' : s8 vx1t.1 = s8 s.vx := by rw [hv]
              exact hnonpos _ _ (Or.inl (by omega)) hmf1_lt
            · exact hnonpos _ _ (Or.inr ⟨by rw [hv]; decide, by rw [hm]; decide⟩) hmf1_lt
      · simp only [hrun, ↓reduceIte]
        rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, hm⟩
        · have hv' : s8 vx1t.1 = s8 s.vx := by rw [hv]
          exact hnonpos _ _ (Or.inl (by omega)) hmf1_lt
        · exact hnonpos _ _ (Or.inr ⟨by rw [hv]; decide, by rw [hm]; decide⟩) hmf1_lt
    have hr_neg : vx1t.2.2.2.1 = true → n.rspd = true ∨ (28 ≤ (s8 s.vx).natAbs ∧ vj.state = 0) := by
      intro hr; dsimp [vx1t] at hr; unfold vx1Step at hr
      by_cases hst0 : vj.state = 0
      · simp only [hst0, ↓reduceIte] at hr
        by_cases h28 : (s8 s.vx).natAbs ≥ 28
        · right; exact ⟨h28, hst0⟩
        · simp only [h28, ↓reduceIte] at hr; left
          by_cases hp7 : p &&& 0x7F ≠ 0
          · rw [ite_eq_left hp7] at hr
            by_cases hlm : lr = s.md
            · simp only [hlm, ↓reduceIte] at hr; cases hr
            · simp only [hlm, ↓reduceIte] at hr; split at hr <;> exact hr_le hr
          · rw [ite_eq_right hp7] at hr; exact hr_le hr
      · simp only [hst0, ↓reduceIte] at hr; left; exact hr_le hr
    by_cases h28r : 28 ≤ (s8 s.vx).natAbs ∧ vj.state = 0 ∧ n.rspd = false
    · have hA_true : allowR = true := by
        cases hAL : allowR with
        | true => rfl
        | false =>
          have hsr : (stepWarp s p).rspd = true := by
            rw [h_rspd_eq]; dsimp [vx1t]; unfold vx1Step; simp [h28r.2.1, h28r.1]
          have := hr_le (hnoR hAL hsr); rw [h28r.2.2] at this; cases this
      refine ⟨_, hextraR_mem hA_true h28r.2.2, ?_⟩
      have hsp1_28 : s8 vx1t.1 ≤ -28 := by
        dsimp [vx1t]; unfold vx1Step; simp [h28r.2.1, h28r.1]; omega
      have hdm := Nat.div_add_mod (vx1t.2.1.toNat + add) 256
      have hda := Nat.div_add_mod add 256
      have hmf1_lt := vx1t.2.1.toNat_lt
      have hmod := Nat.mod_lt (vx1t.2.1.toNat + add) (by decide : 0 < 256)
      have hmd2' := Nat.mod_lt (vx1t.2.1.toNat + 256 - add % 256) (by decide : 0 < 256)
      have hsp2_le0 : sp2t.1 ≤ 0 ∧ sp2t.1 * 256 + sp2t.2 ≤ 0 := by
        have := h_neg_sp2.2
        dsimp [sp2t]; unfold horizStep
        by_cases hrun : vj.state = 0 ∨ lr ≠ 0
        · simp only [hrun, ↓reduceIte]
          by_cases hA : (lr &&& s.col) &&& 1 ≠ 0 ∨ (lr &&& s.col = 0 ∧ s8 vx1t.1 < 0)
          · simp only [hA, ↓reduceIte]
            by_cases hsp : maxR ≤ s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat)
            · exfalso; omega
            · simp only [hsp, ↓reduceIte]; exact ⟨by omega, by omega⟩
          · simp only [hA, ↓reduceIte]
            by_cases hB : (lr &&& s.col) &&& 2 ≠ 0 ∨ (lr &&& s.col = 0 ∧ 0 < s8 vx1t.1)
            · simp only [hB, ↓reduceIte]
              by_cases hng : add % 256 > vx1t.2.1.toNat
              · simp only [hng, ↓reduceIte]; split <;> exact ⟨by omega, by omega⟩
              · simp only [hng, ↓reduceIte]; split <;> exact ⟨by omega, by omega⟩
            · simp only [hB, ↓reduceIte]; exact ⟨by omega, by omega⟩
        · simp only [hrun, ↓reduceIte]; exact ⟨by omega, by omega⟩
      exact ⟨by rw [h_x24_eq]; exact x24_step_le0 hx_le hsp2_le0.1, hcol_v 0 hsp2_le0.2 h_neg_sp2.2,
             fun _ => rfl,
             (by rw [h_rtmr_eq]
                 by_cases hc : vj.state = 0 ∧ lr = s.md ∧ (p &&& 0xC0) &&& 0x40 ≠ 0
                 · rw [ite_eq_left hc]; exact Nat.le_refl 10
                 · rw [ite_eq_right hc]; dsimp [rtmr0]; by_cases hr1 : 0 < s.rtmr <;> simp [hr1] <;> omega),
             fun _ => rfl, fun h3 => absurd h3 hmd3'⟩
    · by_cases hB2 : vj.state = 0 ∧ lr = s.md ∧ (p &&& 0xC0) &&& 0x40 ≠ 0
      · have hlr2 : lr = 2 := by rw [hB2.2.1, hmd2]
        have hlrA2 : lr &&& s.col = 2 := by rw [hlrA_eq_lr hB2.1, hlr2]
        have hsp1_neg : s8 vx1t.1 ≤ 0 := by
          rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩; rw [hv]; omega; rw [hv]; decide
        have hda := Nat.div_add_mod add 256
        have hmf1_lt := vx1t.2.1.toNat_lt
        have hsp2_v0 : sp2t.1 ≤ 0 ∧ sp2t.1 * 256 + sp2t.2 ≤ 0 := by
          have := h_neg_sp2.2
          dsimp [sp2t]; unfold horizStep
          have hnotA2 : ¬((2 : Nat) &&& 1 ≠ 0 ∨ ((2 : Nat) = 0 ∧ s8 vx1t.1 < 0)) := by
            intro hor; rcases hor with h1 | ⟨h2, _⟩; exact absurd h1 (by decide); cases h2
          have hB2' : (2 : Nat) &&& 2 ≠ 0 ∨ ((2 : Nat) = 0 ∧ 0 < s8 vx1t.1) := Or.inl (by decide)
          simp only [Or.inl hB2.1, hlrA2, hnotA2, hB2', ↓reduceIte]
          by_cases hng : add % 256 > vx1t.2.1.toNat
          · simp only [hng, ↓reduceIte]; split <;> exact ⟨by omega, by omega⟩
          · simp only [hng, ↓reduceIte]
            have hadd_ne256 : add % 256 ≠ 0 := by
              have hfz : fric zi = 152 ∨ fric zi = 208 ∨ fric zi = 228 := by dsimp [zi]; unfold fric; split <;> decide
              dsimp [add]; split <;> rcases hfz with h | h | h <;> rw [h] <;> decide
            have hne0 : s8 vx1t.1 ≤ -1 := by
              rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨_, hm⟩
              · rw [hv]; omega
              · exfalso; rw [hm] at hng; exact absurd (Nat.pos_of_ne_zero hadd_ne256) (by simpa [UInt8.toNat_zero] using hng)
            split <;> exact ⟨by omega, by omega⟩
        by_cases h28_n : 28 ≤ (s8 s.vx).natAbs
        · have hnr : n.rspd = true := by cases hrr : n.rspd <;> simp_all
          refine ⟨_, hextraV0_mem, ?_⟩
          exact ⟨by rw [h_x24_eq]; exact x24_step_le0 hx_le hsp2_v0.1,
                 by have := hcol_v 0 hsp2_v0.2 h_neg_sp2.2; omega,
                 fun _ => hnr, by rw [h_rtmr_eq]; simp [hB2],
                 fun _ => rfl, fun h3 => absurd h3 hmd3'⟩
        · refine ⟨_, hgB1_mem, ?_⟩
          exact ⟨by rw [h_x24_eq]; exact Nat.le_trans (x24_step_le0 hx_le hsp2_v0.1) (Nat.le_add_right _ _),
                 by have := hcol_v 0 hsp2_v0.2 h_neg_sp2.2; omega,
                 (fun hr => by
                   exfalso; rw [h_rspd_eq] at hr; dsimp [vx1t] at hr; unfold vx1Step at hr
                   have hp7 : p &&& 0x7F ≠ 0 :=
                     hp7_of_bit 0x40 (by decide) (by simpa [Nat.and_assoc, show 0xC0 &&& 0x40 = 0x40 by decide] using hB2.2.2)
                   rw [ite_eq_left hB2.1, ite_eq_right h28_n, ite_eq_left hp7, ite_eq_left hB2.2.1] at hr
                   cases hr),
                 (by rw [h_rtmr_eq]; simp [hB2]),
                 (fun hfn => by
                   exfalso; rw [h_fnm_eq] at hfn
                   have hfac_eq : vx1t.2.2.2.2 = 2 := by dsimp [vx1t]; unfold vx1Step; simp [hB2.1, hlr2]
                   have hmd1_eq : vx1t.2.2.1 = 2 := by
                     dsimp [vx1t]; unfold vx1Step; rw [ite_eq_left hB2.1, ite_eq_right h28_n]
                     by_cases hp7 : p &&& 0x7F ≠ 0
                     · rw [ite_eq_left hp7, ite_eq_left hB2.2.1]; exact hmd2
                     · rw [ite_eq_right hp7]; exact hmd2
                   rw [hfac_eq, hmd1_eq] at hfn
                   by_cases hz : sp2t.1 = 0
                   · simp [hz] at hfn
                   · simp [hz, show ¬(0 < sp2t.1) by omega] at hfn),
                 (fun h3 => absurd h3 hmd3')⟩
      · by_cases hnf : n.fnm = true
        · by_cases hrt_neg : vj.state = 0 ∧ lr = s.md ∧ rtmr0 ≠ 0
          · have hlr2 : lr = 2 := by rw [hrt_neg.2.1, hmd2]
            have hlrA2 : lr &&& s.col = 2 := by rw [hlrA_eq_lr hrt_neg.1, hlr2]
            have hsp1_neg : s8 vx1t.1 ≤ 0 := by
              rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩; rw [hv]; omega; rw [hv]; decide
            have hda := Nat.div_add_mod add 256
            have hmf1_lt := vx1t.2.1.toNat_lt
            have hsp2_v0 : sp2t.1 ≤ 0 ∧ sp2t.1 * 256 + sp2t.2 ≤ 0 := by
              have := h_neg_sp2.2
              dsimp [sp2t]; unfold horizStep
              have hnotA2 : ¬((2 : Nat) &&& 1 ≠ 0 ∨ ((2 : Nat) = 0 ∧ s8 vx1t.1 < 0)) := by
                intro hor; rcases hor with h1 | ⟨h2, _⟩; exact absurd h1 (by decide); cases h2
              have hB2' : (2 : Nat) &&& 2 ≠ 0 ∨ ((2 : Nat) = 0 ∧ 0 < s8 vx1t.1) := Or.inl (by decide)
              simp only [Or.inl hrt_neg.1, hlrA2, hnotA2, hB2', ↓reduceIte]
              by_cases hng : add % 256 > vx1t.2.1.toNat
              · simp only [hng, ↓reduceIte]; split <;> exact ⟨by omega, by omega⟩
              · simp only [hng, ↓reduceIte]
                have hadd_ne256 : add % 256 ≠ 0 := by
                  have hfz : fric zi = 152 ∨ fric zi = 208 ∨ fric zi = 228 := by dsimp [zi]; unfold fric; split <;> decide
                  dsimp [add]; split <;> rcases hfz with h | h | h <;> rw [h] <;> decide
                have hne0 : s8 vx1t.1 ≤ -1 := by
                  rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨_, hm⟩
                  · rw [hv]; omega
                  · exfalso; rw [hm] at hng; exact absurd (Nat.pos_of_ne_zero hadd_ne256) (by simpa [UInt8.toNat_zero] using hng)
                split <;> exact ⟨by omega, by omega⟩
            by_cases h28_n : 28 ≤ (s8 s.vx).natAbs
            · have hnr : n.rspd = true := by cases hrr : n.rspd <;> simp_all
              refine ⟨_, hextraV0_mem, ?_⟩
              exact ⟨by rw [h_x24_eq]; exact x24_step_le0 hx_le hsp2_v0.1,
                     by have := hcol_v 0 hsp2_v0.2 h_neg_sp2.2; omega,
                     fun _ => hnr, by rw [h_rtmr_eq, ite_eq_right hB2]; exact Nat.le_trans hrt0_le (Nat.le_trans (by dsimp [rtmr0N]; split <;> omega) hnrt),
                     fun _ => rfl, fun h3 => absurd h3 hmd3'⟩
            · refine ⟨_, hgB0_mem, ?_⟩
              exact ⟨by rw [h_x24_eq]; exact Nat.le_trans (x24_step_le0 hx_le hsp2_v0.1) (Nat.le_add_right _ _),
                     by have := hcol_v 0 hsp2_v0.2 h_neg_sp2.2; omega,
                     (fun hr => by
                       exfalso; rw [h_rspd_eq] at hr; dsimp [vx1t] at hr; unfold vx1Step at hr
                       have hp7 : p &&& 0x7F ≠ 0 :=
                         hp7_of_bit 3 (by decide) (by intro h0; have hlr0' : lr = 0 := by { dsimp [lr]; simp [h0] }; omega)
                       rw [ite_eq_left hrt_neg.1, ite_eq_right h28_n, ite_eq_left hp7, ite_eq_left hrt_neg.2.1] at hr
                       cases hr),
                     (by rw [h_rtmr_eq, ite_eq_right hB2]; exact hrt0_le),
                     (fun hfn => by
                       exfalso; rw [h_fnm_eq] at hfn
                       have hfac_eq : vx1t.2.2.2.2 = 2 := by dsimp [vx1t]; unfold vx1Step; simp [hrt_neg.1, hlr2]
                       have hmd1_eq : vx1t.2.2.1 = 2 := by
                         dsimp [vx1t]; unfold vx1Step; rw [ite_eq_left hrt_neg.1, ite_eq_right h28_n]
                         by_cases hp7 : p &&& 0x7F ≠ 0
                         · rw [ite_eq_left hp7, ite_eq_left hrt_neg.2.1]; exact hmd2
                         · rw [ite_eq_right hp7]; exact hmd2
                       rw [hfac_eq, hmd1_eq] at hfn
                       by_cases hz : sp2t.1 = 0
                       · simp [hz] at hfn
                       · simp [hz, show ¬(0 < sp2t.1) by omega] at hfn),
                     (fun h3 => absurd h3 hmd3')⟩
          · refine ⟨_, hair_mem, ?_⟩
            have hsp2_neg_bnd : sp2t.1 * 256 + sp2t.2 ≤ (if 25 ≤ vxN then 456 else 2 * frGN : Int) := by
              have hfrA_pos : 208 ≤ frGN ∨ s.rspd = false := by
                dsimp [frGN]; by_cases h : n.rspd = true
                · left; simp [h]
                · right; cases h' : s.rspd <;> simp_all
              have hst_case : s.rspd = false → sp2t.1 * 256 + sp2t.2 ≤ 2 * frGN := by
                intro hrF
                have := h_neg_sp2.1; rw [hnf] at this; simp only [↓reduceIte] at this
                by_cases h33 : 33 ≤ vxN
                · have : frGN = 208 := by dsimp [frGN]; simp [h33]
                  omega
                · have hzi208 : fric zi ≤ 152 ∨ (s8 s.vx).natAbs ≥ 0x19 := by
                    by_cases h25 : (s8 s.vx).natAbs ≥ 0x19
                    · right; exact h25
                    · left; dsimp [zi]; unfold xPhysIdx
                      by_cases hst : vj.state = 0
                      · rw [ite_eq_left hst]
                        by_cases hlm : lr = s.md
                        · rw [ite_eq_left hlm]
                          have hnotB : ¬((p &&& 0xC0) &&& 0x40 ≠ 0 ∨ rtmr0 ≠ 0) := by
                            intro hor; rcases hor with hb | hr0
                            · exact hB2 ⟨hst, hlm, hb⟩
                            · exact hrt_neg ⟨hst, hlm, hr0⟩
                          rw [ite_eq_right hnotB]; simp [hrF, show ¬((s8 s.vx).natAbs ≥ 0x21) by omega, fric]
                        · rw [ite_eq_right hlm]; simp [hrF, show ¬((s8 s.vx).natAbs ≥ 0x21) by omega, fric]
                      · rw [ite_eq_right hst, ite_eq_right h25]; simp [hrF, show ¬((s8 s.vx).natAbs ≥ 0x21) by omega, fric]
                  have ha_or_neg : add ≤ 304 ∨ s8 vx1t.1 ≤ -25 := by
                    rcases hzi208 with h152 | h25
                    · left; dsimp [add]; split <;> omega
                    · right; rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
                      · rw [hv]; omega
                      · have : s8 vx1t.1 = s8 s.vx := by
                          dsimp [vx1t]; unfold vx1Step
                          by_cases hst : vj.state = 0
                          · by_cases h28 : (s8 s.vx).natAbs ≥ 28
                            · simp [hst, h28]
                            · by_cases hp7 : p &&& 0x7F ≠ 0
                              · by_cases hlm : lr = s.md <;> simp [hst, h28, show p &&& 127 ≠ 0 from hp7, hlm, show ¬((s8 s.vx).natAbs < 0x0B) by omega]
                              · simp [hst, h28, show ¬(p &&& 127 ≠ 0) from hp7]
                          · simp [hst]
                        omega
                  have hsp1_neg : s8 vx1t.1 ≤ 0 := by
                    rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩; rw [hv]; omega; rw [hv]; decide
                  have hmf1_lt := vx1t.2.1.toNat_lt
                  have hsp1_sum : s8 vx1t.1 * 256 + vx1t.2.1.toNat ≤ 0 := by
                    rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, hm⟩
                    · rw [hv]; omega
                    · rw [hv, hm]; simp [show s8 0 = 0 by decide]
                  have hdm := Nat.div_add_mod (vx1t.2.1.toNat + add) 256
                  have hdm_a := Nat.div_add_mod add 256
                  have hmod := Nat.mod_lt (vx1t.2.1.toNat + add) (by decide : 0 < 256)
                  have hmd2' := Nat.mod_lt (vx1t.2.1.toNat + 256 - add % 256) (by decide : 0 < 256)
                  dsimp [sp2t]; unfold horizStep
                  rcases ha_or_neg with ha304 | hle25
                  · by_cases hrun : vj.state = 0 ∨ lr ≠ 0
                    · simp only [hrun, ↓reduceIte]
                      by_cases hA : (lr &&& s.col) &&& 1 ≠ 0 ∨ (lr &&& s.col = 0 ∧ s8 vx1t.1 < 0)
                      · simp only [hA, ↓reduceIte]
                        by_cases hsp : maxR ≤ s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat)
                        · exfalso; have := hcap_ge12; omega
                        · simp only [hsp, ↓reduceIte]; have := hfrGN_ge152; omega
                      · simp only [hA, ↓reduceIte]
                        by_cases hB : (lr &&& s.col) &&& 2 ≠ 0 ∨ (lr &&& s.col = 0 ∧ 0 < s8 vx1t.1)
                        · simp only [hB, ↓reduceIte]
                          by_cases hng : add % 256 > vx1t.2.1.toNat
                          · simp only [hng, ↓reduceIte]; split <;> omega
                          · simp only [hng, ↓reduceIte]; split <;> omega
                        · simp only [hB, ↓reduceIte]; omega
                    · simp only [hrun, ↓reduceIte]; omega
                  · by_cases hrun : vj.state = 0 ∨ lr ≠ 0
                    · simp only [hrun, ↓reduceIte]
                      by_cases hA : (lr &&& s.col) &&& 1 ≠ 0 ∨ (lr &&& s.col = 0 ∧ s8 vx1t.1 < 0)
                      · simp only [hA, ↓reduceIte]; split <;> omega
                      · simp only [hA, ↓reduceIte]
                        by_cases hB : (lr &&& s.col) &&& 2 ≠ 0 ∨ (lr &&& s.col = 0 ∧ 0 < s8 vx1t.1)
                        · simp only [hB, ↓reduceIte]
                          by_cases hng : add % 256 > vx1t.2.1.toNat
                          · simp only [hng, ↓reduceIte]; split <;> omega
                          · simp only [hng, ↓reduceIte]; split <;> omega
                        · simp only [hB, ↓reduceIte]; omega
                    · simp only [hrun, ↓reduceIte]; omega
              rcases hfrA_pos with h208 | hrF
              · have := h_neg_sp2.1; rw [hnf] at this; simp only [↓reduceIte] at this; split <;> omega
              · have := hst_case hrF; split <;> omega
            have hb : sp2t.1 * 256 + sp2t.2 ≤ ((Nat.min ((if 25 ≤ vxN then 40 else 24) * 256 + 255)
                (n.v + (if n.fnm then 2 * (if 25 ≤ vxN then 228 else frGN) else (if 25 ≤ vxN then 228 else frGN))) : Nat) : Int) := by
              rw [hnf]; simp only [↓reduceIte, Nat.min_def]
              by_cases h25 : 25 ≤ vxN
              · simp only [h25, ↓reduceIte] at hsp2_neg_bnd ⊢; split <;> omega
              · simp only [h25, ↓reduceIte] at hsp2_neg_bnd ⊢; split <;> omega
            have hsp2_le0 : sp2t.1 ≤ ((Nat.min ((if 25 ≤ vxN then 40 else 24) * 256 + 255)
                (n.v + (if n.fnm then 2 * (if 25 ≤ vxN then 228 else frGN) else (if 25 ≤ vxN then 228 else frGN))) / 256 : Nat) : Int) := by
              have hdm := Nat.div_add_mod (Nat.min ((if 25 ≤ vxN then 40 else 24) * 256 + 255)
                (n.v + (if n.fnm then 2 * (if 25 ≤ vxN then 228 else frGN) else (if 25 ≤ vxN then 228 else frGN)))) 256
              have hml := Nat.mod_lt (Nat.min ((if 25 ≤ vxN then 40 else 24) * 256 + 255)
                (n.v + (if n.fnm then 2 * (if 25 ≤ vxN then 228 else frGN) else (if 25 ≤ vxN then 228 else frGN)))) (by decide : 0 < 256)
              have hnn_b : (0 : Int) ≤ sp2t.2 := Int.natCast_nonneg _
              omega
            exact ⟨by rw [h_x24_eq]; exact x24_step_le hx_le hsp2_le0, hcol_v _ hb h_neg_sp2.2,
                   fun hr => by
                     rcases hr_neg hr with h1 | ⟨h2, h3⟩
                     · simp [h1]
                     · have hrt : n.rspd = true := by cases hrr : n.rspd <;> simp_all
                       simp [hrt],
                   by rw [h_rtmr_eq, ite_eq_right hB2]; exact hrt0_le,
                   fun _ => hnf, fun h3 => absurd h3 hmd3'⟩
        · have hnfF : n.fnm = false := by cases h' : n.fnm <;> simp_all
          by_cases hrt_neg : vj.state = 0 ∧ lr = s.md ∧ rtmr0 ≠ 0
          · have hlr2 : lr = 2 := by rw [hrt_neg.2.1, hmd2]
            have hlrA2 : lr &&& s.col = 2 := by rw [hlrA_eq_lr hrt_neg.1, hlr2]
            have hsp1_neg : s8 vx1t.1 ≤ 0 := by
              rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩; rw [hv]; omega; rw [hv]; decide
            have hda := Nat.div_add_mod add 256
            have hmf1_lt := vx1t.2.1.toNat_lt
            have hsp2_v0 : sp2t.1 ≤ 0 ∧ sp2t.1 * 256 + sp2t.2 ≤ 0 := by
              have := h_neg_sp2.2
              dsimp [sp2t]; unfold horizStep
              have hnotA2 : ¬((2 : Nat) &&& 1 ≠ 0 ∨ ((2 : Nat) = 0 ∧ s8 vx1t.1 < 0)) := by
                intro hor; rcases hor with h1 | ⟨h2, _⟩; exact absurd h1 (by decide); cases h2
              have hB2' : (2 : Nat) &&& 2 ≠ 0 ∨ ((2 : Nat) = 0 ∧ 0 < s8 vx1t.1) := Or.inl (by decide)
              simp only [Or.inl hrt_neg.1, hlrA2, hnotA2, hB2', ↓reduceIte]
              by_cases hng : add % 256 > vx1t.2.1.toNat
              · simp only [hng, ↓reduceIte]; split <;> exact ⟨by omega, by omega⟩
              · simp only [hng, ↓reduceIte]
                have hadd_ne256 : add % 256 ≠ 0 := by
                  have hfz : fric zi = 152 ∨ fric zi = 208 ∨ fric zi = 228 := by dsimp [zi]; unfold fric; split <;> decide
                  dsimp [add]; split <;> rcases hfz with h | h | h <;> rw [h] <;> decide
                have hne0 : s8 vx1t.1 ≤ -1 := by
                  rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨_, hm⟩
                  · rw [hv]; omega
                  · exfalso; rw [hm] at hng; exact absurd (Nat.pos_of_ne_zero hadd_ne256) (by simpa [UInt8.toNat_zero] using hng)
                split <;> exact ⟨by omega, by omega⟩
            by_cases h28_n : 28 ≤ (s8 s.vx).natAbs
            · have hnr : n.rspd = true := by cases hrr : n.rspd <;> simp_all
              refine ⟨_, hextraV0_mem, ?_⟩
              exact ⟨by rw [h_x24_eq]; exact x24_step_le0 hx_le hsp2_v0.1,
                     by have := hcol_v 0 hsp2_v0.2 h_neg_sp2.2; omega,
                     fun _ => hnr, by rw [h_rtmr_eq, ite_eq_right hB2]; exact Nat.le_trans hrt0_le (Nat.le_trans (by dsimp [rtmr0N]; split <;> omega) hnrt),
                     fun _ => rfl, fun h3 => absurd h3 hmd3'⟩
            · refine ⟨_, hgB0_mem, ?_⟩
              exact ⟨by rw [h_x24_eq]; exact Nat.le_trans (x24_step_le0 hx_le hsp2_v0.1) (Nat.le_add_right _ _),
                     by have := hcol_v 0 hsp2_v0.2 h_neg_sp2.2; omega,
                     (fun hr => by
                       exfalso; rw [h_rspd_eq] at hr; dsimp [vx1t] at hr; unfold vx1Step at hr
                       have hp7 : p &&& 0x7F ≠ 0 :=
                         hp7_of_bit 3 (by decide) (by intro h0; have hlr0' : lr = 0 := by { dsimp [lr]; simp [h0] }; omega)
                       rw [ite_eq_left hrt_neg.1, ite_eq_right h28_n, ite_eq_left hp7, ite_eq_left hrt_neg.2.1] at hr
                       cases hr),
                     (by rw [h_rtmr_eq, ite_eq_right hB2]; exact hrt0_le),
                     (fun hfn => by
                       exfalso; rw [h_fnm_eq] at hfn
                       have hfac_eq : vx1t.2.2.2.2 = 2 := by dsimp [vx1t]; unfold vx1Step; simp [hrt_neg.1, hlr2]
                       have hmd1_eq : vx1t.2.2.1 = 2 := by
                         dsimp [vx1t]; unfold vx1Step; rw [ite_eq_left hrt_neg.1, ite_eq_right h28_n]
                         by_cases hp7 : p &&& 0x7F ≠ 0
                         · rw [ite_eq_left hp7, ite_eq_left hrt_neg.2.1]; exact hmd2
                         · rw [ite_eq_right hp7]; exact hmd2
                       rw [hfac_eq, hmd1_eq] at hfn
                       by_cases hz : sp2t.1 = 0
                       · simp [hz] at hfn
                       · simp [hz, show ¬(0 < sp2t.1) by omega] at hfn),
                     (fun h3 => absurd h3 hmd3')⟩
          refine ⟨_, hlr0_mem hnfF, ?_⟩
          have hb : sp2t.1 * 256 + sp2t.2 ≤ (frGN : Int) := by
            by_cases h33 : 33 ≤ vxN
            · have hf208 : frGN = 208 := by dsimp [frGN]; simp [h33]
              have := h_neg_sp2.1; simp only [hnfF, Bool.false_eq_true, ↓reduceIte] at this; omega
            · by_cases hrS : s.rspd = true
              · have hf208 : frGN = 208 := by dsimp [frGN]; simp [hr_le hrS]
                have := h_neg_sp2.1; simp only [hnfF, Bool.false_eq_true, ↓reduceIte] at this; omega
              · have hrF : s.rspd = false := by cases h' : s.rspd <;> simp_all
                have hzi152 : fric zi ≤ 152 ∨ (s8 s.vx).natAbs ≥ 0x19 := by
                  by_cases h25 : (s8 s.vx).natAbs ≥ 0x19
                  · right; exact h25
                  · left; dsimp [zi]; unfold xPhysIdx
                    by_cases hst : vj.state = 0
                    · rw [ite_eq_left hst]
                      by_cases hlm : lr = s.md
                      · rw [ite_eq_left hlm]
                        have hnotB : ¬((p &&& 0xC0) &&& 0x40 ≠ 0 ∨ rtmr0 ≠ 0) := by
                          intro hor; rcases hor with hb' | hr0
                          · exact hB2 ⟨hst, hlm, hb'⟩
                          · exact hrt_neg ⟨hst, hlm, hr0⟩
                        rw [ite_eq_right hnotB]; simp [hrF, show ¬((s8 s.vx).natAbs ≥ 0x21) by omega, fric]
                      · rw [ite_eq_right hlm]; simp [hrF, show ¬((s8 s.vx).natAbs ≥ 0x21) by omega, fric]
                    · rw [ite_eq_right hst, ite_eq_right h25]; simp [hrF, show ¬((s8 s.vx).natAbs ≥ 0x21) by omega, fric]
                have ha_or_neg : add ≤ 152 ∨ s8 vx1t.1 ≤ -25 := by
                  rcases hzi152 with h152 | h25
                  · left
                    have hfm : s.facing = s.md := by
                      by_cases he : s.facing = s.md
                      · exact he
                      · have := hfnm_le (decide_eq_true he); rw [hnfF] at this; cases this
                    dsimp [add]; rw [ite_eq_left hfm]; exact h152
                  · right; rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
                    · rw [hv]; omega
                    · have : s8 vx1t.1 = s8 s.vx := by
                        dsimp [vx1t]; unfold vx1Step
                        by_cases hst : vj.state = 0
                        · by_cases h28 : (s8 s.vx).natAbs ≥ 28
                          · simp [hst, h28]
                          · by_cases hp7 : p &&& 0x7F ≠ 0
                            · by_cases hlm : lr = s.md <;> simp [hst, h28, show p &&& 127 ≠ 0 from hp7, hlm, show ¬((s8 s.vx).natAbs < 0x0B) by omega]
                            · simp [hst, h28, show ¬(p &&& 127 ≠ 0) from hp7]
                        · simp [hst]
                      omega
                have hsp1_neg : s8 vx1t.1 ≤ 0 := by
                  rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩; rw [hv]; omega; rw [hv]; decide
                have hmf1_lt := vx1t.2.1.toNat_lt
                have hsp1_sum : s8 vx1t.1 * 256 + vx1t.2.1.toNat ≤ 0 := by
                  rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, hm⟩
                  · rw [hv]; omega
                  · rw [hv, hm]; simp [show s8 0 = 0 by decide]
                have hdm := Nat.div_add_mod (vx1t.2.1.toNat + add) 256
                have hdm_a := Nat.div_add_mod add 256
                have hmod := Nat.mod_lt (vx1t.2.1.toNat + add) (by decide : 0 < 256)
                have hmd2' := Nat.mod_lt (vx1t.2.1.toNat + 256 - add % 256) (by decide : 0 < 256)
                dsimp [sp2t]; unfold horizStep
                rcases ha_or_neg with ha152 | hle25
                · by_cases hrun : vj.state = 0 ∨ lr ≠ 0
                  · simp only [hrun, ↓reduceIte]
                    by_cases hA : (lr &&& s.col) &&& 1 ≠ 0 ∨ (lr &&& s.col = 0 ∧ s8 vx1t.1 < 0)
                    · simp only [hA, ↓reduceIte]
                      by_cases hsp : maxR ≤ s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat)
                      · exfalso; have h12 : 12 ≤ maxR := by dsimp [maxR, yi, capR]; split <;> decide
                        omega
                      · simp only [hsp, ↓reduceIte]; have := hfrGN_ge152; omega
                    · simp only [hA, ↓reduceIte]
                      by_cases hB : (lr &&& s.col) &&& 2 ≠ 0 ∨ (lr &&& s.col = 0 ∧ 0 < s8 vx1t.1)
                      · simp only [hB, ↓reduceIte]
                        by_cases hng : add % 256 > vx1t.2.1.toNat
                        · simp only [hng, ↓reduceIte]; split <;> omega
                        · simp only [hng, ↓reduceIte]; split <;> have := hfrGN_ge152 <;> omega
                      · simp only [hB, ↓reduceIte]; have := hfrGN_ge152; omega
                  · simp only [hrun, ↓reduceIte]; have := hfrGN_ge152; omega
                · by_cases hrun : vj.state = 0 ∨ lr ≠ 0
                  · simp only [hrun, ↓reduceIte]
                    by_cases hA : (lr &&& s.col) &&& 1 ≠ 0 ∨ (lr &&& s.col = 0 ∧ s8 vx1t.1 < 0)
                    · simp only [hA, ↓reduceIte]
                      by_cases hsp : maxR ≤ s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat)
                      · exfalso; have h12 : 12 ≤ maxR := by dsimp [maxR, yi, capR]; split <;> decide
                        omega
                      · simp only [hsp, ↓reduceIte]; omega
                    · simp only [hA, ↓reduceIte]
                      by_cases hB : (lr &&& s.col) &&& 2 ≠ 0 ∨ (lr &&& s.col = 0 ∧ 0 < s8 vx1t.1)
                      · simp only [hB, ↓reduceIte]
                        by_cases hng : add % 256 > vx1t.2.1.toNat
                        · simp only [hng, ↓reduceIte]; split <;> omega
                        · simp only [hng, ↓reduceIte]; split <;> omega
                      · simp only [hB, ↓reduceIte]; omega
                  · simp only [hrun, ↓reduceIte]; omega
          have hsp2_le0 : sp2t.1 ≤ 0 := by
            have := h_neg_sp2.2; have := hfrGN_le208; omega
          exact ⟨by rw [h_x24_eq]; exact x24_step_le0 hx_le hsp2_le0, hcol_v _ hb h_neg_sp2.2,
                 fun hr => by
                   rcases hr_neg hr with h1 | ⟨h2, h3⟩
                   · exact h1
                   · cases hrr : n.rspd <;> simp_all,
                 by rw [h_rtmr_eq, ite_eq_right hB2]; exact hrt0_le,
                 fun _ => rfl, fun h3 => absurd h3 hmd3'⟩
  · -- Non-negative speed `0 ≤ s8 s.vx`!
    have hsp_nn : 0 ≤ s8 s.vx := by omega
    have hsp_leN : (s8 s.vx).natAbs ≤ vxN := by
      unfold v0ROf at hv_le; simp [hneg] at hv_le; omega
    by_cases hvj0 : vj.state = 0
    · by_cases hlrmd : lr = s.md
      · by_cases hlr0 : lr = 0
        · have hmd0 : s.md = 0 := by rw [← hlrmd, hlr0]
          obtain ⟨hvx0, hxmf0⟩ := hmd0_zero hmd0
          have hv1_0 : vx1t.1 = 0 ∧ vx1t.2.1 = 0 := by
            dsimp [vx1t]; unfold vx1Step
            simp only [hvj0, hvx0, hxmf0, show s8 0 = 0 by decide, hmd0, hlr0, ↓reduceIte]
            by_cases h28 : (0 : Int).natAbs ≥ 28
            · exact absurd h28 (by decide)
            · simp only [h28, ↓reduceIte]
              by_cases hp7 : p &&& 0x7F ≠ 0 <;> simp [hp7]
          have hsp2_0 : sp2t.1 = 0 ∧ sp2t.2 = 0 := by
            dsimp [sp2t]; unfold horizStep
            simp [hvj0, hlrA_eq_lr hvj0, hlr0, hv1_0.1, hv1_0.2, show s8 0 = 0 by decide]
          by_cases hB : (p &&& 0xC0) &&& 0x40 ≠ 0
          · refine ⟨_, hextraV0_mem, ?_⟩
            exact ⟨by rw [h_x24_eq, hsp2_0.1]; simpa using hx_le,
                   hcol_v 0 (by rw [hsp2_0.1, hsp2_0.2]; decide) (by rw [hsp2_0.2]; decide),
                   fun hr => by
                     rw [h_rspd_eq] at hr; dsimp [vx1t] at hr; unfold vx1Step at hr
                     simp only [hvj0, hvx0, show s8 0 = 0 by decide, hmd0, hlr0, ↓reduceIte] at hr
                     by_cases h28 : (0 : Int).natAbs ≥ 28
                     · exact absurd h28 (by decide)
                     · simp only [h28, ↓reduceIte] at hr
                       by_cases hp7 : p &&& 0x7F ≠ 0
                       · rw [ite_eq_left hp7] at hr; cases hr
                       · rw [ite_eq_right hp7] at hr; exact hr_le hr,
                   by rw [h_rtmr_eq]; simp [hvj0, hlrmd, hB],
                   fun _ => rfl, fun h3 => absurd h3 hmd3'⟩
          · refine ⟨_, hair_mem, ?_⟩
            exact ⟨by rw [h_x24_eq, hsp2_0.1]; exact Int.toNat_le.mpr (by simp; omega),
                   hcol_v _ (by rw [hsp2_0.1, hsp2_0.2]; omega) (by rw [hsp2_0.2]; decide),
                   fun hr => by
                     rw [h_rspd_eq] at hr; dsimp [vx1t] at hr; unfold vx1Step at hr
                     simp only [hvj0, hvx0, show s8 0 = 0 by decide, hmd0, hlr0, ↓reduceIte] at hr
                     by_cases h28 : (0 : Int).natAbs ≥ 28
                     · exact absurd h28 (by decide)
                     · simp only [h28, ↓reduceIte] at hr
                       by_cases hp7 : p &&& 0x7F ≠ 0
                       · rw [ite_eq_left hp7] at hr; cases hr
                       · rw [ite_eq_right hp7] at hr; dsimp only; split; rfl; exact hr_le hr,
                   by rw [h_rtmr_eq]; simp only [hvj0, hlrmd, hB, and_false, ↓reduceIte]; exact hrt0_le,
                   fun hfn => by
                     rw [h_fnm_eq] at hfn
                     have hf_eq : vx1t.2.2.2.2 = s.facing ∧ vx1t.2.2.1 = s.md := by
                       dsimp [vx1t]; unfold vx1Step
                       simp only [hvj0, hvx0, show s8 0 = 0 by decide, hmd0, hlr0, ↓reduceIte]
                       by_cases h28 : (0 : Int).natAbs ≥ 28
                       · exact absurd h28 (by decide)
                       · simp only [h28, ↓reduceIte]
                         by_cases hp7 : p &&& 0x7F ≠ 0
                         · rw [ite_eq_left hp7]; exact ⟨rfl, rfl⟩
                         · rw [ite_eq_right hp7]; exact ⟨rfl, rfl⟩
                     rw [hf_eq.1, hf_eq.2, hsp2_0.1] at hfn
                     exact hfnm_le (decide_eq_true (by simpa using hfn)),
                   fun h3 => absurd h3 hmd3'⟩
        · have hlr_md_eq : lr = 1 ∨ lr = 2 := by
            have : s.md ≠ 3 := hmd3; omega
          have hfac_md : vx1t.2.2.2.2 = lr ∧ vx1t.2.2.1 = s.md := by
            have hmd0' : s.md ≠ 0 := by rw [← hlrmd]; exact hlr0
            dsimp [vx1t]; unfold vx1Step; simp only [hvj0, hlrmd, ↓reduceIte]
            split <;> (try split) <;> (try split) <;> simp [hmd0']
          have hfnm_f : fnmOf (stepWarp s p) = false := by
            rw [h_fnm_eq, hfac_md.1, hfac_md.2, hlrmd]
            rcases hlr_md_eq with h1 | h2
            · have hnn1 : 0 ≤ sp2t.1 := by
                have hlrA1 : lr &&& s.col = 1 := by rw [hlrA_eq_lr hvj0, h1]
                have hv1_nn : 0 ≤ s8 vx1t.1 := by
                  rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩; rw [hv]; exact hsp_nn; rw [hv]; decide
                dsimp [sp2t]; unfold horizStep
                simp only [Or.inl hvj0, hlrA1, show (1 : Nat) &&& 1 ≠ 0 ∨ ((1 : Nat) = 0 ∧ s8 vx1t.1 < 0) from Or.inl (by decide), ↓reduceIte]
                split <;> omega
              rw [show s.md = 1 by omega]
              by_cases hz : sp2t.1 = 0
              · simp [hz]
              · simp [hz, show 0 < sp2t.1 by omega]
            · have hmd2' : s.md = 2 := by rw [← hlrmd, h2]
              have hvx0' : s8 s.vx = 0 := by
                by_cases hz : s8 s.vx = 0; exact hz; have := hmd_pos (by omega); omega
              have hvx0_u : s.vx = 0 :=
                UInt8.toNat_inj.mp (by change s.vx.toNat = 0; have := UInt8.toNat_lt s.vx; unfold s8 at hvx0'; split at hvx0' <;> omega)
              have hv1_0 : vx1t.1 = 0 := by
                dsimp [vx1t]; unfold vx1Step
                simp only [hvj0, hvx0_u, show s8 0 = 0 by decide, hmd2', h2, ↓reduceIte]
                have h28 : ¬((0 : Int).natAbs ≥ 28) := by decide
                simp only [h28, ↓reduceIte]
                by_cases hp7 : p &&& 0x7F ≠ 0
                · simp [show p &&& 127 ≠ 0 from hp7]
                · simp [show ¬(p &&& 127 ≠ 0) from hp7]
              have hnp2 : sp2t.1 ≤ 0 := by
                have hlrA2 : lr &&& s.col = 2 := by rw [hlrA_eq_lr hvj0, h2]
                dsimp [sp2t]; unfold horizStep
                have hnotA2 : ¬((2 : Nat) &&& 1 ≠ 0 ∨ ((2 : Nat) = 0 ∧ s8 vx1t.1 < 0)) := by
                  intro hor; rcases hor with h' | ⟨h', _⟩; exact absurd h' (by decide); cases h'
                simp only [Or.inl hvj0, hlrA2, hv1_0, show s8 0 = 0 by decide, hnotA2,
                  show (2 : Nat) &&& 2 ≠ 0 ∨ ((2 : Nat) = 0 ∧ (0 : Int) < 0) from Or.inl (by decide), ↓reduceIte]
                by_cases hng : add % 256 > vx1t.2.1.toNat
                · simp only [hng, ↓reduceIte]; split <;> omega
                · simp only [hng, ↓reduceIte]; split <;> omega
              rw [hmd2']
              by_cases hz : sp2t.1 = 0 <;> simp [hz, show ¬(0 < sp2t.1) by omega]
          have hAc_lr : lr &&& s.col &&& 1 ≠ 0 ∨ s8 vx1t.1 ≤ 24 := by
            rw [hlrA_eq_lr hvj0]
            rcases hlr_md_eq with h1 | h2
            · left; rw [h1]; decide
            · right; have hmd2' : s.md = 2 := by rw [← hlrmd, h2]
              have hvx0' : s8 s.vx = 0 := by by_cases hz : s8 s.vx = 0; exact hz; have := hmd_pos (by omega); omega
              rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
              · rw [hv]; omega
              · rw [hv]; decide
          have h_rG : vx1t.2.2.2.1 = true → decide (28 ≤ vxN) = true := by
            intro hr; dsimp [vx1t] at hr; unfold vx1Step at hr; simp only [hvj0, hlrmd, ↓reduceIte] at hr
            by_cases h28 : (s8 s.vx).natAbs ≥ 28
            · exact decide_eq_true (by omega)
            · simp only [h28, ↓reduceIte] at hr
              by_cases hp7 : p &&& 0x7F ≠ 0
              · simp [hp7] at hr
              · exfalso
                exact absurd (hp7_of_bit 3 (by decide) (by intro h0; have hlr0' : lr = 0 := by { dsimp [lr]; simp [h0] }; exact hlr0 hlr0')) hp7
          by_cases hB : (p &&& 0xC0) &&& 0x40 ≠ 0
          · refine ⟨_, hgB1_mem, ?_⟩
            have hyi : yi = 0 := by dsimp [yi]; unfold xPhysIdx; simp [hvj0, hlrmd, hB]
            have hzi : zi = 0 := by dsimp [zi]; unfold xPhysIdx; simp [hvj0, hlrmd, hB]
            have hcap0' : maxR ≤ 40 := by dsimp [maxR]; rw [hyi]; decide
            have hfr0' : fric zi ≤ 228 := by rw [hzi]; decide
            exact hmk_out hcap0' (hadd_le_fnm 228 hfr0') (Or.inr hvx1.2.1) h_rG
              (by simp [hvj0, hlrmd, hB]) (fun hfn => by rw [hfnm_f] at hfn; cases hfn) hmd3'
          · refine ⟨_, hgB0_mem, ?_⟩
            have hcap0 : maxR ≤ ((if 0 < rtmr0N then 40 else 24 : Nat) : Int) := by
              dsimp [maxR, yi]; unfold xPhysIdx; simp only [hvj0, hlrmd, hB, ↓reduceIte]
              by_cases hr0 : rtmr0 ≠ 0
              · rw [ite_eq_left (Or.inr hr0), ite_eq_left (show 0 < rtmr0N by omega)]; decide
              · rw [ite_eq_right (by intro hor; rcases hor with h1 | h2; exact h1; exact hr0 h2)]
                by_cases hrN : 0 < rtmr0N
                · rw [ite_eq_left hrN]; simp [capR]
                · rw [ite_eq_right hrN]; simp [capR]
            have hfr0 : fric zi ≤ (if 0 < rtmr0N then 228 else frGN) := by
              by_cases hrN : 0 < rtmr0N
              · rw [ite_eq_left hrN]; dsimp [zi]; unfold fric; split <;> decide
              · rw [ite_eq_right hrN]
                have hr0 : rtmr0 = 0 := by omega
                have hzi_nz : zi ≠ 0 := by
                  dsimp [zi]; unfold xPhysIdx; simp [hvj0, hlrmd, hB, hr0]; split <;> decide
                exact hfr_not_zero hzi_nz hsp_nn hsp_leN
            have hAc0 : lr &&& s.col &&& 1 ≠ 0 ∨ s8 vx1t.1 ≤ ((if 0 < rtmr0N then 40 else 24 : Nat) : Int) := by
              by_cases hr0 : 0 < rtmr0N
              · rw [ite_eq_left hr0]; exact Or.inr hvx1.2.1
              · rw [ite_eq_right hr0]; exact hAc_lr
            exact hmk_out (cap := if 0 < rtmr0N then 40 else 24) (fr := if 0 < rtmr0N then 228 else frGN)
              hcap0 (hadd_le_fnm _ hfr0) hAc0 h_rG
              (by simp only [hvj0, hlrmd, hB, and_false, ↓reduceIte]; exact hrt0_le) (fun hfn => by rw [hfnm_f] at hfn; cases hfn) hmd3'
      · -- `lr ≠ s.md`
        have hyi : yi = 1 := by dsimp [yi]; unfold xPhysIdx; simp [hvj0, hlrmd]
        have hzi : fric zi ≤ frGN := hfr_not_zero (by dsimp [zi]; unfold xPhysIdx; simp [hvj0, hlrmd]; split <;> decide) hsp_nn hsp_leN
        by_cases h11 : (s8 s.vx).natAbs < 11
        · by_cases hnf : n.fnm = true
          · refine ⟨_, hair_mem, ?_⟩
            have hfrA : fric zi ≤ (if 25 ≤ vxN then 228 else frGN) := by split <;> omega
            have hAcA : lr &&& s.col &&& 1 ≠ 0 ∨ s8 vx1t.1 ≤ ((if 25 ≤ vxN then 40 else 24 : Nat) : Int) := by
              right; rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
              · rw [hv]; by_cases h25 : 25 ≤ vxN <;> simp [h25] <;> omega
              · rw [hv]; by_cases h25 : 25 ≤ vxN <;> simp [h25] <;> decide
            have hcapA : maxR ≤ ((if 25 ≤ vxN then 40 else 24 : Nat) : Int) := by
              dsimp [maxR]; rw [hyi]; by_cases h25 : 25 ≤ vxN <;> simp [h25, capR]
            exact hmk_out (cap := if 25 ≤ vxN then 40 else 24) (fr := if 25 ≤ vxN then 228 else frGN)
              hcapA (hadd_le_fnm _ hfrA) hAcA
              (h_rA_pos hsp_nn hsp_leN) (by simp only [hvj0, hlrmd, false_and, and_false, ↓reduceIte]; exact hrt0_le) (fun _ => hnf) hmd3'
          · have hnfF : n.fnm = false := by cases h' : n.fnm <;> simp_all
            by_cases hp7 : p &&& 0x7F ≠ 0
            · refine ⟨_, hlr0_mem hnfF, ?_⟩
              have hv1_0 : vx1t.1 = 0 ∧ vx1t.2.1 = 0 := by
                dsimp [vx1t]; unfold vx1Step
                rw [ite_eq_left hvj0, ite_eq_right (by omega : ¬((s8 s.vx).natAbs ≥ 0x1C)),
                    ite_eq_left hp7, ite_eq_right hlrmd, ite_eq_left h11]
                exact ⟨rfl, rfl⟩
              have hr := horizStep_r_le vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
                24 frGN 0 hcap_ge1 (by dsimp [maxR]; rw [hyi]; decide)
                (by have := hadd_le_fnm frGN hzi; simpa [hnfF] using this)
                hlrA_le3 (Or.inr (by rw [hv1_0.1]; decide)) (fun h0 => by simp [h0])
                (UInt8.toNat_lt _) (by rw [hv1_0.1, hv1_0.2]; decide)
              have hbound : sp2t.1 * 256 + sp2t.2 ≤ (frGN : Int) := by
                have h1 : sp2t.1 * 256 + sp2t.2 ≤ ((Nat.min (24 * 256 + 255) (0 + frGN) : Nat) : Int) := hr.1
                have h2 := hfrGN_le208; simp only [Nat.min_def] at h1; split at h1 <;> omega
              have hsp2_0 : sp2t.1 ≤ 0 := by have := hfrGN_le208; omega
              exact ⟨by rw [h_x24_eq]; exact x24_step_le0 hx_le hsp2_0, hcol_v _ hbound hr.2,
                     fun hr' => by
                       rw [h_rspd_eq] at hr'; dsimp [vx1t] at hr'; unfold vx1Step at hr'
                       rw [ite_eq_left hvj0, ite_eq_right (by omega : ¬((s8 s.vx).natAbs ≥ 0x1C)),
                           ite_eq_left hp7, ite_eq_right hlrmd, ite_eq_left h11] at hr'
                       exact hr_le hr',
                     by rw [h_rtmr_eq]; simp only [hvj0, hlrmd, false_and, and_false, ↓reduceIte]; exact hrt0_le,
                     fun _ => rfl, fun h3 => absurd h3 hmd3'⟩
            · -- `p &&& 0x7F = 0` ⇒ `lr = 0`, `vx1t = (s.vx, s.xmf, s.md, s.rspd, s.facing)`, covered by `hair_mem`!
              refine ⟨_, hair_mem, ?_⟩
              have hcapA : maxR ≤ ((if 25 ≤ vxN then 40 else 24 : Nat) : Int) := by
                dsimp [maxR]; rw [hyi]; by_cases h25 : 25 ≤ vxN <;> simp [h25, capR]
              have hfrA : fric zi ≤ (if 25 ≤ vxN then 228 else frGN) := by split <;> omega
              have hAcA : lr &&& s.col &&& 1 ≠ 0 ∨ s8 vx1t.1 ≤ ((if 25 ≤ vxN then 40 else 24 : Nat) : Int) := by
                right; rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
                · rw [hv]; by_cases h25 : 25 ≤ vxN <;> simp [h25] <;> omega
                · rw [hv]; by_cases h25 : 25 ≤ vxN <;> simp [h25, show s8 0 = 0 by decide]
              have hlr0' : lr = 0 := by
                have hp3 : p &&& 3 = 0 := by
                  rcases Nat.eq_zero_or_pos (p &&& 3) with hz | hpos
                  · exact hz
                  · exact absurd (hp7_of_bit 3 (by decide) (by omega)) hp7
                dsimp [lr]; simp [hp3]
              have hfm_eq : s.facing = s.md := by
                by_cases he : s.facing = s.md; exact he
                have := hfnm_le (decide_eq_true he); rw [hnfF] at this; cases this
              have hsp2_nn : 0 ≤ sp2t.1 := by
                have hv1_eq : vx1t.1 = s.vx := by
                  dsimp [vx1t]; unfold vx1Step
                  simp [hvj0, show ¬((s8 s.vx).natAbs ≥ 28) by omega, show ¬(p &&& 127 ≠ 0) from hp7]
                have hadd_lt256 : add < 256 := by
                  dsimp [add]; rw [ite_eq_left hfm_eq]; have := hfrGN_le208; omega
                have hdiv0 : add / 256 = 0 := Nat.div_eq_of_lt hadd_lt256
                have hlrA0 : lr &&& s.col = 0 := by rw [hlr0']; simp
                dsimp [sp2t]; unfold horizStep
                rw [ite_eq_left (Or.inl hvj0), ite_eq_right (by rw [hlrA0, hv1_eq]; intro hor; rcases hor with h | ⟨_, h⟩; exact absurd h (by decide); omega)]
                by_cases hB0 : 0 < s8 s.vx
                · rw [ite_eq_left (Or.inr ⟨hlrA0, by rwa [hv1_eq]⟩)]; dsimp only
                  by_cases hng : add % 256 > vx1t.2.1.toNat
                  · rw [ite_eq_left hng]; rw [hv1_eq, hdiv0]; split <;> omega
                  · rw [ite_eq_right hng]; rw [hv1_eq, hdiv0]; split <;> omega
                · rw [ite_eq_right (by rw [hlrA0, hv1_eq]; intro hor; rcases hor with h | ⟨_, h⟩; exact absurd h (by decide); exact hB0 h)]
                  rw [hv1_eq]; exact hsp_nn
              exact hmk_out (cap := if 25 ≤ vxN then 40 else 24) (fr := if 25 ≤ vxN then 228 else frGN)
                hcapA (hadd_le_fnm _ hfrA) hAcA
                (h_rA_pos hsp_nn hsp_leN)
                (by simp only [hvj0, hlrmd, false_and, and_false, ↓reduceIte]; exact hrt0_le)
                (fun hfn => by
                  exfalso; rw [h_fnm_eq] at hfn
                  have hv_eq : vx1t.2.2.2.2 = s.facing ∧ vx1t.2.2.1 = s.md := by
                    dsimp [vx1t]; unfold vx1Step
                    simp [hvj0, hlr0', show ¬((s8 s.vx).natAbs ≥ 28) by omega, show ¬(p &&& 127 ≠ 0) from hp7]
                  rw [hv_eq.1, hv_eq.2, hfm_eq] at hfn
                  by_cases hz : sp2t.1 = 0
                  · simp [hz] at hfn
                  · have hpos_s : 0 < s8 s.vx := by
                      by_cases hp : 0 < s8 s.vx
                      · exact hp
                      · exfalso
                        have hv0 : s8 s.vx = 0 := by omega
                        have hv1_eq : vx1t.1 = s.vx := by
                          dsimp [vx1t]; unfold vx1Step
                          simp [hvj0, show ¬((s8 s.vx).natAbs ≥ 28) by omega, show ¬(p &&& 127 ≠ 0) from hp7]
                        dsimp [sp2t] at hz; unfold horizStep at hz
                        simp [Or.inl hvj0, hlrA_eq_lr hvj0, hlr0', hv1_eq, hv0] at hz
                    have hmd1 : s.md = 1 := hmd_pos hpos_s
                    rw [hmd1] at hfn
                    simp [hz, show 0 < sp2t.1 by omega] at hfn)
                hmd3'
        · have h11N : 11 ≤ vxN := by omega
          by_cases hlr3 : lr = 3
          · have hAc3 : lr &&& s.col &&& 1 ≠ 0 ∨ s8 vx1t.1 ≤ 24 := by
              left; rw [hlrA_eq_lr hvj0, hlr3]; decide
            by_cases hnf : n.fnm = true
            · refine ⟨_, hair_mem, ?_⟩
              have hcapA : maxR ≤ ((if 25 ≤ vxN then 40 else 24 : Nat) : Int) := by
                dsimp [maxR]; rw [hyi]; by_cases h25 : 25 ≤ vxN <;> simp [h25, capR]
              exact hmk_out (cap := if 25 ≤ vxN then 40 else 24) (fr := if 25 ≤ vxN then 228 else frGN)
                hcapA (hadd_le_fnm _ (by split <;> omega))
                (by rcases hAc3 with h | h; exact Or.inl h; exact Or.inr (by by_cases h25 : 25 ≤ vxN <;> simp [h25] <;> omega))
                (h_rA_pos hsp_nn hsp_leN) (by simp only [hvj0, hlrmd, false_and, and_false, ↓reduceIte]; exact hrt0_le) (fun _ => hnf) hmd3'
            · have hnfF : n.fnm = false := by cases h' : n.fnm <;> simp_all
              refine ⟨_, hlr_mem hnfF h11N, ?_⟩
              have hres := hmk_out (cap := 24) (fr := frGN) (by dsimp [maxR]; rw [hyi]; decide)
                (by have := hadd_le_fnm frGN hzi; simpa [hnfF] using this) hAc3
                (h_rA_pos hsp_nn hsp_leN) (by simp only [hvj0, hlrmd, false_and, and_false, ↓reduceIte]; exact hrt0_le) (fun _ => rfl) hmd3'
              simpa [hnfF] using hres
          · by_cases hlr2 : lr = 2
            · by_cases hnf : n.fnm = true
              · refine ⟨_, hair_mem, ?_⟩
                have hnotA2 : ¬((2 : Nat) &&& 1 ≠ 0 ∨ ((2 : Nat) = 0 ∧ s8 vx1t.1 < 0)) := by
                  intro hor; rcases hor with h1 | ⟨h2, _⟩; exact absurd h1 (by decide); cases h2
                have hdec := horizStep_decel_le vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add n.v
                  hcap_ge1 hadd_ge152 (UInt8.toNat_lt _)
                  (Or.inl (by rw [hlrA_eq_lr hvj0, hlr2]; decide))
                  (by rw [hlrA_eq_lr hvj0, hlr2]; exact hnotA2) (Or.inl hvj0) hsp1_le
                have hrCap := horizStep_r_le vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
                  (if 25 ≤ vxN then 40 else 24) 456 n.v
                  hcap_ge1 (by dsimp [maxR]; rw [hyi]; split <;> decide) hadd_le456
                  hlrA_le3 (Or.inr (by
                    rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
                    · have h1s := hvx1.2.1; rw [hv] at h1s ⊢; by_cases h25 : 25 ≤ vxN <;> simp only [h25, ↓reduceIte] <;> omega
                    · rw [hv]; by_cases h25 : 25 ≤ vxN <;> simp only [h25, ↓reduceIte, show s8 0 = 0 by decide] <;> decide))
                  (fun h0 => by simp [h0]) (UInt8.toNat_lt _) hsp1_le
                have hlt2 : sp2t.2 < 256 := hrCap.2
                have h1_cap : sp2t.1 * 256 + sp2t.2 ≤ (((if 25 ≤ vxN then 40 else 24) * 256 + 255 : Nat) : Int) :=
                  Int.le_trans hrCap.1 (Int.ofNat_le.mpr (Nat.min_le_left _ _))
                have h1_v : sp2t.1 * 256 + sp2t.2 ≤ (n.v : Int) := by
                  rcases hdec with (hle' : sp2t.1 * 256 + sp2t.2 ≤ _) | (hlt' : sp2t.1 < 0)
                  · by_cases h152 : 152 ≤ n.v <;> simp only [h152, ↓reduceIte] at hle' <;> omega
                  · omega
                have hvb : sp2t.1 * 256 + sp2t.2 ≤ ((Nat.min ((if 25 ≤ vxN then 40 else 24) * 256 + 255)
                    (n.v + 2 * (if 25 ≤ vxN then 228 else frGN)) : Nat) : Int) := by
                  have hmn : ∀ a b : Nat, ∀ z : Int, z ≤ a → z ≤ b → z ≤ ((Nat.min a b : Nat) : Int) := by
                    intro a b z ha hb; simp only [Nat.min_def]; split <;> omega
                  exact hmn _ _ _ h1_cap (by omega)
                have hsp2_d : sp2t.1 ≤ ((Nat.min ((if 25 ≤ vxN then 40 else 24) * 256 + 255)
                    (n.v + 2 * (if 25 ≤ vxN then 228 else frGN)) / 256 : Nat) : Int) := by
                  have hdm := Nat.div_add_mod (Nat.min ((if 25 ≤ vxN then 40 else 24) * 256 + 255)
                    (n.v + 2 * (if 25 ≤ vxN then 228 else frGN))) 256
                  have hml := Nat.mod_lt (Nat.min ((if 25 ≤ vxN then 40 else 24) * 256 + 255)
                    (n.v + 2 * (if 25 ≤ vxN then 228 else frGN))) (by decide : 0 < 256)
                  have hnn_b : (0 : Int) ≤ sp2t.2 := Int.natCast_nonneg _
                  omega
                exact ⟨by rw [h_x24_eq]; dsimp only; rw [hnf]; simp only [↓reduceIte]; exact x24_step_le hx_le hsp2_d,
                       hcol_v _ (by rw [hnf]; exact hvb) hlt2,
                       h_rA_pos hsp_nn hsp_leN,
                       by rw [h_rtmr_eq]; simp only [hvj0, hlrmd, false_and, and_false, ↓reduceIte]; exact hrt0_le,
                       fun _ => hnf, fun h3 => absurd h3 hmd3'⟩
              · have hnfF : n.fnm = false := by cases h' : n.fnm <;> simp_all
                refine ⟨_, hL_mem hnfF h11N, ?_⟩
                have hnotA2 : ¬((2 : Nat) &&& 1 ≠ 0 ∨ ((2 : Nat) = 0 ∧ s8 vx1t.1 < 0)) := by
                  intro hor; rcases hor with h1 | ⟨h2, _⟩; exact absurd h1 (by decide); cases h2
                have hdec := horizStep_decel_le vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add n.v
                  hcap_ge1 hadd_ge152 (UInt8.toNat_lt _)
                  (Or.inl (by rw [hlrA_eq_lr hvj0, hlr2]; decide))
                  (by rw [hlrA_eq_lr hvj0, hlr2]; exact hnotA2) (Or.inl hvj0) hsp1_le
                have hr40 := horizStep_r_le vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add 40 456 n.v
                  hcap_ge1 (by dsimp [maxR]; rw [hyi]; decide) hadd_le456
                  hlrA_le3 (Or.inr hvx1.2.1)
                  (fun h0 => by simp [h0]) (UInt8.toNat_lt _) hsp1_le
                have hlt2 : sp2t.2 < 256 := hr40.2
                have hvb : v0ROf (stepWarp s p) ≤ (if 152 ≤ n.v then n.v - 152 else 0) := by
                  rcases hdec with (hle' : sp2t.1 * 256 + sp2t.2 ≤ _) | (hlt' : sp2t.1 < 0)
                  · exact hcol_v _ hle' hlt2
                  · exact Nat.le_trans (hcol_v 0 (by omega) hlt2) (Nat.zero_le _)
                have hsp2_leD : sp2t.1 ≤ (((if 152 ≤ n.v then n.v - 152 else 0) / 256 : Nat) : Int) := by
                  have hdm := Nat.div_add_mod (if 152 ≤ n.v then n.v - 152 else 0) 256
                  have hml := Nat.mod_lt (if 152 ≤ n.v then n.v - 152 else 0) (by decide : 0 < 256)
                  have hnn_b : (0 : Int) ≤ sp2t.2 := Int.natCast_nonneg _
                  rcases hdec with (hle' : sp2t.1 * 256 + sp2t.2 ≤ _) | (hlt' : sp2t.1 < 0)
                  · omega
                  · have hnn : (0 : Int) ≤ (((if 152 ≤ n.v then n.v - 152 else 0) / 256 : Nat) : Int) := Int.natCast_nonneg _
                    omega
                exact ⟨by rw [h_x24_eq]; exact x24_step_le hx_le hsp2_leD, hvb, h_rA_pos hsp_nn hsp_leN,
                       by rw [h_rtmr_eq]; simp only [hvj0, hlrmd, false_and, and_false, ↓reduceIte]; exact hrt0_le,
                       fun _ => rfl, fun h3 => absurd h3 hmd3'⟩
            · by_cases hlr1 : lr = 1
              · exfalso
                have hpos : 0 < s8 s.vx := by omega
                have := hmd_pos hpos; exact hlrmd (by rw [hlr1, this])
              · refine ⟨_, hair_mem, ?_⟩
                have hlr0' : lr = 0 := by omega
                have hrCap := horizStep_r_le vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
                  (if 25 ≤ vxN then 40 else 24) 456 n.v
                  hcap_ge1 (by dsimp [maxR]; rw [hyi]; split <;> decide) hadd_le456
                  hlrA_le3 (Or.inr (by
                    rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
                    · have h1s := hvx1.2.1; rw [hv] at h1s ⊢; by_cases h25 : 25 ≤ vxN <;> simp only [h25, ↓reduceIte] <;> omega
                    · rw [hv]; by_cases h25 : 25 ≤ vxN <;> simp only [h25, ↓reduceIte, show s8 0 = 0 by decide] <;> decide))
                  (fun h0 => by simp [h0]) (UInt8.toNat_lt _) hsp1_le
                have hlt2 : sp2t.2 < 256 := hrCap.2
                have hsp1_pos : 0 < s8 vx1t.1 := by
                  rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
                  · rw [hv]
                    by_cases hz : s8 s.vx = 0
                    · exfalso; exact h11 (by rw [hz]; decide)
                    · omega
                  · exfalso
                    have h1 : vx1t.1 = 0 := hv
                    dsimp [vx1t] at h1; unfold vx1Step at h1
                    rw [ite_eq_left hvj0] at h1; dsimp only at h1
                    by_cases h28 : (s8 s.vx).natAbs ≥ 28
                    · rw [ite_eq_left h28] at h1; dsimp only at h1; have : s8 s.vx = 0 := by rw [h1]; decide
                      omega
                    · rw [ite_eq_right h28] at h1
                      by_cases hp7 : p &&& 0x7F ≠ 0
                      · rw [ite_eq_left hp7, ite_eq_right hlrmd, ite_eq_right (by omega : ¬((s8 s.vx).natAbs < 0x0B))] at h1
                        dsimp only at h1; have : s8 s.vx = 0 := by rw [h1]; decide
                        omega
                      · rw [ite_eq_right hp7] at h1; dsimp only at h1; have : s8 s.vx = 0 := by rw [h1]; decide
                        omega
                have hdec := horizStep_decel_le vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add n.v
                  hcap_ge1 hadd_ge152 (UInt8.toNat_lt _)
                  (Or.inr ⟨by rw [hlrA_eq_lr hvj0, hlr0'], hsp1_pos⟩)
                  (by rw [hlrA_eq_lr hvj0, hlr0']; intro hor; rcases hor with h1 | ⟨_, h2⟩; exact absurd h1 (by decide); omega) (Or.inl hvj0) hsp1_le
                have h1_cap : sp2t.1 * 256 + sp2t.2 ≤ (((if 25 ≤ vxN then 40 else 24) * 256 + 255 : Nat) : Int) :=
                  Int.le_trans hrCap.1 (Int.ofNat_le.mpr (Nat.min_le_left _ _))
                have h1_v : sp2t.1 * 256 + sp2t.2 ≤ (n.v : Int) := by
                  rcases hdec with (hle' : sp2t.1 * 256 + sp2t.2 ≤ _) | (hlt' : sp2t.1 < 0)
                  · by_cases h152 : 152 ≤ n.v <;> simp only [h152, ↓reduceIte] at hle' <;> omega
                  · omega
                have hvb : sp2t.1 * 256 + sp2t.2 ≤ ((Nat.min ((if 25 ≤ vxN then 40 else 24) * 256 + 255)
                    (n.v + (if n.fnm then 2 * (if 25 ≤ vxN then 228 else frGN) else (if 25 ≤ vxN then 228 else frGN))) : Nat) : Int) := by
                  have hmn : ∀ a b : Nat, ∀ z : Int, z ≤ a → z ≤ b → z ≤ ((Nat.min a b : Nat) : Int) := by
                    intro a b z ha hb; simp only [Nat.min_def]; split <;> omega
                  exact hmn _ _ _ h1_cap (by omega)
                have hsp2_d : sp2t.1 ≤ ((Nat.min ((if 25 ≤ vxN then 40 else 24) * 256 + 255)
                    (n.v + (if n.fnm then 2 * (if 25 ≤ vxN then 228 else frGN) else (if 25 ≤ vxN then 228 else frGN))) / 256 : Nat) : Int) := by
                  have hdm := Nat.div_add_mod (Nat.min ((if 25 ≤ vxN then 40 else 24) * 256 + 255)
                    (n.v + (if n.fnm then 2 * (if 25 ≤ vxN then 228 else frGN) else (if 25 ≤ vxN then 228 else frGN)))) 256
                  have hml := Nat.mod_lt (Nat.min ((if 25 ≤ vxN then 40 else 24) * 256 + 255)
                    (n.v + (if n.fnm then 2 * (if 25 ≤ vxN then 228 else frGN) else (if 25 ≤ vxN then 228 else frGN)))) (by decide : 0 < 256)
                  have hnn_b : (0 : Int) ≤ sp2t.2 := Int.natCast_nonneg _
                  omega
                have hfnm_keep : fnmOf (stepWarp s p) = true → n.fnm = true := by
                  intro hfn; cases hnf : n.fnm with
                  | true => rfl
                  | false =>
                    exfalso; rw [h_fnm_eq] at hfn
                    have hfm_eq : s.facing = s.md := by
                      by_cases he : s.facing = s.md; exact he
                      have := hfnm_le (decide_eq_true he); rw [hnf] at this; cases this
                    have hv_fac_md : vx1t.2.2.2.2 = s.facing ∧ vx1t.2.2.1 = s.md := by
                      dsimp [vx1t]; unfold vx1Step
                      rw [ite_eq_left hvj0]; dsimp only
                      by_cases h28 : (s8 s.vx).natAbs ≥ 28
                      · simp [h28, hlr0']
                      · rw [ite_eq_right h28]
                        by_cases hp7 : p &&& 0x7F ≠ 0
                        · rw [ite_eq_left hp7, ite_eq_right hlrmd, ite_eq_right (by omega : ¬((s8 s.vx).natAbs < 0x0B))]
                          simp [hlr0']
                        · simp [show ¬(p &&& 127 ≠ 0) from hp7, hlr0']
                    have hmd1 : s.md = 1 := hmd_pos (by omega)
                    rw [hv_fac_md.1, hv_fac_md.2, hfm_eq, hmd1] at hfn
                    have hsp2_pos : 0 < sp2t.1 := by
                      have h11s : 11 ≤ s8 vx1t.1 := by
                        rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
                        · rw [hv]; omega
                        · rw [hv] at hsp1_pos; exact absurd hsp1_pos (by decide)
                      have hdiv_le1 : add / 256 ≤ 1 := by omega
                      have hlrA0 : lr &&& s.col = 0 := by rw [hlr0']; simp
                      dsimp [sp2t]; unfold horizStep
                      rw [ite_eq_left (Or.inl hvj0), ite_eq_right (by rw [hlrA0]; intro hor; rcases hor with h | ⟨_, h⟩; exact absurd h (by decide); omega)]
                      rw [ite_eq_left (Or.inr ⟨hlrA0, hsp1_pos⟩)]; dsimp only
                      by_cases hng : add % 256 > vx1t.2.1.toNat
                      · rw [ite_eq_left hng]; split <;> omega
                      · rw [ite_eq_right hng]; split <;> omega
                    simp [hsp2_pos, show sp2t.1 ≠ 0 by omega] at hfn
                exact ⟨by rw [h_x24_eq]; exact x24_step_le hx_le hsp2_d, hcol_v _ hvb hlt2,
                       h_rA_pos hsp_nn hsp_leN,
                       by rw [h_rtmr_eq]; simp only [hvj0, hlrmd, false_and, and_false, ↓reduceIte]; exact hrt0_le,
                       hfnm_keep, fun h3 => absurd h3 hmd3'⟩
    · -- Air / jump-init (`vj.state ≠ 0`): covered by `air` (or `extraV0` when `sp2t.1 < 0`)!
      by_cases hsp_neg_air : sp2t.1 < 0
      · refine ⟨_, hextraV0_mem, ?_⟩
        have hrt2 : (stepWarp s p).rtmr ≤ 10 := by
          rw [h_rtmr_eq, ite_eq_right (by intro hc; exact hvj0 hc.1)]
          exact Nat.le_trans hrt0_le (Nat.le_trans (by dsimp [rtmr0N]; split <;> omega) hnrt)
        have hr40 := horizStep_r_le vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add 40 456 n.v
          hcap_ge1 hcapB.2 hadd_le456 hlrA_le3 (Or.inr hvx1.2.1) (fun h0 => by simp [h0]) (UInt8.toNat_lt _) hsp1_le
        have hlt_a : sp2t.2 < 256 := hr40.2
        have hsp_le_m1 : sp2t.1 ≤ -1 := by omega
        exact ⟨by rw [h_x24_eq]; exact x24_step_le0 hx_le (by omega),
               hcol_v 0 (by omega) hlt_a,
               fun hr => by rw [h_rspd_eq] at hr; dsimp [vx1t] at hr; unfold vx1Step at hr; rw [ite_eq_right hvj0] at hr; exact hr_le hr,
               hrt2, fun _ => rfl, fun h3 => absurd h3 hmd3'⟩
      · by_cases hflip0 : n.fnm = false ∧ s.md = 2 ∧ 0 < sp2t.1
        · -- `s.vx = 0, s.md = 2, s.facing = 2` (`n.fnm = false`), moving right in air (`sp2t.1 = 1`): covered by `hairFlip_mem`!
          refine ⟨_, hairFlip_mem hflip0.1, ?_⟩
          have hvx0 : s8 s.vx = 0 := by
            by_cases hz : s8 s.vx = 0
            · exact hz
            · have := hmd_pos (by omega); omega
          have hfm_eq : s.facing = s.md := by
            by_cases he : s.facing = s.md
            · exact he
            · have := hfnm_le (decide_eq_true he); rw [hflip0.1] at this; cases this
          have hzi_le : fric zi ≤ frGN := by
            by_cases hzi0 : zi = 0
            · exfalso; dsimp [zi] at hzi0; unfold xPhysIdx at hzi0; rw [ite_eq_right hvj0] at hzi0
              rw [ite_eq_right (by omega : ¬((s8 s.vx).natAbs ≥ 0x19))] at hzi0
              split at hzi0 <;> cases hzi0
            · exact hfr_not_zero hzi0 hsp_nn hsp_leN
          have hadd_le_frG : add ≤ frGN := by dsimp [add]; rw [ite_eq_left hfm_eq]; exact hzi_le
          have hv1_0 : s8 vx1t.1 = 0 ∧ vx1t.2.1.toNat ≤ 255 := by
            dsimp [vx1t]; unfold vx1Step; rw [ite_eq_right hvj0]; rw [hvx0]; exact ⟨rfl, Nat.le_of_lt_succ (UInt8.toNat_lt _)⟩
          have hcap_ge1' : 1 ≤ maxR := hcap_ge1
          have hsp2_bnd : sp2t.1 * 256 + sp2t.2 ≤ (Nat.min 463 (n.v + frGN) : Int) ∧ sp2t.2 < 256 := by
            have hle_sum : s8 vx1t.1 * 256 + vx1t.2.1.toNat ≤ (n.v : Int) := hsp1_le
            have hle_255 : s8 vx1t.1 * 256 + vx1t.2.1.toNat ≤ 255 := by omega
            have hdm := Nat.div_add_mod (vx1t.2.1.toNat + add) 256
            have hmod := Nat.mod_lt (vx1t.2.1.toNat + add) (by decide : 0 < 256)
            have hdm_a := Nat.div_add_mod add 256
            have hmd2' := Nat.mod_lt (vx1t.2.1.toNat + 256 - add % 256) (by decide : 0 < 256)
            have hmin_of : ∀ z : Int, z ≤ 463 → z ≤ (n.v : Int) + frGN → z ≤ ((Nat.min 463 (n.v + frGN) : Nat) : Int) := by
              intro z h1 h2; by_cases hm : 463 ≤ n.v + frGN <;> simp only [Nat.min_def, hm, ↓reduceIte] <;> omega
            dsimp [sp2t]; unfold horizStep
            by_cases hrun : vj.state = 0 ∨ lr ≠ 0
            · rw [ite_eq_left hrun]
              by_cases hA : (lr &&& s.col) &&& 1 ≠ 0 ∨ (lr &&& s.col = 0 ∧ s8 vx1t.1 < 0)
              · rw [ite_eq_left hA]; dsimp only
                by_cases hsp : maxR ≤ s8 vx1t.1 + ((vx1t.2.1.toNat + add) / 256 : Nat)
                · rw [ite_eq_left hsp]; exact ⟨hmin_of _ (by omega) (by omega), hmod⟩
                · rw [ite_eq_right hsp]; exact ⟨hmin_of _ (by omega) (by omega), hmod⟩
              · rw [ite_eq_right hA]
                by_cases hB : (lr &&& s.col) &&& 2 ≠ 0 ∨ (lr &&& s.col = 0 ∧ 0 < s8 vx1t.1)
                · rw [ite_eq_left hB]; dsimp only
                  by_cases hng : add % 256 > vx1t.2.1.toNat
                  · rw [ite_eq_left hng]; split <;> exact ⟨hmin_of _ (by omega) (by omega), hmd2'⟩
                  · rw [ite_eq_right hng]; split <;> exact ⟨hmin_of _ (by omega) (by omega), hmd2'⟩
                · rw [ite_eq_right hB]; exact ⟨hmin_of _ (by omega) (by omega), UInt8.toNat_lt _⟩
            · rw [ite_eq_right hrun]; exact ⟨hmin_of _ (by omega) (by omega), UInt8.toNat_lt _⟩
          have hsp_le_div : sp2t.1 ≤ (Nat.min 463 (n.v + frGN) / 256 : Nat) := by have := hsp2_bnd.1; have := hsp2_bnd.2; omega
          exact ⟨by rw [h_x24_eq]; exact x24_step_le hx_le hsp_le_div, hcol_v _ hsp2_bnd.1 hsp2_bnd.2,
                 fun hr => by rw [h_rspd_eq] at hr; dsimp [vx1t] at hr; unfold vx1Step at hr; rw [ite_eq_right hvj0] at hr; exact hr_le hr,
                 by rw [h_rtmr_eq, ite_eq_right (by intro hc; exact hvj0 hc.1)]; exact hrt0_le,
                 fun _ => rfl, fun h3 => absurd h3 hmd3'⟩
        · refine ⟨_, hair_mem, ?_⟩
          have hAcA : lr &&& s.col &&& 1 ≠ 0 ∨ s8 vx1t.1 ≤ ((if 25 ≤ vxN then 40 else 24 : Nat) : Int) := by
            right; rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
            · rw [hv]; by_cases h25 : 25 ≤ vxN <;> simp [h25] <;> omega
            · rw [hv]; by_cases h25 : 25 ≤ vxN <;> simp [h25, show s8 0 = 0 by decide]
          have hcapA : maxR ≤ ((if 25 ≤ vxN then 40 else 24 : Nat) : Int) := by
            have h := hcap_air_le hvj0 hsp_nn hsp_leN
            by_cases h25 : 25 ≤ vxN <;> simp only [h25, ↓reduceIte] at h ⊢ <;> omega
          exact hmk_out hcapA (hadd_le_fnm _ (hfr_air_le hvj0 hsp_nn hsp_leN)) hAcA
            (h_rA_pos hsp_nn hsp_leN) (by simp only [hvj0, false_and, ↓reduceIte]; exact hrt0_le)
            (fun hfn => by
              cases hnf : n.fnm with
              | true => rfl
              | false =>
                rw [h_fnm_eq] at hfn
                have hveq : vx1t.2.2.2.2 = s.facing ∧ vx1t.2.2.1 = s.md := by
                  dsimp [vx1t]; unfold vx1Step; simp [hvj0]
                rw [hveq.1, hveq.2] at hfn
                by_cases hz : sp2t.1 = 0
                · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte] at hfn
                  have := hfnm_le hfn; rw [hnf] at this; cases this
                · have hpos : 0 < sp2t.1 := by omega
                  simp only [hz, hpos, ne_eq, not_false_eq_true, ↓reduceIte] at hfn
                  by_cases hm1 : s.md = 1
                  · rw [← hm1] at hfn
                    have := hfnm_le hfn; rw [hnf] at this; cases this
                  · by_cases hm2 : s.md = 2
                    · exact absurd ⟨hnf, hm2, hpos⟩ hflip0
                    · have hne_fm : s.facing ≠ s.md := by
                        intro heq
                        have hmd0 : s.md = 0 := by
                          have : s.md = 0 ∨ s.md = 1 ∨ s.md = 2 ∨ s.md = 3 := by
                            -- Note: `s.md = 0` is the only case left (since `s.md ≠ 1, 2, 3`)!
                            omega
                          omega
                        rw [hmd0] at heq; exact hfac_nz heq
                      have := hfnm_le (decide_eq_true hne_fm); rw [hnf] at this; cases this)
            hmd3'

/-- **Headline Prefix Theorem (`t = 0..32`, ZERO `W6`, all 256 controller bytes):**
Every `stepWarp` trajectory from `entry7246` satisfies `x24 ≤ 16208` at `t = 32`. -/
theorem entry7246_x24_32_le_16208 (ps : Nat → Nat) :
    (runWarp7246 ps 32).x24 ≤ 16208 := by
  have hmem : ∀ k, k ≤ 32 →
      (∃ n ∈ soundXFrontier k, XLe (runWarp7246 ps k) n) ∨
      runMonoRSimple (32 - k) (runWarp7246 ps k).x24 (v0ROf (runWarp7246 ps k)) ≤ 16208 := by
    intro k hk
    induction k with
    | zero =>
      left
      refine ⟨{ v := 0, rspd := false, rtmr := 0, fnm := true, m3 := false, x := warpEntryX24 },
              List.mem_cons_self ..,
              ⟨Nat.le_refl _, by simp [runWarp7246, entry7246, v0ROf, s8], (fun h => by cases h), Nat.le_refl _, (fun _ => rfl), (fun h => by cases h)⟩⟩
    | succ k' ih =>
      rcases ih (by omega) with ⟨n, hn, hle⟩ | hpruned
      · have hnoR : decide (16 ≤ k') = false →
            (stepWarp (runWarp7246 ps k') (ps k')).rspd = true →
            (runWarp7246 ps k').rspd = true := by
          intro hf hr
          have hk15 : k' ≤ 15 := by
            by_cases h16 : 16 ≤ k'
            · simp [h16] at hf
            · omega
          exact stepWarp_rspd_le_of_abs_lt_28 _ _ (runWarp7246_abs_lt_28_of_le_15 ps k' hk15) hr
        obtain ⟨m, hm, hlem⟩ := stepWarp_xle_xNodeStep (runWarp7246 ps k') (ps k') n (decide (16 ≤ k'))
          (runWarp7246_warpInv72 ps k') hle (soundXFrontier_rtmr_le k' n hn) hnoR
        by_cases hkeep : runMonoRSimple (32 - (k' + 1)) m.x m.v ≤ 16208
        · right
          have hm1 := runMonoRSimple_mono (32 - (k' + 1)) hlem.1 hlem.2.1
          exact Nat.le_trans hm1 hkeep
        · left
          have hraw := foldl_soundX_mem k' n m (soundXFrontier k') [] hn hm (by omega)
          obtain ⟨m', hm', hkeq, hxle⟩ := mem_dedupMaxX hraw
          have hrt_n := soundXFrontier_rtmr_le k' n hn
          have hrt_m := xNodeStep_rtmr_le hrt_n hm
          have hrt_m' := soundXFrontier_rtmr_le (k' + 1) m' hm'
          obtain ⟨hveq, hreq, hrteq, hfeq, hm3eq⟩ := xNodeKey_eq_fields hrt_m' hrt_m hkeq
          exact ⟨m', hm', ⟨Nat.le_trans hlem.1 hxle,
                           by rw [hveq]; exact hlem.2.1,
                           by rw [hreq]; exact hlem.2.2.1,
                           by rw [hrteq]; exact hlem.2.2.2.1,
                           by rw [hfeq]; exact hlem.2.2.2.2.1,
                           by rw [hm3eq]; exact hlem.2.2.2.2.2⟩⟩
      · right
        have hs := stepWarp_x24_le_of_v (runWarp7246 ps k') (ps k') (runWarp7246_warpInv ps k')
        have hrem : 32 - k' = (32 - (k' + 1)) + 1 := by omega
        rw [hrem, runMonoRSimple] at hpruned
        have hm := runMonoRSimple_mono (32 - (k' + 1)) hs.2 hs.1
        exact Nat.le_trans hm hpruned
  rcases hmem 32 (Nat.le_refl _) with ⟨n, hn, _⟩ | hle
  · rw [soundXFrontier_empty_at_32] at hn; cases hn
  · simpa [runMonoRSimple] using hle

/-- **ALL-456 `tCross`-coupled checker** (uses `456` on both air AND ground, plus `base` covering
`vx1Step` `xabs < 11` skid-reset: `base = 10` unconditional on ground, `base = 0` when airborne). -/
def maxXFrom32_base (base tC vC_hi : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, x, _ => x
    | k + 1, x, v =>
      let capBack := if k = 0 then vC_hi * 256 + 255 else (Nat.max base vC_hi * 256 + 255) + (k - 1) * 456
      let v1 := Nat.min wVMaxR (Nat.min (v + 456) capBack)
      go k (x + 16 * (v1 / 256)) v1
  go (tC - 32) 16208 wVMaxR

def maxXFrom32_456 (tC vC_hi : Nat) : Nat := maxXFrom32_base 10 tC vC_hi

def minRetFromShaft456 (vC_hi drop addDrop addGround : Nat) : Nat :=
  let rec go (j : Nat) (xl vl : Int) : Nat :=
    if 120 ≤ j then 120
    else
      let j1 := j + 1
      let vl' :=
        if j1 ≤ drop then
          if 25 * 256 ≤ vl then vl - 456
          else max (-24 * 256) (vl - addDrop)
        else max (-40 * 256) (vl - addGround)
      let xl' := xl + 16 * (vl' / 256)
      if xl' ≤ (warpPipeX24Max : Int) ∧ drop ≤ j1 then j1
      else go j1 xl' vl'
  termination_by 120 - j
  go 0 warpShaftX24 (vC_hi * 256)

def tCrossCoupledBaseOk (base drop addDrop addGround target : Nat) : Bool :=
  (List.range target).all fun tC =>
    if tC < 32 then true
    else
      (List.range 41).all fun vC_hi =>
        if maxXFrom32_base base tC vC_hi < warpShaftX24 then true
        else decide (target ≤ tC + minRetFromShaft456 vC_hi drop addDrop addGround)

def tCrossCoupled456Ok (drop addDrop addGround target : Nat) : Bool :=
  tCrossCoupledBaseOk 10 drop addDrop addGround target

/-- Unconditional `ALL-456` `tCross`-coupled certificate (`base = 10` incl. skid-reset, `drop = 22/23`): **`469 ≤ n`**! -/
theorem warp_tCross_drop22_all456_ge_469 :
    tCrossCoupled456Ok 22 456 456 469 = true := by
  native_decide

theorem warp_tCross_drop23_all456_ge_469 :
    tCrossCoupled456Ok 23 456 456 469 = true := by
  native_decide

/-- Unconditional `ALL-456` `tCross`-coupled certificate (`base = 10`, `drop = 24`, `vfd = 0x90`): **`470 ≤ n`**! -/
theorem warp_tCross_drop24_all456_ge_470 :
    tCrossCoupled456Ok 24 456 456 470 = true := by
  native_decide

/-- `ALL-456`, `base = 10`, `drop = 24`, air adder `304`, ground `456`: **`472 ≤ n`**! -/
theorem warp_tCross_drop24_air304_gnd456_ge_472 :
    tCrossCoupled456Ok 24 304 456 472 = true := by
  native_decide

/-- `ALL-456`, `base = 10`, `drop = 23`, no `L+R` (`228/304`): **`473 ≤ n`**! -/
theorem warp_tCross_drop23_noLR_ge_473 :
    tCrossCoupled456Ok 23 304 228 473 = true := by
  native_decide

/-- Airborne crossing (`base = 0`, no `vx1Step` skid-reset on `r02`), `ALL-456`, `drop = 23`: **`473 ≤ n`**! -/
theorem warp_tCross_air_drop23_all456_ge_473 :
    tCrossCoupledBaseOk 0 23 456 456 473 = true := by
  native_decide

/-- Airborne crossing (`base = 0`), `ALL-456`, `drop = 24` (`vfd = 0x90`): **`474 ≤ n`**! -/
theorem warp_tCross_air_drop24_all456_ge_474 :
    tCrossCoupledBaseOk 0 24 456 456 474 = true := by
  native_decide

/-- Airborne crossing (`base = 0`), `air-304 / gnd-456`, `drop = 24`: **`477 ≤ n`**! -/
theorem warp_tCross_air_drop24_air304_gnd456_ge_477 :
    tCrossCoupledBaseOk 0 24 304 456 477 = true := by
  native_decide

/-- Airborne crossing (`base = 0`), no `L+R` (`228/304`), `drop = 23`: **`478 ≤ n`**! -/
theorem warp_tCross_air_drop23_noLR_ge_478 :
    tCrossCoupledBaseOk 0 23 304 228 478 = true := by
  native_decide

theorem wDrop36_dry3_ge_22 :
    ([0x60, 0x70, 0x90] : List Nat).all (fun vfd =>
      (List.range 22).all (fun k =>
        let s := vstepIter k { y := 36, yhi := 1, spd := 4, mf := 0xFF, dum := 0xFF,
                               force := UInt8.ofNat vfd, forceDown := UInt8.ofNat vfd,
                               state := 2, xabs := 40, ab := 0, abPrev := 0,
                               orig := 0, diff := 1, swim := false, whirl := false }
        decide (s.yhi = 1 ∧ s.y.toNat < 128))) = true := by
  decide

/-! #### Algebraic Soundness of `tCrossCoupledBaseOk` -/

private theorem maxXFrom32_go_mono : ∀ (rem x1 x2 v1 v2 base vC_hi : Nat),
    x1 ≤ x2 → v1 ≤ v2 →
    maxXFrom32_base.go base vC_hi rem x1 v1 ≤ maxXFrom32_base.go base vC_hi rem x2 v2
  | 0, _, _, _, _, _, _, hx, _ => hx
  | k + 1, x1, x2, v1, v2, base, vC_hi, hx, hv => by
    unfold maxXFrom32_base.go
    let cb := if k = 0 then vC_hi * 256 + 255 else (Nat.max base vC_hi * 256 + 255) + (k - 1) * 456
    have hv' : Nat.min wVMaxR (Nat.min (v1 + 456) cb) ≤ Nat.min wVMaxR (Nat.min (v2 + 456) cb) := by
      apply Nat.le_min.mpr
      exact ⟨Nat.min_le_left _ _, Nat.le_min.mpr
        ⟨Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_left _ _) (by omega)),
         Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)⟩⟩
    have hdiv : Nat.min wVMaxR (Nat.min (v1 + 456) cb) / 256 ≤ Nat.min wVMaxR (Nat.min (v2 + 456) cb) / 256 :=
      Nat.div_le_div_right hv'
    exact maxXFrom32_go_mono k _ _ _ _ base vC_hi (by have hdiv' := hdiv; dsimp [cb] at hdiv'; omega) hv'

private theorem maxXFrom32_base_bound (x : Nat → Nat) (v : Nat → Nat) (base tC vC_hi : Nat)
    (htC : 32 ≤ tC)
    (hx32 : x 32 ≤ 16208)
    (hvCap : ∀ k, 32 ≤ k → k ≤ tC → v k ≤ wVMaxR)
    (hvStep : ∀ k, 32 ≤ k → k < tC → v (k + 1) ≤ v k + 456)
    (hvBack : ∀ k, 32 ≤ k → k ≤ tC →
      v k ≤ if k = tC then vC_hi * 256 + 255
            else (Nat.max base vC_hi * 256 + 255) + (tC - k - 1) * 456)
    (hxStep : ∀ k, 32 ≤ k → k < tC → x (k + 1) ≤ x k + 16 * (v (k + 1) / 256)) :
    x tC ≤ maxXFrom32_base base tC vC_hi := by
  have hgo : ∀ (rem i : Nat), i + rem = tC → 32 ≤ i →
      x tC ≤ maxXFrom32_base.go base vC_hi rem (x i) (v i) := by
    intro rem
    induction rem with
    | zero => intro i h _; have hi : i = tC := Nat.add_zero i ▸ h; rw [hi]; simp [maxXFrom32_base.go]
    | succ k ih =>
      intro i h hi
      have hcap1 := hvCap (i + 1) (by omega) (by omega)
      have hinc1 := hvStep i hi (by omega)
      have hbk1 := hvBack (i + 1) (by omega) (by omega)
      let cb := if k = 0 then vC_hi * 256 + 255 else (Nat.max base vC_hi * 256 + 255) + (k - 1) * 456
      have hv1_le : v (i + 1) ≤ Nat.min wVMaxR (Nat.min (v i + 456) cb) := by
        apply Nat.le_min.mpr; refine ⟨hcap1, Nat.le_min.mpr ⟨hinc1, ?_⟩⟩
        by_cases hk0 : k = 0
        · have ht : i + 1 = tC := by omega
          rw [ite_eq_left ht] at hbk1; dsimp [cb]; rw [ite_eq_left hk0]; exact hbk1
        · have ht : i + 1 ≠ tC := by omega
          have hrem_eq : tC - (i + 1) - 1 = k - 1 := by omega
          rw [ite_eq_right ht, hrem_eq] at hbk1; dsimp [cb]; rw [ite_eq_right hk0]; exact hbk1
      have hx1_le : x (i + 1) ≤ x i + 16 * (Nat.min wVMaxR (Nat.min (v i + 456) cb) / 256) := by
        have := hxStep i hi (by omega); omega
      unfold maxXFrom32_base.go
      exact Nat.le_trans (ih (i + 1) (by omega) (by omega))
        (maxXFrom32_go_mono k _ _ _ _ base vC_hi hx1_le hv1_le)
  have h0 := hgo (tC - 32) 32 (by omega) (Nat.le_refl 32)
  unfold maxXFrom32_base
  exact Nat.le_trans h0 (maxXFrom32_go_mono (tC - 32) (x 32) 16208 (v 32) wVMaxR base vC_hi hx32 (hvCap 32 (Nat.le_refl 32) htC))

private theorem minRetFromShaft456_sound (xl vl : Nat → Int) (vC_hi drop addDrop addGround ret : Nat)
    (hret_pos : 0 < ret) (hret : ret < 120) (hdrop : drop ≤ ret)
    (hadd_ok : 456 ≤ addDrop ∨ ∀ j, j < ret → vl j < 25 * 256)
    (hxl0 : (warpShaftX24 : Int) ≤ xl 0)
    (hvl0 : (vC_hi * 256 : Int) ≤ vl 0)
    (hstep : ∀ j, j < ret →
      let j1 := j + 1
      let vlim :=
        if j1 ≤ drop then
          if 25 * 256 ≤ vl j then vl j - 456
          else max (-24 * 256) (vl j - addDrop)
        else max (-40 * 256) (vl j - addGround)
      vlim ≤ vl j1 ∧ xl j + 16 * (vl j1 / 256) ≤ xl j1)
    (hgoal : xl ret ≤ (warpPipeX24Max : Int)) :
    minRetFromShaft456 vC_hi drop addDrop addGround ≤ ret := by
  have hlim_mono : ∀ (j : Nat) (va vb : Int), j < ret → va ≤ vb → vb ≤ vl j →
      (if j + 1 ≤ drop then
        (if 25 * 256 ≤ va then va - 456 else max (-24 * 256) (va - addDrop))
       else max (-40 * 256) (va - addGround)) ≤
      (if j + 1 ≤ drop then
        (if 25 * 256 ≤ vb then vb - 456 else max (-24 * 256) (vb - addDrop))
       else max (-40 * 256) (vb - addGround)) := by
    intro j va vb hj hle hvb
    by_cases hd : j + 1 ≤ drop
    · rw [ite_eq_left hd, ite_eq_left hd]
      by_cases h1 : 25 * 256 ≤ va
      · rw [ite_eq_left h1, ite_eq_left (by omega : 25 * 256 ≤ vb)]; omega
      · rw [ite_eq_right h1]
        by_cases h2 : 25 * 256 ≤ vb
        · rcases hadd_ok with h456 | hlt25
          · rw [ite_eq_left h2]
            show (if -24 * 256 ≤ va - addDrop then va - addDrop else -24 * 256) ≤ vb - 456
            split <;> omega
          · exfalso; have := hlt25 j hj; omega
        · rw [ite_eq_right h2]
          show (if -24 * 256 ≤ va - addDrop then va - addDrop else -24 * 256) ≤
               (if -24 * 256 ≤ vb - addDrop then vb - addDrop else -24 * 256)
          split <;> split <;> omega
    · rw [ite_eq_right hd, ite_eq_right hd]
      show (if -40 * 256 ≤ va - addGround then va - addGround else -40 * 256) ≤
           (if -40 * 256 ≤ vb - addGround then vb - addGround else -40 * 256)
      split <;> split <;> omega
  have hgo : ∀ (fuel j : Nat) (xa va : Int),
      ret - j ≤ fuel → j < ret → xa ≤ xl j → va ≤ vl j →
      minRetFromShaft456.go drop addDrop addGround j xa va ≤ ret := by
    intro fuel
    induction fuel with
    | zero => intro j _ _ hf hj; omega
    | succ f ih =>
      intro j xa va hf hj hxa hva
      unfold minRetFromShaft456.go
      rw [ite_eq_right (by omega : ¬(120 ≤ j))]
      have ⟨hv1, hx1⟩ := hstep j hj
      have hvm := hlim_mono j va (vl j) hj hva (Int.le_refl _)
      have hva' := Int.le_trans hvm hv1
      have hdiv := Int.ediv_le_ediv (by decide : (0 : Int) < 256) hva'
      have hxa' : xa + 16 * ((if j + 1 ≤ drop then (if 25 * 256 ≤ va then va - 456 else max (-24 * 256) (va - addDrop)) else max (-40 * 256) (va - addGround)) / 256) ≤ xl (j + 1) := by omega
      by_cases hdone : (xa + 16 * ((if j + 1 ≤ drop then (if 25 * 256 ≤ va then va - 456 else max (-24 * 256) (va - addDrop)) else max (-40 * 256) (va - addGround)) / 256) ≤ (warpPipeX24Max : Int) ∧ drop ≤ j + 1)
      · rw [ite_eq_left hdone]; omega
      · rw [ite_eq_right hdone]
        by_cases hj1 : j + 1 < ret
        · exact ih (j + 1) _ _ (by omega) hj1 hxa' hva'
        · exfalso
          have hjeq : j + 1 = ret := by omega
          rw [hjeq] at hxa' hdone
          exact hdone ⟨Int.le_trans hxa' hgoal, by omega⟩
  unfold minRetFromShaft456
  exact hgo 120 0 warpShaftX24 (vC_hi * 256) (by omega) hret_pos hxl0 hvl0

#print axioms safeFrontier_empty_at_33
#print axioms warpChamber_from_7642_ge_80
#print axioms soundXFrontier_empty_at_32
#print axioms entry7246_x24_32_le_16208
#print axioms warp_tCross_drop22_all456_ge_469
#print axioms warp_tCross_drop23_all456_ge_469
#print axioms warp_tCross_drop24_all456_ge_470
#print axioms warp_tCross_drop24_air304_gnd456_ge_472
#print axioms warp_tCross_drop23_noLR_ge_473
#print axioms warp_tCross_air_drop23_all456_ge_473
#print axioms warp_tCross_air_drop24_all456_ge_474
#print axioms warp_tCross_air_drop24_air304_gnd456_ge_477
#print axioms warp_tCross_air_drop23_noLR_ge_478
#print axioms wDrop36_dry3_ge_22

end NesMario.Endgame.Room42Bridge
