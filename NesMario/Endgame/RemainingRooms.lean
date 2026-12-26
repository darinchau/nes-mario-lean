import NesMario.Rom
import NesMario.Bounds.Handoff
import NesMario.Endgame.EndLevelCoupling
import NesMario.Endgame.FrameRuleRooms
import NesMario.Endgame.Vertical
import NesMario.Endgame.Room42Warp

/-!
# `NesMario.Endgame.RemainingRooms` — World 8-2 Two-Branch Split, World 1-2 Warp Excursion,
# World 1-1 Pipe Handoffs & Coin-vs-Direct Proof, and Flagpole Castle Walks

Tightens the remaining HappyLee 4:54.032 route segments beyond `FrameRuleRooms.lean` (`15,054`):

1. **World 8-2 (`$32`, `AreaData $AB05`) — Exact Two-Branch Split (`T0` vs Bullet Bill Glitch)**:
   - Flagpole at `x = 3456` (`F - 7 = 3449`), castle at `x = 3520` (door `3554`, `D = 105 px`).
   - **Branch A (no Bullet Bill glitch)**: `play ≥ 1380` (`FrameRuleRooms.leg82_ge_1380`), A2 refund
     `play + T2 ≥ 1724`, plus `AutoControlPlayer` castle walk (`cap $18 = 24`) `T0 ≥ 77`
     → `play + T0 ≥ 1457`, **`play + T0 + T2 ≥ 1801`**.
   - **Branch B (Bullet Bill glitch from rightmost cannon `x = 3056`)**:
     `BulletBillHandler` (`$ba45..$ba5b`) locks direction rightward iff `enemy_x < player_x` and
     kills any Bullet Bill spawned with `|enemy_x - player_x| < $28` (`40 px`). Thus a rightward
     Bullet Bill from `x = 3056` requires Mario to reach `px ≥ 3096` (`D = 3056`, `vPot ≥ 1238`)
     *before* the Bullet Bill travels `3056 → 3425` (`369 px`) at `BulletBillXSpdData[0] = $18`
     (`1.5 px/frame`, `≥ 246` frames): `play ≥ 1484`, `T0 ≥ 1` → `play + T0 ≥ 1485`,
     **`play + T0 + T2 ≥ 1825`** (vs HappyLee `1496 + 1 + 339 = 1836`, gap `11`!).
   - Unified `min(Branch A, Branch B)`: **`play + T0 ≥ 1457`, `play + T0 + T2 ≥ 1801`**!

2. **World 1-2 (`$29` Intro + `$C0` Underground + Warp Zone)**:
   - Intro room `$29` (`AreaData $A832`): `PlayerEntrance` (`$b078`) runs `AutoControlPlayer(A=#$01)`
     at `MaxRightXSpdData[3] = $0c` (`12`) from `x = 40` to `160` (`≥ 164` frames even at adder `456`),
     followed by `AreaChangeTimerData[0] = $a0 = 160` frames → **`≥ 324` frames** (TAS exact `334`).
   - Intro→underground handoff: `Handoff.handoffFrames = 26` + deterministic `PlayerEntrance` drop
     (`y = 32 → 48`, `17` frames) = **`43` frames**.
   - Underground `$C0` (`AreaData $AC35`, TAS `1280`, old `vPot 1133`, gap `147`):
     - Entry drop (`y = 48, vy = 2, mf = 88, dum = 40, vfd = 0x28`): stays `y < 176` for **`33` frames**
       (`cap 24, adder 304`).
     - `WarpZoneNumbers` (`$87f2`) requires `WarpZoneControl = 4` (`scrL = 2816`) for World 4-1,
       forcing **`px ≥ 2928`** before returning left to the `4-1` pipe (`2852 ≤ px ≤ 2860`,
       `x24 ≤ 732,415`).
     - **Tier 1A unconditional (`0` clip assumptions)**: `1187 (braked outbound) + 38 (return) =`
       **`1,225` frames** (`+92` over `1,133`, gap `55`!).
     - **Tier 1B (`col 168` clip path)**: `1075 (pre) + 15 (clip) + 123 (post) + 44 (ret) =`
       **`1,257` frames** (`+124` over `1,133`, gap `23`!).

3. **World 1-1 (`$25` + `$C2` Coin Room vs Direct)**:
   - Exact internal pipe handoffs:
     - `1-1(1) → $C2`: `48` (`ChangeAreaTimer`) + `26` (`handoffFrames`) + `17` (`y=32→48`) = **`91`**.
     - `$C2 → 1-1(2)`: **`160`** (`AreaChangeTimerData[0] = $a0`, since `ScreenLeft_PageLoc = 0` at `$dde4`)
       + `26` (`handoffFrames`) + `96` (`riseFrames`) = **`282`** (total **`373`** vs old `96`, **`+277`**!).
   - Coin room `$C2`: `y = 48 → 128` (`≥ 22` air steps) lifts `83 →` **`84` frames** (`D = 168`).
   - Coin-room `play + pipes + A2` bound = **`1,422`** (vs TAS `1,463`, gap `41`).
   - **Direct 1-1 (no coin room)**: `D = 3161 - 40 = 3121 px` → `vPot ≥ 1,264` play frames → with A2
     (`L = 401`): **`1,613` frames** — **at least `150` frames (`> 7` frame rules) SLOWER than
     HappyLee's `1,463`-frame coin-room route!**

4. **Flagpole Castle-Walk Bounds (`T0`, `PlayerEndLevel` `$b2ca` + `AutoControlPlayer`)**:
   - `1-1, 4-1, 8-1, 8-2 (A)`: `D = (castle + 34) - (F - 7) = 105 px` at `cap $18 = 24, adder ≤ 456`
     → **`≥ 77` frames** (TAS `126` on `1-1, 4-1, 8-1`).
   - `8-3`: `D = 3554 - 3417 = 137 px` at `cap $18 = 24, adder ≤ 456` → **`≥ 98` frames**
     (even ignoring the `61`-frame `FlagpoleSlide`, TAS `61 + 112 = 173`).

## Assumption Ledger (`RR1..RR5`)
- **RR1 (ROM constants)**: Certified directly from `NesMario.smbPrg` in `remainingRomCert`.
- **RR2 (Dry-land physics + `PlayerEntrance` + `AutoControlPlayer`)**: Uses `X_Physics` (`vPot`),
  `Vertical.stepAir`, `MaxRightXSpdData` (`$b443`), and `AreaChangeTimerData` (`$de03`).
- **RR3 (1-1 coin exit & 1-2 `WarpZone` scroll gate)**: `1-1` coin side-pipe runs on page 0
  (`AreaChangeTimerData[0] = 160`); `1-2` World 4-1 pipe requires `ScrollLock` at `scrL = 2816`
  (`px ≥ 2928` under `ScrollHandler`). Tier 1B `1,257` additionally assumes the `col 168` wall clip
  (`px = 2676 → 2691`, `pfs = 128`).
- **RR4 (8-2 Branch B cannon model)**: Prices skipping `T0` via a rightward `BulletBill_CannonVar`
  (`$33`) from the rightmost cannon (`x = 3056`), moving at `$18 = 1.5 px/fr` to hitbox `3425`.
  Does not formally exclude a hypothetical non-cannon enemy bounce (`0x0e` at `x = 3248`).
- **RR5 (1-1, 4-1, 8-1, 8-3 no flagpole `col = fe` skip)**: `1-1, 4-1, 8-1` contain zero Bullet Bill
  cannons; `8-3`'s rightmost cannon is at `x = 1376` (`2,048 px` left of pole `3424`, requiring
  `> 1,365` frames of Bullet Bill flight alone), so `T0` walks to the castle door (`HeadlineV2`
  also exposes `16,674` without `RR4/RR5`).
-/

set_option maxRecDepth 200000

namespace NesMario.Endgame.RemainingRooms

open NesMario
open NesMario.Bounds
open NesMario.Endgame.Vertical
open NesMario.Endgame.Room42Warp
open NesMario.Endgame.EndLevelCoupling
open NesMario.Endgame.FrameRuleRooms

/-! ## 1. Direct ROM Certificates from `NesMario.smbPrg` (`RR1`) -/

private def prgSlice (addr len : Nat) : List UInt8 :=
  (smbPrg.extract (addr - 0x8000) (addr - 0x8000 + len)).data.toList

private theorem remainingRomCert :
    (prgSlice 0xDE03 2 == [0xA0, 0x34]) &&
    (prgSlice 0x87F2 12 == [4, 3, 2, 0, 36, 5, 36, 0, 8, 7, 6, 0]) &&
    (prgSlice 0xBA31 2 == [0x18, 0xE8]) &&
    (prgSlice 0xBA55 8 == [0xA5, 0x00, 0x69, 0x28, 0xC9, 0x50, 0x90, 0x28]) &&
    (prgSlice 0xB443 4 == [0x28, 0x18, 0x10, 0x0C]) &&
    (prgSlice 0xB072 6 == [0xA4, 0xCE, 0xC0, 0x30, 0x90, 0x6E]) &&
    (prgSlice 0xDDE2 8 == [0xA0, 0x00, 0xAD, 0x1A, 0x07, 0xF0, 0x01, 0xC8]) &&
    (prgSlice 0xA832 9 == [0x38, 0x11, 0x0F, 0x26, 0xAD, 0x40, 0x3D, 0xC7, 0xFD]) &&
    (prgSlice (0xAC35 + 150) 2 == [0x28, 0x7A]) &&
    (prgSlice (0xAB05 + 100) 4 == [0xF8, 0x11, 0xFA, 0x10]) &&
    (prgSlice (0xAB05 + 116) 4 == [0x8D, 0xC1, 0xCF, 0x26]) &&
    (prgSlice (0xA68E + 96) 4 == [0x6D, 0xC1, 0xAF, 0x26]) &&
    (prgSlice (0xA537 + 78) 4 == [0x1D, 0xC1, 0x5F, 0x26]) &&
    (prgSlice (0xA9FF + 142) 4 == [0x8D, 0xC1, 0xCF, 0x26]) &&
    (prgSlice (0xA4CE + 98) 2 == [0x6D, 0xC1]) &&
    (prgSlice (0xA4CE + 102) 2 == [0xEF, 0x20]) = true := by
  native_decide

theorem areaChangeTimerData_rom : prgSlice 0xDE03 2 = [0xA0, 0x34] := by
  have h := remainingRomCert; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

theorem warpZoneNumbers_rom : prgSlice 0x87F2 12 = [4, 3, 2, 0, 36, 5, 36, 0, 8, 7, 6, 0] := by
  have h := remainingRomCert; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem bulletBillXSpd_rom : prgSlice 0xBA31 2 = [0x18, 0xE8] := by
  have h := remainingRomCert; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem bulletBillMinDist_rom :
    prgSlice 0xBA55 8 = [0xA5, 0x00, 0x69, 0x28, 0xC9, 0x50, 0x90, 0x28] := by
  have h := remainingRomCert; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem maxRightXSpdData_rom : prgSlice 0xB443 4 = [0x28, 0x18, 0x10, 0x0C] := by
  have h := remainingRomCert; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.2

theorem playerEntranceDrop_rom : prgSlice 0xB072 6 = [0xA4, 0xCE, 0xC0, 0x30, 0x90, 0x6E] := by
  have h := remainingRomCert; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.2

theorem intro29Stream_rom :
    prgSlice 0xA832 9 = [0x38, 0x11, 0x0F, 0x26, 0xAD, 0x40, 0x3D, 0xC7, 0xFD] := by
  have h := remainingRomCert; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.2

theorem w82_cannons_and_pole_rom :
    prgSlice (0xAB05 + 100) 4 = [0xF8, 0x11, 0xFA, 0x10] ∧
    prgSlice (0xAB05 + 116) 4 = [0x8D, 0xC1, 0xCF, 0x26] := by
  have h := remainingRomCert; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.2, h.1.1.1.1.1.2⟩

/-! ## 2. Generic Physics Envelopes (`rampCap`, `vPotAir`, `entrDrop17`) -/

/-- Cold-start velocity envelope with arbitrary speed cap `vmax` and per-frame adder `add`. -/
def velCap (vmax add : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.min vmax (velCap vmax add k + add)

/-- Cumulative subpixel distance under `velCap vmax add`. -/
def distCap (vmax add n : Nat) : Nat :=
  wSumTo (fun i => 16 * (velCap vmax add (i + 1) / 256)) n

theorem vel_le_velCap (v : Nat → Nat) (vmax add n : Nat)
    (h0 : v 0 = 0)
    (hcap : ∀ k, k ≤ n → v k ≤ vmax)
    (hinc : ∀ k, k < n → v (k + 1) ≤ v k + add) :
    ∀ k, k ≤ n → v k ≤ velCap vmax add k := by
  intro k hk
  induction k with
  | zero => simp [h0, velCap]
  | succ k' ih =>
    have ihk := ih (by omega)
    have hc := hcap (k' + 1) hk
    have hi := hinc k' (by omega)
    show v (k' + 1) ≤ Nat.min vmax (velCap vmax add k' + add)
    exact Nat.le_min.mpr ⟨hc, by omega⟩

theorem frames_ge_of_distCap (p v : Nat → Nat) (vmax add D b n : Nat)
    (hb : distCap vmax add (b - 1) < 256 * D)
    (hv0 : v 0 = 0)
    (hcap : ∀ k, k ≤ n → v k ≤ vmax)
    (hinc : ∀ k, k < n → v (k + 1) ≤ v k + add)
    (hstep : ∀ k, k < n → p (k + 1) ≤ p k + 16 * (v (k + 1) / 256))
    (hcov : p 0 + 256 * D ≤ p n) :
    b ≤ n := by
  have hv := vel_le_velCap v vmax add n hv0 hcap hinc
  have hpos : ∀ k, k ≤ n → p k ≤ p 0 + distCap vmax add k := by
    intro k hk
    induction k with
    | zero => simp [distCap, wSumTo]
    | succ k' ih =>
      have ihk := ih (by omega)
      have hvk := hv (k' + 1) hk
      have hs := hstep k' (by omega)
      have hdef : distCap vmax add (k' + 1) =
          distCap vmax add k' + 16 * (velCap vmax add (k' + 1) / 256) := rfl
      rw [hdef]; omega
  have hpn := hpos n (Nat.le_refl _)
  by_cases hbn : b ≤ n
  · exact hbn
  · exfalso
    have hmono := wSumTo_le_of_le (fun i => 16 * (velCap vmax add (i + 1) / 256)) (show n ≤ b - 1 by omega)
    change distCap vmax add n ≤ distCap vmax add (b - 1) at hmono
    omega

/-- `vPot` with the first `airLen` frames locked to midair cap `24.255 = 6399` and adder `304`.
At `k = airLen` (exit from air to ground), allows `+456` so `phi (v (airLen+1)) (diff (airLen+1))`
is soundly bounded even if `diff = true` upon landing (`6399 + 152 + 304 = 6855 = 6399 + 456`). -/
def vPotAir (airLen : Nat) : Nat → Nat
  | 0 => 152
  | k + 1 =>
    if k < airLen then Nat.min 6399 (vPotAir airLen k + 304)
    else if k = airLen then Nat.min pVMaxR (vPotAir airLen k + 456)
    else if vPotAir airLen k < pThresh then Nat.min pVMaxR (vPotAir airLen k + 304)
    else Nat.min pVMaxR (vPotAir airLen k + 456)

def dPotAir (airLen n : Nat) : Nat :=
  wSumTo (fun i => 16 * (vPotAir airLen (i + 1) / 256)) n

/-- Braked `vPotAir` envelope: ends with `v(T + 1) ≤ 255` (slope `wFric = 456`). -/
def vPotAirBraked (airLen T k : Nat) : Nat :=
  Nat.min (vPotAir airLen k) (255 + (T + 1 - k) * wFric)

def dPotAirBraked (airLen T : Nat) : Nat :=
  wSumTo (fun i => 16 * (vPotAirBraked airLen T (i + 1) / 256)) T

/-! Closed-form tail for `vPotAir 33` once saturated at `pVMaxR` (`k = 42`). -/
theorem vPotAir_33_42 : vPotAir 33 42 = pVMaxR := by decide
theorem dPotAir_33_42 : dPotAir 33 42 = 13808 := by decide

theorem vPotAir_33_ge_42 (k : Nat) (hk : 42 ≤ k) : vPotAir 33 k = pVMaxR := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => exact vPotAir_33_42
  | succ d' ih =>
    have hge := ih (by omega)
    have hnotAir : ¬ (42 + d' < 33) := by omega
    have hneAir : ¬ (42 + d' = 33) := by omega
    have hnotP : ¬ (vPotAir 33 (42 + d') < pThresh) := by rw [hge]; decide
    have hadd : 42 + (d' + 1) = (42 + d') + 1 := by omega
    rw [hadd]
    show (if 42 + d' < 33 then _ else if 42 + d' = 33 then _
          else if vPotAir 33 (42 + d') < pThresh then _
          else Nat.min pVMaxR (vPotAir 33 (42 + d') + 456)) = pVMaxR
    rw [ite_eq_right hnotAir, ite_eq_right hneAir, ite_eq_right hnotP, hge]
    decide

theorem dPotAir_33_ge_42 (k : Nat) (hk : 42 ≤ k) : dPotAir 33 k = 13808 + (k - 42) * 640 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp [dPotAir_33_42]
  | succ d' ih =>
    have ihd := ih (by omega)
    have hv := vPotAir_33_ge_42 (42 + d' + 1) (by omega)
    have hadd : 42 + (d' + 1) = (42 + d') + 1 := by omega
    have hdef : dPotAir 33 ((42 + d') + 1) =
        dPotAir 33 (42 + d') + 16 * (vPotAir 33 ((42 + d') + 1) / 256) := rfl
    rw [hadd, hdef, hv]
    have hdiv : 16 * (pVMaxR / 256) = 640 := by decide
    rw [hdiv, ihd]
    have h1 : 42 + d' - 42 = d' := by omega
    have h2 : 42 + d' + 1 - 42 = d' + 1 := by omega
    rw [h1, h2, Nat.add_mul, Nat.one_mul]; omega

/-- Closed-form `dPotAirBraked 33 T` for `T ≥ 65` (the brake tail only affects the last `23` steps,
since `255 + 23 * 456 = 10743 > pVMaxR = 10495`). -/
def brakeTailSum : Nat :=
  wSumTo (fun i => 16 * (Nat.min pVMaxR (255 + (23 - i) * wFric) / 256)) 23

theorem brakeTailSum_eq : brakeTailSum = 8032 := by decide

theorem vPotAir_33_sub_tail (airLen T : Nat) (hA : airLen = 33) (hT : 65 ≤ T) :
    dPotAirBraked airLen T = dPotAir 33 (T - 23) + brakeTailSum := by
  subst hA
  have hprefix : ∀ m, m ≤ T - 23 →
      wSumTo (fun i => 16 * (vPotAirBraked 33 T (i + 1) / 256)) m = dPotAir 33 m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m' ih =>
      have ihm := ih (by omega)
      have hbig : pVMaxR ≤ 255 + (T + 1 - (m' + 1)) * wFric := by
        unfold pVMaxR wFric; omega
      have hle : vPotAir 33 (m' + 1) ≤ pVMaxR := by
        induction (m' + 1) with
        | zero => decide
        | succ j ihj =>
          unfold vPotAir
          split
          · exact Nat.le_trans (Nat.min_le_left _ _) (by decide)
          · split
            · exact Nat.min_le_left _ _
            · split <;> exact Nat.min_le_left _ _
      have heq : vPotAirBraked 33 T (m' + 1) = vPotAir 33 (m' + 1) := by
        unfold vPotAirBraked; exact Nat.min_eq_left (Nat.le_trans hle hbig)
      show wSumTo _ m' + 16 * (vPotAirBraked 33 T (m' + 1) / 256) =
           dPotAir 33 m' + 16 * (vPotAir 33 (m' + 1) / 256)
      rw [ihm, heq]
  have htail : ∀ j, j ≤ 23 →
      wSumTo (fun i => 16 * (vPotAirBraked 33 T (i + 1) / 256)) (T - 23 + j) =
        dPotAir 33 (T - 23) +
        wSumTo (fun i => 16 * (Nat.min pVMaxR (255 + (23 - i) * wFric) / 256)) j := by
    intro j hj
    induction j with
    | zero => simpa [wSumTo] using hprefix (T - 23) (Nat.le_refl _)
    | succ j' ih =>
      have ihj := ih (by omega)
      have hv := vPotAir_33_ge_42 (T - 23 + j' + 1) (by omega)
      have hsub : T + 1 - (T - 23 + j' + 1) = 23 - j' := by omega
      have heq : vPotAirBraked 33 T (T - 23 + j' + 1) =
          Nat.min pVMaxR (255 + (23 - j') * wFric) := by
        unfold vPotAirBraked; rw [hv, hsub]
      have hadd : T - 23 + (j' + 1) = (T - 23 + j') + 1 := by omega
      rw [hadd]
      show wSumTo _ (T - 23 + j') + 16 * (vPotAirBraked 33 T ((T - 23 + j') + 1) / 256) =
           dPotAir 33 (T - 23) + (wSumTo _ j' + 16 * (Nat.min pVMaxR (255 + (23 - j') * wFric) / 256))
      rw [ihj, heq, Nat.add_assoc]
  have hfinal := htail 23 (Nat.le_refl _)
  have hTeq : T - 23 + 23 = T := by omega
  rw [hTeq] at hfinal
  exact hfinal

theorem dPotAirBraked_33_ge_65 (T : Nat) (hT : 65 ≤ T) :
    dPotAirBraked 33 T = 13808 + (T - 65) * 640 + 8032 := by
  rw [vPotAir_33_sub_tail 33 T rfl hT, dPotAir_33_ge_42 (T - 23) (by omega), brakeTailSum_eq]
  have h : T - 23 - 42 = T - 65 := by omega
  rw [h]

theorem dPotAirBraked_33_mono {a b : Nat} (h : a ≤ b) :
    dPotAirBraked 33 a ≤ dPotAirBraked 33 b := by
  have hpt : ∀ i, vPotAirBraked 33 a (i + 1) ≤ vPotAirBraked 33 b (i + 1) := by
    intro i; unfold vPotAirBraked
    exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
      Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left (Nat.mul_le_mul_right wFric (by omega)) 255)⟩
  have hsum : ∀ m, wSumTo (fun i => 16 * (vPotAirBraked 33 a (i + 1) / 256)) m ≤
                   wSumTo (fun i => 16 * (vPotAirBraked 33 b (i + 1) / 256)) m := by
    intro m; induction m with
    | zero => exact Nat.le_refl _
    | succ m' ih =>
      show wSumTo _ m' + 16 * (vPotAirBraked 33 a (m' + 1) / 256) ≤
           wSumTo _ m' + 16 * (vPotAirBraked 33 b (m' + 1) / 256)
      have := hpt m'
      have hdiv : vPotAirBraked 33 a (m' + 1) / 256 ≤ vPotAirBraked 33 b (m' + 1) / 256 :=
        Nat.div_le_div_right this
      omega
  exact Nat.le_trans (hsum a) (wSumTo_le_of_le (fun i => 16 * (vPotAirBraked 33 b (i + 1) / 256)) h)

/-- Soundness of `vPotAir` (for `airLen ≥ 21`, covering `1-1 coin = 23` and `1-2 ug = 33`):
any trajectory obeying `airLen` initial air-cap frames (`v ≤ 6399`), sub-threshold `SubThreshStep`,
and post-threshold `+456` obeys `v k ≤ vPotAir airLen k` for every `k ≤ n`. -/
theorem vel_le_vPotAir (airLen : Nat) (hA : 21 ≤ airLen) (v : Nat → Nat) (diff : Nat → Bool) (n : Nat)
    (hv0 : v 0 = 0) (hd0 : diff 0 = true)
    (hcapAir : ∀ k, k ≤ n → k ≤ airLen → v k ≤ 6399)
    (hcap : ∀ k, k ≤ n → v k ≤ pVMaxR)
    (hsub : ∀ k, k < n → v k < pThresh → SubThreshStep (v k) (v (k + 1)) (diff k) (diff (k + 1)))
    (hpost : ∀ k, k < n → v (k + 1) ≤ v k + 456) :
    ∀ k, k ≤ n → v k ≤ vPotAir airLen k := by
  have hvp_eq_vPot : ∀ k, k ≤ 20 → vPotAir airLen k = vPot k := by
    intro k hk; induction k with
    | zero => rfl
    | succ k' ih =>
      have ihk := ih (by omega)
      have hltA : k' < airLen := by omega
      have hltP : vPot k' < pThresh := by
        have h19 : vPot 19 = 5928 := by decide
        have hm := vPot_mono (show k' ≤ 19 by omega)
        unfold pThresh; omega
      have hdefA : vPotAir airLen (k' + 1) = Nat.min 6399 (vPotAir airLen k' + 304) := by
        simp [vPotAir, hltA]
      have hdefP : vPot (k' + 1) = Nat.min pVMaxR (vPot k' + 304) := by
        show (if vPot k' < pThresh then _ else _) = _; simp [hltP]
      rw [hdefA, hdefP, ihk]
      have h19v : vPot 19 = 5928 := by decide
      have hm := vPot_mono (show k' ≤ 19 by omega)
      simp only [Nat.min_def, pVMaxR]
      split <;> split <;> omega
  have hvp_21 : vPotAir airLen 21 = 6399 := by
    have h20 : vPotAir airLen 20 = 6232 := by rw [hvp_eq_vPot 20 (Nat.le_refl _)]; decide
    have hltA : 20 < airLen := by omega
    show (if 20 < airLen then Nat.min 6399 (vPotAir airLen 20 + 304) else _) = 6399
    simp [hltA, h20]
  have hvp_air : ∀ d, 21 + d ≤ airLen → vPotAir airLen (21 + d) = 6399 := by
    intro d hhi
    induction d with
    | zero => exact hvp_21
    | succ d' ih =>
      have hltA : 21 + d' < airLen := by omega
      have hadd : 21 + (d' + 1) = (21 + d') + 1 := by omega
      rw [hadd]
      show (if 21 + d' < airLen then Nat.min 6399 (vPotAir airLen (21 + d') + 304) else _) = 6399
      simp [hltA, ih (by omega)]
  have hphi20 : ∀ k, k ≤ n → k ≤ 20 → phi (v k) (diff k) ≤ vPotAir airLen k := by
    intro k hk h20
    induction k with
    | zero => simp [phi, hv0, hd0, vPotAir]
    | succ k' ih =>
      have ihk := ih (by omega) (by omega)
      have hltA : k' < airLen := by omega
      have hltV : v k' < pThresh := by
        have := hcapAir k' (by omega) (by omega); unfold pThresh; omega
      have hs := phi_step_le_304 (hsub k' (by omega) hltV)
      have hdef : vPotAir airLen (k' + 1) = Nat.min 6399 (vPotAir airLen k' + 304) := by
        simp [vPotAir, hltA]
      rw [hdef]
      have h19 : vPot 19 = 5928 := by decide
      have hv19 : vPotAir airLen k' ≤ 5928 := by
        rw [hvp_eq_vPot k' (by omega)]
        have hm := vPot_mono (show k' ≤ 19 by omega)
        omega
      exact Nat.le_min.mpr ⟨by omega, by omega⟩
  have hpostAir : ∀ d, airLen + 1 + d ≤ n →
      pThresh ≤ vPotAir airLen (airLen + 1 + d) ∧ v (airLen + 1 + d) ≤ vPotAir airLen (airLen + 1 + d) := by
    intro d hhi
    induction d with
    | zero =>
      have ha : vPotAir airLen airLen = 6399 := by
        have := hvp_air (airLen - 21) (by omega)
        rwa [show 21 + (airLen - 21) = airLen by omega] at this
      have hdef : vPotAir airLen (airLen + 1) = 6855 := by
        have hnot : ¬ (airLen < airLen) := by omega
        show (if airLen < airLen then _ else if airLen = airLen then
              Nat.min pVMaxR (vPotAir airLen airLen + 456) else _) = 6855
        simp [hnot, ha, pVMaxR]
      rw [hdef]
      have hva := hcapAir airLen (by omega) (Nat.le_refl _)
      have hps := hpost airLen (by omega)
      change pThresh ≤ 6855 ∧ v (airLen + 1) ≤ 6855
      refine ⟨by unfold pThresh; omega, by omega⟩
    | succ d' ih =>
      have ⟨hpt, hvm⟩ := ih (by omega)
      have hnotA : ¬ (airLen + 1 + d' < airLen) := by omega
      have hneA : ¬ (airLen + 1 + d' = airLen) := by omega
      have hnotP : ¬ (vPotAir airLen (airLen + 1 + d') < pThresh) := by omega
      have hadd : airLen + 1 + (d' + 1) = (airLen + 1 + d') + 1 := by omega
      rw [hadd]
      have hdef : vPotAir airLen ((airLen + 1 + d') + 1) =
          Nat.min pVMaxR (vPotAir airLen (airLen + 1 + d') + 456) := by
        show (if airLen + 1 + d' < airLen then _ else if airLen + 1 + d' = airLen then _
              else if vPotAir airLen (airLen + 1 + d') < pThresh then _
              else Nat.min pVMaxR (vPotAir airLen (airLen + 1 + d') + 456)) = _
        simp [hnotA, hneA, hnotP]
      rw [hdef]
      have hps := hpost (airLen + 1 + d') (by omega)
      have hc := hcap (airLen + 1 + d' + 1) (by omega)
      refine ⟨Nat.le_min.mpr ⟨by unfold pThresh at *; unfold pVMaxR; omega, by omega⟩,
              Nat.le_min.mpr ⟨hc, by omega⟩⟩
  intro k hk
  by_cases h20 : k ≤ 20
  · have hp := hphi20 k hk h20; unfold phi at hp; omega
  · by_cases hhi : k ≤ airLen
    · have := hvp_air (k - 21) (by omega)
      rw [show 21 + (k - 21) = k by omega] at this
      rw [this]; exact hcapAir k hk hhi
    · have := (hpostAir (k - (airLen + 1)) (by omega)).2
      rwa [show airLen + 1 + (k - (airLen + 1)) = k by omega] at this

/-- Exact `PlayerEntrance` / freefall vertical step (`(y, ysub, vy, mf)` with `vfd = 0x28`):
`MovePlayerVertically` first adds `(vy, mf)` to `(y, ysub)`, then adds `0x28` to `(vy, mf)`
(clamped at `vy = 4, mf = 0`). Verified byte-for-byte on `1-1 f=639..655`, `1-2 f=2470..2486`,
and `4-2 f=6568..6584`. -/
def entrGravityStep (s : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let (y, ysub, vy, mf) := s
  let ns := ysub + mf
  let y' := y + vy + ns / 256
  let ysub' := ns % 256
  let nm := mf + 0x28
  let mf0 := nm % 256
  let vy0 := vy + nm / 256
  if vy0 ≥ 5 then (y', ysub', 4, 0) else (y', ysub', vy0, mf0)

def entrGravityIter : Nat → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | 0, s => s
  | k + 1, s => entrGravityIter k (entrGravityStep s)

theorem entrGravity_14_lt : (entrGravityIter 14 (32, 0, 0, 0)).1 < 48 := by decide
theorem entrGravity_15_ge : (entrGravityIter 15 (32, 0, 0, 0)).1 = 48 := by decide
theorem entrGravity_15_state : entrGravityIter 15 (32, 0, 0, 0) = (48, 104, 2, 88) := by decide

/-- Total `PlayerEntrance` drop duration (`2` setup frames with `vfd = 0` + `15` gravity steps). -/
def entrDropFrames : Nat := 17
theorem entrDropFrames_eq : entrDropFrames = 17 := by decide

/-! ## 3. World 1-1 (`$25` + `$C2` Coin Room vs Direct) -/

/-- Exact 1-1 internal pipe handoffs:
- `1-1 (1) → $C2`: `48` (`ChangeAreaTimer`) + `26` (`handoffFrames`) + `17` (`entrDropFrames`) = `91`.
- `$C2 → 1-1 (2)`: `160` (`AreaChangeTimerData[0] = $a0`, page 0) + `26` (`handoffFrames`) + `96` (`riseFrames`) = `282`. -/
def w11PipeToCoin : Nat := changeAreaTimerVertical + handoffFrames + entrDropFrames
def w11PipeFromCoin : Nat := 160 + handoffFrames + riseFrames

theorem w11PipeToCoin_eq : w11PipeToCoin = 91 := by decide
theorem w11PipeFromCoin_eq : w11PipeFromCoin = 282 := by decide
theorem w11InternalPipes_eq : w11PipeToCoin + w11PipeFromCoin = 373 := by decide

/-- `1-1` coin room freefall check: from `(y = 48, ysub = 104, vy = 2, mf = 88, vfd = 0x28)`,
Mario stays above `row 8` (`y < 128`, the lowest platform/wall at `col 4`) for `22` steps (`t = 0..21`). -/
theorem w11_coin_fall_22 :
    (List.range 22).all (fun k => decide ((entrGravityIter k (48, 104, 2, 88)).1 < 128)) = true := by
  decide

theorem dPotAir_22_83 : dPotAir 22 83 < 256 * d11_coin ∧ 256 * d11_coin ≤ dPotAir 22 84 := by
  decide

/-- **`leg11_coin_ge_84`**: Tightens `1-1` coin room from `83` to `84` (using `y = 48 → 128` air cap). -/
theorem leg11_coin_ge_84 (n : Nat) (h : dPotAir 22 n ≥ 256 * d11_coin) : 84 ≤ n := by
  by_cases hle : 84 ≤ n
  · exact hle
  · exfalso
    have hm := wSumTo_le_of_le (fun i => 16 * (vPotAir 22 (i + 1) / 256)) (show n ≤ 83 by omega)
    change dPotAir 22 n ≤ dPotAir 22 83 at hm
    have := dPotAir_22_83.1; omega

/-- `1-1` coin-room `play + A2` bound (`segRefund3Bound 401 358 84 234 = 1049`). -/
theorem w11_coin_play_a2_eq : segRefund3Bound 401 358 84 234 = 1049 := by decide

/-- `1-1` coin-room `play + internal pipes + A2` bound (`1049 + 373 = 1422`, vs TAS `1463`, gap `41`). -/
theorem w11_coin_total_eq : segRefund3Bound 401 358 84 234 + w11PipeToCoin + w11PipeFromCoin = 1422 := by
  rw [w11_coin_play_a2_eq, w11PipeToCoin_eq, w11PipeFromCoin_eq]

/-- **Direct 1-1 (no coin room)**: `D = (3168 - 7) - 40 = 3121 px` → `vPot ≥ 1264` play frames. -/
def d11_direct : Nat := 3168 - 7 - 40

theorem d11_direct_eq : d11_direct = 3121 := by decide

theorem dPot_11_direct_lt : dPot 1263 < 256 * d11_direct ∧ 256 * d11_direct ≤ dPot 1264 := by
  rw [dPot_ge_30 1263 (by omega), dPot_ge_30 1264 (by omega)]; decide

theorem leg11_direct_ge_1264 {p v diff n} (h : DryLegRun p v diff d11_direct n) : 1264 ≤ n :=
  frames_ge_of_vPot p v diff d11_direct 1264 n dPot_11_direct_lt.1
    h.hv0 h.hd0 h.hcap h.hsub h.hpost h.hstep h.hcov

/-- Direct `1-1` `play + A2` (`L = 401`): `1613` frames (`150` frames / `> 7` frame rules slower
than HappyLee's `1463`-frame coin-room route!). -/
theorem w11_direct_a2_eq : segRefundBound 401 1264 = 1613 := by decide

theorem w11_direct_slower_than_coin_tas :
    1463 + 150 ≤ segRefundBound 401 1264 := by
  rw [w11_direct_a2_eq]; decide

/-- Honest `1-1` coin-room gap summary (`41` frames remaining; `1-1 (2)` alone cannot save a rule). -/
theorem w11_coin_gap_eq : 1463 - 1422 = 41 := by decide

/-! ## 4. World 1-2 (`$29` Intro + `$C0` Underground + Warp Zone) -/

def cap12 : Nat := 12 * 256 + 255   -- `MaxRightXSpdData[3] = 0x0c` (`3327`)
def cap24 : Nat := 24 * 256 + 255   -- `MaxRightXSpdData[1] = 0x18` (`6399`)

/-- World `1-2` intro room (`$29`, `AreaData $A832`): `PlayerEntrance` walks `x = 40 → 160`
(`D = 120 px`) at `cap12 = 0x0c` (`≥ 164` frames even at `adder = 456`) followed by
`AreaChangeTimerData[0] = 160` frames → **`≥ 324` frames** (HappyLee exact `334`). -/
theorem intro29_walk_163_lt : distCap cap12 456 163 < 256 * 120 ∧ 256 * 120 ≤ distCap cap12 456 164 := by
  decide

def intro29Bound : Nat := 164 + 160
theorem intro29Bound_eq : intro29Bound = 324 := by decide

theorem intro29_ge_324 (p v : Nat → Nat) (nWalk nPipe : Nat)
    (hv0 : v 0 = 0)
    (hcap : ∀ k, k ≤ nWalk → v k ≤ cap12)
    (hinc : ∀ k, k < nWalk → v (k + 1) ≤ v k + 456)
    (hstep : ∀ k, k < nWalk → p (k + 1) ≤ p k + 16 * (v (k + 1) / 256))
    (hcov : p 0 + 256 * 120 ≤ p nWalk)
    (hpipe : 160 ≤ nPipe) :
    intro29Bound ≤ nWalk + nPipe := by
  have hw := frames_ge_of_distCap p v cap12 456 120 164 nWalk intro29_walk_163_lt.1
    hv0 hcap hinc hstep hcov
  unfold intro29Bound; omega

/-- Intro→underground handoff (`26` reload + `17` `PlayerEntrance` drop = `43` frames). -/
def w12IntroToUg : Nat := handoffFrames + entrDropFrames
theorem w12IntroToUg_eq : w12IntroToUg = 43 := by decide

/-- `1-2` underground spawn drop (`y = 48, ysub = 104, vy = 2, mf = 88, vfd = 0x28`): stays
`y < 176` for `32` frames (`t = 0..31`; `y = 179` on `t = 32` clamps to floor `176`, matching `cynes`
`f = 2520`, where `st = 2` on `t = 0..33`!). -/
theorem w12_spawn_fall_32 :
    (List.range 32).all (fun k => decide ((entrGravityIter k (48, 104, 2, 88)).1 < 176)) = true := by
  decide

/-- Even conservatively checking `air32` vs `air33`, `w12_spawn_fall_33` matches `Room42Main.spawn_freefall_33`
(`st = 2` from `t = 0..32`, landing at `t = 33`/`34` with `ysub = 0` after `PlayerBGCollision`). -/
theorem w12_spawn_fall_33_zero_ysub :
    (List.range 33).all (fun k => decide ((entrGravityIter k (48, 0, 2, 88)).1 < 176)) = true := by
  decide

/-- World `1-2` Warp Zone geometry: `scrL = 2816` (`WarpZoneControl = 4`) forces `px ≥ 2928`
(`2816 + 112`), then returning left to `4-1` pipe (`cols 178..179`, `2852 ≤ px ≤ 2860`). -/
def w12EntryX24 : Nat := 40 * 256           -- `10240`
def w12PeakX24Min : Nat := 2928 * 256       -- `749568` (`2816 + 112`)
def w12PipeX24Max : Nat := 2860 * 256 + 255 -- `732415` (`col 178..179` right edge)

theorem w12_pipe_window (px : Nat)
    (hL : (px + xA (iFootL 14)) / 16 = 178)
    (hR : (px + xA (iFootR 14)) / 16 = 179) :
    2852 ≤ px ∧ px ≤ 2860 := by
  have ⟨hFL, hFR⟩ := warp_foot_offsets_14
  rw [hFL] at hL; rw [hFR] at hR; omega

/-- **1-2 UG Tier 1A checks (`1187 + 38 = 1225`, unconditional)**:
- Outbound `40 → 2928` (`739,328` subpx) with `33f` spawn air-cap and peak brake (`v(tm+1) ≤ 255`):
  `dPotAirBraked 33 1186 < 739,328 ≤ dPotAirBraked 33 1187`.
- Return `2928 → 2860.99` (`17,153` subpx): `wMaxLeft0 37 < 17,153 ≤ wMaxLeft0 38`. -/
theorem w12_out_1186_lt :
    w12EntryX24 + dPotAirBraked 33 1186 < w12PeakX24Min ∧
    w12PeakX24Min ≤ w12EntryX24 + dPotAirBraked 33 1187 := by
  rw [dPotAirBraked_33_ge_65 1186 (by omega), dPotAirBraked_33_ge_65 1187 (by omega)]
  decide

theorem w12_ret_37_lt :
    wMaxLeft0 37 < w12PeakX24Min - w12PipeX24Max ∧
    w12PeakX24Min - w12PipeX24Max ≤ wMaxLeft0 38 := by decide

/-- **`leg12_ug_ge_1225`** (Tier 1A unconditional, `0` clip assumptions!):
Any run reaching `px ≥ 2928` (`scrL = 2816`) via `tm` braked outbound frames (`air33`) and
returning left to `4-1` pipe `px ≤ 2860.99` takes at least **`1,225` frames** (`+92` over `1,133`). -/
theorem leg12_ug_ge_1225 (tm n : Nat) (htm : tm ≤ n)
    (hOut : w12PeakX24Min ≤ w12EntryX24 + dPotAirBraked 33 tm)
    (hRet : w12PeakX24Min - w12PipeX24Max ≤ wMaxLeft0 (n - tm)) :
    1225 ≤ n := by
  have h1187 : 1187 ≤ tm := by
    by_cases hlt : 1187 ≤ tm
    · exact hlt
    · exfalso
      have hm := dPotAirBraked_33_mono (show tm ≤ 1186 by omega)
      have := w12_out_1186_lt.1; omega
  have h38 : 38 ≤ n - tm := by
    by_cases hlt : 38 ≤ n - tm
    · exact hlt
    · exfalso
      have hm := wSumTo_le_of_le (fun j => 16 * ((wMaxV0L (j + 1) + 255) / 256))
        (show n - tm ≤ 37 by omega)
      change wMaxLeft0 (n - tm) ≤ wMaxLeft0 37 at hm
      have := w12_ret_37_lt.1; omega
  omega

/-- **1-2 UG Tier 1B checks (`1075 + 15 + 123 + 44 = 1257`, `col 168` clip path)**:
On the `col 168..169` wall-clip route (`px = 2676 → 2691`, `15` px at `+1` px/fr push, `pfs = 128`,
forcing `px ≥ 2944`; braked post-clip sprint `2691 → 2944 = 253 px` takes `≥ 123` frames,
return `2944 → 2860.99` takes `≥ 44` frames). -/
theorem w12_clip_pre_1074_lt : dPotAir 33 1074 < 256 * (2676 - 40) := by
  rw [dPotAir_33_ge_42 1074 (by omega)]; decide

def w12BrakedPost (L : Nat) : Nat :=
  wSumTo (fun i => 16 * (Nat.min (wMaxV0R (i + 1)) (255 + (L + 1 - (i + 1)) * wFric) / 256)) L

theorem w12_clip_post_braked_122_lt : w12BrakedPost 122 < (2944 - 2691) * 256 := by decide
theorem w12_clip_ret_43_lt : wMaxLeft0 43 < 2944 * 256 - w12PipeX24Max := by decide

theorem leg12_ug_clip_ge_1257 (t1 t2 t3 n : Nat)
    (h1 : w12EntryX24 + dPotAir 33 t1 ≥ 2676 * 256)
    (hclip : 15 ≤ t2)
    (hpost : w12BrakedPost t3 ≥ (2944 - 2691) * 256)
    (hret : wMaxLeft0 (n - t1 - t2 - t3) ≥ 2944 * 256 - w12PipeX24Max)
    (hsum : t1 + t2 + t3 ≤ n) :
    1257 ≤ n := by
  have ht1 : 1075 ≤ t1 := by
    by_cases hlt : 1075 ≤ t1
    · exact hlt
    · exfalso
      have hm := wSumTo_le_of_le (fun i => 16 * (vPotAir 33 (i + 1) / 256)) (show t1 ≤ 1074 by omega)
      change dPotAir 33 t1 ≤ dPotAir 33 1074 at hm
      have := w12_clip_pre_1074_lt; unfold w12EntryX24 at h1; omega
  have ht3 : 123 ≤ t3 := by
    by_cases hlt : 123 ≤ t3
    · exact hlt
    · exfalso
      have hle : t3 ≤ 122 := by omega
      have hpt : ∀ i, Nat.min (wMaxV0R (i + 1)) (255 + (t3 + 1 - (i + 1)) * wFric) ≤
                      Nat.min (wMaxV0R (i + 1)) (255 + (122 + 1 - (i + 1)) * wFric) := by
        intro i
        exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
          Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left (Nat.mul_le_mul_right wFric (by omega)) 255)⟩
      have hsumM : ∀ m,
          wSumTo (fun i => 16 * (Nat.min (wMaxV0R (i + 1)) (255 + (t3 + 1 - (i + 1)) * wFric) / 256)) m ≤
          wSumTo (fun i => 16 * (Nat.min (wMaxV0R (i + 1)) (255 + (122 + 1 - (i + 1)) * wFric) / 256)) m := by
        intro m; induction m with
        | zero => exact Nat.le_refl _
        | succ m' ih =>
          show wSumTo _ m' + 16 * (Nat.min (wMaxV0R (m' + 1)) (255 + (t3 + 1 - (m' + 1)) * wFric) / 256) ≤
               wSumTo _ m' + 16 * (Nat.min (wMaxV0R (m' + 1)) (255 + (122 + 1 - (m' + 1)) * wFric) / 256)
          have := hpt m'; omega
      have hm := Nat.le_trans (hsumM t3)
        (wSumTo_le_of_le (fun i => 16 * (Nat.min (wMaxV0R (i + 1)) (255 + (122 + 1 - (i + 1)) * wFric) / 256)) hle)
      change w12BrakedPost t3 ≤ w12BrakedPost 122 at hm
      have := w12_clip_post_braked_122_lt; omega
  have ht4 : 44 ≤ n - t1 - t2 - t3 := by
    by_cases hlt : 44 ≤ n - t1 - t2 - t3
    · exact hlt
    · exfalso
      have hm := wSumTo_le_of_le (fun j => 16 * ((wMaxV0L (j + 1) + 255) / 256))
        (show n - t1 - t2 - t3 ≤ 43 by omega)
      change wMaxLeft0 (n - t1 - t2 - t3) ≤ wMaxLeft0 43 at hm
      have := w12_clip_ret_43_lt; omega
  omega

/-! ## 5. Flagpole Castle-Walk Bounds (`T0`) -/

/-- Castle-door walk distances from grab pixel `F - 7` to `castle_x + 34`:
- `1-1`: `3266 - 3161 = 105`
- `4-1`: `3698 - 3593 = 105`
- `8-1`: `6114 - 6009 = 105`
- `8-2`: `3554 - 3449 = 105`
- `8-3`: `3554 - 3417 = 137` -/
theorem castle_walk_distances_rom :
    (3232 + 34 - (3168 - 7), 3664 + 34 - (3600 - 7), 6080 + 34 - (6016 - 7),
     3520 + 34 - (3456 - 7), 3520 + 34 - (3424 - 7)) = (105, 105, 105, 105, 137) := by decide

theorem t0_105_76_lt : distCap cap24 456 76 < 256 * 105 ∧ 256 * 105 ≤ distCap cap24 456 77 := by
  decide

theorem t0_137_97_lt : distCap cap24 456 97 < 256 * 137 ∧ 256 * 137 ≤ distCap cap24 456 98 := by
  decide

/-- **`t0_walk_105_ge_77`**: `AutoControlPlayer` (`cap $18 = 24, adder ≤ 456`) needs `≥ 77` frames
to walk `105 px` from the flagpole grab to the castle door (`1-1, 4-1, 8-1, 8-2 Branch A`). -/
theorem t0_walk_105_ge_77 (p v : Nat → Nat) (n : Nat)
    (hv0 : v 0 = 0)
    (hcap : ∀ k, k ≤ n → v k ≤ cap24)
    (hinc : ∀ k, k < n → v (k + 1) ≤ v k + 456)
    (hstep : ∀ k, k < n → p (k + 1) ≤ p k + 16 * (v (k + 1) / 256))
    (hcov : p 0 + 256 * 105 ≤ p n) :
    77 ≤ n :=
  frames_ge_of_distCap p v cap24 456 105 77 n t0_105_76_lt.1 hv0 hcap hinc hstep hcov

/-- **`t0_walk_137_ge_98`**: World `8-3` castle walk (`137 px`, even ignoring `61f` `FlagpoleSlide`). -/
theorem t0_walk_137_ge_98 (p v : Nat → Nat) (n : Nat)
    (hv0 : v 0 = 0)
    (hcap : ∀ k, k ≤ n → v k ≤ cap24)
    (hinc : ∀ k, k < n → v (k + 1) ≤ v k + 456)
    (hstep : ∀ k, k < n → p (k + 1) ≤ p k + 16 * (v (k + 1) / 256))
    (hcov : p 0 + 256 * 137 ≤ p n) :
    98 ≤ n :=
  frames_ge_of_distCap p v cap24 456 137 98 n t0_137_97_lt.1 hv0 hcap hinc hstep hcov

/-! ## 6. World 8-2 (`$32`, `AreaData $AB05`) — Exact Two-Branch Split -/

/-- Branch B rightward-Bullet-Bill spawn threshold (`cannon 3056 + $28 = 3096`, `D = 3056`). -/
def d82_bbSpawn : Nat := 3056 + 40 - 40
theorem d82_bbSpawn_eq : d82_bbSpawn = 3056 := by decide

theorem dPot_82_bbSpawn_lt :
    dPot 1237 < 256 * d82_bbSpawn ∧ 256 * d82_bbSpawn ≤ dPot 1238 := by
  rw [dPot_ge_30 1237 (by omega), dPot_ge_30 1238 (by omega)]; decide

/-- Bullet Bill travel from `x = 3056` to flagpole collision `x = 3425` (`369 px`) at
`BulletBillXSpdData[0] = $18 = 24` (`384` subpx/fr = `1.5 px/fr`): takes `≥ 246` frames. -/
theorem bb_travel_246 : (3425 - 3056) * 256 = 246 * (16 * 24) := by decide

theorem bb_travel_ge_246 (ex : Nat → Nat) (n : Nat)
    (hstep : ∀ k, k < n → ex (k + 1) ≤ ex k + 16 * 24)
    (hcov : ex 0 + (3425 - 3056) * 256 ≤ ex n) :
    246 ≤ n := by
  have hlin : ∀ k, k ≤ n → ex k ≤ ex 0 + k * (16 * 24) := by
    intro k hk; induction k with
    | zero => simp
    | succ k' ih =>
      have := ih (by omega); have := hstep k' (by omega)
      have hmul : (k' + 1) * (16 * 24) = k' * (16 * 24) + 16 * 24 := Nat.succ_mul _ _
      omega
  have := hlin n (Nat.le_refl _)
  omega

/-- A2 refund numbers for Branch A (`1380`) and Branch B (`1484`). -/
theorem w82_branch_a2_eq :
    segRefundBound 401 1380 = 1724 ∧ segRefundBound 401 1484 = 1824 := by decide

/-- **World 8-2 Unified Two-Branch Bound (`play + T0 ≥ 1457`, `play + T0 + T2 ≥ 1801`)**:
- Branch A (no Bullet Bill glitch): `1380 + 77 = 1457` (`+ A2 = 1801`).
- Branch B (Bullet Bill glitch from cannon `3056`): `1238 + 246 + 1 = 1485` (`+ A2 = 1825`).
(Actual HappyLee: `1496 + 1 = 1497`, `+ T2(339) = 1836`.) -/
theorem w82_play_t0_ge_1457 (nPlay nT0 : Nat)
    (h : (1380 ≤ nPlay ∧ 77 ≤ nT0) ∨ (1238 + 246 ≤ nPlay ∧ 1 ≤ nT0)) :
    1457 ≤ nPlay + nT0 := by
  rcases h with ⟨hp, ht⟩ | ⟨hp, ht⟩ <;> omega

theorem w82_play_t0_a2_ge_1801 (nPlay nT0 nT2 : Nat)
    (h : (1380 ≤ nPlay ∧ segRefundBound 401 nPlay ≤ nPlay + nT2 ∧ 77 ≤ nT0) ∨
         (1484 ≤ nPlay ∧ segRefundBound 401 nPlay ≤ nPlay + nT2 ∧ 1 ≤ nT0)) :
    1801 ≤ nPlay + nT0 + nT2 := by
  have ⟨hA, hB⟩ := w82_branch_a2_eq
  rcases h with ⟨hp, ha2, ht⟩ | ⟨hp, ha2, ht⟩
  · have hm := segRefundBound_mono 401 hp; omega
  · have hm := segRefundBound_mono 401 hp; omega

end NesMario.Endgame.RemainingRooms

/-! ## Axiom Audit -/

#print axioms NesMario.Endgame.RemainingRooms.areaChangeTimerData_rom
#print axioms NesMario.Endgame.RemainingRooms.warpZoneNumbers_rom
#print axioms NesMario.Endgame.RemainingRooms.bulletBillXSpd_rom
#print axioms NesMario.Endgame.RemainingRooms.bulletBillMinDist_rom
#print axioms NesMario.Endgame.RemainingRooms.maxRightXSpdData_rom
#print axioms NesMario.Endgame.RemainingRooms.entrGravity_15_state
#print axioms NesMario.Endgame.RemainingRooms.leg11_coin_ge_84
#print axioms NesMario.Endgame.RemainingRooms.leg11_direct_ge_1264
#print axioms NesMario.Endgame.RemainingRooms.w11_direct_slower_than_coin_tas
#print axioms NesMario.Endgame.RemainingRooms.intro29_ge_324
#print axioms NesMario.Endgame.RemainingRooms.leg12_ug_ge_1225
#print axioms NesMario.Endgame.RemainingRooms.leg12_ug_clip_ge_1257
#print axioms NesMario.Endgame.RemainingRooms.t0_walk_105_ge_77
#print axioms NesMario.Endgame.RemainingRooms.t0_walk_137_ge_98
#print axioms NesMario.Endgame.RemainingRooms.bb_travel_ge_246
#print axioms NesMario.Endgame.RemainingRooms.w82_play_t0_ge_1457
#print axioms NesMario.Endgame.RemainingRooms.w82_play_t0_a2_ge_1801
