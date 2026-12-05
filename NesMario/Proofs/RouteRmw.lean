import NesMario.Proofs.RouteExec

/-!
# Route-safe read-modify-write bodies

The six core RMW operations use the effective address `ta`. The RAM formula
is proved for every operation; route safety additionally requires the concrete
effective address to be below `$2000` and different from the three route bytes.
-/

namespace NesMario.Bounds

/-- An effective address is outside the three route-byte indices. -/
def RouteAddressSafe (ta : UInt16) : Prop :=
  ¬ (ta < 0x2000 ∧
    ((ta &&& 0x7ff).toNat = 0x75c ∨
      (ta &&& 0x7ff).toNat = 0x75f ∨ (ta &&& 0x7ff).toNat = 0x760))

set_option maxHeartbeats 1000000 in
theorem rmw_ram_eq (f : UInt8 → Bool → UInt8 × Option Bool) (n : Nes)
    (hsize : n.ram.size = 0x800) :
    ((NesMario.rmw f).run n).2.ram =
      if n.ta < 0x2000 then
        n.ram.set! (n.ta &&& 0x7ff).toNat
          (f n.rm (n.p &&& Flag.C != 0)).fst
      else n.ram := by
  have hp : (rawWrite n n.ta n.rm).p = n.p := by exact rawWrite_p n n.ta n.rm
  simp [NesMario.rmw, NesMario.getTa, NesMario.flag, NesMario.modP,
    NesMario.setRm, NesMario.wr, rawWrite_ram, hp]
  by_cases hta : n.ta < 0x2000
  · simp only [hta, ↓reduceIte]
    apply byteArray_set!_set!_same
    rw [hsize]
    change n.ta.toNat &&& 0x7ff < 0x800
    have hle : n.ta.toNat &&& 0x7ff ≤ 0x7ff := Nat.and_le_right
    omega
  · simp only [hta, ↓reduceIte]

set_option maxHeartbeats 1000000 in
theorem rmw_route (f : UInt8 → Bool → UInt8 × Option Bool) (n : Nes)
    (hsize : n.ram.size = 0x800) (hta : RouteAddressSafe n.ta) :
    machineRouteKey ((NesMario.rmw f).run n).2 = machineRouteKey n := by
  change ramRouteKey ((NesMario.rmw f).run n).2.ram = ramRouteKey n.ram
  rw [rmw_ram_eq f n hsize]
  by_cases hta0 : n.ta < 0x2000
  · simp only [hta0, ↓reduceIte]
    let i : Nat := (n.ta &&& 0x7ff).toNat
    have hi : i < n.ram.size := by
      dsimp [i]
      rw [hsize]
      change n.ta.toNat &&& 0x7ff < 0x800
      have hle : n.ta.toNat &&& 0x7ff ≤ 0x7ff := Nat.and_le_right
      omega
    have hne_l : i ≠ 0x75c := by
      intro heq
      apply hta
      exact ⟨hta0, Or.inl (by simpa [i] using heq)⟩
    have hne_w : i ≠ 0x75f := by
      intro heq
      apply hta
      exact ⟨hta0, Or.inr (Or.inl (by simpa [i] using heq))⟩
    have hne_a : i ≠ 0x760 := by
      intro heq
      apply hta
      exact ⟨hta0, Or.inr (Or.inr (by simpa [i] using heq))⟩
    cases hleft : ramRouteKey (rawWrite n n.ta n.rm).ram with
    | mk w l a =>
      cases hright : ramRouteKey n.ram with
      | mk w' l' a' =>
        simp only [ramRouteKey, Smb.worldNumber, Smb.levelNumber, Smb.areaNumber,
          RouteKey.mk.injEq] at hright ⊢
        change Smb.r8 (n.ram.set! i _) 0x75f = w' ∧
          Smb.r8 (n.ram.set! i _) 0x75c = l' ∧ Smb.r8 (n.ram.set! i _) 0x760 = a'
        rw [r8_set_ne n.ram i 0x75f _ hi (by omega) hne_w,
          r8_set_ne n.ram i 0x75c _ hi (by omega) hne_l,
          r8_set_ne n.ram i 0x760 _ hi (by omega) hne_a]
        exact hright
  · simp [hta0]

/-- The six core read-modify-write operations handled here. -/
def RouteRmwMn (mn : Mn) : Bool := match mn with
  | .ASL | .LSR | .ROL | .ROR | .INC | .DEC => true
  | _ => false

/-- The initial register read in `exec` does not affect the RMW route proof. -/
theorem routeStepOrReset_rmw_get (f : UInt8 → Bool → UInt8 × Option Bool) (n : Nes)
    (hsize : n.ram.size = 0x800) (hta : RouteAddressSafe n.ta) :
    RouteStepOrReset (machineRouteKey n)
      (machineRouteKey (((get : M Nes) >>= fun _ => NesMario.rmw f).run n).2) := by
  simp only [StateT.run_bind, StateT.run_get]
  exact Or.inl (Or.inl (rmw_route f n hsize hta).symm)

set_option maxHeartbeats 4000000 in
theorem exec_rmw_route (n : Nes) (mn : Mn) (h : RouteRmwMn mn = true)
    (hsize : n.ram.size = 0x800) (hta : RouteAddressSafe n.ta) :
    RouteStepOrReset (machineRouteKey n) (machineRouteKey (NesMario.exec mn n).2) := by
  cases mn <;> simp [RouteRmwMn] at h ⊢
  all_goals simp only [NesMario.exec]
  all_goals exact routeStepOrReset_rmw_get _ n hsize hta

end NesMario.Bounds
