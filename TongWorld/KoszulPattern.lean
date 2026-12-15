import TongWorld.KoszulMinor

/-! # A Koszul minor detected away from the three coordinate axes -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {l : ℕ} {K : Type*} [Field K]

theorem koszul_table_smul (d : K) (B : Fin (l+2) → Fin (l+2) → Fin (l+2) → K) :
    koszulTable (d • B) = d • koszulTable B := by
  ext i j
  rcases i with i|i|i <;> rcases j with j|j|j <;>
    simp [koszulTable,koszulSlice,koszulMinor]

/-- Reversing the final index gives a down-shift, the identity and an
up-shift on the entries needed for the minor. -/
private theorem koszul_shift (hl : 2 ≤ l)
    (B : Fin (l+2) → Fin (l+2) → Fin (l+2) → K)
    (hb : ∀ i j k, (i ≠ 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ k ≠ 0) ∨ (j ≠ 0 ∧ k ≠ 0) →
      B i j k = if i.val+j.val+k.val=l+1 then 1 else 0) :
    (koszulTable B).det ≠ 0 := by
  have hrow (i : Fin (l+1)) (hi : i ≠ 0) : i.castSucc ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    exact hi (Fin.ext hv)
  have hcol (j : Fin (l+1)) (hj : j ≠ Fin.last l) : j.rev.castSucc ≠ 0 := by
    intro h
    have hz := congrArg Fin.val h
    simp only [Fin.coe_castSucc,Fin.val_rev,Fin.val_zero] at hz
    apply hj
    apply Fin.ext
    rw [Fin.val_last]
    omega
  have hpair (u : Fin (l+2)) (hu : u ≠ 0) (i j : Fin (l+1))
      (hij : i ≠ 0 ∨ j ≠ Fin.last l) :
      koszulSlice B u i j = if u.val+i.val+j.rev.val=l+1 then 1 else 0 := by
    refine hb u i.castSucc j.rev.castSucc ?_
    exact hij.elim (fun hi => .inl ⟨hu,hrow i hi⟩) (fun hj => .inr (.inl ⟨hu,hcol j hj⟩))
  have htwo : (2 : Fin (l+2)).val = 2 := by
    change 2 % (l+2) = 2
    exact Nat.mod_eq_of_lt (by omega)
  refine koszul_minor_unit hl (koszulSlice B 0) (koszulSlice B 1) (koszulSlice B 2) ?_ ?_ ?_
  · intro i j hi hj
    change B 0 i.castSucc j.rev.castSucc = _
    rw [hb _ _ _ (.inr (.inr ⟨hrow i hi,hcol j hj⟩)),Fin.val_zero,
      Fin.coe_castSucc,Fin.coe_castSucc,Fin.val_rev]
    exact if_congr (by omega) rfl rfl
  · intro i j hij
    rw [hpair 1 (by simp) i j hij,Fin.val_one,Fin.val_rev]
    exact if_congr (by omega) rfl rfl
  · intro i j hij
    have hne : (2 : Fin (l+2)) ≠ 0 := by
      intro h
      rw [h,Fin.val_zero] at htwo
      omega
    rw [hpair 2 hne i j hij,htwo,Fin.val_rev]
    exact if_congr (by omega) rfl rfl

/-- No information on the coordinate axes is needed. -/
theorem koszul_pattern (hl : 2 ≤ l) (d : K) (hd : d ≠ 0)
    (B : Fin (l+2) → Fin (l+2) → Fin (l+2) → K)
    (hb : ∀ i j k, (i ≠ 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ k ≠ 0) ∨ (j ≠ 0 ∧ k ≠ 0) →
      B i j k = d * (if i.val+j.val+k.val=l+1 then 1 else 0)) :
    (koszulTable B).det ≠ 0 := by
  have hu : (koszulTable (d⁻¹ • B)).det ≠ 0 := by
    refine koszul_shift hl _ fun i j k h => ?_
    change d⁻¹ * B i j k = _
    rw [hb _ _ _ h,inv_mul_cancel_left₀ hd]
  rw [koszul_table_smul,Matrix.det_smul] at hu
  exact right_ne_zero_of_mul hu

end TongWorld.ArithmeticCuts
