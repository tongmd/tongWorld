import TongWorld.SharpRounding

/-! # Exact residue budget for the split-modulus family -/

namespace TongWorld.ArithmeticCuts

/-- The first admissible residue is −1 at the third multiple of m.
Allowing zero does not change this budget. -/
theorem split_budget (n : ℕ) (allowZero : Bool) :
    roundedBudget (splitMod n) 1 3 (splitTolerance (splitDen n)) allowZero =
      3 * splitMod n - 1 := by
  let m := splitMod n
  let d := splitDen n
  let ε := splitTolerance d
  obtain ⟨hm,hd,_,_,_,_,_,hl,hh⟩ := split_parameters n
  change 2 ≤ m at hm
  change 0 < d at hd
  change d < 3*m-1 at hh
  obtain ⟨he,hu,hE⟩ := split_tolerance_scale hd
  change roundedBudget m 1 3 ε allowZero = 3*m-1
  refine le_antisymm ?_ ?_
  · unfold roundedBudget
    apply Nat.sInf_le
    refine ⟨hd.trans hh,?_,Or.inr (Or.inl ?_)⟩
    · rw [Nat.cast_one,Nat.cast_ofNat,show ε^2 * 3 = 2/(d:ℝ)^2 from hE]
      apply (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (sq_nonneg _)).trans
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hh.le) 2)
    · refine ⟨3,?_⟩
      rw [Nat.cast_sub (by omega : 1 ≤ 3*m)]
      push_cast
      ring
  · let a := roundedBudget m 1 3 ε allowZero
    obtain ⟨ha,haE,hr⟩ := roundedBudget_spec hm (by decide : 0 < 1)
      (by decide : 0 < 3) he allowZero
    have hlo : Real.sqrt (1/3) / ε ≤ (a:ℝ) := by
      rw [div_le_iff₀ he,Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      change ((1:ℕ):ℝ)/(a:ℝ)^2 ≤ ε^2 * ((3:ℕ):ℝ) at haE
      rw [Nat.cast_one,Nat.cast_ofNat,div_le_iff₀ (by positivity)] at haE
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
      exact haE.trans_eq (by ring)
    have hl' : 2*m+1 < a := by exact_mod_cast (hl.trans_eq hu.symm).trans_le hlo
    have aux (b : ℤ) (h : 2*(m:ℤ) < b) (h' : b < 3*(m:ℤ)) (hdv : (m:ℤ) ∣ b) : False := by
      obtain ⟨k,rfl⟩ := hdv
      have hm' : 0 < (m:ℤ) := by omega
      rw [mul_comm (m:ℤ)] at h h'
      have := (mul_lt_mul_iff_of_pos_right hm').mp h
      have := (mul_lt_mul_iff_of_pos_right hm').mp h'
      omega
    change 3*m-1 ≤ a
    apply le_of_not_gt
    intro hlt
    change (m:ℤ) ∣ (a:ℤ)-1 ∨ (m:ℤ) ∣ (a:ℤ)+1 ∨ (allowZero = true ∧ m ∣ a) at hr
    rcases hr with h|h|⟨_,h⟩
    · exact aux _ (by omega) (by omega) h
    · exact aux _ (by omega) (by omega) h
    · exact aux (a:ℤ) (by omega) (by omega) (Int.natCast_dvd_natCast.mpr h)

end TongWorld.ArithmeticCuts
