import TongWorld.BinarySquareBudget

/-! Exact rational checks on the signed square rule. -/
namespace TongWorld.ArithmeticCuts

private theorem certify {m a l : ℕ} {ε : ℝ}
    (hm : 2 ≤ m) (hev : Even m) (he : 0 < ε) (hu : ε*(m:ℝ) ≤ 1/2000)
    (ha : squareBudget m ε a) (hl : ((l:ℝ)*ε)^2 ≤ 3/4)
    (skip : ∀ b : ℕ, l < b → b < a → squareBudget m ε b → False) :
    cyclicMinimum 2 m ε true = a^2 := by
  obtain ⟨b,hb,hmin⟩ := binary_coprime_rounding hm hev he hu
  have hw : squareBudget m ε b := hmin.1
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ht := binary_threshold_lower hp (Nat.cast_pos.mpr hw.1) he hw.2.2
  have hgt : l < b := by
    have hle : (l:ℝ)*ε ≤ Real.sqrt (3/4) := by
      rw [Real.le_sqrt (by positivity) (by norm_num)]
      exact hl
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right (hle.trans_lt ht) he.le)
  have heq : b = a := le_antisymm (hmin.2 ha) (le_of_not_gt (fun h => skip b hgt h hw))
  rw [hb,heq]

theorem binary_at_two : cyclicMinimum 2 2 (1/4000) true = 12006225 := by
  rw [certify (a := 3465) (l := 3464) le_rfl even_two (by norm_num) (by norm_num)
    ⟨by decide,⟨3465,by norm_num,by decide⟩,by norm_num⟩
    (by norm_num) (fun _ h h' _ => by omega)]
  norm_num

/-- The negative root is necessary, and the positive class would overshoot. -/
theorem binary_at_eight :
    cyclicMinimum 2 8 (1/16001) true = 192182769 ∧
      (13863:ℕ)^2 = 192182769 ∧ ¬ (13863:ℕ) ≡ 1 [MOD 8] ∧
      (-13863:ℤ) ≡ 1 [ZMOD 8] := by
  refine ⟨?_,by norm_num,by decide,by decide⟩
  have skip : ∀ b : ℕ, 13857 < b → b < 13863 → squareBudget 8 (1/16001) b → False := by
    rintro b hl hu ⟨_,⟨t,ht,hmod⟩,_⟩
    have h := hmod.symm.dvd
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h'|h' <;> omega
  rw [certify (a := 13863) (l := 13857) (by decide) ⟨4,rfl⟩ (by norm_num) (by norm_num)
    ⟨by decide,⟨-13863,by norm_num,by decide⟩,by norm_num⟩
    (by norm_num) skip]
  norm_num

/-- Congruence of the denominator alone cannot replace the signed root condition. -/
theorem binary_wrong_root :
    (13859:ℕ)^2 ≡ 1 [MOD 8] ∧
    3*(13859:ℝ)^2+8^2 ≤ 4*((13859:ℝ)^2)^2*(1/16001)^2 ∧
    ¬ CyclicFeasible 2 8 (13859^2) (1/16001) := by
  refine ⟨by decide,by norm_num,fun hf => ?_⟩
  obtain ⟨a,ha,_,⟨t,ht,hmod⟩,_⟩ :=
    (binary_coprime_iff (by decide : 2 ≤ 8) ⟨4,rfl⟩ (by decide : 1 < 13859^2)
      (ε := 1/16001) (by norm_num)).mp ⟨hf,by decide⟩
  have ha' : (a:ℤ)^2 = (13859:ℤ)^2 := by exact_mod_cast ha.symm
  have h := hmod.symm.dvd
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans ha') with h'|h' <;> omega

/-- A Pell pair makes the m² corner cost decisive even at small tolerance. -/
theorem binary_corner_cost :
    3*(18817:ℝ)^2 < 4*((18817:ℝ)^2)^2*(1/21728)^2 ∧
    4*((18817:ℝ)^2)^2*(1/21728)^2 < 3*(18817:ℝ)^2 + 2^2 ∧
    cyclicMinimum 2 2 (1/21728) true = 354154761 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  have skip : ∀ b : ℕ, 18816 < b → b < 18819 → squareBudget 2 (1/21728) b → False := by
    rintro b hl hu ⟨_,⟨t,ht,hmod⟩,he⟩
    have h := hmod.symm.dvd
    have heq : b = 18817 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h'|h' <;> omega
    norm_num [heq] at he
  rw [certify (a := 18819) (l := 18816) le_rfl even_two (by norm_num) (by norm_num)
    ⟨by decide,⟨18819,by norm_num,by decide⟩,by norm_num⟩
    (by norm_num) skip]
  norm_num

end TongWorld.ArithmeticCuts
