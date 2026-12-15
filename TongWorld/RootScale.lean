import TongWorld.ManyBudget

/-! # The scale of a two-unit residual on each of K triples -/

namespace TongWorld.ArithmeticCuts

/-- This tolerance permits exactly two squared grid units per triple. -/
noncomputable def rootTolerance (d : ℕ) : ℝ := Real.sqrt (2/3) / d

/-- Below the cut count threshold, the tolerance lies in the middle
branch of the prime profile. Its rounded prediction exceeds half the
modulus, while the scaled error budget is strictly below one. -/
theorem root_scale {d K p : ℕ} (hd : 5 ≤ d) (hk : 0 < K)
    (hks : 2*K < d^2) (hp : 2*d ≤ p) :
    let ε := rootTolerance d
    let u := Real.sqrt ((1:ℝ)/(3*K:ℕ))/ε
    0 < ε ∧ 2 ≤ (d:ℝ)^2 * (ε^2 * 3) ∧ 1 < u ∧ u ≤ (p:ℝ)-1 ∧
      p/2 < manyBudget p 1 (3*K) ε ∧
      ∀ k : ℕ, 0 < k → (k:ℝ)^2 * (ε^2 * (3*K:ℕ)) < (k:ℝ)^2 * 1 := by
  let ε := rootTolerance d
  let u := Real.sqrt ((1:ℝ)/(3*K:ℕ))/ε
  have hd0 : 0 < d := by omega
  have he : 0 < ε := by unfold ε rootTolerance; positivity
  have hu0 : 0 < u := by unfold u; positivity
  have hcost : (d:ℝ)^2 * (ε^2 * 3) = 2 := by
    unfold ε rootTolerance
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    field_simp
    ring
  have hu : u^2 * (2*K) = (d:ℝ)^2 := by
    unfold u ε rootTolerance
    rw [div_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
    push_cast
    field_simp
    ring
  have hlow : 1 < u := by
    have hsq : 1 < u^2 := by
      apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (2:ℝ)*K)
      rw [hu, one_mul]
      exact_mod_cast hks
    nlinarith only [hu0, hsq]
  have hhigh : u ≤ (p:ℝ)-1 := by
    have hsq : u^2 ≤ (d:ℝ)^2 := by
      rw [← hu]
      exact le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast (show 1 ≤ 2*K by omega))
    have hud : u ≤ (d:ℝ) := by nlinarith only [hsq, Nat.cast_nonneg (α := ℝ) d]
    exact hud.trans (le_sub_iff_add_le.mpr (by exact_mod_cast (show d+1 ≤ p by omega)))
  refine ⟨he,hcost.symm.le,hlow,hhigh,?_,?_⟩
  · have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hfrac : (p:ℝ)/2 < (p:ℝ)*u/(u+1) := by
      apply (lt_div_iff₀ (by positivity)).mpr
      linarith only [mul_lt_mul_of_pos_left hlow hp0]
    have hfloor : ((p/2:ℕ):ℝ) ≤ (p:ℝ)/2 := by
      apply (le_div_iff₀ (by norm_num)).mpr
      exact_mod_cast (show p/2*2 ≤ p by omega)
    simp only [manyBudget, Nat.cast_one]
    change p/2 < max 1 ⌈(p:ℝ)*u/(u+1)⌉₊
    exact (Nat.lt_ceil.mpr (hfloor.trans_lt hfrac)).trans_le (le_max_right _ _)
  · intro k hk'
    apply mul_lt_mul_of_pos_left _ (by positivity)
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (d:ℝ))
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc (ε^2), ← mul_assoc, hcost, mul_one]
    exact_mod_cast hks

end TongWorld.ArithmeticCuts
