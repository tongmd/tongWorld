import TongWorld.ResidueRank

/-! # A rank certificate for residuals with isolated off-diagonal errors -/

namespace TongWorld.ArithmeticCuts

/-- A nonzero off-diagonal error may be eliminated using the corresponding
error-free row. The resulting integral row operations turn the numerator
into a scalar matrix modulo the correction modulus. -/
theorem residual_rank {I : Type*} [Fintype I] [DecidableEq I] {m d : ℕ} {a : ℤ}
    (hm : 2 ≤ m) (hd : 0 < d) (hb : ¬ (m:ℤ) ∣ a)
    (F G : Matrix I I ℤ) (Z : Matrix I I ℝ)
    (h : ∀ i j, Z i j + (m:ℝ) * G i j + (F i j:ℝ)/d = (1 : Matrix I I ℝ) i j)
    (hk : ∀ i, ∃ k : ℤ, k * ((d:ℤ) - F i i) = a * d)
    (hoff : ∀ i j, i ≠ j → F i j ≠ 0 → (d:ℤ) ∣ a ∧ F i i = 0 ∧ ∀ l, F j l = 0) :
    Z.rank = Fintype.card I := by
  choose k hk using hk
  let W : Matrix I I ℤ := Matrix.of fun i j =>
    if i = j then k i else (a / (d:ℤ)) * F i j
  have hWF (i j : I) : (W * F) i j = k i * F i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [W]
    · intro t _ hti
      by_cases ht : F i t = 0
      · simp [W, Ne.symm hti, ht]
      · rw [(hoff i t (Ne.symm hti) ht).2.2 j, mul_zero]
    · simp
  have hW (i j : I) : W i j * d - (W * F) i j =
      a * (1 : Matrix I I ℤ) i j * d := by
    rw [hWF, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simpa [W, mul_sub] using hk i
    rw [if_neg hij, mul_zero, zero_mul, sub_eq_zero]
    change (if i = j then k i else (a / (d:ℤ)) * F i j) * d = _
    rw [if_neg hij]
    by_cases ht : F i j = 0
    · simp [ht]
    obtain ⟨hdiv, hi, _⟩ := hoff i j hij ht
    have hki : k i = a := by
      apply mul_right_cancel₀ (by positivity : (d:ℤ) ≠ 0)
      simpa [hi] using hk i
    rw [hki, mul_right_comm, Int.ediv_mul_cancel hdiv]
  let D := (Int.castRingHom ℝ).mapMatrix W
  have hB (i j : I) : (D * Z) i j =
      (a:ℝ) * (1 : Matrix I I ℝ) i j - (m:ℝ) * (W * G) i j := by
    rw [eq_sub_iff_add_eq]
    calc
      _ = (D * (1 : Matrix I I ℝ)) i j - ((W * F) i j:ℝ) / d := by
        simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
          Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro t _
        change (W i t:ℝ) * Z t j + _ = (W i t:ℝ) * _ - _
        linear_combination (W i t:ℝ) * h t j
      _ = _ := by
        rw [Matrix.mul_one]
        apply mul_right_cancel₀ (by positivity : (d:ℝ) ≠ 0)
        rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
        have hw := congrArg (Int.cast : ℤ → ℝ) (hW i j)
        simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Matrix.one_apply,
          apply_ite Int.cast, Int.cast_one, Int.cast_zero] using hw
  have hr := residue_rank hm hb (W * G) (D * Z) hB
  exact le_antisymm (Matrix.rank_le_card_width Z) (hr ▸ Matrix.rank_mul_le_right _ _)

end TongWorld.ArithmeticCuts
