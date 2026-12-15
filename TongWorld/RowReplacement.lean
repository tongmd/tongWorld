import TongWorld.ManyCost

/-! # Replacing an erroneous row by a zero coefficient -/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Keep the magnitude of a diagonal numerator on a row with no
off-diagonal error. Values beyond twice d are more expensive than zero. -/
def rowCoefficient (d : ℕ) (F : Matrix I I ℤ) (i : I) : ℕ :=
  if (∀ j, i ≠ j → F i j = 0) ∧ ((d:ℤ)-F i i).natAbs ≤ 2*d then
    ((d:ℤ)-F i i).natAbs else 0

theorem row_coefficient_bound (d : ℕ) (F : Matrix I I ℤ) (i : I) :
    rowCoefficient d F i ≤ 2*d := by
  unfold rowCoefficient
  split
  next h => exact h.2
  · exact Nat.zero_le _

theorem row_coefficient_support (d b : ℕ) (F : Matrix I I ℤ) :
    (Finset.univ.filter fun i => ¬ b ∣ rowCoefficient d F i) ⊆
      Finset.univ.filter fun i =>
        (∀ j, i ≠ j → F i j = 0) ∧ ¬ b ∣ ((d:ℤ)-F i i).natAbs := by
  intro i hi
  have hx := (Finset.mem_filter.mp hi).2
  unfold rowCoefficient at hx
  split at hx
  next h => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,hx⟩
  next => exact (hx (dvd_zero _)).elim

private theorem row_coefficient_cost (d : ℕ) (F : Matrix I I ℤ) (i : I) :
    ((d:ℝ)-rowCoefficient d F i)^2 ≤ (F i i:ℝ)^2 +
      (d:ℝ)^2*((∑ j, (F i j:ℝ)^2) - (F i i:ℝ)^2) := by
  have hdiag : (F i i:ℝ)^2 ≤ ∑ j, (F i j:ℝ)^2 :=
    Finset.single_le_sum (f := fun j => (F i j:ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hnon := mul_nonneg (sq_nonneg (d:ℝ)) (sub_nonneg.mpr hdiag)
  unfold rowCoefficient
  split
  · rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast]
    apply le_add_of_le_of_nonneg _ hnon
    nlinarith only [sq_abs ((d:ℝ) - F i i),
      mul_le_mul_of_nonneg_left (le_abs_self ((d:ℝ)-F i i)) (Nat.cast_nonneg d)]
  next h =>
    simp only [Nat.cast_zero,sub_zero]
    by_cases hr : ∀ j, i ≠ j → F i j = 0
    · have ht : 2*d < ((d:ℤ)-F i i).natAbs := lt_of_not_ge fun h' => h ⟨hr,h'⟩
      have hle : (d:ℤ) ≤ |F i i| := by
        have := le_abs_self (F i i)
        have := neg_le_abs (F i i)
        omega
      have hle' : (d:ℝ) ≤ |(F i i:ℝ)| := by exact_mod_cast hle
      apply le_add_of_le_of_nonneg _ hnon
      exact (pow_le_pow_left₀ (Nat.cast_nonneg d) hle' 2).trans_eq (sq_abs _)
    push_neg at hr
    obtain ⟨j,hij,hj⟩ := hr
    have hu : 1 ≤ (F i j:ℝ)^2 := by
      rw [one_le_sq_iff_one_le_abs]
      exact_mod_cast Int.one_le_abs hj
    have hoff : 1 ≤ ∑ k ∈ Finset.univ.erase i, (F i k:ℝ)^2 :=
      hu.trans (Finset.single_le_sum (f := fun k => (F i k:ℝ)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩))
    rw [← Finset.add_sum_erase Finset.univ (fun k => (F i k:ℝ)^2) (Finset.mem_univ i),
      add_sub_cancel_left]
    exact le_add_of_nonneg_of_le (sq_nonneg _) (le_mul_of_one_le_right (sq_nonneg _) hoff)

theorem row_replacement (d : ℕ) (F : Matrix I I ℤ) :
    (∑ i, ((d:ℝ)-rowCoefficient d F i)^2) ≤
      (∑ i, (F i i:ℝ)^2) + (d:ℝ)^2*((∑ i, ∑ j, (F i j:ℝ)^2) - ∑ i, (F i i:ℝ)^2) := by
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => row_coefficient_cost d F i)

end TongWorld.ArithmeticCuts
end
