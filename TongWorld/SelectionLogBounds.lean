import TongWorld.ObserverSelection

/-! # Logarithmic evidence bounds
These are bounds on the actual finite partition functions; positivity is
derived from a contributing term before applying the logarithm. -/
namespace TongWorld
open scoped BigOperators

theorem observer_log_partition_bounds {R : Type*} [Fintype R]
    (s : R → ℝ) (r : R) (N : ℝ) (hN : 0 ≤ N)
    (hmax : ∀ j, s j ≤ s r) :
    N * s r ≤ Real.log (∑ j, Real.exp (N * s j)) ∧
      Real.log (∑ j, Real.exp (N * s j)) ≤
        N * s r + Real.log (Fintype.card R : ℝ) := by
  obtain ⟨hl, hu⟩ := observer_partition_score_bounds s r N hN hmax
  have hZ := lt_of_lt_of_le (Real.exp_pos (N * s r)) hl
  have hn : (0 : ℝ) < Fintype.card R := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨r⟩
  constructor
  · simpa using Real.log_le_log (Real.exp_pos _) hl
  · have h := Real.log_le_log hZ hu
    rw [Real.log_mul hn.ne' (Real.exp_ne_zero _), Real.log_exp] at h
    linarith

theorem prior_log_partition_bounds {R : Type*} [Fintype R]
    (ν s : R → ℝ) (r : R) (N : ℝ)
    (hν : ∀ j, 0 ≤ ν j) (hsum : ∑ j, ν j = 1) (hr : 0 < ν r)
    (hN : 0 ≤ N) (hmax : ∀ j, s j ≤ s r) :
    N * s r + Real.log (ν r) ≤ Real.log (∑ j, ν j * Real.exp (N * s j)) ∧
      Real.log (∑ j, ν j * Real.exp (N * s j)) ≤ N * s r := by
  obtain ⟨hl, hu⟩ := prior_weighted_partition_bounds ν s r N hν hsum hN hmax
  have hterm := mul_pos hr (Real.exp_pos (N * s r))
  constructor
  · have h := Real.log_le_log hterm hl
    rw [Real.log_mul hr.ne' (Real.exp_ne_zero _), Real.log_exp] at h
    linarith
  · simpa using Real.log_le_log (lt_of_lt_of_le hterm hl) hu

end TongWorld
