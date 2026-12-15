import TongWorld.CutIntegral

/-! # Counting two principal blocks against an integral residual -/

namespace TongWorld.ArithmeticCuts

/-- Every remaining index occurs in at least one of the two blocks.
If it occurs only once, its nonzero integral row pays for the missing copy. -/
theorem residual_count {I : Type*} (F : Matrix I I ℤ) (S : Finset I)
    (p q : I → Prop) [DecidablePred p] [DecidablePred q] (hone : ∀ i ∈ S, p i ∨ q i)
    (htwo : ∀ i ∈ S, (∀ j ∈ S, F i j = 0) → p i ∧ q i) :
    2 * (S.card : ℝ) ≤ ((S.filter p).card : ℝ) + ((S.filter q).card : ℝ) +
      ∑ i ∈ S, ∑ j ∈ S, (F i j : ℝ)^2 := by
  have row (i : I) (hi : i ∈ S) : (2:ℝ) ≤
      (if p i then (1:ℝ) else 0) + (if q i then (1:ℝ) else 0) +
      ∑ j ∈ S, (F i j : ℝ)^2 := by
    by_cases h : ∀ j ∈ S, F i j = 0
    · obtain ⟨hp,hq⟩ := htwo i hi h
      rw [if_pos hp,if_pos hq,one_add_one_eq_two]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    push_neg at h
    obtain ⟨j,hj,hij⟩ := h
    have hsum : (1:ℝ) ≤ ∑ j ∈ S, (F i j : ℝ)^2 := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => (F i j:ℝ)^2)
        (fun _ _ => sq_nonneg _) hj)
      rw [one_le_sq_iff_one_le_abs]
      exact_mod_cast Int.one_le_abs hij
    rcases hone i hi with hp|hq
    · rw [if_pos hp]
      split <;> linarith only [hsum]
    · rw [if_pos hq]
      split <;> linarith only [hsum]
  have hsum := Finset.sum_le_sum row
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    ← Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.sum_const] at hsum
  simpa only [nsmul_eq_mul,mul_one,mul_comm (S.card:ℝ)] using hsum

end TongWorld.ArithmeticCuts
