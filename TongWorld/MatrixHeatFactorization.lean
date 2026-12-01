import TongWorld.MatrixResolvent

/-! # The scalar killing factor in the actual graph heat semigroup -/
namespace TongWorld
open Matrix MeasureTheory

private theorem matrix_exp_scalar {I : Type*} [Fintype I] [DecidableEq I] (a : ℝ) :
    NormedSpace.exp ℝ (a • (1 : Matrix I I ℝ)) = Real.exp a • 1 := by
  have hd (c : ℝ) : c • (1 : Matrix I I ℝ) = diagonal (fun _ => c) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.one_apply, diagonal_apply, h]
  rw [hd, Matrix.exp_diagonal, Pi.exp_def, hd]
  simp only [← Real.exp_eq_exp_ℝ]

/-- Factorization is an identity of actual convergent matrix exponentials.
No simultaneous-diagonalization or factorization premise is supplied. -/
theorem matrix_heat_killing_factor {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (α β s : ℝ) :
    NormedSpace.exp ℝ ((-s) • (α • (1 : Matrix I I ℝ) + β • L)) =
      Real.exp (-s*α) • NormedSpace.exp ℝ ((-s*β) • L) := by
  rw [smul_add, smul_smul, smul_smul]
  have hc : Commute ((-s*α) • (1 : Matrix I I ℝ)) ((-s*β) • L) :=
    ((Commute.one_left L).smul_left (-s*α)).smul_right (-s*β)
  rw [Matrix.exp_add_of_commute ℝ _ _ hc, matrix_exp_scalar, smul_mul_assoc, one_mul]

/-- The graph covariance is the improper integral of killed graph diffusion,
with integrability inherited from positive precision. -/
theorem graph_killed_heat_resolvent {I : Type*} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (α β : ℝ)
    (hα : 0 < α) (hβ : 0 ≤ β) (i j : I) :
    IntegrableOn (fun s : ℝ => Real.exp (-s*α) *
      NormedSpace.exp ℝ ((-s*β) • G.lapMatrix ℝ) i j) (Set.Ioi 0) ∧
    (∫ s : ℝ in Set.Ioi 0, Real.exp (-s*α) *
      NormedSpace.exp ℝ ((-s*β) • G.lapMatrix ℝ) i j) = (graphPrecision G α β)⁻¹ i j := by
  have he (s : ℝ) : NormedSpace.exp ℝ ((-s) • graphPrecision G α β) i j =
      Real.exp (-s*α) * NormedSpace.exp ℝ ((-s*β) • G.lapMatrix ℝ) i j := by
    have hd : diagonal (fun _ : I => α) = α • (1 : Matrix I I ℝ) := by
      ext k l
      by_cases h : k=l <;> simp [Matrix.one_apply, diagonal_apply, h]
    rw [graphPrecision, hd, matrix_heat_killing_factor]
    rfl
  simpa only [he] using matrix_heat_resolvent (graphPrecision G α β)
    (graph_precision_and_inverse_positive G α β hα hβ).1 i j

end TongWorld
