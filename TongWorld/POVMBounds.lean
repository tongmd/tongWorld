import Mathlib

/-! # The overlap bound for an actual finite positive-operator measurement -/
namespace TongWorld
open scoped BigOperators ComplexOrder InnerProductSpace Matrix

section
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

noncomputable def effectForm (A : Matrix n n ℂ) (u v : n → ℂ) : ℂ :=
  dotProduct (star u) (A *ᵥ v)

theorem effectForm_gram (B : Matrix n n ℂ) (u v : n → ℂ) :
    effectForm (B.conjTranspose * B) u v =
      ⟪(WithLp.equiv 2 (n → ℂ)).symm (B *ᵥ u),
        (WithLp.equiv 2 (n → ℂ)).symm (B *ᵥ v)⟫_ℂ := by
  rw [EuclideanSpace.inner_piLp_equiv_symm, dotProduct_comm]
  simp only [effectForm, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul]

/-- Cauchy--Schwarz for a positive effect, proved through its matrix Gram
factorization. Both probabilities are its actual quadratic forms. -/
theorem positive_effect_cauchy_schwarz (A : Matrix n n ℂ) (hA : A.PosSemidef)
    (u v : n → ℂ) :
    ‖effectForm A u v‖ ≤
      Real.sqrt ((effectForm A u u).re * (effectForm A v v).re) := by
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hA
  rw [effectForm_gram, effectForm_gram, effectForm_gram]
  have hu : (⟪(WithLp.equiv 2 (n → ℂ)).symm (B *ᵥ u),
      (WithLp.equiv 2 (n → ℂ)).symm (B *ᵥ u)⟫_ℂ).re =
      ‖(WithLp.equiv 2 (n → ℂ)).symm (B *ᵥ u)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hv : (⟪(WithLp.equiv 2 (n → ℂ)).symm (B *ᵥ v),
      (WithLp.equiv 2 (n → ℂ)).symm (B *ᵥ v)⟫_ℂ).re =
      ‖(WithLp.equiv 2 (n → ℂ)).symm (B *ᵥ v)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hu, hv]
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact norm_inner_le_norm _ _

theorem effectForm_sum_identity (E : ι → Matrix n n ℂ) (hE : ∑ j, E j = 1)
    (u v : n → ℂ) :
    ∑ j, effectForm (E j) u v = dotProduct (star u) v := by
  classical
  have hsum (s : Finset ι) : effectForm (∑ j ∈ s, E j) u v =
      ∑ j ∈ s, effectForm (E j) u v := by
    induction s using Finset.induction_on with
    | empty => simp [effectForm]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      simpa only [effectForm, Matrix.add_mulVec, dotProduct_add] using
        congrArg (fun z => effectForm (E j) u v + z) ih
  rw [← hsum Finset.univ, hE]
  simp [effectForm]

/-- The common-POVM overlap inequality in arbitrary finite dimension, derived
from positive effects and the resolution of the identity. Unit normalization
of u,v is unnecessary for the inequality itself. -/
theorem povm_overlap_bound (E : ι → Matrix n n ℂ)
    (hpos : ∀ j, (E j).PosSemidef) (hsum : ∑ j, E j = 1) (u v : n → ℂ) :
    ‖dotProduct (star u) v‖ ≤
      ∑ j, Real.sqrt ((effectForm (E j) u u).re * (effectForm (E j) v v).re) := by
  rw [← effectForm_sum_identity E hsum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    positive_effect_cauchy_schwarz (E j) (hpos j) u v)

/-- The quantities appearing in the overlap inequality are nonnegative and
sum to the norm squared; hence for a unit signal they really are probabilities. -/
theorem povm_probabilities (E : ι → Matrix n n ℂ)
    (hpos : ∀ j, (E j).PosSemidef) (hsum : ∑ j, E j = 1) (u : n → ℂ)
    (hu : dotProduct (star u) u = 1) :
    (∀ j, 0 ≤ (effectForm (E j) u u).re) ∧
      ∑ j, (effectForm (E j) u u).re = 1 := by
  constructor
  · intro j
    exact (hpos j).re_dotProduct_nonneg u
  · have h := congrArg Complex.re (effectForm_sum_identity E hsum u u)
    simpa [hu] using h

end
end TongWorld
