import TongWorld.ClassicalFields
import Mathlib.Analysis.Calculus.Deriv.Prod
import TongWorld.MultidimensionalFields

/-! # Agreement of coordinate-restriction and Frechet partial derivatives

This connects the field-equation calculus to the derivatives used in the
Fisher and Maxwell variational integrals. -/
namespace TongWorld
open scoped BigOperators

theorem coordinateDeriv_eq_partialD {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (i : Fin n) (x : Fin n → ℝ) :
    coordinateDeriv f i x = partialD f i x := by
  have hc : HasDerivAt (fun r : ℝ => Function.update x i r) (Pi.single i 1) (x i) := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hasDerivAt_id (x i)
    · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using hasDerivAt_const (x i) (x j)
  have hd := ((hf (Function.update x i (x i))).hasFDerivAt).comp_hasDerivAt (x i) hc
  simpa only [coordinateDeriv, partialD, Function.comp_apply, Function.update_eq_self] using hd.deriv

theorem coordinateDeriv₂_eq_partialD₂ {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (i : Fin n) (x : Fin n → ℝ) :
    coordinateDeriv₂ f i x = partialD (partialD f i) i x := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have he : deriv (fun r => f (Function.update x i r)) =
      fun r => partialD f i (Function.update x i r) := by
    funext r
    simpa only [coordinateDeriv, Function.update_idem, Function.update_self] using
      coordinateDeriv_eq_partialD f hdiff i (Function.update x i r)
  unfold coordinateDeriv₂
  rw [he]
  exact coordinateDeriv_eq_partialD (partialD f i)
    ((contDiff_partialD f hf i).differentiable (by norm_num)) i x

theorem spatialLaplacian_eq_frechet_trace {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (x : Fin n → ℝ) :
    spatialLaplacian f x = ∑ i, partialD (partialD f i) i x := by
  unfold spatialLaplacian
  simp_rw [coordinateDeriv₂_eq_partialD₂ f hf]

end TongWorld
