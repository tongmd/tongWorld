import TongWorld.MetricVariation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix

/-! # Derivative of the actual inverse matrix curve

Differentiability is derived from the adjugate/determinant formula. The
inverse derivative is then identified by differentiating the product identity. -/
namespace TongWorld
open Filter
open scoped BigOperators Topology

theorem matrix_updateRow_hasDerivAt {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℝ) (H : Matrix I I ℝ) (t : ℝ) (hA : HasDerivAt A H t)
    (i : I) (v : I → ℝ) :
    HasDerivAt (fun s => (A s).updateRow i v) (H.updateRow i 0) t := by
  apply hasDerivAt_pi.mpr
  intro j
  apply hasDerivAt_pi.mpr
  intro k
  by_cases hj : j = i
  · subst j
    simpa [Matrix.updateRow] using hasDerivAt_const t (v k)
  · simpa [Matrix.updateRow, Function.update_of_ne hj] using
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hA j) k

theorem matrix_inv_differentiableAt {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℝ) (H : Matrix I I ℝ) (t : ℝ)
    (hA : HasDerivAt A H t) (hdet : (A t).det ≠ 0) :
    DifferentiableAt ℝ (fun s => (A s)⁻¹) t := by
  have hd := (matrix_det_hasDerivAt_rows A H t hA).differentiableAt
  apply differentiableAt_pi.mpr
  intro i
  apply differentiableAt_pi.mpr
  intro j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  apply (hd.inv hdet).mul
  simp only [Matrix.adjugate_apply]
  exact (matrix_det_hasDerivAt_rows (fun s => (A s).updateRow j (Pi.single i 1))
    (H.updateRow j 0) t (matrix_updateRow_hasDerivAt A H t hA j (Pi.single i 1))).differentiableAt

theorem matrix_mul_hasDerivAt {I : Type*} [Fintype I] [DecidableEq I]
    (A B : ℝ → Matrix I I ℝ) (H K : Matrix I I ℝ) (t : ℝ)
    (hA : HasDerivAt A H t) (hB : HasDerivAt B K t) :
    HasDerivAt (fun s => A s * B s) (H * B t + A t * K) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hd := HasDerivAt.sum (u := Finset.univ) (fun k _ =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) k).mul
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hB k) j))
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hd

/-- Actual derivative of a nonsingular matrix inverse, with no derivative
formula or differentiability of inversion supplied as a premise. -/
theorem matrix_inv_hasDerivAt {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℝ) (H : Matrix I I ℝ) (t : ℝ)
    (hA : HasDerivAt A H t) (hdet : (A t).det ≠ 0) :
    HasDerivAt (fun s => (A s)⁻¹) (-(A t)⁻¹ * H * (A t)⁻¹) t := by
  letI : NormedAddCommGroup (Matrix I I ℝ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (Matrix I I ℝ) := Matrix.normedSpace
  let B : ℝ → Matrix I I ℝ := fun s => (A s)⁻¹
  let K := deriv B t
  have hB : HasDerivAt B K t := by
    exact DifferentiableAt.hasDerivAt (𝕜 := ℝ) (f := B) (x := t)
      (matrix_inv_differentiableAt A H t hA hdet)
  have hp := matrix_mul_hasDerivAt A B H K t hA hB
  have he : (fun s => A s * B s) =ᶠ[𝓝 t] (fun _ => 1) := by
    filter_upwards [(matrix_det_hasDerivAt_rows A H t hA).continuousAt.eventually_ne hdet] with s hs
    exact Matrix.mul_nonsing_inv (A s) (isUnit_iff_ne_zero.mpr hs)
  have hz : H * B t + A t * K = 0 := hp.unique ((hasDerivAt_const t (1 : Matrix I I ℝ)).congr_of_eventuallyEq he)
  have hc := congrArg (fun M : Matrix I I ℝ => (A t)⁻¹ * M) hz
  dsimp only at hc
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul (A t) (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mul, Matrix.mul_zero] at hc
  have hK : K = -(A t)⁻¹ * H * (A t)⁻¹ := by
    simp only [neg_mul]
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [B, Matrix.mul_assoc, neg_mul, neg_neg] using (add_comm _ _).trans hc
  rw [hK] at hB
  exact hB

end TongWorld
