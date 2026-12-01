import TongWorld.MetricInverse
import TongWorld.CoordinateBridge

/-! # Smooth matrix fields and their actual coordinate derivatives -/
namespace TongWorld
open scoped BigOperators Matrix ContDiff

noncomputable def matrixPartial {n : ℕ} {I : Type*} (g : (Fin n → ℝ) → Matrix I I ℝ)
    (k : Fin n) (x : Fin n → ℝ) : Matrix I I ℝ := fun i j => partialD (fun y => g y i j) k x

theorem matrix_field_coordinate_hasDerivAt {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (g : (Fin n → ℝ) → Matrix I I ℝ)
    (hg : ∀ i j, Differentiable ℝ (fun y => g y i j)) (k : Fin n) (x : Fin n → ℝ) :
    HasDerivAt (fun r => g (Function.update x k r)) (matrixPartial g k x) (x k) := by
  have hc : HasDerivAt (fun r : ℝ => Function.update x k r) (Pi.single k 1) (x k) := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hj : j = k
    · subst j
      simpa using hasDerivAt_id (x k)
    · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using hasDerivAt_const (x k) (x j)
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hd := ((hg i j (Function.update x k (x k))).hasFDerivAt).comp_hasDerivAt (x k) hc
  simpa only [matrixPartial, partialD, Function.comp_apply, Function.update_eq_self] using hd

theorem matrix_det_field_contDiff {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [DecidableEq I] (k : WithTop ℕ∞) (g : E → Matrix I I ℝ)
    (hg : ∀ i j, ContDiff ℝ k (fun y => g y i j)) : ContDiff ℝ k (fun y => (g y).det) := by
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  exact contDiff_const.mul (contDiff_prod (fun i _ => hg (σ i) i))

theorem matrix_inv_field_contDiff {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [DecidableEq I] (k : WithTop ℕ∞) (g : E → Matrix I I ℝ)
    (hg : ∀ i j, ContDiff ℝ k (fun y => g y i j)) (hdet : ∀ y, (g y).det ≠ 0) :
    ∀ i j, ContDiff ℝ k (fun y => ((g y)⁻¹) i j) := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  apply ((matrix_det_field_contDiff k g hg).inv hdet).mul
  simp only [Matrix.adjugate_apply]
  apply matrix_det_field_contDiff k (fun y => (g y).updateRow j (Pi.single i (1 : ℝ)))
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simpa [Matrix.updateRow, Function.update_of_ne ha] using hg a b

theorem matrixPartial_inv {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (g : (Fin n → ℝ) → Matrix I I ℝ)
    (hg : ∀ i j, ContDiff ℝ 1 (fun y => g y i j)) (hdet : ∀ y, (g y).det ≠ 0)
    (k : Fin n) (x : Fin n → ℝ) :
    matrixPartial (fun y => (g y)⁻¹) k x = -(g x)⁻¹ * matrixPartial g k x * (g x)⁻¹ := by
  letI : NormedAddCommGroup (Matrix I I ℝ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (Matrix I I ℝ) := Matrix.normedSpace
  have hd := matrix_field_coordinate_hasDerivAt g
    (fun i j => (hg i j).differentiable (by norm_num)) k x
  have hi := matrix_inv_hasDerivAt (fun r => g (Function.update x k r)) (matrixPartial g k x) (x k) hd
    (by simpa using hdet x)
  have hu := matrix_field_coordinate_hasDerivAt (fun y => (g y)⁻¹)
    (fun i j => (matrix_inv_field_contDiff 1 g hg hdet i j).differentiable (by norm_num)) k x
  simpa only [Function.update_eq_self] using hu.unique hi

/-- Actual coordinate derivative of a fixed-sign metric volume. -/
theorem metric_volume_coordinate_derivative {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (g : (Fin n → ℝ) → Matrix I I ℝ)
    (hg : ∀ i j, Differentiable ℝ (fun y => g y i j)) (sign : ℝ)
    (k : Fin n) (x : Fin n → ℝ) (hpos : 0 < sign * (g x).det) :
    HasDerivAt (fun r => Real.sqrt (sign * (g (Function.update x k r)).det))
      (Real.sqrt (sign * (g x).det) / 2 * Matrix.trace ((g x)⁻¹ * matrixPartial g k x)) (x k) := by
  simpa only [Function.update_eq_self] using metric_volume_hasDerivAt
    (fun r => g (Function.update x k r)) (matrixPartial g k x) (x k) sign
      (matrix_field_coordinate_hasDerivAt g hg k x) (by simpa using hpos)

end TongWorld
