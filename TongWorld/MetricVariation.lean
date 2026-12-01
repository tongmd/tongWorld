import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! # Actual determinant and metric-volume derivatives

The determinant derivative is obtained from the continuous multilinear map in
matrix rows. Jacobi's formula is then proved by Cramer's rule. Both Riemannian
and fixed-sign Lorentzian volume densities are differentiated as actual curves. -/
namespace TongWorld
open scoped BigOperators

noncomputable def determinantMultilinear {I : Type*} [Fintype I] [DecidableEq I] :
    ContinuousMultilinearMap ℝ (fun _ : I => I → ℝ) ℝ :=
  { Matrix.detRowAlternating.toMultilinearMap with
    cont := continuous_id.matrix_det }

/-- Differential of the determinant along any differentiable matrix curve,
including singular matrices. -/
theorem matrix_det_hasDerivAt_rows {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℝ) (H : Matrix I I ℝ) (t : ℝ) (hA : HasDerivAt A H t) :
    HasDerivAt (fun s => (A s).det) (∑ i, ((A t).updateRow i (H i)).det) t := by
  have hd := ((determinantMultilinear (I := I)).hasFDerivAt (A t)).comp_hasDerivAt t hA
  simpa only [ContinuousMultilinearMap.linearDeriv_apply, determinantMultilinear,
    Function.comp_apply, Matrix.det, Matrix.updateRow] using hd

/-- Jacobi's determinant formula with an actual nonsingular matrix inverse. -/
theorem matrix_det_hasDerivAt {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℝ) (H : Matrix I I ℝ) (t : ℝ)
    (hA : HasDerivAt A H t) (hdet : (A t).det ≠ 0) :
    HasDerivAt (fun s => (A s).det) ((A t).det * Matrix.trace ((A t)⁻¹ * H)) t := by
  have hr (i : I) : ((A t).updateRow i (H i)).det =
      (A t).det * ((H * (A t)⁻¹) i i) := by
    rw [← Matrix.cramer_transpose_apply,
      ← Matrix.det_smul_inv_vecMul_eq_cramer_transpose (A t) (H i) (isUnit_iff_ne_zero.mpr hdet)]
    simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  have hd := matrix_det_hasDerivAt_rows A H t hA
  simp_rw [hr] at hd
  rw [← Finset.mul_sum] at hd
  change HasDerivAt (fun s => (A s).det) ((A t).det * Matrix.trace (H * (A t)⁻¹)) t at hd
  rw [Matrix.trace_mul_comm H] at hd
  exact hd

/-- First variation of the actual signed metric-volume density. Choosing
`sign = 1` yields sqrt(det g); choosing `sign = -1` yields sqrt(-det g).
The positivity hypothesis specifies a nondegenerate fixed-sign metric patch. -/
theorem metric_volume_hasDerivAt {I : Type*} [Fintype I] [DecidableEq I]
    (g : ℝ → Matrix I I ℝ) (h : Matrix I I ℝ) (t sign : ℝ)
    (hg : HasDerivAt g h t) (hpos : 0 < sign * (g t).det) :
    HasDerivAt (fun s => Real.sqrt (sign * (g s).det))
      (Real.sqrt (sign * (g t).det) / 2 * Matrix.trace ((g t)⁻¹ * h)) t := by
  have hdet : (g t).det ≠ 0 := by intro hz; rw [hz, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hd := ((matrix_det_hasDerivAt g h t hg hdet).const_mul sign).sqrt hpos.ne'
  convert hd using 1
  have hs : Real.sqrt (sign * (g t).det) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have he := Real.sq_sqrt hpos.le
  field_simp (discharger := simp_all) [hs]
  linear_combination 2 * Matrix.trace ((g t)⁻¹ * h) * he

/-- Differentiating the Gaussian log determinant produces the actual trace
of the precision inverse times its perturbation. -/
theorem gaussian_logdet_hasDerivAt {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℝ) (H : Matrix I I ℝ) (t : ℝ)
    (hA : HasDerivAt A H t) (hdet : (A t).det ≠ 0) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * Real.log (A s).det)
      ((1 / 2 : ℝ) * Matrix.trace ((A t)⁻¹ * H)) t := by
  have hd := ((matrix_det_hasDerivAt A H t hA hdet).log hdet).const_mul (1/2 : ℝ)
  convert hd using 1
  field_simp [hdet]

set_option maxHeartbeats 600000 in
/-- Variation of the volume with respect to the contravariant metric. The
negative sign is derived by differentiating the reciprocal determinant. -/
theorem inverse_metric_volume_hasDerivAt {I : Type*} [Fintype I] [DecidableEq I]
    (g : ℝ → Matrix I I ℝ) (h : Matrix I I ℝ) (t sign : ℝ)
    (hg : HasDerivAt g h t) (hdet : (g t).det ≠ 0)
    (hpos : 0 < sign / (g t).det) :
    HasDerivAt (fun s => Real.sqrt (sign * ((g s)⁻¹).det))
      (-Real.sqrt (sign * ((g t)⁻¹).det) / 2 * Matrix.trace ((g t)⁻¹ * h)) t := by
  have hd := (((matrix_det_hasDerivAt g h t hg hdet).inv hdet).const_mul sign).sqrt
    (by simpa only [div_eq_mul_inv] using hpos.ne')
  simp only [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  convert hd using 1
  have hs : Real.sqrt (sign * ((g t).det)⁻¹) ≠ 0 :=
    (Real.sqrt_pos.2 (by simpa only [div_eq_mul_inv] using hpos)).ne'
  have he : Real.sqrt (sign * ((g t).det)⁻¹)^2 = sign / (g t).det := by
    simpa only [div_eq_mul_inv] using Real.sq_sqrt hpos.le
  have halg (d z v c : ℝ) (hd : d ≠ 0) (hz : z ≠ 0) (he : z^2*d = c) :
      -z/2*v = c*(-(d*v)/d^2)/(2*z) := by
    rw [← he]
    field_simp (discharger := simp_all) [hd, hz]
    ring
  apply halg _ _ _ _ hdet hs
  rw [← div_eq_mul_inv] at he ⊢
  exact (eq_div_iff hdet).mp he

end TongWorld
