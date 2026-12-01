import TongWorld.MatrixFieldCalculus
import TongWorld.LeviCivitaConnection
import TongWorld.PalatiniVariation

/-! # Matrix form of metric compatibility and the metric-volume gradient -/
namespace TongWorld
open scoped BigOperators Matrix

noncomputable def connectionMatrix {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k : Fin n) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun a b => leviCivitaConnection g a k b x

noncomputable def metricVolume {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (g : (Fin n → ℝ) → Matrix I I ℝ) (sign : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (sign * (g x).det)

theorem metric_compatible_matrix {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hdet : ∀ x, (g x).det ≠ 0) (hsym : ∀ x i j, g x i j = g x j i)
    (k : Fin n) (x : Fin n → ℝ) :
    matrixPartial g k x = (connectionMatrix g k x)ᵀ * g x + g x * connectionMatrix g k x := by
  ext i j
  rw [matrixPartial, leviCivita_metric_compatible g hdet hsym i j k x]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, connectionMatrix]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [hsym x d j]
  ring

theorem inverse_metric_compatible_matrix {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hg : ∀ i j, ContDiff ℝ 1 (fun y => g y i j))
    (hdet : ∀ x, (g x).det ≠ 0) (hsym : ∀ x i j, g x i j = g x j i)
    (k : Fin n) (x : Fin n → ℝ) :
    matrixPartial (fun y => (g y)⁻¹) k x =
      -(connectionMatrix g k x * (g x)⁻¹ + (g x)⁻¹ * (connectionMatrix g k x)ᵀ) := by
  rw [matrixPartial_inv g hg hdet, metric_compatible_matrix g hdet hsym]
  have h₁ := Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x))
  have h₂ := Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x))
  calc
    _ = -((g x)⁻¹ * (connectionMatrix g k x)ᵀ * (g x * (g x)⁻¹) +
        ((g x)⁻¹ * g x) * connectionMatrix g k x * (g x)⁻¹) := by noncomm_ring
    _ = _ := by rw [h₁, h₂, Matrix.mul_one, Matrix.one_mul]; abel

theorem metric_volume_contDiff {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (g : (Fin n → ℝ) → Matrix I I ℝ) (sign : ℝ)
    (hg : ∀ i j, ContDiff ℝ 1 (fun y => g y i j)) (hpos : ∀ x, 0 < sign * (g x).det) :
    ContDiff ℝ 1 (metricVolume g sign) :=
  (contDiff_const.mul (matrix_det_field_contDiff 1 g hg)).sqrt (fun x => (hpos x).ne')

theorem metric_volume_partialD {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (g : (Fin n → ℝ) → Matrix I I ℝ) (sign : ℝ)
    (hg : ∀ i j, ContDiff ℝ 1 (fun y => g y i j)) (hpos : ∀ x, 0 < sign * (g x).det)
    (k : Fin n) (x : Fin n → ℝ) :
    partialD (metricVolume g sign) k x = metricVolume g sign x / 2 *
      Matrix.trace ((g x)⁻¹ * matrixPartial g k x) := by
  rw [← coordinateDeriv_eq_partialD (metricVolume g sign)
    ((metric_volume_contDiff g sign hg hpos).differentiable (by norm_num))]
  exact (metric_volume_coordinate_derivative g
    (fun i j => (hg i j).differentiable (by norm_num)) sign k x (hpos x)).deriv

/-- The gradient of the actual metric volume equals the trace of its
constructed Levi–Civita connection times the volume. -/
theorem metric_volume_connection_trace {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (sign : ℝ)
    (hg : ∀ i j, ContDiff ℝ 1 (fun y => g y i j))
    (hpos : ∀ x, 0 < sign * (g x).det) (hsym : ∀ x i j, g x i j = g x j i)
    (k : Fin n) (x : Fin n → ℝ) :
    partialD (metricVolume g sign) k x = metricVolume g sign x * Matrix.trace (connectionMatrix g k x) := by
  have hdet : ∀ x, (g x).det ≠ 0 := by
    intro x hz
    have hp := hpos x
    rw [hz, mul_zero] at hp
    exact lt_irrefl 0 hp
  rw [metric_volume_partialD g sign hg hpos, metric_compatible_matrix g hdet hsym,
    Matrix.mul_add, Matrix.trace_add]
  have h₁ := Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x))
  have h₂ := Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x))
  rw [← Matrix.mul_assoc (g x)⁻¹ (connectionMatrix g k x)ᵀ (g x), Matrix.trace_mul_cycle,
    h₁, Matrix.one_mul, Matrix.trace_transpose,
    ← Matrix.mul_assoc (g x)⁻¹ (g x), h₂, Matrix.one_mul]
  ring

/-- The ordinary divergence of a volume-weighted vector equals the volume
times its Levi–Civita covariant divergence. -/
theorem metric_weighted_divergence {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (sign : ℝ)
    (hg : ∀ i j, ContDiff ℝ 1 (fun y => g y i j))
    (hpos : ∀ x, 0 < sign * (g x).det) (hsym : ∀ x i j, g x i j = g x j i)
    (V : Fin n → (Fin n → ℝ) → ℝ) (hV : ∀ i, Differentiable ℝ (V i))
    (x : Fin n → ℝ) :
    (∑ k, partialD (fun y => metricVolume g sign y * V k y) k x) =
      metricVolume g sign x * (∑ k, (partialD (V k) k x +
        ∑ l, leviCivitaConnection g k k l x * V l x)) := by
  have htrace : (∑ k, Matrix.trace (connectionMatrix g k x) * V k x) =
      ∑ k, ∑ l, leviCivitaConnection g k k l x * V l x := by
    simp only [Matrix.trace, Matrix.diag, connectionMatrix, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [leviCivita_torsion_free g hsym k l k x]
  have hp (k : Fin n) : partialD (fun y => metricVolume g sign y * V k y) k x =
      metricVolume g sign x * partialD (V k) k x +
        metricVolume g sign x * (Matrix.trace (connectionMatrix g k x) * V k x) := by
    rw [partialD_mul _ _ ((metric_volume_contDiff g sign hg hpos).differentiable (by norm_num)) (hV k),
      metric_volume_connection_trace g sign hg hpos hsym]
    ring
  simp_rw [hp]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htrace,
    Finset.sum_add_distrib, mul_add]

end TongWorld
