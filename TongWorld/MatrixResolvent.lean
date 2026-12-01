import TongWorld.GaussianAnalysis
import TongWorld.PhysicalConsequences
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # The actual matrix heat resolvent

The matrix exponential is mathlib's convergent exponential series. Orthogonal
diagonalization is proved for the input matrix; integrating its finitely many
spectral modes gives its nonsingular inverse entry by entry. -/
namespace TongWorld
open Matrix MeasureTheory
open scoped BigOperators

theorem matrix_inverse_spectral {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) :
    A⁻¹ = (hA.isHermitian.eigenvectorUnitary : Matrix I I ℝ) *
      Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i)⁻¹) *
        star (hA.isHermitian.eigenvectorUnitary : Matrix I I ℝ) := by
  let U : Matrix I I ℝ := hA.isHermitian.eigenvectorUnitary
  have hu : star U * U = 1 := unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hu' : U * star U = 1 := unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hs : A = U * diagonal hA.isHermitian.eigenvalues * star U := by
    simpa [U] using hA.isHermitian.spectral_theorem
  change A⁻¹ = U * diagonal _ * star U
  apply Matrix.inv_eq_right_inv
  conv_lhs => arg 1; rw [hs]
  calc
    (U * diagonal hA.isHermitian.eigenvalues * star U) *
        (U * diagonal (fun i => (hA.isHermitian.eigenvalues i)⁻¹) * star U) =
      U * (diagonal hA.isHermitian.eigenvalues *
        ((star U * U) * diagonal (fun i => (hA.isHermitian.eigenvalues i)⁻¹))) * star U := by
          noncomm_ring
    _ = 1 := by
      rw [hu, one_mul, Matrix.diagonal_mul_diagonal]
      have he : (fun i => hA.isHermitian.eigenvalues i * (hA.isHermitian.eigenvalues i)⁻¹) =
          fun _ => (1 : ℝ) := by
        funext i
        exact mul_inv_cancel₀ (hA.eigenvalues_pos i).ne'
      rw [he, Matrix.diagonal_one, mul_one, hu']

theorem matrix_heat_spectral {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.IsHermitian) (s : ℝ) :
    NormedSpace.exp ℝ ((-s) • A) =
      (hA.eigenvectorUnitary : Matrix I I ℝ) *
        diagonal (fun i => Real.exp (-s * hA.eigenvalues i)) *
          star (hA.eigenvectorUnitary : Matrix I I ℝ) := by
  let U := hA.eigenvectorUnitary
  have hs : (-s) • A = (U : Matrix I I ℝ) *
      diagonal (fun i => -s * hA.eigenvalues i) * star (U : Matrix I I ℝ) := by
    conv_lhs => rw [hA.spectral_theorem]
    simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
    rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
    rfl
  rw [hs]
  have he := Matrix.exp_units_conj ℝ (unitary.toUnits U)
    (diagonal (fun i => -s * hA.eigenvalues i))
  change NormedSpace.exp ℝ ((U : Matrix I I ℝ) * diagonal _ * star (U : Matrix I I ℝ)) =
    (U : Matrix I I ℝ) * NormedSpace.exp ℝ (diagonal _) * star (U : Matrix I I ℝ) at he
  rw [he, Matrix.exp_diagonal, Pi.exp_def]
  simp only [← Real.exp_eq_exp_ℝ, U]

/-- Every entry of the actual SPD heat semigroup is integrable over positive
proper time, and its improper integral equals the corresponding inverse entry. -/
theorem matrix_heat_resolvent {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (i j : I) :
    IntegrableOn (fun s : ℝ => NormedSpace.exp ℝ ((-s) • A) i j) (Set.Ioi 0) ∧
      (∫ s : ℝ in Set.Ioi 0, NormedSpace.exp ℝ ((-s) • A) i j) = A⁻¹ i j := by
  let U : Matrix I I ℝ := hA.isHermitian.eigenvectorUnitary
  have he (s : ℝ) : NormedSpace.exp ℝ ((-s) • A) i j =
      ∑ k, (U i k * Real.exp (-hA.isHermitian.eigenvalues k * s)) * U j k := by
    rw [matrix_heat_spectral A hA.isHermitian s, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
    dsimp [U]
    congr 2
    congr 1
    ring
  have hi (k : I) : IntegrableOn
      (fun s : ℝ => (U i k * Real.exp (-hA.isHermitian.eigenvalues k * s)) * U j k)
      (Set.Ioi 0) :=
    (((positive_mode_resolvent _ (hA.eigenvalues_pos k)).1).const_mul _).mul_const _
  constructor
  · simp_rw [he]
    exact integrable_finset_sum _ (fun k _ => hi k)
  · simp_rw [he]
    rw [integral_finset_sum _ (fun k _ => hi k), matrix_inverse_spectral A hA, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_mul_const, integral_const_mul, (positive_mode_resolvent _ (hA.eigenvalues_pos k)).2]
    simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
    rfl

end TongWorld
