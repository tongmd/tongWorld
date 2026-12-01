import TongWorld.GaussianAnalysis
import Mathlib.Probability.Moments.MGFAnalytic

/-! # Actual Gaussian moments from the source integral

The moment identities below are Lebesgue integral identities. Differentiation
under the integral is supplied by mathlib's analytic MGF theorem after proving
that every real exponential tilt is integrable. No moment or covariance is
assumed as a premise. -/
namespace TongWorld
open MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators InnerProductSpace Topology

noncomputable def matrixGaussianWeight {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) : Measure (EuclideanSpace ℝ I) :=
  volume.withDensity (fun x => ENNReal.ofReal
    (Real.exp (-⟪x, A.toEuclideanLin x⟫_ℝ / 2)))

theorem integral_matrixGaussianWeight {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (f : EuclideanSpace ℝ I → ℝ) :
    (∫ x, f x ∂matrixGaussianWeight A) =
      ∫ x, Real.exp (-⟪x, A.toEuclideanLin x⟫_ℝ / 2) * f x := by
  have hc : Continuous A.toEuclideanLin := A.toEuclideanLin.continuous_of_finiteDimensional
  unfold matrixGaussianWeight
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem matrix_gaussian_mgf {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (v : EuclideanSpace ℝ I) (t : ℝ) :
    mgf (fun x => ⟪v, x⟫_ℝ) (matrixGaussianWeight A) t =
      Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det) *
        Real.exp (t ^ 2 * ⟪v, A⁻¹.toEuclideanLin v⟫_ℝ / 2) := by
  rw [mgf, integral_matrixGaussianWeight]
  simp_rw [← Real.exp_add]
  have hs := matrix_gaussian_source_integral A hA (t • v)
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at hs
  convert hs using 1
  congr 2
  ring

theorem matrix_gaussian_integrableExpSet {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (v : EuclideanSpace ℝ I) :
    integrableExpSet (fun x => ⟪v, x⟫_ℝ) (matrixGaussianWeight A) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro t
  change Integrable (fun x => Real.exp (t * ⟪v, x⟫_ℝ)) (matrixGaussianWeight A)
  by_contra hn
  have hs := matrix_gaussian_mgf A hA v t
  rw [mgf_undef hn] at hs
  have hp : 0 < Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det) *
      Real.exp (t ^ 2 * ⟪v, A⁻¹.toEuclideanLin v⟫_ℝ / 2) := by
    exact mul_pos (Real.sqrt_pos.2 (div_pos (pow_pos (by positivity) _) hA.det_pos))
      (Real.exp_pos _)
  linarith

private theorem gaussian_mgf_derivative (Z k t : ℝ) :
    HasDerivAt (fun s : ℝ => Z * Real.exp (s ^ 2 * k / 2))
      (Z * Real.exp (t ^ 2 * k / 2) * (t * k)) t := by
  convert ((((hasDerivAt_id t).pow 2).mul_const k).div_const 2).exp.const_mul Z using 1
  simp only [id_eq]
  ring

theorem matrix_gaussian_first_tilted_moment {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (v : EuclideanSpace ℝ I) (t : ℝ) :
    (∫ x, ⟪v, x⟫_ℝ * Real.exp (t * ⟪v, x⟫_ℝ) ∂matrixGaussianWeight A) =
      Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det) *
        Real.exp (t ^ 2 * ⟪v, A⁻¹.toEuclideanLin v⟫_ℝ / 2) *
          (t * ⟪v, A⁻¹.toEuclideanLin v⟫_ℝ) := by
  have hd := hasDerivAt_mgf (X := fun x => ⟪v, x⟫_ℝ)
    (μ := matrixGaussianWeight A) (t := t)
    (by rw [matrix_gaussian_integrableExpSet A hA v]; simp)
  have he : mgf (fun x => ⟪v, x⟫_ℝ) (matrixGaussianWeight A) =
      fun s => Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det) *
        Real.exp (s ^ 2 * ⟪v, A⁻¹.toEuclideanLin v⟫_ℝ / 2) := by
    funext s
    exact matrix_gaussian_mgf A hA v s
  rw [he] at hd
  exact hd.unique (gaussian_mgf_derivative _ _ t)

/-- Every linear observable has zero mean under the centered Gaussian. -/
theorem matrix_gaussian_mean_zero {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (v : EuclideanSpace ℝ I) :
    (∫ x, ⟪v, x⟫_ℝ ∂matrixGaussianWeight A) = 0 := by
  simpa using matrix_gaussian_first_tilted_moment A hA v 0

/-- The actual second moment of every linear observable is its inverse-precision
quadratic form times the unnormalized Gaussian mass. -/
theorem matrix_gaussian_second_moment {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (v : EuclideanSpace ℝ I) :
    (∫ x, ⟪v, x⟫_ℝ ^ 2 ∂matrixGaussianWeight A) =
      Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det) *
        ⟪v, A⁻¹.toEuclideanLin v⟫_ℝ := by
  let Z := Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det)
  let k := ⟪v, A⁻¹.toEuclideanLin v⟫_ℝ
  have hd := hasDerivAt_integral_pow_mul_exp_real
    (X := fun x => ⟪v, x⟫_ℝ) (μ := matrixGaussianWeight A) (t := 0)
    (by rw [matrix_gaussian_integrableExpSet A hA v]; simp) 1
  simp only [pow_one, zero_mul, Real.exp_zero, mul_one] at hd
  have he : (fun t => ∫ x, ⟪v, x⟫_ℝ * Real.exp (t * ⟪v, x⟫_ℝ)
      ∂matrixGaussianWeight A) = fun t => Z * Real.exp (t ^ 2 * k / 2) * (t * k) := by
    funext t
    exact matrix_gaussian_first_tilted_moment A hA v t
  rw [he] at hd
  have hd' := (gaussian_mgf_derivative Z k 0).mul ((hasDerivAt_id 0).mul_const k)
  simp only [id_eq, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div,
    Real.exp_zero, mul_one, mul_zero, one_mul, zero_add] at hd'
  exact hd.unique hd'

/-- Covariance in every direction is the inverse precision, expressed as a
normalized Lebesgue second moment rather than a formal source coefficient. -/
theorem matrix_gaussian_normalized_second_moment {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (v : EuclideanSpace ℝ I) :
    (∫ x, Real.exp (-⟪x, A.toEuclideanLin x⟫_ℝ / 2) * ⟪v, x⟫_ℝ ^ 2 /
      Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det)) =
        ⟪v, A⁻¹.toEuclideanLin v⟫_ℝ := by
  rw [integral_div, ← integral_matrixGaussianWeight, matrix_gaussian_second_moment A hA]
  exact mul_div_cancel_left₀ _ (ne_of_gt (Real.sqrt_pos.2
    (div_pos (pow_pos (by positivity) _) hA.det_pos)))

theorem matrix_gaussian_projection_integrable {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (v : EuclideanSpace ℝ I) (n : ℕ) :
    Integrable (fun x => ⟪v, x⟫_ℝ ^ n) (matrixGaussianWeight A) := by
  have h := integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (X := fun x => ⟪v, x⟫_ℝ) (μ := matrixGaussianWeight A) (v := 0)
    (by rw [matrix_gaussian_integrableExpSet A hA v]; simp) n
  simpa using h

/-- The complete bilinear second-moment form, including off-diagonal
covariances, is the inverse precision. -/
theorem matrix_gaussian_cross_moment {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (u v : EuclideanSpace ℝ I) :
    (∫ x, ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ ∂matrixGaussianWeight A) =
      Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det) *
        ⟪u, A⁻¹.toEuclideanLin v⟫_ℝ := by
  have hp : (fun x : EuclideanSpace ℝ I => ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ) =
      fun x => ((⟪u + v, x⟫_ℝ ^ 2 - ⟪u, x⟫_ℝ ^ 2) - ⟪v, x⟫_ℝ ^ 2) / 2 := by
    funext x
    rw [inner_add_left]
    ring
  have hs1 := integral_sub ((matrix_gaussian_projection_integrable A hA (u + v) 2).sub
    (matrix_gaussian_projection_integrable A hA u 2))
    (matrix_gaussian_projection_integrable A hA v 2)
  simp only [Pi.sub_apply] at hs1
  have hs2 := integral_sub (matrix_gaussian_projection_integrable A hA (u + v) 2)
    (matrix_gaussian_projection_integrable A hA u 2)
  rw [hp, integral_div, hs1, hs2]
  simp_rw [matrix_gaussian_second_moment A hA, map_add, inner_add_left, inner_add_right]
  have hs := Matrix.isHermitian_iff_isSymmetric.mp hA.inv.isHermitian u v
  have hc : ⟪v, A⁻¹.toEuclideanLin u⟫_ℝ = ⟪u, A⁻¹.toEuclideanLin v⟫_ℝ :=
    (real_inner_comm _ _).trans hs
  rw [hc]
  ring

theorem matrix_gaussian_energy_integrable {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ I =>
      Real.exp (-⟪x, A.toEuclideanLin x⟫_ℝ / 2) * ⟪x, A.toEuclideanLin x⟫_ℝ) := by
  have hq : Integrable (fun x : EuclideanSpace ℝ I => ⟪x, A.toEuclideanLin x⟫_ℝ)
      (matrixGaussianWeight A) := by
    simp_rw [matrix_spectral_quadratic A hA.isHermitian,
      OrthonormalBasis.repr_apply_apply]
    exact integrable_finset_sum _ (fun i _ =>
      (matrix_gaussian_projection_integrable A hA (hA.isHermitian.eigenvectorBasis i) 2).const_mul _)
  have hc : Continuous A.toEuclideanLin := A.toEuclideanLin.continuous_of_finiteDimensional
  unfold matrixGaussianWeight at hq
  rw [integrable_withDensity_iff (by fun_prop)
    (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))] at hq
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm] using hq

noncomputable def matrixGaussianDensity {I : Type*} [Fintype I]
    [DecidableEq I] (A : Matrix I I ℝ) (x : EuclideanSpace ℝ I) : ℝ :=
  Real.exp (-⟪x, A.toEuclideanLin x⟫_ℝ / 2) /
    Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det)

theorem matrix_gaussian_normalized_mean {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (v : EuclideanSpace ℝ I) :
    (∫ x, matrixGaussianDensity A x * ⟪v, x⟫_ℝ) = 0 := by
  have hf (x : EuclideanSpace ℝ I) : matrixGaussianDensity A x * ⟪v, x⟫_ℝ =
      (Real.exp (-⟪x, A.toEuclideanLin x⟫_ℝ / 2) * ⟪v, x⟫_ℝ) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det) := by
    unfold matrixGaussianDensity
    ring
  simp_rw [hf]
  rw [integral_div, ← integral_matrixGaussianWeight, matrix_gaussian_mean_zero A hA, zero_div]

theorem matrix_gaussian_normalized_covariance {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (u v : EuclideanSpace ℝ I) :
    (∫ x, matrixGaussianDensity A x * ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ) =
      ⟪u, A⁻¹.toEuclideanLin v⟫_ℝ := by
  have hf (x : EuclideanSpace ℝ I) : matrixGaussianDensity A x * ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ =
      (Real.exp (-⟪x, A.toEuclideanLin x⟫_ℝ / 2) * (⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ)) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det) := by
    unfold matrixGaussianDensity
    ring
  simp_rw [hf]
  rw [integral_div, ← integral_matrixGaussianWeight, matrix_gaussian_cross_moment A hA]
  exact mul_div_cancel_left₀ _ (ne_of_gt (Real.sqrt_pos.2
    (div_pos (pow_pos (by positivity) _) hA.det_pos)))

/-- The normalized SPD Gaussian uniquely maximizes actual differential entropy
over all densities with the same expected precision energy. Regularity is
required only of the competing density; Gaussian integrability is derived. -/
theorem matrix_gaussian_maximum_entropy {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (q : EuclideanSpace ℝ I → ℝ)
    (hq : ∀ᵐ x, 0 ≤ q x) (hiq : Integrable q)
    (hiEq : Integrable (fun x => q x * (⟪x, A.toEuclideanLin x⟫_ℝ / 2)))
    (hiHq : Integrable (fun x => q x * Real.log (q x)))
    (hnq : ∫ x, q x = 1)
    (hE : (∫ x, q x * (⟪x, A.toEuclideanLin x⟫_ℝ / 2)) =
      ∫ x, matrixGaussianDensity A x * (⟪x, A.toEuclideanLin x⟫_ℝ / 2)) :
    differentialEntropy volume q ≤ differentialEntropy volume (matrixGaussianDensity A) ∧
      (differentialEntropy volume q = differentialEntropy volume (matrixGaussianDensity A) ↔
        q =ᵐ[volume] matrixGaussianDensity A) := by
  let Z := Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det)
  let E := fun x : EuclideanSpace ℝ I => ⟪x, A.toEuclideanLin x⟫_ℝ / 2
  have hZ : 0 < Z := Real.sqrt_pos.2
    (div_pos (pow_pos (by positivity) _) hA.det_pos)
  have hg : continuousGibbs E Z = matrixGaussianDensity A := by
    funext x
    simp [continuousGibbs, matrixGaussianDensity, E, Z, neg_div]
  have hig : Integrable (continuousGibbs E Z) := by
    rw [hg]
    exact (matrix_gaussian_integrable A hA).div_const Z
  have hiEg : Integrable (fun x => continuousGibbs E Z x * E x) := by
    have hf : (fun x => continuousGibbs E Z x * E x) =
        fun x => (Real.exp (-⟪x, A.toEuclideanLin x⟫_ℝ / 2) *
          ⟪x, A.toEuclideanLin x⟫_ℝ) / Z / 2 := by
      funext x
      simp only [continuousGibbs, E, neg_div]
      ring
    rw [hf]
    exact ((matrix_gaussian_energy_integrable A hA).div_const Z).div_const 2
  have hiHg : Integrable (fun x => continuousGibbs E Z x *
      Real.log (continuousGibbs E Z x)) := by
    have hf : (fun x => continuousGibbs E Z x * Real.log (continuousGibbs E Z x)) =
        fun x => -(continuousGibbs E Z x * E x) - continuousGibbs E Z x * Real.log Z := by
      funext x
      unfold continuousGibbs
      rw [Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
      ring
    rw [hf]
    exact hiEg.neg.sub (hig.mul_const _)
  have hn : (∫ x, continuousGibbs E Z x) = 1 := by
    rw [hg]
    exact matrix_gaussian_normalized A hA
  simpa only [hg] using continuous_gibbs_maximum_entropy volume q E Z hZ hq
    hiq hig hiEq hiEg hiHq hiHg hnq hn (by simpa only [hg] using hE)

end TongWorld
