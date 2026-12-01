import TongWorld.ContinuousEntropy

/-! # Gaussian integrals for actual positive-definite precision matrices
The integration domain is continuous Euclidean space with Lebesgue volume.
Orthogonal diagonalization and change of variables are theorem applications,
not assumptions that replace the determinant normalization. -/
namespace TongWorld
open MeasureTheory Matrix
open scoped BigOperators InnerProductSpace

theorem diagonal_gaussian_integral {I : Type*} [Fintype I]
    (w : I → ℝ) :
    (∫ x : I → ℝ, Real.exp (-(∑ i, w i * x i ^ 2) / 2)) =
      ∏ i, Real.sqrt (2 * Real.pi / w i) := by
  have he (x : I → ℝ) : Real.exp (-(∑ i, w i * x i ^ 2) / 2) =
      ∏ i, Real.exp (-(w i / 2) * x i ^ 2) := by
    rw [← Real.exp_sum]
    congr 1
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod I (fun i (x : ℝ) => Real.exp (-(w i / 2) * x ^ 2))]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_gaussian]
  congr 1
  field_simp
  ring

theorem orthonormal_gaussian_integral {I V : Type*} [Fintype I]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (b : OrthonormalBasis I ℝ V) (w : I → ℝ)
    [FiniteDimensional ℝ (EuclideanSpace ℝ I)] :
    (∫ x : V, Real.exp (-(∑ i, w i * b.repr x i ^ 2) / 2)) =
      ∏ i, Real.sqrt (2 * Real.pi / w i) := by
  rw [← b.repr.symm.measurePreserving.integral_comp b.repr.symm.toHomeomorph.measurableEmbedding]
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  have h := (EuclideanSpace.volume_preserving_measurableEquiv I).symm
  rw [← h.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  convert diagonal_gaussian_integral w using 1

theorem matrix_spectral_quadratic {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.IsHermitian) (x : EuclideanSpace ℝ I) :
    ⟪x, A.toEuclideanLin x⟫_ℝ =
      ∑ i, hA.eigenvalues i * (hA.eigenvectorBasis.repr x i) ^ 2 := by
  let b := hA.eigenvectorBasis
  have hs : A.toEuclideanLin.IsSymmetric := Matrix.isHermitian_iff_isSymmetric.mp hA
  have he (i : I) : A.toEuclideanLin (b i) = hA.eigenvalues i • b i := by
    apply PiLp.ext
    intro j
    exact congrFun (hA.mulVec_eigenvectorBasis i) j
  have hr (v : EuclideanSpace ℝ I) (i : I) :
      b.repr (A.toEuclideanLin v) i = hA.eigenvalues i * b.repr v i := by
    rw [b.repr_apply_apply, ← hs, he, real_inner_smul_left, b.repr_apply_apply]
  rw [← b.repr.inner_map_map x (A.toEuclideanLin x)]
  simp only [PiLp.inner_apply, hr, RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [b]
  ring

private theorem sqrt_product {I : Type*} (s : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, Real.sqrt (f i)) = Real.sqrt (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Real.sqrt_mul (hf a (Finset.mem_insert_self a s))]

/-- The full Gaussian determinant normalizer for every real SPD matrix. -/
theorem matrix_gaussian_integral {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) :
    (∫ x : EuclideanSpace ℝ I, Real.exp (-⟪x, A.toEuclideanLin x⟫_ℝ / 2)) =
      Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det) := by
  simp_rw [matrix_spectral_quadratic A hA.isHermitian]
  rw [orthonormal_gaussian_integral hA.isHermitian.eigenvectorBasis
    hA.isHermitian.eigenvalues]
  rw [sqrt_product Finset.univ _ (fun i _ => div_nonneg (by positivity) (hA.eigenvalues_pos i).le)]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    hA.isHermitian.det_eq_prod_eigenvalues]
  simp

/-- The computed normalizer is strictly positive, so the actual Gaussian
integrand is Bochner integrable rather than an undefined integral set to zero. -/
theorem matrix_gaussian_integrable {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ I => Real.exp (-⟪x, A.toEuclideanLin x⟫_ℝ / 2)) := by
  by_contra hn
  have he := matrix_gaussian_integral A hA
  rw [integral_undef hn] at he
  have hp : 0 < Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det) := by
    exact Real.sqrt_pos.2 (div_pos (pow_pos (by positivity) _) hA.det_pos)
  linarith

/-- The Gaussian density associated with an SPD precision matrix has total
mass one under Euclidean Lebesgue volume. -/
theorem matrix_gaussian_normalized {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) :
    (∫ x : EuclideanSpace ℝ I,
      Real.exp (-⟪x, A.toEuclideanLin x⟫_ℝ / 2) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det)) = 1 := by
  rw [integral_div, matrix_gaussian_integral A hA]
  exact div_self (ne_of_gt (Real.sqrt_pos.2
    (div_pos (pow_pos (by positivity) _) hA.det_pos)))

theorem precision_inverse_apply {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (J : EuclideanSpace ℝ I) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin J) = J := by
  apply (WithLp.equiv 2 (I → ℝ)).injective
  simp only [Matrix.piLp_equiv_toEuclideanLin_apply]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A
    (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), Matrix.one_mulVec]

/-- Completing the square for the actual matrix precision and its inverse. -/
theorem precision_complete_square {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (J x : EuclideanSpace ℝ I) :
    ⟪x - A⁻¹.toEuclideanLin J, A.toEuclideanLin (x - A⁻¹.toEuclideanLin J)⟫_ℝ =
      ⟪x, A.toEuclideanLin x⟫_ℝ - 2 * ⟪J, x⟫_ℝ + ⟪J, A⁻¹.toEuclideanLin J⟫_ℝ := by
  have hs := Matrix.isHermitian_iff_isSymmetric.mp hA.isHermitian x (A⁻¹.toEuclideanLin J)
  rw [precision_inverse_apply A hA J] at hs
  have hc : ⟪A⁻¹.toEuclideanLin J, A.toEuclideanLin x⟫_ℝ = ⟪x, J⟫_ℝ :=
    (real_inner_comm _ _).trans hs
  rw [map_sub, precision_inverse_apply A hA J, inner_sub_left, inner_sub_right,
    inner_sub_right, hc, real_inner_comm J x, real_inner_comm J (A⁻¹.toEuclideanLin J)]
  ring

/-- The full source-dependent Gaussian integral on continuous Euclidean space.
The inverse precision appears through a proved square completion. -/
theorem matrix_gaussian_source_integral {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (J : EuclideanSpace ℝ I) :
    (∫ x : EuclideanSpace ℝ I,
      Real.exp (-⟪x, A.toEuclideanLin x⟫_ℝ / 2 + ⟪J, x⟫_ℝ)) =
      Real.sqrt ((2 * Real.pi) ^ Fintype.card I / A.det) *
        Real.exp (⟪J, A⁻¹.toEuclideanLin J⟫_ℝ / 2) := by
  have he (x : EuclideanSpace ℝ I) :
      Real.exp (-⟪x, A.toEuclideanLin x⟫_ℝ / 2 + ⟪J, x⟫_ℝ) =
        Real.exp (-⟪x - A⁻¹.toEuclideanLin J,
          A.toEuclideanLin (x - A⁻¹.toEuclideanLin J)⟫_ℝ / 2) *
          Real.exp (⟪J, A⁻¹.toEuclideanLin J⟫_ℝ / 2) := by
    rw [← Real.exp_add, precision_complete_square A hA J x]
    congr 1
    ring
  simp_rw [he]
  rw [integral_mul_const,
    integral_sub_right_eq_self
      (fun y : EuclideanSpace ℝ I => Real.exp (-⟪y, A.toEuclideanLin y⟫_ℝ / 2))
      (A⁻¹.toEuclideanLin J), matrix_gaussian_integral A hA]

end TongWorld
