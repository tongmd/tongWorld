import TongWorld.HermitianCone
import TongWorld.FiniteGeometry

/-! # Determinant geometry of positive complex Hermitian matrices -/
namespace TongWorld
open scoped BigOperators ComplexOrder

noncomputable def spatialTriple (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x, y, z]

theorem spatialTriple_norm (x y z : ℝ) :
    ‖spatialTriple x y z‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [spatialTriple, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  ring_nf

theorem spatialTriple_add (x y z u v w : ℝ) :
    spatialTriple x y z + spatialTriple u v w = spatialTriple (x + u) (y + v) (z + w) := by
  ext i
  fin_cases i <;> rfl

theorem pauliCoordinate_add (t x y z s u v w : ℝ) :
    pauliCoordinate t x y z + pauliCoordinate s u v w =
      pauliCoordinate (t + s) (x + u) (y + v) (z + w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliCoordinate, hermitianTwo, Matrix.add_apply, Complex.star_def] <;> ring

/-- Full complex Hermitian determinant reverse triangle inequality, including
singular positive semidefinite matrices, with no limiting invertibility premise. -/
theorem positive_matrix_det_reverse_triangle (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Real.sqrt A.det.re + Real.sqrt B.det.re ≤ Real.sqrt (A + B).det.re := by
  obtain ⟨t, x, y, z, rfl⟩ := hermitian_has_pauli_coordinates A hA.isHermitian
  obtain ⟨s, u, v, w, rfl⟩ := hermitian_has_pauli_coordinates B hB.isHermitian
  have ha := (pauliCoordinate_posSemidef_iff t x y z).mp hA
  have hb := (pauliCoordinate_posSemidef_iff s u v w).mp hB
  have h := normed_proper_interval_superadditive t s (spatialTriple x y z)
    (spatialTriple u v w) (by rwa [spatialTriple_norm]) (by rwa [spatialTriple_norm])
  rw [spatialTriple_add] at h
  simp only [spatialTriple_norm] at h
  have hx : 0 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by positivity
  have hy : 0 ≤ u ^ 2 + v ^ 2 + w ^ 2 := by positivity
  have hz : 0 ≤ (x + u) ^ 2 + (y + v) ^ 2 + (z + w) ^ 2 := by positivity
  rw [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt hz] at h
  rw [pauliCoordinate_add, pauliCoordinate_det, pauliCoordinate_det, pauliCoordinate_det]
  simp only [Complex.ofReal_re]
  convert h using 1 <;> ring_nf

/-- A genuine special-linear normalization of every positive-definite 2×2
Hermitian matrix, constructed from its positive matrix square root. -/
theorem positive_matrix_specialLinear_normalization (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X.PosDef) :
    0 < Real.sqrt X.det.re ∧ ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      A.det = 1 ∧ A * X * A.conjTranspose = (Real.sqrt X.det.re : ℂ) • 1 := by
  let S := hX.posSemidef.sqrt
  have hS : S.PosSemidef := hX.posSemidef.posSemidef_sqrt
  have hss : S * S = X := hX.posSemidef.sqrt_mul_self
  have hdd : S.det * S.det = X.det := by rw [← Matrix.det_mul, hss]
  have hsnz : S.det ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hdd
    exact hX.det_pos.ne' hdd.symm
  have hsnonneg := complex_posSemidef_det_nonneg S hS
  have hsre : 0 ≤ S.det.re := (RCLike.nonneg_iff.mp hsnonneg).1
  have hsim : S.det.im = 0 := (RCLike.nonneg_iff.mp hsnonneg).2
  have hdreal : S.det = (S.det.re : ℂ) := by
    apply Complex.ext <;> simp [hsim]
  have hdne : S.det.re ≠ 0 := by
    intro hz
    apply hsnz
    rw [hdreal, hz, Complex.ofReal_zero]
  have hdpos : 0 < S.det.re := lt_of_le_of_ne hsre (Ne.symm hdne)
  have hsq : S.det.re ^ 2 = X.det.re := by
    have hh := congrArg Complex.re hdd
    simp only [Complex.mul_re, hsim, mul_zero, sub_zero] at hh
    nlinarith only [hh]
  have hsqrt : Real.sqrt X.det.re = S.det.re := by
    rw [← hsq, Real.sqrt_sq (le_of_lt hdpos)]
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hsnz
  have hi : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hu
  have hir : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hu
  have hih : (S⁻¹).conjTranspose = S⁻¹ := hS.isHermitian.inv
  have hcx : S⁻¹ * X * (S⁻¹).conjTranspose = 1 := by
    rw [hih, ← hss]
    calc
      _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hi, hir, Matrix.one_mul]
  let q := Real.sqrt S.det.re
  have hq : q ^ 2 = S.det.re := Real.sq_sqrt hdpos.le
  refine ⟨by rwa [hsqrt], (q : ℂ) • S⁻¹, ?_, ?_⟩
  · rw [Matrix.det_smul]
    norm_num only [Fintype.card_fin]
    calc
      (q : ℂ) ^ 2 * S⁻¹.det = (S.det.re : ℂ) * S⁻¹.det := by
        rw [← Complex.ofReal_pow, hq]
      _ = S.det * S⁻¹.det := by rw [← hdreal]
      _ = 1 := by rw [mul_comm]; exact Matrix.det_nonsing_inv_mul_det S hu
  · calc
      _ = ((q : ℂ) * (q : ℂ)) • (S⁻¹ * X * (S⁻¹).conjTranspose) := by
        simp only [Matrix.conjTranspose_smul, map_smul, Complex.star_def,
          Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (Real.sqrt X.det.re : ℂ) • 1 := by
        rw [hcx, ← pow_two, ← Complex.ofReal_pow, hq, hsqrt]

/-- Exact uniqueness of degree-one positive-scale homogeneous, SL-congruence
invariant duration on positive-definite matrices. Invariance and homogeneity are
its specified functional hypotheses; the normalizing matrix is constructed. -/
theorem invariant_homogeneous_duration (f : Matrix (Fin 2) (Fin 2) ℂ → ℝ)
    (hinv : ∀ A X : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 → X.PosDef →
      f (A * X * A.conjTranspose) = f X)
    (hhom : ∀ (r : ℝ), 0 < r → ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      X.PosDef → f ((r : ℂ) • X) = r * f X)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.PosDef) :
    f X = f 1 * Real.sqrt X.det.re := by
  obtain ⟨hr, A, hA, he⟩ := positive_matrix_specialLinear_normalization X hX
  calc
    f X = f (A * X * A.conjTranspose) := (hinv A X hA hX).symm
    _ = f ((Real.sqrt X.det.re : ℂ) • 1) := by rw [he]
    _ = Real.sqrt X.det.re * f 1 := hhom _ hr _ Matrix.PosDef.one
    _ = f 1 * Real.sqrt X.det.re := mul_comm _ _

/-- The straight displacement has at least the summed duration of any finite
future-directed polygon, stated directly for positive Hermitian matrices. -/
theorem positive_matrix_polygon_duration {ι : Type*} (s : Finset ι)
    (X : ι → Matrix (Fin 2) (Fin 2) ℂ) (hX : ∀ i ∈ s, (X i).PosSemidef) :
    (∑ i ∈ s, X i).PosSemidef ∧
      ∑ i ∈ s, Real.sqrt (X i).det.re ≤ Real.sqrt (∑ i ∈ s, X i).det.re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert i s hi ih =>
    obtain ⟨hS, hlen⟩ := ih (fun j hj => hX j (Finset.mem_insert_of_mem hj))
    have hiX := hX i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert hi]
    exact ⟨hiX.add hS, (add_le_add_left hlen _).trans
      (positive_matrix_det_reverse_triangle (X i) (∑ j ∈ s, X j) hiX hS)⟩

end TongWorld
