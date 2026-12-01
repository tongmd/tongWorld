import Mathlib

/-! # The actual complex Hermitian matrix and its positive cone
This file proves matrix positivity, not positivity of postulated eigenvalues.
Identifying this cone with physical event displacements is a separate premise. -/
namespace TongWorld
open scoped BigOperators ComplexOrder

noncomputable def hermitianTwo (a d : ℝ) (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), c; star c, (d : ℂ)]

noncomputable def pauliCoordinate (t x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermitianTwo (t + z) (t - z) ((x : ℂ) - Complex.I * (y : ℂ))

theorem hermitianTwo_isHermitian (a d : ℝ) (c : ℂ) :
    (hermitianTwo a d c).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermitianTwo, Matrix.conjTranspose_apply]

theorem hermitianTwo_det (a d : ℝ) (c : ℂ) :
    (hermitianTwo a d c).det = ((a * d - Complex.normSq c : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  apply Complex.ext <;>
    simp [hermitianTwo, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.normSq_apply]
  ring

/-- Nonnegative determinant for every positive complex Hermitian matrix. -/
theorem complex_posSemidef_det_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : 0 ≤ M.det := by
  obtain ⟨B, hB⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hM
  rw [hB, Matrix.det_mul, Matrix.det_conjTranspose]
  exact star_mul_self_nonneg _

/-- Completing the square after multiplication by the first diagonal entry
avoids division and exposes the singular-boundary case. -/
theorem hermitianTwo_quadratic_identity (a d : ℝ) (c u v : ℂ) :
    a * (star u * ((a : ℂ) * u + c * v) +
      star v * (star c * u + (d : ℂ) * v)).re =
    Complex.normSq ((a : ℂ) * u + c * v) +
      (a * d - Complex.normSq c) * Complex.normSq v := by
  simp [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.normSq_apply]
  ring

/-- Exact 2×2 complex positive-semidefinite criterion, including singular matrices. -/
theorem hermitianTwo_posSemidef_iff (a d : ℝ) (c : ℂ) :
    (hermitianTwo a d c).PosSemidef ↔
      0 ≤ a ∧ 0 ≤ d ∧ Complex.normSq c ≤ a * d := by
  constructor
  · intro h
    have ha := h.re_dotProduct_nonneg ![1, 0]
    have hd := h.re_dotProduct_nonneg ![0, 1]
    have hdet := complex_posSemidef_det_nonneg _ h
    rw [hermitianTwo_det] at hdet
    have hdet' := (RCLike.nonneg_iff.mp hdet).1
    norm_num [hermitianTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at ha hd
    exact ⟨ha, hd, by simpa using hdet'⟩
  · rintro ⟨ha, hd, hdet⟩
    refine ⟨hermitianTwo_isHermitian a d c, ?_⟩
    intro z
    apply RCLike.nonneg_iff.mpr
    constructor
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      change 0 ≤ (star (z 0) * ((a : ℂ) * z 0 + c * z 1) +
        star (z 1) * (star c * z 0 + (d : ℂ) * z 1)).re
      rcases eq_or_lt_of_le ha with ha | ha
      · subst a
        have hc : c = 0 := Complex.normSq_eq_zero.mp
          (le_antisymm (by simpa using hdet) (Complex.normSq_nonneg c))
        subst c
        simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_add, star_zero]
        have he : (star (z 1) * ((d : ℂ) * z 1)).re = d * Complex.normSq (z 1) := by
          simp [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.normSq_apply]
          ring
        rw [he]
        exact mul_nonneg hd (Complex.normSq_nonneg _)
      · have he := hermitianTwo_quadratic_identity a d c (z 0) (z 1)
        have hn : 0 ≤ Complex.normSq ((a : ℂ) * z 0 + c * z 1) +
            (a * d - Complex.normSq c) * Complex.normSq (z 1) :=
          add_nonneg (Complex.normSq_nonneg _)
            (mul_nonneg (sub_nonneg.mpr hdet) (Complex.normSq_nonneg _))
        nlinarith
    · simp [hermitianTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Complex.mul_re, Complex.mul_im, Complex.star_def]
      ring

/-- The actual complex determinant is the 3+1 Minkowski quadratic form. -/
theorem pauliCoordinate_det (t x y z : ℝ) :
    (pauliCoordinate t x y z).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
  rw [pauliCoordinate, hermitianTwo_det]
  congr 1
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Positive Hermitian matrices in Pauli coordinates are exactly the future
Lorentz cone, proved directly from matrix positivity without postulated spectrum. -/
theorem pauliCoordinate_posSemidef_iff (t x y z : ℝ) :
    (pauliCoordinate t x y z).PosSemidef ↔ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ≤ t := by
  rw [pauliCoordinate, hermitianTwo_posSemidef_iff]
  have hnorm : Complex.normSq ((x : ℂ) - Complex.I * (y : ℂ)) = x ^ 2 + y ^ 2 := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  rw [hnorm]
  have hS : 0 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by positivity
  have hs := Real.sq_sqrt hS
  have hs0 := Real.sqrt_nonneg (x ^ 2 + y ^ 2 + z ^ 2)
  constructor
  · rintro ⟨ha, hd, hdet⟩
    apply (Real.sqrt_le_iff).mpr
    constructor <;> nlinarith
  · intro h
    have hz : |z| ≤ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
      have he : z ^ 2 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
      simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt he
    rcases abs_le.mp hz with ⟨hz0, hz1⟩
    constructor
    · linarith
    constructor
    · linarith
    · nlinarith

/-- Arbitrary complex special-linear congruence preserves the determinant. -/
theorem specialLinear_congruence_det (A X : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.det = 1) : (A * X * A.conjTranspose).det = X.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hA]
  simp

/-- Positive-semidefinite preservation for arbitrary complex congruences; no
special-linear hypothesis is necessary for positivity itself. -/
theorem complex_congruence_posSemidef (A X : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X.PosSemidef) : (A * X * A.conjTranspose).PosSemidef :=
  hX.mul_mul_conjTranspose_same A

/-- Invertible special-linear congruence preserves the positive cone in both
directions; the reverse implication uses the genuine matrix inverse. -/
theorem specialLinear_congruence_posSemidef_iff (A X : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.det = 1) : (A * X * A.conjTranspose).PosSemidef ↔ X.PosSemidef := by
  have hu : IsUnit A.det := by rw [hA]; exact isUnit_one
  have hi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
  have hc : A.conjTranspose * (A⁻¹).conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hi, Matrix.conjTranspose_one]
  have he : A⁻¹ * (A * X * A.conjTranspose) * (A⁻¹).conjTranspose = X := by
    calc
      _ = (A⁻¹ * A) * X * (A.conjTranspose * (A⁻¹).conjTranspose) := by
        simp only [Matrix.mul_assoc]
      _ = X := by rw [hi, hc, Matrix.one_mul, Matrix.mul_one]
  constructor
  · intro h
    have hh := h.mul_mul_conjTranspose_same A⁻¹
    rwa [he] at hh
  · exact complex_congruence_posSemidef A X

/-- Every complex Hermitian 2×2 matrix has real Pauli coordinates. -/
theorem hermitian_has_pauli_coordinates (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M.IsHermitian) : ∃ t x y z : ℝ, M = pauliCoordinate t x y z := by
  have he : M.conjTranspose = M := hM
  have h0 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => (N 0 0).im) he
  have h1 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => (N 1 1).im) he
  simp [Matrix.conjTranspose_apply, Complex.star_def] at h0 h1
  have hi0 : (M 0 0).im = 0 := by linarith
  have hi1 : (M 1 1).im = 0 := by linarith
  have h10 : M 1 0 = star (M 0 1) := by
    have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 1 0) he
    simpa [Matrix.conjTranspose_apply] using h.symm
  refine ⟨((M 0 0).re + (M 1 1).re) / 2, (M 0 1).re, -(M 0 1).im,
    ((M 0 0).re - (M 1 1).re) / 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliCoordinate, hermitianTwo, Complex.mul_re, Complex.mul_im,
      Complex.star_def, hi0, hi1, h10] <;> ring

/-- The four real coordinates are unique, so the cone correspondence loses no
Hermitian degrees of freedom. -/
theorem pauli_coordinates_unique (t x y z t' x' y' z' : ℝ)
    (h : pauliCoordinate t x y z = pauliCoordinate t' x' y' z') :
    t = t' ∧ x = x' ∧ y = y' ∧ z = z' := by
  have h0 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => (N 0 0).re) h
  have h1 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => (N 1 1).re) h
  have hx := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => (N 0 1).re) h
  have hy := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => (N 0 1).im) h
  simp [pauliCoordinate, hermitianTwo, Complex.mul_re, Complex.mul_im] at h0 h1 hx hy
  exact ⟨by linarith, hx, by linarith, by linarith⟩

end TongWorld
