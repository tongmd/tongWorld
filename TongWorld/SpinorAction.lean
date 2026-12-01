import TongWorld.HermitianGeometry

/-! # The actual special-linear action on Hermitian coordinates
The congruence action has kernel exactly {I,-I}; its diagonal one-parameter
subgroup acts by the stated Lorentz boost, including the transverse coordinates.
-/
namespace TongWorld
open scoped BigOperators

theorem congruence_action_comp (A B X : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * B) * X * (A * B).conjTranspose =
      A * (B * X * B.conjTranspose) * A.conjTranspose := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem congruence_action_real_linear (A X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (r s : ℝ) :
    A * ((r : ℂ) • X + (s : ℂ) • Y) * A.conjTranspose =
      (r : ℂ) • (A * X * A.conjTranspose) +
        (s : ℂ) • (A * Y * A.conjTranspose) := by
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

/-- A special-linear matrix acts trivially on every Hermitian matrix exactly
when it is one of the two central matrices. -/
theorem specialLinear_congruence_kernel (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.det = 1) :
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.IsHermitian →
      A * X * A.conjTranspose = X) ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro h
    have hu : IsUnit A.det := by rw [hA]; exact isUnit_one
    have hi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
    have hAA : A * A.conjTranspose = 1 := by
      simpa using h 1 Matrix.isHermitian_one
    have hstar : A.conjTranspose = A⁻¹ := by
      calc
        A.conjTranspose = (A⁻¹ * A) * A.conjTranspose := by rw [hi, one_mul]
        _ = A⁻¹ := by rw [Matrix.mul_assoc, hAA, mul_one]
    have hc (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.IsHermitian) : A * X = X * A := by
      have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M * A) (h X hX)
      simpa only [hstar, Matrix.mul_assoc, hi, mul_one] using hh
    have hz := hc (hermitianTwo 1 (-1) 0) (hermitianTwo_isHermitian 1 (-1) 0)
    have hx := hc (hermitianTwo 0 0 1) (hermitianTwo_isHermitian 0 0 1)
    have hb := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hz
    have hc' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hz
    have hd := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hx
    simp [Matrix.mul_apply, Fin.sum_univ_two, hermitianTwo] at hb hc' hd
    have hb0 : A 0 1 = 0 := by linear_combination -(1/2 : ℂ) * hb
    have hc0 : A 1 0 = 0 := by linear_combination (1/2 : ℂ) * hc'
    have hs : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by
      rw [Matrix.det_fin_two, hb0, hc0, ← hd] at hA
      linear_combination hA
    rcases mul_eq_zero.mp hs with ha | ha
    · left
      have ha' : A 0 0 = 1 := sub_eq_zero.mp ha
      ext i j
      fin_cases i <;> fin_cases j <;> simp_all [Matrix.one_apply]
    · right
      have ha' : A 0 0 = -1 := eq_neg_of_add_eq_zero_left ha
      ext i j
      fin_cases i <;> fin_cases j <;> simp_all [Matrix.one_apply]
  · rintro (rfl | rfl) X hX <;> simp

noncomputable def spinorBoost (η : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.exp (η / 2) : ℂ), 0; 0, (Real.exp (-η / 2) : ℂ)]

theorem spinorBoost_det (η : ℝ) : (spinorBoost η).det = 1 := by
  rw [Matrix.det_fin_two]
  change (Real.exp (η / 2) : ℂ) * (Real.exp (-η / 2) : ℂ) - 0 * 0 = 1
  simp only [mul_zero, sub_zero]
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  rw [show η/2 + -η/2 = 0 by ring, Real.exp_zero]
  rfl

theorem spinorBoost_coordinates (η t x y z : ℝ) :
    spinorBoost η * pauliCoordinate t x y z * (spinorBoost η).conjTranspose =
      pauliCoordinate (t * Real.cosh η + z * Real.sinh η) x y
        (z * Real.cosh η + t * Real.sinh η) := by
  have hp : Real.exp (η/2) * Real.exp (η/2) = Real.exp η := by
    rw [← Real.exp_add]; congr 1; ring
  have hm : Real.exp (-η/2) * Real.exp (-η/2) = Real.exp (-η) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpm : Real.exp (η/2) * Real.exp (-η/2) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero using 1 <;> ring
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [-Complex.ofReal_exp, spinorBoost, pauliCoordinate, hermitianTwo, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.star_def,
      Real.cosh_eq, Real.sinh_eq, Complex.mul_re, Complex.mul_im]
  all_goals first
    | linear_combination (t+z)*hp
    | linear_combination (t-z)*hm
    | linear_combination x*hpm
    | linear_combination y*hpm
    | linear_combination -y*hpm

end TongWorld
