import TongWorld.TensorPowers
import TongWorld.RandomAccessProtocol

/-! # Explicit Bell-state attainment of the quantum CHSH success probability
The observables, projective effects, normalized state and joint Born law are
actual finite matrices. Their isotropic correlation is computed entrywise. -/
namespace TongWorld
namespace CHSHRealization
open scoped BigOperators Matrix Kronecker ComplexOrder
open RandomAccessProtocol (sign boxLaw)
noncomputable section

def alice (x : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x then !![0,1;1,0] else !![1,0;0,-1]

def bob (r : ℝ) (y : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if y then !![(r:ℂ),-r;-r,-r] else !![(r:ℂ),r;r,-r]

def effect (A : Matrix (Fin 2) (Fin 2) ℂ) (a : Bool) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℂ) • (1 + (sign a : ℂ) • A)

def bell (r : ℝ) (i : Fin 2 × Fin 2) : ℂ := if i.1 = i.2 then (r : ℂ) else 0

def jointBorn (r : ℝ) (x y a b : Bool) : ℝ :=
  (effectForm (effect (alice x) a ⊗ₖ effect (bob r y) b) (bell r) (bell r)).re

private theorem cube_half (r : ℝ) (hr : r^2 = 1/2) : r^3 = r/2 := by
  calc r^3 = r*r^2 := by ring
       _ = r/2 := by rw [hr]; ring

theorem alice_hermitian (x : Bool) : (alice x).IsHermitian := by
  cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [alice,Matrix.conjTranspose_apply]

theorem bob_hermitian (r : ℝ) (y : Bool) : (bob r y).IsHermitian := by
  cases y <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [bob,Matrix.conjTranspose_apply]

theorem alice_square (x : Bool) : alice x * alice x = 1 := by
  cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [alice,Matrix.mul_apply,Fin.sum_univ_two]

theorem bob_square (r : ℝ) (hr : r^2 = 1/2) (y : Bool) : bob r y * bob r y = 1 := by
  cases y <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,bob,Matrix.mul_apply,Fin.sum_univ_two] <;> nlinarith [hr]

theorem effect_hermitian (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) (a : Bool) :
    (effect A a).IsHermitian := by
  unfold effect Matrix.IsHermitian
  simp [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,hA.eq]

theorem alice_effect_idempotent (x a : Bool) :
    effect (alice x) a * effect (alice x) a = effect (alice x) a := by
  cases x <;> cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [effect,alice,sign,Matrix.mul_apply,Fin.sum_univ_two]

set_option maxHeartbeats 2000000 in
theorem bob_effect_idempotent (r : ℝ) (hr : r^2 = 1/2) (y b : Bool) :
    effect (bob r y) b * effect (bob r y) b = effect (bob r y) b := by
  cases y <;> cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,effect,bob,sign,Matrix.mul_apply,Fin.sum_univ_two] <;>
      nlinarith [hr]

private theorem hermitian_idempotent_positive (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.IsHermitian) (hAA : A*A = A) : A.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self A
  rwa [hA.eq,hAA] at h

theorem alice_effect_positive (x a : Bool) : (effect (alice x) a).PosSemidef :=
  hermitian_idempotent_positive _ (effect_hermitian _ (alice_hermitian x) a)
    (alice_effect_idempotent x a)

theorem bob_effect_positive (r : ℝ) (hr : r^2 = 1/2) (y b : Bool) :
    (effect (bob r y) b).PosSemidef :=
  hermitian_idempotent_positive _ (effect_hermitian _ (bob_hermitian r y) b)
    (bob_effect_idempotent r hr y b)

theorem effect_sum (A : Matrix (Fin 2) (Fin 2) ℂ) : ∑ a : Bool, effect A a = 1 := by
  ext i j
  simp [effect,sign,Fintype.sum_bool,Matrix.add_apply,Matrix.smul_apply]
  ring

theorem bell_normalized (r : ℝ) (hr : r^2 = 1/2) : dotProduct (star (bell r)) (bell r) = 1 := by
  apply Complex.ext <;>
    norm_num [Complex.mul_re,Complex.mul_im,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,bell] <;> nlinarith [hr]

/-- Each actual tensor correlator has the required CHSH sign. -/
theorem bell_correlator (r : ℝ) (hr : r^2 = 1/2) (x y : Bool) :
    (effectForm (alice x ⊗ₖ bob r y) (bell r) (bell r)).re = r*sign (Bool.and x y) := by
  cases x <;> cases y <;>
    norm_num [Complex.mul_re,Complex.mul_im,effectForm,dotProduct,Matrix.mulVec,
      Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.kronecker_apply,alice,bob,bell,sign] <;>
    nlinarith [cube_half r hr]

set_option maxHeartbeats 2000000 in
/-- The joint Born law equals the isotropic box law, rather than merely
sharing its winning probability. -/
theorem jointBorn_eq_boxLaw (r : ℝ) (hr : r^2 = 1/2) (x y a b : Bool) :
    jointBorn r x y a b = boxLaw r x y a b := by
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [Complex.mul_re,Complex.mul_im,jointBorn,effectForm,dotProduct,Matrix.mulVec,
      Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.kronecker_apply,effect,
      alice,bob,bell,sign,boxLaw] <;> nlinarith [hr,cube_half r hr]

theorem jointBorn_nonnegative (r : ℝ) (hr : r^2 = 1/2) (x y a b : Bool) :
    0 ≤ jointBorn r x y a b :=
  (posSemidef_kronecker _ _ (alice_effect_positive x a)
    (bob_effect_positive r hr y b)).re_dotProduct_nonneg (bell r)

theorem jointBorn_normalized (r : ℝ) (hr : r^2 = 1/2) (x y : Bool) :
    (∑ a : Bool, ∑ b : Bool, jointBorn r x y a b) = 1 := by
  simp_rw [jointBorn_eq_boxLaw r hr]
  exact RandomAccessProtocol.boxLaw_normalized r x y

theorem jointBorn_marginals (r : ℝ) (hr : r^2 = 1/2) (x y a b : Bool) :
    (∑ b' : Bool, jointBorn r x y a b') = 1/2 ∧
      (∑ a' : Bool, jointBorn r x y a' b) = 1/2 := by
  simp_rw [jointBorn_eq_boxLaw r hr]
  exact RandomAccessProtocol.boxLaw_marginals r x y a b

theorem jointBorn_success (r : ℝ) (hr : r^2 = 1/2) (x y : Bool) :
    (∑ a : Bool, ∑ b : Bool,
      if Bool.xor a b = Bool.and x y then jointBorn r x y a b else 0) = (1+r)/2 := by
  simp_rw [jointBorn_eq_boxLaw r hr]
  exact RandomAccessProtocol.boxLaw_success r x y

/-- A shared random losing input pair and one shared output bit define
an explicit local model for the classical isotropic boundary. -/
def localParity (s t x y : Bool) : Bool :=
  Bool.xor (Bool.and x y) (Bool.and (x == s) (y == t))

def localAlice (s t u x : Bool) : Bool := Bool.xor u (localParity s t x false)
def localBob (s t u y : Bool) : Bool :=
  Bool.xor u (Bool.xor (localParity s t false y) (localParity s t false false))

theorem classical_local_realization (x y a b : Bool) :
    (∑ s : Bool, ∑ t : Bool, ∑ u : Bool,
      if localAlice s t u x = a ∧ localBob s t u y = b then (1/8 : ℝ) else 0) =
      boxLaw (1/2) x y a b := by
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [Fintype.sum_bool,localAlice,localBob,localParity,boxLaw,sign]

theorem classical_success (x y : Bool) :
    (∑ a : Bool, ∑ b : Bool,
      if Bool.xor a b = Bool.and x y then
        (∑ s : Bool, ∑ t : Bool, ∑ u : Bool,
          if localAlice s t u x = a ∧ localBob s t u y = b then (1/8 : ℝ) else 0)
      else 0) = 3/4 := by
  simp_rw [classical_local_realization]
  rw [RandomAccessProtocol.boxLaw_success]
  norm_num

theorem quantum_parameter_square : (1/Real.sqrt 2)^2 = (1/2 : ℝ) := by
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-- The explicit projective experiment attains the claimed quantum success. -/
theorem quantum_success (x y : Bool) :
    (∑ a : Bool, ∑ b : Bool,
      if Bool.xor a b = Bool.and x y then jointBorn (1/Real.sqrt 2) x y a b else 0) =
      (1+1/Real.sqrt 2)/2 := jointBorn_success _ quantum_parameter_square x y

/-- The four actual tensor correlations attain the Tsirelson CHSH value. -/
theorem chsh_attainment :
    (effectForm (alice false ⊗ₖ bob (1/Real.sqrt 2) false)
      (bell (1/Real.sqrt 2)) (bell (1/Real.sqrt 2))).re +
    (effectForm (alice false ⊗ₖ bob (1/Real.sqrt 2) true)
      (bell (1/Real.sqrt 2)) (bell (1/Real.sqrt 2))).re +
    (effectForm (alice true ⊗ₖ bob (1/Real.sqrt 2) false)
      (bell (1/Real.sqrt 2)) (bell (1/Real.sqrt 2))).re -
    (effectForm (alice true ⊗ₖ bob (1/Real.sqrt 2) true)
      (bell (1/Real.sqrt 2)) (bell (1/Real.sqrt 2))).re = 2*Real.sqrt 2 := by
  simp only [bell_correlator _ quantum_parameter_square,Bool.and_false,Bool.and_true,
    sign,Bool.false_eq_true,if_false,if_true]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp
  nlinarith

end
end CHSHRealization
end TongWorld
