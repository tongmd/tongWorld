import TongWorld.EncodingEntropy

/-! # Entropy of the actual equal mixture of two arbitrary pure states

The density matrix is explicitly the sum of the two rank-one projectors.
Entropy is the trace of the continuous functional calculus of -x log x,
including its continuous value zero at a zero eigenvalue.
-/
namespace TongWorld
open scoped BigOperators ComplexOrder Matrix
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

def dyad (u v : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec u (star v)

theorem dyad_mul (u v w x : n → ℂ) :
    dyad u v * dyad w x = dotProduct (star v) w • dyad u x := by
  ext i j
  simp only [Matrix.mul_apply, dyad, Matrix.vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul, Pi.star_apply, dotProduct]
  calc
    _ = ∑ k, (star (v k) * w k) * (u i * star (x j)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem dyad_trace (u v : n → ℂ) :
    Matrix.trace (dyad u v) = dotProduct (star v) u := by
  simp only [Matrix.trace, Matrix.diag, dyad, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dyad_star (u v : n → ℂ) : star (dyad u v) = dyad v u := by
  ext i j
  simp [dyad, Matrix.star_apply, Matrix.vecMulVec, mul_comm]

def purePairDensity (u v : n → ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℝ) • (dyad u u + dyad v v)

theorem purePairDensity_hermitian (u v : n → ℂ) :
    (purePairDensity u v).IsHermitian := by
  change star (purePairDensity u v) = purePairDensity u v
  simp [purePairDensity, star_smul, dyad_star]

theorem dyad_posSemidef (u : n → ℂ) : (dyad u u).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (fun (_ : Unit) i => star (u i))
  convert h using 1
  ext i j
  simp [dyad, Matrix.mul_apply, Matrix.vecMulVec, Matrix.conjTranspose_apply]

theorem purePairDensity_posSemidef (u v : n → ℂ) :
    (purePairDensity u v).PosSemidef := by
  refine ⟨purePairDensity_hermitian u v, fun x => ?_⟩
  rw [purePairDensity, Matrix.smul_mulVec_assoc, dotProduct_smul]
  exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)
    (((dyad_posSemidef u).add (dyad_posSemidef v)).2 x)

def matrixEntropy (A : Matrix n n ℂ) : ℝ :=
  (Matrix.trace (cfc Real.negMulLog A)).re

theorem matrixEntropy_spectral (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    matrixEntropy A = ∑ i, Real.negMulLog (hA.eigenvalues i) := by
  rw [matrixEntropy, hA.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [Matrix.trace_mul_cycle]
  simp only [← mul_assoc, unitary.coe_star_mul_self, one_mul,
    Matrix.trace_diagonal, Function.comp_apply,
    Complex.re_sum, Complex.ofReal_re]
  change (∑ i, (Real.negMulLog (hA.eigenvalues i) : ℂ).re) = _
  simp

theorem purePairDensity_trace (u v : n → ℂ)
    (hu : dotProduct (star u) u = 1) (hv : dotProduct (star v) v = 1) :
    Matrix.trace (purePairDensity u v) = 1 := by
  simp [purePairDensity, Matrix.trace_smul, Matrix.trace_add, dyad_trace, hu, hv]
  norm_num

theorem inner_star_reverse (u v : n → ℂ) :
    dotProduct (star v) u = star (dotProduct (star u) v) := by
  simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]

theorem purePairDensity_square_trace (u v : n → ℂ)
    (hu : dotProduct (star u) u = 1) (hv : dotProduct (star v) v = 1) :
    Matrix.trace (purePairDensity u v ^ 2) =
      (((1 + ‖dotProduct (star u) v‖ ^ 2) / 2 : ℝ) : ℂ) := by
  simp only [purePairDensity, pow_two, smul_mul_assoc, mul_smul_comm,
    add_mul, mul_add, dyad_mul, hu, hv, one_smul,
    Matrix.trace_smul, Matrix.trace_add, dyad_trace, inner_star_reverse u v]
  simp only [← Complex.coe_smul, smul_eq_mul, star_star]
  have hz : star (dotProduct (star u) v) * dotProduct (star u) v =
      ((‖dotProduct (star u) v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
  push_cast at hz ⊢
  linear_combination (1 / 2 : ℂ) * hz

/-- The rank-two density satisfies its full annihilating polynomial, without
assuming a particular ambient dimension or linear independence. -/
theorem purePairDensity_cubic (u v : n → ℂ)
    (hu : dotProduct (star u) u = 1) (hv : dotProduct (star v) v = 1) :
    purePairDensity u v ^ 3 - purePairDensity u v ^ 2 +
      ((1 - ‖dotProduct (star u) v‖ ^ 2) / 4 : ℝ) • purePairDensity u v = 0 := by
  simp only [purePairDensity, pow_succ, pow_zero, one_mul, smul_mul_assoc,
    mul_smul_comm, add_mul, mul_add, dyad_mul, hu, hv, one_smul,
    smul_add, smul_smul, inner_star_reverse u v]
  simp only [← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
    Matrix.smul_apply, smul_eq_mul, dyad, Matrix.vecMulVec_apply, Pi.star_apply]
  have hz : star (dotProduct (star u) v) * dotProduct (star u) v =
      (‖dotProduct (star u) v‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
  have hzc := congrArg (fun z : ℂ => z * (u i * star (u j) + v i * star (v j))) hz
  push_cast at hzc
  linear_combination (1 / 8 : ℂ) * hzc

theorem matrix_spectrum_of_cubic (A : Matrix n n ℂ) (hA : A.IsHermitian) (c : ℝ)
    (hpoly : A ^ 3 - A ^ 2 + ((1 - c ^ 2) / 4) • A = 0)
    (x : ℝ) (hx : x ∈ spectrum ℝ A) :
    x = 0 ∨ x = (1 + c) / 2 ∨ x = (1 - c) / 2 := by
  have h3 : cfc (fun x : ℝ => x ^ 3) A = A ^ 3 := cfc_pow_id A 3 hA
  have h2 : cfc (fun x : ℝ => x ^ 2) A = A ^ 2 := cfc_pow_id A 2 hA
  have hl : cfc (fun x : ℝ => ((1-c^2)/4)*x) A = ((1-c^2)/4) • A :=
    cfc_const_mul_id ((1-c^2)/4) A hA
  have hp : cfc (fun x : ℝ => x ^ 3 - x ^ 2 + ((1 - c ^ 2) / 4) * x) A =
      cfc (fun _ : ℝ => 0) A := by
    rw [cfc_add A (fun x : ℝ => x ^ 3 - x ^ 2) (fun x => ((1-c^2)/4)*x),
      cfc_sub (fun x : ℝ => x^3) (fun x => x^2) A,
      h3, h2,
      hl, cfc_const_zero]
    exact hpoly
  have he : x^3-x^2+((1-c^2)/4)*x = 0 :=
    (eqOn_of_cfc_eq_cfc hp (by fun_prop) (by fun_prop) hA) hx
  have hf : x * ((x - (1 + c) / 2) * (x - (1 - c) / 2)) = 0 := by
    nlinarith [he]
  rcases mul_eq_zero.mp hf with h | h
  · exact Or.inl h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h))

/-- Functional-calculus entropy is determined by the actual cubic identity
and the two trace moments. This uses interpolation on the proved spectrum,
so zero eigenvalues and repeated eigenvalues are included. -/
theorem matrixEntropy_of_rankTwo_moments (A : Matrix n n ℂ)
    (hA : A.IsHermitian) (c : ℝ)
    (hpoly : A ^ 3 - A ^ 2 + ((1 - c ^ 2) / 4) • A = 0)
    (htr : Matrix.trace A = 1)
    (htr2 : Matrix.trace (A ^ 2) = (((1 + c ^ 2) / 2 : ℝ) : ℂ)) :
    matrixEntropy A = Real.binEntropy ((1 + c) / 2) := by
  let a := (1 + c) / 2
  let b := (1 - c) / 2
  have hab : 1 - a = b := by dsimp [a, b]; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hab]
  by_cases hc : c = 0
  · subst c
    have hfc : cfc Real.negMulLog A = (-Real.log (1 / 2)) • A := by
      rw [← cfc_const_mul_id (-Real.log (1 / 2)) A hA]
      apply cfc_congr
      intro x hx
      rcases matrix_spectrum_of_cubic A hA 0 hpoly x hx with h | h | h
      all_goals subst x; norm_num [Real.negMulLog] <;> ring
    rw [matrixEntropy, hfc, Matrix.trace_smul, htr]
    dsimp [a, b]
    simp [Complex.smul_re, Real.negMulLog] <;> ring
  · let d := (Real.log b - Real.log a) / c
    let e := -Real.log a - d * a
    have hqa : d * a ^ 2 + e * a = Real.negMulLog a := by
      dsimp [e, Real.negMulLog]; ring
    have hqb : d * b ^ 2 + e * b = Real.negMulLog b := by
      dsimp [e, d, a, b, Real.negMulLog]
      field_simp [hc]
      ring
    have hfc : cfc Real.negMulLog A = d • A ^ 2 + e • A := by
      calc
        _ = cfc (fun x : ℝ => d*x^2+e*x) A := by
          apply cfc_congr
          intro x hx
          rcases matrix_spectrum_of_cubic A hA c hpoly x hx with h | h | h
          · simp [h]
          · exact h ▸ hqa.symm
          · exact h ▸ hqb.symm
        _ = _ := by
          have h2 : cfc (fun x : ℝ => x ^ 2) A = A ^ 2 := cfc_pow_id A 2 hA
          have hl : cfc (fun x : ℝ => e*x) A = e • A := cfc_const_mul_id e A hA
          rw [cfc_add A (fun x : ℝ => d*x^2) (fun x => e*x),
            cfc_const_mul d (fun x : ℝ => x^2) A,
            h2, hl]
    rw [matrixEntropy, hfc, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, htr, htr2]
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.ofReal_re,
      Complex.one_re, mul_one]
    rw [← hqa, ← hqb]
    dsimp [a, b]
    ring

theorem purePairDensity_entropy (u v : n → ℂ)
    (hu : dotProduct (star u) u = 1) (hv : dotProduct (star v) v = 1) :
    matrixEntropy (purePairDensity u v) =
      Real.binEntropy ((1 + ‖dotProduct (star u) v‖) / 2) :=
  matrixEntropy_of_rankTwo_moments _ (purePairDensity_hermitian u v) _
    (purePairDensity_cubic u v hu hv) (purePairDensity_trace u v hu hv)
    (purePairDensity_square_trace u v hu hv)

/-- A lower bound on the genuine entropy of any compatible equal-weight
two-state encoding follows from its actual measurement probabilities. -/
theorem povm_purePair_entropy_bound {ι : Type*} [Fintype ι]
    (E : ι → Matrix n n ℂ) (hpos : ∀ j, (E j).PosSemidef)
    (hsum : ∑ j, E j = 1) (u v : n → ℂ)
    (hu : dotProduct (star u) u = 1) (hv : dotProduct (star v) v = 1) :
    Real.binEntropy ((1 + ∑ j,
      Real.sqrt ((effectForm (E j) u u).re * (effectForm (E j) v v).re)) / 2) ≤
        matrixEntropy (purePairDensity u v) := by
  rw [purePairDensity_entropy u v hu hv]
  simpa only [overlapSpectrum_entropy] using
    povm_binary_spectral_entropy_bound E hpos hsum u v hu hv

end
end TongWorld
