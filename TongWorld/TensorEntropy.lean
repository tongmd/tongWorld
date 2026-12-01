import TongWorld.PureStateEntropy

/-! # Actual tensor-product spectral calculus and entropy additivity -/
namespace TongWorld
open scoped BigOperators Matrix Kronecker ComplexOrder
noncomputable section
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Conjugating diagonal matrices by a supplied unitary is a star algebra homomorphism. -/
def unitaryDiagonalHom (U : unitary (Matrix n n ℂ)) : (n → ℂ) →⋆ₐ[ℝ] Matrix n n ℂ where
  toFun d := (U : Matrix n n ℂ) * Matrix.diagonal d * star (U : Matrix n n ℂ)
  map_one' := by simp [Pi.one_def]
  map_mul' d e := by
    have h {a b c d e f : Matrix n n ℂ} : (a*b*c)*(d*e*f) = a*(b*(c*d)*e)*f := by simp [mul_assoc]
    simp only [h,unitary.coe_star_mul_self,mul_one,Matrix.diagonal_mul_diagonal]
    rfl
  map_zero' := by simp [Pi.zero_def]
  map_add' d e := by
    rw [← add_mul,← mul_add,Matrix.diagonal_add]
    rfl
  commutes' r := by
    change (U : Matrix n n ℂ)*algebraMap ℝ (Matrix n n ℂ) r*star (U : Matrix n n ℂ) = _
    rw [← Algebra.commutes r (U : Matrix n n ℂ),mul_assoc,
      unitary.mul_star_self_of_mem U.property,mul_one]
  map_star' d := by
    simp only [star_mul,star_star,Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose,Matrix.conjTranspose_conjTranspose,mul_assoc]

theorem unitaryDiagonalHom_apply (U : unitary (Matrix n n ℂ)) (d : n → ℂ) :
    unitaryDiagonalHom U d =
      (U : Matrix n n ℂ)*Matrix.diagonal d*star (U : Matrix n n ℂ) := rfl

theorem complex_cfc_real_scalar (f : ℝ → ℝ) (x : ℝ) : cfc f (x : ℂ) = (f x : ℂ) := by
  have he : cfc f (x : ℂ) = cfc (fun _ : ℝ => f x) (x : ℂ) := by
    apply cfc_congr
    intro y hy
    have hy' : y = x := by
      change y ∈ spectrum ℝ (algebraMap ℝ ℂ x) at hy
      rw [spectrum.scalar_eq] at hy
      exact hy
    simp only [hy']
  rw [cfc_const (f x) (x : ℂ) (by change star (x : ℂ) = _; simp)] at he
  exact he

theorem unitaryDiagonalHom_cfc (U : unitary (Matrix n n ℂ)) (d : n → ℝ) :
    cfc Real.negMulLog (unitaryDiagonalHom U (fun i => (d i : ℂ))) =
      unitaryDiagonalHom U (fun i => (Real.negMulLog (d i) : ℂ)) := by
  have hc : Continuous (unitaryDiagonalHom U) :=
    (unitaryDiagonalHom U).toLinearMap.continuous_of_finiteDimensional
  have hd : IsSelfAdjoint (fun i => (d i : ℂ)) := by ext i; simp
  have hu := hd.map (unitaryDiagonalHom U)
  rw [← (unitaryDiagonalHom U).map_cfc Real.negMulLog (fun i => (d i : ℂ))
    Real.continuous_negMulLog.continuousOn hc hd hu]
  congr 1
  rw [cfc_map_pi (S := ℂ) Real.negMulLog (fun i => (d i : ℂ))
    Real.continuous_negMulLog.continuousOn hd (fun i => by change star (d i : ℂ) = _; simp)]
  funext i
  exact complex_cfc_real_scalar Real.negMulLog (d i)

theorem matrixEntropy_unitary_diagonal (U : unitary (Matrix n n ℂ)) (d : n → ℝ) :
    matrixEntropy (unitaryDiagonalHom U (fun i => (d i : ℂ))) = ∑ i, Real.negMulLog (d i) := by
  rw [matrixEntropy,unitaryDiagonalHom_cfc,unitaryDiagonalHom_apply,Matrix.trace_mul_cycle]
  simp only [← mul_assoc,unitary.coe_star_mul_self,one_mul,Matrix.trace_diagonal,
    Complex.re_sum,Complex.ofReal_re]

theorem star_kronecker_complex (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    star (A ⊗ₖ B) = star A ⊗ₖ star B := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [Matrix.star_apply,Matrix.kronecker_apply,map_mul]

def kroneckerUnitary (U : unitary (Matrix n n ℂ)) (V : unitary (Matrix m m ℂ)) :
    unitary (Matrix (n × m) (n × m) ℂ) :=
  ⟨(U : Matrix n n ℂ) ⊗ₖ (V : Matrix m m ℂ), by
    apply unitary.mem_iff.mpr
    constructor
    · rw [star_kronecker_complex,← Matrix.mul_kronecker_mul,
        unitary.coe_star_mul_self,unitary.coe_star_mul_self,Matrix.one_kronecker_one]
    · rw [star_kronecker_complex,← Matrix.mul_kronecker_mul,
        unitary.mul_star_self_of_mem U.property,unitary.mul_star_self_of_mem V.property,
        Matrix.one_kronecker_one]⟩

/-- The Kronecker product is diagonalized by the actual tensor product of the
two eigenvector unitaries. Its diagonal entries are the products of eigenvalues. -/
theorem kronecker_spectral_representation (A : Matrix n n ℂ) (B : Matrix m m ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ⊗ₖ B = unitaryDiagonalHom (kroneckerUnitary hA.eigenvectorUnitary hB.eigenvectorUnitary)
      (fun i => ((hA.eigenvalues i.1*hB.eigenvalues i.2 : ℝ) : ℂ)) := by
  conv_lhs => rw [hA.spectral_theorem,hB.spectral_theorem]
  rw [Matrix.mul_kronecker_mul,
    Matrix.mul_kronecker_mul,Matrix.diagonal_kronecker_diagonal]
  rw [unitaryDiagonalHom_apply]
  change _ = ((hA.eigenvectorUnitary : Matrix n n ℂ) ⊗ₖ (hB.eigenvectorUnitary : Matrix m m ℂ))*
    Matrix.diagonal (fun i => ((hA.eigenvalues i.1*hB.eigenvalues i.2 : ℝ) : ℂ)) *
      star ((hA.eigenvectorUnitary : Matrix n n ℂ) ⊗ₖ (hB.eigenvectorUnitary : Matrix m m ℂ))
  rw [star_kronecker_complex]
  congr 2
  ext i
  simp [Function.comp_apply,Complex.ofReal_mul]

theorem kronecker_real_spectrum (A : Matrix n n ℂ) (B : Matrix m m ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    spectrum ℝ (A ⊗ₖ B) = Set.range (fun i : n × m => hA.eigenvalues i.1*hB.eigenvalues i.2) := by
  ext x
  conv_lhs =>
    rw [kronecker_spectral_representation A B hA hB,unitaryDiagonalHom_apply,
      unitary.spectrum.unitary_conjugate,← spectrum.algebraMap_mem_iff ℂ,
      spectrum_diagonal,RCLike.algebraMap_eq_ofReal]
  simp only [Set.mem_range,Prod.exists,← Complex.ofReal_mul]
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a,b,?_⟩
    change ((hA.eigenvalues a*hB.eigenvalues b : ℝ) : ℂ) = (x : ℂ) at h
    exact Complex.ofReal_injective h
  · rintro ⟨a,b,h⟩
    refine ⟨a,b,?_⟩
    change ((hA.eigenvalues a*hB.eigenvalues b : ℝ) : ℂ) = (x : ℂ)
    exact congrArg Complex.ofReal h

theorem hermitian_trace_real_eq_sum_eigenvalues (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    A.trace.re = ∑ i, hA.eigenvalues i := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Matrix.trace_mul_cycle]
  simp only [← mul_assoc,unitary.coe_star_mul_self,one_mul,Matrix.trace_diagonal,
    Complex.re_sum,Function.comp_apply]
  simp

theorem matrixEntropy_kronecker_weighted (A : Matrix n n ℂ) (B : Matrix m m ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    matrixEntropy (A ⊗ₖ B) = B.trace.re*matrixEntropy A+A.trace.re*matrixEntropy B := by
  rw [kronecker_spectral_representation A B hA hB,matrixEntropy_unitary_diagonal,
    matrixEntropy_spectral A hA,matrixEntropy_spectral B hB,
    hermitian_trace_real_eq_sum_eigenvalues A hA,hermitian_trace_real_eq_sum_eigenvalues B hB,
    Fintype.sum_prod_type]
  simp_rw [Real.negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  rw [← Finset.sum_mul]

/-- Von Neumann entropy is additive for the actual tensor product of finite
density matrices, with zero eigenvalues included by the continuous x log x convention. -/
theorem matrixEntropy_kronecker (A : Matrix n n ℂ) (B : Matrix m m ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htrA : A.trace = 1) (htrB : B.trace = 1) :
    matrixEntropy (A ⊗ₖ B) = matrixEntropy A+matrixEntropy B := by
  rw [matrixEntropy_kronecker_weighted A B hA.1 hB.1,htrA,htrB]
  simp

end
end TongWorld
