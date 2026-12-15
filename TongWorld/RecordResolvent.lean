import TongWorld.RecordOrbit
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Determinant and normalized inverse column in the character basis -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} [AddCommGroup I] [Fintype I] [DecidableEq I]

def recordSystem (w : I → ℤ) (t : ℕ) : Matrix I I ℤ := 1 + (t:ℤ) • recordMatrix w

def recordColumn (w : I → ℤ) (t : ℕ) (i : I) : ℤ := (recordSystem w t).adjugate i 0

open scoped Classical
open Matrix

private theorem recordSystem_eigenvector (w : I → ℤ) (t : ℕ) (χ : AddChar I ℂ) :
    (Int.castRingHom ℂ).mapMatrix (recordSystem w t) *ᵥ (χ : I → ℂ) =
      (1 + (t:ℂ)*recordEigen w χ) • (χ : I → ℂ) := by
  funext i
  change (∑ j, (recordSystem w t i j:ℂ) * χ j) = (1 + (t:ℂ)*recordEigen w χ)*χ i
  simp only [recordSystem, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum, record_eigenvector]
  simp [Matrix.one_apply, apply_ite Int.cast]

/-- The full character basis diagonalizes the perturbed convolution
matrix even if some eigenvalues coincide. -/
theorem record_det (w : I → ℤ) (t : ℕ) :
    ((recordSystem w t).det:ℂ) = ∏ χ : AddChar I ℂ, (1 + (t:ℂ)*recordEigen w χ) := by
  let A := (Int.castRingHom ℂ).mapMatrix (recordSystem w t)
  let b := AddChar.complexBasis I
  let eig (χ : AddChar I ℂ) := 1 + (t:ℂ)*recordEigen w χ
  have he (χ : AddChar I ℂ) : Matrix.toLin' A (b χ) = eig χ • b χ := by
    rw [Matrix.toLin'_apply,show b χ = (χ : I → ℂ) from AddChar.complexBasis_apply χ]
    exact recordSystem_eigenvector w t χ
  have hdiag : LinearMap.toMatrix b b (Matrix.toLin' A) = diagonal eig := by
    ext χ ψ : 1
    rw [LinearMap.toMatrix_apply,he,map_smul,Basis.repr_self]
    by_cases h : χ = ψ <;> simp [Matrix.diagonal_apply, Finsupp.single_apply, h, Ne.symm]
  calc
    _ = A.det := (Int.castRingHom ℂ).map_det _
    _ = LinearMap.det (Matrix.toLin' A) := (LinearMap.det_toLin' A).symm
    _ = (LinearMap.toMatrix b b (Matrix.toLin' A)).det := (LinearMap.det_toMatrix b _).symm
    _ = _ := by rw [hdiag, Matrix.det_diagonal]

/-- At nonzero determinant the normalized adjugate column is the inverse
character transform of the reciprocal eigenvalues. -/
theorem record_column (w : I → ℤ) (t : ℕ) (hd : (recordSystem w t).det ≠ 0) (i : I) :
    (Fintype.card I:ℂ) * ((recordColumn w t i:ℂ) / ((recordSystem w t).det:ℂ)) =
      ∑ χ : AddChar I ℂ, χ i / (1 + (t:ℂ)*recordEigen w χ) := by
  let A := (Int.castRingHom ℂ).mapMatrix (recordSystem w t)
  let eig (χ : AddChar I ℂ) := 1 + (t:ℂ)*recordEigen w χ
  have hd' : ((recordSystem w t).det:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hdet : ((recordSystem w t).det:ℂ) = A.det := (Int.castRingHom ℂ).map_det _
  have hprod : (∏ χ : AddChar I ℂ, eig χ) ≠ 0 := (record_det w t) ▸ hd'
  have he (χ : AddChar I ℂ) : eig χ ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hprod χ (Finset.mem_univ _)
  have hstep (χ : AddChar I ℂ) :
      (∑ j, A.adjugate i j * χ j) = A.det * (χ i / eig χ) := by
    have hv : A.adjugate *ᵥ (A *ᵥ (χ : I → ℂ)) = A.det • (χ : I → ℂ) := by
      rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
    have hv' : A *ᵥ (χ : I → ℂ) = eig χ • (χ : I → ℂ) := recordSystem_eigenvector w t χ
    rw [hv', Matrix.mulVec_smul] at hv
    rw [← mul_div_assoc,eq_div_iff (he χ),mul_comm]
    exact congrFun hv i
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun χ _ => hstep χ)
  rw [Finset.sum_comm, ← Finset.mul_sum] at hsum
  simp_rw [← Finset.mul_sum,AddChar.sum_apply_eq_ite,mul_ite,mul_zero] at hsum
  rw [Finset.sum_ite_eq' _ 0, if_pos (Finset.mem_univ _)] at hsum
  have hcol : (recordColumn w t i:ℂ) = A.adjugate i 0 := by
    unfold A
    rw [← RingHom.map_adjugate]
    rfl
  rw [← mul_div_assoc,div_eq_iff hd',hcol,hdet,mul_comm (Fintype.card I:ℂ),mul_comm _ A.det]
  exact hsum

end TongWorld.ArithmeticCuts
