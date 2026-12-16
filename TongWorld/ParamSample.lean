import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! # An integral specialization of an affine matrix pencil -/

namespace TongWorld.ArithmeticCuts.Pencil
open Polynomial Matrix

variable {I : Type*} {S : Type*} [CommRing S]

/-- Interpolate two integral matrices in a chosen coefficient ring. -/
def paramMatrix (M N : Matrix I I ℤ) (x : S) : Matrix I I S :=
  Matrix.of fun i j => (1-x)*(M i j:S) + x*(N i j:S)

variable [Fintype I] [DecidableEq I]

private noncomputable def detPoly (M N : Matrix I I ℤ) : ℤ[X] :=
  ((X : ℤ[X]) • (N-M).map C + M.map C).det

private theorem detPoly_eval (M N : Matrix I I ℤ) (f : ℤ →+* S) (x : S) :
    (eval₂RingHom f x) (detPoly M N) = (paramMatrix M N x).det := by
  rw [detPoly,RingHom.map_det]
  congr 1
  ext i j
  have hf (z : ℤ) : f z = (z:S) := by simp
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.sub_apply,coe_eval₂RingHom,eval₂_add,eval₂_mul,
    eval₂_X,eval₂_C,hf,Int.cast_sub,paramMatrix,Matrix.of_apply]
  ring

/-- A nonzero determinant in any coefficient ring has a nonvanishing
integral specialization between zero and the size of the matrix. -/
theorem param_sample (M N : Matrix I I ℤ) (x : S)
    (hd : (paramMatrix M N x).det ≠ 0) :
    ∃ i : Fin (Fintype.card I+1), (paramMatrix M N (i.val:ℤ)).det ≠ 0 := by
  by_contra! h
  have hz : detPoly M N = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f:=fun i : Fin (Fintype.card I+1) =>
      (i.val:ℤ)) (fun _ _ he => Fin.ext (Int.ofNat_inj.mp he)) ?_ ?_
    · intro i
      exact (detPoly_eval M N (RingHom.id ℤ) (i.val:ℤ)).trans (h i)
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (natDegree_det_X_add_C_le (N-M) M)
  apply hd
  rw [← detPoly_eval M N (Int.castRingHom S),hz,map_zero]

end TongWorld.ArithmeticCuts.Pencil
