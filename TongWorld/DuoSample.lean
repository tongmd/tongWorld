import TongWorld.ParamSample

/-! # Bounded integer specialization in two variables -/

namespace TongWorld.ArithmeticCuts.Pencil
open Polynomial Matrix

variable {I R S : Type*} [CommRing R] [CommRing S]

private def affineMap (f : R →+* S) (M N : Matrix I I R) (x : S) : Matrix I I S :=
  Matrix.of fun i j => (1-x)*f (M i j) + x*f (N i j)

variable [Fintype I] [DecidableEq I]

private noncomputable def affineDet (M N : Matrix I I R) : R[X] :=
  ((X : R[X]) • (N-M).map C + M.map C).det

private theorem affineDet_eval (M N : Matrix I I R) (f : R →+* S) (x : S) :
    (eval₂RingHom f x) (affineDet M N) = (affineMap f M N x).det := by
  rw [affineDet,RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.sub_apply,coe_eval₂RingHom,eval₂_add,eval₂_mul,
    eval₂_X,eval₂_C,eval₂_sub,map_sub,affineMap,Matrix.of_apply]
  ring

/-- Sample the outer variable with coefficients in a characteristic zero domain. -/
private theorem affine_sample [IsDomain R] [CharZero R] (f : R →+* S)
    (M N : Matrix I I R) (x : S) (hd : (affineMap f M N x).det ≠ 0) :
    ∃ i : Fin (Fintype.card I+1),
      (affineMap (RingHom.id R) M N (i.val:R)).det ≠ 0 := by
  by_contra! h
  have hz : affineDet M N = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f:=fun i : Fin (Fintype.card I+1) =>
      (i.val:R)) (fun _ _ he => Fin.ext (Nat.cast_injective he)) ?_ ?_
    · intro i
      exact (affineDet_eval M N (RingHom.id R) (i.val:R)).trans (h i)
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (natDegree_det_X_add_C_le (N-M) M)
  apply hd
  rw [← affineDet_eval M N f,hz,map_zero]

/-- The four corners of an integral matrix family affine in each variable. -/
def duoMatrix (M N P Q : Matrix I I ℤ) (x y : S) : Matrix I I S :=
  Matrix.of fun i j => (1-y)*paramMatrix M N x i j + y*paramMatrix P Q x i j

omit [Fintype I] [DecidableEq I] in
private theorem duo_swap (M N P Q : Matrix I I ℤ) (x : S) (y : ℕ) :
    duoMatrix M N P Q x (y:S) =
      paramMatrix (paramMatrix M P (y:ℤ)) (paramMatrix N Q (y:ℤ)) x := by
  ext i j
  simp only [duoMatrix,paramMatrix,of_apply,Int.cast_id,Int.cast_add,Int.cast_mul,Int.cast_sub,
    Int.cast_one,Int.cast_natCast]
  ring

/-- A nonvanishing determinant in a commutative ring has a nonvanishing
integer specialization with both coordinates bounded by the matrix size. -/
theorem duo_sample (M N P Q : Matrix I I ℤ) (x y : S)
    (hd : (duoMatrix M N P Q x y).det ≠ 0) :
    ∃ i j : Fin (Fintype.card I+1), (duoMatrix M N P Q (i.val:ℤ) (j.val:ℤ)).det ≠ 0 := by
  let f := eval₂RingHom (Int.castRingHom S) x
  let A := paramMatrix M N (X:ℤ[X])
  let B := paramMatrix P Q (X:ℤ[X])
  have he : affineMap f A B y = duoMatrix M N P Q x y := by
    ext i j
    have hf : f X = x := eval₂_X _ _
    simp only [affineMap,A,B,duoMatrix,paramMatrix,of_apply,map_add,map_mul,map_sub,map_one,
      map_intCast,hf]
  obtain ⟨j,hj⟩ := affine_sample f A B y (by rwa [he])
  change (duoMatrix M N P Q (X:ℤ[X]) (j.val:ℤ[X])).det ≠ 0 at hj
  rw [duo_swap] at hj
  obtain ⟨i,hi⟩ := param_sample _ _ _ hj
  exact ⟨i,j,by rwa [duo_swap]⟩

end TongWorld.ArithmeticCuts.Pencil
