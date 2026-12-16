import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # An affine matrix with independent row and column witnesses -/

namespace TongWorld.ArithmeticCuts.Pencil
open Matrix

variable {K α β γ ι : Type*} [Field K]

/-- The line through two rectangular matrices, over the rational function field. -/
noncomputable def affine (M N : Matrix α β K) : Matrix α β (RatFunc K) :=
  (1 - (RatFunc.X : RatFunc K)) • M.map RatFunc.C + (RatFunc.X : RatFunc K) • N.map RatFunc.C

theorem affine_apply (M N : Matrix α β K) (i : α) (j : β) :
    affine M N i j = (1-RatFunc.X)*RatFunc.C (M i j) + RatFunc.X*RatFunc.C (N i j) := rfl

private theorem affine_submatrix {α' β' : Type*} (M N : Matrix α β K)
    (i : α' → α) (j : β' → β) :
    (affine M N).submatrix i j = affine (M.submatrix i j) (N.submatrix i j) := by
  ext
  rfl

private theorem affine_zero :
    affine (0 : Matrix α β K) 0 = 0 := by
  ext
  simp [affine_apply]

private theorem affine_diff (A B : Matrix α β K) :
    affine A B = A.map RatFunc.C - (RatFunc.X : RatFunc K) • (A-B).map RatFunc.C := by
  rw [affine, sub_smul, one_smul, Matrix.map_sub _ (map_sub _), smul_sub, sub_sub_eq_add_sub,
    sub_add_eq_add_sub]

/-- A vanishing product of the increments removes the quadratic term. -/
private theorem affine_mul [Fintype β] (A B : Matrix α β K) (P Q : Matrix β γ K)
    (h : (A-B)*(P-Q) = 0) : affine A B * affine P Q = affine (A*P) (B*Q) := by
  have he : A*(P-Q) + (A-B)*P = A*P-B*Q := by
    rw [Matrix.mul_sub] at h
    rw [sub_eq_zero.mp h, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel]
  rw [affine_diff, affine_diff, affine_diff, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul, ← Matrix.map_mul, h, Matrix.map_zero _ (map_zero _), smul_zero, sub_zero,
    sub_sub, ← smul_add, ← Matrix.map_add _ (map_add _), he]

private theorem affine_det [Fintype α] [DecidableEq α] (M N : Matrix α α K)
    (h : M.det ≠ 0 ∨ N.det ≠ 0) : (affine M N).det ≠ 0 := by
  let A : Matrix α α (Polynomial K) := Matrix.of fun i j =>
    (1-Polynomial.X) * Polynomial.C (M i j) + Polynomial.X * Polynomial.C (N i j)
  let e := algebraMap (Polynomial K) (RatFunc K)
  have he : e.mapMatrix A = affine M N := by
    ext i j
    simp only [e, RingHom.mapMatrix_apply, Matrix.map_apply, A, of_apply, affine_apply,
      map_add, map_mul, map_sub, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  intro hz
  have hA : A.det = 0 := by
    apply RatFunc.algebraMap_injective K
    change e A.det = e 0
    rw [RingHom.map_det, he, hz, map_zero]
  have hev (x : K) : ((1-x) • M + x • N).det = 0 := by
    let f := Polynomial.evalRingHom x
    have hs : f.mapMatrix A = (1-x) • M + x • N := by
      ext i j
      simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, A, of_apply,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hs, ← RingHom.map_det, hA, map_zero]
  rcases h with h|h
  · exact h (by simpa using hev 0)
  · exact h (by simpa using hev 1)

section
variable [Fintype ι] [DecidableEq ι]

private theorem take_rows (i : α → ι) (M : Matrix ι β K) :
    (1 : Matrix ι ι K).submatrix i id * M = M.submatrix i id :=
  one_submatrix_mul i (Equiv.refl ι) M

private theorem take_cols (j : β → ι) (M : Matrix α ι K) :
    M * (1 : Matrix ι ι K).submatrix id j = M.submatrix id j :=
  mul_submatrix_one (Equiv.refl ι) j M

end

variable [Fintype ι] [Fintype β] [DecidableEq β] {t : ℕ}

/-- Stack row and column witnesses on opposite sides of the fixed pivot.
The three diagonal blocks give independent contributions to the rank. -/
private theorem rank_from_blocks (i : β → ι) (j : Fin t → ι) (M : Matrix ι ι K)
    (L : Matrix (Fin t) ι K) (D : Matrix ι (Fin t) K)
    (hd : (M*D).submatrix i id = 0) (hl : (L*M).submatrix id i = 0)
    (hz : L*M*D = 0)
    (ha : ((L*M).submatrix id j).det ≠ 0) (hb : ((M*D).submatrix j id).det ≠ 0)
    (hp : (M.submatrix i i).det ≠ 0) :
    Fintype.card β + 2*t ≤ M.rank := by
  classical
  let E := (1 : Matrix ι ι K)
  let U := fromRows L (fromRows (E.submatrix i id) (E.submatrix j id))
  let V := fromCols (E.submatrix id j) (fromCols (E.submatrix id i) D)
  have hp' : E.submatrix i id * M * E.submatrix id i = M.submatrix i i := by
    rw [show E = 1 from rfl, take_rows, take_cols, submatrix_submatrix]
    rfl
  have hd' : E.submatrix i id * M * D = 0 := by
    rw [Matrix.mul_assoc, show E = 1 from rfl, take_rows, hd]
  have hb' : (E.submatrix j id * M * D).det ≠ 0 := by
    rw [Matrix.mul_assoc, show E = 1 from rfl, take_rows]
    exact hb
  have hinv : IsUnit (U*M*V) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    unfold U V
    rw [fromRows_mul, fromRows_mul (E.submatrix i id) _ M, fromRows_mul_fromCols,
      Matrix.mul_fromCols, fromRows_mul_fromCols, hp', hd', take_cols, take_cols, hl, hz,
      fromCols_zero, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂]
    exact mul_ne_zero ha (mul_ne_zero hp hb')
  have h := Matrix.rank_of_isUnit _ hinv
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin] at h
  exact (show Fintype.card β + 2*t ≤ (U*M*V).rank by omega).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

/-- The left witness is nonsingular on the selected columns at zero and
the right witness is nonsingular on the selected rows at one. Both
remain nonsingular over the rational function field. -/
theorem affine_rank (i : β → ι) (j : Fin t → ι)
    (M N : Matrix ι ι K) (L L' : Matrix (Fin t) ι K) (D D' : Matrix ι (Fin t) K)
    (hd : (M*D).submatrix i id = 0) (hd' : (N*D').submatrix i id = 0)
    (hl : (L*M).submatrix id i = 0) (hl' : (L'*N).submatrix id i = 0)
    (hlm : (L-L')*(M-N) = 0) (hmd : (M-N)*(D-D') = 0)
    (hz : L*M*D = 0) (hz' : L'*N*D' = 0)
    (he : L*M*(D'-D) = 0) (he' : L'*N*(D'-D) = 0)
    (ha : (L*M).submatrix id j = 1) (hb : (N*D').submatrix j id = 1)
    (hp : M.submatrix i i = N.submatrix i i) (hp' : (M.submatrix i i).det ≠ 0) :
    Fintype.card β + 2*t ≤ (affine M N).rank := by
  have hcross : (L*M-L'*N)*(D-D') = 0 := by
    rw [← neg_sub D' D, Matrix.mul_neg, Matrix.sub_mul, he, he', sub_zero, neg_zero]
  apply rank_from_blocks i j _ (affine L L') (affine D D')
  · rw [affine_mul _ _ _ _ hmd, affine_submatrix, hd, hd', affine_zero]
  · rw [affine_mul _ _ _ _ hlm, affine_submatrix, hl, hl', affine_zero]
  · rw [affine_mul _ _ _ _ hlm, affine_mul _ _ _ _ hcross, hz, hz', affine_zero]
  · rw [affine_mul _ _ _ _ hlm, affine_submatrix]
    exact affine_det _ _ (.inl (by rw [ha, det_one]; exact one_ne_zero))
  · rw [affine_mul _ _ _ _ hmd, affine_submatrix]
    exact affine_det _ _ (.inr (by rw [hb, det_one]; exact one_ne_zero))
  · rw [affine_submatrix, ← hp]
    exact affine_det _ _ (.inl hp')

end TongWorld.ArithmeticCuts.Pencil
