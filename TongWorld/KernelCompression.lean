import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Recovering products from a deleted principal block -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Delete row and column o. -/
def dropIndex (o : I) (F : Matrix I I ℤ) :
    Matrix {i : I // i ≠ o} {i : I // i ≠ o} ℤ :=
  F.submatrix Subtype.val Subtype.val

private def restrictRows (o : I) : Matrix {i : I // i ≠ o} I ℤ :=
  Matrix.of fun i j => if i.val = j then 1 else 0

private theorem restrict_entry (o : I) (A : Matrix I I ℤ)
    (i : {i : I // i ≠ o}) (j : I) :
    (restrictRows o * A) i j = A i.val j := by
  simp [Matrix.mul_apply,restrictRows]

private theorem restrict_block (o : I) (A : Matrix I I ℤ) :
    restrictRows o * A * (restrictRows o)ᵀ = dropIndex o A := by
  ext i j
  rw [Matrix.mul_apply]
  simp [restrict_entry,restrictRows,dropIndex,Matrix.mul_apply]

/-- Orthogonality fixes the deleted coordinate without division. -/
private theorem restore_coordinate (o : I) {y v w : I → ℤ} (hy : y o ≠ 0)
    (hv : y ⬝ᵥ v = 0) (hw : y ⬝ᵥ w = 0) (h : ∀ i, i ≠ o → v i = w i) : v = w := by
  funext i
  by_cases hi : i = o
  · subst i
    have hh : y ⬝ᵥ (v-w) = y o * (v o-w o) := by
      unfold dotProduct
      rw [Finset.sum_eq_single_of_mem o (Finset.mem_univ _)]
      · rfl
      · intro j _ hj
        simp [h j hj]
    rw [dotProduct_sub,hv,hw,sub_self] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hy)
  exact h i hi

private theorem restore_rows (o : I) {y : I → ℤ} (hy : y o ≠ 0)
    {A B : Matrix I I ℤ} (ha : y ᵥ* A = 0) (hb : y ᵥ* B = 0)
    (h : restrictRows o * A = restrictRows o * B) : A = B := by
  ext i j
  refine congrFun (restore_coordinate o (v := fun i => A i j) (w := fun i => B i j)
    hy (congrFun ha j) (congrFun hb j) ?_) i
  intro k hk
  simpa only [restrict_entry] using congrFun (congrFun h ⟨k,hk⟩) j

private theorem restore_block (o : I) {y z : I → ℤ} (hy : y o ≠ 0) (hz : z o ≠ 0)
    {A B : Matrix I I ℤ} (ha : y ᵥ* A = 0) (hb : y ᵥ* B = 0)
    (ha' : A *ᵥ z = 0) (hb' : B *ᵥ z = 0) (h : dropIndex o A = dropIndex o B) :
    A = B := by
  apply restore_rows o hy ha hb
  ext i j
  rw [restrict_entry, restrict_entry]
  apply congrFun (a := j)
  apply restore_coordinate o hz
  · rw [dotProduct_comm]
    exact congrFun ha' i.val
  · rw [dotProduct_comm]
    exact congrFun hb' i.val
  intro k hk
  exact congrFun (congrFun h i) ⟨k,hk⟩

/-- If the deleted coordinate detects every nonzero right null vector, then
the principal block is nonsingular whenever the left relation is nonzero there. -/
theorem compression_nonsingular (o : I) (F : Matrix I I ℤ) (y : I → ℤ)
    (hy : y o ≠ 0) (hyF : y ᵥ* F = 0)
    (hker : ∀ v : I → ℤ, F *ᵥ v = 0 → v o = 0 → v = 0) :
    (dropIndex o F).det ≠ 0 := by
  intro hdet
  obtain ⟨v,hv,hf⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let w := (restrictRows o)ᵀ *ᵥ v
  have ho : w o = 0 := by
    unfold w Matrix.mulVec dotProduct
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [restrictRows,i.property]
  have hres : restrictRows o *ᵥ (F *ᵥ w) = 0 := by
    unfold w
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,restrict_block,hf]
  have hw : F *ᵥ w = 0 := by
    refine restore_coordinate o hy ?_ (dotProduct_zero _) ?_
    · rw [dotProduct_mulVec,hyF,zero_dotProduct]
    intro i hi
    have h := congrFun hres (⟨i,hi⟩ : {i : I // i ≠ o})
    simpa [restrictRows,Matrix.mulVec,dotProduct] using h
  have hr : restrictRows o * (restrictRows o)ᵀ = 1 := by
    simpa only [Matrix.mul_one,dropIndex,Matrix.submatrix_one Subtype.val Subtype.val_injective]
      using restrict_block o (1 : Matrix I I ℤ)
  have hre : restrictRows o *ᵥ w = v := by
    unfold w
    rw [Matrix.mulVec_mulVec,hr,Matrix.one_mulVec]
  exact hv (by rw [← hre,hker w hw ho,Matrix.mulVec_zero])

/-- The adjugate identity on the compressed block lifts to the full product.
The two kernel relations determine the missing row and column. -/
theorem compression_commute (o : I) (F P Q M L : Matrix I I ℤ) (y z : I → ℤ)
    (c : ℤ) (hy : y o ≠ 0) (hz : z o ≠ 0)
    (hyF : y ᵥ* F = 0) (hyP : y ᵥ* P = 0) (hyQ : y ᵥ* Q = 0)
    (hzP : P *ᵥ z = 0) (hzQ : Q *ᵥ z = 0)
    (hM : M * F = c • P) (hL : L * F = c • Q)
    (hdet : (dropIndex o F).det ≠ 0)
    (hcomm : dropIndex o P * (dropIndex o F).adjugate * dropIndex o Q =
      dropIndex o Q * (dropIndex o F).adjugate * dropIndex o P) : M * Q = L * P := by
  let R := restrictRows o
  let B := dropIndex o F
  let X := Rᵀ * B.adjugate * R
  have horiz (A : Matrix I I ℤ) (ha : y ᵥ* A = 0) : B.det • A = F * X * A := by
    apply restore_rows o hy
    · rw [← Matrix.mulVec_transpose,Matrix.transpose_smul,Matrix.smul_mulVec_assoc,
        Matrix.mulVec_transpose,ha,smul_zero]
    · rw [← Matrix.vecMul_vecMul,← Matrix.vecMul_vecMul,hyF,Matrix.zero_vecMul,
        Matrix.zero_vecMul]
    · calc
        _ = B * B.adjugate * (R * A) := by
          rw [Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
        _ = _ := by
          have hr : R * F * Rᵀ = B := restrict_block o F
          unfold X
          simp only [← Matrix.mul_assoc]
          exact (congrArg (fun T => T * B.adjugate * R * A) hr).symm
  have hmid : P * X * Q = Q * X * P := by
    apply restore_block o hy hz
    · rw [← Matrix.vecMul_vecMul,← Matrix.vecMul_vecMul,hyP,Matrix.zero_vecMul,
        Matrix.zero_vecMul]
    · rw [← Matrix.vecMul_vecMul,← Matrix.vecMul_vecMul,hyQ,Matrix.zero_vecMul,
        Matrix.zero_vecMul]
    · rw [← Matrix.mulVec_mulVec,hzQ,Matrix.mulVec_zero]
    · rw [← Matrix.mulVec_mulVec,hzP,Matrix.mulVec_zero]
    · rw [← restrict_block,← restrict_block]
      rw [← restrict_block o P,← restrict_block o Q] at hcomm
      simpa only [X,R,B,Matrix.mul_assoc] using hcomm
  have hscaled : B.det • (M * Q) = B.det • (L * P) := by
    rw [← Matrix.mul_smul,← Matrix.mul_smul,horiz Q hyQ,horiz P hyP]
    simp only [← Matrix.mul_assoc,hM,hL,Matrix.smul_mul,hmid]
  ext i j
  exact mul_left_cancel₀ hdet (show B.det * (M * Q) i j = B.det * (L * P) i j from
    congrFun (congrFun hscaled i) j)

end TongWorld.ArithmeticCuts
