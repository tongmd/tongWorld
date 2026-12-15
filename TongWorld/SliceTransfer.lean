import TongWorld.SliceGrid

/-! # Moving a slice through the residual -/

namespace TongWorld.ArithmeticCuts.SliceGrid
open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] [Zero I] {d : ℕ} (s : SliceGrid I d)

/-- On the distinguished right line the slice acts by the ratio
of the two coordinates, with denominators cleared. -/
theorem transfer_right (i : I) :
    (s.H 0 *ᵥ s.z) 0 • (s.transSlice i *ᵥ (s.H 0 *ᵥ s.z)) =
      ((s.H 0).det * (s.H i *ᵥ s.z) 0) • (s.H 0 *ᵥ s.z) := by
  rw [transSlice,mulVec_mulVec,Matrix.mul_assoc,adjugate_mul,Matrix.mul_smul,
    Matrix.mul_one,smul_mulVec_assoc]
  ext k
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination (s.H 0).det * s.right_cross i k 0

theorem transfer_left (i : I) :
    (s.H 0 *ᵥ s.z) 0 • (s.y ᵥ* s.transSlice i) =
      ((s.H 0).det * (s.H i *ᵥ s.z) 0) • s.y := by
  have hd : (d:ℤ) ≠ 0 := by exact_mod_cast s.hd.ne'
  have h : (s.H 0 *ᵥ s.z) 0 • (s.y ᵥ* s.H i) =
      (s.H i *ᵥ s.z) 0 • (s.y ᵥ* s.H 0) := by
    ext k
    simp only [Pi.smul_apply,smul_eq_mul]
    apply mul_left_cancel₀ (mul_ne_zero hd hd)
    rw [mul_mul_mul_comm,mul_mul_mul_comm (d:ℤ) (d:ℤ)]
    simp only [s.right_value _ _ (s.right _),s.left_value]
    ring
  rw [transSlice,← vecMul_vecMul,← vecMul_smul,h,vecMul_smul,vecMul_vecMul,mul_adjugate]
  ext k
  simp [vecMul,dotProduct,Matrix.one_apply,mul_ite,ite_mul]
  ring

private theorem transfer_outer (hw : (s.H 0 *ᵥ s.z) 0 ≠ 0) (i : I) :
    s.transSlice i * (s.a 0 • vecMulVec s.b s.c) =
      (s.H 0).det • (s.a i • vecMulVec s.b s.c) := by
  have hd : (d:ℤ) ≠ 0 := by exact_mod_cast s.hd.ne'
  have hcz : (s.c ⬝ᵥ s.z) ≠ 0 := by
    intro he
    have h := s.right_value 0 s.z (s.right 0) 0
    rw [he,mul_zero] at h
    exact mul_ne_zero hd hw h
  have h (j : I) : (s.a j • vecMulVec s.b s.c) *ᵥ s.z = (d:ℤ) • (s.H j *ᵥ s.z) := by
    have e := s.right j
    rw [s.eqn,sub_mulVec,sub_eq_zero,smul_mulVec_assoc] at e
    exact e.symm
  have he : (s.transSlice i * (s.a 0 • vecMulVec s.b s.c)) *ᵥ s.z =
      ((s.H 0).det • (s.a i • vecMulVec s.b s.c)) *ᵥ s.z := by
    rw [← mulVec_mulVec,h,smul_mulVec_assoc,h,transSlice,mulVec_smul,mulVec_mulVec,
      Matrix.mul_assoc,adjugate_mul,Matrix.mul_smul,Matrix.mul_one,smul_mulVec_assoc,smul_comm]
  have row (j k : I) :
      (s.transSlice i * (s.a 0 • vecMulVec s.b s.c)) j k =
        (s.a 0 * (s.transSlice i *ᵥ s.b) j) * s.c k := by
    simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
      mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  ext j k
  rw [row]
  simp only [Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  have hn := congrFun he j
  simp only [mulVec,dotProduct,row,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply] at hn
  apply mul_right_cancel₀ hcz
  rw [show s.c ⬝ᵥ s.z = ∑ l, s.c l * s.z l from rfl,Finset.mul_sum,Finset.mul_sum]
  convert congrArg (fun t => t*s.c k) hn using 1 <;>
    simp only [Finset.sum_mul] <;> apply Finset.sum_congr rfl <;> intros <;> (try simp only [mulVec,dotProduct]) <;> ring

theorem transfer_base (hw : (s.H 0 *ᵥ s.z) 0 ≠ 0) (i : I) :
    s.transSlice i * s.F 0 = (s.H 0).det • s.F i := by
  rw [s.eqn,s.eqn,Matrix.mul_sub,s.transfer_outer hw,Matrix.mul_smul,transSlice,
    Matrix.mul_assoc,adjugate_mul,Matrix.mul_smul,Matrix.mul_one,smul_sub,smul_comm]

/-- The rank-one terms cancel in the antisymmetric product. -/
theorem transfer_commute (hw : (s.H 0 *ᵥ s.z) 0 ≠ 0) (i j : I)
    (h : s.transSlice i * s.F j = s.transSlice j * s.F i) :
    s.transSlice i * s.transSlice j = s.transSlice j * s.transSlice i := by
  have hd : (d:ℤ) ≠ 0 := by exact_mod_cast s.hd.ne'
  have h0 : s.a 0 ≠ 0 := by
    intro he
    have h' := s.right_value 0 s.z (s.right 0) 0
    rw [he,zero_mul,zero_mul] at h'
    exact mul_ne_zero hd hw h'
  have haux : s.transSlice i * (s.a j • vecMulVec s.b s.c) =
      s.transSlice j * (s.a i • vecMulVec s.b s.c) := by
    apply (smul_right_inj h0).mp
    rw [Matrix.mul_smul,Matrix.mul_smul,smul_comm (s.a 0),smul_comm (s.a 0),
      ← Matrix.mul_smul,← Matrix.mul_smul (s.transSlice j),s.transfer_outer hw,
      s.transfer_outer hw,smul_smul,smul_smul,smul_smul,smul_smul]
    congr 1
    ring
  rw [s.eqn,s.eqn,Matrix.mul_sub,Matrix.mul_sub,haux,sub_left_inj,
    Matrix.mul_smul,Matrix.mul_smul,smul_right_inj hd] at h
  change s.transSlice i * (s.H j * (s.H 0).adjugate) =
    s.transSlice j * (s.H i * (s.H 0).adjugate)
  rw [← Matrix.mul_assoc,h,Matrix.mul_assoc]

end TongWorld.ArithmeticCuts.SliceGrid
