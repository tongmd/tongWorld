import TongWorld.RecordContraction
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Integral slices with two common kernel vectors -/

namespace TongWorld.ArithmeticCuts
open Matrix

/-- H is an integral lift of the table. Subtracting a single product
on the grid gives F. The primitive relations y and z apply to every slice. -/
structure SliceGrid (I : Type*) [Fintype I] (d : ℕ) where
  H : I → Matrix I I ℤ
  F : I → Matrix I I ℤ
  a : I → ℤ
  b : I → ℤ
  c : I → ℤ
  y : I → ℤ
  z : I → ℤ
  hd : 0 < d
  eqn : ∀ i, F i = (d:ℤ) • H i - a i • vecMulVec b c
  py : ∃ u : I → ℤ, (∑ i, u i*y i) = 1
  pz : ∃ u : I → ℤ, (∑ i, u i*z i) = 1
  left : ∀ i, y ᵥ* F i = 0
  right : ∀ i, F i *ᵥ z = 0

namespace SliceGrid
variable {I : Type*} [Fintype I] {d : ℕ} (s : SliceGrid I d)

theorem right_value (i : I) (v : I → ℤ) (hv : s.F i *ᵥ v = 0) (k : I) :
    (d:ℤ) * (s.H i *ᵥ v) k = s.a i * s.b k * (s.c ⬝ᵥ v) := by
  rw [s.eqn,sub_mulVec,sub_eq_zero,smul_mulVec_assoc,smul_mulVec_assoc] at hv
  have h := congrFun hv k
  simp only [Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,vecMulVec_apply] at h ⊢
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem left_value (i k : I) :
    (d:ℤ) * (s.y ᵥ* s.H i) k = s.a i * (s.y ⬝ᵥ s.b) * s.c k := by
  have h := s.left i
  rw [s.eqn,vecMul_sub,sub_eq_zero] at h
  have hv := congrFun h k
  simp only [vecMul,dotProduct,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply] at hv ⊢
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  convert hv using 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

variable [Zero I]

theorem right_cross (i k l : I) :
    (s.H i *ᵥ s.z) k * (s.H 0 *ᵥ s.z) l = (s.H 0 *ᵥ s.z) k * (s.H i *ᵥ s.z) l := by
  have hd : (d:ℤ) ≠ 0 := by exact_mod_cast s.hd.ne'
  apply mul_left_cancel₀ (mul_ne_zero hd hd)
  rw [mul_mul_mul_comm,mul_mul_mul_comm (d:ℤ) (d:ℤ)]
  simp only [s.right_value _ s.z (s.right _)]
  ring

theorem left_cross (i k l : I) :
    (s.y ᵥ* s.H i) k * (s.y ᵥ* s.H 0) l = (s.y ᵥ* s.H 0) k * (s.y ᵥ* s.H i) l := by
  have hd : (d:ℤ) ≠ 0 := by exact_mod_cast s.hd.ne'
  apply mul_left_cancel₀ (mul_ne_zero hd hd)
  rw [mul_mul_mul_comm,mul_mul_mul_comm (d:ℤ) (d:ℤ)]
  simp only [s.left_value]
  ring

/-- The corner projection identity is integral even if the two
primitive vectors have a nonunit pairing. -/
theorem pairing_identity (i j : I) :
    (d:ℤ) * (s.H 0 *ᵥ s.z) i * (s.y ᵥ* s.H 0) j =
      s.a 0*s.b i*s.c j * (s.y ⬝ᵥ (s.H 0 *ᵥ s.z)) := by
  have hd : (d:ℤ) ≠ 0 := by exact_mod_cast s.hd.ne'
  have h : (d:ℤ)*(s.y ⬝ᵥ (s.H 0 *ᵥ s.z)) = s.a 0*(s.y ⬝ᵥ s.b)*(s.c ⬝ᵥ s.z) := by
    rw [Matrix.dotProduct_mulVec]
    simp only [dotProduct,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_assoc,s.left_value]
    simp only [dotProduct,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  apply mul_left_cancel₀ hd
  rw [mul_left_comm (d:ℤ),s.right_value _ _ (s.right _),s.left_value,
    mul_left_comm (d:ℤ),h]
  ring

variable [DecidableEq I]

/-- Clear the inverse of the zero slice. -/
def transSlice (i : I) := s.H i * (s.H 0).adjugate

theorem kernel_unique (hz : s.z 0 ≠ 0) (hdet : (s.H 0).det ≠ 0)
    (v : I → ℤ) (hv : s.F 0 *ᵥ v = 0) (hv0 : v 0 = 0) : v = 0 := by
  have hd : (d:ℤ) ≠ 0 := by exact_mod_cast s.hd.ne'
  have prop (k l : I) :
      (s.H 0 *ᵥ v) k * (s.H 0 *ᵥ s.z) l = (s.H 0 *ᵥ s.z) k * (s.H 0 *ᵥ v) l := by
    apply mul_left_cancel₀ (mul_ne_zero hd hd)
    rw [mul_mul_mul_comm,mul_mul_mul_comm (d:ℤ) (d:ℤ)]
    simp only [s.right_value _ _ hv,s.right_value _ _ (s.right 0)]
    ring
  have inj {x y : I → ℤ} (h : s.H 0 *ᵥ x = s.H 0 *ᵥ y) : x = y := by
    have he := congrArg (fun w => (s.H 0).adjugate *ᵥ w) h
    simpa only [mulVec_mulVec,adjugate_mul,smul_mulVec_assoc,one_mulVec,smul_right_inj hdet]
      using he
  have hzero : s.H 0 *ᵥ v = 0 := by
    ext k
    have h : (s.H 0 *ᵥ v) k • s.z = (s.H 0 *ᵥ s.z) k • v := by
      apply inj
      rw [mulVec_smul,mulVec_smul]
      exact funext (prop k)
    have he := congrFun h 0
    simp only [Pi.smul_apply,smul_eq_mul,hv0,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_right hz
  exact inj (hzero.trans (mulVec_zero _).symm)

end SliceGrid
end TongWorld.ArithmeticCuts
