import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-! # Integer null vectors surviving reduction at a prescribed prime -/

namespace TongWorld.ArithmeticCuts
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}

/-- Minimize one fixed nonzero coordinate. Any common factor p would
give a smaller integer null vector, so reduction modulo p is nonzero. -/
theorem primitive_kernel (hp : 1 < p) (F : Matrix I I ℤ) (hf : F.det = 0) :
    ∃ v : I → ℤ, (∃ i, (v i : ZMod p) ≠ 0) ∧ F *ᵥ v = 0 := by
  classical
  obtain ⟨x,hx,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hf
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let P (n : ℕ) := ∃ u : I → ℤ, u i ≠ 0 ∧ F *ᵥ u = 0 ∧ (u i).natAbs = n
  have h : ∃ n, P n := ⟨_,x,hi,hz,rfl⟩
  obtain ⟨u,hu,hku,hn⟩ := Nat.find_spec h
  refine ⟨u,?_,hku⟩
  by_contra! h0
  choose w hw using fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd (u j) p).mp (h0 j)
  have hwu : u = (p:ℤ) • w := funext hw
  have hp0 : (p:ℤ) ≠ 0 := by omega
  have hw0 : w i ≠ 0 := fun h => hu (by rw [hw i,h,mul_zero])
  have hkw : F *ᵥ w = 0 := by
    rw [hwu, Matrix.mulVec_smul] at hku
    ext j
    exact (mul_eq_zero.mp (show (p:ℤ)*(F *ᵥ w) j = 0 from congrFun hku j)).resolve_left hp0
  have hle := Nat.find_min' h (show P (w i).natAbs from ⟨w,hw0,hkw,rfl⟩)
  rw [hw i,Int.natAbs_mul,Int.natAbs_natCast] at hn
  have hlt : 1*(w i).natAbs < p*(w i).natAbs :=
    Nat.mul_lt_mul_of_pos_right hp (Int.natAbs_pos.mpr hw0)
  omega

/-- Two singular integer matrices give an exact integral orthogonality
relation, even though their reductions modulo p coincide. -/
theorem pencil_kernel (hp : 1 < p) (F G : Matrix I I ℤ)
    (hf : F.det = 0) (hg : (F + (p:ℤ) • G).det = 0) :
    ∃ y w : I → ZMod p, (∃ i, y i ≠ 0) ∧ (∃ i, w i ≠ 0) ∧
      (∀ i, ∑ j, (F j i : ZMod p)*y j = 0) ∧
      (∀ i, ∑ j, (F i j : ZMod p)*w j = 0) ∧
      ∑ i, y i * (∑ j, (G i j : ZMod p)*w j) = 0 := by
  obtain ⟨v,hv,hv0⟩ := primitive_kernel hp Fᵀ (by simpa using hf)
  obtain ⟨x,hx,hx0⟩ := primitive_kernel hp _ hg
  refine ⟨fun i => v i,fun i => x i,hv,hx,?_,?_,?_⟩
  · intro i
    have hi : ∑ j, F j i * v j = 0 := congrFun hv0 i
    simpa using congrArg (Int.cast : ℤ → ZMod p) hi
  · intro i
    have hi : ∑ j, (F i j + (p:ℤ)*G i j) * x j = 0 := congrFun hx0 i
    have he := congrArg (Int.cast : ℤ → ZMod p) hi
    simpa using he
  · rw [Matrix.mulVec_transpose] at hv0
    have ho : v ⬝ᵥ (F *ᵥ x) = 0 := by rw [dotProduct_mulVec,hv0,zero_dotProduct]
    have hw := congrArg (fun z => v ⬝ᵥ z) hx0
    dsimp only at hw
    rw [Matrix.add_mulVec,Matrix.smul_mulVec_assoc,dotProduct_add,ho,zero_add,
      dotProduct_smul,dotProduct_zero,smul_eq_mul] at hw
    have he : ∑ i, v i * (∑ j, G i j * x j) = 0 :=
      (mul_eq_zero.mp hw).resolve_left (by omega)
    simpa using congrArg (Int.cast : ℤ → ZMod p) he

end TongWorld.ArithmeticCuts
