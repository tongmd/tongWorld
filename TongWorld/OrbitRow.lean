import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-! # Integer row certificates from powers of a matrix killing constants -/

namespace TongWorld.ArithmeticCuts
open Matrix

private theorem weighted_row_dot {I K : Type*} [Fintype I] [Fintype K]
    (a : K → ℤ) (U : K → I → ℤ) (x : I → ℤ) :
    (fun j => ∑ k, a k * U k j) ⬝ᵥ x = ∑ k, a k * (U k ⬝ᵥ x) := by
  simp only [dotProduct,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

/-- Subtracting the constant vector with value x at zero removes the
degree-zero term. Every remaining power factors through A. -/
theorem orbit_row {I : Type*} [Fintype I] [DecidableEq I] [Zero I]
    (A : Matrix I I ℤ) (hz : A *ᵥ (fun _ => (1:ℤ)) = 0)
    (c : ℤ) (horbit : ∀ g : I, ∃ v : Fin (Fintype.card I) → ℤ, ∀ j : I,
      (∑ k : Fin (Fintype.card I), v k * (A^k.val) 0 j) = if j = g then c else 0)
    (l : I → ℤ) (b : ℕ) (hl : ∑ j, l j = (b:ℤ)) (i : I) :
    ∃ v : I → ℤ, ∀ x : I → ℤ, c * ((b:ℤ)*x i - l ⬝ᵥ x) = v ⬝ᵥ (A *ᵥ x) := by
  choose u hu using horbit
  let R : ℕ → I → ℤ := fun k => if k = 0 then 0 else (A^(k-1)) 0
  let t (g j : I) := ∑ k, u g k * R k.val j
  refine ⟨fun j => ∑ g, l g * (t i - t g) j,fun x => ?_⟩
  let y := x - x 0 • (fun _ : I => (1:ℤ))
  have hA : A *ᵥ y = A *ᵥ x := by
    unfold y
    rw [mulVec_sub,mulVec_smul,hz,smul_zero,sub_zero]
  have hpow (k : ℕ) : R k ⬝ᵥ (A *ᵥ x) = (A^k *ᵥ y) 0 := by
    cases k with
    | zero => simp [R,y]
    | succ k =>
      rw [pow_succ,← mulVec_mulVec,hA]
      simp [R,mulVec]
  have ht (g : I) : t g ⬝ᵥ (A *ᵥ x) = c * (x g - x 0) := by
    calc
      t g ⬝ᵥ (A *ᵥ x) = ∑ k, u g k * (A^k.val *ᵥ y) 0 := by
        rw [weighted_row_dot (u g) (fun k => R k.val)]
        simp_rw [hpow]
      _ = (fun j => ∑ k, u g k * (A^k.val) 0 j) ⬝ᵥ y :=
        (weighted_row_dot (u g) (fun k => (A^k.val) 0) y).symm
      _ = c * (x g - x 0) := by simp [dotProduct,hu,ite_mul,y]
  rw [weighted_row_dot l (fun g => t i - t g),← hl,Finset.sum_mul]
  simp only [sub_dotProduct,ht]
  simp only [dotProduct,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by ring

end TongWorld.ArithmeticCuts
