import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination

/-! # Translates of a modular eigenvector for a convolution matrix -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {I : Type*} [AddCommGroup I] [Fintype I] [DecidableEq I]

private theorem cancel_bezout {u v c D x y : ℤ} (hu : u*c + v*D = 1)
    (h : D ∣ c*x - y) : D ∣ x - u*y := by
  obtain ⟨w, hw⟩ := h
  refine ⟨u*w + v*x, ?_⟩
  linear_combination u*hw - x*hu

omit [AddCommGroup I] in
/-- The same eigenvector congruence holds for each power. -/
private theorem orbit_power (A : Matrix I I ℤ) (s D : ℤ) (r : I → ℤ)
    (h : ∀ i, D ∣ (A *ᵥ r) i - s*r i) (n : ℕ) (i : I) :
    D ∣ (A^n *ᵥ r) i - s^n*r i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have hsum : D ∣ (A *ᵥ ((A^n *ᵥ r) - s^n • r)) i := by
      unfold mulVec dotProduct
      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (ih j) (A i j)
    rw [mulVec_sub, mulVec_mulVec, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      ← pow_succ'] at hsum
    have hmul := dvd_mul_of_dvd_right (h i) (s^n)
    rw [mul_sub, ← mul_assoc, ← pow_succ] at hmul
    simpa only [sub_add_sub_cancel] using dvd_add hsum hmul

private theorem orbit_translate (A : Matrix I I ℤ) (hA : ∀ i j g, A (i+g) (j+g) = A i j)
    (n : ℕ) (i j g : I) : (A^n) (i+g) (j+g) = (A^n) i j := by
  induction n generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp (Equiv.addRight g)
      (fun k => (A^n) (i+g) k * A k (j+g))]
    simp only [Equiv.coe_addRight, ih, hA]

/-- If the powers from row zero span c times every coordinate, then
each translation of a modular eigenvector acts by a scalar modulo D. -/
theorem orbit_residue (A : Matrix I I ℤ) (hA : ∀ i j g, A (i+g) (j+g) = A i j)
    (c : ℤ) (horbit : ∀ g : I, ∃ v : Fin (Fintype.card I) → ℤ, ∀ j : I,
      (∑ k : Fin (Fintype.card I), v k * (A^k.val) 0 j) = if j = g then c else 0)
    (t D : ℤ) (hc : IsCoprime c D) (ht : IsCoprime t D) (r : I → ℤ)
    (hr : ∀ i, D ∣ r i + t * (∑ j, A i j * r j)) :
    ∃ q : I → ℤ, ∀ i g, D ∣ r (i+g) - q g * r i := by
  obtain ⟨u,v,hu⟩ := hc
  obtain ⟨w,z,hw⟩ := ht
  choose b hb using horbit
  have hs (i : I) : D ∣ (A *ᵥ r) i - (-w)*r i := by
    have h : D ∣ t * (A *ᵥ r) i - (-r i) := by
      rw [sub_neg_eq_add, add_comm]
      exact hr i
    simpa only [mul_neg, neg_mul] using cancel_bezout hw h
  refine ⟨fun g => u * (∑ k, b g k * (-w)^k.val), fun i g => ?_⟩
  have hor (n : ℕ) (j : I) : (A^n) i (j+i) = (A^n) 0 j := by
    simpa only [zero_add] using orbit_translate A hA n 0 j i
  have hsum : (∑ k, b g k * (A^k.val *ᵥ r) i) = c * r (i+g) := by
    simp only [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rw [← Equiv.sum_comp (Equiv.addRight i)
      (fun j => (∑ k, b g k * (A^k.val) i j) * r j)]
    simp only [Equiv.coe_addRight, hor, hb, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, add_comm g i]
  rw [mul_assoc]
  apply cancel_bezout hu
  rw [← hsum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro k _
  rw [mul_assoc, ← mul_sub]
  exact dvd_mul_of_dvd_right (orbit_power A (-w) D r hs k.val i) _

end TongWorld.ArithmeticCuts
