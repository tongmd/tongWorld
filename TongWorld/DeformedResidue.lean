import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination

/-! # Scalar action of a commuting matrix on a modular eigenspace -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {I : Type*} [Fintype I]

/-- An integral matrix preserves a coordinatewise scalar congruence. -/
theorem deformed_image (R : Matrix I I ℤ) {D a : ℤ} {x y : I → ℤ}
    (h : ∀ i, D ∣ x i - a*y i) (i : I) :
    D ∣ (R *ᵥ x) i - a*(R *ᵥ y) i := by
  have hs : D ∣ (R *ᵥ (x - a • y)) i := by
    unfold mulVec dotProduct
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) (R i j)
  simpa only [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using hs

variable [DecidableEq I] [Zero I]

/-- The orbit of row zero determines the same list of coordinate ratios
for every vector in the modular eigenspace. No entry need be a unit. -/
private theorem orbit_ratios (A : Matrix I I ℤ) (c : ℤ)
    (horbit : ∀ g : I, ∃ v : Fin (Fintype.card I) → ℤ, ∀ j : I,
      (∑ k : Fin (Fintype.card I), v k * (A^k.val) 0 j) = if j = g then c else 0)
    (s D : ℤ) (hc : IsCoprime c D) :
    ∃ b : I → ℤ, ∀ x : I → ℤ, (∀ i, D ∣ (A *ᵥ x) i - s*x i) →
      ∀ i, D ∣ x i - b i*x 0 := by
  choose v hv using horbit
  obtain ⟨u,z,hu⟩ := hc
  refine ⟨fun i => u * ∑ k, v i k * s^k.val,fun x hx i => ?_⟩
  have hp (n : ℕ) (j : I) : D ∣ (A^n *ᵥ x) j - s^n*x j := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      have h₁ := deformed_image A ih j
      rw [mulVec_mulVec,← pow_succ'] at h₁
      have h₂ := dvd_mul_of_dvd_right (hx j) (s^n)
      rw [mul_sub,← mul_assoc,← pow_succ] at h₂
      simpa only [sub_add_sub_cancel] using dvd_add h₁ h₂
  have hs : (∑ k, v i k * (A^k.val *ᵥ x) 0) = c*x i := by
    simp only [mulVec,dotProduct,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hv,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
  have hd : D ∣ c*x i - (∑ k, v i k * s^k.val)*x 0 := by
    rw [← hs,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [mul_assoc,← mul_sub]
    exact dvd_mul_of_dvd_right (hp k.val 0) _
  obtain ⟨a,ha⟩ := hd
  refine ⟨u*a + z*x i,?_⟩
  linear_combination u*ha - x i*hu

/-- A matrix commuting with A acts by a scalar on a modular eigenvector
when the rows of the powers at zero span every coordinate up to a unit. -/
theorem deformed_residue (A R : Matrix I I ℤ) (hR : A*R = R*A)
    (c : ℤ) (horbit : ∀ g : I, ∃ v : Fin (Fintype.card I) → ℤ, ∀ j : I,
      (∑ k : Fin (Fintype.card I), v k * (A^k.val) 0 j) = if j = g then c else 0)
    (t D : ℤ) (hc : IsCoprime c D) (ht : IsCoprime t D) (r : I → ℤ)
    (hr : ∀ i, D ∣ r i + t * (A *ᵥ r) i) :
    ∃ q : ℤ, ∀ i, D ∣ (R *ᵥ r) i - q * r i := by
  obtain ⟨u,z,hu⟩ := ht
  have hs (i) : D ∣ (A *ᵥ r) i - (-u)*r i := by
    obtain ⟨a,ha⟩ := hr i
    refine ⟨u*a + z*(A *ᵥ r) i,?_⟩
    linear_combination u*ha - (A *ᵥ r) i*hu
  have hs' (i) : D ∣ (A *ᵥ (R *ᵥ r)) i - (-u)*(R *ᵥ r) i := by
    rw [mulVec_mulVec,hR,← mulVec_mulVec]
    exact deformed_image R hs i
  obtain ⟨b,hb⟩ := orbit_ratios A c horbit (-u) D hc
  have hzero : D ∣ (R *ᵥ r) 0 - (R *ᵥ b) 0*r 0 := by
    rw [mul_comm _ (r 0)]
    exact deformed_image R (fun j => by rw [mul_comm (r 0)]; exact hb r hs j) 0
  let q := (R *ᵥ b) 0
  refine ⟨q,fun i => ?_⟩
  have h₁ := dvd_mul_of_dvd_right hzero (b i)
  have h₂ := dvd_mul_of_dvd_right (hb r hs i) q
  convert dvd_sub (dvd_add (hb _ hs' i) h₁) h₂ using 1
  unfold q
  ring

end TongWorld.ArithmeticCuts
