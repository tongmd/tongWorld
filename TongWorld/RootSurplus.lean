import TongWorld.RootFactor
import TongWorld.RootEnvelope
import TongWorld.InertMass
import TongWorld.InertProduct
import Mathlib.Data.Nat.Choose.Bounds

/-! # Prime factors of n²+1 larger than any prescribed multiple of n -/

namespace TongWorld.ArithmeticCuts
open Finset

private theorem root_smooth_dvd {b C W : ℕ} (hb : 0 < b) (hw : 0 < W)
    (hW : ∀ p : ℕ, Nat.Prime p → p ≤ C*(b^2) → ∀ x : ℕ, 0 < x → x ≤ (b^2)^2+1 →
        x.factorization p ≤ W.factorization p)
    (h : ∀ d ∈ Icc 1 (b^2), ∀ p : ℕ, Nat.Prime p → p ∣ d^2+1 → p ≤ C*b^2) :
    (∏ i ∈ Icc 1 (b^2), (i^2+1)) ∣ Nat.factorial (2*b^2)*W := by
  have hpos := Nat.factorial_pos (2*b^2)
  apply (Nat.factorization_prime_le_iff_dvd
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)) (by positivity)).mp
  intro p hp
  obtain ⟨d,hd,hval⟩ := root_factor hp (by positivity : 0 < b^2)
  rw [Nat.factorization_mul hpos.ne' hw.ne', Finsupp.add_apply]
  apply hval.trans
  apply Nat.add_le_add_left
  by_cases hdiv : p ∣ d^2+1
  · exact hW p hp (h d hd p hp hdiv) _ (by positivity)
      (Nat.add_le_add_right (Nat.pow_le_pow_left (mem_Icc.mp hd).2 _) _)
  rw [Nat.factorization_eq_zero_of_not_dvd hdiv]
  exact Nat.zero_le _

private theorem root_smooth_bound {S : Finset ℕ} {N W : ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p % 4 = 3)
    (hn : 0 < N) (hw : 0 < W)
    (h : (∏ i ∈ Icc 1 N, (i^2+1)) ∣ Nat.factorial (2*N)*W) :
    inertProduct S N ≤ 2^(2*N)*W := by
  have hf := Nat.factorial_pos N
  have hf' := Nat.factorial_pos (2*N)
  have ht := (inert_coprime hs).mul_dvd_of_dvd_of_dvd
    ((inert_dvd_factorial hs N).trans ((Nat.factorial_dvd_factorial
      (show N ≤ 2*N by omega)).trans (dvd_mul_right _ W))) h
  have hlow : (Nat.factorial N)^2 ≤ ∏ i ∈ Icc 1 N, (i^2+1) := by
    rw [← prod_Ico_id_eq_factorial,Nat.Ico_succ_right,← prod_pow]
    exact prod_le_prod' (fun i _ => Nat.le_succ (i^2))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (Nat.factorial N)^2)
  calc
    _ ≤ inertProduct S N * ∏ i ∈ Icc 1 N, (i^2+1) := Nat.mul_le_mul_left _ hlow
    _ ≤ Nat.factorial (2*N)*W := Nat.le_of_dvd (by positivity) ht
    _ = (2*N).choose N * W * (Nat.factorial N)^2 := by
      rw [two_mul,← Nat.add_choose_mul_factorial_mul_factorial N N]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.choose_le_two_pow _ _ (by positivity)).le)

/-- A factorial argument for the unbounded ratio of a prime divisor
of d²+1 to d. The missing primes 3 mod 4 pay for the largest local factors. -/
theorem root_prime_ratio (C : ℕ) :
    ∃ d p : ℕ, 0 < d ∧ Nat.Prime p ∧ p ∣ d^2+1 ∧ C*d < p := by
  obtain ⟨S,hs,hm⟩ := inert_mass (2+(5+8*C))
  let b := ∏ p ∈ S, p
  have hb : 0 < b := prod_pos fun p h => (hs p h).1.pos
  have hN : 0 < b^2 := by positivity
  have hd (p : ℕ) (h : p ∈ S) : p ∣ b^2 :=
    dvd_pow (dvd_prod_of_mem (fun p => p) h) (by decide)
  obtain ⟨W,hw,hbound,hW⟩ := root_envelope b C hb
  by_contra! h
  have hdvd := root_smooth_dvd hb hw hW (by
    intro d hmem p hp hdiv
    exact (h d p (mem_Icc.mp hmem).1 hp hdiv).trans (Nat.mul_le_mul_left _ (mem_Icc.mp hmem).2))
  have hle := (root_smooth_bound hs hN hw hdvd).trans (Nat.mul_le_mul_left _ hbound)
  rw [← pow_add,← add_mul] at hle
  exact (not_le_of_gt (inert_growth hs hN hd hm)) hle

end TongWorld.ArithmeticCuts
