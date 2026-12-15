import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic

/-! # Recovering elementary divisors from torsion counts -/

namespace TongWorld.ArithmeticCuts

variable {J : Type*} [Fintype J]

private def primaryHeight (p e : J → ℕ) (a k : ℕ) : ℕ :=
  ∑ i, if p i = a then min (e i) k else 0

/-- At a prime power only factors at the same prime contribute. -/
private theorem primary_product (p e : J → ℕ) (hp : ∀ i, (p i).Prime)
    {a : ℕ} (ha : a.Prime) (k : ℕ) :
    (∏ i, Nat.gcd (p i ^ e i) (a ^ k)) = a ^ primaryHeight p e a k := by
  rw [primaryHeight,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases he : p i = a
  · rw [if_pos he,he]
    rcases le_total (e i) k with h | h
    · rw [min_eq_left h,Nat.gcd_eq_left (pow_dvd_pow a h)]
    · rw [min_eq_right h,Nat.gcd_eq_right (pow_dvd_pow a h)]
  rw [if_neg he,pow_zero]
  exact (Nat.coprime_pow_primes _ _ (hp i) ha he).gcd_eq_one

/-- The second finite difference isolates the factors of exponent exactly
k+1. The identity is written additively to avoid truncated subtraction. -/
private theorem primary_difference (p e : J → ℕ) (a k : ℕ) :
    primaryHeight p e a (k+1) + primaryHeight p e a (k+1) =
      Fintype.card {i : J // (p i,e i) = (a,k+1)} +
      primaryHeight p e a k + primaryHeight p e a (k+2) := by
  have hcard : Fintype.card {i : J // (p i,e i) = (a,k+1)} =
      ∑ i, if (p i,e i) = (a,k+1) then 1 else 0 := by
    simp only [Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
  simp only [primaryHeight,hcard,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i = a
  · simp only [Prod.mk.injEq,hi,true_and,if_true]
    split <;> omega
  simp [hi]

/-- Equality of all torsion counts determines each prime-power
multiplicity, including repeated elementary divisors. -/
theorem primary_counts {J K : Type*} [Fintype J] [Fintype K]
    (p e : J → ℕ) (q f : K → ℕ)
    (hp : ∀ i, (p i).Prime) (he : ∀ i, 0 < e i)
    (hq : ∀ i, (q i).Prime) (hf : ∀ i, 0 < f i)
    (h : ∀ m : ℕ, 2 ≤ m →
      (∏ i, Nat.gcd (p i ^ e i) m) = ∏ i, Nat.gcd (q i ^ f i) m) :
    ∀ v : ℕ × ℕ, Fintype.card {i : J // (p i,e i) = v} =
      Fintype.card {i : K // (q i,f i) = v} := by
  rintro ⟨a,n⟩
  by_cases hgood : a.Prime ∧ 0 < n
  · obtain ⟨ha,hn⟩ := hgood
    have hheight (k : ℕ) : primaryHeight p e a k = primaryHeight q f a k := by
      by_cases hk : k = 0
      · simp [primaryHeight,hk]
      have hs := h (a^k) (Nat.one_lt_pow hk ha.one_lt)
      rw [primary_product p e hp ha,primary_product q f hq ha] at hs
      exact Nat.pow_right_injective ha.two_le hs
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hd := primary_difference p e a k
    rw [hheight,hheight,hheight,primary_difference q f a k] at hd
    exact (Nat.add_right_cancel (Nat.add_right_cancel hd)).symm
  have hj (i : J) : (p i,e i) ≠ (a,n) := by
    rintro ⟨⟩
    exact hgood ⟨hp i,he i⟩
  have hk (i : K) : (q i,f i) ≠ (a,n) := by
    rintro ⟨⟩
    exact hgood ⟨hq i,hf i⟩
  simp [Fintype.card_subtype,hj,hk]

end TongWorld.ArithmeticCuts
