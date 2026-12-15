import TongWorld.HighClasses

/-! # Denominator progressions with several different valuations -/

namespace TongWorld.ArithmeticCuts

open Polynomial

/-- Over any correction modulus the quadratic cyclotomic factor of
X^3−1 divides X^9−1. -/
theorem seed_nine_degree {m : ℕ} (hm : 2 ≤ m) : cycleLevel 9 m 2 = 7 := by
  letI : Fact (1 < m) := ⟨hm⟩
  let Q := ∑ i ∈ Finset.range 3, (X : Polynomial (ZMod m))^i
  have hQ : Q.Monic := monic_geom_sum_X (by decide)
  have h : Q * (X-1) = X^3-1 := geom_sum_mul X 3
  have hd : Q.natDegree = 2 := by
    have hX : (X-1 : Polynomial (ZMod m)).Monic := by simpa using monic_X_sub_C (1:ZMod m)
    have he := hQ.natDegree_mul hX
    have dx : (X-1 : Polynomial (ZMod m)).natDegree = 1 := by
      simpa using natDegree_X_sub_C (1:ZMod m)
    have d := natDegree_X_pow_sub_C (n:=3) (r:=(1:ZMod m))
    rw [C_1] at d
    rw [h,d,dx] at he
    omega
  have hdiv : Q ∣ X^9 - 1 := by
    refine dvd_trans (show Q ∣ X^3-1 from ⟨_,h.symm⟩) ?_
    have h' := sub_one_dvd_pow_sub_one ((X : Polynomial (ZMod m))^3) 3
    rw [← pow_mul] at h'
    exact h'
  obtain ⟨P,he⟩ := hdiv
  have hP := hQ.of_mul_monic_left (show (Q*P).Monic by
    rw [← he]; simpa using monic_X_pow_sub_C (1:ZMod m) (by decide : 9 ≠ (0:ℕ)))
  have dp := hQ.natDegree_mul hP
  have d := natDegree_X_pow_sub_C (n:=9) (r:=(1:ZMod m))
  rw [C_1] at d
  rw [← he,d,hd] at dp
  exact (cycle_growth_iff hm (by decide : 0 < 2) (by decide : 2 < 9)).mp
    (window_split_growth hm (by decide) (by decide) P Q hP (by omega) hQ hd
      ((mul_comm _ _).trans he.symm))

/-- A nonzero class modulo 27 admitting exactly two powers of three
pays the free rate, whereas a unit class adds one full power. -/
theorem seed_nine :
    ClassGrowth 9 27 2 27 9 7 ∧ ClassGrowth 9 27 2 27 1 9 := by
  refine ⟨?_,axes_growth Nat.prime_three (by decide : 9=3^2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have h := seed_nine_degree (by decide : 2 ≤ 27)
  rw [← h]
  apply seed_class_growth (by decide) (by decide) (by decide) (by decide) (by decide)
  intro p k hp hd _ hk hkp hkp'
  have h3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    (hp.dvd_of_dvd_pow (show p ∣ 3^2 from hd))
  subst p
  have he : k = 3 := by
    have h1 : k ≤ 3 := le_of_not_gt fun ht => Nat.not_dvd_of_pos_of_lt
      (by decide : 0 < 3^3) (Nat.pow_lt_pow_right (by decide : 1 < 3) ht) hkp
    have h2 : 3 < k+1 := lt_of_not_ge fun ht => hkp' (pow_dvd_pow 3 ht)
    omega
  rw [he,h]
  decide

theorem axes_examples :
    ClassGrowth 8 2 3 16 1 8 ∧ ClassGrowth 8 2 3 16 2 5 ∧
    ClassGrowth 5 5 3 25 1 4 ∧ ClassGrowth 5 5 3 25 5 3 ∧
    ClassGrowth 4 2 3 8 1 3 ∧ ClassGrowth 16 2 4 8 3 16 ∧ ClassGrowth 16 2 4 8 2 12 := by
  have h₈ := high_three Nat.prime_two (by decide : 8=2^3) (by decide) (by decide : 0 < 16)
  have h₅ := high_three (by decide : Nat.Prime 5) (by decide : 5=5^1)
    (by decide) (by decide : 0 < 25)
  have h₄ := high_three Nat.prime_two (by decide : 4=2^2) (by decide) (by decide : 0 < 8)
  have h₁₆ := axes_char_classes Nat.prime_two (by decide : 16=2^4)
    (by decide : 2 ≤ 4) (by decide) (by decide : 0 < 8)
  exact ⟨h₈ 1,h₈ 2,h₅ 1,h₅ 5,h₄ 1,h₁₆ 3,h₁₆ 2⟩

end TongWorld.ArithmeticCuts
