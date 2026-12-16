import TongWorld.WindowGlue
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Low binomial coefficients and monic covers of the period polynomial -/

namespace TongWorld.ArithmeticCuts
open Polynomial

/-- Translation by one turns the positive-degree coefficients of the
period polynomial into binomial coefficients. -/
theorem translated_cycle_coeff {K : Type*} [CommRing K] (n : ℕ) {i : ℕ} (hi : 0 < i) :
    ((X^n - 1 : Polynomial K).comp (X+1)).coeff i = (n.choose i : K) := by
  rw [sub_comp,X_pow_comp,one_comp,coeff_sub,coeff_X_add_one_pow]
  simp [coeff_one,hi.ne']

/-- The divisibility condition also works over composite moduli. -/
theorem low_coeff_dvd_iff {n m s : ℕ} :
    (X - 1 : Polynomial (ZMod m))^s ∣ X^n - 1 ↔
      ∀ i : ℕ, 0 < i → i < s → m ∣ Nat.choose n i := by
  have h : (X - 1 : Polynomial (ZMod m))^s ∣ X^n - 1 ↔
      X^s ∣ (X^n - 1 : Polynomial (ZMod m)).comp (X+1) := by
    simpa only [C_1] using (X_sub_C_pow_dvd_iff (t := (1 : ZMod m))
      (n := s) (p := X^n - 1))
  rw [h,X_pow_dvd_iff]
  constructor
  · intro hz i hi his
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,← translated_cycle_coeff n hi]
    exact hz i his
  intro hc i his
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · rw [sub_comp,X_pow_comp,one_comp,coeff_sub,coeff_X_add_one_pow]
    simp
  rw [translated_cycle_coeff n hi,ZMod.natCast_zmod_eq_zero_iff_dvd]
  exact hc i hi his

/-- A root of multiplicity at least s gives a factor of degree s and
a complementary monic factor of degree n-s. -/
theorem low_coeff_cover {n m s L R : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (hs : s ≤ n)
    (hl : n-s ≤ L) (hr : s ≤ R)
    (hc : ∀ i : ℕ, 0 < i → i < s → m ∣ Nat.choose n i) : WindowCover n m L R := by
  letI : Fact (1 < m) := ⟨hm⟩
  obtain ⟨P,hP⟩ := low_coeff_dvd_iff.mpr hc
  have h₁ : (X - 1 : Polynomial (ZMod m)).Monic := by
    simpa using monic_X_sub_C (1 : ZMod m)
  have d₁ : (X - 1 : Polynomial (ZMod m)).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1 : ZMod m)
  have hQ := h₁.pow s
  have dQ : ((X - 1 : Polynomial (ZMod m))^s).natDegree = s := by
    rw [h₁.natDegree_pow,d₁,mul_one]
  have hp : P.Monic := hQ.of_mul_monic_left (by
    rw [← hP]
    simpa using monic_X_pow_sub_C (1 : ZMod m) hn.ne')
  have hd : s + P.natDegree = n := by
    rw [← dQ,← hQ.natDegree_mul hp,← hP]
    simpa using (natDegree_X_pow_sub_C (n := n) (r := (1 : ZMod m)))
  have dP : P.natDegree = n-s := Nat.add_left_cancel (hd.trans (Nat.add_sub_of_le hs).symm)
  exact window_pad_dvd hm P _ hp (dP.le.trans hl) hQ (dQ.le.trans hr)
    (hP.trans (mul_comm _ _)).dvd

end TongWorld.ArithmeticCuts
