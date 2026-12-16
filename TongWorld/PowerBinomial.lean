import Mathlib.Data.Nat.Multiplicity

/-! # Divisibility of binomial coefficients at a prime-power period -/

namespace TongWorld.ArithmeticCuts

/-- Modulo p^(b+1), the nonzero coefficients occur exactly at multiples of p^a. -/
theorem power_coeff_dvd_iff {p a b i : ℕ} (hp : p.Prime) (hi : i ≤ p^(a+b)) :
    p^(b+1) ∣ Nat.choose (p^(a+b)) i ↔ ¬ p^a ∣ i := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp [show p^(b+1) ≠ 1 from (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero b)).ne']
  have hf := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one,h⟩
  have hc := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one,Nat.choose_pos hi⟩
  rw [hc.pow_dvd_iff_le_multiplicity,hf.pow_dvd_iff_le_multiplicity,
    multiplicity_eq_of_emultiplicity_eq_some (hp.emultiplicity_choose_prime_pow hi h.ne')]
  omega

theorem power_coeff_low_general {p a b i : ℕ} (hp : p.Prime) (hi : 0 < i) (hs : i < p^a) :
    p^(b+1) ∣ Nat.choose (p^(a+b)) i := by
  have hle : p^a ≤ p^(a+b) := Nat.pow_le_pow_right hp.pos (Nat.le_add_right _ _)
  exact (power_coeff_dvd_iff hp (hs.le.trans hle)).mpr fun hd => not_le_of_gt hs (Nat.le_of_dvd hi hd)

/-- The first positive index surviving reduction has valuation exactly b. -/
theorem power_coeff_edge_general {p a b : ℕ} (hp : p.Prime) :
    p^b ∣ Nat.choose (p^(a+b)) (p^a) ∧ ¬ p^(b+1) ∣ Nat.choose (p^(a+b)) (p^a) := by
  have hle : p^a ≤ p^(a+b) := Nat.pow_le_pow_right hp.pos (Nat.le_add_right _ _)
  apply emultiplicity_eq_coe.mp
  rw [hp.emultiplicity_choose_prime_pow hle (pow_ne_zero a hp.ne_zero),
    multiplicity_pow_self_of_prime hp.prime,Nat.add_sub_cancel_left]

theorem power_coeff_low {p a i : ℕ} (hp : p.Prime) (hi : 0 < i) (hs : i < p^a) :
    p^2 ∣ Nat.choose (p^(a+1)) i :=
  power_coeff_low_general (b:=1) hp hi hs

theorem power_coeff_edge {p a : ℕ} (hp : p.Prime) :
    ¬ p^2 ∣ Nat.choose (p^(a+1)) (p^a) :=
  (power_coeff_edge_general (a:=a) (b:=1) hp).2

end TongWorld.ArithmeticCuts
