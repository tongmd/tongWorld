import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.NumberTheory.Divisors

/-! # The largest divisor compatible with a progression -/

namespace TongWorld.ArithmeticCuts

/-- For positive L this is the greatest divisor k of L for which
the congruence Mx ≡ s modulo k is solvable. -/
def progressionDivisor (L M s : ℕ) : ℕ :=
  (L.divisors.filter fun k => Nat.gcd k M ∣ s).lcm id

theorem dvd_progressionDivisor {L M s k : ℕ} (hL : 0 < L) :
    k ∣ progressionDivisor L M s ↔ k ∣ L ∧ Nat.gcd k M ∣ s := by
  let S := L.divisors.filter fun a => Nat.gcd a M ∣ s
  change k ∣ S.lcm id ↔ _
  constructor
  · intro hk
    have hD : S.lcm id ∣ L := Finset.lcm_dvd fun _ h =>
      (Nat.mem_divisors.mp (Finset.mem_filter.mp h).1).1
    refine ⟨hk.trans hD,(Nat.gcd_dvd_gcd_of_dvd_left M hk).trans ?_⟩
    -- Write the lcm as gcd(lcm, M) times a positive cofactor u.
    obtain ⟨u,hu⟩ := Nat.gcd_dvd_left (S.lcm id) M
    have hpos : 0 < u := Nat.pos_of_ne_zero fun he =>
      (Nat.pos_of_dvd_of_pos hD hL).ne' (by rw [hu,he,mul_zero])
    apply Nat.dvd_of_mul_dvd_mul_right hpos
    rw [← hu]
    apply Finset.lcm_dvd
    intro a ha
    have h₁ : a ∣ S.lcm id := Finset.dvd_lcm ha
    have h₂ : a ∣ M * u := h₁.trans (by
      rw [hu]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) dvd_rfl)
    exact (Nat.dvd_gcd_mul_iff_dvd_mul.mpr h₂).trans
      (Nat.mul_dvd_mul (Finset.mem_filter.mp ha).2 dvd_rfl)
  · rintro ⟨hk,hg⟩
    have h : k ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk,hL.ne'⟩,hg⟩
    exact Finset.dvd_lcm h

end TongWorld.ArithmeticCuts
