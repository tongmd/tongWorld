import Mathlib.Data.Nat.Factorization.Basic

/-! # The part of the order supported on the correction primes -/

namespace TongWorld.ArithmeticCuts

/-- Keep all powers of primes dividing m, even if those powers do not divide m. -/
def supportedOrder (N m : ℕ) : ℕ := Nat.gcd N (m^N)

variable {N m : ℕ}

theorem supported_order_split (hN : 0 < N) (hm : 0 < m) :
    ∃ u : ℕ, N = u * supportedOrder N m ∧ Nat.Coprime u m := by
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left N (m^N)
  change N = supportedOrder N m * u at hu
  have hp : 0 < supportedOrder N m := Nat.gcd_pos_of_pos_left _ hN
  have hpu : u ≠ 0 := by intro h; rw [h,mul_zero] at hu; omega
  refine ⟨u,hu.trans (mul_comm _ _),Nat.coprime_of_dvd ?_⟩
  intro p hprime hpu' hpm
  have hv := hprime.factorization_pos_of_dvd hm.ne' hpm
  have hn : N.factorization p ≤ N := Nat.factorization_le_of_le_pow
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hprime.two_le _))
  have ht : N.factorization p ≤ (m^N).factorization p := by
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact hn.trans (Nat.le_mul_of_pos_right _ hv)
  have he : (supportedOrder N m).factorization p = N.factorization p := by
    rw [supportedOrder,Nat.factorization_gcd hN.ne' (pow_ne_zero _ hm.ne'),Finsupp.inf_apply]
    exact min_eq_left ht
  have h := congrArg (fun n : ℕ => n.factorization p) hu
  change N.factorization p = (supportedOrder N m*u).factorization p at h
  rw [Nat.factorization_mul hp.ne' hpu,Finsupp.add_apply,he] at h
  have hv' := hprime.factorization_pos_of_dvd hpu hpu'
  omega

theorem supported_coprime (h : Nat.Coprime N m) : supportedOrder N m = 1 :=
  (h.pow_right N).gcd_eq_one

theorem supported_prime_square {p : ℕ} (hp : p.Prime) (m : ℕ) :
    supportedOrder (p^2) m = if p ∣ m then p^2 else 1 := by
  split
  next h =>
    have h2 : 2 ≤ p^2 := le_trans hp.two_le (Nat.le_self_pow (by decide) _)
    exact Nat.gcd_eq_left ((pow_dvd_pow_of_dvd h 2).trans (pow_dvd_pow m h2))
  next h => exact supported_coprime ((hp.coprime_iff_not_dvd.mpr h).pow_left 2)

end TongWorld.ArithmeticCuts
