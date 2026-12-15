import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! # A logarithmic number of coordinates suffices for the all-cut threshold -/

namespace TongWorld.ArithmeticCuts

private theorem linear_window_growth {d : ℕ} (hd : 20 ≤ d) :
    (d^2+1)^2 ≤ 2*(2^(d-1)-1) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hscale : 3*((k+1)^2+1) ≤ 4*(k^2+1) := by
      nlinarith only [hk,Nat.mul_le_mul_right k hk]
    have hstep : ((k+1)^2+1)^2 ≤ 2*(k^2+1)^2 := by
      nlinarith only [Nat.pow_le_pow_left hscale 2]
    have htwo : 2^k = 2^(k-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [Nat.succ_sub_one]
    omega

/-- The number of bipartitions reaches the required threshold with
only twice the binary logarithm of the modulus plus one coordinates. -/
theorem log_window {p K : ℕ} (hp : 1 ≤ p) (hk : 2*Nat.log 2 p+1 ≤ K) :
    (p/2)^2 ≤ 2*(2^(K-1)-1) := by
  have hp' : p < 2^(Nat.log 2 p+1) :=
    (Nat.lt_pow_iff_log_lt (by decide : 1 < 2) (by omega : p ≠ 0)).mpr (Nat.lt_succ_self _)
  rw [pow_succ] at hp'
  have hsmall : (p/2)^2 < 2^(K-1) := by
    have hhalf : p/2 < 2^Nat.log 2 p := by omega
    refine (Nat.pow_lt_pow_left hhalf (by decide : 2 ≠ 0)).trans_le ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Every divisor of d²+1 has a small enough logarithmic threshold. -/
theorem log_window_le {p d : ℕ} (hp : 1 ≤ p) (hd : 20 ≤ d)
    (hroot : (p:ℤ) ∣ (d:ℤ)^2+1) : 2*Nat.log 2 p+1 ≤ d := by
  have hp' : p ≤ d^2+1 := Nat.le_of_dvd (Nat.succ_pos _) (by exact_mod_cast hroot)
  have hpow := Nat.pow_le_pow_left ((Nat.pow_log_le_self 2 (by omega : p ≠ 0)).trans hp') 2
  rw [← pow_mul, mul_comm (Nat.log 2 p)] at hpow
  have hbound := hpow.trans (linear_window_growth hd)
  have hlt : 2^(2*Nat.log 2 p) < 2^d := by
    have htwo : 2^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    have hpos : 0 < 2^(d-1) := Nat.pow_pos (by decide)
    omega
  change 2*Nat.log 2 p < d
  exact lt_of_not_ge fun h => (not_le_of_gt hlt) (Nat.pow_le_pow_right (by decide) h)

/-- The instance with d coordinates lies below the quadratic threshold
on singleton cuts and reaches the required bound on all cuts. -/
theorem linear_window {p d : ℕ} (hd : 20 ≤ d) (hroot : (p:ℤ) ∣ (d:ℤ)^2+1) :
    2*d < d^2 ∧ (p/2)^2 ≤ 2*(2^(d-1)-1) := by
  have hp : 1 ≤ p := Nat.pos_of_dvd_of_pos (by exact_mod_cast hroot : p ∣ d^2+1)
    (Nat.succ_pos _)
  refine ⟨?_,log_window hp (log_window_le hp hd hroot)⟩
  nlinarith only [hd,Nat.mul_le_mul_right d hd]

end TongWorld.ArithmeticCuts
