import TongWorld.RoundBudget

/-! # The half-modulus threshold for three independent cuts -/

namespace TongWorld.ArithmeticCuts

/-- Below the first admissible signed denominator the energy budget
is strictly less than four units per missing dimension. At multiples
of the modulus, the preceding signed residue improves four to three. -/
theorem below_half_budget {s N m d : ℕ} {ε : ℝ}
    (hs : 0 < s) (hn : 0 < N) (hm : 3 ≤ m) (hd : 0 < d) (he : 0 < ε)
    (hu : ((m:ℝ)-2)/2 < Real.sqrt ((s:ℝ)/N) / ε)
    (hlt : d < roundedBudget m s N ε false) :
    (d:ℝ)^2 * (ε^2*N) < 4*s ∧ (m ∣ d → (d:ℝ)^2 * (ε^2*N) < 3*s) := by
  let u := Real.sqrt ((s:ℝ)/N) / ε
  change ((m:ℝ)-2)/2 < u at hu
  have hu0 : 0 < u := by unfold u; positivity
  have heq : u^2 * (ε^2*N) = s := by
    unfold u
    rw [div_pow,Real.sq_sqrt (by positivity),← mul_assoc,
      div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
  have before (k : ℕ) (hk : 0 < k)
      (hr : (m:ℤ) ∣ (k:ℤ)-1 ∨ (m:ℤ) ∣ (k:ℤ)+1) (huk : u ≤ k) : d < k := by
    apply hlt.trans_le
    unfold roundedBudget
    apply Nat.sInf_le
    refine ⟨hk,?_,hr.imp_right Or.inl⟩
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact heq.symm.le.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hu0.le huk 2) (by positivity))
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · have hdu : (d:ℝ) < 2*u := by
      by_cases h : u ≤ (m:ℝ)-1
      · have hk := before (m-1) (by omega) (Or.inr (by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_add_cancel])) (by
          rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one])
        have hk' : (d:ℝ)+2 ≤ m := by exact_mod_cast (show d+2 ≤ m by omega)
        linarith only [hk',hu]
      by_cases h' : (m:ℝ) ≤ u
      · have hstep : (d:ℝ) < u + m := (Nat.cast_lt.mpr hlt).trans
          (roundedBudget_lt (by omega : 2 ≤ m) hs hn he false)
        linarith only [hstep,h']
      have hk := before (m+1) (by omega) (Or.inl (by
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right])) (by
        rw [Nat.cast_add, Nat.cast_one]
        linarith only [h'])
      have hk' : (d:ℝ) ≤ m := by exact_mod_cast (show d ≤ m by omega)
      linarith only [hk',hm',h]
    calc
      (d:ℝ)^2 * (ε^2*N) < (2*u)^2 * (ε^2*N) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hdu (by positivity) (by decide)) (by positivity)
      _ = 4*s := by rw [mul_pow,mul_assoc,heq]; norm_num
  · intro hdiv
    have hd3 : 3 ≤ d := hm.trans (Nat.le_of_dvd hd hdiv)
    have hd3' : (3:ℝ) ≤ d := by exact_mod_cast hd3
    have hprev : (d:ℝ)-1 < u := by
      by_contra! h
      have hlt' := before (d-1) (by omega) (Or.inr (by
        rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
        exact_mod_cast hdiv)) (by rwa [Nat.cast_sub hd, Nat.cast_one])
      omega
    have hdu : (d:ℝ) < 3/2*u := by linarith only [hprev,hd3']
    calc
      (d:ℝ)^2 * (ε^2*N) < (3/2*u)^2 * (ε^2*N) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hdu (by positivity) (by decide)) (by positivity)
      _ = (3/2:ℝ)^2 * s := by rw [mul_pow,mul_assoc,heq]
      _ < 3*s := mul_lt_mul_of_pos_right (by norm_num) (by positivity)

/-- The normalized endpoint of the first gap exceeds any fixed constant
below one half for arbitrarily large odd prime moduli. -/
theorem half_budget_prime {c : ℝ} (hc : c < 1/2) (M : ℕ) :
    ∃ p : ℕ, M ≤ p ∧ 5 ≤ p ∧ Nat.Prime p ∧ c * (p:ℝ) < ((p:ℝ)-2)/2 := by
  have hc' : 0 < 1/2-c := sub_pos.mpr hc
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (1/2-c))
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max (max M 5) n)
  refine ⟨p,by omega,by omega,hprime,?_⟩
  have hnp : (n:ℝ) ≤ p := by exact_mod_cast (show n ≤ p by omega)
  linarith only [(div_lt_iff₀ hc').mp (hn.trans_le hnp)]

end TongWorld.ArithmeticCuts
