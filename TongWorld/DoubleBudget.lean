import TongWorld.RoundBudget

/-! # A uniform threshold for the doubled integral energy bound -/

namespace TongWorld.ArithmeticCuts

/-- A step of length m above the continuous threshold increases the squared
cost by at most a factor of two once the threshold reaches (√2 + 1)m. -/
theorem below_rounded_double_sqrt {m s N : ℕ} {ε : ℝ}
    (hm : 2 ≤ m) (hs : 0 < s) (hn : 0 < N) (he : 0 < ε)
    {allowZero : Bool} {d : ℕ}
    (hu : (Real.sqrt 2 + 1)*(m:ℝ) ≤ Real.sqrt ((s:ℝ)/N) / ε)
    (hd : d < roundedBudget m s N ε allowZero) :
    (d:ℝ)^2 * (ε^2*N) < 2*s := by
  let u := Real.sqrt ((s:ℝ)/N) / ε
  have heq : u^2 * (ε^2*N) = s := by
    unfold u
    rw [div_pow,Real.sq_sqrt (by positivity),← mul_assoc,
      div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hroot : 0 ≤ Real.sqrt 2 - 1 := by
    nlinarith only [hsq,Real.sqrt_nonneg 2]
  have hstep : u + m ≤ Real.sqrt 2 * u := by
    change (Real.sqrt 2 + 1)*(m:ℝ) ≤ u at hu
    nlinarith only [mul_le_mul_of_nonneg_left hu hroot,
      congrArg (fun x : ℝ => x * m) hsq]
  have hdu : (d:ℝ) < Real.sqrt 2 * u :=
    (Nat.cast_lt.mpr hd).trans_le ((roundedBudget_lt hm hs hn he allowZero).le.trans hstep)
  calc
    (d:ℝ)^2 * (ε^2*N) < (Real.sqrt 2 * u)^2 * (ε^2*N) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hdu (by positivity) (by decide)) (by positivity)
    _ = 2*s := by rw [mul_pow,hsq,mul_assoc,heq]

/-- The simpler sufficient threshold 3m is independent of the support size. -/
theorem below_rounded_double {m s N : ℕ} {ε : ℝ}
    (hm : 2 ≤ m) (hs : 0 < s) (hn : 0 < N) (he : 0 < ε)
    {allowZero : Bool} {d : ℕ}
    (hu : 3*(m:ℝ) ≤ Real.sqrt ((s:ℝ)/N) / ε)
    (hd : d < roundedBudget m s N ε allowZero) :
    (d:ℝ)^2 * (ε^2*N) < 2*s := by
  have hroot : Real.sqrt 2 + 1 ≤ 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact below_rounded_double_sqrt hm hs hn he
    ((mul_le_mul_of_nonneg_right hroot (Nat.cast_nonneg m)).trans hu) hd

/-- Up to 3m−1, that signed residue is an admissible denominator, so
every smaller candidate is at most 3m−2. Above 3m−1 the general step
estimate applies. -/
theorem below_rounded_three_minus_two {m s N : ℕ} {ε : ℝ}
    (hm : 2 ≤ m) (hs : 0 < s) (hn : 0 < N) (he : 0 < ε)
    {allowZero : Bool} {d : ℕ}
    (hu : (3*(m:ℝ)-2) / Real.sqrt 2 < Real.sqrt ((s:ℝ)/N) / ε)
    (hd : d < roundedBudget m s N ε allowZero) :
    (d:ℝ)^2 * (ε^2*N) < 2*s := by
  let u := Real.sqrt ((s:ℝ)/N) / ε
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases h : u ≤ 3*(m:ℝ)-1
  · have heq : u^2 * (ε^2*N) = s := by
      unfold u
      rw [div_pow,Real.sq_sqrt (by positivity),← mul_assoc,
        div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
    have hk : 0 < 3*m-1 := by omega
    have hle : roundedBudget m s N ε allowZero ≤ 3*m-1 := by
      unfold roundedBudget
      apply Nat.sInf_le
      refine ⟨hk,?_,Or.inr (Or.inl ?_)⟩
      · have huk : u ≤ ((3*m-1 : ℕ):ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ 3*m)]
          push_cast
          exact h
        apply (div_le_iff₀ (by positivity)).mpr
        rw [mul_comm]
        exact heq.symm.le.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by unfold u; positivity) huk 2) (by positivity))
      · refine ⟨3,?_⟩
        rw [Nat.cast_sub (by omega : 1 ≤ 3*m)]
        push_cast
        ring
    have hd' : (d:ℝ) ≤ 3*(m:ℝ)-2 := by
      apply le_sub_iff_add_le.mpr
      exact_mod_cast (show d+2 ≤ 3*m by omega)
    have hdu : (d:ℝ) < Real.sqrt 2 * u := by
      rw [mul_comm]
      exact hd'.trans_lt ((div_lt_iff₀ (by positivity)).mp hu)
    calc
      (d:ℝ)^2 * (ε^2*N) < (Real.sqrt 2 * u)^2 * (ε^2*N) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hdu (by positivity) (by decide)) (by positivity)
      _ = 2*s := by rw [mul_pow,hsq,mul_assoc,heq]
  · refine below_rounded_double_sqrt hm hs hn he ?_ hd
    have hroot : Real.sqrt 2 + 1 ≤ (5:ℝ)/2 := by nlinarith only [hsq]
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    exact (mul_le_mul_of_nonneg_right hroot (Nat.cast_nonneg m)).trans
      ((show (5:ℝ)/2*m ≤ 3*(m:ℝ)-1 by linarith only [hm']).trans (le_of_not_ge h))

/-- The uniform threshold 3m/√2 suffices for signed residue budgets. -/
theorem below_rounded_optimal {m s N : ℕ} {ε : ℝ}
    (hm : 2 ≤ m) (hs : 0 < s) (hn : 0 < N) (he : 0 < ε)
    {d : ℕ} (hu : 3 * (m:ℝ) / Real.sqrt 2 ≤ Real.sqrt ((s:ℝ)/N) / ε)
    (hd : d < roundedBudget m s N ε false) :
    (d:ℝ)^2 * (ε^2*N) < 2*s := by
  exact below_rounded_three_minus_two hm hs hn he
    ((div_lt_div_of_pos_right (sub_lt_self _ (by norm_num : (0:ℝ) < 2))
      (by positivity : 0 < Real.sqrt 2)).trans_le hu) hd

end TongWorld.ArithmeticCuts
