import TongWorld.DoubleBudget

/-! # The tripled integral energy bound below the rounded threshold -/

namespace TongWorld.ArithmeticCuts

/-- Up to the signed residue 2m−1, a smaller denominator is at most 2m−2.
Above it, rounding by less than m increases the denominator by a factor
of at most 5/3, whose square is strictly below three. -/
theorem below_rounded_triple {m s N : ℕ} {ε : ℝ}
    (hm : 2 ≤ m) (hs : 0 < s) (hn : 0 < N) (he : 0 < ε)
    {allowZero : Bool} {d : ℕ}
    (hu : (2*(m:ℝ)-2) / Real.sqrt 3 < Real.sqrt ((s:ℝ)/N) / ε)
    (hd : d < roundedBudget m s N ε allowZero) :
    (d:ℝ)^2 * (ε^2*N) < 3*s := by
  let u := Real.sqrt ((s:ℝ)/N) / ε
  have hu0 : 0 < u := by unfold u; positivity
  have heq : u^2 * (ε^2*N) = s := by
    unfold u
    rw [div_pow,Real.sq_sqrt (by positivity),← mul_assoc,
      div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdu : (d:ℝ) < Real.sqrt 3 * u := by
    by_cases h : u ≤ 2*(m:ℝ)-1
    · have hk : 0 < 2*m-1 := by omega
      have hle : roundedBudget m s N ε allowZero ≤ 2*m-1 := by
        unfold roundedBudget
        apply Nat.sInf_le
        refine ⟨hk,?_,Or.inr (Or.inl ?_)⟩
        · have huk : u ≤ ((2*m-1 : ℕ):ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]
            push_cast
            exact h
          apply (div_le_iff₀ (by positivity)).mpr
          rw [mul_comm]
          exact heq.symm.le.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hu0.le huk 2) (by positivity))
        · refine ⟨2,?_⟩
          rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]
          push_cast
          ring
      have hd' : (d:ℝ) ≤ 2*(m:ℝ)-2 := by
        apply le_sub_iff_add_le.mpr
        exact_mod_cast (show d+2 ≤ 2*m by omega)
      rw [mul_comm]
      exact hd'.trans_lt ((div_lt_iff₀ (by positivity)).mp hu)
    · have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
      have hroot : (5:ℝ)/3 < Real.sqrt 3 := by
        nlinarith only [hsq,Real.sqrt_nonneg 3]
      calc
        (d:ℝ) < u + m := (Nat.cast_lt.mpr hd).trans (roundedBudget_lt hm hs hn he allowZero)
        _ ≤ 5/3*u := by linarith only [hm',h]
        _ < Real.sqrt 3 * u := mul_lt_mul_of_pos_right hroot hu0
  calc
    (d:ℝ)^2 * (ε^2*N) < (Real.sqrt 3 * u)^2 * (ε^2*N) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hdu (by positivity) (by decide)) (by positivity)
    _ = 3*s := by rw [mul_pow,hsq,mul_assoc,heq]

end TongWorld.ArithmeticCuts
