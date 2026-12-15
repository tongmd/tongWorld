import TongWorld.RoundBudget

/-! # Denominators in the intermediate precision range -/

namespace TongWorld.ArithmeticCuts

/-- The least positive denominator for which the residue d−m has
absolute value at most d/u, when 1 < u ≤ m−1. -/
noncomputable def manyBudget (m s N : ℕ) (ε : ℝ) : ℕ :=
  let u := Real.sqrt ((s:ℝ)/N) / ε
  max 1 ⌈(m:ℝ)*u/(u+1)⌉₊

variable {s N m d : ℕ} {ε : ℝ}

private theorem many_budget_lt (hs : 0 < s) (hn : 0 < N) (hm : 0 < m)
    (hm5 : 5 ≤ m) (he : 0 < ε) (hu : Real.sqrt ((s:ℝ)/N)/ε ≤ (m:ℝ)-1) :
    manyBudget m s N ε < m := by
  have hle : manyBudget m s N ε ≤ m-1 := by
    refine max_le (by omega) (Nat.ceil_le.mpr ?_)
    rw [Nat.cast_sub hm, Nat.cast_one]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hu]
  omega

private theorem many_energy (hn : 0 < N) (he : 0 < ε) :
    (Real.sqrt ((s:ℝ)/N) / ε)^2 * (ε^2*N) = s := by
  rw [div_pow, Real.sq_sqrt (by positivity), ← mul_assoc,
    div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]

/-- The rounded denominator lies below the prime modulus and the
negative representative of its residue meets the energy budget. -/
theorem many_budget_upper (hs : 0 < s) (hn : 0 < N) (hm : Nat.Prime m)
    (hm5 : 5 ≤ m) (he : 0 < ε)
    (hu : 1 < Real.sqrt ((s:ℝ)/N)/ε ∧ Real.sqrt ((s:ℝ)/N)/ε ≤ (m:ℝ)-1) :
    let d := manyBudget m s N ε
    0 < d ∧ Nat.Coprime m d ∧ (s:ℝ)*((d:ℝ)-m)^2/(d:ℝ)^2 ≤ ε^2*N := by
  let u := Real.sqrt ((s:ℝ)/N) / ε
  let d := manyBudget m s N ε
  have hd : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hd' : d < m := many_budget_lt hs hn hm.pos hm5 he hu.2
  refine ⟨hd,hm.coprime_iff_not_dvd.mpr (fun h => not_le_of_gt hd' (Nat.le_of_dvd hd h)),?_⟩
  have hu0 : 0 < u := by unfold u; positivity
  have hceil : (m:ℝ)*u/(u+1) ≤ d :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hmul : ((m:ℝ)-d)*u ≤ d := by
    linarith only [(div_le_iff₀ (by positivity : 0 < u+1)).mp hceil]
  have hnn : 0 ≤ ((m:ℝ)-d)*u := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hd'.le)) hu0.le
  have heq : u^2 * (ε^2*N) = s := many_energy hn he
  apply (div_le_iff₀ (by positivity : 0 < (d:ℝ)^2)).mpr
  calc
    (s:ℝ)*((d:ℝ)-m)^2 = (((m:ℝ)-d)*u)^2 * (ε^2*N) := by
      rw [mul_pow,mul_assoc,heq]
      ring
    _ ≤ (d:ℝ)^2 * (ε^2*N) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hnn hmul 2) (by positivity)
    _ = _ := mul_comm _ _

/-- Every smaller positive denominator has a least absolute residue
strictly too large for the prescribed energy. -/
theorem many_budget_lower_general (hs : 0 < s) (hn : 0 < N) (hm : 0 < m)
    (hm5 : 5 ≤ m) (he : 0 < ε)
    (hu : 1 < Real.sqrt ((s:ℝ)/N)/ε ∧ Real.sqrt ((s:ℝ)/N)/ε ≤ (m:ℝ)-1)
    (hd : 0 < d) (hlt : d < manyBudget m s N ε) :
    ∃ q : ℕ, q^2 ≤ (m/2)^2 ∧ (∀ x : ℤ, x.natAbs < q → ¬(m:ℤ) ∣ (d:ℤ)-x) ∧
      (d:ℝ)^2*(ε^2*N) < (q:ℝ)^2*s := by
  let u := Real.sqrt ((s:ℝ)/N) / ε
  let q := min d (m-d)
  have hdm : d < m := hlt.trans (many_budget_lt hs hn hm hm5 he hu.2)
  have hhalf : q ≤ m/2 := by unfold q; omega
  refine ⟨q,Nat.pow_le_pow_left hhalf 2,?_,?_⟩
  · intro x hx hdiv
    have hq1 : q ≤ d := min_le_left _ _
    have hq2 : q ≤ m-d := min_le_right _ _
    have := Int.le_of_dvd (by omega) hdiv
    omega
  · have hceil : (d:ℝ) < (m:ℝ)*u/(u+1) := by
      apply Nat.lt_ceil.mp
      change d < max 1 ⌈(m:ℝ)*u/(u+1)⌉₊ at hlt
      omega
    have hu0 : 0 < u := by unfold u; positivity
    have hmul : (d:ℝ) < (q:ℝ)*u := by
      by_cases h : d ≤ m-d
      · rw [show q = d from min_eq_left h]
        exact lt_mul_of_one_lt_right (by positivity) hu.1
      · rw [show q = m-d from min_eq_right (le_of_not_ge h), Nat.cast_sub hdm.le]
        linarith only [(lt_div_iff₀ (by positivity : 0 < u+1)).mp hceil]
    have heq : u^2 * (ε^2*N) = s := many_energy hn he
    calc
      (d:ℝ)^2*(ε^2*N) < ((q:ℝ)*u)^2*(ε^2*N) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hmul (by positivity) (by decide)) (by positivity)
      _ = (q:ℝ)^2*s := by rw [mul_pow,mul_assoc,heq]

theorem many_budget_lower (hs : 0 < s) (hn : 0 < N) (hm : Nat.Prime m)
    (hm5 : 5 ≤ m) (he : 0 < ε)
    (hu : 1 < Real.sqrt ((s:ℝ)/N)/ε ∧ Real.sqrt ((s:ℝ)/N)/ε ≤ (m:ℝ)-1)
    (hd : 0 < d) (hlt : d < manyBudget m s N ε) :
    ∃ q : ℕ, q^2 ≤ (m/2)^2 ∧ (∀ x : ℤ, x.natAbs < q → ¬(m:ℤ) ∣ (d:ℤ)-x) ∧
      (d:ℝ)^2*(ε^2*N) < (q:ℝ)^2*s :=
  many_budget_lower_general hs hn hm.pos hm5 he hu hd hlt

end TongWorld.ArithmeticCuts
