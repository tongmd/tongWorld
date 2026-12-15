import TongWorld.ManyBudget
import Mathlib.Data.Nat.Factorization.PrimePow

/-! # Intermediate precision over a prime-power modulus -/

namespace TongWorld.ArithmeticCuts

/-- For a prime power, passing to the next denominator suffices to
restore coprimality whenever the first candidate is not a unit. -/
noncomputable def powerBudget (m s N : ℕ) (ε : ℝ) : ℕ :=
  let d := manyBudget m s N ε
  if Nat.Coprime m d then d else d+1

variable {s N m d : ℕ} {ε : ℝ}

private theorem next_coprime (hm : IsPrimePow m) (hc : ¬ Nat.Coprime m d) :
    Nat.Coprime m (d+1) := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hm
  rw [Nat.coprime_pow_left_iff hk] at hc ⊢
  have hd := hp.dvd_iff_not_coprime.mpr hc
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hone : p ∣ 1 := by simpa using Nat.dvd_sub h hd
  exact hp.ne_one (Nat.dvd_one.mp hone)

/-- For an even prime power at least five, the integer immediately
above the midpoint is odd. Thus a nonunit above the ceiling of the
midpoint always has distance at most that ceiling minus two from m. -/
private theorem midpoint_gap (hm : IsPrimePow m) (hm5 : 5 ≤ m)
    (hc : ¬ Nat.Coprime m d) (h : (m+1)/2 < d) :
    m + 2 ≤ d + (m+1)/2 := by
  by_contra! hbad
  have heq : 2*d - m = 2 := by omega
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hm
  have hpd := hp.dvd_iff_not_coprime.mpr ((Nat.coprime_pow_left_iff hk p d).not.mp hc)
  have hp2 : p ∣ 2 := by
    have hdiv := Nat.dvd_sub (dvd_mul_of_dvd_right hpd 2) (dvd_pow_self p hk.ne')
    rwa [heq] at hdiv
  have hpeq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
  subst p
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    rw [show k = 1 by omega, pow_one] at hm5
    omega
  have h4 : 4 ∣ 2^k := pow_dvd_pow 2 hk2
  omega

private theorem power_scale (hn : 0 < N) (he : 0 < ε) :
    (Real.sqrt ((s:ℝ)/N) / ε)^2 * (ε^2*N) = s := by
  rw [div_pow, Real.sq_sqrt (by positivity), ← mul_assoc,
    div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]

theorem power_budget_upper (hs : 0 < s) (hn : 0 < N) (hm : IsPrimePow m)
    (hm5 : 5 ≤ m) (he : 0 < ε)
    (hu : 1 < Real.sqrt ((s:ℝ)/N)/ε ∧ Real.sqrt ((s:ℝ)/N)/ε ≤ (m:ℝ)-1) :
    let d := powerBudget m s N ε
    0 < d ∧ d ≤ m-1 ∧ Nat.Coprime m d ∧
      (s:ℝ)*((d:ℝ)-m)^2/(d:ℝ)^2 ≤ ε^2*N := by
  let u := Real.sqrt ((s:ℝ)/N) / ε
  let a := manyBudget m s N ε
  let d := powerBudget m s N ε
  have hu0 : 0 < u := by unfold u; positivity
  have ham : a ≤ m-1 := by
    refine max_le (by omega) (Nat.ceil_le.mpr ?_)
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hu.2]
  have ha : 0 < a := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hstep : a ≤ d ∧ d ≤ m-1 ∧ Nat.Coprime m d := by
    change let k := if Nat.Coprime m a then a else a+1
           a ≤ k ∧ k ≤ m-1 ∧ Nat.Coprime m k
    dsimp only
    split
    · rename_i h
      exact ⟨le_rfl,ham,h⟩
    · rename_i h
      have hnot : a ≠ m-1 := by
        intro heq
        rw [heq] at h
        exact h ((Nat.coprime_self_sub_right (by omega : 1 ≤ m)).mpr (Nat.coprime_one_right m))
      exact ⟨by omega,by omega,next_coprime hm h⟩
  obtain ⟨had,hdm,hcop⟩ := hstep
  have hd := ha.trans_le had
  refine ⟨hd,hdm,hcop,?_⟩
  have hceil : (m:ℝ)*u/(u+1) ≤ d :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans had))
  have hmul : ((m:ℝ)-d)*u ≤ d := by
    linarith only [(div_le_iff₀ (by positivity : 0 < u+1)).mp hceil]
  have hnn : 0 ≤ ((m:ℝ)-d)*u :=
    mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega : d ≤ m))) hu0.le
  have heq : u^2 * (ε^2*N) = s := power_scale hn he
  apply (div_le_iff₀ (by positivity : 0 < (d:ℝ)^2)).mpr
  calc
    (s:ℝ)*((d:ℝ)-m)^2 = (((m:ℝ)-d)*u)^2 * (ε^2*N) := by
      rw [mul_pow,mul_assoc,heq]
      ring
    _ ≤ (d:ℝ)^2 * (ε^2*N) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hnn hmul 2) (by positivity)
    _ = _ := mul_comm _ _

theorem power_budget_alternatives (hs : 0 < s) (hn : 0 < N) (hm : IsPrimePow m)
    (hm5 : 5 ≤ m) (he : 0 < ε)
    (hu : 1 < Real.sqrt ((s:ℝ)/N)/ε ∧ Real.sqrt ((s:ℝ)/N)/ε ≤ (m:ℝ)-1)
    (hd : 0 < d) (hlt : d < powerBudget m s N ε) :
    d < m ∧ (d < manyBudget m s N ε ∨
      (d = manyBudget m s N ε ∧ ¬ Nat.Coprime m d ∧
        (d:ℝ)^2*(ε^2*N) < (((m+1)/2:ℕ):ℝ)^2*s)) := by
  have hle := (power_budget_upper hs hn hm hm5 he hu).2.1
  refine ⟨by omega,?_⟩
  by_cases h : d < manyBudget m s N ε
  · exact Or.inl h
  dsimp only [powerBudget] at hlt
  split at hlt
  · exact (h hlt).elim
  rename_i hc
  have hd' : d = manyBudget m s N ε := by omega
  rw [← hd'] at hc
  refine Or.inr ⟨hd',hc,?_⟩
  let u := Real.sqrt ((s:ℝ)/N) / ε
  let q := (m+1)/2
  have hu0 : 0 < u := by unfold u; positivity
  have hmul : (d:ℝ) < (q:ℝ)*u := by
    by_cases hq : d ≤ q
    · exact lt_of_lt_of_le (lt_mul_of_one_lt_right (by positivity : (0:ℝ) < d) hu.1)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hu0.le)
    have hmq : (m:ℝ) + 2 ≤ d + (q:ℝ) := by
      exact_mod_cast midpoint_gap hm hm5 hc (lt_of_not_ge hq)
    have hq0 : 0 < q := by unfold q; omega
    have hprev : (d:ℝ)-1 < (m:ℝ)*u/(u+1) := by
      rw [show (d:ℝ)-1 = ((d-1:ℕ):ℝ) by rw [Nat.cast_sub hd, Nat.cast_one]]
      apply Nat.lt_ceil.mp
      change d = max 1 ⌈(m:ℝ)*u/(u+1)⌉₊ at hd'
      omega
    have hprev' := (lt_div_iff₀ (by positivity : 0 < u+1)).mp hprev
    change 1 < u ∧ _ at hu
    linarith only [hprev',hu.1,mul_le_mul_of_nonneg_right hmq hu0.le]
  have heq : u^2 * (ε^2*N) = s := power_scale hn he
  calc
    (d:ℝ)^2*(ε^2*N) < ((q:ℝ)*u)^2*(ε^2*N) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hmul (by positivity) (by decide)) (by positivity)
    _ = (q:ℝ)^2*s := by rw [mul_pow,mul_assoc,heq]

end TongWorld.ArithmeticCuts
