import TongWorld.BinaryRounding
import Mathlib.Data.Nat.Factorization.Basic

/-! # Valuations of actual unrestricted binary minima at modulus two -/

namespace TongWorld.ArithmeticCuts

/-- Every even grid size from 24 on is the least possible denominator at its
own two-unit energy threshold. -/
theorem binary_realize_even {d : ℕ} (hd : 24 ≤ d) (heven : Even d) :
    cyclicMinimum 2 2 (Real.sqrt 2 / d) false = d := by
  have hd' : (24:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith only [hd']
  have he : 0 < Real.sqrt 2 / d := by positivity
  have hu : Real.sqrt 2 / d * ((2:ℕ):ℝ) ≤ 1/8 := by
    rw [Nat.cast_ofNat,div_mul_eq_mul_div,div_le_iff₀ hp]
    have hs : Real.sqrt 2 ≤ 3/2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith only [hs,hd']
  rw [binary_rounding le_rfl he hu false (by simp)]
  have heq : Real.sqrt 2 / (Real.sqrt 2 / d) = (d:ℝ) := div_div_cancel₀ (by positivity)
  apply le_antisymm
  · unfold binaryBudget
    refine Nat.sInf_le ⟨by omega,(binary_scale_iff he).mpr heq.le,Or.inl ?_⟩
    have hdvd := even_iff_two_dvd.mp heven
    omega
  · have h := (binary_scale_iff he).mp (binaryBudget_spec le_rfl he).2.1
    rw [heq] at h
    exact_mod_cast h

private theorem binary_odd_factor {K : ℕ} (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
      ∃ n : ℕ, cyclicMinimum 2 2 ε false = 2^K * (2*n+1) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 24 (Real.sqrt 2 / δ))
  let d := 2^K * (2*n+1)
  have hnd : n ≤ d := le_trans (by omega : n ≤ 2*n+1)
    (Nat.le_mul_of_pos_left _ (by positivity))
  have hd : 24 ≤ d := by
    have hn' : 24 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn)
    omega
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlt : Real.sqrt 2 / d < δ := by
    rw [div_lt_iff₀ hp,mul_comm,← div_lt_iff₀ hδ]
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hn) (Nat.cast_le.mpr hnd)
  have hev : Even d :=
    even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 hK.ne') _)
  exact ⟨_,by positivity,hlt,n,binary_realize_even hd hev⟩

/-- Each positive two-adic order recurs for arbitrarily small tolerances. -/
theorem binary_realize_valuation {K : ℕ} (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ padicValNat 2 (cyclicMinimum 2 2 ε false) = K := by
  obtain ⟨ε,he,hu,n,hn⟩ := binary_odd_factor hK hδ
  refine ⟨ε,he,hu,?_⟩
  rw [hn,← Nat.factorization_def _ Nat.prime_two,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*n+1),
    Nat.prime_two.factorization_pow,Finsupp.single_eq_same,add_zero]

/-- High precision alone neither bounds the two-adic order of the actual
unrestricted minimum nor forces it to increase without bound. -/
theorem binary_oscillation (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ 2^K ∣ cyclicMinimum 2 2 ε false) ∧
    (∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ cyclicMinimum 2 2 ε false ≡ 2 [MOD 4]) := by
  constructor
  · obtain ⟨ε,he,hu,n,hn⟩ := binary_odd_factor (Nat.succ_pos K) hδ
    refine ⟨ε,he,hu,?_⟩
    rw [hn,pow_succ,mul_assoc]
    exact dvd_mul_right _ _
  · obtain ⟨ε,he,hu,n,hn⟩ := binary_odd_factor (by decide : 0 < 1) hδ
    refine ⟨ε,he,hu,?_⟩
    rw [hn,pow_one]
    unfold Nat.ModEq
    omega

end TongWorld.ArithmeticCuts
