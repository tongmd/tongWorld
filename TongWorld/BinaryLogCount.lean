import TongWorld.BinaryExceptions
import TongWorld.BinaryCount

/-! # Logarithmically many errors from dropping the opposite corner -/

namespace TongWorld.ArithmeticCuts
open Filter
open scoped Classical

variable {m K C : ℕ}

private theorem miss_mono (m K : ℕ) : Monotone (binaryMissCount m K) := by
  intro n k h
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc le_rfl h))

private theorem miss_scale (hK : 0 < K) (hC : 2 ≤ C) {N : ℕ} (hN : K*C ≤ N) :
    ∃ t : ℕ, 1 ≤ t ∧ K*C^t ≤ N ∧ N < K*C^(t+1) := by
  have hc : C ≤ N/K := (Nat.le_div_iff_mul_le hK).mpr (by rwa [mul_comm])
  have hp : 0 < N/K := by omega
  refine ⟨Nat.log C (N/K),Nat.le_log_of_pow_le hC (by rwa [pow_one]),?_,?_⟩
  · rw [mul_comm,← Nat.le_div_iff_mul_le hK]
    exact Nat.pow_log_le_self C hp.ne'
  · rw [mul_comm,← Nat.div_lt_iff_lt_mul hK]
    exact Nat.lt_pow_succ_log_self hC _

/-- For every sufficiently high starting point and every fixed even
modulus, the count up to N is bounded above and below by positive
multiples of log N. -/
theorem binary_miss_log (hm : 2 ≤ m) (hev : Even m)
    (hK : 2000*m ≤ K) (hK' : 2*m^2 ≤ K) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ N : ℕ in atTop,
      a*Real.log N ≤ (binaryMissCount m K N:ℝ) ∧
      (binaryMissCount m K N:ℝ) ≤ b*Real.log N := by
  have hp : 0 < K := by omega
  obtain ⟨C,hC,hL⟩ := binary_miss_window hm hev
  have hc : 0 < C := by omega
  have h : ∀ t : ℕ, t ≤ binaryMissCount m K (K*C^t) ∧
      binaryMissCount m K (K*C^t) ≤ (8*m^2*C)*t :=
    binary_miss_count hp hC (fun k hk => hL k (hK.trans hk) (hK'.trans hk))
      (fun _ _ hn => binary_miss_gap hm hev (hK.trans hn) (hK'.trans hn))
  have hcl : 0 < Real.log C := Real.log_pos (by exact_mod_cast (show 1 < C by omega))
  have hkl : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hp)
  let B := (8*m^2*C:ℕ)
  have hB : 0 < (B:ℝ) := by unfold B; positivity
  refine ⟨1/(Real.log K+2*Real.log C),2*(B:ℝ)/Real.log C,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (K*C)] with N hN
  obtain ⟨t,ht,hl,hu⟩ := miss_scale hp hC hN
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hl' : Real.log ((K:ℝ)*C^t) ≤ Real.log N :=
    Real.log_le_log (by positivity) (by exact_mod_cast hl)
  have hu' : Real.log N ≤ Real.log ((K:ℝ)*C^(t+1)) :=
    Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < K*C) hN))
      (by exact_mod_cast hu.le)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hl' hu'
  rw [Nat.cast_add,Nat.cast_one] at hu'
  have h₁ := (h t).1.trans (miss_mono m K hl)
  have h₂ := (miss_mono m K hu.le).trans (h (t+1)).2
  constructor
  · refine le_trans ?_ (Nat.cast_le.mpr h₁)
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    linarith only [hu',mul_le_mul_of_nonneg_right ht' hkl,
      mul_le_mul_of_nonneg_right ht' hcl.le]
  · refine (Nat.cast_le.mpr h₂).trans ?_
    change ((B*(t+1):ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div,le_div_iff₀ hcl]
    have htL : ((t:ℝ)+1)*Real.log C ≤ 2*Real.log N := by
      linarith only [hl',hkl,mul_le_mul_of_nonneg_right ht' hcl.le]
    linarith only [mul_le_mul_of_nonneg_left htL hB.le]

end TongWorld.ArithmeticCuts
