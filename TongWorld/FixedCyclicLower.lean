import TongWorld.ToleranceLower

/-! # Denominator obstruction for cyclic addition at fixed dimension -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {N m d : ℕ} {ε : ℝ}

/-- A Latin slice at or below the mean energy supplies the rank-one
volume bound, with a logarithmic loss independent of the dimension. -/
theorem fixed_cyclic_lower_log (hn : 2 ≤ N) (hm : 2 ≤ m)
    (he : 0 < ε) (hu : ε ≤ 1) (hf : CyclicFeasible N m d ε) :
    ((N:ℝ)-1) * Real.log ε⁻¹ - 1/2 ≤ Real.log d := by
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨hd,a,b,c,A,G,E,ha,h,hE⟩ := hf
  rw [← Fintype.card_fin N] at hn ⊢
  apply rank_one_tolerance_lower hn (cyclicDecoder_latin N) hm hd a b c A G E ha _ he hu
    (by simpa only [Fintype.card_fin] using hE)
  intro i j k
  rw [h]
  by_cases hij : cyclicDecoder i j = k <;> simp [hij]

/-- Only a constant factor of two is lost outside the power of ε.
No coprimality is required of d. -/
theorem fixed_cyclic_lower_const (hn : 2 ≤ N) (hm : 2 ≤ m)
    (he : 0 < ε) (hu : ε ≤ 1) (hf : CyclicFeasible N m d ε) :
    1 ≤ (d:ℝ) * (2 * ε^(N-1)) := by
  have hd := hf.1
  have h := fixed_cyclic_lower_log hn hm he hu hf
  rw [Real.log_inv] at h
  have h2 : 1/2 ≤ Real.log 2 := by
    have h0 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h0
    linarith only [h0]
  rw [← Real.log_le_log_iff (by norm_num) (by positivity), Real.log_one,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  linarith only [h,h2]

theorem fixed_cyclic_lower (hn : 2 ≤ N) (hm : 2 ≤ m)
    (he : 0 < ε) (hsmall : ε ≤ 1/3) (hf : CyclicFeasible N m d ε) :
    1 ≤ (d:ℝ)*(2*ε)^(N-1) := by
  have h2 : (2:ℝ) ≤ 2^(N-1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ N-1)
  rw [mul_pow]
  exact (fixed_cyclic_lower_const hn hm he (by linarith only [hsmall]) hf).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity))

end TongWorld.ArithmeticCuts
