import TongWorld.BinaryEvenLeading

/-! # Second-order control of the binary square-denominator threshold -/

namespace TongWorld.ArithmeticCuts

/-- The nonzero corner defect makes the leading threshold strict. -/
theorem binary_threshold_lower {m a ε : ℝ} (hm : 0 < m) (ha : 0 < a) (he : 0 < ε)
    (h : 3*a^2 + m^2 ≤ 4*(a^2)^2*ε^2) : Real.sqrt (3/4) < a*ε := by
  apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
  apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
  linarith only [h,sq_pos_of_pos hm]

/-- A quadratic increment in the scaled root suffices to pay the corner cost. -/
theorem binary_threshold_upper {m a ε : ℝ} (hm : 0 < m) (ha : 0 < a) (he : 0 < ε)
    (h : Real.sqrt (3/4) + m^2 * ε^2 ≤ a*ε) :
    3*a^2 + m^2 ≤ 4*(a^2)^2*ε^2 := by
  have hroot := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/4)
  have hlo : 1/2 ≤ Real.sqrt (3/4) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hp : 0 ≤ m^2*ε^2 := by positivity
  have hc : 3 + 4*m^2*ε^2 ≤ 4*(a*ε)^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) h 2, hroot,
      mul_le_mul_of_nonneg_right hlo hp, sq_nonneg (m^2*ε^2)]
  have h1 : 1 ≤ 4*(a*ε)^2 := by linarith only [hc,hp]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_pos_of_pos ha).le,
    mul_le_mul_of_nonneg_right h1 (sq_nonneg m)]

/-- In this range the coarse upper window lies below the next energy bound. -/
theorem binary_threshold_small {m ε : ℝ} (hm : 2 ≤ m) (he : 0 < ε)
    (h : ε*m ≤ 1/2000) : ε ≤ 1/12 ∧ 400*(Real.sqrt (3/4)+2*m*ε)^2 < 301 := by
  constructor
  · linarith only [h,mul_le_mul_of_nonneg_left hm he.le]
  · have hcap : Real.sqrt (3/4) ≤ 1 := by
      rw [Real.sqrt_le_iff]
      norm_num
    have hu : Real.sqrt (3/4)+2*m*ε ≤ Real.sqrt (3/4)+1/1000 := by linarith only [h]
    have hp : 0 < m := by linarith only [hm]
    linarith only [pow_le_pow_left₀ (by positivity) hu 2,hcap,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/4)]

end TongWorld.ArithmeticCuts
