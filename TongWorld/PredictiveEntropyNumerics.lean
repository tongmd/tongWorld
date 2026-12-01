import TongWorld.PredictiveEntropy
import Mathlib.Data.Complex.ExponentialBounds

/-! # Certified numerical entropy of the displayed predictive example
Every bound below is a rational inequality obtained from the proved logarithm
Taylor remainder and the actual density-matrix entropy formula. -/
namespace TongWorld
open scoped BigOperators
noncomputable section

private theorem log_scaled_lower : -((8723/20000) : ℝ) < Real.log (64*(5051/500000)) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |(1-64*(5051/500000) : ℝ)| < 1 by norm_num [abs_lt]) 12
  norm_num [Finset.sum_range_succ] at h ⊢
  norm_num [abs_div] at h
  linarith [(abs_le.mp h).1]

private theorem log_scaled_upper : Real.log (64*(10103/1000000) : ℝ) < -(43603/100000) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |(1-64*(10103/1000000) : ℝ)| < 1 by norm_num [abs_lt]) 12
  norm_num [Finset.sum_range_succ] at h ⊢
  norm_num [abs_div] at h
  linarith [(abs_le.mp h).2]

private theorem log_complement_lower : -((2031/200000) : ℝ) < Real.log (1-(10103/1000000)) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |((10103/1000000) : ℝ)| < 1 by norm_num [abs_lt]) 3
  norm_num [Finset.sum_range_succ] at h ⊢
  norm_num [abs_div] at h
  linarith [(abs_le.mp h).1]

private theorem log_complement_upper : Real.log (1-(5051/500000) : ℝ) < -(10153/1000000) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |((5051/500000) : ℝ)| < 1 by norm_num [abs_lt]) 3
  norm_num [Finset.sum_range_succ] at h ⊢
  norm_num [abs_div] at h
  linarith [(abs_le.mp h).2]

/-- The paper's 0.0815-bit value is certified for the actual density matrix,
with a rational interval narrow enough to justify four-decimal rounding. -/
theorem predictive_entropy_three_fifths_interval :
    ((1629/20000) : ℝ) < matrixEntropy (binarySignalDensity (3/5)) / Real.log 2 ∧
      matrixEntropy (binarySignalDensity (3/5)) / Real.log 2 < (1631/20000) := by
  let q : ℝ := 1/2-Real.sqrt ((3/5)*(1-3/5))
  have hs : (Real.sqrt ((3/5 : ℝ)*(1-3/5)))^2 = 6/25 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hn := Real.sqrt_nonneg ((3/5 : ℝ)*(1-3/5))
  have hq : ((5051/500000) : ℝ) ≤ q ∧ q ≤ (10103/1000000) := by
    dsimp [q]
    constructor <;> nlinarith
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num : (0:ℝ) < 5051/500000) hq.1
  have hq1 : q < 1 := lt_of_le_of_lt hq.2 (by norm_num : (10103/1000000:ℝ) < 1)
  have hlog2lo := Real.log_two_gt_d9
  have hlog2hi := Real.log_two_lt_d9
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h64 : Real.log (64 : ℝ) = 6*Real.log 2 := by
    have he : (64 : ℝ) = 2^6 := by norm_num
    rw [he,Real.log_pow]
    norm_num
  have he : Real.log (64*q) = 6*Real.log 2+Real.log q := by
    rw [Real.log_mul (by norm_num : (64 : ℝ) ≠ 0) hq0.ne',h64]
  have hl : -((8723/20000) : ℝ) < Real.log (64*q) :=
    log_scaled_lower.trans_le (Real.log_le_log (by norm_num) (by nlinarith [hq.1]))
  have hu : Real.log (64*q) < -((43603/100000) : ℝ) :=
    (Real.log_le_log (by positivity) (by nlinarith [hq.2])).trans_lt log_scaled_upper
  rw [he] at hl hu
  have hlogq : ((459491/100000) : ℝ) ≤ -Real.log q ∧ -Real.log q ≤ (28719/6250) := by
    constructor <;> linarith
  have hlc : -((2031/200000) : ℝ) < Real.log (1-q) :=
    log_complement_lower.trans_le (Real.log_le_log (by norm_num) (by linarith [hq.2]))
  have huc : Real.log (1-q) < -((10153/1000000) : ℝ) :=
    (Real.log_le_log (by linarith) (by linarith [hq.1])).trans_lt log_complement_upper
  have hlogc : ((10153/1000000) : ℝ) ≤ -Real.log (1-q) ∧ -Real.log (1-q) ≤ (2031/200000) := by
    constructor <;> linarith
  have hb1 := mul_le_mul hq.1 hlogq.1 (by norm_num : (0:ℝ) ≤ (459491/100000)) hq0.le
  have hb2 := mul_le_mul (show (1-(10103/1000000) : ℝ) ≤ 1-q by linarith [hq.2])
    hlogc.1 (by norm_num : (0:ℝ) ≤ (10153/1000000)) (sub_nonneg.mpr hq1.le)
  have hb3 := mul_le_mul hq.2 hlogq.2 (by linarith [hlogq.1]) (by norm_num : (0:ℝ) ≤ (10103/1000000))
  have hb4 := mul_le_mul (show 1-q ≤ (1-(5051/500000) : ℝ) by linarith [hq.1])
    hlogc.2 (by linarith [hlogc.1]) (by norm_num : (0:ℝ) ≤ 1-(5051/500000))
  have hent : matrixEntropy (binarySignalDensity (3/5)) =
      q*(-Real.log q)+(1-q)*(-Real.log (1-q)) := by
    rw [binarySignalDensity_actual_entropy _ (by norm_num) (by norm_num)]
    simp only [finiteEntropy,binarySignalSpectrum,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true]
    have heq : 1-q = 1/2+Real.sqrt ((3/5 : ℝ)*(1-3/5)) := by dsimp [q]; ring
    rw [heq]
    dsimp [q]
    ring
  rw [hent]
  constructor
  · apply (lt_div_iff₀ hlog2).mpr
    nlinarith
  · apply (div_lt_iff₀ hlog2).mpr
    nlinarith

end
end TongWorld
