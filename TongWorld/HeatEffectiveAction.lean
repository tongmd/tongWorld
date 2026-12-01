import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Quantified proper-time consequences of a heat-trace expansion

The heat-trace coefficient theorem is an explicit mathematical input. This
module proves the regulated integral decomposition and a logarithmic bound on
the retained remainder. It does not claim to derive the heat coefficients. -/
namespace TongWorld
open MeasureTheory
open scoped Interval

noncomputable def regulatedHeatAction (H : ℝ → ℝ) (μ ε s₀ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ s in ε..s₀, Real.exp (-(μ^2) * s) / s * H s

private theorem properTime_continuousOn (μ ε s₀ : ℝ) (hε : 0 < ε) (p : ℕ) :
    ContinuousOn (fun s => Real.exp (-(μ^2) * s) / s^p) (Set.Icc ε s₀) := by
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro s hs
    exact pow_ne_zero _ (ne_of_gt (hε.trans_le hs.1))

/-- Substitution of a quantified small-time heat expansion into its regulated
proper-time integral. The remainder remains an explicit integral. -/
theorem regulatedHeatAction_expansion (H R : ℝ → ℝ) (μ ε s₀ V C : ℝ)
    (hε : 0 < ε) (hεs : ε ≤ s₀) (hR : ContinuousOn R (Set.Icc ε s₀))
    (hexp : ∀ s ∈ Set.Icc ε s₀,
      H s = (V + s * C / 6 + R s) / (4 * Real.pi * s)^2) :
    regulatedHeatAction H μ ε s₀ =
      -V / (32 * Real.pi^2) * (∫ s in ε..s₀, Real.exp (-(μ^2)*s) / s^3) -
      C / (192 * Real.pi^2) * (∫ s in ε..s₀, Real.exp (-(μ^2)*s) / s^2) -
      1 / (32 * Real.pi^2) * (∫ s in ε..s₀, Real.exp (-(μ^2)*s) * R s / s^3) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h₃ : IntervalIntegrable (fun s => Real.exp (-(μ^2)*s)/s^3) volume ε s₀ :=
    (properTime_continuousOn μ ε s₀ hε 3).intervalIntegrable_of_Icc hεs
  have h₂ : IntervalIntegrable (fun s => Real.exp (-(μ^2)*s)/s^2) volume ε s₀ :=
    (properTime_continuousOn μ ε s₀ hε 2).intervalIntegrable_of_Icc hεs
  have hrem : IntervalIntegrable (fun s => Real.exp (-(μ^2)*s)*R s/s^3) volume ε s₀ := by
    have hc : IntervalIntegrable (fun s => (Real.exp (-(μ^2)*s)/s^3)*R s) volume ε s₀ :=
      ((properTime_continuousOn μ ε s₀ hε 3).mul hR).intervalIntegrable_of_Icc hεs
    convert hc using 1
    funext s
    ring
  unfold regulatedHeatAction
  rw [← intervalIntegral.integral_const_mul]
  have he : (∫ s in ε..s₀, -(1/2 : ℝ) * (Real.exp (-(μ^2)*s) / s * H s)) =
      ∫ s in ε..s₀, ((-V / (32*Real.pi^2)) * (Real.exp (-(μ^2)*s)/s^3) +
        (-C / (192*Real.pi^2)) * (Real.exp (-(μ^2)*s)/s^2)) +
        (-1 / (32*Real.pi^2)) * (Real.exp (-(μ^2)*s)*R s/s^3) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hεs] at hs
    dsimp only
    rw [hexp s hs]
    have hsne : s ≠ 0 := ne_of_gt (hε.trans_le hs.1)
    field_simp (discharger := simp_all) [hpi, hsne]
    ring
  rw [he, intervalIntegral.integral_add
      ((h₃.const_mul _).add (h₂.const_mul _)) (hrem.const_mul _),
    intervalIntegral.integral_add (h₃.const_mul _) (h₂.const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- A quadratic heat-trace remainder yields at most a logarithmic ultraviolet
contribution. No expansion is extended beyond its stated interval. -/
theorem heatAction_remainder_bound (R : ℝ → ℝ) (μ ε s₀ K : ℝ)
    (hε : 0 < ε) (hεs : ε ≤ s₀) (hK : 0 ≤ K)
    (hR : ∀ s ∈ Set.Icc ε s₀, |R s| ≤ K * s^2) :
    |(-1 / (32 * Real.pi^2)) *
      (∫ s in ε..s₀, Real.exp (-(μ^2)*s)*R s/s^3)| ≤
        K / (32 * Real.pi^2) * Real.log (s₀/ε) := by
  have hs₀ : 0 < s₀ := hε.trans_le hεs
  have hp : 0 < 32 * Real.pi^2 := by positivity
  have hbound (s : ℝ) (hs : s ∈ Set.Icc ε s₀) :
      ‖Real.exp (-(μ^2)*s)*R s/s^3‖ ≤ K * (1/s) := by
    have hspos : 0 < s := hε.trans_le hs.1
    have hepos := Real.exp_pos (-(μ^2)*s)
    have he : Real.exp (-(μ^2)*s) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [sq_nonneg μ]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hepos, abs_of_pos (pow_pos hspos 3)]
    calc
      _ ≤ (1 * (K*s^2)) / s^3 := by
        apply div_le_div_of_nonneg_right _ (pow_pos hspos 3).le
        exact mul_le_mul he (hR s hs) (abs_nonneg _) (by norm_num)
      _ = K * (1/s) := by field_simp [hspos.ne']; ring
  have hb : IntervalIntegrable (fun s : ℝ => K * (1/s)) volume ε s₀ := by
    apply ContinuousOn.intervalIntegrable_of_Icc hεs
    apply continuousOn_const.mul
    exact continuousOn_const.div continuousOn_id (fun s hs => (hε.trans_le hs.1).ne')
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun s => Real.exp (-(μ^2)*s)*R s/s^3) (μ := volume) (a := ε) (b := s₀)
    (g := fun s => K*(1/s)) (by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le hεs] at hs
      exact hbound s ⟨hs.1.le, hs.2⟩) hb
  rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hε hs₀] at hi
  have hlog : 0 ≤ Real.log (s₀/ε) := Real.log_nonneg (by exact (le_div_iff₀ hε).mpr (by simpa using hεs))
  rw [abs_of_nonneg (mul_nonneg hK hlog), Real.norm_eq_abs] at hi
  rw [abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hp]
  calc
    _ ≤ (1 / (32*Real.pi^2)) * (K * Real.log (s₀/ε)) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

end TongWorld
