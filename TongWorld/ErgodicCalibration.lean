import TongWorld.BirkhoffErgodic

/-! # Almost-sure calibration of genuinely stationary ergodic attenuation clocks -/
namespace TongWorld
open MeasureTheory Filter
open scoped Topology BigOperators

/-- The actual multiplicative response along a dynamical orbit. -/
noncomputable def orbitAttenuation {Ω : Type*} (T : Ω → Ω) (r : Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ := ∏ i ∈ Finset.range n, r (T^[i] ω)

/-- Birkhoff's pointwise ergodic theorem yields almost-sure calibration of the
actual product response. The stationary model is a probability-preserving
transformation, ergodicity is the standard measurable invariant-set property,
and only L¹ log attenuation and a positive mean are required. -/
theorem ergodic_attenuation_clock_calibration {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω) (hT : Ergodic T μ)
    (r : Ω → ℝ) (hr : ∀ ω, 0 < r ω)
    (hlog : Integrable (fun ω => -Real.log (r ω)) μ)
    (hm : 0 < ∫ ω, -Real.log (r ω) ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (-Real.log (orbitAttenuation T r n ω) / (∫ ω, -Real.log (r ω) ∂μ)) / n)
      atTop (𝓝 1) := by
  have h := ErgodicProof.birkhoff_pointwise_ergodic hT hlog
  filter_upwards [h] with ω hω
  have hh := hω.div_const (∫ ω, -Real.log (r ω) ∂μ)
  rw [div_self hm.ne'] at hh
  apply hh.congr
  intro n
  dsimp [orbitAttenuation, birkhoffAverage, birkhoffSum]
  rw [Real.log_prod (Finset.range n) (fun i => r (T^[i] ω))
    (fun i _ => (hr (T^[i] ω)).ne')]
  simp only [smul_eq_mul, Finset.sum_neg_distrib]
  ring

/-- Two independently specified clock response laws on the same ergodic
factor sequence infer asymptotically the same count after calibration by
population mean log attenuations. No independence between the two clocks is
needed for this almost-sure ratio. -/
theorem ergodic_clocks_agree {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω) (hT : Ergodic T μ)
    (r s : Ω → ℝ) (hr : ∀ ω, 0 < r ω) (hs : ∀ ω, 0 < s ω)
    (hrlog : Integrable (fun ω => -Real.log (r ω)) μ)
    (hslog : Integrable (fun ω => -Real.log (s ω)) μ)
    (hrm : 0 < ∫ ω, -Real.log (r ω) ∂μ)
    (hsm : 0 < ∫ ω, -Real.log (s ω) ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (-Real.log (orbitAttenuation T r n ω) / (∫ ω, -Real.log (r ω) ∂μ)) /
      (-Real.log (orbitAttenuation T s n ω) / (∫ ω, -Real.log (s ω) ∂μ)))
      atTop (𝓝 1) := by
  filter_upwards [ergodic_attenuation_clock_calibration μ T hT r hr hrlog hrm,
    ergodic_attenuation_clock_calibration μ T hT s hs hslog hsm] with ω hωr hωs
  have h := hωr.div hωs one_ne_zero
  rw [div_self one_ne_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < n))
  exact div_div_div_cancel_right₀ hn0 _ _

end TongWorld
