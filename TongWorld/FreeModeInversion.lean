import TongWorld.FreeModeFourier

/-! # Fourier inversion of the actual free-mode covariance -/
namespace TongWorld
open MeasureTheory
noncomputable section

theorem free_mode_resolvent_integrable (ω : ℝ) (hω : 0 < ω) :
    Integrable (fun k : ℝ => ((k^2+ω^2 : ℝ) : ℂ)⁻¹) := by
  have hi := (integrable_inv_one_add_sq.comp_div hω.ne').const_mul (ω^2)⁻¹
  have he : (fun k : ℝ => (ω^2)⁻¹*(1+(k/ω)^2)⁻¹) = fun k => (k^2+ω^2)⁻¹ := by
    funext k
    rw [← mul_inv]
    congr 1
    field_simp [hω.ne']
    ring
  rw [he] at hi
  convert Complex.ofRealCLM.integrable_comp hi using 1
  ext k
  simp

theorem free_mode_standard_fourier (ω : ℝ) (hω : 0 < ω) (q : ℝ) :
    Real.fourierIntegral (freeModeCovariance ω) q =
      (((2*Real.pi*q)^2+ω^2 : ℝ) : ℂ)⁻¹ := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  convert (free_mode_fourier ω hω (2*Real.pi*q)).2 using 1
  apply integral_congr_ae
  filter_upwards [] with x
  unfold freeModeFourierIntegrand
  rw [smul_eq_mul]
  congr 2
  push_cast
  ring

/-- The inverse Fourier transform of the rational covariance is the continuous
exponential kernel. Mathlib's convention uses cycles, hence angular frequency 2πq. -/
theorem free_mode_fourier_inversion (ω : ℝ) (hω : 0 < ω) :
    Real.fourierIntegralInv (fun q : ℝ => (((2*Real.pi*q)^2+ω^2 : ℝ) : ℂ)⁻¹) =
      freeModeCovariance ω := by
  have hc : Continuous (freeModeCovariance ω) := by unfold freeModeCovariance; fun_prop
  have hi : Integrable (freeModeCovariance ω) := by
    have he : freeModeFourierIntegrand ω 0 = freeModeCovariance ω := by
      funext x
      simp [freeModeFourierIntegrand]
    exact he ▸ (free_mode_fourier ω hω 0).1
  have hf : Real.fourierIntegral (freeModeCovariance ω) =
      fun q : ℝ => (((2*Real.pi*q)^2+ω^2 : ℝ) : ℂ)⁻¹ :=
    funext (free_mode_standard_fourier ω hω)
  have hit : Integrable (Real.fourierIntegral (freeModeCovariance ω)) := by
    rw [hf]
    exact (free_mode_resolvent_integrable ω hω).comp_mul_left' (by positivity)
  simpa only [hf] using hc.fourier_inversion hi hit

end
end TongWorld
