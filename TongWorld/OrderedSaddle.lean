import TongWorld.ConfigurationLawSelection
import TongWorld.CriticalFluctuations

/-! # The stationary field for the circle pressure

The same field maximizes the attenuated variational functional and the
one-dimensional Bessel integral produced by its quadratic upper tangent.
-/

noncomputable section
namespace TongWorld

open Set
open private besselRatio_pos logBessel_derivative from TongWorld.ConfigurationSpaceCrystallization

def circlePressure (γ b : ℝ) : ℝ :=
  sSup (circlePhiAtt γ b '' Ico (0 : ℝ) 1)

private theorem pressure_at_max {γ b m : ℝ} (hm : m ∈ Ico (0 : ℝ) 1)
    (h : ∀ x ∈ Ico (0 : ℝ) 1, x ≠ m → circlePhiAtt γ b x < circlePhiAtt γ b m) :
    circlePressure γ b = circlePhiAtt γ b m := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨m, hm, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases eq_or_ne x m with rfl | hne
  · exact le_rfl
  · exact (h x hx hne).le

theorem circlePressure_subcritical {γ b : ℝ} (hb : 0 ≤ b) (h : γ * b ≤ 1) :
    circlePressure γ b = 0 := by
  have hmax : ∀ x ∈ Ico (0 : ℝ) 1, x ≠ 0 → circlePhiAtt γ b x < circlePhiAtt γ b 0 := by
    rcases hb.eq_or_lt with rfl | hb'
    · intro x hx hx'
      have ht := (circlePhi_subcritical_unique (γ := 0) zero_le_one).2 x
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hx'), hx.2⟩
      simpa [circlePhiAtt, circlePhi] using ht
    · exact (attenuated_circle_global_phase_transition γ hb').1 ((le_div_iff₀ hb').mpr h)
  rw [pressure_at_max ⟨le_rfl, zero_lt_one⟩ hmax]
  simp [circlePhiAtt, cramerRate_zero]

/-- This choice of field includes the critical point and both axes. -/
theorem circlePressure_saddle {γ b : ℝ} (hb : 0 ≤ b) :
    ∃ h : ℝ, 0 ≤ h ∧ h = 2 * (γ * b / (1 + b * besselRatio h ^ 2)) * besselRatio h ∧
      (h = 0 → γ * b ≤ 1) ∧ circlePressure γ b = circlePhiAtt γ b (besselRatio h) := by
  rcases le_or_gt (γ * b) 1 with hs | hs
  · refine ⟨0, le_rfl, by simp [besselRatio_strictMono_range.1], fun _ => hs, ?_⟩
    simp [circlePressure_subcritical hb hs, circlePhiAtt, besselRatio_strictMono_range.1,
      cramerRate_zero]
  have hb' : 0 < b := lt_of_le_of_ne hb (by rintro rfl; norm_num at hs)
  obtain ⟨h, ⟨hh, heq, hm, _, hmax⟩, _⟩ :=
    (attenuated_circle_global_phase_transition γ hb').2 ((div_lt_iff₀ hb').mpr hs)
  refine ⟨h, hh.le, ?_, fun h0 => (hh.ne' h0).elim, pressure_at_max ⟨hm.1.le, hm.2⟩ hmax⟩
  refine ((div_eq_iff hm.1.ne').mp heq).trans ?_
  ring

private theorem bessel_field_max {a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hs : h = 2 * a * besselRatio h) (x : ℝ) (hx : 0 ≤ x) :
    Real.log (besselI0 x) - x ^ 2 / (4 * a) ≤
      Real.log (besselI0 h) - h ^ 2 / (4 * a) := by
  let F (t : ℝ) := Real.log (besselI0 t) - t ^ 2 / (4 * a)
  have hd (t : ℝ) : HasDerivAt F (besselRatio t - t / (2 * a)) t := by
    convert (logBessel_derivative t).sub (((hasDerivAt_id' t).pow 2).div_const (4 * a)) using 1
    norm_num
    ring
  have heq : h / besselRatio h = 2 * a := (div_eq_iff (besselRatio_pos hh).ne').mpr hs
  change F x ≤ F h
  rcases le_total x h with hle | hge
  · apply (monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_) ⟨hx, hle⟩ ⟨hh.le, le_rfl⟩ hle
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t).deriv, sub_nonneg, div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ (besselRatio_pos ht.1)).mp
      ((bessel_inverse_ratio_strictMono ht.1 hh ht.2).le.trans_eq heq)
  · apply (antitoneOn_of_deriv_nonpos (convex_Ici h)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_) (mem_Ici.mpr le_rfl)
        (mem_Ici.mpr hge) hge
    intro t ht
    rw [interior_Ici] at ht
    have ht' := hh.trans ht
    rw [(hd t).deriv, sub_nonpos, le_div_iff₀ (by positivity), mul_comm]
    exact (le_div_iff₀ (besselRatio_pos ht')).mp
      (heq.symm.trans_le (bessel_inverse_ratio_strictMono hh ht' ht).le)

/-- Maximum of the rescaled Laplace exponent for the effective quadratic coupling. -/
theorem ordered_saddle_max {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hs : h = 2 * a * besselRatio h) (h0 : h = 0 → a ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    Real.log (besselI0 (2 * Real.sqrt (a * u))) - u ≤
      Real.log (besselI0 h) - a * besselRatio h ^ 2 := by
  rcases hh.eq_or_lt with rfl | hh'
  · have ht := Real.log_le_log (zero_lt_one.trans_le (besselI0_ge_one _))
      (besselI0_le_exp_sq_div_four (2 * Real.sqrt (a * u)))
    rw [Real.log_exp, mul_pow, Real.sq_sqrt (by positivity)] at ht
    rw [besselI0_zero, Real.log_one, besselRatio_strictMono_range.1]
    linarith [mul_le_mul_of_nonneg_right (h0 rfl) hu]
  have ha' : 0 < a := lt_of_le_of_ne ha (by rintro rfl; simp [hh'.ne'] at hs)
  have hsq : h ^ 2 / (4 * a) = a * besselRatio h ^ 2 := by
    conv => lhs; rw [hs]
    field_simp
    ring
  have hsq' : (2 * Real.sqrt (a * u)) ^ 2 / (4 * a) = u := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  simpa only [hsq, hsq'] using bessel_field_max ha' hh' hs
    (2 * Real.sqrt (a * u)) (by positivity)

end TongWorld
end
