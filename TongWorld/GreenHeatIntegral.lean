import TongWorld.BesselBounds

/-! # Exact heat-resolvent integral and its Bessel representation
The logarithmic substitution is applied to the actual Lebesgue integral,
including integrability, rather than to a formal saddle-point expression.
-/
namespace TongWorld
open MeasureTheory Set

noncomputable def heatResolventIntegral (ν a b : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), s^(ν-1)*Real.exp (-a/s-b*s)

private theorem scaled_exp_image (c : ℝ) (hc : 0 < c) :
    (fun t : ℝ => c*Real.exp t) '' univ = Ioi 0 := by
  ext s
  constructor
  · rintro ⟨t,_,rfl⟩
    exact mul_pos hc (Real.exp_pos t)
  · intro hs
    refine ⟨Real.log (s/c),mem_univ _,?_⟩
    change c*Real.exp (Real.log (s/c)) = s
    rw [Real.exp_log (div_pos hs hc)]
    field_simp

private theorem scaled_heat_change (ν c z t : ℝ) (hc : 0 < c) :
    |c*Real.exp t| * ((c*Real.exp t)^(ν-1)*
      Real.exp (-(z*c/2)/(c*Real.exp t)-(z/(2*c))*(c*Real.exp t))) =
      c^ν*(Real.exp (-z*Real.cosh t)*Real.exp (ν*t)) := by
  have hce : 0 < c*Real.exp t := mul_pos hc (Real.exp_pos t)
  rw [abs_of_pos hce]
  have hpow : (c*Real.exp t)*(c*Real.exp t)^(ν-1) = c^ν*Real.exp (ν*t) := by
    calc
      _ = (c*Real.exp t)^(1 : ℝ)*(c*Real.exp t)^(ν-1) := by rw [Real.rpow_one]
      _ = (c*Real.exp t)^(1+(ν-1)) := (Real.rpow_add hce _ _).symm
      _ = (c*Real.exp t)^ν := by congr 1; ring
      _ = c^ν*Real.exp (ν*t) := by
        rw [Real.mul_rpow hc.le (Real.exp_pos t).le,← Real.exp_mul]
        rw [mul_comm t ν]
  have hexp : -(z*c/2)/(c*Real.exp t)-(z/(2*c))*(c*Real.exp t) =
      -z*Real.cosh t := by
    rw [Real.cosh_eq,Real.exp_neg]
    field_simp [hc.ne',(Real.exp_pos t).ne']
    ring
  rw [hexp,← mul_assoc,hpow]
  ring

/-- Exact logarithmic change of variables, with convergence proved using the
full-line Gaussian domination of the Bessel integrand. -/
theorem scaled_heat_resolvent_bessel (ν c z : ℝ) (hc : 0 < c) (hz : 0 < z) :
    IntegrableOn (fun s : ℝ => s^(ν-1)*Real.exp (-(z*c/2)/s-(z/(2*c))*s)) (Ioi 0) ∧
    heatResolventIntegral ν (z*c/2) (z/(2*c)) =
      2*c^ν*modifiedBesselIntegral ν z := by
  let f : ℝ → ℝ := fun t => c*Real.exp t
  let F : ℝ → ℝ := fun s => s^(ν-1)*Real.exp (-(z*c/2)/s-(z/(2*c))*s)
  have hf : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt f (c*Real.exp t) univ t :=
    fun t _ => ((Real.hasDerivAt_exp t).const_mul c).hasDerivWithinAt
  have hinj : InjOn f univ := by
    intro x _ y _ h
    exact Real.exp_injective (mul_left_cancel₀ hc.ne' h)
  have he (t : ℝ) : |c*Real.exp t| • F (f t) =
      c^ν*(Real.exp (-z*Real.cosh t)*Real.exp (ν*t)) :=
    scaled_heat_change ν c z t hc
  have hi : IntegrableOn (fun t => |c*Real.exp t| • F (f t)) univ := by
    simp_rw [he]
    exact integrableOn_univ.mpr ((modified_bessel_tilt_integrable ν z hz).const_mul (c^ν))
  have hFi := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ hf hinj F).mpr hi
  rw [scaled_exp_image c hc] at hFi
  refine ⟨hFi,?_⟩
  have hI := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hf hinj F
  rw [scaled_exp_image c hc] at hI
  simp_rw [he] at hI
  rw [setIntegral_univ,integral_const_mul,modified_bessel_full_line ν z hz] at hI
  change (∫ s in Ioi (0 : ℝ), F s) = _
  rw [hI]
  ring

/-- The general killed heat integral has an exact Bessel representation for
all real powers and all positive inverse-time and time coefficients. -/
theorem heat_resolvent_integral_bessel (ν a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => s^(ν-1)*Real.exp (-a/s-b*s)) (Ioi 0) ∧
    heatResolventIntegral ν a b =
      2*(Real.sqrt a/Real.sqrt b)^ν*
        modifiedBesselIntegral ν (2*Real.sqrt a*Real.sqrt b) := by
  have hsa := Real.sqrt_pos.mpr ha
  have hsb := Real.sqrt_pos.mpr hb
  have h := scaled_heat_resolvent_bessel ν (Real.sqrt a/Real.sqrt b)
    (2*Real.sqrt a*Real.sqrt b) (div_pos hsa hsb) (by positivity)
  have hA : (2*Real.sqrt a*Real.sqrt b)*(Real.sqrt a/Real.sqrt b)/2 = a := by
    field_simp
    nlinarith [Real.sq_sqrt ha.le]
  have hB : (2*Real.sqrt a*Real.sqrt b)/(2*(Real.sqrt a/Real.sqrt b)) = b := by
    field_simp
    nlinarith [Real.sq_sqrt hb.le]
  simpa only [hA,hB] using h

/-- The logarithm of the actual heat integral has a linear term and the
correct logarithmic prefactor, with an explicit uniform remainder bound.
For ν=1-d/2 this coefficient is (d-1)/2. -/
theorem heat_resolvent_logarithmic_remainder (ν c m r : ℝ)
    (hc : 0 < c) (hm : 0 < m) (hr : 0 < r) (hmr : 1 ≤ m*r) :
    |-Real.log (heatResolventIntegral ν (m*c*r^2/2) (m/(2*c))) -
      m*r-(1/2-ν)*Real.log r| ≤
      1+ν^2+|Real.log Real.pi|/2+
        |Real.log 2+ν*Real.log c-Real.log m/2| := by
  have hid := (scaled_heat_resolvent_bessel ν (c*r) (m*r)
    (mul_pos hc hr) (mul_pos hm hr)).2
  have ha : (m*r)*(c*r)/2 = m*c*r^2/2 := by ring
  have hb : (m*r)/(2*(c*r)) = m/(2*c) := by field_simp; ring
  rw [ha,hb] at hid
  have hK : 0 < modifiedBesselIntegral ν (m*r) :=
    (show 0 < Real.exp (-1)*Real.exp (-(m*r))/Real.sqrt (m*r) by positivity).trans_le
      (modified_bessel_two_sided ν (m*r) hmr).1
  have he : -Real.log (heatResolventIntegral ν (m*c*r^2/2) (m/(2*c))) -
      m*r-(1/2-ν)*Real.log r =
      (-Real.log (modifiedBesselIntegral ν (m*r))-m*r-Real.log (m*r)/2)-
        (Real.log 2+ν*Real.log c-Real.log m/2) := by
    rw [hid,Real.log_mul (by positivity) hK.ne',
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (mul_pos hc hr) ν).ne',
      Real.log_rpow (mul_pos hc hr),Real.log_mul hc.ne' hr.ne',Real.log_mul hm.ne' hr.ne']
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add_right
    (modified_bessel_logarithmic_bound ν (m*r) hmr) _)

end TongWorld
