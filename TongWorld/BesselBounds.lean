import Mathlib

/-! # Bounds on the actual modified-Bessel integral
The kernel is defined by its convergent half-line integral. The polynomial
prefactor is proved using Gaussian domination and an interval lower bound.
-/
namespace TongWorld
open MeasureTheory Set Filter

noncomputable def modifiedBesselIntegral (ν z : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-z*Real.cosh t)*Real.cosh (ν*t)

private theorem cosh_quadratic_lower (t : ℝ) (ht : 0 ≤ t) :
    1+t^2/2 ≤ Real.cosh t := by
  have h := (Real.hasSum_cosh t).summable.sum_le_tsum (Finset.range 2)
    (fun n _ => by positivity)
  rw [(Real.hasSum_cosh t).tsum_eq] at h
  norm_num [Finset.sum_range_succ] at h
  exact h

private theorem cosh_quadratic_upper (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.cosh t ≤ 1+t^2 := by
  have ht2 : t^2 ≤ 1 := by nlinarith
  have h := Real.abs_exp_sub_one_le (x := t^2/2) (by
    rw [abs_of_nonneg (by positivity)]; linarith)
  rw [abs_of_nonneg (by positivity : 0 ≤ t^2/2)] at h
  have he : Real.exp (t^2/2) ≤ 1+t^2 := by
    have h' := le_abs_self (Real.exp (t^2/2)-1)
    linarith
  exact (Real.cosh_le_exp_half_sq t).trans he

private theorem cosh_le_exp_abs (u : ℝ) : Real.cosh u ≤ Real.exp |u| := by
  rw [Real.cosh_eq]
  have h₁ := Real.exp_le_exp.mpr (le_abs_self u)
  have h₂ := Real.exp_le_exp.mpr (neg_le_abs u)
  linarith

private theorem bessel_gaussian_bound (ν z t : ℝ) (hz : 0 < z) (ht : 0 ≤ t) :
    Real.exp (-z*Real.cosh t)*Real.cosh (ν*t) ≤
      Real.exp (-z+ν^2/z)*Real.exp (-(z/4)*t^2) := by
  have hYoung : |ν| * t ≤ z*t^2/4+ν^2/z := by
    apply (mul_le_mul_right hz).mp
    have hsq := sq_nonneg (z*t-2*|ν|)
    have ha := sq_abs ν
    have he : (z*t^2/4+ν^2/z)*z = z^2*t^2/4+ν^2 := by
      field_simp; ring
    rw [he]
    nlinarith
  have hc := mul_le_mul_of_nonneg_left (cosh_quadratic_lower t ht) hz.le
  have hE : -z*Real.cosh t+|ν*t| ≤ -z+ν^2/z-(z/4)*t^2 := by
    rw [abs_mul,abs_of_nonneg ht]
    nlinarith
  calc
    _ ≤ Real.exp (-z*Real.cosh t)*Real.exp |ν*t| :=
      mul_le_mul_of_nonneg_left (cosh_le_exp_abs _) (Real.exp_pos _).le
    _ = Real.exp (-z*Real.cosh t+|ν*t|) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-z+ν^2/z-(z/4)*t^2) := Real.exp_le_exp.mpr hE
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Convergence of the actual Bessel integral, for every positive argument. -/
theorem modified_bessel_integrable (ν z : ℝ) (hz : 0 < z) :
    IntegrableOn (fun t => Real.exp (-z*Real.cosh t)*Real.cosh (ν*t)) (Ioi 0) := by
  have hg := (integrable_exp_neg_mul_sq (show 0 < z/4 by linarith)).integrableOn
    (s := Ioi (0 : ℝ)) |>.const_mul (Real.exp (-z+ν^2/z))
  apply hg.mono' ((show Continuous _ by fun_prop).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact bessel_gaussian_bound ν z t hz ht.le

/-- Explicit two-sided bounds recover the z^(-1/2) prefactor of the actual
Bessel integral. They are uniform for z≥1, with constants depending only on ν. -/
theorem modified_bessel_two_sided (ν z : ℝ) (hz : 1 ≤ z) :
    Real.exp (-1)*Real.exp (-z)/Real.sqrt z ≤ modifiedBesselIntegral ν z ∧
      modifiedBesselIntegral ν z ≤
        Real.exp (ν^2)*Real.sqrt Real.pi*Real.exp (-z)/Real.sqrt z := by
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hs : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hsz : (Real.sqrt z)^2 = z := Real.sq_sqrt hz0.le
  have hi := modified_bessel_integrable ν z hz0
  constructor
  · let h : ℝ := 1/Real.sqrt z
    have hh : 0 < h := one_div_pos.mpr hs
    have hh1 : h ≤ 1 := by
      apply (div_le_one hs).mpr
      exact (Real.sqrt_le_sqrt hz).trans_eq' Real.sqrt_one.symm
    have hpoint (t : ℝ) (ht : t ∈ Ioc 0 h) :
        Real.exp (-z-1) ≤ Real.exp (-z*Real.cosh t)*Real.cosh (ν*t) := by
      have ht1 : t ≤ 1 := ht.2.trans hh1
      have hc := cosh_quadratic_upper t ht.1.le ht1
      have htroot : t*Real.sqrt z ≤ 1 := (le_div_iff₀ hs).mp ht.2
      have hsq : z*t^2 ≤ 1 := by
        have he : (t*Real.sqrt z)^2 = z*t^2 := by rw [mul_pow,hsz]; ring
        nlinarith [sq_nonneg (t*Real.sqrt z-1),mul_nonneg ht.1.le hs.le]
      have hzcosh : z*Real.cosh t ≤ z+1 := by
        have hm := mul_le_mul_of_nonneg_left hc hz0.le
        nlinarith
      calc
        Real.exp (-z-1) ≤ Real.exp (-z*Real.cosh t) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ Real.exp (-z*Real.cosh t)*Real.cosh (ν*t) :=
          le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_cosh _)
    have hsmall : Real.exp (-z-1)*h ≤
        ∫ t in Ioc 0 h, Real.exp (-z*Real.cosh t)*Real.cosh (ν*t) := by
      have hci : IntegrableOn (fun _ : ℝ => Real.exp (-z-1)) (Ioc 0 h) :=
        integrableOn_const.mpr (Or.inr (by simp))
      have hsub : Ioc (0 : ℝ) h ⊆ Ioi 0 := fun _ ht => ht.1
      have hb := integral_mono_ae hci
        (hi.mono_set hsub)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hpoint t ht)
      simpa [integral_const,Real.volume_Ioc,Measure.real,hh.le,mul_comm] using hb
    have hlarge : (∫ t in Ioc 0 h, Real.exp (-z*Real.cosh t)*Real.cosh (ν*t)) ≤
        modifiedBesselIntegral ν z := by
      apply setIntegral_mono_set hi
      · exact Eventually.of_forall (fun t => by positivity)
      · exact Eventually.of_forall (fun t ht => ht.1)
    have hbound := hsmall.trans hlarge
    convert hbound using 1
    dsimp [h]
    rw [Real.exp_sub,Real.exp_neg]
    ring
  · have hg := (integrable_exp_neg_mul_sq (show 0 < z/4 by linarith)).integrableOn
      (s := Ioi (0 : ℝ)) |>.const_mul (Real.exp (-z+ν^2/z))
    have hb := integral_mono_ae hi hg (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact bessel_gaussian_bound ν z t hz0 ht.le)
    rw [integral_const_mul,integral_gaussian_Ioi] at hb
    have hroot : Real.sqrt (Real.pi/(z/4))/2 = Real.sqrt Real.pi/Real.sqrt z := by
      rw [Real.sqrt_div Real.pi_pos.le,Real.sqrt_div hz0.le]
      norm_num
      field_simp
      ring
    rw [hroot] at hb
    have he : Real.exp (-z+ν^2/z) ≤ Real.exp (-z+ν^2) := by
      apply Real.exp_le_exp.mpr
      have hdiv := div_le_self (sq_nonneg ν) hz
      linarith
    have hb' := hb.trans (mul_le_mul_of_nonneg_right he (by positivity))
    convert hb' using 1
    rw [Real.exp_add]
    ring

/-- The unsymmetrized full-line integrand is genuinely integrable. -/
theorem modified_bessel_tilt_integrable (ν z : ℝ) (hz : 0 < z) :
    Integrable (fun t : ℝ => Real.exp (-z*Real.cosh t)*Real.exp (ν*t)) := by
  have hg := (integrable_exp_neg_mul_sq (show 0 < z/4 by linarith)).const_mul
    (2*Real.exp (-z+ν^2/z))
  apply hg.mono' ((show Continuous _ by fun_prop).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have he : Real.exp (ν*t) ≤ 2*Real.cosh (ν*t) := by
    rw [Real.cosh_eq]
    have := (Real.exp_pos (-(ν*t))).le
    linarith
  have hc : Real.cosh (ν*|t|) = Real.cosh (ν*t) := by
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg (lt_of_not_ge ht),mul_neg,Real.cosh_neg]
  have hb := bessel_gaussian_bound ν z |t| hz (abs_nonneg t)
  rw [Real.cosh_abs,hc,sq_abs] at hb
  calc
    _ ≤ 2*(Real.exp (-z*Real.cosh t)*Real.cosh (ν*t)) := by
      have h := mul_le_mul_of_nonneg_left he (Real.exp_pos (-z*Real.cosh t)).le
      nlinarith
    _ ≤ 2*(Real.exp (-z+ν^2/z)*Real.exp (-(z/4)*t^2)) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

/-- Symmetrization identifies the full exponential integral with twice K. -/
theorem modified_bessel_full_line (ν z : ℝ) (hz : 0 < z) :
    (∫ t : ℝ, Real.exp (-z*Real.cosh t)*Real.exp (ν*t)) =
      2*modifiedBesselIntegral ν z := by
  let f : ℝ → ℝ := fun t => Real.exp (-z*Real.cosh t)*Real.exp (ν*t)
  have hi : Integrable f := modified_bessel_tilt_integrable ν z hz
  have hpoint (t : ℝ) : f t+f (-t) =
      2*(Real.exp (-z*Real.cosh |t|)*Real.cosh (ν*|t|)) := by
    have hc : Real.cosh (ν*|t|) = Real.cosh (ν*t) := by
      by_cases ht : 0 ≤ t
      · rw [abs_of_nonneg ht]
      · rw [abs_of_neg (lt_of_not_ge ht),mul_neg,Real.cosh_neg]
    simp only [f,Real.cosh_neg,Real.cosh_abs,hc,mul_neg]
    rw [Real.cosh_eq (ν*t)]
    ring
  have h : 2*(∫ t, f t) = 4*modifiedBesselIntegral ν z := by
    calc
      _ = (∫ t, f t)+(∫ t, f (-t)) := by rw [integral_neg_eq_self]; ring
      _ = ∫ t, f t+f (-t) := (integral_add hi hi.comp_neg).symm
      _ = ∫ t, 2*(Real.exp (-z*Real.cosh |t|)*Real.cosh (ν*|t|)) := integral_congr_ae (Filter.Eventually.of_forall hpoint)
      _ = 4*modifiedBesselIntegral ν z := by
        rw [integral_const_mul,integral_comp_abs (f := fun t => Real.exp (-z*Real.cosh t)*Real.cosh (ν*t))]
        unfold modifiedBesselIntegral
        ring
  dsimp [f] at h
  linarith

/-- A bounded logarithmic remainder, including the half-logarithmic prefactor,
is proved from the actual convergent integral. -/
theorem modified_bessel_logarithmic_bound (ν z : ℝ) (hz : 1 ≤ z) :
    |-Real.log (modifiedBesselIntegral ν z)-z-Real.log z/2| ≤
      1+ν^2+|Real.log Real.pi|/2 := by
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hs : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  obtain ⟨hl,hu⟩ := modified_bessel_two_sided ν z hz
  have hlp : 0 < Real.exp (-1)*Real.exp (-z)/Real.sqrt z := by positivity
  have hK : 0 < modifiedBesselIntegral ν z := hlp.trans_le hl
  have hup : 0 < Real.exp (ν^2)*Real.sqrt Real.pi*Real.exp (-z)/Real.sqrt z := by positivity
  have hlogl := Real.log_le_log hlp hl
  have hlogu := Real.log_le_log hK hu
  rw [Real.log_div (by positivity) hs.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_exp,Real.log_sqrt hz0.le] at hlogl
  rw [Real.log_div (by positivity) hs.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_exp,
    Real.log_sqrt Real.pi_pos.le,Real.log_sqrt hz0.le] at hlogu
  apply abs_le.mpr
  constructor
  · have hπ := le_abs_self (Real.log Real.pi)
    nlinarith [sq_nonneg ν,abs_nonneg (Real.log Real.pi)]
  · nlinarith [sq_nonneg ν,abs_nonneg (Real.log Real.pi)]

end TongWorld
