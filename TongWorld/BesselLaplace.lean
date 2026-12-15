import TongWorld.ConfigurationSpaceCrystallization
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory
namespace TongWorld

/-! # Laplace integral of the modified Bessel function

The Gamma integral cancels one factorial in the series for the modified
Bessel function of order zero. The integrals of the absolute values form
the convergent exponential series.
-/

private theorem laplace_moment (k : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t^k) = (k.factorial : ℝ) := by
  have h : 0 < (k : ℝ) + 1 := by positivity
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral h, add_sub_cancel_right]
  simp only [Real.rpow_natCast]

theorem bessel_laplace {y : ℝ} (hy : 0 ≤ y) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * besselI0 (2 * Real.sqrt (y*t))) =
      Real.exp y := by
  let F (k : ℕ) (t : ℝ) := y^k / (k.factorial : ℝ)^2 * (Real.exp (-t) * t^k)
  have hi (k : ℕ) : IntegrableOn (F k) (Set.Ioi (0 : ℝ)) := by
    have h : 0 < (k : ℝ) + 1 := by positivity
    have h' := Real.GammaIntegral_convergent h
    rw [add_sub_cancel_right] at h'
    simp only [Real.rpow_natCast] at h'
    exact h'.const_mul _
  have he (k : ℕ) : (∫ t in Set.Ioi (0 : ℝ), F k t) = y^k / (k.factorial : ℝ) := by
    unfold F
    rw [integral_const_mul, laplace_moment]
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring
  have hs : Summable (fun k => ∫ t in Set.Ioi (0 : ℝ), ‖F k t‖) := by
    refine (Real.summable_pow_div_factorial y).congr fun k => ?_
    rw [← he k]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have ht' : 0 < t := ht
    exact (Real.norm_of_nonneg (show 0 ≤ F k t by unfold F; positivity)).symm
  calc
    _ = ∫ t in Set.Ioi (0 : ℝ), ∑' k, F k t := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      have ht' : 0 < t := ht
      have hsq : (2 * Real.sqrt (y*t))^2 / 4 = y*t := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hy ht'.le)]
        ring
      rw [← ((besselI0_hasSum (2 * Real.sqrt (y*t))).mul_left (Real.exp (-t))).tsum_eq]
      apply tsum_congr
      intro k
      unfold F
      rw [hsq, mul_pow]
      ring
    _ = ∑' k, ∫ t in Set.Ioi (0 : ℝ), F k t :=
      (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = Real.exp y := by
      simp_rw [he]
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem bessel_laplace_integrable {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun t => Real.exp (-t) * besselI0 (2 * Real.sqrt (y*t)))
      (Set.Ioi (0 : ℝ)) := by
  by_contra h
  exact Real.exp_ne_zero y ((bessel_laplace hy).symm.trans (integral_undef h))

end TongWorld
