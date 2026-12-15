import TongWorld.HaarBessel
import TongWorld.BesselLaplace
import TongWorld.CriticalFluctuations
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential moments of a Haar empirical harmonic

The Laplace transform of the Bessel function turns a quadratic tilt of
the empirical amplitude into an integral of independent angular factors.
-/

namespace TongWorld
open MeasureTheory Set Filter

theorem haar_mgf_integrable (n j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun θ : Fin n → ℝ => Real.exp (a * n *
      orderParamSq (fun i => (j:ℝ) * θ i))) (circleProduct n) := by
  apply (integrable_const (Real.exp (a * n))).mono'
  · exact (show Continuous (fun θ : Fin n → ℝ => Real.exp (a * n *
      orderParamSq (fun i => (j:ℝ) * θ i))) by unfold orderParamSq; fun_prop).aestronglyMeasurable
  filter_upwards with θ
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity)
    (orderParamSq_mem_Icc _).2)

private theorem haar_laplace_arg {n : ℕ} (hn : 0 < n) {a t x : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    2 * Real.sqrt (a * n * x * t) = 2 * Real.sqrt (a*t/n) * n * Real.sqrt x := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow, Real.sq_sqrt (show 0 ≤ a * n * x * t by positivity),
    Real.sq_sqrt (show 0 ≤ a*t/n by positivity), Real.sq_sqrt hx]
  field_simp
  ring

private theorem laplace_swap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (y : Ω → ℝ) (hy : ∀ ω, 0 ≤ y ω) (hc : Measurable y)
    (hi : Integrable (fun ω => Real.exp (y ω)) μ) :
    (∫ ω, Real.exp (y ω) ∂μ) =
    ∫ t in Ioi (0:ℝ), Real.exp (-t) * ∫ ω, besselI0 (2 * Real.sqrt (y ω * t)) ∂μ := by
  let F (ω : Ω) (t : ℝ) := Real.exp (-t) * besselI0 (2 * Real.sqrt (y ω * t))
  have hb : Continuous besselI0 :=
    continuous_iff_continuousAt.mpr fun h => (besselI0_hasDerivAt h).continuousAt
  have hm : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F
    exact Measurable.mul (by fun_prop) (hb.measurable.comp (by fun_prop))
  have hiF (ω : Ω) : IntegrableOn (F ω) (Ioi (0:ℝ)) := by
    unfold F
    exact bessel_laplace_integrable (hy ω)
  have he (ω : Ω) : (∫ t in Ioi (0:ℝ), F ω t) = Real.exp (y ω) := by
    unfold F
    exact bessel_laplace (hy ω)
  have hF : Integrable (Function.uncurry F) (μ.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall hiF,?_⟩
    refine hi.congr (Eventually.of_forall fun ω => ?_)
    change Real.exp (y ω) = ∫ t in Ioi (0:ℝ), ‖F ω t‖
    rw [← he ω]
    apply integral_congr_ae
    filter_upwards with t
    unfold F
    exact (Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (zero_le_one.trans (besselI0_ge_one _)))).symm
  calc
    _ = ∫ ω, (∫ t in Ioi (0:ℝ), F ω t) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω => (he ω).symm)
    _ = ∫ t in Ioi (0:ℝ), ∫ ω, F ω t ∂μ := integral_integral_swap hF
    _ = _ := by simp only [F, integral_const_mul]

/-- The exact transform holds at every nonnegative tilt, including above one. -/
theorem haar_laplace {n j : ℕ} (hn : 0 < n) (hj : 0 < j) {a : ℝ} (ha : 0 ≤ a) :
    (∫ θ : Fin n → ℝ, Real.exp (a * n * orderParamSq (fun i => (j:ℝ) * θ i))
      ∂circleProduct n) =
      ∫ t in Ioi (0:ℝ), Real.exp (-t) * besselI0 (2 * Real.sqrt (a*t/n)) ^ n := by
  let y (θ : Fin n → ℝ) := a * n * orderParamSq (fun i => (j:ℝ) * θ i)
  have hy (θ : Fin n → ℝ) : 0 ≤ y θ :=
    mul_nonneg (by positivity) (orderParamSq_mem_Icc _).1
  have hym : Measurable y := by unfold y orderParamSq; fun_prop
  refine (laplace_swap (circleProduct n) y hy hym (haar_mgf_integrable n j ha)).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  rw [← haar_bessel hn hj (2 * Real.sqrt (a*t/n))]
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  exact congrArg besselI0 (haar_laplace_arg hn ha (le_of_lt ht)
    (orderParamSq_mem_Icc (fun i => (j:ℝ) * θ i)).1)

theorem haar_laplace_integrable {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t => Real.exp (-t) * besselI0 (2 * Real.sqrt (a*t/n)) ^ n)
      (Ioi (0:ℝ)) := by
  apply Integrable.of_integral_ne_zero
  rw [← haar_laplace hn (by decide : 0 < 1) ha]
  apply ne_of_gt
  calc
    0 < ∫ _ : Fin n → ℝ, (1:ℝ) ∂circleProduct n := by simp
    _ ≤ _ := integral_mono (integrable_const _) (haar_mgf_integrable n 1 ha) fun θ =>
      Real.one_le_exp (mul_nonneg (by positivity) (orderParamSq_mem_Icc _).1)

/-- Uniform in the sample size and the positive harmonic. -/
theorem haar_mgf_bound {n j : ℕ} (hn : 0 < n) (hj : 0 < j) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) :
    (∫ θ : Fin n → ℝ, Real.exp (a * n * orderParamSq (fun i => (j:ℝ) * θ i))
      ∂circleProduct n) ≤ 1 / (1-a) := by
  rw [haar_laplace hn hj ha]
  have hd : -(1-a) < 0 := by linarith
  have hn' : (n:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), Real.exp (-(1-a) * t) := by
      refine integral_mono_ae (haar_laplace_integrable hn ha)
        (integrableOn_exp_mul_Ioi hd 0) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      have ht' : 0 < t := ht
      have h := besselI0_le_exp_sq_div_four (2 * Real.sqrt (a*t/n))
      have hsq : (2 * Real.sqrt (a*t/n))^2 / 4 = a*t/n := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      rw [hsq] at h
      have hpow := pow_le_pow_left₀ (zero_le_one.trans (besselI0_ge_one _)) h n
      refine (mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-t)).le).trans_eq ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add, mul_div_cancel₀ _ hn']
      ring_nf
    _ = _ := by rw [integral_exp_mul_Ioi hd, mul_zero, Real.exp_zero, neg_div_neg_eq]

/-- At the critical tilt, cutting back by 1/n costs at most a factor e. -/
theorem haar_mgf_critical {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    (∫ θ : Fin n → ℝ, Real.exp ((n:ℝ) * orderParamSq (fun i => (j:ℝ) * θ i))
      ∂circleProduct n) ≤ Real.exp 1 * n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by positivity
  let a := 1 - 1 / (n:ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one hnp).mpr hn')
  have ha' : a < 1 := sub_lt_self _ (by positivity)
  have h := haar_mgf_bound hn hj ha ha'
  have hn1 : 1 / (1-a) = (n:ℝ) := by simp [a]
  rw [hn1] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun θ => (Real.exp_pos _).le)
    ((haar_mgf_integrable n j ha).const_mul _) ?_
  filter_upwards with θ
  let x := orderParamSq (fun i => (j:ℝ) * θ i)
  change Real.exp (n * x) ≤ Real.exp 1 * Real.exp (a * n * x)
  have hx : x ≤ 1 := (orderParamSq_mem_Icc _).2
  rw [← Real.exp_add, Real.exp_le_exp, show a * n = (n:ℝ) - 1 by
    unfold a; rw [sub_mul, one_mul, div_mul_cancel₀ _ hnp.ne']]
  linarith only [hx]

end TongWorld
