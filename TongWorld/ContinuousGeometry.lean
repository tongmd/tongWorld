import Mathlib

/-! # Proper-time maximality for actual continuous velocity integrals -/
namespace TongWorld
open MeasureTheory Set

/-- The integral reverse-triangle inequality for future causal velocities.
The proof embeds spatial velocity and its proper-time rate into an L² product,
then applies the ordinary Bochner integral norm inequality. -/
theorem causal_velocity_integral_bound {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) (t : Ω → ℝ) (x : Ω → E)
    (ht : Integrable t μ) (hx : Integrable x μ)
    (hp : Integrable (fun u => Real.sqrt ((t u)^2 - ‖x u‖^2)) μ)
    (hc : ∀ᵐ u ∂μ, ‖x u‖ ≤ t u) :
    (∫ u, Real.sqrt ((t u)^2 - ‖x u‖^2) ∂μ) ≤
      Real.sqrt ((∫ u, t u ∂μ)^2 - ‖∫ u, x u ∂μ‖^2) := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
  let p : Ω → ℝ := fun u => Real.sqrt ((t u)^2 - ‖x u‖^2)
  let q : Ω → WithLp 2 (E × ℝ) := fun u => L (x u, p u)
  have hpair : Integrable (fun u => (x u, p u)) μ := hx.prodMk hp
  have hq : Integrable q μ := L.toContinuousLinearMap.integrable_comp hpair
  have hn : ∀ᵐ u ∂μ, ‖q u‖ = t u := by
    filter_upwards [hc] with u hu
    have ht0 : 0 ≤ t u := (norm_nonneg _).trans hu
    have hsq : 0 ≤ (t u)^2 - ‖x u‖^2 := by nlinarith [norm_nonneg (x u)]
    have h := WithLp.prod_norm_sq_eq_of_L2 (q u)
    change ‖q u‖^2 = ‖x u‖^2 + ‖p u‖^2 at h
    rw [Real.norm_eq_abs, sq_abs] at h
    have hps : (p u)^2 = (t u)^2 - ‖x u‖^2 := Real.sq_sqrt hsq
    nlinarith [norm_nonneg (q u)]
  have hi : (∫ u, q u ∂μ) = L (∫ u, x u ∂μ, ∫ u, p u ∂μ) := by
    rw [show q = fun u => L (x u, p u) from rfl, L.integral_comp_comm,
      integral_pair hx hp]
  have hbound := (norm_integral_le_integral_norm q (μ := μ)).trans
    (integral_mono_ae hq.norm ht (hn.mono fun u hu => hu.le))
  rw [hi] at hbound
  have hnorm := WithLp.prod_norm_sq_eq_of_L2 (L (∫ u, x u ∂μ, ∫ u, p u ∂μ))
  change ‖L (∫ u, x u ∂μ, ∫ u, p u ∂μ)‖^2 =
    ‖∫ u, x u ∂μ‖^2 + ‖∫ u, p u ∂μ‖^2 at hnorm
  rw [Real.norm_eq_abs, sq_abs] at hnorm
  have htime : 0 ≤ ∫ u, t u ∂μ :=
    integral_nonneg_of_ae (hc.mono fun u hu => (norm_nonneg _).trans hu)
  have hsquare : (∫ u, p u ∂μ)^2 ≤ (∫ u, t u ∂μ)^2 - ‖∫ u, x u ∂μ‖^2 := by
    nlinarith [norm_nonneg (L (∫ u, x u ∂μ, ∫ u, p u ∂μ))]
  have hnonneg : 0 ≤ (∫ u, t u ∂μ)^2 - ‖∫ u, x u ∂μ‖^2 :=
    (sq_nonneg _).trans hsquare
  have hs := Real.sq_sqrt hnonneg
  change (∫ u, p u ∂μ) ≤ _
  nlinarith [Real.sqrt_nonneg ((∫ u, t u ∂μ)^2 - ‖∫ u, x u ∂μ‖^2)]

/-- Straight displacement maximizes the proper time of every continuously
differentiable future-causal path with the same endpoints, in every real Banach
spatial geometry. In Euclidean space this is the full flat-spacetime result. -/
theorem continuous_proper_time_maximal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : ℝ → ℝ) (X : ℝ → E) (v : ℝ → ℝ) (w : ℝ → E)
    (a b : ℝ) (hab : a ≤ b) (hv : Continuous v) (hw : Continuous w)
    (hT : ∀ u ∈ Icc a b, HasDerivAt T (v u) u)
    (hX : ∀ u ∈ Icc a b, HasDerivAt X (w u) u)
    (hc : ∀ u ∈ Icc a b, ‖w u‖ ≤ v u) :
    (∫ u in a..b, Real.sqrt ((v u)^2 - ‖w u‖^2)) ≤
      Real.sqrt ((T b - T a)^2 - ‖X b - X a‖^2) := by
  have hp : Continuous (fun u => Real.sqrt ((v u)^2 - ‖w u‖^2)) :=
    (hv.pow 2 |>.sub (hw.norm.pow 2)).sqrt
  have hvI : IntervalIntegrable v volume a b := hv.intervalIntegrable a b
  have hwI : IntervalIntegrable w volume a b := hw.intervalIntegrable a b
  have hpI : IntervalIntegrable (fun u => Real.sqrt ((v u)^2 - ‖w u‖^2)) volume a b := hp.intervalIntegrable a b
  have h := causal_velocity_integral_bound (volume.restrict (Ioc a b)) v w
    hvI.1 hwI.1 hpI.1 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hc u ⟨hu.1.le, hu.2⟩)
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hab] at h
  have hTI : (∫ u in a..b, v u) = T b - T a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hab] using hT) hvI
  have hXI : (∫ u in a..b, w u) = X b - X a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hab] using hX) hwI
  rwa [hTI, hXI] at h

end TongWorld
