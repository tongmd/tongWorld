import Mathlib

/-! # First variation of proper time for a variable symmetric metric
The metric is an actual differentiable field of continuous bilinear forms.
The affine geodesic equation is written with its index lowered by the metric;
this formulation works for Lorentzian as well as positive definite metrics.
-/
namespace TongWorld
open MeasureTheory Set Filter
open scoped Topology

/-- Squared speed in a position-dependent bilinear metric. -/
noncomputable def metricSquaredSpeed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x v : E) : ℝ := g x v v

set_option maxHeartbeats 800000 in
/-- Every unit-speed affine geodesic is stationary for the actual proper-time
integral under differentiable timelike endpoint-fixed variations. Derivatives
of the metric, curve, velocity and variation are actual Frechet/ordinary
derivatives. The displayed lowered geodesic equation is the connection ODE,
not a hypothesis that the action derivative vanishes.

Joint continuity and a timelike variation on a compact parameter strip imply the domination needed
to differentiate the integral: the proof obtains a bound on a compact parameter
strip. No derivative-under-integral conclusion is assumed. -/
theorem curved_geodesic_proper_time_stationary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (dg : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (hg : ∀ q, HasFDerivAt (𝕜 := ℝ) g (dg q) q)
    (hdg : Continuous dg)
    (hsym : ∀ q u v, g q u v = g q v u)
    (x v H W : ℝ → ℝ → E) (acc : ℝ → E)
    (hx : Continuous (Function.uncurry x)) (hv : Continuous (Function.uncurry v))
    (hH : Continuous (Function.uncurry H)) (hW : Continuous (Function.uncurry W))
    (hxε : ∀ ε t, HasDerivAt (fun z => x z t) (H ε t) ε)
    (hvε : ∀ ε t, HasDerivAt (fun z => v z t) (W ε t) ε)
    (a b : ℝ) (hab : a ≤ b)
    (hpos : ∀ ε ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc a b,
      0 < metricSquaredSpeed g (x ε t) (v ε t))
    (hxt : ∀ ε t, t ∈ Icc a b → HasDerivAt (x ε) (v ε t) t)
    (hvt : ∀ t ∈ Icc a b, HasDerivAt (v 0) (acc t) t)
    (hHt : ∀ t ∈ Icc a b, HasDerivAt (H 0) (W 0 t) t)
    (hunit : ∀ t ∈ Icc a b, metricSquaredSpeed g (x 0 t) (v 0 t) = 1)
    (hgeo : ∀ t ∈ Icc a b, ∀ z : E,
      dg (x 0 t) (v 0 t) (v 0 t) z + g (x 0 t) (acc t) z =
        (1/2 : ℝ) * dg (x 0 t) z (v 0 t) (v 0 t))
    (ha : H 0 a = 0) (hb : H 0 b = 0) :
    HasDerivAt (fun ε => ∫ t in a..b,
      Real.sqrt (metricSquaredSpeed g (x ε t) (v ε t))) 0 0 := by
  have hgc : Continuous g := by
    have h : Differentiable ℝ g := fun q =>
      HasFDerivAt.differentiableAt (𝕜 := ℝ) (f := g) (f' := dg q) (hg q)
    exact Differentiable.continuous (𝕜 := ℝ) (f := g) h
  let Q : ℝ → ℝ → ℝ := fun ε t => metricSquaredSpeed g (x ε t) (v ε t)
  let D : ℝ → ℝ → ℝ := fun ε t =>
    (dg (x ε t) (H ε t) (v ε t) (v ε t) + 2*g (x ε t) (v ε t) (W ε t)) /
      (2*Real.sqrt (Q ε t))
  have hQc : Continuous (Function.uncurry Q) := by
    exact ((hgc.comp hx).clm_apply hv).clm_apply hv
  have hNc : Continuous (fun p : ℝ × ℝ =>
      dg (x p.1 p.2) (H p.1 p.2) (v p.1 p.2) (v p.1 p.2) +
      2*g (x p.1 p.2) (v p.1 p.2) (W p.1 p.2)) := by
    exact (((hdg.comp hx).clm_apply hH).clm_apply hv |>.clm_apply hv).add
      (continuous_const.mul ((hgc.comp hx).clm_apply hv |>.clm_apply hW))
  have hDc : ContinuousOn (Function.uncurry D) (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
    apply hNc.continuousOn.div (continuous_const.mul hQc.sqrt).continuousOn
    intro p hp
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hpos p.1 hp.1 p.2 hp.2)).ne'
  have hdiff (ε t : ℝ) (hε : ε ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc a b) : HasDerivAt (fun z => Real.sqrt (Q z t)) (D ε t) ε := by
    have hgε : HasDerivAt (fun z => g (x z t)) (dg (x ε t) (H ε t)) ε := by
      convert HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ) (F := E)
        (l := g) (l' := dg (x ε t)) (f := fun z => x z t) (f' := H ε t)
        ε (hg (x ε t)) (hxε ε t) using 1
    have hq := (hgε.clm_apply (hvε ε t)).clm_apply (hvε ε t)
    have hq' : HasDerivAt (fun z => Q z t)
        (dg (x ε t) (H ε t) (v ε t) (v ε t) +
          2*g (x ε t) (v ε t) (W ε t)) ε := by
      convert hq using 1
      simp only [ContinuousLinearMap.add_apply]
      rw [hsym (x ε t) (W ε t) (v ε t)]
      ring
    have h := hq'.sqrt (hpos ε hε t ht).ne'
    simpa only [D] using h
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := a) (b := b)) |>.exists_bound_of_continuousOn hDc
  have hFi (ε : ℝ) : Continuous (fun t => Real.sqrt (Q ε t)) :=
    (hQc.comp (continuous_const.prodMk continuous_id)).sqrt
  have hDi : ContinuousOn (D 0) (Icc a b) := by
    apply (hNc.comp (continuous_const.prodMk continuous_id)).continuousOn.div
      (continuous_const.mul (hQc.comp (continuous_const.prodMk continuous_id)).sqrt).continuousOn
    intro t ht
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hpos 0 (by norm_num) t ht)).ne'
  have hDmeas : AEStronglyMeasurable (D 0) (volume.restrict (uIoc a b)) := by
    rw [uIoc_of_le hab]
    exact (hDi.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun ε t => Real.sqrt (Q ε t)) (F' := D) (x₀ := (0 : ℝ))
    (a := a) (b := b) (μ := volume) (bound := fun _ => M) (ε := 1) (by norm_num)
    (Eventually.of_forall (fun ε => (hFi ε).aestronglyMeasurable))
    ((hFi 0).intervalIntegrable a b) hDmeas
    (Eventually.of_forall (fun t ht ε hε => hM (ε,t) (by
      constructor
      · have h := Metric.mem_ball.mp hε
        rw [Real.dist_eq,sub_zero,abs_lt] at h
        exact ⟨h.1.le,h.2.le⟩
      · have ht' : t ∈ Ioc a b := by simpa only [uIoc_of_le hab] using ht
        exact ⟨ht'.1.le,ht'.2⟩)))
    (intervalIntegrable_const) (Eventually.of_forall (fun t ht ε hε => hdiff ε t (by
      have h := Metric.mem_ball.mp hε
      rw [Real.dist_eq,sub_zero,abs_lt] at h
      exact ⟨h.1.le,h.2.le⟩) (by
      have ht' : t ∈ Ioc a b := by simpa only [uIoc_of_le hab] using ht
      exact ⟨ht'.1.le,ht'.2⟩)))
  let P : ℝ → ℝ := fun t => g (x 0 t) (v 0 t) (H 0 t)
  have hP : ∀ t ∈ Icc a b, HasDerivAt P (D 0 t) t := by
    intro t ht
    have hg₀ : HasDerivAt (fun t => g (x 0 t)) (dg (x 0 t) (v 0 t)) t := by
      convert HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ) (F := E)
        (l := g) (l' := dg (x 0 t)) (f := x 0) (f' := v 0 t)
        t (hg (x 0 t)) (hxt 0 t ht) using 1
    have h := (hg₀.clm_apply
      (hvt t ht)).clm_apply (hHt t ht)
    convert h using 1
    simp only [ContinuousLinearMap.add_apply]
    dsimp [D,Q]
    rw [hunit t ht,Real.sqrt_one]
    have he := hgeo t ht (H 0 t)
    linarith
  have hI : (∫ t in a..b, D 0 t) = 0 := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hab] using hP) hmain.1
    simpa [P,ha,hb] using he
  rw [hI] at hmain
  exact hmain.2

end TongWorld
