import TongWorld.PoissonGeometry

/-! # Lebesgue measure of the actual higher-dimensional causal diamond -/
namespace TongWorld
open MeasureTheory Set

noncomputable def spatialBallCoefficient (d : ℕ) : ℝ :=
  (Real.sqrt Real.pi)^d / Real.Gamma ((d : ℝ)/2+1)

def restCausalDiamond (d : ℕ) (s : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ s ∧ ‖p.2‖ ≤ min p.1 (s-p.1)}

private theorem diamond_radius_integral (d : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (∫ t in (0 : ℝ)..s, (min t (s-t))^d) = 2*(∫ r in (0 : ℝ)..s/2, r^d) := by
  have hc : Continuous (fun t : ℝ => (min t (s-t))^d) := by fun_prop
  have h₁ : (∫ t in (0 : ℝ)..s/2, (min t (s-t))^d) = ∫ t in (0 : ℝ)..s/2, t^d := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    dsimp only
    rw [min_eq_left (by linarith [ht.2])]
  have h₂ : (∫ t in (s/2)..s, (min t (s-t))^d) = ∫ t in (s/2)..s, (s-t)^d := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    dsimp only
    rw [min_eq_right (by linarith [ht.1])]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (s/2)) (hc.intervalIntegrable (s/2) s), h₁,h₂,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^d)]
  rw [sub_self, show s-s/2 = s/2 by ring]
  ring

/-- The actual Lebesgue measure of the rest-frame diamond in d+1 dimensions.
The spatial slices are Euclidean balls, and the proof performs the product-
measure integral rather than assuming the displayed volume formula. -/
theorem rest_causal_diamond_volume (d : ℕ) (hd : 0 < d) (s : ℝ) (hs : 0 ≤ s) :
    volume (restCausalDiamond d s) =
      ENNReal.ofReal (spatialBallCoefficient d*s^(d+1)/((d+1 : ℝ)*2^d)) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hv : 0 ≤ spatialBallCoefficient d := by unfold spatialBallCoefficient; positivity
  have hm : MeasurableSet (restCausalDiamond d s) := by
    have hn : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ‖p.2‖) := by fun_prop
    have hr : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => min p.1 (s-p.1)) := by fun_prop
    unfold restCausalDiamond
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le hn hr))
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hslice (t : ℝ) :
      volume (Prod.mk t ⁻¹' restCausalDiamond d s) =
      (Icc (0 : ℝ) s).indicator
        (fun t => ENNReal.ofReal (spatialBallCoefficient d*(min t (s-t))^d)) t := by
    by_cases ht : t ∈ Icc (0 : ℝ) s
    · rw [Set.indicator_of_mem ht]
      have hset : Prod.mk t ⁻¹' restCausalDiamond d s =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (min t (s-t)) := by
        ext x
        simp [restCausalDiamond, ht.1, ht.2, Metric.mem_closedBall, dist_zero_right]
      rw [hset, EuclideanSpace.volume_closedBall]
      simp only [Fintype.card_fin]
      have hr : 0 ≤ min t (s-t) := le_min ht.1 (sub_nonneg.mpr ht.2)
      rw [ENNReal.ofReal_mul hv, ENNReal.ofReal_pow hr]
      exact mul_comm _ _
    · rw [Set.indicator_of_not_mem ht]
      have hset : Prod.mk t ⁻¹' restCausalDiamond d s = ∅ := by
        ext x
        simp only [Set.mem_preimage, restCausalDiamond, Set.mem_setOf_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro ht0 hts _
        exact ht ⟨ht0,hts⟩
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc]
  have hc : Continuous (fun t : ℝ => spatialBallCoefficient d*(min t (s-t))^d) := by fun_prop
  have hi : IntegrableOn (fun t : ℝ => spatialBallCoefficient d*(min t (s-t))^d) (Icc 0 s) :=
    hc.integrableOn_Icc
  have hn : ∀ᵐ t ∂volume.restrict (Icc 0 s),
      0 ≤ spatialBallCoefficient d*(min t (s-t))^d := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg hv (pow_nonneg (le_min ht.1 (sub_nonneg.mpr ht.2)) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_const_mul, diamond_radius_integral d s hs]
  congr 1
  have h := minkowski_diamond_slice_integral d s (spatialBallCoefficient d)
  nlinarith

/-- The familiar four-dimensional coefficient is obtained from the actual
three-ball volume and the exact time-slice integral. -/
theorem four_dimensional_diamond_volume (s : ℝ) (hs : 0 ≤ s) :
    volume (restCausalDiamond 3 s) = ENNReal.ofReal (Real.pi*s^4/24) := by
  rw [rest_causal_diamond_volume 3 (by decide) s hs]
  have hball := EuclideanSpace.volume_closedBall_fin_three (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hgeneral := EuclideanSpace.volume_closedBall (Fin 3) (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hcoef : spatialBallCoefficient 3 = 4/3*Real.pi := by
    have hv : 0 ≤ spatialBallCoefficient 3 := by unfold spatialBallCoefficient; positivity
    have he : ENNReal.ofReal (spatialBallCoefficient 3) = ENNReal.ofReal (4/3*Real.pi) := by
      convert hgeneral.symm.trans hball using 1 <;> norm_num [spatialBallCoefficient]
      congr 1
      ring
    have ht := congrArg ENNReal.toReal he
    simpa only [ENNReal.toReal_ofReal hv, ENNReal.toReal_ofReal (by positivity : 0 ≤ (4:ℝ)/3*Real.pi)] using ht
  rw [hcoef]
  norm_num
  congr 1
  ring

end TongWorld
