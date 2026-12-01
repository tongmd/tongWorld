import TongWorld.PositiveMultiplication

/-! # Strong continuity of the positive-time semigroup, including time zero -/
namespace TongWorld
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (h : X → ℝ) (hh : Measurable h) (hp : ∀ x, 0 ≤ h x)

theorem heatAction_continuous (f : Lp ℂ 2 μ) :
    Continuous (fun t : ℝ≥0 => heatAction μ h hh hp t t.property f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let F : ℝ≥0 → X → ℝ := fun t x =>
    ‖heatCoefficient h t x*f x-heatCoefficient h t₀ x*f x‖^2
  have hc (t : ℝ≥0) : Measurable (heatCoefficient h t) := by
    unfold heatCoefficient
    fun_prop
  have hm (t : ℝ≥0) : AEStronglyMeasurable (F t) μ :=
    (((hc t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).sub
      ((hc t₀).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))).norm.pow 2
  have hi : Integrable (fun x => 4*‖f x‖^2) μ := by
    apply Integrable.const_mul
    exact (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f).norm).mp (Lp.memLp f).norm
  have hb (t : ℝ≥0) (x : X) : ‖F t x‖ ≤ 4*‖f x‖^2 := by
    have he := norm_sub_le (heatCoefficient h t x*f x) (heatCoefficient h t₀ x*f x)
    simp only [norm_mul] at he
    have h₁ := heatCoefficient_bound h hp t t.property x
    have h₂ := heatCoefficient_bound h hp t₀ t₀.property x
    have hh₁ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg (f x))
    have hh₂ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg (f x))
    change |‖heatCoefficient h t x*f x-heatCoefficient h t₀ x*f x‖^2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (heatCoefficient h t x*f x-heatCoefficient h t₀ x*f x),norm_nonneg (f x)]
  have ht (x : X) : Tendsto (fun t => F t x) (𝓝 t₀) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ≥0 => F t x) := by
      dsimp [F,heatCoefficient]
      fun_prop
    simpa [F] using hc.continuousAt.tendsto (x := t₀)
  have hd := tendsto_integral_filter_of_dominated_convergence
    (fun x => 4*‖f x‖^2) (Eventually.of_forall hm)
    (Eventually.of_forall fun t => Eventually.of_forall (hb t)) hi (Eventually.of_forall ht)
  have hn (t : ℝ≥0) :
      ‖heatAction μ h hh hp t t.property f-heatAction μ h hh hp t₀ t₀.property f‖^2 =
        ∫ x, F t x ∂μ := by
    rw [l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (heatAction μ h hh hp t t.property f)
        (heatAction μ h hh hp t₀ t₀.property f),
      heatAction_ae μ h hh hp t t.property f,heatAction_ae μ h hh hp t₀ t₀.property f]
      with x hs ht ht₀
    simp only [hs,Pi.sub_apply,ht,ht₀,F]
  have hd' : Tendsto (fun t : ℝ≥0 =>
      ‖heatAction μ h hh hp t t.property f-heatAction μ h hh hp t₀ t₀.property f‖^2)
      (𝓝 t₀) (𝓝 0) := by
    simpa only [hn,integral_zero] using hd
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hd'
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hs

end
end TongWorld
