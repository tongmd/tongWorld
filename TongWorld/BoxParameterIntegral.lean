import TongWorld.JointFieldCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiating smooth field integrals over compact boxes -/
namespace TongWorld
open MeasureTheory Set Filter
open scoped Topology

/-- Compactness supplies the dominating bound for an actual jointly C¹
integrand. No interchange-of-integral hypothesis is needed. -/
theorem box_parameter_integral_hasDerivAt {n : ℕ}
    (F : ℝ → (Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (a b : Fin n → ℝ) :
    HasDerivAt (fun ε => ∫ x in Icc a b, F ε x)
      (∫ x in Icc a b, parameterD F 0 x) 0 := by
  have hDc : Continuous (Function.uncurry (parameterD F)) :=
    (joint_parameterD_contDiff (r := 0) F hF).continuous
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn hDc.continuousOn
  have hFc (ε : ℝ) : Continuous (F ε) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hDzero : Continuous (parameterD F 0) :=
    hDc.comp (continuous_const.prodMk continuous_id)
  have hbound : ∀ᵐ x ∂volume.restrict (Icc a b),
      ∀ ε ∈ Metric.ball (0 : ℝ) 1, ‖parameterD F ε x‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    intro ε hε
    apply hM (ε,x)
    refine ⟨?_,hx⟩
    have he := Metric.mem_ball.mp hε
    rw [Real.dist_eq,sub_zero,abs_lt] at he
    exact ⟨he.1.le,he.2.le⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := parameterD F) (μ := volume.restrict (Icc a b))
    (x₀ := (0 : ℝ)) (ε := 1) (bound := fun _ => M) (by norm_num)
    (Eventually.of_forall (fun ε => (hFc ε).aestronglyMeasurable))
    ((hFc 0).continuousOn.integrableOn_Icc)
    hDzero.aestronglyMeasurable hbound (continuous_const.integrableOn_Icc)
    (Eventually.of_forall (fun x ε _ => parameterD_hasDerivAt F
      (hF.differentiable (by norm_num)) ε x))).2

end TongWorld
