import TongWorld.UnboundedDynamics
import TongWorld.ComplexSemigroupBoundary

/-! # Positive and complex-time evolution on the original Hilbert space -/
namespace TongWorld
open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace ComplexOrder
noncomputable section
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [MeasurableSpace X]
  (μ : Measure X) (h : X → ℝ) (hh : Measurable h) (hp : ∀ x, 0 ≤ h x)
  (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ)

theorem transportedHeatOperator_positive (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ transportedHeatOperator μ h hh hp U t ht := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive,ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have hv := (ContinuousLinearMap.isPositive_iff_complex _).mp
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (heatOperator_positive μ h hh hp t ht)) (U v)
  have he : ⟪transportedHeatOperator μ h hh hp U t ht v,v⟫_ℂ =
      ⟪heatOperator μ h hh hp t ht (U v),U v⟫_ℂ := by
    rw [← U.inner_map_map]
    change ⟪U (U.symm (heatOperator μ h hh hp t ht (U v))),U v⟫_ℂ = _
    rw [U.apply_symm_apply]
  simpa only [he] using hv

theorem transportedHeatOperator_continuous (v : E) :
    Continuous (fun t : ℝ≥0 => transportedHeatOperator μ h hh hp U t t.property v) :=
  U.symm.continuous.comp (heatAction_continuous μ h hh hp (U v))

def transportedComplexOperator (z : ℂ) (hz : 0 ≤ z.re) : E →L[ℂ] E :=
  U.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((complexEnergyOperator μ h hh hp z hz).comp U.toLinearIsometry.toContinuousLinearMap)

theorem transportedComplexOperator_apply (z : ℂ) (hz : 0 ≤ z.re) (v : E) :
    transportedComplexOperator μ h hh hp U z hz v =
      U.symm (complexEnergyAction μ h hh hp z hz (U v)) := by
  exact congrArg U.symm (complexEnergyOperator_apply μ h hh hp z hz (U v))

theorem transportedComplexOperator_semigroup (z w : ℂ) (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    transportedComplexOperator μ h hh hp U (z+w) (add_nonneg hz hw) =
      transportedComplexOperator μ h hh hp U z hz * transportedComplexOperator μ h hh hp U w hw := by
  apply ContinuousLinearMap.ext
  intro v
  change U.symm (complexEnergyOperator μ h hh hp (z+w) (add_nonneg hz hw) (U v)) =
    U.symm (complexEnergyOperator μ h hh hp z hz
      (U (U.symm (complexEnergyOperator μ h hh hp w hw (U v)))))
  rw [U.apply_symm_apply,complexEnergyOperator_semigroup μ h hh hp z w hz hw]
  rfl

theorem transportedComplexOperator_imaginary (t : ℝ) (v : E) :
    transportedComplexOperator μ h hh hp U ((t : ℂ)*Complex.I) (by simp) v =
      transportedEnergyUnitary μ h hh U t v := by
  change U.symm (complexEnergyOperator μ h hh hp ((t : ℂ)*Complex.I) (by simp) (U v)) = _
  rw [complexEnergyOperator_imaginary]
  rfl

theorem transportedComplexOperator_boundary_continuous (t : ℝ) (v : E) :
    Continuous (fun ε : ℝ≥0 => transportedComplexOperator μ h hh hp U
      (((ε : ℝ) : ℂ)+(t : ℂ)*Complex.I) (by simpa using ε.property) v) :=
  U.symm.continuous.comp (complexEnergyOperator_boundary_continuous μ h hh hp t (U v))

/-- A nonzero maximal generator on the original Hilbert space forces the unitary boundary. -/
theorem transportedComplexOperator_norm_preserving_iff (z : ℂ) (hz : 0 ≤ z.re)
    (hne : ∃ v : (transportPMap U (energyOperator μ h)).domain,
      transportPMap U (energyOperator μ h) v ≠ 0) :
    (∀ v : E, ‖transportedComplexOperator μ h hh hp U z hz v‖ = ‖v‖) ↔ z.re = 0 := by
  obtain ⟨v,hv⟩ := hne
  have hneq : ∃ f : (energyOperator μ h).domain, energyOperator μ h f ≠ 0 := by
    refine ⟨⟨U v.val,v.property⟩,?_⟩
    intro he
    apply hv
    change U.symm (energyOperator μ h ⟨U v.val,v.property⟩) = 0
    rw [he,map_zero]
  rw [← complex_time_norm_preserving_iff μ h hh hp z hz hneq]
  constructor
  · intro hn f
    have he := hn (U.symm f)
    simpa only [transportedComplexOperator_apply,U.apply_symm_apply,U.symm.norm_map] using he
  · intro hn v
    rw [transportedComplexOperator_apply,U.symm.norm_map,hn,U.norm_map]

end
end TongWorld
