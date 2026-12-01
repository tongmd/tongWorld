import TongWorld.BoundedSpectralMeasure
import TongWorld.UnboundedMultiplication
import TongWorld.PartialOperatorTransport

/-! # Positive injective transfer without a spectral gap

The scalar logarithm may be unbounded at zero. The Hamiltonian is an actual
self-adjoint partial operator with maximal multiplication domain, transported
back by the constructed spectral unitary. No bounded inverse is assumed.
-/
namespace TongWorld
open MeasureTheory
open scoped ENNReal ComplexOrder LinearPMap
noncomputable section
universe u v
variable {E : Type u} {X : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X]

/-- An injective multiplication representation has no L² mass on the zero
coordinate. This avoids any sigma-finiteness assumption on the representation. -/
theorem spectral_zero_coordinate_vanishes (T : E →L[ℂ] E) (hinj : Function.Injective T)
    (μ : Measure X) (φ : X → ℝ) (hφ : Measurable φ) (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hrep : ∀ v, ∀ᵐ x ∂μ, U (T v) x = (φ x : ℂ)*U v x)
    (f : Lp ℂ 2 μ) : ∀ᵐ x ∂μ, φ x = 0 → f x = 0 := by
  classical
  let S := {x | φ x = 0}
  have hS : MeasurableSet S := hφ (measurableSet_singleton 0)
  have hg := (Lp.memLp f).indicator hS
  let g : Lp ℂ 2 μ := hg.toLp (S.indicator f)
  have hgae : g =ᵐ[μ] S.indicator f := MemLp.coeFn_toLp hg
  have he : T (U.symm g) = 0 := by
    apply U.injective
    apply Lp.ext
    filter_upwards [hrep (U.symm g), hgae, Lp.coeFn_zero ℂ 2 μ] with x hx hgx hz
    simp only [U.apply_symm_apply] at hx
    simp only [map_zero]
    rw [hx,hgx,hz]
    by_cases hs : x ∈ S
    · have hp : φ x = 0 := hs
      simp [Set.indicator_of_mem hs,hp]
    · simp [Set.indicator_of_not_mem hs]
  have hg0 : g = 0 := by
    have he' : T (U.symm g) = T 0 := by simpa using he
    have hx := congrArg U (hinj he')
    simpa using hx
  filter_upwards [hgae, Lp.coeFn_zero ℂ 2 μ] with x hx hz
  intro hzero
  have hmem : x ∈ S := hzero
  rw [hg0,hz,Set.indicator_of_mem hmem] at hx
  exact hx.symm

def logEnergy (a : ℝ) (φ : X → ℝ) : X → ℝ := fun x => -a⁻¹ * Real.log (φ x)

theorem logEnergy_measurable (a : ℝ) (φ : X → ℝ) (hφ : Measurable φ) :
    Measurable (logEnergy a φ) := by
  unfold logEnergy
  fun_prop

theorem logEnergy_nonneg (a : ℝ) (ha : 0 < a) (φ : X → ℝ)
    (hb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (x : X) : 0 ≤ logEnergy a φ x := by
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr ha.le))
    (Real.log_nonpos (hb x).1 (hb x).2)

theorem logEnergy_exponential_recovers (a : ℝ) (ha : 0 < a)
    (φ : X → ℝ) (x : X) (hx : 0 < φ x) :
    Real.exp (-a*logEnergy a φ x) = φ x := by
  rw [logEnergy, show -a * (-a⁻¹*Real.log (φ x)) = Real.log (φ x) by
    field_simp, Real.exp_log hx]

/-- No spectral gap: a positive injective contraction determines an actual
nonnegative measurable logarithmic energy and a self-adjoint Hamiltonian on
its original Hilbert space. The exponential identity is on all L² vectors. -/
theorem injective_positive_transfer_unbounded_log
    (T : E →L[ℂ] E) (hT : 0 ≤ T) (hinj : Function.Injective T) (hn : ‖T‖ ≤ 1)
    (a : ℝ) (ha : 0 < a) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (φ : X → ℝ)
      (hφ : Measurable φ) (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ),
      (∀ x, 0 ≤ logEnergy a φ x) ∧
      IsSelfAdjoint (transportPMap U (energyOperator μ (logEnergy a φ))) ∧
      (∀ v, ∀ᵐ x ∂μ, U (T v) x =
        (Real.exp (-a*logEnergy a φ x) : ℂ)*U v x) ∧
      (∀ v, Continuous (fun t : ℝ => U.symm
        (energyAction μ (logEnergy a φ) (logEnergy_measurable a φ hφ) t (U v)))) := by
  obtain ⟨Y,mY,μ,φ,hφ,U,hspec,hrep⟩ :=
    BoundedSpectralProof.MultiplicationForm.boundedSelfAdjoint_spectral_multiplication_with_spectrum
      T (IsSelfAdjoint.of_nonneg hT)
  letI := mY
  have hb (x : Y) : 0 ≤ φ x ∧ φ x ≤ 1 := by
    refine ⟨spectrum_nonneg_of_nonneg hT (hspec x), ?_⟩
    have hn' := spectrum.norm_le_norm_mul_of_mem (hspec x)
    have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      simp
    exact (le_abs_self (φ x)).trans (hn'.trans (by nlinarith [norm_nonneg T]))
  refine ⟨Y,mY,μ,φ,hφ,U,logEnergy_nonneg a ha φ hb, ?_, ?_, ?_⟩
  · apply transportPMap_selfAdjoint_of_resolvents U _
      (energyOperator_symmetric μ (logEnergy a φ))
    · simpa using energyOperator_shift_onto μ (logEnergy a φ)
        (logEnergy_measurable a φ hφ) 1 (by norm_num)
    · simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_smul,
        ← sub_eq_add_neg] using energyOperator_shift_onto μ (logEnergy a φ)
          (logEnergy_measurable a φ hφ) (-1) (by norm_num)
  · intro v
    filter_upwards [hrep v,spectral_zero_coordinate_vanishes T hinj μ φ hφ U hrep (U v)]
      with x hx hz
    rw [hx]
    by_cases hp : φ x = 0
    · rw [hz hp]
      simp
    · rw [logEnergy_exponential_recovers a ha φ x (lt_of_le_of_ne (hb x).1 (Ne.symm hp))]
  · intro v
    exact U.symm.continuous.comp
      (energyAction_continuous μ (logEnergy a φ) (logEnergy_measurable a φ hφ) (U v))

end
end TongWorld
