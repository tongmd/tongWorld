import TongWorld.EnergyGeneratorDerivative
import TongWorld.UnboundedTransfer
import TongWorld.PositiveMultiplication

/-! # Complete operator dynamics for transfer logarithms without a spectral gap -/
namespace TongWorld
open MeasureTheory
open scoped ENNReal InnerProductSpace LinearPMap ComplexOrder
noncomputable section
universe u v
variable {E : Type u} {X : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [MeasurableSpace X]

/-- The unbounded generator has a nonnegative quadratic form when its energy is nonnegative. -/
theorem energyOperator_nonnegative (μ : Measure X) (h : X → ℝ) (hp : ∀ x, 0 ≤ h x)
    (f : (energyOperator μ h).domain) : 0 ≤ (⟪f.val,energyOperator μ h f⟫_ℂ).re := by
  rw [L2.inner_def]
  have hr : (∫ x, ⟪f.val x,(energyOperator μ h f) x⟫_ℂ ∂μ).re =
      ∫ x, (⟪f.val x,(energyOperator μ h f) x⟫_ℂ).re ∂μ :=
    (integral_re (L2.integrable_inner (𝕜 := ℂ) f.val (energyOperator μ h f))).symm
  rw [hr]
  apply integral_nonneg_of_ae
  filter_upwards [energyOperator_ae μ h f] with x hx
  rw [hx]
  simp only [RCLike.inner_apply]
  have he : ((h x : ℂ)*f.val x)*star (f.val x) =
      (h x : ℂ)*(star (f.val x)*f.val x) := by ring
  change 0 ≤ (((h x : ℂ)*f.val x)*star (f.val x)).re
  have hn : star (f.val x)*f.val x = (Complex.normSq (f.val x) : ℂ) :=
    Complex.normSq_eq_conj_mul_self.symm
  rw [he,hn]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (hp x) (Complex.normSq_nonneg _)

theorem transportedEnergy_nonnegative (μ : Measure X) (h : X → ℝ) (hp : ∀ x, 0 ≤ h x)
    (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (v : (transportPMap U (energyOperator μ h)).domain) :
    0 ≤ (⟪v.val,transportPMap U (energyOperator μ h) v⟫_ℂ).re := by
  rw [← U.inner_map_map]
  change 0 ≤ (⟪U v.val,U (U.symm (energyOperator μ h ⟨U v.val,v.property⟩))⟫_ℂ).re
  rw [U.apply_symm_apply]
  exact energyOperator_nonnegative μ h hp ⟨U v.val,v.property⟩

def transportedEnergyUnitary (μ : Measure X) (h : X → ℝ) (hh : Measurable h)
    (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (t : ℝ) : E ≃ₗᵢ[ℂ] E :=
  (U.trans (energyUnitary μ h hh t)).trans U.symm

theorem transportedEnergyUnitary_apply (μ : Measure X) (h : X → ℝ) (hh : Measurable h)
    (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (t : ℝ) (v : E) :
    transportedEnergyUnitary μ h hh U t v = U.symm (energyAction μ h hh t (U v)) := rfl

theorem transportedEnergyUnitary_group (μ : Measure X) (h : X → ℝ) (hh : Measurable h)
    (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (s t : ℝ) (v : E) :
    transportedEnergyUnitary μ h hh U (s+t) v =
      transportedEnergyUnitary μ h hh U s (transportedEnergyUnitary μ h hh U t v) := by
  simp only [transportedEnergyUnitary_apply,U.apply_symm_apply,energyAction_group]

theorem transportedEnergyUnitary_continuous (μ : Measure X) (h : X → ℝ) (hh : Measurable h)
    (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (v : E) :
    Continuous (fun t => transportedEnergyUnitary μ h hh U t v) :=
  U.symm.continuous.comp (energyAction_continuous μ h hh (U v))

theorem transportedEnergyUnitary_mem_domain (μ : Measure X) (h : X → ℝ) (hh : Measurable h)
    (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (t : ℝ) (v : (transportPMap U (energyOperator μ h)).domain) :
    transportedEnergyUnitary μ h hh U t v.val ∈ (transportPMap U (energyOperator μ h)).domain := by
  change U (U.symm (energyAction μ h hh t (U v.val))) ∈ (energyOperator μ h).domain
  rw [U.apply_symm_apply]
  exact energyAction_mem_domain μ h hh t ⟨U v.val,v.property⟩

theorem transportedEnergyUnitary_hasDerivAt (μ : Measure X) (h : X → ℝ) (hh : Measurable h)
    (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (t : ℝ) (v : (transportPMap U (energyOperator μ h)).domain) :
    HasDerivAt (fun s => transportedEnergyUnitary μ h hh U s v.val)
      (-Complex.I • transportPMap U (energyOperator μ h)
        ⟨transportedEnergyUnitary μ h hh U t v.val,
          transportedEnergyUnitary_mem_domain μ h hh U t v⟩) t := by
  have hd := ((U.symm.toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (energyAction_hasDerivAt μ h hh t ⟨U v.val,v.property⟩)
  convert hd using 1
  change -Complex.I • U.symm (energyOperator μ h
    ⟨U (U.symm (energyAction μ h hh t (U v.val))),_⟩) =
      U.symm (-Complex.I • energyOperator μ h ⟨energyAction μ h hh t (U v.val),_⟩)
  simp only [U.apply_symm_apply,map_smul]

def transportedHeatOperator (μ : Measure X) (h : X → ℝ) (hh : Measurable h)
    (hp : ∀ x, 0 ≤ h x) (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (t : ℝ) (ht : 0 ≤ t) : E →L[ℂ] E :=
  U.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((heatOperator μ h hh hp t ht).comp U.toLinearIsometry.toContinuousLinearMap)

theorem transportedHeatOperator_semigroup (μ : Measure X) (h : X → ℝ) (hh : Measurable h)
    (hp : ∀ x, 0 ≤ h x) (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    transportedHeatOperator μ h hh hp U (s+t) (add_nonneg hs ht) =
      transportedHeatOperator μ h hh hp U s hs * transportedHeatOperator μ h hh hp U t ht := by
  apply ContinuousLinearMap.ext
  intro v
  change U.symm (heatOperator μ h hh hp (s+t) (add_nonneg hs ht) (U v)) =
    U.symm (heatOperator μ h hh hp s hs (U (U.symm (heatOperator μ h hh hp t ht (U v)))))
  rw [U.apply_symm_apply,heatOperator_semigroup μ h hh hp s t hs ht]
  rfl

theorem transportedHeatOperator_zero (μ : Measure X) (h : X → ℝ) (hh : Measurable h)
    (hp : ∀ x, 0 ≤ h x) (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ) :
    transportedHeatOperator μ h hh hp U 0 le_rfl = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change U.symm (heatOperator μ h hh hp 0 le_rfl (U v)) = v
  rw [heatOperator_zero]
  exact U.symm_apply_apply v

theorem transportedHeatOperator_nat_mul (μ : Measure X) (h : X → ℝ) (hh : Measurable h)
    (hp : ∀ x, 0 ≤ h x) (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    transportedHeatOperator μ h hh hp U ((n : ℝ)*a) (mul_nonneg (Nat.cast_nonneg n) ha) =
      transportedHeatOperator μ h hh hp U a ha ^ n := by
  induction n with
  | zero => simpa using transportedHeatOperator_zero μ h hh hp U
  | succ n ih =>
    have hs := transportedHeatOperator_semigroup μ h hh hp U ((n : ℝ)*a) a
      (mul_nonneg (Nat.cast_nonneg n) ha) ha
    rw [ih] at hs
    simpa only [Nat.cast_succ,add_mul,one_mul,pow_succ] using hs

theorem transportedHeatOperator_contraction (μ : Measure X) (h : X → ℝ) (hh : Measurable h)
    (hp : ∀ x, 0 ≤ h x) (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (t : ℝ) (ht : 0 ≤ t) (v : E) :
    ‖transportedHeatOperator μ h hh hp U t ht v‖ ≤ ‖v‖ := by
  change ‖U.symm (heatAction μ h hh hp t ht (U v))‖ ≤ ‖v‖
  rw [U.symm.norm_map,← U.norm_map v]
  exact heatAction_contraction μ h hh hp t ht (U v)

/-- The no-gap logarithm represents the given transfer as an actual bounded
positive-time operator, with an actual self-adjoint generator and unitary group. -/
theorem injective_transfer_full_dynamics
    (T : E →L[ℂ] E) (hT : 0 ≤ T) (hinj : Function.Injective T) (hn : ‖T‖ ≤ 1)
    (a : ℝ) (ha : 0 < a) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (h : X → ℝ)
      (hh : Measurable h) (hp : ∀ x, 0 ≤ h x) (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ),
      IsSelfAdjoint (transportPMap U (energyOperator μ h)) ∧
      (∀ v : (transportPMap U (energyOperator μ h)).domain,
        0 ≤ (⟪v.val,transportPMap U (energyOperator μ h) v⟫_ℂ).re) ∧
      T = transportedHeatOperator μ h hh hp U a ha.le ∧
      (∀ v, Continuous (fun t => transportedEnergyUnitary μ h hh U t v)) ∧
      (∀ t (v : (transportPMap U (energyOperator μ h)).domain),
        HasDerivAt (fun s => transportedEnergyUnitary μ h hh U s v.val)
          (-Complex.I • transportPMap U (energyOperator μ h)
            ⟨transportedEnergyUnitary μ h hh U t v.val,
              transportedEnergyUnitary_mem_domain μ h hh U t v⟩) t) := by
  obtain ⟨Y,mY,μ,φ,hφ,U,hp,hself,hexp,hcont⟩ :=
    injective_positive_transfer_unbounded_log T hT hinj hn a ha
  letI := mY
  let h := logEnergy a φ
  let hh := logEnergy_measurable a φ hφ
  refine ⟨Y,mY,μ,h,hh,hp,U,hself,transportedEnergy_nonnegative μ h hp U,?_,transportedEnergyUnitary_continuous μ h hh U,
    transportedEnergyUnitary_hasDerivAt μ h hh U⟩
  apply ContinuousLinearMap.ext
  intro v
  apply U.injective
  change U (T v) = U (U.symm (heatOperator μ h hh hp a ha.le (U v)))
  rw [U.apply_symm_apply]
  apply Lp.ext
  filter_upwards [hexp v,heatAction_ae μ h hh hp a ha.le (U v)] with x hx hy
  exact hx.trans hy.symm

end
end TongWorld
