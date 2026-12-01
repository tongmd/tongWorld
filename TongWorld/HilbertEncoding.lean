import Mathlib

/-! # Gram-preserving quantum encodings and their unitary extensions

The family may be linearly dependent. Equality of the full complex Gram matrix
is used to descend synthesis through its kernel, rather than assuming an
isometry exists or treating the given family as a basis.
-/
namespace TongWorld
open scoped BigOperators ComplexConjugate InnerProductSpace

section Gram
variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

noncomputable def synthesis (v : ι → E) : (ι → ℂ) →ₗ[ℂ] E where
  toFun c := ∑ i, c i • v i
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, mul_smul]

theorem synthesis_gram (v : ι → E) (w : ι → F)
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) (c d : ι → ℂ) :
    ⟪synthesis v c, synthesis v d⟫_ℂ =
      ⟪synthesis w c, synthesis w d⟫_ℂ := by
  simp only [synthesis, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, h]

theorem synthesis_norm (v : ι → E) (w : ι → F)
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) (c : ι → ℂ) :
    ‖synthesis v c‖ = ‖synthesis w c‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, synthesis_gram v w h]

theorem synthesis_kernel (v : ι → E) (w : ι → F)
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) :
    LinearMap.ker (synthesis v) ≤ LinearMap.ker (synthesis w) := by
  intro c hc
  change synthesis w c = 0
  apply norm_eq_zero.mp
  rw [← synthesis_norm v w h, LinearMap.mem_ker.mp hc, norm_zero]

/-- The actual linear encoding defined on the synthesis range. -/
noncomputable def gramMap (v : ι → E) (w : ι → F)
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) :
    LinearMap.range (synthesis v) →ₗ[ℂ] F :=
  ((LinearMap.ker (synthesis v)).liftQ (synthesis w) (synthesis_kernel v w h)).comp
    (synthesis v).quotKerEquivRange.symm.toLinearMap

theorem gramMap_synthesis (v : ι → E) (w : ι → F)
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) (c : ι → ℂ) :
    gramMap v w h ⟨synthesis v c, LinearMap.mem_range_self _ c⟩ = synthesis w c := by
  simp only [gramMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply]

noncomputable def gramIsometry (v : ι → E) (w : ι → F)
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) :
    LinearMap.range (synthesis v) →ₗᵢ[ℂ] F where
  toLinearMap := gramMap v w h
  norm_map' x := by
    obtain ⟨c, hc⟩ := x.property
    have hx : x = ⟨synthesis v c, LinearMap.mem_range_self _ c⟩ := Subtype.ext hc.symm
    rw [hx, gramMap_synthesis]
    exact (synthesis_norm v w h c).symm

theorem synthesis_single [DecidableEq ι] (v : ι → E) (i : ι) :
    synthesis v (Pi.single i 1) = v i := by
  simp [synthesis, Pi.single_apply]

/-- The Gram-preserving isometry takes each supplied signal to its target. -/
theorem gramIsometry_signal [DecidableEq ι] (v : ι → E) (w : ι → F)
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) (i : ι) :
    ∃ hv : v i ∈ LinearMap.range (synthesis v),
      gramIsometry v w h ⟨v i, hv⟩ = w i := by
  have hv : v i ∈ LinearMap.range (synthesis v) := ⟨Pi.single i 1, synthesis_single v i⟩
  refine ⟨hv, ?_⟩
  change gramMap v w h ⟨v i, hv⟩ = w i
  convert gramMap_synthesis v w h (Pi.single i 1) using 1 <;> simp [synthesis_single]

/-- In a common finite-dimensional ambient Hilbert space, Gram equality gives
an actual unitary transformation, with no independence assumption on signals. -/
theorem gram_unitary_extension [FiniteDimensional ℂ E]
    (v w : ι → E)
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ∀ i, U (v i) = w i := by
  classical
  let L := (gramIsometry v w h).extend
  have hs : Function.Surjective L := LinearMap.surjective_of_injective L.injective
  refine ⟨LinearIsometryEquiv.ofSurjective L hs, ?_⟩
  intro i
  obtain ⟨hv, hi⟩ := gramIsometry_signal v w h i
  change (gramIsometry v w h).extend (v i) = w i
  exact (LinearIsometry.extend_apply _ ⟨v i, hv⟩).trans hi

end Gram
end TongWorld
