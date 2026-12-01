import Mathlib

/-! # Isometric extension along a possibly non-injective dense linear map

The kernel is quotiented before the complete-space extension. This supplies
the dense-map extension needed in the cyclic spectral representation.
-/
namespace TongWorld
noncomputable section
variable {V W E : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def denseRangeLift (f : V →ₗ[ℂ] E) (e : V →ₗ[ℂ] W)
    (hn : ∀ x, ‖f x‖ = ‖e x‖) : LinearMap.range e →L[ℂ] E :=
  (((LinearMap.ker e).liftQ f (by
    intro x hx
    change f x = 0
    apply norm_eq_zero.mp
    rw [hn]
    change e x = 0 at hx
    rw [hx, norm_zero])).comp e.quotKerEquivRange.symm.toLinearMap).mkContinuous 1 (by
      rintro ⟨x,y,hxy⟩
      simp only [one_mul]
      simpa [← hxy] using (hn y).le)

theorem denseRangeLift_apply (f : V →ₗ[ℂ] E) (e : V →ₗ[ℂ] W)
    (hn : ∀ x, ‖f x‖ = ‖e x‖) (x : V) :
    denseRangeLift f e hn ⟨e x, LinearMap.mem_range_self e x⟩ = f x := by
  simp [denseRangeLift]

def denseIsometryCLM (f : V →ₗ[ℂ] E) (e : V →ₗ[ℂ] W)
    (hd : DenseRange e) (hn : ∀ x, ‖f x‖ = ‖e x‖) : W →L[ℂ] E :=
  (denseRangeLift f e hn).extend (LinearMap.range e).subtypeL
    (by simpa using hd) isUniformEmbedding_subtype_val.isUniformInducing

theorem denseIsometryCLM_apply (f : V →ₗ[ℂ] E) (e : V →ₗ[ℂ] W)
    (hd : DenseRange e) (hn : ∀ x, ‖f x‖ = ‖e x‖) (x : V) :
    denseIsometryCLM f e hd hn (e x) = f x := by
  exact (ContinuousLinearMap.extend_eq (denseRangeLift f e hn)
    (LinearMap.range e).subtypeL (by simpa using hd)
    isUniformEmbedding_subtype_val.isUniformInducing
    ⟨e x, LinearMap.mem_range_self e x⟩).trans (denseRangeLift_apply f e hn x)

def extendDenseIsometry (f : V →ₗ[ℂ] E) (e : V →ₗ[ℂ] W)
    (hd : DenseRange e) (hn : ∀ x, ‖f x‖ = ‖e x‖) : W →ₗᵢ[ℂ] E where
  toLinearMap := (denseIsometryCLM f e hd hn).toLinearMap
  norm_map' := by
    intro x
    change ‖denseIsometryCLM f e hd hn x‖ = ‖x‖
    refine hd.induction ?_ (isClosed_eq (by fun_prop) continuous_norm) x
    rintro y ⟨v,rfl⟩
    change ‖denseIsometryCLM f e hd hn (e v)‖ = _
    rw [denseIsometryCLM_apply, hn]

theorem extendDenseIsometry_apply (f : V →ₗ[ℂ] E) (e : V →ₗ[ℂ] W)
    (hd : DenseRange e) (hn : ∀ x, ‖f x‖ = ‖e x‖) (x : V) :
    extendDenseIsometry f e hd hn (e x) = f x :=
  denseIsometryCLM_apply f e hd hn x

end
end TongWorld
