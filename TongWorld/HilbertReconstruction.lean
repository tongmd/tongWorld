import Mathlib

/-! # Hilbert reconstruction from an arbitrary positive sesquilinear form

No finite-dimensional assumption is made. The input Core contains exactly
Hermitian symmetry, sesquilinearity and nonnegative diagonal. Its induced
seminorm is separated by the null quotient and then completed. This is the
Hilbert-space construction used in reflection positivity; Euclidean translation
operators and OS consistency/regularity axioms are separate obligations.
-/
namespace TongWorld
open scoped InnerProductSpace
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [q : PreInnerProductSpace.Core ℂ V]

attribute [local instance 10] InnerProductSpace.Core.toSeminormedAddCommGroup
  InnerProductSpace.Core.toSeminormedSpace

local instance (priority := 10) formInnerProductSpace : InnerProductSpace ℂ V where
  inner := q.inner
  norm_sq_eq_re_inner x := by
    change (Real.sqrt (RCLike.re (q.inner x x))) ^ 2 = _
    exact Real.sq_sqrt (q.re_inner_nonneg x)
  conj_inner_symm := q.conj_inner_symm
  add_left := q.add_left
  smul_left := q.smul_left

/-- The actual null-space separation quotient followed by completion. -/
def FormHilbert (V : Type*) [AddCommGroup V] [Module ℂ V]
    [PreInnerProductSpace.Core ℂ V] :=
  UniformSpace.Completion (SeparationQuotient V)

instance formHilbertNormed : NormedAddCommGroup (FormHilbert V) := by
  unfold FormHilbert
  infer_instance

instance formHilbertInner : InnerProductSpace ℂ (FormHilbert V) := by
  unfold FormHilbert
  infer_instance

instance formHilbertComplete : CompleteSpace (FormHilbert V) := by
  unfold FormHilbert
  infer_instance

def formHilbertMap : V →ₗ[ℂ] FormHilbert V :=
  (UniformSpace.Completion.toComplL : SeparationQuotient V →L[ℂ] FormHilbert V).toLinearMap.comp
    (SeparationQuotient.mkCLM ℂ V).toLinearMap

/-- The original form is exactly the reconstructed Hilbert inner product. -/
theorem formHilbertMap_inner (x y : V) :
    ⟪formHilbertMap x, formHilbertMap y⟫_ℂ = q.inner x y := by
  change ⟪((SeparationQuotient.mk x : SeparationQuotient V) :
      UniformSpace.Completion (SeparationQuotient V)),
    ((SeparationQuotient.mk y : SeparationQuotient V) :
      UniformSpace.Completion (SeparationQuotient V))⟫_ℂ = _
  rw [UniformSpace.Completion.inner_coe, SeparationQuotient.inner_mk_mk]

/-- The map kills precisely the null vectors of the original form. -/
theorem formHilbertMap_null_iff (x : V) :
    formHilbertMap x = 0 ↔ q.inner x x = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), formHilbertMap_inner]

/-- No Hilbert directions are added beyond completing the image. -/
theorem formHilbertMap_dense : DenseRange (formHilbertMap (V := V)) := by
  change DenseRange (((↑) : SeparationQuotient V → UniformSpace.Completion
    (SeparationQuotient V)) ∘ SeparationQuotient.mk)
  exact UniformSpace.Completion.denseRange_coe.comp
    SeparationQuotient.surjective_mk.denseRange
      (UniformSpace.Completion.continuous_coe (SeparationQuotient V))

/-- Equality in the completed realization is exactly zero norm of the
difference in the input form, so this is genuinely its null quotient. -/
theorem formHilbertMap_eq_iff (x y : V) :
    formHilbertMap x = formHilbertMap y ↔ q.inner (x - y) (x - y) = 0 := by
  rw [← sub_eq_zero, ← map_sub, formHilbertMap_null_iff]

end
end TongWorld
