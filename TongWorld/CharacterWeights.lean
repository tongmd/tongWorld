import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Integer weights separating all additive characters -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {I : Type*} [AddCommGroup I] [Fintype I]

noncomputable def recordEigen (w : I → ℤ) (χ : AddChar I ℂ) : ℂ :=
  ∑ i, (w i:ℂ) * χ i

private theorem avoid_integers {X : Type*} [Finite X] (f : X → ℂ) :
    ∃ z : ℤ, ∀ x : X, (z:ℂ) ≠ f x := by
  have hs : Set.Finite ((Int.cast : ℤ → ℂ) ⁻¹' Set.range f) :=
    (Set.finite_range f).preimage Int.cast_injective.injOn
  obtain ⟨z,hz⟩ := hs.exists_not_mem
  exact ⟨z,fun x h => hz ⟨x,h.symm⟩⟩

private theorem recordEigen_increment (w : I → ℤ) (i : I) (z : ℤ) (χ : AddChar I ℂ) :
    recordEigen (fun j => w j + if j = i then z else 0) χ = recordEigen w χ + (z:ℂ)*χ i := by
  simp [recordEigen,add_mul,ite_mul,Finset.sum_add_distrib]

/-- A collision after the update implies that the old values agreed
and that the characters agree on the newly tested coordinate. -/
private theorem eigen_step (w : I → ℤ) (i : I) :
    ∃ v : I → ℤ, ∀ χ ψ : AddChar I ℂ, recordEigen v χ = recordEigen v ψ →
      recordEigen w χ = recordEigen w ψ ∧ χ i = ψ i := by
  obtain ⟨z,hz⟩ := avoid_integers (fun a : AddChar I ℂ × AddChar I ℂ =>
    (recordEigen w a.2 - recordEigen w a.1)/(a.1 i - a.2 i))
  refine ⟨fun j => w j + if j = i then z else 0,fun χ ψ h => ?_⟩
  rw [recordEigen_increment,recordEigen_increment] at h
  have he : χ i = ψ i := by
    by_contra hne
    apply hz (χ,ψ)
    apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
    rw [mul_sub,sub_eq_sub_iff_add_eq_add,add_comm]
    exact h
  rw [he] at h
  exact ⟨add_right_cancel h,he⟩

private theorem eigen_separating (I : Type*) [AddCommGroup I] [Fintype I] :
    ∃ w : I → ℤ, Function.Injective (recordEigen w) := by
  have aux (S : Finset I) : ∃ w : I → ℤ,
      ∀ χ ψ : AddChar I ℂ, recordEigen w χ = recordEigen w ψ → ∀ i ∈ S, χ i = ψ i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨w,hw⟩ := ih
      obtain ⟨v,hv⟩ := eigen_step w i
      refine ⟨v,fun χ ψ h j hj => ?_⟩
      obtain ⟨he,hi⟩ := hv χ ψ h
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      exact hw χ ψ he j hj
  obtain ⟨w,hw⟩ := aux Finset.univ
  exact ⟨w,fun χ ψ h => DFunLike.ext _ _ fun i => hw χ ψ h i (Finset.mem_univ _)⟩

/-- Every character equals one at zero, so an integer translation of
all eigenvalues is realized by changing a single integer weight. -/
private theorem eigen_translation (w : I → ℤ) (hw : Function.Injective (recordEigen w))
    (z : ℤ) : ∃ v : I → ℤ, Function.Injective (recordEigen v) ∧
      ∀ χ : AddChar I ℂ, recordEigen v χ = recordEigen w χ + (z:ℂ) := by
  let v := fun j => w j + if j = 0 then z else 0
  have hv (χ : AddChar I ℂ) : recordEigen v χ = recordEigen w χ + (z:ℂ) := by
    simp only [v,recordEigen_increment,AddChar.map_zero_eq_one,mul_one]
  refine ⟨v,fun χ ψ h => hw ?_,hv⟩
  rw [hv,hv] at h
  exact add_right_cancel h

/-- Prescribe the sum of the weights without losing spectral separation. -/
theorem separating_weights (I : Type*) [AddCommGroup I] [Fintype I] (L : ℤ) :
    ∃ w : I → ℤ, Function.Injective (recordEigen w) ∧ recordEigen w 0 = (L:ℂ) := by
  obtain ⟨w,hw⟩ := eigen_separating I
  obtain ⟨v,hv,h⟩ := eigen_translation w hw (L - ∑ i, w i)
  refine ⟨v,hv,?_⟩
  rw [h]
  simp [recordEigen]

/-- A common translation can also avoid zero on the whole dual group. -/
theorem nonsingular_weights (I : Type*) [AddCommGroup I] [Fintype I] :
    ∃ w : I → ℤ, Function.Injective (recordEigen w) ∧ ∀ χ, recordEigen w χ ≠ 0 := by
  obtain ⟨w,hw⟩ := eigen_separating I
  obtain ⟨z,hz⟩ := avoid_integers (fun χ => -recordEigen w χ)
  obtain ⟨v,hv,h⟩ := eigen_translation w hw z
  refine ⟨v,hv,fun χ he => hz χ ?_⟩
  rw [h,add_comm] at he
  exact eq_neg_of_add_eq_zero_left he

end TongWorld.ArithmeticCuts
