import TongWorld.AxesTable
import TongWorld.AxesBand
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

/-! # A square minor with complementary antidiagonals -/

namespace TongWorld.ArithmeticCuts
open Matrix
variable {l t r s : ℕ} {K : Type*} [Field K]

theorem axes_minor_unit (hr : t ≤ r) (hs : t ≤ s) (he : r+s=l+t)
    {P : Matrix (Fin l) (Fin l) K} {Q W : Matrix (Fin l) (Fin t ⊕ Fin t) K}
    {Q' W' : Matrix (Fin t ⊕ Fin t) (Fin l) K}
    (hP : AxesBand P l)
    (hQ : AxesBand (Q.submatrix id Sum.inl) r)
    (hQ' : AxesBand (Q'.submatrix Sum.inl id) r)
    (hW : AxesBand (W.submatrix id Sum.inr) s)
    (hW' : AxesBand (W'.submatrix Sum.inr id) s)
    (hZ : ∀ i j, Q i (.inr j) = 0) (hZ' : ∀ i j, Q' (.inr i) j = 0) :
    (axesMinor P Q W Q' W').det ≠ 0 := by
  intro hdet
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x := fun i => v (.inl i)
  let y := fun i => v (.inr (.inl i))
  let a := fun i => v (.inr (.inr (.inl i)))
  let b := fun i => v (.inr (.inr (.inr i)))
  have h₁ : P *ᵥ y = Q.submatrix id Sum.inl *ᵥ a := by
    funext i
    have h := congrFun hker (.inl i)
    simp [AxesIndex,axesMinor,mulVec,dotProduct,Fintype.sum_sum_type,hZ] at h
    simp only [mulVec,dotProduct,submatrix_apply,id_eq,y,a]
    linear_combination h
  have h₂ : W'.submatrix Sum.inr id *ᵥ y = 0 := by
    funext i
    have h := congrFun hker (.inr (.inr (.inr i)))
    simpa [AxesIndex,axesMinor,mulVec,dotProduct,Fintype.sum_sum_type,hZ',y] using h
  obtain ⟨hy,ha⟩ := axes_band_zero hr hs he hP hQ hW' h₁ h₂
  have h₃ : P *ᵥ x = W.submatrix id Sum.inr *ᵥ b := by
    funext i
    have h := congrFun hker (.inr (.inl i))
    have ha' : ∀ j, v (.inr (.inr (.inl j))) = 0 := fun j => congrFun ha j
    simp [AxesIndex,axesMinor,mulVec,dotProduct,Fintype.sum_sum_type,ha'] at h
    simp only [mulVec,dotProduct,submatrix_apply,id_eq,x,b]
    linear_combination -h
  have h₄ : Q'.submatrix Sum.inl id *ᵥ x = 0 := by
    funext i
    have h := congrFun hker (.inr (.inr (.inl i)))
    have hy' : ∀ j, v (.inr (.inl j)) = 0 := fun j => congrFun hy j
    simpa [AxesIndex,axesMinor,mulVec,dotProduct,Fintype.sum_sum_type,hy',x] using h
  obtain ⟨hx,hb⟩ := axes_band_zero hs hr (by omega) hP hW hQ' h₃ h₄
  apply hv
  funext i
  rcases i with i | i | i | i
  · exact congrFun hx i
  · exact congrFun hy i
  · exact congrFun ha i
  · exact congrFun hb i

end TongWorld.ArithmeticCuts
