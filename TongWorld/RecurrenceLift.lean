import Mathlib.Data.Int.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Lifting a modular recurrence to an integral sum of real powers -/

namespace TongWorld.ArithmeticCuts

/-- Replacing the recurrence coefficients by congruent ones with distinct
real characteristic roots preserves every term modulo M. The weights are
chosen so the first n terms agree over the integers. -/
theorem recurrence_lift {n M : ℕ} (hn : 0 < n) (c b : Fin n → ℤ) (x : Fin n → ℝ)
    (hb : ∀ i, b i ≡ c i [ZMOD (M:ℤ)]) (hx : Function.Injective x)
    (hp : ∀ j, x j ^ n = ∑ i : Fin n, (b i:ℝ)*x j ^ i.val)
    (F : ℕ → ℤ) (hF : ∀ k : ℕ, F (k+n) ≡ ∑ i : Fin n, c i * F (k+i.val) [ZMOD (M:ℤ)]) :
    ∃ (u : Fin n → ℝ) (V : ℕ → ℤ), (∀ k, V k ≡ F k [ZMOD (M:ℤ)]) ∧
      ∀ k, ∑ i : Fin n, u i * x i ^ k = (V k:ℝ) := by
  have hu : IsUnit (Matrix.vandermonde x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx))
  obtain ⟨u,hu⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu (fun i => (F i.val : ℝ))
  let f (k : ℕ) := ∑ i : Fin n, u i * x i ^ k
  have hrec (k : ℕ) : f (k+n) = ∑ i : Fin n, (b i : ℝ) * f (k+i.val) := by
    simp only [f,pow_add,hp,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ac_rfl
  have hl (k : ℕ) : ∃ v : ℤ, v ≡ F k [ZMOD (M:ℤ)] ∧ f k = (v : ℝ) := by
    induction k using Nat.case_strong_induction_on with
    | hz => exact ⟨F 0,Int.ModEq.refl _,congrFun hu ⟨0,hn⟩⟩
    | hi k ih =>
      by_cases hk : k+1 < n
      · exact ⟨F (k+1),Int.ModEq.refl _,congrFun hu ⟨k+1,hk⟩⟩
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hk)
      choose v hv he using fun i : Fin n => ih (a+i.val) (by omega)
      rw [ha]
      refine ⟨∑ i, b i * v i,Int.ModEq.trans ?_ (hF a).symm,?_⟩
      · rw [Int.modEq_iff_dvd,← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun i _ => ((hb i).mul (hv i)).dvd
      · rw [hrec,Int.cast_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [he,Int.cast_mul]
  choose V hV he using hl
  exact ⟨u,V,hV,he⟩

end TongWorld.ArithmeticCuts
