import TongWorld.FieldStationarity
import Mathlib.Analysis.Matrix

/-! # The fundamental lemma for symmetric tensor fields -/
namespace TongWorld
open MeasureTheory
open scoped BigOperators ContDiff Matrix

/-- All smooth compact symmetric tensor tests determine a continuous
symmetric tensor pointwise in the box interior. -/
theorem symmetric_tensor_box_fundamental_lemma {n : ℕ} (a b : Fin n → ℝ)
    (E : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hE : ∀ i j, Continuous (E i j)) (hsym : ∀ i j x, E i j x = E j i x)
    (htest : ∀ H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, ContDiff ℝ 3 (fun x => H x i j)) → HasCompactSupport H →
      tsupport H ⊆ openBox a b → (∀ x i j, H x i j = H x j i) →
      (∫ x in Set.Icc a b, ∑ i, ∑ j, H x i j * E i j x) = 0) :
    ∀ i j x, x ∈ openBox a b → E i j x = 0 := by
  intro i j
  apply box_fundamental_lemma a b (E i j) (hE i j)
  intro f hf hc hs
  let B : Matrix (Fin n) (Fin n) ℝ := fun u v =>
    (if u = i ∧ v = j then 1 else 0) + (if u = j ∧ v = i then 1 else 0)
  let H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun x => f x • B
  have hH : ∀ u v, ContDiff ℝ 3 (fun x => H x u v) := by
    intro u v
    exact (contDiff_infty.mp hf 3).mul contDiff_const
  have hHcompact : HasCompactSupport H := hc.smul_right
  have hHsupport : tsupport H ⊆ openBox a b :=
    (tsupport_smul_subset_left f (fun _ => B)).trans hs
  have hHsym (x) (u v) : H x u v = H x v u := by
    simp only [H,Matrix.smul_apply,smul_eq_mul,B]
    congr 1
    simp only [and_comm]
    rw [add_comm]
  have hv := htest H hH hHcompact hHsupport hHsym
  have hcontract (x : Fin n → ℝ) : (∑ u, ∑ v, H x u v * E u v x) =
      2 * (f x * E i j x) := by
    simp only [H, Matrix.smul_apply, smul_eq_mul, B, mul_add, add_mul,
      Finset.sum_add_distrib]
    simp only [ite_and, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hsum (a b : Fin n) : (∑ u, ∑ v, if u = a then
        if v = b then f x * E u v x else 0 else 0) = f x * E a b x := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro u _ hu
        simp [hu]
      · simp
    rw [hsum i j,hsum j i,hsym j i x]
    ring
  simp_rw [hcontract] at hv
  rw [integral_const_mul] at hv
  linarith

end TongWorld
