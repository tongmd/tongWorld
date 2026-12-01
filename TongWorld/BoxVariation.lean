import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic

/-! # Actual integration by parts in arbitrary finite-dimensional boxes

The boundary identity is derived from mathlib's divergence theorem. Partial
derivatives are applications of the actual Fréchet derivative to coordinate
vectors. These lemmas support multidimensional Fisher and field variations. -/
namespace TongWorld
open MeasureTheory
open scoped BigOperators

noncomputable def partialD {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (i : Fin n) (x : Fin n → ℝ) : ℝ := fderiv ℝ f x (Pi.single i 1)

theorem continuous_partialD {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 f) (i : Fin n) : Continuous (partialD f i) := by
  exact ((hf.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const

theorem box_partial_integral_zero {n : ℕ} (a b : Fin (n + 1) → ℝ) (hab : a ≤ b)
    (f : (Fin (n + 1) → ℝ) → ℝ) (hf : ContDiff ℝ 1 f) (i : Fin (n + 1))
    (hb : ∀ x, x i = a i ∨ x i = b i → f x = 0) :
    (∫ x in Set.Icc a b, partialD f i x) = 0 := by
  let F := fun j : Fin (n + 1) => if j = i then f else fun _ => (0 : ℝ)
  let F' := fun j : Fin (n + 1) => if j = i then fderiv ℝ f else fun _ => 0
  have hc : ∀ j, ContinuousOn (F j) (Set.Icc a b) := by
    intro j
    by_cases hj : j = i
    · simpa [F, hj] using hf.continuous.continuousOn
    · simp only [F, hj, if_false]
      exact continuous_const.continuousOn
  have hd : ∀ x ∈ (Set.pi Set.univ (fun j => Set.Ioo (a j) (b j))) \ ∅,
      ∀ j, HasFDerivAt (F j) (F' j x) x := by
    intro x _ j
    by_cases hj : j = i
    · simpa [F, F', hj] using ((hf.differentiable (by norm_num)) x).hasFDerivAt
    · simp only [F, F', hj, if_false]
      exact hasFDerivAt_const _ _
  have hs (x : Fin (n + 1) → ℝ) :
      (∑ j, F' j x (Pi.single j 1)) = partialD f i x := by
    rw [Finset.sum_eq_single i]
    · simp [F', partialD]
    · intro j _ hji
      simp [F', hji]
    · simp
  have hi : IntegrableOn (fun x => ∑ j, F' j x (Pi.single j 1)) (Set.Icc a b) := by
    simp_rw [hs]
    exact (continuous_partialD f hf i).integrableOn_Icc
  have hdiv := integral_divergence_of_hasFDerivWithinAt_off_countable' a b hab F F' ∅
    Set.countable_empty hc hd hi
  simp_rw [hs] at hdiv
  rw [hdiv]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = i
  · subst j
    have hfFront (y : Fin n → ℝ) : F i (Fin.insertNth i (b i) y) = 0 := by
      simp only [F, if_pos rfl]
      exact hb _ (Or.inr (Fin.insertNth_apply_same _ _ _))
    have hfBack (y : Fin n → ℝ) : F i (Fin.insertNth i (a i) y) = 0 := by
      simp only [F, if_pos rfl]
      exact hb _ (Or.inl (Fin.insertNth_apply_same _ _ _))
    simp_rw [hfFront, hfBack]
    simp
  · simp [F, hj]

theorem partialD_mul {n : ℕ} (f g : (Fin n → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin n) (x : Fin n → ℝ) :
    partialD (fun y => f y * g y) i x =
      f x * partialD g i x + g x * partialD f i x := by
  unfold partialD
  rw [fderiv_mul (hf x) (hg x)]
  simp

/-- Multidimensional integration by parts, with the vanishing boundary factor
specified as a property of the actual test function. -/
theorem box_integration_by_parts {n : ℕ} (a b : Fin (n + 1) → ℝ) (hab : a ≤ b)
    (f g : (Fin (n + 1) → ℝ) → ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (i : Fin (n + 1)) (hb : ∀ x, x i = a i ∨ x i = b i → g x = 0) :
    (∫ x in Set.Icc a b, f x * partialD g i x) =
      -(∫ x in Set.Icc a b, g x * partialD f i x) := by
  have hz := box_partial_integral_zero a b hab (fun x => f x * g x) (hf.mul hg) i
    (fun x hx => by change f x * g x = 0; rw [hb x hx, mul_zero])
  simp_rw [partialD_mul f g (hf.differentiable (by norm_num))
    (hg.differentiable (by norm_num))] at hz
  have hi₁ : IntegrableOn (fun x => f x * partialD g i x) (Set.Icc a b) :=
    (hf.continuous.mul (continuous_partialD g hg i)).integrableOn_Icc
  have hi₂ : IntegrableOn (fun x => g x * partialD f i x) (Set.Icc a b) :=
    (hg.continuous.mul (continuous_partialD f hf i)).integrableOn_Icc
  rw [integral_add hi₁ hi₂] at hz
  linarith

end TongWorld
