import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # First variation of integrated quadratic fields -/
namespace TongWorld
open MeasureTheory
open scoped BigOperators

theorem integral_square_affine {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hff : Integrable (fun x => f x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hgg : Integrable (fun x => g x ^ 2) μ) (ε : ℝ) :
    (∫ x, (f x + ε * g x) ^ 2 ∂μ) =
      (∫ x, f x ^ 2 ∂μ) + (2 * ε) * (∫ x, f x * g x ∂μ) +
        ε ^ 2 * (∫ x, g x ^ 2 ∂μ) := by
  have he : (fun x => (f x + ε * g x) ^ 2) =
      fun x => (f x ^ 2 + (2 * ε) * (f x * g x)) + ε ^ 2 * g x ^ 2 := by
    funext x
    ring
  have hs := integral_add (hff.add (hfg.const_mul (2 * ε))) (hgg.const_mul (ε ^ 2))
  simp only [Pi.add_apply] at hs
  rw [he, hs, integral_add hff (hfg.const_mul (2 * ε)), integral_const_mul, integral_const_mul]

theorem integral_square_affine_hasDerivAt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hff : Integrable (fun x => f x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hgg : Integrable (fun x => g x ^ 2) μ) :
    HasDerivAt (fun ε => ∫ x, (f x + ε * g x) ^ 2 ∂μ)
      (2 * ∫ x, f x * g x ∂μ) 0 := by
  have he := funext (integral_square_affine μ f g hff hfg hgg)
  rw [he]
  have hd := ((hasDerivAt_const (0 : ℝ) (∫ x, f x ^ 2 ∂μ)).add
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (∫ x, f x * g x ∂μ))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (∫ x, g x ^ 2 ∂μ))
  convert hd using 1
  simp only [id_eq]
  ring

noncomputable def quadraticFieldAction {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) (w : I → ℝ) (F : I → X → ℝ) : ℝ :=
  ∑ i, w i * ∫ x, F i x ^ 2 ∂μ

/-- A genuine Gateaux derivative of a continuous-domain field action. Signed
weights are permitted, as required by Lorentzian quadratic actions. -/
theorem quadraticFieldAction_hasDerivAt {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) (w : I → ℝ) (F G : I → X → ℝ)
    (hFF : ∀ i, Integrable (fun x => F i x ^ 2) μ)
    (hFG : ∀ i, Integrable (fun x => F i x * G i x) μ)
    (hGG : ∀ i, Integrable (fun x => G i x ^ 2) μ) :
    HasDerivAt (fun ε => quadraticFieldAction μ w (fun i x => F i x + ε * G i x))
      (2 * ∑ i, w i * ∫ x, F i x * G i x ∂μ) 0 := by
  have hd := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    (integral_square_affine_hasDerivAt μ (F i) (G i) (hFF i) (hFG i) (hGG i)).const_mul (w i))
  unfold quadraticFieldAction
  convert hd using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end TongWorld
