import TongWorld.FieldCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Amplitude-phase calculus in arbitrary finite spatial dimension

Coordinate derivatives are derivatives of actual coordinate restrictions of a
field on `I → ℝ`. The Laplacian is their finite sum. -/
namespace TongWorld
open scoped BigOperators

noncomputable def coordinateDeriv {I F : Type*} [DecidableEq I]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (I → ℝ) → F) (i : I) (x : I → ℝ) : F :=
  deriv (fun r => f (Function.update x i r)) (x i)

noncomputable def coordinateDeriv₂ {I F : Type*} [DecidableEq I]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (I → ℝ) → F) (i : I) (x : I → ℝ) : F :=
  deriv (deriv (fun r => f (Function.update x i r))) (x i)

noncomputable def spatialLaplacian {I F : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (I → ℝ) → F) (x : I → ℝ) : F :=
  ∑ i, coordinateDeriv₂ f i x

noncomputable def polarField {X : Type*} (h : ℝ) (R S : X → ℝ) (x : X) : ℂ :=
  (R x : ℂ) * Complex.exp (Complex.I / (h : ℂ) * (S x : ℂ))

theorem polarField_coordinate_second {I : Type*} [DecidableEq I]
    (h : ℝ) (R S : (I → ℝ) → ℝ) (i : I) (x : I → ℝ)
    (hR : Differentiable ℝ (fun r => R (Function.update x i r)))
    (hS : Differentiable ℝ (fun r => S (Function.update x i r)))
    (hR₂ : Differentiable ℝ (deriv (fun r => R (Function.update x i r))))
    (hS₂ : Differentiable ℝ (deriv (fun r => S (Function.update x i r)))) :
    coordinateDeriv₂ (polarField h R S) i x =
      Complex.exp (Complex.I / (h : ℂ) * (S x : ℂ)) *
        (Complex.ofReal (coordinateDeriv₂ R i x) +
          2 * Complex.I / (h : ℂ) * Complex.ofReal (coordinateDeriv R i x) *
            Complex.ofReal (coordinateDeriv S i x) +
          Complex.I / (h : ℂ) * (R x : ℂ) * Complex.ofReal (coordinateDeriv₂ S i x) -
          (R x : ℂ) * Complex.ofReal (coordinateDeriv S i x) ^ 2 / (h : ℂ) ^ 2) := by
  simpa only [coordinateDeriv₂, coordinateDeriv, polarField, polarWave,
    Function.update_eq_self] using polarWave_second_deriv h
      (fun r => R (Function.update x i r)) (fun r => S (Function.update x i r))
      hR hS hR₂ hS₂ (x i)

/-- Exact Laplacian of a field in any finite dimension. The cross-gradient and
phase-gradient-square terms are finite coordinate sums of actual derivatives. -/
theorem polarField_laplacian {I : Type*} [Fintype I] [DecidableEq I]
    (h : ℝ) (R S : (I → ℝ) → ℝ) (x : I → ℝ)
    (hR : ∀ i, Differentiable ℝ (fun r => R (Function.update x i r)))
    (hS : ∀ i, Differentiable ℝ (fun r => S (Function.update x i r)))
    (hR₂ : ∀ i, Differentiable ℝ (deriv (fun r => R (Function.update x i r))))
    (hS₂ : ∀ i, Differentiable ℝ (deriv (fun r => S (Function.update x i r)))) :
    spatialLaplacian (polarField h R S) x =
      Complex.exp (Complex.I / (h : ℂ) * (S x : ℂ)) *
        (Complex.ofReal (spatialLaplacian R x) +
          2 * Complex.I / (h : ℂ) *
            Complex.ofReal (∑ i, coordinateDeriv R i x * coordinateDeriv S i x) +
          Complex.I / (h : ℂ) * (R x : ℂ) * Complex.ofReal (spatialLaplacian S x) -
          (R x : ℂ) / (h : ℂ) ^ 2 * Complex.ofReal (∑ i, coordinateDeriv S i x ^ 2)) := by
  let e := Complex.exp (Complex.I / (h : ℂ) * (S x : ℂ))
  have he (i : I) : coordinateDeriv₂ (polarField h R S) i x =
      e * Complex.ofReal (coordinateDeriv₂ R i x) +
        (e * (2 * Complex.I / (h : ℂ))) *
          Complex.ofReal (coordinateDeriv R i x * coordinateDeriv S i x) +
        (e * Complex.I / (h : ℂ) * (R x : ℂ)) * Complex.ofReal (coordinateDeriv₂ S i x) -
        (e * (R x : ℂ) / (h : ℂ) ^ 2) * Complex.ofReal (coordinateDeriv S i x ^ 2) := by
    rw [polarField_coordinate_second h R S i x (hR i) (hS i) (hR₂ i) (hS₂ i)]
    dsimp [e]
    push_cast
    ring
  unfold spatialLaplacian
  simp_rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Complex.ofReal_sum]
  dsimp [e]
  ring

private theorem finite_schrodinger_algebra
    (h m r rt st cross gradSq lapR lapS V e : ℂ)
    (hh : h ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) :
    Complex.I * h * (e * (rt + Complex.I / h * r * st)) +
      h ^ 2 / (2 * m) * (e * (lapR + 2 * Complex.I / h * cross +
        Complex.I / h * r * lapS - r / h ^ 2 * gradSq)) - V * (r * e) =
      e * (-r * (st + gradSq / (2 * m) + V - h ^ 2 * lapR / (2 * m * r)) +
        Complex.I * h * (rt + (2 * cross + r * lapS) / (2 * m))) := by
  field_simp (discharger := simp_all) [hh, hm, hr]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Local Madelung equivalence for every finite spatial dimension. Derivatives
are taken from the fields themselves; positivity/nonvanishing selects a local
amplitude-phase patch, with no global phase-existence assumption. -/
theorem finite_dimensional_madelung {I : Type*} [Fintype I] [DecidableEq I]
    (h m V t : ℝ) (x : I → ℝ) (R S : ℝ → (I → ℝ) → ℝ)
    (hh : h ≠ 0) (hm : m ≠ 0) (hRx : R t x ≠ 0)
    (hR : ∀ i, Differentiable ℝ (fun r => R t (Function.update x i r)))
    (hS : ∀ i, Differentiable ℝ (fun r => S t (Function.update x i r)))
    (hR₂ : ∀ i, Differentiable ℝ (deriv (fun r => R t (Function.update x i r))))
    (hS₂ : ∀ i, Differentiable ℝ (deriv (fun r => S t (Function.update x i r))))
    (hRt : DifferentiableAt ℝ (fun τ => R τ x) t)
    (hSt : DifferentiableAt ℝ (fun τ => S τ x) t) :
    (Complex.I * (h : ℂ) * deriv (fun τ => polarField h (R τ) (S τ) x) t +
      (h : ℂ) ^ 2 / (2 * (m : ℂ)) * spatialLaplacian (polarField h (R t) (S t)) x -
      (V : ℂ) * polarField h (R t) (S t) x = 0) ↔
    (deriv (fun τ => S τ x) t + (∑ i, coordinateDeriv (S t) i x ^ 2) / (2 * m) + V -
      h ^ 2 * spatialLaplacian (R t) x / (2 * m * R t x) = 0 ∧
     deriv (fun τ => R τ x) t +
       (2 * (∑ i, coordinateDeriv (R t) i x * coordinateDeriv (S t) i x) +
         R t x * spatialLaplacian (S t) x) / (2 * m) = 0) := by
  let H := deriv (fun τ => S τ x) t +
    (∑ i, coordinateDeriv (S t) i x ^ 2) / (2 * m) + V -
      h ^ 2 * spatialLaplacian (R t) x / (2 * m * R t x)
  let C := deriv (fun τ => R τ x) t +
    (2 * (∑ i, coordinateDeriv (R t) i x * coordinateDeriv (S t) i x) +
      R t x * spatialLaplacian (S t) x) / (2 * m)
  have hdt := (polarWave_hasDerivAt h (fun τ => R τ x) (fun τ => S τ x) t _ _
    hRt.hasDerivAt hSt.hasDerivAt).deriv
  change deriv (fun τ => polarField h (R τ) (S τ) x) t = _ at hdt
  have he : Complex.I * (h : ℂ) * deriv (fun τ => polarField h (R τ) (S τ) x) t +
      (h : ℂ) ^ 2 / (2 * (m : ℂ)) * spatialLaplacian (polarField h (R t) (S t)) x -
      (V : ℂ) * polarField h (R t) (S t) x =
      Complex.exp (Complex.I / (h : ℂ) * (S t x : ℂ)) *
        (-(R t x : ℂ) * (H : ℂ) + Complex.I * (h : ℂ) * (C : ℂ)) := by
    rw [hdt, polarField_laplacian h (R t) (S t) x hR hS hR₂ hS₂]
    dsimp only [polarField, H, C]
    push_cast
    exact finite_schrodinger_algebra _ _ _ _ _ _ _ _ _ _ _
      (by exact_mod_cast hh) (by exact_mod_cast hm) (by exact_mod_cast hRx)
  change _ ↔ H = 0 ∧ C = 0
  rw [he, mul_eq_zero]
  simp only [Complex.exp_ne_zero, false_or]
  constructor
  · intro hz
    have hr := congrArg Complex.re hz
    have hi := congrArg Complex.im hz
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero,
      one_mul, mul_one] at hr hi
    exact ⟨(mul_eq_zero.mp hr).resolve_left (neg_ne_zero.mpr hRx),
      (mul_eq_zero.mp hi).resolve_left hh⟩
  · rintro ⟨hH, hC⟩
    simp [hH, hC]

theorem coordinate_probability_current_derivative {I : Type*} [DecidableEq I]
    (m : ℝ) (R S : (I → ℝ) → ℝ) (i : I) (x : I → ℝ)
    (hR : Differentiable ℝ (fun r => R (Function.update x i r)))
    (hS₂ : Differentiable ℝ (deriv (fun r => S (Function.update x i r)))) :
    coordinateDeriv (fun y => R y ^ 2 * coordinateDeriv S i y / m) i x =
      (2 * R x * coordinateDeriv R i x * coordinateDeriv S i x +
        R x ^ 2 * coordinateDeriv₂ S i x) / m := by
  simpa only [coordinateDeriv, coordinateDeriv₂, Function.update_idem,
    Function.update_self, Function.update_eq_self] using
    (polar_density_current_derivatives m (fun r => R (Function.update x i r))
      (fun r => S (Function.update x i r)) hR hS₂ (x i)).2

/-- The amplitude-continuity equation in the Madelung theorem is exactly the
actual density-continuity equation, including divergence of probability current. -/
theorem finite_dimensional_density_continuity {I : Type*} [Fintype I] [DecidableEq I]
    (m t : ℝ) (x : I → ℝ) (R S : ℝ → (I → ℝ) → ℝ)
    (hm : m ≠ 0) (hRx : R t x ≠ 0)
    (hR : ∀ i, Differentiable ℝ (fun r => R t (Function.update x i r)))
    (hS₂ : ∀ i, Differentiable ℝ (deriv (fun r => S t (Function.update x i r))))
    (hRt : DifferentiableAt ℝ (fun τ => R τ x) t) :
    (deriv (fun τ => R τ x ^ 2) t +
      ∑ i, coordinateDeriv (fun y => R t y ^ 2 * coordinateDeriv (S t) i y / m) i x = 0) ↔
    (deriv (fun τ => R τ x) t +
      (2 * (∑ i, coordinateDeriv (R t) i x * coordinateDeriv (S t) i x) +
        R t x * spatialLaplacian (S t) x) / (2 * m) = 0) := by
  have ht : deriv (fun τ => R τ x ^ 2) t = 2 * R t x * deriv (fun τ => R τ x) t := by
    convert (hRt.hasDerivAt.pow 2).deriv using 1
    ring
  rw [ht]
  simp_rw [coordinate_probability_current_derivative m (R t) (S t) _ x (hR _) (hS₂ _)]
  have he : 2 * R t x * deriv (fun τ => R τ x) t +
      (∑ i, (2 * R t x * coordinateDeriv (R t) i x * coordinateDeriv (S t) i x +
        R t x ^ 2 * coordinateDeriv₂ (S t) i x) / m) =
      (2 * R t x) * (deriv (fun τ => R τ x) t +
        (2 * (∑ i, coordinateDeriv (R t) i x * coordinateDeriv (S t) i x) +
          R t x * spatialLaplacian (S t) x) / (2 * m)) := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp_rw [mul_assoc]
    simp only [← Finset.mul_sum]
    unfold spatialLaplacian
    field_simp [hm]
    ring
  rw [he, mul_eq_zero]
  simp [hRx]

end TongWorld
