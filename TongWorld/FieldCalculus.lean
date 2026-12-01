import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # Differentiation of actual amplitude-phase fields

These are differential identities for functions, not identities for unrelated
formal symbols called derivatives. They form the local analytic step used by
both Madelung reconstruction and the WKB expansion. -/
namespace TongWorld
open Complex

noncomputable def polarWave (h : ℝ) (R S : ℝ → ℝ) (x : ℝ) : ℂ :=
  (R x : ℂ) * Complex.exp (Complex.I / (h : ℂ) * (S x : ℂ))

theorem polarWave_hasDerivAt (h : ℝ) (R S : ℝ → ℝ) (x r₁ s₁ : ℝ)
    (hR : HasDerivAt R r₁ x) (hS : HasDerivAt S s₁ x) :
    HasDerivAt (polarWave h R S)
      (Complex.exp (Complex.I / (h : ℂ) * (S x : ℂ)) *
        ((r₁ : ℂ) + Complex.I / (h : ℂ) * (R x : ℂ) * (s₁ : ℂ))) x := by
  have he := (hS.ofReal_comp.const_mul (Complex.I / (h : ℂ))).cexp
  convert hR.ofReal_comp.mul he using 1
  dsimp [polarWave]
  ring

theorem polarWave_deriv (h : ℝ) (R S : ℝ → ℝ)
    (hR : Differentiable ℝ R) (hS : Differentiable ℝ S) (x : ℝ) :
    deriv (polarWave h R S) x =
      Complex.exp (Complex.I / (h : ℂ) * (S x : ℂ)) *
        (((deriv R x : ℝ) : ℂ) + Complex.I / (h : ℂ) * (R x : ℂ) * ((deriv S x : ℝ) : ℂ)) :=
  (polarWave_hasDerivAt h R S x _ _ (hR x).hasDerivAt (hS x).hasDerivAt).deriv

/-- Actual second derivative of an amplitude-phase wave. The nonzero scale
assumption is needed only when this is used to identify a semiclassical order. -/
theorem polarWave_second_hasDerivAt (h : ℝ) (R S : ℝ → ℝ)
    (hR : Differentiable ℝ R) (hS : Differentiable ℝ S) (x r₂ s₂ : ℝ)
    (hR₂ : HasDerivAt (deriv R) r₂ x) (hS₂ : HasDerivAt (deriv S) s₂ x) :
    HasDerivAt (deriv (polarWave h R S))
      (Complex.exp (Complex.I / (h : ℂ) * (S x : ℂ)) *
        ((r₂ : ℂ) + 2 * Complex.I / (h : ℂ) * ((deriv R x : ℝ) : ℂ) * ((deriv S x : ℝ) : ℂ) +
          Complex.I / (h : ℂ) * (R x : ℂ) * (s₂ : ℂ) -
            (R x : ℂ) * ((deriv S x : ℝ) : ℂ) ^ 2 / (h : ℂ) ^ 2)) x := by
  have hr := (hR x).hasDerivAt.ofReal_comp
  have hs := (hS x).hasDerivAt.ofReal_comp
  have he := (hs.const_mul (Complex.I / (h : ℂ))).cexp
  have hp := he.mul (hR₂.ofReal_comp.add
    ((hr.mul hS₂.ofReal_comp).const_mul (Complex.I / (h : ℂ))))
  have hf : deriv (polarWave h R S) = fun y =>
      Complex.exp (Complex.I / (h : ℂ) * (S y : ℂ)) *
        (((deriv R y : ℝ) : ℂ) + Complex.I / (h : ℂ) * ((R y : ℂ) * ((deriv S y : ℝ) : ℂ))) := by
    funext y
    rw [polarWave_deriv h R S hR hS]
    ring
  rw [hf]
  convert hp using 1
  ring_nf
  simp [Complex.I_sq]
  ring

theorem polarWave_second_deriv (h : ℝ) (R S : ℝ → ℝ)
    (hR : Differentiable ℝ R) (hS : Differentiable ℝ S)
    (hR₂ : Differentiable ℝ (deriv R)) (hS₂ : Differentiable ℝ (deriv S)) (x : ℝ) :
    deriv (deriv (polarWave h R S)) x =
      Complex.exp (Complex.I / (h : ℂ) * (S x : ℂ)) *
        (((deriv (deriv R) x : ℝ) : ℂ) +
          2 * Complex.I / (h : ℂ) * ((deriv R x : ℝ) : ℂ) * ((deriv S x : ℝ) : ℂ) +
          Complex.I / (h : ℂ) * (R x : ℂ) * ((deriv (deriv S) x : ℝ) : ℂ) -
          (R x : ℂ) * ((deriv S x : ℝ) : ℂ) ^ 2 / (h : ℂ) ^ 2) :=
  (polarWave_second_hasDerivAt h R S hR hS x _ _
    (hR₂ x).hasDerivAt (hS₂ x).hasDerivAt).deriv

/-- The density and probability-current derivatives underlying the continuity
equation are obtained by the product rule for the actual amplitude and phase. -/
theorem polar_density_current_derivatives (m : ℝ) (R S : ℝ → ℝ)
    (hR : Differentiable ℝ R)
    (hS₂ : Differentiable ℝ (deriv S)) (x : ℝ) :
    deriv (fun y => R y ^ 2) x = 2 * R x * deriv R x ∧
    deriv (fun y => R y ^ 2 * deriv S y / m) x =
      (2 * R x * deriv R x * deriv S x + R x ^ 2 * deriv (deriv S) x) / m := by
  constructor
  · convert ((hR x).hasDerivAt.pow 2).deriv using 1
    ring
  · convert ((((hR x).hasDerivAt.pow 2).mul (hS₂ x).hasDerivAt).div_const m).deriv using 1
    ring

private theorem schrodinger_residual_algebra (h m r rt st rx sx rxx sxx V e : ℂ)
    (hh : h ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) :
    Complex.I * h * (e * (rt + Complex.I / h * r * st)) +
      h ^ 2 / (2 * m) * (e * (rxx + 2 * Complex.I / h * rx * sx +
        Complex.I / h * r * sxx - r * sx ^ 2 / h ^ 2)) - V * (r * e) =
      e * (-r * (st + sx ^ 2 / (2 * m) + V - h ^ 2 * rxx / (2 * m * r)) +
        Complex.I * h * (rt + (2 * rx * sx + r * sxx) / (2 * m))) := by
  field_simp (discharger := simp_all) [hh, hm, hr]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The full local Schrödinger residual after amplitude-phase substitution.
All time and space derivatives in this identity are derivatives of the given
fields. A nonvanishing amplitude specifies the local Madelung patch. -/
theorem schrodinger_residual_amplitude_phase (h m V t x : ℝ) (R S : ℝ → ℝ → ℝ)
    (hh : h ≠ 0) (hm : m ≠ 0) (hRx : R t x ≠ 0)
    (hR : Differentiable ℝ (R t)) (hS : Differentiable ℝ (S t))
    (hR₂ : Differentiable ℝ (deriv (R t))) (hS₂ : Differentiable ℝ (deriv (S t)))
    (hRt : DifferentiableAt ℝ (fun τ => R τ x) t)
    (hSt : DifferentiableAt ℝ (fun τ => S τ x) t) :
    Complex.I * (h : ℂ) * deriv (fun τ => polarWave h (R τ) (S τ) x) t +
      (h : ℂ) ^ 2 / (2 * (m : ℂ)) * deriv (deriv (polarWave h (R t) (S t))) x -
      (V : ℂ) * polarWave h (R t) (S t) x =
    Complex.exp (Complex.I / (h : ℂ) * (S t x : ℂ)) *
      (-(R t x : ℂ) *
        ((deriv (fun τ => S τ x) t + deriv (S t) x ^ 2 / (2 * m) + V -
          h ^ 2 * deriv (deriv (R t)) x / (2 * m * R t x) : ℝ) : ℂ) +
        Complex.I * (h : ℂ) *
          ((deriv (fun τ => R τ x) t +
            (2 * deriv (R t) x * deriv (S t) x + R t x * deriv (deriv (S t)) x) /
              (2 * m) : ℝ) : ℂ)) := by
  have hdt := (polarWave_hasDerivAt h (fun τ => R τ x) (fun τ => S τ x) t _ _
    hRt.hasDerivAt hSt.hasDerivAt).deriv
  change deriv (fun τ => polarWave h (R τ) (S τ) x) t = _ at hdt
  rw [hdt, polarWave_second_deriv h (R t) (S t) hR hS hR₂ hS₂]
  unfold polarWave
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hrc : (R t x : ℂ) ≠ 0 := by exact_mod_cast hRx
  push_cast
  generalize Complex.exp (Complex.I / (h : ℂ) * (S t x : ℂ)) = e
  exact schrodinger_residual_algebra _ _ _ _ _ _ _ _ _ _ _ hhc hmc hrc

/-- On a nonzero-amplitude patch, the one-dimensional local Schrödinger
equation is equivalent to quantum Hamilton--Jacobi and amplitude continuity.
The latter becomes density continuity by `polar_density_current_derivatives`. -/
theorem local_schrodinger_iff_madelung (h m V t x : ℝ) (R S : ℝ → ℝ → ℝ)
    (hh : h ≠ 0) (hm : m ≠ 0) (hRx : R t x ≠ 0)
    (hR : Differentiable ℝ (R t)) (hS : Differentiable ℝ (S t))
    (hR₂ : Differentiable ℝ (deriv (R t))) (hS₂ : Differentiable ℝ (deriv (S t)))
    (hRt : DifferentiableAt ℝ (fun τ => R τ x) t)
    (hSt : DifferentiableAt ℝ (fun τ => S τ x) t) :
    (Complex.I * (h : ℂ) * deriv (fun τ => polarWave h (R τ) (S τ) x) t +
      (h : ℂ) ^ 2 / (2 * (m : ℂ)) * deriv (deriv (polarWave h (R t) (S t))) x -
      (V : ℂ) * polarWave h (R t) (S t) x = 0) ↔
    (deriv (fun τ => S τ x) t + deriv (S t) x ^ 2 / (2 * m) + V -
      h ^ 2 * deriv (deriv (R t)) x / (2 * m * R t x) = 0 ∧
     deriv (fun τ => R τ x) t +
       (2 * deriv (R t) x * deriv (S t) x + R t x * deriv (deriv (S t)) x) / (2 * m) = 0) := by
  rw [schrodinger_residual_amplitude_phase h m V t x R S hh hm hRx hR hS hR₂ hS₂ hRt hSt,
    mul_eq_zero]
  simp only [Complex.exp_ne_zero, false_or]
  constructor
  · intro he
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero,
      one_mul, mul_one] at hr hi
    exact ⟨(mul_eq_zero.mp hr).resolve_left (neg_ne_zero.mpr hRx),
      (mul_eq_zero.mp hi).resolve_left hh⟩
  · rintro ⟨hH, hC⟩
    simp [hH, hC]

end TongWorld
