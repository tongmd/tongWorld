import TongWorld.MultidimensionalFields

/-! # Exact rest-energy phase removal for the Klein–Gordon equation -/
namespace TongWorld
open scoped BigOperators

noncomputable def complexExponentialPhase (a : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (a * (t : ℂ)) * f t

theorem complexExponentialPhase_second_deriv (a : ℂ) (f : ℝ → ℂ)
    (hf : Differentiable ℝ f) (hf₂ : Differentiable ℝ (deriv f)) (t : ℝ) :
    deriv (deriv (complexExponentialPhase a f)) t =
      Complex.exp (a * (t : ℂ)) * (a^2 * f t + 2*a*deriv f t + deriv (deriv f) t) := by
  have he (s : ℝ) : HasDerivAt (fun r : ℝ => Complex.exp (a * (r : ℂ)))
      (Complex.exp (a * (s : ℂ)) * a) s := by
    simpa using ((hasDerivAt_id s).ofReal_comp.const_mul a).cexp
  have hd : deriv (complexExponentialPhase a f) =
      fun s : ℝ => Complex.exp (a * (s : ℂ)) * (a * f s + deriv f s) := by
    funext s
    have hs := ((he s).mul (hf s).hasDerivAt).deriv
    convert hs using 1
    dsimp [complexExponentialPhase]
    ring
  rw [hd]
  have h₂ := ((he t).mul (((hf t).hasDerivAt.const_mul a).add (hf₂ t).hasDerivAt)).deriv
  convert h₂ using 1
  ring

theorem spatialLaplacian_const_mul {I : Type*} [Fintype I] [DecidableEq I]
    (e : ℂ) (f : (I → ℝ) → ℂ) (x : I → ℝ) :
    spatialLaplacian (fun y => e * f y) x = e * spatialLaplacian f x := by
  simp only [spatialLaplacian, coordinateDeriv₂, deriv_const_mul_field', deriv_const_mul_field,
    Finset.mul_sum]

/-- Removing exp(-i m c² t / h) from the actual Klein–Gordon differential
operator yields the Schrödinger operator with its exact second-time-derivative
correction. -/
theorem kleinGordon_rest_phase_identity {I : Type*} [Fintype I] [DecidableEq I]
    (h m c t : ℝ) (ψ : ℝ → (I → ℝ) → ℂ) (x : I → ℝ)
    (hh : h ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0)
    (hψ : Differentiable ℝ (fun τ => ψ τ x))
    (hψ₂ : Differentiable ℝ (deriv (fun τ => ψ τ x))) :
    (-(h : ℂ)^2 / (2*(m : ℂ))) *
      (((c : ℂ)^2)⁻¹ * deriv (deriv (fun τ : ℝ =>
          Complex.exp (-Complex.I*(m : ℂ)*(c : ℂ)^2/(h : ℂ)*(τ : ℂ)) * ψ τ x)) t -
        spatialLaplacian (fun y => Complex.exp (-Complex.I*(m : ℂ)*(c : ℂ)^2/(h : ℂ)*(t : ℂ)) * ψ t y) x +
        (m : ℂ)^2*(c : ℂ)^2/(h : ℂ)^2 *
          (Complex.exp (-Complex.I*(m : ℂ)*(c : ℂ)^2/(h : ℂ)*(t : ℂ)) * ψ t x)) /
      Complex.exp (-Complex.I*(m : ℂ)*(c : ℂ)^2/(h : ℂ)*(t : ℂ)) =
      Complex.I*(h : ℂ)*deriv (fun τ => ψ τ x) t +
        (h : ℂ)^2/(2*(m : ℂ))*spatialLaplacian (ψ t) x -
        (h : ℂ)^2/(2*(m : ℂ)*(c : ℂ)^2)*deriv (deriv (fun τ => ψ τ x)) t := by
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have ht := complexExponentialPhase_second_deriv
    (-Complex.I*(m : ℂ)*(c : ℂ)^2/(h : ℂ)) (fun τ => ψ τ x) hψ hψ₂ t
  unfold complexExponentialPhase at ht
  rw [ht, spatialLaplacian_const_mul]
  generalize he : Complex.exp (-Complex.I*(m : ℂ)*(c : ℂ)^2/(h : ℂ)*(t : ℂ)) = e
  have hene : e ≠ 0 := he ▸ Complex.exp_ne_zero _
  field_simp (discharger := simp_all) [hhc, hmc, hcc, hene]
  ring_nf
  simp only [Complex.I_sq]
  ring

end TongWorld
