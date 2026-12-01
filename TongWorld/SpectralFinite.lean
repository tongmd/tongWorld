import TongWorld.SpectralDynamics

/-! # Nonzero finite Hamiltonians and the imaginary-axis boundary

This module derives the eigenvector action of the actual operator exponential
from its convergent power series. A nonzero eigenvalue is then obtained from
the finite-dimensional self-adjoint spectral theorem, rather than postulated.
-/
namespace TongWorld
open scoped InnerProductSpace

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem operator_exp_eigenvector (T : E →L[ℂ] E) (μ : ℂ) (v : E)
    (hv : T v = μ • v) :
    NormedSpace.exp ℂ T v = Complex.exp μ • v := by
  have hp (n : ℕ) : (T ^ n) v = μ ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, hv,
        smul_smul, pow_succ']
      rw [mul_comm]
  let ev := ContinuousLinearMap.apply ℂ E v
  have ho := ev.hasSum (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) T)
  have hs := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) μ).smul_const v
  rw [Complex.exp_eq_exp_ℂ]
  apply ho.unique
  convert hs using 1
  ext n
  simp only [NormedSpace.expSeries_apply_eq, ev, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.smul_apply, hp, smul_smul, smul_eq_mul]

/-- A nonzero real eigenvalue forces the real part of the complex time to
vanish whenever the exponential preserves that eigenvector's norm. -/
theorem eigenvector_norm_preservation_axis (H : E →L[ℂ] E) (μ : ℝ) (hμ : μ ≠ 0)
    (v : E) (hv : v ≠ 0) (heigen : H v = (μ : ℂ) • v) (z : ℂ) :
    ‖NormedSpace.exp ℂ ((-z) • H) v‖ = ‖v‖ ↔ z.re = 0 := by
  have he : ((-z) • H) v = (-z * (μ : ℂ)) • v := by
    change (-z) • H v = _
    rw [heigen, smul_smul]
  rw [operator_exp_eigenvector _ _ _ he, norm_smul, Complex.norm_exp]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hreal : (-z * (μ : ℂ)).re = -z.re * μ := by simp [Complex.mul_re]
  rw [hreal]
  constructor
  · intro h
    have hexp : Real.exp (-z.re * μ) = 1 := by nlinarith
    have hz := (Real.exp_eq_one_iff _).mp hexp
    exact (mul_eq_zero.mp hz).resolve_right hμ |> neg_eq_zero.mp
  · intro hz
    simp [hz]

theorem pureImaginary_exponential_unitary (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (z : ℂ) (hz : z.re = 0) :
    NormedSpace.exp ℂ ((-z) • H) ∈ unitary (E →L[ℂ] E) := by
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  have hstar : star z = -z := by
    apply Complex.ext <;> simp [Complex.star_def, hz]
  simp [star_smul, hH.star_eq, hstar]

end Hilbert

section Finite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E]

/-- Spectral existence for any nonzero finite self-adjoint operator. -/
theorem nonzero_selfAdjoint_eigenpair (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) (hne : H ≠ 0) :
    ∃ (μ : ℝ) (v : E), μ ≠ 0 ∧ v ≠ 0 ∧ H v = (μ : ℂ) • v := by
  classical
  let hS := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH
  let b := hS.eigenvectorBasis (n := Module.finrank ℂ E) rfl
  have hex : ∃ i, hS.eigenvalues (n := Module.finrank ℂ E) rfl i ≠ 0 := by
    by_contra h
    push_neg at h
    have hz : H.toLinearMap = 0 := b.toBasis.ext fun i => by
      rw [LinearMap.zero_apply]
      change H.toLinearMap (hS.eigenvectorBasis rfl i) = 0
      have hi := hS.apply_eigenvectorBasis (n := Module.finrank ℂ E) rfl i
      rw [h i] at hi
      simpa using hi
    apply hne
    ext x
    exact LinearMap.congr_fun hz x
  obtain ⟨i, hi⟩ := hex
  exact ⟨_, b i, hi, b.toBasis.ne_zero i, hS.apply_eigenvectorBasis rfl i⟩

/-- Among all complex times, the exponential of a nonzero finite self-adjoint
Hamiltonian preserves every norm exactly on the imaginary axis. -/
theorem finite_exponential_norm_preserving_iff (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) (hne : H ≠ 0) (z : ℂ) :
    (∀ v : E, ‖NormedSpace.exp ℂ ((-z) • H) v‖ = ‖v‖) ↔ z.re = 0 := by
  constructor
  · intro hall
    obtain ⟨μ, v, hμ, hv, he⟩ := nonzero_selfAdjoint_eigenpair H hH hne
    exact (eigenvector_norm_preservation_axis H μ hμ v hv he z).mp (hall v)
  · intro hz v
    exact ContinuousLinearMap.norm_map_of_mem_unitary
      (pureImaginary_exponential_unitary H hH z hz) v

end Finite
end TongWorld
