import Mathlib

/-! # Local lattice dynamics need not have relativistic dispersion
The Bloch wave is a generalized mode, a function on the lattice, rather than
a falsely normalized vector in ℓ²(ℤ). Its exact eigenvalue and small-momentum
limit are derived from the actual nearest-neighbor difference operator. -/
namespace TongWorld
open scoped Topology
open Filter

noncomputable def blochMode (θ : ℝ) (n : ℤ) : ℂ :=
  Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)

noncomputable def latticeHamiltonian (J : ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  (J : ℂ) * (2 * ψ n - ψ (n+1) - ψ (n-1))

theorem bloch_eigenvalue (J θ : ℝ) (n : ℤ) :
    latticeHamiltonian J (blochMode θ) n =
      ((2 * J * (1 - Real.cos θ) : ℝ) : ℂ) * blochMode θ n := by
  have hp : blochMode θ (n+1) = blochMode θ n * Complex.exp ((θ : ℂ) * Complex.I) := by
    unfold blochMode
    rw [show (((n+1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
      (n : ℂ) * (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add]
  have hm : blochMode θ (n-1) = blochMode θ n * Complex.exp (-(θ : ℂ) * Complex.I) := by
    unfold blochMode
    rw [show (((n-1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
      (n : ℂ) * (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add]
  unfold latticeHamiltonian
  rw [hp, hm]
  have hc := Complex.two_cos (θ : ℂ)
  rw [← Complex.ofReal_cos] at hc
  push_cast at hc ⊢
  linear_combination (J : ℂ) * blochMode θ n * hc

theorem lattice_dispersion_quadratic (J a : ℝ) :
    Tendsto (fun k : ℝ => (2 * J * (1 - Real.cos (a*k))) / k^2)
      (𝓝[≠] 0) (𝓝 (J*a^2)) := by
  have hd : HasDerivAt (fun k : ℝ => Real.sin (a*k/2)) (a/2) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul a).div_const 2).sin using 1 <;> simp
  have hs : Tendsto (fun k : ℝ => Real.sin (a*k/2) / k) (𝓝[≠] 0) (𝓝 (a/2)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero
  have ht := (tendsto_const_nhds (x := (4*J))).mul (hs.pow 2)
  have hv : 4*J*(a/2)^2 = J*a^2 := by ring
  rw [hv] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk0 : k ≠ 0 := hk
  have hc := Real.cos_two_mul' (a*k/2)
  have hsc := Real.sin_sq_add_cos_sq (a*k/2)
  have he : 1 - Real.cos (a*k) = 2 * Real.sin (a*k/2)^2 := by
    rw [show 2*(a*k/2)=a*k by ring] at hc
    linarith
  rw [he]
  field_simp
  ring

/-- The slope at zero momentum is zero, unlike a positive-speed massless
linear dispersion on the positive half-line. -/
theorem lattice_dispersion_zero_slope (J a : ℝ) :
    HasDerivAt (fun k : ℝ => 2 * J * (1 - Real.cos (a*k))) 0 0 := by
  convert (hasDerivAt_const (0 : ℝ) 1 |>.sub
    ((hasDerivAt_id (0 : ℝ)).const_mul a).cos).const_mul (2*J) using 1 <;> simp

end TongWorld
