import TongWorld.PlaneWaveDispersion

/-! # Massive scalar modes and physical energy units -/
namespace TongWorld
open scoped BigOperators

/-- Actual nonzero cosine solutions of the massive wave equation have the
mass-shell wavevector, with no presumed dispersion relation. -/
theorem massive_planeWave_iff {n : ℕ} (σ : Fin n → ℝ) (a μ : ℝ)
    (ha : a ≠ 0) (k : Fin n → ℝ) :
    (∀ x, flatWaveOperator σ (realPlaneWave a k) x + μ^2*realPlaneWave a k x = 0) ↔
      (∑ i, σ i*(k i)^2) = μ^2 := by
  constructor
  · intro h
    have he := h 0
    rw [realPlaneWave_waveOperator] at he
    simp only [realPlaneWave,linearPlanePhase,Pi.zero_apply,mul_zero,
      Finset.sum_const_zero,Real.cos_zero,mul_one] at he
    have hf : (μ^2-(∑ i, σ i*(k i)^2))*a = 0 := by linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right ha)).symm
  · intro h x
    rw [realPlaneWave_waveOperator,h]
    ring

theorem massive_minkowski_planeWave_iff {n : ℕ} (c ω a μ : ℝ)
    (k : Fin n → ℝ) (hc : c ≠ 0) (ha : a ≠ 0) :
    (∀ x : Fin (n+1) → ℝ,
      flatWaveOperator (Fin.cons (c^2)⁻¹ (fun _ => -1))
        (realPlaneWave a (Fin.cons (-ω) k)) x + μ^2*realPlaneWave a (Fin.cons (-ω) k) x = 0) ↔
      ω^2 = c^2*((∑ i, (k i)^2)+μ^2) := by
  rw [massive_planeWave_iff _ a μ ha]
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,neg_sq,neg_one_mul,
    Finset.sum_neg_distrib]
  have hc2 : c^2 ≠ 0 := pow_ne_zero _ hc
  constructor
  · intro h
    field_simp [hc2] at h
    nlinarith
  · intro h
    rw [h]
    field_simp [hc2]

/-- Relabeling the constructed Euclidean mode frequency by E=ℏcω, p=ℏk,
and m=ℏμ/c yields the relativistic energy identity. -/
theorem scalar_mode_energy_momentum {n : ℕ} (ℏ c μ : ℝ) (k : Fin n → ℝ)
    (hc : c ≠ 0) :
    (ℏ*c*Real.sqrt ((∑ i, (k i)^2)+μ^2))^2 =
      c^2*(∑ i, (ℏ*k i)^2)+(ℏ*μ/c)^2*c^4 := by
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  simp_rw [mul_pow,← Finset.mul_sum]
  field_simp [hc]
  ring

end TongWorld
