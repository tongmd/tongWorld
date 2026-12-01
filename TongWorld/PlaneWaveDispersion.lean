import TongWorld.MaxwellEquations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Actual plane-wave solutions and their dispersion relation

All differential operators are the actual Fréchet coordinate derivatives.
The null wavevector condition follows from the wave equation for a nonzero
mode, and a polarization constraint supplies the Lorenz gauge for Maxwell. -/
namespace TongWorld
open scoped BigOperators

noncomputable def linearPlanePhase {n : ℕ} (k x : Fin n → ℝ) : ℝ := ∑ i, k i * x i
noncomputable def realPlaneWave {n : ℕ} (a : ℝ) (k x : Fin n → ℝ) : ℝ :=
  a * Real.cos (linearPlanePhase k x)

private theorem linearPlanePhase_hasFDerivAt {n : ℕ} (k x : Fin n → ℝ) :
    HasFDerivAt (linearPlanePhase k)
      (∑ i, k i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  exact HasFDerivAt.sum (u := Finset.univ) (fun i _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) i x).const_mul (k i))

private theorem phase_linearMap_apply {n : ℕ} (k : Fin n → ℝ) (i : Fin n) :
    (∑ j, k j • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ))
      (Pi.single i 1) = k i := by
  simp [ContinuousLinearMap.sum_apply, Pi.single_apply]

theorem realPlaneWave_contDiff {n : ℕ} (a : ℝ) (k : Fin n → ℝ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (realPlaneWave a k) := by
  apply contDiff_const.mul
  apply ContDiff.cos
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (contDiff_apply ℝ ℝ i)

theorem realPlaneWave_partialD {n : ℕ} (a : ℝ) (k : Fin n → ℝ)
    (i : Fin n) (x : Fin n → ℝ) :
    partialD (realPlaneWave a k) i x = -a * k i * Real.sin (linearPlanePhase k x) := by
  have hd := ((linearPlanePhase_hasFDerivAt k x).cos.const_mul a).fderiv
  unfold partialD realPlaneWave
  rw [hd]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,phase_linearMap_apply]
  ring

theorem realPlaneWave_partialD₂ {n : ℕ} (a : ℝ) (k : Fin n → ℝ)
    (i : Fin n) (x : Fin n → ℝ) :
    partialD (partialD (realPlaneWave a k) i) i x = -(k i)^2 * realPlaneWave a k x := by
  have he : partialD (realPlaneWave a k) i =
      fun y => -a * k i * Real.sin (linearPlanePhase k y) := funext (realPlaneWave_partialD a k i)
  rw [he]
  have hd := ((linearPlanePhase_hasFDerivAt k x).sin.const_mul (-a*k i)).fderiv
  unfold partialD
  rw [hd]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,phase_linearMap_apply,realPlaneWave]
  ring

theorem realPlaneWave_waveOperator {n : ℕ} (σ : Fin n → ℝ)
    (a : ℝ) (k x : Fin n → ℝ) :
    flatWaveOperator σ (realPlaneWave a k) x =
      -(∑ i, σ i*(k i)^2) * realPlaneWave a k x := by
  unfold flatWaveOperator
  simp_rw [realPlaneWave_partialD₂]
  calc
    _ = ∑ i, (-(σ i*(k i)^2)) * realPlaneWave a k x := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← Finset.sum_mul,Finset.sum_neg_distrib]

/-- A nonzero plane mode solves the actual wave equation exactly when its
wavevector is null for the constant inverse metric. -/
theorem realPlaneWave_null_iff {n : ℕ} (σ : Fin n → ℝ)
    (a : ℝ) (ha : a ≠ 0) (k : Fin n → ℝ) :
    (∀ x, flatWaveOperator σ (realPlaneWave a k) x = 0) ↔ (∑ i, σ i*(k i)^2) = 0 := by
  constructor
  · intro h
    have he := h 0
    rw [realPlaneWave_waveOperator] at he
    simp only [realPlaneWave,linearPlanePhase,Pi.zero_apply,mul_zero,Finset.sum_const_zero,
      Real.cos_zero,mul_one] at he
    exact neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_right ha)
  · intro h x
    rw [realPlaneWave_waveOperator,h,neg_zero,zero_mul]

theorem planeWave_gaugeDivergence {n : ℕ} (σ a k : Fin n → ℝ) (x : Fin n → ℝ) :
    gaugeDivergence σ (fun j => realPlaneWave (a j) k) x =
      -(∑ i, σ i*a i*k i) * Real.sin (linearPlanePhase k x) := by
  unfold gaugeDivergence
  simp_rw [realPlaneWave_partialD]
  calc
    _ = ∑ i, (-(σ i*a i*k i)) * Real.sin (linearPlanePhase k x) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← Finset.sum_mul,Finset.sum_neg_distrib]

/-- Transverse polarization gives the actual Lorenz gauge. For any nonzero
polarization, the source-free Maxwell PDE is equivalent to null dispersion. -/
theorem maxwell_planeWave_null_iff {n : ℕ} (σ a k : Fin n → ℝ)
    (ha : ∃ j, a j ≠ 0) (htransverse : (∑ i, σ i*a i*k i) = 0) :
    (∀ j x, maxwellResidual σ (fun i => realPlaneWave (a i) k) j x = 0) ↔
      (∑ i, σ i*(k i)^2) = 0 := by
  have hg (x) : gaugeDivergence σ (fun i => realPlaneWave (a i) k) x = 0 := by
    rw [planeWave_gaugeDivergence,htransverse,neg_zero,zero_mul]
  have he (j x) := maxwell_lorenz_gauge σ (fun i => realPlaneWave (a i) k)
    (fun i => realPlaneWave_contDiff (a i) k 2) hg j x
  constructor
  · intro h
    obtain ⟨j,hj⟩ := ha
    apply (realPlaneWave_null_iff σ (a j) hj k).mp
    intro x
    rw [← he]
    exact h j x
  · intro h j x
    rw [he,realPlaneWave_waveOperator,h,neg_zero,zero_mul]

/-- With phase k·x−ωt and □=c⁻²∂t²−Δ, the actual wave PDE yields
ω²=c²|k|². This is the ideal nondispersive plane-mode speed relation. -/
theorem minkowski_planeWave_dispersion {n : ℕ} (c ω a : ℝ) (k : Fin n → ℝ)
    (hc : c ≠ 0) (ha : a ≠ 0) :
    (∀ x : Fin (n+1) → ℝ,
      flatWaveOperator (Fin.cons (c^2)⁻¹ (fun _ => -1))
        (realPlaneWave a (Fin.cons (-ω) k)) x = 0) ↔
      ω^2 = c^2 * (∑ i, (k i)^2) := by
  rw [realPlaneWave_null_iff _ a ha]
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

/-- The full Maxwell plane-wave family, with a nonzero transverse
polarization, has the same derived Minkowski dispersion relation. -/
theorem minkowski_maxwell_planeWave_dispersion {n : ℕ}
    (c ω : ℝ) (k : Fin n → ℝ) (a : Fin (n+1) → ℝ) (hc : c ≠ 0)
    (ha : ∃ j, a j ≠ 0)
    (htransverse : (∑ i : Fin (n+1),
      (Fin.cons (c^2)⁻¹ (fun _ => -1) : Fin (n+1) → ℝ) i * a i *
      (Fin.cons (-ω) k : Fin (n+1) → ℝ) i) = 0) :
    (∀ j x, maxwellResidual (Fin.cons (c^2)⁻¹ (fun _ => -1))
      (fun i => realPlaneWave (a i) (Fin.cons (-ω) k)) j x = 0) ↔
      ω^2 = c^2 * (∑ i, (k i)^2) := by
  rw [maxwell_planeWave_null_iff _ a _ ha htransverse]
  have he := minkowski_planeWave_dispersion c ω 1 k hc one_ne_zero
  rw [realPlaneWave_null_iff _ 1 one_ne_zero] at he
  exact he

end TongWorld
