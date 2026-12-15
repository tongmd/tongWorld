import TongWorld.ContinuousLawSelectionLimits

/-!
# Bessel transform of a product-Haar empirical harmonic

Integrate a common reference angle against the exponential of the summed
projections. Integrating the angle first gives the Bessel function of the
resultant length. Integrating the independent phases first gives a product.
-/

namespace TongWorld

open MeasureTheory Filter
open private circleProduct_integral_prod exp_cos_periodic from TongWorld.FoundationalIdentifiability

private theorem haar_bessel_angle {j : ℕ} (hj : 0 < j) (h ψ : ℝ) :
    (∫ x, Real.exp (h * Real.cos ((j:ℝ) * x - ψ)) ∂μ_circle) = besselI0 h := by
  rw [harmonic_scaling_preserves_circle_integral (exp_cos_periodic h)
    (by apply Continuous.intervalIntegrable; fun_prop) hj ψ,
    circle_integral_eq_interval, ← besselI0_eq_circle_integral]

private theorem haar_bessel_resultant {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (h : ℝ) :
    (∫ φ, ∏ i, Real.exp (h * Real.cos (x i - φ)) ∂μ_circle) =
      besselI0 (h * n * Real.sqrt (orderParamSq x)) := by
  let z : ℂ := ⟨(1 / (n:ℝ)) * ∑ i, Real.cos (x i), (1 / (n:ℝ)) * ∑ i, Real.sin (x i)⟩
  have hz : ‖z‖ = Real.sqrt (orderParamSq x) := by
    rw [Complex.norm_def]
    simp [z, Complex.normSq, orderParamSq, pow_two]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hc : ∑ i, Real.cos (x i) = n * (Real.sqrt (orderParamSq x) * Real.cos z.arg) := by
    rw [← hz, Complex.norm_mul_cos_arg]
    change _ = (n:ℝ) * ((1 / (n:ℝ)) * ∑ i, Real.cos (x i))
    field_simp
  have hs : ∑ i, Real.sin (x i) = n * (Real.sqrt (orderParamSq x) * Real.sin z.arg) := by
    rw [← hz, Complex.norm_mul_sin_arg]
    change _ = (n:ℝ) * ((1 / (n:ℝ)) * ∑ i, Real.sin (x i))
    field_simp
  have hφ := haar_bessel_angle (j := 1) (by decide) (h * n * Real.sqrt (orderParamSq x)) z.arg
  simp only [Nat.cast_one, one_mul] at hφ
  rw [← hφ]
  apply integral_congr_ae
  filter_upwards with φ
  rw [← Real.exp_sum, ← Finset.mul_sum]
  simp only [Real.cos_sub, Finset.sum_add_distrib, ← Finset.sum_mul, hc, hs]
  ring_nf

/-- The empirical resultant of any positive harmonic has the same Bessel
transform under independent uniform phase angles. -/
theorem haar_bessel {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (h : ℝ) :
    (∫ θ : Fin n → ℝ, besselI0 (h * n * Real.sqrt (orderParamSq
      (fun i => (j:ℝ) * θ i))) ∂circleProduct n) = besselI0 h ^ n := by
  let F (θ : Fin n → ℝ) (φ : ℝ) := ∏ i, Real.exp (h * Real.cos ((j:ℝ) * θ i - φ))
  have hF : Integrable (Function.uncurry F) ((circleProduct n).prod μ_circle) := by
    apply (integrable_const (Real.exp |h| ^ n)).mono'
    · exact (show Continuous (Function.uncurry F) by
        unfold Function.uncurry F
        fun_prop).aestronglyMeasurable
    filter_upwards with p
    change ‖∏ i, Real.exp (h * Real.cos ((j:ℝ) * p.1 i - p.2))‖ ≤ _
    rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))]
    rw [show Real.exp |h| ^ n = ∏ _ : Fin n, Real.exp |h| by simp]
    exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun i _ =>
      Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
  calc
    _ = ∫ θ, ∫ φ, F θ φ ∂μ_circle ∂circleProduct n := by
      exact integral_congr_ae (Eventually.of_forall fun θ =>
        (haar_bessel_resultant hn (fun i => (j:ℝ) * θ i) h).symm)
    _ = ∫ φ, ∫ θ, F θ φ ∂circleProduct n ∂μ_circle := integral_integral_swap hF
    _ = _ := by
      have hconst (φ : ℝ) : (∫ θ, F θ φ ∂circleProduct n) = besselI0 h ^ n := by
        rw [show (∫ θ, F θ φ ∂circleProduct n) =
          ∏ _ : Fin n, ∫ x, Real.exp (h * Real.cos ((j:ℝ) * x - φ)) ∂μ_circle from
          circleProduct_integral_prod (fun _ : Fin n => fun x =>
            Real.exp (h * Real.cos ((j:ℝ) * x - φ)))]
        simp only [haar_bessel_angle hj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp [hconst]

theorem haar_bessel_integrable {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (h : ℝ) :
    Integrable (fun θ : Fin n → ℝ => besselI0 (h * n * Real.sqrt
      (orderParamSq (fun i => (j:ℝ) * θ i)))) (circleProduct n) := by
  apply Integrable.of_integral_ne_zero
  rw [haar_bessel hn hj h]
  exact pow_ne_zero _ (zero_lt_one.trans_le (besselI0_ge_one h)).ne'

end TongWorld
