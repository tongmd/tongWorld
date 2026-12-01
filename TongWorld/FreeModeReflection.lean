import Mathlib

/-! # Continuous reflection positivity of the free scalar covariance mode

All integrals are Lebesgue integrals on the positive half-axis. Complex
conjugation and product-measure integrability are explicit.
-/
namespace TongWorld
open MeasureTheory
open scoped ComplexConjugate
noncomputable section

def modeWeight (ω : ℝ) (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  (Real.exp (-ω*s) : ℂ)*f s

def reflectedModeKernel (ω : ℝ) (f : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (starRingEnd ℂ) (f p.1) * (Real.exp (-ω*|p.1+p.2|) : ℂ) * f p.2 /
    ((2*ω : ℝ) : ℂ)

theorem free_mode_reflection_factorization (ω : ℝ) (hω : 0 < ω) (f : ℝ → ℂ)
    (hf : IntegrableOn (modeWeight ω f) (Set.Ioi 0)) :
    Integrable (reflectedModeKernel ω f)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) ∧
    (∫ p, reflectedModeKernel ω f p
      ∂(volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) =
      (Complex.normSq (∫ s in Set.Ioi 0, modeWeight ω f s) : ℂ) / ((2*ω : ℝ) : ℂ) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  have he : reflectedModeKernel ω f =ᵐ[μ.prod μ]
      fun p => ((starRingEnd ℂ) (modeWeight ω f p.1) * modeWeight ω f p.2) /
        ((2*ω : ℝ) : ℂ) := by
    have hs : ∀ᵐ s ∂μ, 0 < s := ae_restrict_mem measurableSet_Ioi
    have hp : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, 0 < p.1 ∧ 0 < p.2 := by
      apply (Measure.ae_prod_iff_ae_ae ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd))).mpr
      filter_upwards [hs] with s hs'
      filter_upwards [hs] with t ht
      exact ⟨hs',ht⟩
    filter_upwards [hp] with p hp
    rcases p with ⟨s,t⟩
    rcases hp with ⟨hs,ht⟩
    unfold reflectedModeKernel modeWeight
    rw [abs_of_nonneg (by linarith : 0 ≤ s+t)]
    have hx : Real.exp (-ω*(s+t)) = Real.exp (-ω*s)*Real.exp (-ω*t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hx]
    simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  have hi : Integrable (fun p : ℝ × ℝ =>
      ((starRingEnd ℂ) (modeWeight ω f p.1)*modeWeight ω f p.2)/((2*ω : ℝ) : ℂ))
      (μ.prod μ) := (((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hf).mul_prod hf).div_const _
  refine ⟨hi.congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_div]
  have hp : (∫ p : ℝ × ℝ, (starRingEnd ℂ) (modeWeight ω f p.1)*modeWeight ω f p.2 ∂μ.prod μ) =
      (∫ s, (starRingEnd ℂ) (modeWeight ω f s) ∂μ) * (∫ s, modeWeight ω f s ∂μ) :=
    integral_prod_mul (fun s => (starRingEnd ℂ) (modeWeight ω f s)) (modeWeight ω f)
  rw [hp,integral_conj,← Complex.normSq_eq_conj_mul_self]

theorem free_mode_reflection_nonnegative (ω : ℝ) (hω : 0 < ω) (f : ℝ → ℂ)
    (hf : IntegrableOn (modeWeight ω f) (Set.Ioi 0)) :
    0 ≤ (∫ p, reflectedModeKernel ω f p
      ∂(volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))).re := by
  rw [(free_mode_reflection_factorization ω hω f hf).2]
  simp only [← Complex.ofReal_div,Complex.ofReal_re]
  exact div_nonneg (Complex.normSq_nonneg _) (by positivity)

end
end TongWorld
