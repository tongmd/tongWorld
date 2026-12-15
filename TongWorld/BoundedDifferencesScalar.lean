import Mathlib.Probability.Moments.Tilted
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith

/-!
# Hoeffding's lemma for a bounded oscillation

The second derivative of the log moment generating function is the
variance under the exponentially tilted law. This law is supported on
the same interval as the original one, so Popoviciu's bound applies at
every tilt, including negative arguments.
-/

namespace TongWorld.ObserverExtension
open MeasureTheory ProbabilityTheory Filter
noncomputable section

private theorem quadratic_envelope {g : ℝ → ℝ} {c : ℝ}
    (ha : ∀ x, AnalyticAt ℝ g x) (h0 : g 0 = 0) (h1 : deriv g 0 = 0)
    (h2 : ∀ x, iteratedDeriv 2 g x ≤ (c / 2)^2) (t : ℝ) :
    g t ≤ c^2 * t^2 / 8 := by
  let f (x : ℝ) := c^2 * x^2 / 8 - g x
  let p (x : ℝ) := c^2 * x / 4 - deriv g x
  have hf (x : ℝ) : HasDerivAt f (p x) x := by
    have h := (((hasDerivAt_id' x).pow 2).const_mul (c^2)).div_const 8
    convert h.sub (ha x).differentiableAt.hasDerivAt using 1
    unfold p
    ring
  have he : deriv f = p := funext (fun x => (hf x).deriv)
  have hp (x : ℝ) : HasDerivAt p (c^2 / 4 - deriv (deriv g) x) x := by
    have h := ((hasDerivAt_id' x).const_mul (c^2)).div_const 4
    simpa only [mul_one] using h.sub (ha x).deriv.differentiableAt.hasDerivAt
  have cv : ConvexOn ℝ Set.univ f := by
    apply convexOn_of_deriv2_nonneg' convex_univ
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · rw [he]
      exact fun x _ => (hp x).differentiableAt.differentiableWithinAt
    · intro x _
      change 0 ≤ deriv (deriv f) x
      rw [he, (hp x).deriv]
      have h := h2 x
      rw [iteratedDeriv_eq_iterate] at h
      change deriv (deriv g) x ≤ _ at h
      linarith
  have hmin := cv.isMinOn_of_rightDeriv_eq_zero
    (by simp : (0:ℝ) ∈ interior (Set.univ : Set ℝ)) (by
      rw [(hf 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)]
      simp [p,h1])
  have h : f 0 ≤ f t := hmin (Set.mem_univ t)
  simpa [f,h0, sub_nonneg] using h

private theorem interval_of_osc {Ω : Type*} (x₀ : Ω) (X : Ω → ℝ)
    {c : ℝ} (hc : ∀ x y, |X x - X y| ≤ c) :
    ∃ a, ∀ x, X x ∈ Set.Icc a (a+c) := by
  have hne : (Set.range X).Nonempty := ⟨_,x₀,rfl⟩
  have hl (x : Ω) : X x - c ∈ lowerBounds (Set.range X) := by
    rintro _ ⟨y,rfl⟩
    linarith [(abs_le.mp (hc x y)).2]
  refine ⟨sInf (Set.range X), fun x => ⟨csInf_le ⟨_,hl x₀⟩ ⟨x,rfl⟩, ?_⟩⟩
  exact (sub_le_iff_le_add).mp (le_csInf hne (hl x))

theorem oscillation_mgf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → ℝ) (hF : Measurable F) {c : ℝ}
    (hc : ∀ x y, |F x - F y| ≤ c) (t : ℝ) :
    (∫ x, Real.exp (t * (F x - ∫ z, F z ∂μ)) ∂μ) ≤ Real.exp (c^2 * t^2 / 8) := by
  obtain ⟨x₀,_⟩ := nonempty_of_measure_ne_zero (by simp : μ Set.univ ≠ 0)
  have hB (x : Ω) : |F x| ≤ c + |F x₀| := by
    simpa only [sub_add_cancel] using (abs_add_le (F x-F x₀) (F x₀)).trans
      (add_le_add_right (hc x x₀) _)
  have hi : Integrable F μ := (integrable_const (c + |F x₀|)).mono'
    hF.aestronglyMeasurable (Eventually.of_forall fun x => by simpa using hB x)
  let X (x : Ω) := F x - ∫ z, F z ∂μ
  have hX : Measurable X := hF.sub measurable_const
  obtain ⟨a,ha⟩ := interval_of_osc x₀ X (c := c) (by
    intro x y
    simpa only [X,sub_sub_sub_cancel_right] using hc x y)
  have hmg (s : ℝ) : Integrable (fun x => Real.exp (s * X x)) μ := by
    refine (integrable_const (Real.exp (|s| * (c + |F x₀| + |∫ z, F z ∂μ|)))).mono'
      ((measurable_const.mul hX).exp.aestronglyMeasurable) (Eventually.of_forall ?_)
    intro x
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add_right (hB x) _))
      (abs_nonneg s)
  have hall (s : ℝ) : s ∈ interior (integrableExpSet X μ) := by
    rw [show integrableExpSet X μ = Set.univ from Set.eq_univ_of_forall hmg, interior_univ]
    trivial
  change mgf X μ t ≤ _
  rw [← exp_cgf (hmg t), Real.exp_le_exp]
  refine quadratic_envelope (fun s => analyticAt_cgf (hall s)) cgf_zero ?_ ?_ t
  · rw [deriv_cgf_zero (hall 0)]
    simp [X,integral_sub hi (integrable_const _)]
  · intro s
    letI : IsProbabilityMeasure (μ.tilted (fun x => s * X x)) :=
      isProbabilityMeasure_tilted (hmg s)
    rw [← variance_tilted_mul (hall s)]
    simpa only [add_sub_cancel_left] using
      variance_le_sq_of_bounded (μ := μ.tilted (fun x => s * X x))
        (Eventually.of_forall ha) hX.aemeasurable

end
end TongWorld.ObserverExtension
