import Mathlib

/-! # Unitary multiplication dynamics for an arbitrary measurable real energy

The energy function is not assumed bounded. These are actual operators on L²,
not pointwise scalar identities. The generator domain is developed separately.
-/
namespace TongWorld
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (h : X → ℝ) (hh : Measurable h)

def energyPhase (t : ℝ) (x : X) : ℂ :=
  Complex.exp (-Complex.I * ((t * h x : ℝ) : ℂ))

theorem energyPhase_norm (t : ℝ) (x : X) : ‖energyPhase h t x‖ = 1 := by
  simp [energyPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem energyPhase_add (s t : ℝ) (x : X) :
    energyPhase h (s+t) x = energyPhase h s x * energyPhase h t x := by
  unfold energyPhase
  rw [show -Complex.I * (((s+t)*h x : ℝ) : ℂ) =
      -Complex.I * ((s*h x : ℝ) : ℂ) + -Complex.I * ((t*h x : ℝ) : ℂ) by
        push_cast; ring, Complex.exp_add]

include hh in
theorem energyPhase_measurable (t : ℝ) : Measurable (energyPhase h t) := by
  unfold energyPhase
  fun_prop

def energyPhase_memLp (t : ℝ) (f : Lp ℂ 2 μ) :
    MemLp (fun x => energyPhase h t x * f x) 2 μ :=
  (Lp.memLp f).congr_norm
    ((energyPhase_measurable h hh t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x => by rw [norm_mul, energyPhase_norm, one_mul])

def energyAction (t : ℝ) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (energyPhase_memLp μ h hh t f).toLp (fun x => energyPhase h t x * f x)

theorem energyAction_ae (t : ℝ) (f : Lp ℂ 2 μ) :
    energyAction μ h hh t f =ᵐ[μ] fun x => energyPhase h t x * f x :=
  MemLp.coeFn_toLp _

theorem energyAction_add (t : ℝ) (f g : Lp ℂ 2 μ) :
    energyAction μ h hh t (f+g) = energyAction μ h hh t f + energyAction μ h hh t g := by
  apply Lp.ext
  filter_upwards [energyAction_ae μ h hh t (f+g), energyAction_ae μ h hh t f,
    energyAction_ae μ h hh t g, Lp.coeFn_add f g,
    Lp.coeFn_add (energyAction μ h hh t f) (energyAction μ h hh t g)] with x hfg hf hg ha hb
  rw [hfg, hb]
  simp only [Pi.add_apply]
  rw [hf, hg, ha]
  simp only [Pi.add_apply, mul_add]

theorem energyAction_smul (t : ℝ) (c : ℂ) (f : Lp ℂ 2 μ) :
    energyAction μ h hh t (c • f) = c • energyAction μ h hh t f := by
  apply Lp.ext
  filter_upwards [energyAction_ae μ h hh t (c • f), energyAction_ae μ h hh t f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c (energyAction μ h hh t f)] with x hcf hf ha hb
  rw [hcf, hb]
  simp only [Pi.smul_apply]
  rw [hf, ha]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem energyAction_norm (t : ℝ) (f : Lp ℂ 2 μ) :
    ‖energyAction μ h hh t f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards [energyAction_ae μ h hh t f] with x hx
  rw [hx, norm_mul, energyPhase_norm, one_mul]

def energyIsometry (t : ℝ) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := energyAction μ h hh t
  map_add' := energyAction_add μ h hh t
  map_smul' := energyAction_smul μ h hh t
  norm_map' := energyAction_norm μ h hh t

theorem energyAction_group (s t : ℝ) (f : Lp ℂ 2 μ) :
    energyAction μ h hh (s+t) f =
      energyAction μ h hh s (energyAction μ h hh t f) := by
  apply Lp.ext
  filter_upwards [energyAction_ae μ h hh (s+t) f,
    energyAction_ae μ h hh s (energyAction μ h hh t f),
    energyAction_ae μ h hh t f] with x hst hs ht
  rw [hst, hs, ht, energyPhase_add, mul_assoc]

theorem energyAction_zero (f : Lp ℂ 2 μ) : energyAction μ h hh 0 f = f := by
  apply Lp.ext
  filter_upwards [energyAction_ae μ h hh 0 f] with x hx
  simpa [energyPhase] using hx

/-- Genuine unitary equivalence, with inverse given by the opposite time. -/
def energyUnitary (t : ℝ) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (energyIsometry μ h hh t) (by
    intro f
    refine ⟨energyAction μ h hh (-t) f, ?_⟩
    change energyAction μ h hh t (energyAction μ h hh (-t) f) = f
    rw [← energyAction_group, add_neg_cancel, energyAction_zero])

theorem l2_norm_sq_integral (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner f f)]
  apply integral_congr_ae
  filter_upwards with x
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

/-- Strong continuity holds for every measurable real energy, with no
boundedness hypothesis on h. The proof uses L² dominated convergence. -/
theorem energyAction_continuous (f : Lp ℂ 2 μ) :
    Continuous (fun t : ℝ => energyAction μ h hh t f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let F : ℝ → X → ℝ := fun t x =>
    ‖energyPhase h t x * f x - energyPhase h t₀ x * f x‖ ^ 2
  have hm (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (((energyPhase_measurable h hh t).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)).sub
      ((energyPhase_measurable h hh t₀).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f))).norm.pow 2
  have hi : Integrable (fun x => 4 * ‖f x‖ ^ 2) μ := by
    apply Integrable.const_mul
    exact (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f).norm).mp
      (Lp.memLp f).norm
  have hb (t : ℝ) (x : X) : ‖F t x‖ ≤ 4 * ‖f x‖ ^ 2 := by
    have he := norm_sub_le (energyPhase h t x * f x) (energyPhase h t₀ x * f x)
    simp only [norm_mul, energyPhase_norm, one_mul] at he
    dsimp [F]
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (energyPhase h t x * f x - energyPhase h t₀ x * f x),
      norm_nonneg (f x)]
  have ht (x : X) : Filter.Tendsto (fun t => F t x) (nhds t₀) (nhds 0) := by
    have hc : Continuous (fun t : ℝ => F t x) := by
      dsimp [F, energyPhase]
      fun_prop
    simpa [F] using hc.continuousAt.tendsto (x := t₀)
  have hd := tendsto_integral_filter_of_dominated_convergence
    (fun x => 4 * ‖f x‖ ^ 2) (Filter.Eventually.of_forall hm)
    (Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall (hb t)) hi
    (Filter.Eventually.of_forall ht)
  have hn (t : ℝ) :
      ‖energyAction μ h hh t f - energyAction μ h hh t₀ f‖ ^ 2 = ∫ x, F t x ∂μ := by
    rw [l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (energyAction μ h hh t f) (energyAction μ h hh t₀ f),
      energyAction_ae μ h hh t f, energyAction_ae μ h hh t₀ f] with x hs ht ht₀
    simp only [hs, Pi.sub_apply, ht, ht₀, F]
  have hd' : Filter.Tendsto
      (fun t => ‖energyAction μ h hh t f - energyAction μ h hh t₀ f‖ ^ 2)
      (nhds t₀) (nhds 0) := by
    simpa only [hn, integral_zero] using hd
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hd'
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs

end
end TongWorld
