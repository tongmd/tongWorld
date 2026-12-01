import TongWorld.Variational

/-! # Continuous-density Gibbs and maximum-entropy principles
These are Lebesgue/Bochner integral statements on arbitrary measure spaces.
The integrability and normalization hypotheses are explicit; no finite sample
space or discrete approximation is substituted for the density calculation. -/
namespace TongWorld
open MeasureTheory Filter

noncomputable def densityKL {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (q g : X → ℝ) : ℝ :=
  ∫ x, q x * (Real.log (q x) - Real.log (g x)) ∂μ

noncomputable def differentialEntropy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (q : X → ℝ) : ℝ := -∫ x, q x * Real.log (q x) ∂μ

private theorem density_gap_nonneg (q g : ℝ) (hq : 0 ≤ q) (hg : 0 < g) :
    0 ≤ q * (Real.log q - Real.log g) - q + g := by
  linarith [kl_term_lower_bound q g hq hg]

private theorem density_gap_eq_zero (q g : ℝ) (hq : 0 ≤ q) (hg : 0 < g) :
    q * (Real.log q - Real.log g) - q + g = 0 ↔ q = g := by
  constructor
  · intro hz
    by_contra hne
    linarith [kl_term_strict q g hq hg hne]
  · rintro rfl
    ring

/-- Continuous Gibbs inequality, including densities that vanish on sets of
positive reference measure. -/
theorem densityKL_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (q g : X → ℝ)
    (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hg : ∀ᵐ x ∂μ, 0 < g x)
    (hiq : Integrable q μ) (hig : Integrable g μ)
    (hi : Integrable (fun x => q x * (Real.log (q x) - Real.log (g x))) μ)
    (hnq : ∫ x, q x ∂μ = 1) (hng : ∫ x, g x ∂μ = 1) :
    0 ≤ densityKL μ q g := by
  have hp : 0 ≤ᵐ[μ] fun x => q x * (Real.log (q x) - Real.log (g x)) - q x + g x := by
    filter_upwards [hq, hg] with x hqx hgx
    exact density_gap_nonneg _ _ hqx hgx
  have h := integral_nonneg_of_ae hp
  have hs := integral_add (hi.sub hiq) hig
  simp only [Pi.sub_apply] at hs
  rw [hs, integral_sub hi hiq, hnq, hng] at h
  simpa [densityKL] using h

/-- Equality of continuous relative entropy is precisely equality of densities
almost everywhere, not pointwise equality on null sets. -/
theorem densityKL_eq_zero_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (q g : X → ℝ)
    (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hg : ∀ᵐ x ∂μ, 0 < g x)
    (hiq : Integrable q μ) (hig : Integrable g μ)
    (hi : Integrable (fun x => q x * (Real.log (q x) - Real.log (g x))) μ)
    (hnq : ∫ x, q x ∂μ = 1) (hng : ∫ x, g x ∂μ = 1) :
    densityKL μ q g = 0 ↔ q =ᵐ[μ] g := by
  let d := fun x => q x * (Real.log (q x) - Real.log (g x)) - q x + g x
  have hd : 0 ≤ᵐ[μ] d := by
    filter_upwards [hq, hg] with x hqx hgx
    exact density_gap_nonneg _ _ hqx hgx
  have hdi : Integrable d μ := (hi.sub hiq).add hig
  have he : ∫ x, d x ∂μ = densityKL μ q g := by
    dsimp [d, densityKL]
    have hs := integral_add (hi.sub hiq) hig
    simp only [Pi.sub_apply] at hs
    rw [hs, integral_sub hi hiq, hnq, hng]
    ring
  constructor
  · intro hz
    have hdz : d =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hd hdi).mp (he.trans hz)
    filter_upwards [hq, hg, hdz] with x hqx hgx hdx
    exact (density_gap_eq_zero _ _ hqx hgx).mp hdx
  · intro h
    unfold densityKL
    calc
      _ = ∫ _x : X, (0 : ℝ) ∂μ := integral_congr_ae (by
        filter_upwards [h] with x hx
        simp [hx])
      _ = 0 := integral_zero X ℝ

noncomputable def continuousGibbs {X : Type*} (E : X → ℝ) (Z : ℝ) (x : X) : ℝ :=
  Real.exp (-E x) / Z

/-- Exact continuous Gibbs entropy identity. The energy and density really are
integrated over the underlying measure space. -/
theorem continuous_gibbs_identity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (q E : X → ℝ) (Z : ℝ) (hZ : 0 < Z)
    (hiq : Integrable q μ) (hiE : Integrable (fun x => q x * E x) μ)
    (hiH : Integrable (fun x => q x * Real.log (q x)) μ)
    (hnq : ∫ x, q x ∂μ = 1) :
    densityKL μ q (continuousGibbs E Z) =
      -differentialEntropy μ q + (∫ x, q x * E x ∂μ) + Real.log Z := by
  have hf : (fun x => q x * (Real.log (q x) - Real.log (continuousGibbs E Z x))) =
      fun x => q x * Real.log (q x) + q x * E x + q x * Real.log Z := by
    funext x
    rw [continuousGibbs, Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
    ring
  unfold densityKL
  have hs := integral_add (hiH.add hiE) (hiq.mul_const (Real.log Z))
  simp only [Pi.add_apply] at hs
  rw [hf, hs, integral_add hiH hiE, integral_mul_const, hnq]
  simp [differentialEntropy]

/-- The normalized exponential density is the unique maximum-entropy density
under a fixed expected energy, up to almost-everywhere equality. This includes
the Gaussian quadratic-moment case on Euclidean Lebesgue space. -/
theorem continuous_gibbs_maximum_entropy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (q E : X → ℝ) (Z : ℝ) (hZ : 0 < Z)
    (hq : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hiq : Integrable q μ) (hig : Integrable (continuousGibbs E Z) μ)
    (hiEq : Integrable (fun x => q x * E x) μ)
    (hiEg : Integrable (fun x => continuousGibbs E Z x * E x) μ)
    (hiHq : Integrable (fun x => q x * Real.log (q x)) μ)
    (hiHg : Integrable (fun x => continuousGibbs E Z x *
      Real.log (continuousGibbs E Z x)) μ)
    (hnq : ∫ x, q x ∂μ = 1) (hng : ∫ x, continuousGibbs E Z x ∂μ = 1)
    (hE : (∫ x, q x * E x ∂μ) = ∫ x, continuousGibbs E Z x * E x ∂μ) :
    differentialEntropy μ q ≤ differentialEntropy μ (continuousGibbs E Z) ∧
      (differentialEntropy μ q = differentialEntropy μ (continuousGibbs E Z) ↔
        q =ᵐ[μ] continuousGibbs E Z) := by
  let g := continuousGibbs E Z
  have hg : ∀ᵐ x ∂μ, 0 < g x := Eventually.of_forall (fun x => div_pos (Real.exp_pos _) hZ)
  have hi : Integrable (fun x => q x * (Real.log (q x) - Real.log (g x))) μ := by
    have hf : (fun x => q x * (Real.log (q x) - Real.log (g x))) =
        fun x => q x * Real.log (q x) + q x * E x + q x * Real.log Z := by
      funext x
      dsimp [g, continuousGibbs]
      rw [Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
      ring
    rw [hf]
    exact (hiHq.add hiEq).add (hiq.mul_const _)
  have higKL : densityKL μ g g = 0 := by simp [densityKL]
  have hqId := continuous_gibbs_identity μ q E Z hZ hiq hiEq hiHq hnq
  have hgId := continuous_gibbs_identity μ g E Z hZ hig hiEg hiHg hng
  have hid : densityKL μ q g = differentialEntropy μ g - differentialEntropy μ q := by
    change densityKL μ q g = _ at hqId
    rw [hE] at hqId
    linarith
  have hnon := densityKL_nonneg μ q g hq hg hiq hig hi hnq hng
  have heq := densityKL_eq_zero_iff μ q g hq hg hiq hig hi hnq hng
  constructor
  · change differentialEntropy μ q ≤ differentialEntropy μ g
    linarith
  · change differentialEntropy μ q = differentialEntropy μ g ↔ q =ᵐ[μ] g
    rw [← heq, hid]
    constructor <;> intro h <;> linarith

end TongWorld
