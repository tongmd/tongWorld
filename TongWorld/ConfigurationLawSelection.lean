import TongWorld.FoundationalIdentifiability
import TongWorld.ContinuousEntropy
import TongWorld.MultiscaleVariationalRG
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Fourier compatibility and finite-resolution evidence -/

namespace TongWorld

-- These proofs reuse the pinned baseline's Bessel analysis without changing its API.
open private besselRatio_pos besselRatio_hasDeriv cramerRate_at_besselRatio
  besselRatio_surjective_Ico from TongWorld.ConfigurationSpaceCrystallization

open MeasureTheory Set Filter
open scoped BigOperators Topology

noncomputable section

def InLawSimplex {J : ℕ} (a : Fin J → ℝ) : Prop :=
  (∀ j, 0 ≤ a j) ∧ ∑ j, a j ≤ 1

def fourierKernel {J : ℕ} (a : Fin J → ℝ) (θ φ : ℝ) : ℝ :=
  (1 / 2) * (1 + ∑ j, a j * Real.cos ((↑(j.val + 1) : ℝ) * (θ - φ)))

def modeCos (j : ℕ) (ρ : ℝ → ℝ) : ℝ :=
  ∫ θ, Real.cos ((j : ℝ) * θ) * ρ θ ∂μ_circle

def modeSin (j : ℕ) (ρ : ℝ → ℝ) : ℝ :=
  ∫ θ, Real.sin ((j : ℝ) * θ) * ρ θ ∂μ_circle

def modeMagSq (j : ℕ) (ρ : ℝ → ℝ) : ℝ :=
  modeCos j ρ ^ 2 + modeSin j ρ ^ 2

def fourierOperator {J : ℕ} (a : Fin J → ℝ) (ρ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ φ, fourierKernel a θ φ * ρ φ ∂μ_circle

def compatFourier {J : ℕ} (a : Fin J → ℝ) (ρ : ℝ → ℝ) : ℝ :=
  ∫ θ, fourierOperator a ρ θ * ρ θ ∂μ_circle

def jointPhi {J : ℕ} (γ : ℝ) (a : Fin J → ℝ) (ρ : ℝ → ℝ) : ℝ :=
  γ * Real.log (1 + ∑ j, a j * modeMagSq (j.val + 1) ρ) - densityKL μ_circle ρ 1

theorem circle_cos_weight_integrable {ρ : ℝ → ℝ} (hρ : Integrable ρ μ_circle)
    (k ψ : ℝ) : Integrable (fun x => Real.cos (k * x - ψ) * ρ x) μ_circle :=
  hρ.bdd_mul' (c := 1) ((show Continuous (fun x : ℝ => Real.cos (k*x-ψ)) by fun_prop).aestronglyMeasurable) (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

theorem circle_sin_weight_integrable {ρ : ℝ → ℝ} (hρ : Integrable ρ μ_circle)
    (k ψ : ℝ) : Integrable (fun x => Real.sin (k * x - ψ) * ρ x) μ_circle :=
  hρ.bdd_mul' (c := 1) ((show Continuous (fun x : ℝ => Real.sin (k*x-ψ)) by fun_prop).aestronglyMeasurable) (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)

private theorem integral_cos_shift {ρ : ℝ → ℝ} (hρ : Integrable ρ μ_circle)
    (k : ℕ) (ψ : ℝ) :
    (∫ x, Real.cos ((k : ℝ) * x - ψ) * ρ x ∂μ_circle) =
      modeCos k ρ * Real.cos ψ + modeSin k ρ * Real.sin ψ := by
  simp_rw [Real.cos_sub, add_mul, mul_right_comm _ (Real.cos ψ), mul_right_comm _ (Real.sin ψ)]
  have hc := (circle_cos_weight_integrable hρ k 0).mul_const (Real.cos ψ)
  have hs := (circle_sin_weight_integrable hρ k 0).mul_const (Real.sin ψ)
  rw [integral_add (by simpa using hc) (by simpa using hs)]
  simp [modeCos, modeSin, integral_mul_const]

theorem fourierOperator_eq_modes {J : ℕ} (a : Fin J → ℝ) {ρ : ℝ → ℝ}
    (hρ : Integrable ρ μ_circle) (θ : ℝ) :
    fourierOperator a ρ θ = (1 / 2) * ((∫ φ, ρ φ ∂μ_circle) +
      ∑ j, a j * (modeCos (j.val + 1) ρ * Real.cos (↑(j.val + 1) * θ) +
        modeSin (j.val + 1) ρ * Real.sin (↑(j.val + 1) * θ))) := by
  have he (φ : ℝ) : fourierKernel a θ φ * ρ φ = (1 / 2) * (ρ φ +
      ∑ j, a j * (Real.cos ((↑(j.val + 1) : ℝ) * φ - ↑(j.val + 1) * θ) * ρ φ)) := by
    unfold fourierKernel
    rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc]
    congr 2
    rw [← Real.cos_neg ((↑(j.val+1) : ℝ)*φ - ↑(j.val+1)*θ)]
    ring
  have hi (j : Fin J) : Integrable (fun φ =>
      a j * (Real.cos ((↑(j.val + 1) : ℝ) * φ - ↑(j.val + 1) * θ) * ρ φ)) μ_circle :=
    (circle_cos_weight_integrable hρ _ _).const_mul _
  simp_rw [fourierOperator, he]
  rw [integral_const_mul, integral_add hρ (integrable_finset_sum _ (fun j _ => hi j)),
    integral_finset_sum _ (fun j _ => hi j)]
  simp_rw [integral_const_mul, integral_cos_shift hρ]

theorem circle_uniform_trig_modes {j : ℕ} (hj : 0 < j) :
    modeCos j 1 = 0 ∧ modeSin j 1 = 0 := by
  have hc : Function.Periodic Real.cos (2 * Real.pi) := Real.cos_periodic
  have hs : Function.Periodic Real.sin (2 * Real.pi) := Real.sin_periodic
  simp only [modeCos, modeSin, Pi.one_apply, mul_one]
  have hcos := harmonic_scaling_preserves_circle_integral hc
    (Real.continuous_cos.intervalIntegrable _ _) hj 0
  have hsin := harmonic_scaling_preserves_circle_integral hs
    (Real.continuous_sin.intervalIntegrable _ _) hj 0
  constructor
  · simpa [circle_integral_eq_interval, integral_cos, Real.sin_two_pi] using hcos
  · simpa [circle_integral_eq_interval, integral_sin, Real.cos_two_pi] using hsin

theorem fourierKernel_row_integral_half {J : ℕ} (a : Fin J → ℝ) (θ : ℝ) :
    (1 / (2 * Real.pi)) * (∫ φ in (0 : ℝ)..(2 * Real.pi), fourierKernel a θ φ) = 1 / 2 := by
  rw [← circle_integral_eq_interval]
  rw [← show fourierOperator a 1 θ = ∫ φ, fourierKernel a θ φ ∂μ_circle by
    simp [fourierOperator]]
  rw [fourierOperator_eq_modes a (ρ := (1 : ℝ → ℝ)) (integrable_const 1)]
  simp [fun j : Fin J => (circle_uniform_trig_modes (Nat.succ_pos j.val)).1,
    fun j : Fin J => (circle_uniform_trig_modes (Nat.succ_pos j.val)).2]

theorem fourier_compatibility_exact_identity {J : ℕ} (a : Fin J → ℝ) {ρ : ℝ → ℝ}
    (hρ : Integrable ρ μ_circle) (h₁ : ∫ x, ρ x ∂μ_circle = 1) :
    compatFourier a ρ = (1 / 2) * (1 + ∑ j, a j * modeMagSq (j.val + 1) ρ) := by
  let f (j : Fin J) (x : ℝ) :=
    a j * ((Real.cos (↑(j.val + 1) * x) * ρ x) * modeCos (j.val + 1) ρ +
      (Real.sin (↑(j.val + 1) * x) * ρ x) * modeSin (j.val + 1) ρ)
  have he (x : ℝ) : fourierOperator a ρ x * ρ x = (1 / 2) * (ρ x + ∑ j, f j x) := by
    rw [fourierOperator_eq_modes a hρ, h₁, mul_assoc, add_mul, one_mul, Finset.sum_mul]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    ring
  have hc (j : Fin J) : Integrable (fun x =>
      Real.cos (↑(j.val + 1) * x) * ρ x * modeCos (j.val + 1) ρ) μ_circle := by
    simpa using (circle_cos_weight_integrable hρ (↑(j.val + 1)) 0).mul_const (modeCos (j.val + 1) ρ)
  have hs (j : Fin J) : Integrable (fun x =>
      Real.sin (↑(j.val + 1) * x) * ρ x * modeSin (j.val + 1) ρ) μ_circle := by
    simpa using (circle_sin_weight_integrable hρ (↑(j.val + 1)) 0).mul_const (modeSin (j.val + 1) ρ)
  have hi (j : Fin J) : Integrable (f j) μ_circle := ((hc j).add (hs j)).const_mul _
  simp_rw [compatFourier, he]
  rw [integral_const_mul, integral_add hρ (integrable_finset_sum _ (fun j _ => hi j)), h₁,
    integral_finset_sum _ (fun j _ => hi j)]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  dsimp [f]
  rw [integral_const_mul, integral_add (hc j) (hs j), integral_mul_const, integral_mul_const]
  simp only [modeMagSq, pow_two, modeCos, modeSin]

theorem simplex_weighted_sum_le_max {J : ℕ} (a v : Fin J → ℝ) (ha : InLawSimplex a)
    (j₀ : Fin J) (hmax : ∀ j, v j ≤ v j₀) (hv : 0 ≤ v j₀) :
    (∑ j, a j * v j) ≤ v j₀ ∧
    (0 < v j₀ → ((∑ j, a j * v j) = v j₀ ↔
      (∑ j, a j) = 1 ∧ ∀ j, a j ≠ 0 → v j = v j₀)) := by
  let d := fun j => a j * (v j₀ - v j)
  have hdn (j : Fin J) : 0 ≤ d j := mul_nonneg (ha.1 j) (sub_nonneg.mpr (hmax j))
  have he : v j₀ - (∑ j, a j * v j) =
      (1 - ∑ j, a j) * v j₀ + ∑ j, d j := by
    simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hleft := mul_nonneg (sub_nonneg.mpr ha.2) hv
  have hright : 0 ≤ ∑ j, d j := Finset.sum_nonneg (fun i _ => hdn i)
  refine ⟨by linarith, fun hv' => ⟨fun h => ?_, fun ⟨hs, hsupp⟩ => ?_⟩⟩
  · have hl : (1 - ∑ j, a j) * v j₀ = 0 := by linarith
    have hd : ∑ j, d j = 0 := by linarith
    refine ⟨by linarith [(mul_eq_zero.mp hl).resolve_right hv'.ne'], fun j hj => ?_⟩
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hdn j)).mp hd j (Finset.mem_univ j)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hj)).symm
  · have hz : (∑ j, d j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : a j = 0
      · simp [d, hj]
      · simp [d, hsupp j hj]
    rw [hs, hz] at he
    linarith

theorem conditional_normalization_eliminates_law_selection {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (C : X → ℝ) (N : ℕ)
    (hZ : (∫ x, C x ^ N ∂μ) ≠ 0) :
    (∫ x, C x ^ N / (∫ y, C y ^ N ∂μ) ∂μ) = 1 := by
  rw [integral_div, div_self hZ]

theorem conditionally_normalized_continuous_law_posterior_eq_prior
    {X L : Type*} [MeasurableSpace X] [MeasurableSpace L]
    (μ : Measure X) (η : Measure L) (C : L → X → ℝ) (N : ℕ) (ν : L → ℝ)
    (hν : ∀ l, 0 ≤ ν l) (hi : Integrable ν η) (h₁ : ∫ l, ν l ∂η = 1)
    (hZ : ∀ l, (∫ x, C l x ^ N ∂μ) ≠ 0) :
    let e := fun l => ∫ x, C l x ^ N / (∫ y, C l y ^ N ∂μ) ∂μ
    let q := fun l => ν l * e l / (∫ k, ν k * e k ∂η)
    (∫ l, q l ∂η) = 1 ∧ q = ν := by
  let e := fun l => ∫ x, C l x ^ N / (∫ y, C l y ^ N ∂μ) ∂μ
  have he (l : L) : e l = 1 :=
    conditional_normalization_eliminates_law_selection μ (C l) N (hZ l)
  have hm : (∫ l, ν l * e l ∂η) = 1 := by simp [he, h₁]
  have h := continuous_observer_probability_update η ν e (fun _ => 0) hν
    (fun l => by rw [he]; norm_num) hi h₁ (by simpa only [he, mul_one] using hi)
    (by simp) (by simp) (by rw [hm]; norm_num)
  refine ⟨h.2.2.1, ?_⟩
  change (fun l => ν l * e l / (∫ k, ν k * e k ∂η)) = ν
  simp [he, hm, h₁]

private theorem harmonicGibbs_identity {j : ℕ} (hj : 0 < j) (h ψ : ℝ)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ μ_circle)
    (hH : Integrable (fun x => ρ x * Real.log (ρ x)) μ_circle)
    (h₁ : ∫ x, ρ x ∂μ_circle = 1) :
    densityKL μ_circle ρ (harmonicDensity j h ψ) =
      densityKL μ_circle ρ 1 -
        (h * (modeCos j ρ * Real.cos ψ + modeSin j ρ * Real.sin ψ) - Real.log (besselI0 h)) ∧
      Integrable (fun x => ρ x * (Real.log (ρ x) - Real.log (harmonicDensity j h ψ x))) μ_circle := by
  let E : ℝ → ℝ := fun x => -(h * Real.cos ((j : ℝ) * x - ψ))
  have hz : 0 < besselI0 h := by linarith [besselI0_ge_one h]
  have he : harmonicDensity j h ψ = continuousGibbs E (besselI0 h) := by
    ext x
    simp [harmonicDensity, continuousGibbs, E]
  have hi : Integrable (fun x => ρ x * E x) μ_circle := by
    convert (circle_cos_weight_integrable hρ j ψ).const_mul (-h) using 1
    ext x
    dsimp [E]
    ring
  constructor
  · rw [he, continuous_gibbs_identity μ_circle ρ E _ hz hρ hi hH h₁]
    have hf : (fun x => ρ x * E x) = fun x => -h * (Real.cos ((j : ℝ) * x - ψ) * ρ x) := by
      ext x
      dsimp [E]
      ring
    rw [hf, integral_const_mul, integral_cos_shift hρ]
    simp [densityKL, differentialEntropy]
    ring
  · have hf : (fun x => ρ x * (Real.log (ρ x) - Real.log (harmonicDensity j h ψ x))) =
        fun x => ρ x * Real.log (ρ x) + ρ x * E x + ρ x * Real.log (besselI0 h) := by
      ext x
      rw [he, continuousGibbs, Real.log_div (Real.exp_ne_zero _) hz.ne', Real.log_exp]
      ring
    rw [hf]
    exact (hH.add hi).add (hρ.mul_const _)

private theorem harmonicGibbs_integrable (j : ℕ) (h ψ : ℝ) :
    Integrable (harmonicDensity j h ψ) μ_circle := by
  apply (integrable_const (Real.exp |h|) (μ := μ_circle)).mono'
  · exact (show Continuous (harmonicDensity j h ψ) by unfold harmonicDensity; fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (harmonicDensity_pos j h ψ x)]
      exact harmonicDensity_le j h ψ x

theorem circle_harmonic_kl_lower_bound {j : ℕ} (hj : 0 < j) (h ψ : ℝ)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ μ_circle)
    (hH : Integrable (fun x => ρ x * Real.log (ρ x)) μ_circle)
    (hn : ∀ᵐ x ∂μ_circle, 0 ≤ ρ x) (h₁ : ∫ x, ρ x ∂μ_circle = 1) :
    h * (modeCos j ρ * Real.cos ψ + modeSin j ρ * Real.sin ψ) - Real.log (besselI0 h) ≤
      densityKL μ_circle ρ 1 ∧
    (densityKL μ_circle ρ 1 =
        h * (modeCos j ρ * Real.cos ψ + modeSin j ρ * Real.sin ψ) - Real.log (besselI0 h) ↔
      ρ =ᵐ[μ_circle] harmonicDensity j h ψ) := by
  have ⟨he, hi⟩ := harmonicGibbs_identity hj h ψ hρ hH h₁
  have hp : ∀ᵐ x ∂μ_circle, 0 < harmonicDensity j h ψ x :=
    Eventually.of_forall (harmonicDensity_pos j h ψ)
  have hg := harmonicGibbs_integrable j h ψ
  have hng := harmonicDensity_integral hj h ψ
  refine ⟨sub_nonneg.mp (he ▸ densityKL_nonneg _ _ _ hn hp hρ hg hi h₁ hng), ?_⟩
  rw [← densityKL_eq_zero_iff _ _ _ hn hp hρ hg hi h₁ hng, he, sub_eq_zero]

private theorem mode_aligned (j : ℕ) (ρ : ℝ → ℝ) :
    ∃ ψ, modeCos j ρ * Real.cos ψ + modeSin j ρ * Real.sin ψ =
      Real.sqrt (modeMagSq j ρ) := by
  let z : ℂ := ⟨modeCos j ρ, modeSin j ρ⟩
  have hz : ‖z‖ = Real.sqrt (modeMagSq j ρ) := by
    rw [Complex.norm_def]
    congr 1
    simp [z, Complex.normSq, modeMagSq, pow_two]
  refine ⟨z.arg, ?_⟩
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  change ‖z‖ * _ = modeCos j ρ at hc
  change ‖z‖ * _ = modeSin j ρ at hs
  calc
    _ = ‖z‖ * (Real.cos z.arg ^ 2 + Real.sin z.arg ^ 2) := by rw [← hc, ← hs]; ring
    _ = _ := by rw [add_comm, Real.sin_sq_add_cos_sq, mul_one, hz]

theorem circle_harmonic_cramer_lower_bound {j : ℕ} (hj : 0 < j)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ μ_circle)
    (hH : Integrable (fun x => ρ x * Real.log (ρ x)) μ_circle)
    (hn : ∀ᵐ x ∂μ_circle, 0 ≤ ρ x) (h₁ : ∫ x, ρ x ∂μ_circle = 1) :
    cramerRate (Real.sqrt (modeMagSq j ρ)) ≤ densityKL μ_circle ρ 1 := by
  obtain ⟨ψ, hψ⟩ := mode_aligned j ρ
  refine csSup_le ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_
  rintro v ⟨h, _, rfl⟩
  rw [← hψ]
  exact (circle_harmonic_kl_lower_bound hj h ψ hρ hH hn h₁).1

private theorem integral_cos_integer {k : ℤ} (hk : k ≠ 0) (ψ : ℝ) :
    ∫ x, Real.cos ((k : ℝ) * x - ψ) ∂μ_circle = 0 := by
  have hn : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hp (x : ℝ) : Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
    simpa [zsmul_eq_mul] using (Real.sin_periodic.zsmul k) x
  rw [circle_integral_eq_interval, intervalIntegral.integral_comp_mul_sub _ hn]
  simp only [mul_zero, zero_sub, integral_cos]
  rw [show (k : ℝ) * (2 * Real.pi) - ψ = -ψ + (k : ℝ) * (2 * Real.pi) by ring,
    hp, sub_self, smul_zero, mul_zero]

private theorem integral_sin_integer {k : ℤ} (hk : k ≠ 0) (ψ : ℝ) :
    ∫ x, Real.sin ((k : ℝ) * x - ψ) ∂μ_circle = 0 := by
  have hn : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hp (x : ℝ) : Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
    simpa [zsmul_eq_mul] using (Real.cos_periodic.zsmul k) x
  rw [circle_integral_eq_interval, intervalIntegral.integral_comp_mul_sub _ hn]
  simp only [mul_zero, zero_sub, integral_sin]
  rw [show (k : ℝ) * (2 * Real.pi) - ψ = -ψ + (k : ℝ) * (2 * Real.pi) by ring,
    hp, sub_self, smul_zero, mul_zero]

theorem circle_trigonometric_orthogonality {k l : ℕ} (hne : k ≠ l) (α β : ℝ) :
    (∫ x, Real.cos ((k : ℝ) * x - α) * Real.cos ((l : ℝ) * x - β) ∂μ_circle) = 0 ∧
    (∫ x, Real.sin ((k : ℝ) * x - α) * Real.sin ((l : ℝ) * x - β) ∂μ_circle) = 0 ∧
    (∫ x, Real.sin ((k : ℝ) * x - α) * Real.cos ((l : ℝ) * x - β) ∂μ_circle) = 0 := by
  have hp : (k : ℤ) + l ≠ 0 := by omega
  have hm : (k : ℤ) - l ≠ 0 := by omega
  let cp := fun x => Real.cos ((((k : ℤ) + l : ℤ) : ℝ) * x - (α + β))
  let cm := fun x => Real.cos ((((k : ℤ) - l : ℤ) : ℝ) * x - (α - β))
  let sp := fun x => Real.sin ((((k : ℤ) + l : ℤ) : ℝ) * x - (α + β))
  let sm := fun x => Real.sin ((((k : ℤ) - l : ℤ) : ℝ) * x - (α - β))
  have hcp : Integrable cp μ_circle := by
    simpa [cp] using circle_cos_weight_integrable (integrable_const 1) (↑((k : ℤ) + l)) (α + β)
  have hcm : Integrable cm μ_circle := by
    simpa [cm] using circle_cos_weight_integrable (integrable_const 1) (↑((k : ℤ) - l)) (α - β)
  have hsp : Integrable sp μ_circle := by
    simpa [sp] using circle_sin_weight_integrable (integrable_const 1) (↑((k : ℤ) + l)) (α + β)
  have hsm : Integrable sm μ_circle := by
    simpa [sm] using circle_sin_weight_integrable (integrable_const 1) (↑((k : ℤ) - l)) (α - β)
  have he (x : ℝ) :
      (Real.cos ((k : ℝ) * x - α) * Real.cos ((l : ℝ) * x - β) =
        (cp x + cm x) / 2) ∧
      (Real.sin ((k : ℝ) * x - α) * Real.sin ((l : ℝ) * x - β) =
        (cm x - cp x) / 2) ∧
      (Real.sin ((k : ℝ) * x - α) * Real.cos ((l : ℝ) * x - β) =
        (sp x + sm x) / 2) := by
    dsimp [cp, cm, sp, sm]
    push_cast
    rw [show ((k : ℝ) + l) * x - (α + β) = ((k : ℝ) * x - α) + ((l : ℝ) * x - β) by ring,
      show ((k : ℝ) - l) * x - (α - β) = ((k : ℝ) * x - α) - ((l : ℝ) * x - β) by ring]
    simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    exact ⟨by ring, by ring, by ring⟩
  constructor
  · simp_rw [fun x => (he x).1]
    rw [integral_div, integral_add hcp hcm]
    simp only [cp, cm, integral_cos_integer hp, integral_cos_integer hm, add_zero, sub_zero, zero_div]
  · constructor
    · simp_rw [fun x => (he x).2.1]
      rw [integral_div, integral_sub hcm hcp]
      simp only [cp, cm, integral_cos_integer hp, integral_cos_integer hm, add_zero, sub_zero, zero_div]
    · simp_rw [fun x => (he x).2.2]
      rw [integral_div, integral_add hsp hsm]
      simp only [sp, sm, integral_sin_integer hp, integral_sin_integer hm, add_zero, zero_div]

theorem harmonicDensity_periodic {j : ℕ} (hj : 0 < j) (h ψ : ℝ) :
    Function.Periodic (harmonicDensity j h ψ) (2 * Real.pi / j) := by
  intro x
  have hj' : (j : ℝ) ≠ 0 := by positivity
  unfold harmonicDensity
  rw [show (j : ℝ) * (x + 2 * Real.pi / j) - ψ =
    ((j : ℝ) * x - ψ) + 2 * Real.pi by field_simp; ring, Real.cos_add_two_pi]

theorem distinct_harmonics_cannot_co_maximize {j k : ℕ} (hj : 0 < j) (hk : 0 < k)
    (hne : j ≠ k) {h : ℝ} (hh : 0 < h) (g ψ φ : ℝ) :
    ¬ harmonicDensity j h ψ =ᵐ[μ_circle] harmonicDensity k g φ := by
  intro he
  have hlog : (fun x => h * Real.cos ((j : ℝ) * x - ψ) - Real.log (besselI0 h)) =ᵐ[μ_circle]
      (fun x => g * Real.cos ((k : ℝ) * x - φ) - Real.log (besselI0 g)) := by
    filter_upwards [he] with x hx
    have hh' : 0 < besselI0 h := by linarith [besselI0_ge_one h]
    have hg' : 0 < besselI0 g := by linarith [besselI0_ge_one g]
    simpa [harmonicDensity, Real.log_div (Real.exp_ne_zero _) hh'.ne',
      Real.log_div (Real.exp_ne_zero _) hg'.ne'] using congrArg Real.log hx
  let f := fun x => Real.cos ((j : ℝ) * x - ψ)
  let f' := fun x => Real.cos ((k : ℝ) * x - φ)
  have hm : (∫ x, f x ∂μ_circle) = 0 := by
    simpa [f] using integral_cos_integer (show (j : ℤ) ≠ 0 by omega) ψ
  have hprod := (circle_trigonometric_orthogonality hne ψ φ).1
  have hsq : (∫ x, f x ^ 2 ∂μ_circle) = 1 / 2 := by
    rw [show (fun x => f x ^ 2) = fun x => (1 + Real.cos
      ((↑(2 * (j : ℤ)) : ℝ) * x - 2 * ψ)) / 2 by
        ext x
        dsimp [f]
        push_cast
        rw [show (2 * (j : ℝ)) * x - 2 * ψ = 2 * ((j : ℝ) * x - ψ) by ring,
          Real.cos_two_mul]
        ring]
    rw [integral_div, integral_add (integrable_const _)]
    · rw [integral_cos_integer (show (2 * (j : ℤ)) ≠ 0 by omega)]
      simp
    · simpa using circle_cos_weight_integrable (integrable_const 1) (↑(2 * (j : ℤ))) (2 * ψ)
  have hf : Integrable f μ_circle := by
    simpa [f] using circle_cos_weight_integrable (integrable_const 1) j ψ
  have hsq_i : Integrable (fun x => f x ^ 2) μ_circle := by
    simpa [f, pow_two] using circle_cos_weight_integrable hf j ψ
  have hp_i : Integrable (fun x => f x * f' x) μ_circle := by
    simpa [f', mul_comm] using circle_cos_weight_integrable hf k φ
  have he' : (∫ x, h * f x ^ 2 - Real.log (besselI0 h) * f x ∂μ_circle) =
      ∫ x, g * (f x * f' x) - Real.log (besselI0 g) * f x ∂μ_circle := by
    apply integral_congr_ae
    filter_upwards [hlog] with x hx
    dsimp [f, f']
    linear_combination Real.cos ((j : ℝ) * x - ψ) * hx
  rw [integral_sub (hsq_i.const_mul _) (hf.const_mul _),
    integral_sub (hp_i.const_mul _) (hf.const_mul _)] at he'
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hsq, hm, show (∫ x, f x * f' x ∂μ_circle) = 0 from hprod] at he'
  linarith

private theorem mode_lt_one {j : ℕ} (hj : 0 < j) {ρ : ℝ → ℝ}
    (hρ : Integrable ρ μ_circle) (hn : ∀ᵐ x ∂μ_circle, 0 ≤ ρ x)
    (h₁ : ∫ x, ρ x ∂μ_circle = 1) :
    Real.sqrt (modeMagSq j ρ) < 1 := by
  obtain ⟨ψ, hψ⟩ := mode_aligned j ρ
  have hj' : (j : ℝ) ≠ 0 := by positivity
  have hc : {x : ℝ | Real.cos ((j : ℝ) * x - ψ) = 1}.Countable := by
    apply (Set.countable_range (fun k : ℤ => ((k : ℝ) * (2 * Real.pi) + ψ) / j)).mono
    intro x hx
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hx
    exact ⟨k, (div_eq_iff hj').mpr (by linarith)⟩
  have ha : ∀ᵐ x ∂μ_circle, Real.cos ((j : ℝ) * x - ψ) < 1 := by
    have hz : μ_circle {x : ℝ | Real.cos ((j : ℝ) * x - ψ) = 1} = 0 := by
      rw [μ_circle, Measure.smul_apply, hc.measure_zero, smul_zero]
    exact (ae_iff.mpr (by simpa only [not_ne_iff] using hz)).mono (fun x hx => lt_of_le_of_ne (Real.cos_le_one _) hx)
  let f := fun x => ρ x - Real.cos ((j : ℝ) * x - ψ) * ρ x
  have hi : Integrable f μ_circle := hρ.sub (circle_cos_weight_integrable hρ j ψ)
  have hnon : ∀ᵐ x ∂μ_circle, 0 ≤ f x := by
    filter_upwards [hn] with x hx
    exact sub_nonneg.mpr (mul_le_of_le_one_left hx (Real.cos_le_one _))
  have hp : 0 < ∫ x, f x ∂μ_circle := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae hnon)
    intro hz
    have he := (integral_eq_zero_iff_of_nonneg_ae hnon hi).mp hz.symm
    have he' : ρ =ᵐ[μ_circle] 0 := by
      filter_upwards [he, ha] with x hxf hxc
      change ρ x - Real.cos ((j : ℝ) * x - ψ) * ρ x = 0 at hxf
      exact (mul_eq_zero.mp (show (1 - Real.cos ((j : ℝ) * x - ψ)) * ρ x = 0 by
        linear_combination hxf)).resolve_left (sub_pos.mpr hxc).ne'
    rw [integral_congr_ae he'] at h₁
    simpa using h₁
  dsimp [f] at hp
  rw [integral_sub hρ (circle_cos_weight_integrable hρ j ψ), h₁, integral_cos_shift hρ, hψ] at hp
  linarith

theorem circle_harmonic_cramer_equality {j : ℕ} (hj : 0 < j)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ μ_circle)
    (hH : Integrable (fun x => ρ x * Real.log (ρ x)) μ_circle)
    (hn : ∀ᵐ x ∂μ_circle, 0 ≤ ρ x) (h₁ : ∫ x, ρ x ∂μ_circle = 1) :
    densityKL μ_circle ρ 1 = cramerRate (Real.sqrt (modeMagSq j ρ)) ↔
      ∃ h ≥ 0, ∃ ψ, besselRatio h = Real.sqrt (modeMagSq j ρ) ∧
        ρ =ᵐ[μ_circle] harmonicDensity j h ψ := by
  let m := Real.sqrt (modeMagSq j ρ)
  obtain ⟨ψ, hψ⟩ := mode_aligned j ρ
  obtain ⟨h, hh, hr⟩ := besselRatio_surjective_Ico
    (show m ∈ Ico 0 1 from ⟨Real.sqrt_nonneg _, mode_lt_one hj hρ hn h₁⟩)
  have he := (circle_harmonic_kl_lower_bound hj h ψ hρ hH hn h₁).2
  change _ = m at hψ
  rw [hψ, ← hr, ← cramerRate_at_besselRatio hh] at he
  rw [hr] at he
  refine ⟨fun heq => ⟨h, hh, ψ, hr, he.mp heq⟩, ?_⟩
  rintro ⟨g, hg, φ, hgr, hgρ⟩
  have hE : modeCos j ρ * Real.cos φ + modeSin j ρ * Real.sin φ = besselRatio g := by
    rw [← integral_cos_shift hρ]
    refine (integral_congr_ae ?_).trans (harmonicDensity_centered_moments hj g φ).1
    filter_upwards [hgρ] with x hx
    rw [hx]
  have hh' := (circle_harmonic_kl_lower_bound hj g φ hρ hH hn h₁).2.mpr hgρ
  rwa [hE, ← cramerRate_at_besselRatio hg, hgr] at hh'

private theorem pure_mode_magnitude {j : ℕ} (hj : 0 < j) (h ψ : ℝ) :
    modeMagSq j (harmonicDensity j h ψ) = besselRatio h ^ 2 := by
  let ρ := harmonicDensity j h ψ
  have hi := harmonicGibbs_integrable j h ψ
  have hm := harmonicDensity_centered_moments hj h ψ
  have hc : modeCos j ρ * Real.cos ψ + modeSin j ρ * Real.sin ψ = besselRatio h :=
    (integral_cos_shift hi j ψ).symm.trans hm.1
  have hs : modeSin j ρ * Real.cos ψ - modeCos j ρ * Real.sin ψ = 0 := by
    have he := hm.2
    simp_rw [Real.sin_sub, sub_mul, mul_right_comm _ (Real.cos ψ), mul_right_comm _ (Real.sin ψ)] at he
    rw [integral_sub (by simpa using (circle_sin_weight_integrable hi j 0).mul_const (Real.cos ψ))
      (by simpa using (circle_cos_weight_integrable hi j 0).mul_const (Real.sin ψ)),
      integral_mul_const, integral_mul_const] at he
    exact he
  calc
    modeMagSq j ρ =
        (modeCos j ρ * Real.cos ψ + modeSin j ρ * Real.sin ψ)^2 +
        (modeSin j ρ * Real.cos ψ - modeCos j ρ * Real.sin ψ)^2 := by
          unfold modeMagSq
          linear_combination -(modeCos j ρ ^ 2 + modeSin j ρ ^ 2) * Real.sin_sq_add_cos_sq ψ
    _ = _ := by rw [hc, hs]; ring

theorem fourier_joint_law_selection_theorem {J : ℕ} (hJ : 0 < J)
    (γ : ℝ) {a : Fin J → ℝ} (ha : InLawSimplex a)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ μ_circle)
    (hH : Integrable (fun x => ρ x * Real.log (ρ x)) μ_circle)
    (hn : ∀ᵐ x ∂μ_circle, 0 ≤ ρ x) (h₁ : ∫ x, ρ x ∂μ_circle = 1) :
    (γ ≤ 1 → jointPhi γ a 1 = 0 ∧ jointPhi γ a ρ ≤ 0 ∧
      (jointPhi γ a ρ = 0 ↔ ρ =ᵐ[μ_circle] 1)) ∧
    (1 < γ → jointPhi γ a ρ ≤ circlePhi γ (criticalOrderParameter γ) ∧
      (jointPhi γ a ρ = circlePhi γ (criticalOrderParameter γ) ↔
        ∃ j : Fin J, a = Pi.single j 1 ∧
          ∃ ψ, ρ =ᵐ[μ_circle] harmonicDensity (j.val + 1) (criticalField γ) ψ)) := by
  classical
  let v (j : Fin J) := modeMagSq (j.val + 1) ρ
  let S := ∑ j, a j * v j
  let D := densityKL μ_circle ρ 1
  have hv₀ (j : Fin J) : 0 ≤ v j := by unfold v modeMagSq; positivity
  obtain ⟨j₀, _, hmax⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  have hs₀ : 0 ≤ S := Finset.sum_nonneg (fun j _ => mul_nonneg (ha.1 j) (hv₀ j))
  have hw := simplex_weighted_sum_le_max a v ha j₀
    (fun j => hmax j (Finset.mem_univ j)) (hv₀ j₀)
  let m := Real.sqrt (v j₀)
  have hm : m ∈ Ico 0 1 := ⟨Real.sqrt_nonneg _, mode_lt_one (Nat.succ_pos _) hρ hn h₁⟩
  have hm₂ : m^2 = v j₀ := Real.sq_sqrt (hv₀ j₀)
  have hrate : cramerRate m ≤ D := circle_harmonic_cramer_lower_bound (Nat.succ_pos _) hρ hH hn h₁
  have hlog : Real.log (1 + S) ≤ Real.log (1 + m^2) := by
    rw [hm₂]
    exact Real.log_le_log (by positivity) (add_le_add_left hw.1 _)
  have hlog₀ : 0 ≤ Real.log (1 + S) := Real.log_nonneg (by linarith)
  have hDi : Integrable (fun x => ρ x * (Real.log (ρ x) - Real.log (1 : ℝ))) μ_circle := by
    simpa using hH
  have hD₀ : 0 ≤ D := densityKL_nonneg _ _ _ hn (by simp) hρ (integrable_const _) hDi h₁ (by simp)
  have hDe : D = 0 ↔ ρ =ᵐ[μ_circle] 1 :=
    densityKL_eq_zero_iff _ _ _ hn (by simp) hρ (integrable_const _) hDi h₁ (by simp)
  have hu : jointPhi γ a 1 = 0 := by
    have hu' (j : Fin J) : modeMagSq (j.val + 1) 1 = 0 := by
      simp [modeMagSq, (circle_uniform_trig_modes (Nat.succ_pos j.val)).1, (circle_uniform_trig_modes (Nat.succ_pos j.val)).2]
    simp [jointPhi, hu', densityKL]
  have hcongr {f g : ℝ → ℝ} (he : f =ᵐ[μ_circle] g) :
      jointPhi γ a f = jointPhi γ a g := by
    have hc k : modeCos k f = modeCos k g := integral_congr_ae (by
      filter_upwards [he] with x hx; rw [hx])
    have hs k : modeSin k f = modeSin k g := integral_congr_ae (by
      filter_upwards [he] with x hx; rw [hx])
    have hd : densityKL μ_circle f 1 = densityKL μ_circle g 1 := integral_congr_ae (by
      filter_upwards [he] with x hx; rw [hx])
    simp [jointPhi, modeMagSq, hc, hs, hd]
  have hcmp (hγ : 0 ≤ γ) : jointPhi γ a ρ ≤ circlePhi γ m :=
    sub_le_sub (mul_le_mul_of_nonneg_left hlog hγ) hrate
  constructor
  · intro hγ
    refine ⟨hu, ?_, ⟨fun he => ?_, fun hh => (hcongr hh).trans hu⟩⟩
    · by_cases hγ₀ : 0 ≤ γ
      · by_cases hm₀ : m = 0
        · simpa [hm₀, circlePhi, cramerRate_zero] using hcmp hγ₀
        · exact (hcmp hγ₀).trans (by simpa [circlePhi, cramerRate_zero] using
            (configuration_space_global_phase_transition γ).1 hγ m hm hm₀ |>.le)
      · change γ * Real.log (1+S) - D ≤ 0
        linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hγ₀) hlog₀]
    · by_cases hγ₀ : 0 ≤ γ
      · have hm₀ : m = 0 := by
          by_contra hne
          have hlt := (configuration_space_global_phase_transition γ).1 hγ m hm hne
          rw [he] at hcmp
          simpa [circlePhi, cramerRate_zero] using (hcmp hγ₀).trans_lt hlt
        have hS : S = 0 := by rw [← hm₂, hm₀, zero_pow (by decide)] at hw; exact le_antisymm hw.1 hs₀
        change γ * Real.log (1+S) - D = 0 at he
        exact hDe.mp (by simpa [hS] using he)
      · change γ * Real.log (1+S) - D = 0 at he
        exact hDe.mp (by linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hγ₀) hlog₀])
  · intro hγ
    have hg : 0 < γ := by linarith
    have hopt := ((configuration_space_global_phase_transition γ).2 hγ).exists.choose_spec
    have hHdef : criticalField γ = ((configuration_space_global_phase_transition γ).2 hγ).exists.choose := by
      unfold criticalField
      rw [dif_pos hγ]
    rw [← hHdef] at hopt
    let H := criticalField γ
    let M := criticalOrderParameter γ
    have hopt' : ∀ u ∈ Ico (0 : ℝ) 1, u ≠ M → circlePhi γ u < circlePhi γ M := hopt.2.2.2.2
    have hM : M ∈ Ioo (0 : ℝ) 1 := hopt.2.2.1
    have hle : circlePhi γ m ≤ circlePhi γ M := by
      by_cases h : m = M
      · rw [h]
      · exact (hopt' m hm h).le
    refine ⟨(hcmp hg.le).trans hle, ⟨fun he => ?_, ?_⟩⟩
    · have hmM : m = M := by
        by_contra hne
        exact (not_lt_of_ge (he ▸ hcmp hg.le)) (hopt' m hm hne)
      change γ * Real.log (1+S) - D = circlePhi γ M at he
      have hKL : D = cramerRate m := by
        rw [← hmM, circlePhi] at he
        linarith [mul_le_mul_of_nonneg_left hlog hg.le]
      have hS : S = v j₀ := by
        have hL : Real.log (1 + S) = Real.log (1 + m^2) := by
          rw [← hmM, circlePhi, hKL] at he
          exact mul_left_cancel₀ hg.ne' (by linarith only [he])
        rw [← hm₂]
        exact add_left_cancel (Real.strictMonoOn_log.injOn
          (mem_Ioi.mpr (show (0:ℝ) < 1+S by positivity))
          (mem_Ioi.mpr (show (0:ℝ) < 1+m^2 by positivity)) hL)
      have hvp : 0 < v j₀ := by rw [← hm₂, hmM]; exact pow_pos hM.1 _
      have hsupp := (hw.2 hvp).mp hS
      have hfield (j : Fin J) (hj : v j = v j₀) :
          ∃ ψ, ρ =ᵐ[μ_circle] harmonicDensity (j.val+1) H ψ := by
        have hroot : Real.sqrt (modeMagSq (j.val + 1) ρ) = M := by
          change Real.sqrt (v j) = _
          rw [hj]
          exact hmM
        have hEq : densityKL μ_circle ρ 1 = cramerRate (Real.sqrt (modeMagSq (j.val+1) ρ)) := by
          rw [hroot, ← hmM]
          exact hKL
        obtain ⟨h, hh, ψ, hr, hψ⟩ := (circle_harmonic_cramer_equality (Nat.succ_pos _) hρ hH hn h₁).mp hEq
        rw [hroot] at hr
        have heq : h = H := besselRatio_strictMono_range.2.2.injOn hh hopt.1.le hr
        exact ⟨ψ, heq ▸ hψ⟩
      obtain ⟨ψ, hψ⟩ := hfield j₀ rfl
      have hnz (j : Fin J) (hj : j ≠ j₀) : a j = 0 := by
        by_cases hj' : a j = 0
        · exact hj'
        exfalso
        obtain ⟨φ, hφ⟩ := hfield j (hsupp.2 j hj')
        have hne : j₀.val + 1 ≠ j.val + 1 := by
          intro he
          exact hj (Fin.ext (by omega))
        exact distinct_harmonics_cannot_co_maximize (Nat.succ_pos _) (Nat.succ_pos _) hne
          hopt.1 H ψ φ (hψ.symm.trans hφ)
      have hsingle : a j₀ = 1 := by
        rw [← Finset.sum_eq_single j₀ (fun j _ hj => hnz j hj) (fun hn => (hn (Finset.mem_univ j₀)).elim)]
        exact hsupp.1
      refine ⟨j₀, ?_, ψ, hψ⟩
      funext j
      by_cases hj : j = j₀
      · subst j
        simpa only [Pi.single_eq_same] using hsingle
      · rw [Pi.single_eq_of_ne hj, hnz j hj]
    · rintro ⟨j, rfl, ψ, he⟩
      rw [hcongr he]
      have hmoment : modeMagSq (j.val+1) (harmonicDensity (j.val+1) H ψ) = besselRatio H ^ 2 :=
        pure_mode_magnitude (Nat.succ_pos j.val) H ψ
      have hc : densityKL μ_circle (harmonicDensity (j.val+1) H ψ) 1 = cramerRate M := by
        have hD : densityKL μ_circle ρ 1 =
            H * (modeCos (j.val+1) ρ * Real.cos ψ + modeSin (j.val+1) ρ * Real.sin ψ) -
              Real.log (besselI0 H) :=
          (circle_harmonic_kl_lower_bound (Nat.succ_pos j.val) H ψ hρ hH hn h₁).2.mpr he
        have he' : modeCos (j.val+1) ρ * Real.cos ψ + modeSin (j.val+1) ρ * Real.sin ψ = M := by
          rw [← integral_cos_shift hρ]
          refine (integral_congr_ae ?_).trans (harmonicDensity_centered_moments (Nat.succ_pos j.val) H ψ).1
          filter_upwards [he] with x hx
          rw [hx]
        rw [he'] at hD
        change _ = cramerRate (besselRatio H)
        have hC : cramerRate (besselRatio H) = densityKL μ_circle ρ 1 :=
          (cramerRate_at_besselRatio hopt.1.le).trans hD.symm
        rw [hC]
        exact integral_congr_ae (by filter_upwards [he] with x hx; rw [hx])
      change jointPhi γ (Pi.single j 1) (harmonicDensity (j.val+1) H ψ) = circlePhi γ M
      simp [jointPhi, Pi.single_apply, hmoment, hc, circlePhi, M, H, criticalOrderParameter]

def circlePhiAtt (γ b m : ℝ) : ℝ :=
  γ * Real.log (1 + b * m^2) - cramerRate m

private def attenuatedCoupling (b h : ℝ) : ℝ :=
  (h / besselRatio h) * (1 + b * besselRatio h ^ 2) / (2 * b)

private theorem attenuatedCoupling_strictMono {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (attenuatedCoupling b) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hxA := besselRatio_pos hx'
  have hyA := besselRatio_pos hy'
  have hA := besselRatio_strictMono_range.2.2 (show x ∈ Ici 0 from hx'.le)
    (show y ∈ Ici 0 from hy'.le) hxy
  have hsq : besselRatio x ^ 2 ≤ besselRatio y ^ 2 := by nlinarith
  have hm : 1 + b * besselRatio x^2 ≤ 1 + b * besselRatio y^2 := by gcongr
  unfold attenuatedCoupling
  exact div_lt_div_of_pos_right (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    (bessel_inverse_ratio_strictMono hx hy hxy) hm (div_nonneg hx'.le hxA.le) (by positivity))
    (by positivity)

theorem attenuated_circle_global_phase_transition (γ : ℝ) {b : ℝ} (hb : 0 < b) :
    (γ ≤ 1 / b → ∀ m ∈ Ico (0 : ℝ) 1, m ≠ 0 →
      circlePhiAtt γ b m < circlePhiAtt γ b 0) ∧
    (1 / b < γ → ∃! h : ℝ, 0 < h ∧
      h / besselRatio h = 2 * γ * b / (1 + b * besselRatio h ^ 2) ∧
      besselRatio h ∈ Ioo (0 : ℝ) 1 ∧ 0 < circlePhiAtt γ b (besselRatio h) ∧
      ∀ m ∈ Ico (0 : ℝ) 1, m ≠ besselRatio h →
        circlePhiAtt γ b m < circlePhiAtt γ b (besselRatio h)) := by
  have hcont : ContinuousOn (attenuatedCoupling b) (Ioi 0) := by
    intro x hx
    have hA := (besselRatio_hasDeriv x).continuousAt
    exact ((((continuousAt_id.div hA (besselRatio_pos hx).ne').mul
      (((hA.pow 2).const_mul b).const_add 1)).div_const (2*b))).continuousWithinAt
  have hz : Tendsto besselRatio (𝓝[Ioi 0] 0) (𝓝 0) := by
    have h : Tendsto besselRatio (𝓝[Ioi 0] 0) (𝓝 (besselRatio 0)) :=
      (besselRatio_hasDeriv 0).continuousAt.continuousWithinAt
    rwa [besselRatio_strictMono_range.1] at h
  have hlim : Tendsto (attenuatedCoupling b) (𝓝[Ioi 0] 0) (𝓝 (1/b)) := by
    convert (bessel_inverse_ratio_tendsto_two.mul (((hz.pow 2).const_mul b).const_add 1)).div_const
      (2*b) using 1
    simp
    field_simp
  have hinfty : Tendsto (attenuatedCoupling b) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_atTop.1 bessel_inverse_ratio_tendsto_atTop) (2*b*r)] with x hx hr
    have hA := besselRatio_pos hx
    change r ≤ attenuatedCoupling b x
    rw [attenuatedCoupling, le_div_iff₀ (by positivity : 0 < 2*b)]
    nlinarith [mul_nonneg (div_nonneg hx.le hA.le) (mul_nonneg hb.le (sq_nonneg (besselRatio x)))]
  have hc := attenuatedCoupling_strictMono hb
  have hlower (x : ℝ) (hx : 0 < x) : 1 / b < attenuatedCoupling b x := by
    have hy : 0 < x/2 := by positivity
    refine lt_of_le_of_lt (le_of_tendsto hlim ?_) (hc hy hx (by linarith))
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hy).filter_mono nhdsWithin_le_nhds]
      with y hy₀ hy₁
    exact (hc hy₀ hy hy₁).le
  let F (x : ℝ) := γ * Real.log (1 + b * besselRatio x^2) -
    (x * besselRatio x - Real.log (besselI0 x))
  have hF (x : ℝ) : HasDerivAt F
      (deriv besselRatio x * (2*γ*b*besselRatio x/(1+b*besselRatio x^2) - x)) x := by
    have hi := ((((besselRatio_hasDeriv x).pow 2).const_mul b).const_add 1).log
      (show 1 + b*besselRatio x^2 ≠ 0 by positivity)
    have hlog : HasDerivAt (fun y => Real.log (besselI0 y)) (besselRatio x) x :=
      (besselI0_hasDerivAt x).log (by linarith [besselI0_ge_one x])
    convert (hi.const_mul γ).sub
      (((hasDerivAt_id x).mul (besselRatio_hasDeriv x)).sub hlog) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id, one_mul]
    ring
  have hfactor (x : ℝ) (hx : 0 < x) : deriv F x =
      (deriv besselRatio x * (2*b*besselRatio x / (1+b*besselRatio x^2))) *
        (γ - attenuatedCoupling b x) := by
    rw [(hF x).deriv, attenuatedCoupling]
    have hp := besselRatio_pos hx
    field_simp [hb.ne', hp.ne', show 1 + b*besselRatio x^2 ≠ 0 by positivity]
    <;> ring
  have hpos (x : ℝ) (hx : 0 < x) :
      0 < deriv besselRatio x * (2*b*besselRatio x / (1+b*besselRatio x^2)) :=
    mul_pos (besselRatio_positive_derivative x) (by have := besselRatio_pos hx; positivity)
  have hsame {x : ℝ} (hx : 0 ≤ x) : circlePhiAtt γ b (besselRatio x) = F x := by
    rw [circlePhiAtt, cramerRate_at_besselRatio hx]
  have hFzero : F 0 = 0 := by simp [F, besselRatio_strictMono_range.1, besselI0_zero]
  constructor
  · intro hγ m hm hm₀
    obtain ⟨x, hx, rfl⟩ := besselRatio_surjective_Ico hm
    have hx' : 0 < x := lt_of_le_of_ne hx (fun he => hm₀ (by rw [← he, besselRatio_strictMono_range.1]))
    have hdec : StrictAntiOn F (Ici 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _)
        (fun x _ => (hF x).continuousAt.continuousWithinAt)
      intro y hy
      rw [interior_Ici] at hy
      rw [hfactor y hy]
      exact mul_neg_of_pos_of_neg (hpos y hy) (sub_neg.mpr (hγ.trans_lt (hlower y hy)))
    rw [← besselRatio_strictMono_range.1, hsame le_rfl, hsame hx]
    exact hdec (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx'
  · intro hγ
    have hlo := (tendsto_order.mp hlim).2 γ hγ
    obtain ⟨a, ha, ha₀⟩ := (hlo.and self_mem_nhdsWithin).exists
    obtain ⟨d, hd, had⟩ := ((tendsto_atTop.1 hinfty γ).and (eventually_ge_atTop a)).exists
    obtain ⟨h, hh, he⟩ := intermediate_value_Icc had
      (hcont.mono (fun x hx => (show 0 < a from ha₀).trans_le hx.1))
      (show γ ∈ Icc (attenuatedCoupling b a) (attenuatedCoupling b d) from ⟨ha.le, hd⟩)
    have hp : 0 < h := (show 0 < a from ha₀).trans_le hh.1
    have hsol (x : ℝ) : attenuatedCoupling b x = γ ↔
        x / besselRatio x = 2*γ*b / (1 + b*besselRatio x^2) := by
      rw [attenuatedCoupling, div_eq_iff (by positivity : 2*b ≠ 0),
        eq_div_iff (by positivity : 1 + b*besselRatio x^2 ≠ 0)]
      constructor <;> intro h₁ <;> linarith only [h₁]
    have hinc : StrictMonoOn F (Icc 0 h) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun x _ => (hF x).continuousAt.continuousWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      rw [hfactor x hx.1]
      exact mul_pos (hpos x hx.1) (sub_pos.mpr ((hc hx.1 hp hx.2).trans_eq he))
    have hdec : StrictAntiOn F (Ici h) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _)
        (fun x _ => (hF x).continuousAt.continuousWithinAt)
      intro x hx
      rw [interior_Ici] at hx
      have hx₀ := hp.trans hx
      rw [hfactor x hx₀]
      exact mul_neg_of_pos_of_neg (hpos x hx₀) (sub_neg.mpr (he ▸ hc hp hx₀ hx))
    refine ⟨h, ⟨hp, (hsol h).mp he, ⟨besselRatio_pos hp,
      (besselRatio_strictMono_range.2.1 h hp.le).2⟩, ?_, ?_⟩, ?_⟩
    · rw [hsame hp.le, ← hFzero]
      exact hinc ⟨le_rfl, hp.le⟩ ⟨hp.le, le_rfl⟩ hp
    · intro m hm hne
      obtain ⟨x, hx, rfl⟩ := besselRatio_surjective_Ico hm
      rw [hsame hx, hsame hp.le]
      rcases lt_or_gt_of_ne (fun e => hne (congrArg besselRatio e)) with hlt | hgt
      · exact hinc ⟨hx, hlt.le⟩ ⟨hp.le, le_rfl⟩ hlt
      · exact hdec (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt
    · intro y hy
      exact hc.injOn hy.1 hp (((hsol y).mpr hy.2.1).trans he.symm)

theorem attenuated_free_energy_strictMono_in_b {γ b₁ b₂ m₁ m₂ : ℝ}
    (hb₁ : 0 < b₁) (hb : b₁ < b₂) (hγ : 1 / b₂ < γ)
    (hm₁ : m₁ ∈ Ico (0 : ℝ) 1) (hm₂ : m₂ ∈ Ioo (0 : ℝ) 1)
    (hopt₂ : ∀ m ∈ Ico (0 : ℝ) 1, circlePhiAtt γ b₂ m ≤ circlePhiAtt γ b₂ m₂)
    (hval₂ : 0 < circlePhiAtt γ b₂ m₂) :
    circlePhiAtt γ b₁ m₁ < circlePhiAtt γ b₂ m₂ := by
  rcases eq_or_lt_of_le hm₁.1 with he | hp
  · simpa [← he, circlePhiAtt, cramerRate_zero] using hval₂
  · have hb₂ := hb₁.trans hb
    have hg : 0 < γ := (by positivity : 0 < 1 / b₂).trans hγ
    have hl : Real.log (1 + b₁*m₁^2) < Real.log (1 + b₂*m₁^2) :=
      Real.log_lt_log (by positivity) (by gcongr)
    exact (sub_lt_sub_right (mul_lt_mul_of_pos_left hl hg) _).trans_le (hopt₂ m₁ hm₁)



def attenuation (j : ℕ) (σ : ℝ) : ℝ := Real.exp (-((j : ℝ)^2 * σ^2))

/-- Constant conditional evidence leaves every normalized law prior unchanged. -/
theorem conditionally_normalized_law_posterior_eq_prior {X L : Type*}
    [MeasurableSpace X] [Fintype L] (μ : Measure X) (C : L → X → ℝ) (N : ℕ)
    (ν : L → ℝ) (hν : ∑ l, ν l = 1)
    (hZ : ∀ l, (∫ x, C l x ^ N ∂μ) ≠ 0) :
    gibbsLaw (fun l => ν l * ∫ x, C l x ^ N / (∫ y, C l y ^ N ∂μ) ∂μ) = ν := by
  have h (l : L) : (∫ x, C l x ^ N / (∫ y, C l y ^ N ∂μ) ∂μ) = 1 :=
    conditional_normalization_eliminates_law_selection μ (C l) N (hZ l)
  funext l
  simp [gibbsLaw, finitePartition, h, hν]

theorem nonpositive_fourier_counterexample (ρ : ℝ → ℝ)
    (hρ : Integrable ρ μ_circle) (h₁ : ∫ x, ρ x ∂μ_circle = 1) :
    compatFourier (fun _ : Fin 1 => -1) ρ = (1 - modeMagSq 1 ρ) / 2 ∧
    compatFourier (fun _ : Fin 1 => -1) ρ ≤ 1 / 2 ∧
    (compatFourier (fun _ : Fin 1 => -1) ρ = 1 / 2 ↔ modeMagSq 1 ρ = 0) := by
  have h := fourier_compatibility_exact_identity (fun _ : Fin 1 => -1) hρ h₁
  simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, neg_one_mul] at h
  have hm : 0 ≤ modeMagSq 1 ρ := by unfold modeMagSq; positivity
  refine ⟨by linarith, by linarith, ⟨fun e => by linarith, fun e => by linarith⟩⟩

theorem antialignment_variational_value_nonpos {γ : ℝ} (hγ : 0 < γ)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ μ_circle)
    (hH : Integrable (fun x => ρ x * Real.log (ρ x)) μ_circle)
    (hn : ∀ᵐ x ∂μ_circle, 0 ≤ ρ x) (h₁ : ∫ x, ρ x ∂μ_circle = 1) :
    jointPhi γ (fun _ : Fin 1 => -1) ρ ≤ 0 ∧
    (0 < modeMagSq 1 ρ → jointPhi γ (fun _ : Fin 1 => -1) ρ < 0) := by
  have hD := densityKL_nonneg μ_circle ρ 1 hn (by simp) hρ (integrable_const _)
    (by simpa using hH) h₁ (by simp)
  have hm₀ : 0 ≤ modeMagSq 1 ρ := by unfold modeMagSq; positivity
  have hm := mode_lt_one (by decide : 0 < (1 : ℕ)) hρ hn h₁
  have hm' : modeMagSq 1 ρ < 1 := by
    rw [← Real.sq_sqrt hm₀]
    nlinarith [Real.sqrt_nonneg (modeMagSq 1 ρ)]
  have he : jointPhi γ (fun _ : Fin 1 => -1) ρ =
      γ * Real.log (1 - modeMagSq 1 ρ) - densityKL μ_circle ρ 1 := by
    simp [jointPhi, sub_eq_add_neg]
  rw [he]
  refine ⟨?_, fun hm => ?_⟩
  · exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hγ.le
      (Real.log_nonpos (by linarith) (by linarith))).trans hD)
  · have hlog : Real.log (1 - modeMagSq 1 ρ) < 0 :=
      Real.log_neg (by linarith) (by linarith)
    linarith [mul_neg_of_pos_of_neg hγ hlog]

/-- The exact finite probability-space partition polynomial. The observable
is the squared order parameter and `μ` gives the reference weights. -/
def attenuationPartition {X : Type*} [Fintype X] (μ s : X → ℝ) (N : ℕ) (b : ℝ) : ℝ :=
  ∑ x, μ x * ((1 + b * s x) / 2) ^ N

def attenuationExpectation {X : Type*} [Fintype X] (μ s : X → ℝ) (N : ℕ) (b : ℝ) : ℝ :=
  (∑ x, μ x * ((1 + b * s x) / 2) ^ N * (s x / (1 + b * s x))) /
    attenuationPartition μ s N b

theorem attenuation_posterior_eq_gibbsDist {X : Type*} [Fintype X]
    (μ s : X → ℝ) (N : ℕ) {b : ℝ} (hb : 0 < b) (hs : ∀ x, 0 ≤ s x)
    (E : Finset X) :
    posteriorMass μ (fun x => ((1+b*s x)/2)^N) E =
      ∑ x ∈ E, MultiscaleVariationalRG.gibbsDist (N : ℝ) μ
        (fun x => -Real.log ((1+b*s x)/2)) x := by
  have h (x : X) : Real.exp ((N : ℝ) * Real.log ((1+b*s x)/2)) = ((1+b*s x)/2)^N := by
    rw [Real.exp_nat_mul, Real.exp_log (by have := hs x; positivity)]
  simp [posteriorMass, weightedMass, MultiscaleVariationalRG.gibbsDist, gibbsLaw,
    finitePartition, Finset.sum_div, h]

private theorem attenuationPartition_pos {X : Type*} [Fintype X]
    {μ s : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h₁ : ∑ x, μ x = 1)
    (hs : ∀ x, 0 ≤ s x) (N : ℕ) {b : ℝ} (hb : 0 < b) :
    0 < attenuationPartition μ s N b := by
  have hex : ∃ x, 0 < μ x := by
    by_contra! h
    have hz x : μ x = 0 := le_antisymm (h x) (hμ x)
    simp [hz] at h₁
  obtain ⟨x, hx⟩ := hex
  unfold attenuationPartition
  have hh (y : X) : 0 < (1 + b * s y) / 2 := by have := hs y; positivity
  exact Finset.sum_pos' (fun y _ => mul_nonneg (hμ y) (pow_nonneg (hh y).le _))
    ⟨x, Finset.mem_univ _, mul_pos hx (pow_pos (hh x) _)⟩

theorem log_partition_attenuation_derivative {X : Type*} [Fintype X]
    (μ s : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (h₁ : ∑ x, μ x = 1)
    (hs : ∀ x, 0 ≤ s x) (N : ℕ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun b => Real.log (attenuationPartition μ s N b))
      (N * attenuationExpectation μ s N b) b := by
  have ht (x : X) :
      HasDerivAt (fun t => μ x * ((1 + t * s x) / 2) ^ N)
      (N * (μ x * ((1 + b * s x) / 2) ^ N * (s x / (1 + b * s x)))) b := by
    have hb' : 0 < 1 + b * s x := by have := hs x; positivity
    have h := ((((hasDerivAt_id b).mul_const (s x)).const_add 1).div_const 2).pow N
    convert h.const_mul (μ x) using 1
    simp only [id]
    cases N with
    | zero => simp
    | succ N =>
      rw [Nat.add_sub_cancel, pow_succ]
      field_simp [hb'.ne']
      ring
  have hd := (HasDerivAt.sum (u := Finset.univ) (fun x _ => ht x)).log
    (attenuationPartition_pos hμ h₁ hs N hb).ne'
  simpa [attenuationPartition, attenuationExpectation, ← Finset.mul_sum, mul_div_assoc] using hd

theorem log_partition_attenuation_integral_comparison {X : Type*} [Fintype X]
    (μ s : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (h₁ : ∑ x, μ x = 1)
    (hs : ∀ x, 0 ≤ s x) (N : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (attenuationPartition μ s N b / attenuationPartition μ s N a) =
      N * ∫ t in a..b, attenuationExpectation μ s N t := by
  rw [Real.log_div (attenuationPartition_pos hμ h₁ hs N (ha.trans_le hab)).ne'
    (attenuationPartition_pos hμ h₁ hs N ha).ne', ← intervalIntegral.integral_const_mul]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [uIcc_of_le hab] at ht
    exact log_partition_attenuation_derivative μ s hμ h₁ hs N (ha.trans_le ht.1)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    intro t ht
    have hp : 0 < t := ha.trans_le ht.1
    have htd (x : X) : ContinuousAt (fun b => s x / (1 + b * s x)) t :=
      continuousAt_const.div (by fun_prop) (by have := hs x; positivity)
    have hi : ContinuousAt (fun b => ∑ x, μ x * ((1 + b * s x) / 2) ^ N *
        (s x / (1 + b * s x))) t := by fun_prop
    exact (continuousAt_const.mul (hi.div (by unfold attenuationPartition; fun_prop)
      (attenuationPartition_pos hμ h₁ hs N hp).ne')).continuousWithinAt

theorem wrapped_gaussian_cosine_attenuation (j : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (1 / Real.sqrt (2 * Real.pi * (2 * σ^2))) *
      (∫ x : ℝ, Real.cos ((j : ℝ) * x) * Real.exp (-x^2 / (4 * σ^2))) =
      attenuation j σ := by
  let b : ℝ := 1 / (4 * σ^2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hBc : 0 < (b : ℂ).re := by simpa using hb
  have hc := fourierIntegral_gaussian hBc (j : ℂ)
  have hi := integrable_cexp_quadratic hBc (Complex.I * (j : ℂ)) 0
  have he (x : ℝ) : Complex.exp (Complex.I * (j : ℂ) * x) *
      Complex.exp (-(b : ℂ) * x^2) =
      Complex.exp (-(b : ℂ) * x^2 + Complex.I * (j : ℂ) * x + 0) := by
    rw [← Complex.exp_add, add_zero, add_comm]
  simp_rw [← he] at hi
  have hr := congrArg (RCLike.re (K := ℂ)) hc
  rw [← integral_re hi] at hr
  have hr' (x : ℝ) : RCLike.re (Complex.exp (Complex.I * (j : ℂ) * x) *
      Complex.exp (-(b : ℂ) * x^2)) =
      Real.cos ((j : ℝ) * x) * Real.exp (-x^2 / (4 * σ^2)) := by
    change (Complex.exp (Complex.I * (j : ℂ) * x) *
      Complex.exp (-(b : ℂ) * x^2)).re = _
    rw [show -(b : ℂ) * (x : ℂ)^2 = ((-x^2 / (4 * σ^2) : ℝ) : ℂ) by
      push_cast
      dsimp [b]
      push_cast
      ring, ← Complex.ofReal_exp, Complex.mul_re]
    rw [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_re]
    have hz : Complex.I * (j : ℂ) * (x : ℂ) = (((j : ℝ) * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hz]
    simp [Complex.mul_re, Complex.mul_im]
  simp_rw [hr'] at hr
  have hscale : (Real.pi / b : ℝ) = 2 * Real.pi * (2 * σ^2) := by
    dsimp [b]
    rw [div_div_eq_mul_div]
    ring
  have hexp : -((j : ℂ)^2) / (4 * (b : ℂ)) = ((-((j : ℝ)^2 * σ^2) : ℝ) : ℂ) := by
    push_cast
    dsimp [b]
    push_cast
    field_simp
    <;> ring
  rw [hexp] at hr
  rw [show (↑Real.pi / (b : ℂ)) = ((Real.pi / b : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi / b),
    ← Real.sqrt_eq_rpow, hscale, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at hr
  change _ = Complex.re _ at hr
  rw [Complex.ofReal_re] at hr
  rw [hr, attenuation]
  field_simp

theorem joint_noise_size_three_regimes {X : ℕ → Type*} [∀ n, Fintype (X n)]
    (μ s : ∀ n, X n → ℝ) (hμ : ∀ n x, 0 ≤ μ n x) (h₁ : ∀ n, ∑ x, μ n x = 1)
    (hs : ∀ n x, 0 ≤ s n x) {γ m : ℝ} (hγ : 0 < γ) (hm : 0 < m)
    {j : ℕ} (hj : 1 < j) (σ : ℕ → ℝ) (hσ : Tendsto σ atTop (𝓝 0))
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ b ∈ Icc (attenuation j (σ n)) (attenuation 1 (σ n)),
        |attenuationExpectation (μ n) (s n) ⌊γ * n⌋₊ b - m^2 / (1 + m^2)| < ε) :
    let R := fun n => Real.log
      (attenuationPartition (μ n) (s n) ⌊γ * n⌋₊ (attenuation 1 (σ n)) /
        attenuationPartition (μ n) (s n) ⌊γ * n⌋₊ (attenuation j (σ n)))
    let scale := fun n : ℕ => (n : ℝ) * σ n ^ 2
    (Tendsto scale atTop (𝓝 0) → Tendsto R atTop (𝓝 0)) ∧
    (∀ c, Tendsto scale atTop (𝓝 c) →
      Tendsto R atTop (𝓝 (c * ((j : ℝ)^2 - 1) * γ * m^2 / (1 + m^2)))) ∧
    (Tendsto scale atTop atTop → Tendsto R atTop atTop) := by
  classical
  let N (n : ℕ) : ℕ := ⌊γ * (n : ℝ)⌋₊
  let a (n : ℕ) := attenuation j (σ n)
  let b (n : ℕ) := attenuation 1 (σ n)
  let Q n := attenuationExpectation (μ n) (s n) (N n)
  let L n t := Real.log (attenuationPartition (μ n) (s n) (N n) t)
  have ha n : 0 < a n := Real.exp_pos _
  have hab n : a n ≤ b n := by
    unfold a b attenuation
    apply Real.exp_le_exp.mpr
    have hj' : (1 : ℝ) < j := by exact_mod_cast hj
    norm_num
    nlinarith [mul_nonneg (show 0 ≤ (j : ℝ)^2 - 1 by nlinarith) (sq_nonneg (σ n))]
  have hex n : ∃ t ∈ Icc (a n) (b n), L n (b n) - L n (a n) =
      (N n : ℝ) * Q n t * (b n - a n) := by
    rcases eq_or_lt_of_le (hab n) with he | hlt
    · exact ⟨a n, ⟨le_rfl, hab n⟩, by simp [he]⟩
    · have hd (t : ℝ) (ht : a n ≤ t) : HasDerivAt (L n) ((N n : ℝ) * Q n t) t :=
        log_partition_attenuation_derivative (μ n) (s n) (hμ n) (h₁ n) (hs n) (N n)
          ((ha n).trans_le ht)
      obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (L n)
        (fun t => (N n : ℝ) * Q n t) hlt
        (fun _ hx => (hd _ hx.1).continuousAt.continuousWithinAt)
        (fun _ hx => hd _ hx.1.le)
      exact ⟨t, ⟨ht.1.le, ht.2.le⟩, ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he).symm⟩
  choose t ht hte using hex
  have hQt : Tendsto (fun n => Q n (t n)) atTop (𝓝 (m^2 / (1+m^2))) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hunif ε hε)
    exact ⟨M, fun n hn => by simpa [Real.dist_eq] using hM n hn (t n) (ht n)⟩
  let d (x : ℝ) := Real.exp (-x) - Real.exp (-((j : ℝ)^2 * x))
  let dp (x : ℝ) := -Real.exp (-x) + (j : ℝ)^2 * Real.exp (-((j : ℝ)^2 * x))
  have hd (x : ℝ) : HasDerivAt d (dp x) x := by
    convert ((hasDerivAt_id x).neg.exp).sub
      ((((hasDerivAt_id x).const_mul ((j : ℝ)^2)).neg).exp) using 1
    simp [dp]
    ring
  have hg n : ∃ u ∈ Icc (0 : ℝ) (σ n ^ 2), b n - a n = dp u * σ n^2 := by
    have hs' := sq_nonneg (σ n)
    have he : b n - a n = d (σ n^2) - d 0 := by simp [a, b, attenuation, d]
    rw [he]
    rcases eq_or_lt_of_le hs' with hz | hp
    · exact ⟨0, ⟨le_rfl, hs'⟩, by simp [← hz]⟩
    · obtain ⟨u, hu, h⟩ := exists_hasDerivAt_eq_slope d dp hp
        (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
      simp only [sub_zero] at h
      exact ⟨u, ⟨hu.1.le, hu.2.le⟩, ((eq_div_iff hp.ne').mp h).symm⟩
  choose u hu hgap using hg
  have hdp : Tendsto (fun n => dp (u n)) atTop (𝓝 ((j : ℝ)^2 - 1)) := by
    have hu₀ : Tendsto u atTop (𝓝 0) :=
      squeeze_zero (fun n => (hu n).1) (fun n => (hu n).2) (by simpa using hσ.pow 2)
    have hc : Continuous dp := by unfold dp; fun_prop
    simpa [dp, sub_eq_add_neg, add_comm] using (hc.continuousAt (x := 0)).tendsto.comp hu₀
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 γ) := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hf := tendsto_nat_floor_div_atTop.comp (hnat.const_mul_atTop hγ)
    have hg := hf.const_mul γ
    rw [mul_one] at hg
    apply hg.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change γ * ((N n : ℝ) / (γ * n)) = (N n : ℝ) / n
    field_simp [hγ.ne', show (n : ℝ) ≠ 0 by positivity]
    <;> ring
  have hco := (hdp.mul hN).mul hQt
  have hform : (fun n => Real.log
      (attenuationPartition (μ n) (s n) (N n) (b n) /
        attenuationPartition (μ n) (s n) (N n) (a n))) =ᶠ[atTop]
      (fun n : ℕ => (n : ℝ) * σ n^2 * (dp (u n) * ((N n : ℝ) / n) * Q n (t n))) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [Real.log_div (attenuationPartition_pos (hμ n) (h₁ n) (hs n) (N n)
      ((ha n).trans_le (hab n))).ne' (attenuationPartition_pos (hμ n) (h₁ n) (hs n) (N n) (ha n)).ne']
    change L n (b n) - L n (a n) = _
    rw [hte n, hgap n]
    field_simp [show (n : ℝ) ≠ 0 by positivity]
    <;> ring
  dsimp only
  have hfinite (c : ℝ) (hc : Tendsto (fun n : ℕ => (n : ℝ) * σ n^2) atTop (𝓝 c)) :
      Tendsto (fun n => Real.log (attenuationPartition (μ n) (s n) (N n) (b n) /
        attenuationPartition (μ n) (s n) (N n) (a n))) atTop (𝓝 (c * ((j : ℝ)^2 - 1) * γ * m^2 / (1 + m^2))) := by
    convert (hc.mul hco).congr' hform.symm using 1
    ring
  refine ⟨fun h => by simpa using hfinite 0 h, hfinite, fun h => ?_⟩
  have hp : 0 < (((j : ℝ)^2 - 1) * γ) * (m^2 / (1+m^2)) := by
    have hj' : (1 : ℝ) < j := by exact_mod_cast hj
    exact mul_pos (mul_pos (by nlinarith) hγ) (by positivity)
  exact (h.atTop_mul_pos hp hco).congr' hform.symm


private theorem continuous_finCons (n : ℕ) :
    Continuous (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n+1) → ℝ)) := by
  apply continuous_pi
  intro i
  induction i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using
      (continuous_fst : Continuous (Prod.fst : ℝ × (Fin n → ℝ) → ℝ))
  | succ i => simpa only [Fin.cons_succ] using (continuous_apply i).comp continuous_snd

private theorem circleProduct_integral_cons {n : ℕ} {f : (Fin (n+1) → ℝ) → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, f x ∂circleProduct (n+1)) =
      ∫ t, ∫ x : Fin n → ℝ, f (Fin.cons t x) ∂circleProduct n ∂μ_circle := by
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ_circle) 0).symm
  have hi : Integrable (fun p : ℝ × (Fin n → ℝ) => f (Fin.cons p.1 p.2))
      (μ_circle.prod (circleProduct n)) :=
    (integrable_const C).mono' (hf.comp (continuous_finCons n)).aestronglyMeasurable
      (Eventually.of_forall fun p => hC _)
  change (∫ x, f x ∂Measure.pi (fun _ : Fin (n+1) => μ_circle)) = _
  rw [← hp.integral_comp' f]
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero, Fin.consEquiv,
    Equiv.coe_fn_mk] using
    integral_prod _ hi

private theorem circleProduct_harmonic_scaling {j : ℕ} (hj : 0 < j) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ), Continuous f →
      (∃ C, ∀ x, ‖f x‖ ≤ C) →
      (∀ (i : Fin n) (x : Fin n → ℝ),
        Function.Periodic (fun t => f (Function.update x i t)) (2 * Real.pi)) →
      (∫ x, f (fun i => (j : ℝ) * x i) ∂circleProduct n) = ∫ x, f x ∂circleProduct n := by
  intro n
  induction n with
  | zero =>
      intro f _ _ _
      exact integral_congr_ae (Eventually.of_forall fun x => congrArg f (Subsingleton.elim _ _))
  | succ n ih =>
      intro f hf hC hp
      obtain ⟨C, hC⟩ := hC
      have hsc : Continuous (fun x : Fin (n+1) → ℝ => f (fun i => (j : ℝ) * x i)) :=
        hf.comp (continuous_pi fun i => continuous_const.mul (continuous_apply i))
      rw [circleProduct_integral_cons hsc (fun _ => hC _), circleProduct_integral_cons hf hC]
      have he (x : Fin n → ℝ) (t : ℝ) :
          (fun i => (j : ℝ) * (Fin.cons t x : Fin (n+1) → ℝ) i) =
            Fin.cons ((j : ℝ) * t) (fun i => (j : ℝ) * x i) := by
        ext i
        induction i using Fin.cases <;> simp
      simp_rw [he]
      have hi (t : ℝ) : Continuous (fun x : Fin n → ℝ => f (Fin.cons t x)) :=
        hf.comp ((continuous_finCons n).comp (continuous_const.prodMk continuous_id))
      have hm (t : ℝ) :
          (∫ x : Fin n → ℝ, f (Fin.cons ((j : ℝ) * t) (fun i => (j : ℝ) * x i))
            ∂circleProduct n) =
            ∫ x : Fin n → ℝ, f (Fin.cons ((j : ℝ) * t) x) ∂circleProduct n := by
        apply ih _ (hi _) ⟨C, fun _ => hC _⟩
        intro i x
        simpa only [Fin.cons_update] using hp i.succ (Fin.cons ((j : ℝ) * t) x)
      simp_rw [hm]
      have hfub (g : ℝ → ℝ) (hg : Continuous g) :
          (∫ t, ∫ x : Fin n → ℝ, f (Fin.cons (g t) x) ∂circleProduct n ∂μ_circle) =
            ∫ x : Fin n → ℝ, ∫ t, f (Fin.cons (g t) x) ∂μ_circle ∂circleProduct n := by
        apply integral_integral_swap
        apply (integrable_const C).mono'
        · exact (hf.comp ((continuous_finCons n).comp
            ((hg.comp continuous_fst).prodMk continuous_snd))).aestronglyMeasurable
        · exact Eventually.of_forall (fun _ => hC _)
      rw [hfub (fun t => (j : ℝ) * t) (by fun_prop), hfub (fun t => t) continuous_id]
      apply integral_congr_ae
      refine Eventually.of_forall (fun x => ?_)
      have hperiod : Function.Periodic (fun t => f (Fin.cons t x)) (2 * Real.pi) := by
        simpa only [Fin.update_cons_zero] using hp 0 (Fin.cons 0 x)
      have hct : Continuous (fun t : ℝ => f (Fin.cons t x)) :=
        hf.comp ((continuous_finCons n).comp (continuous_id.prodMk continuous_const))
      simpa only [sub_zero, id_eq] using
        harmonic_scaling_preserves_circle_integral hperiod (hct.intervalIntegrable _ _) hj 0

/-- The baseline order parameter uses twice the angle. Halving the argument
makes the compatibility in this partition function exactly the `j`-th harmonic. -/
def pureHarmonicPartition (n j N : ℕ) : ℝ :=
  ∫ x : Fin n → ℝ, ((1 + orderParam (fun i => (j : ℝ) * x i / 2) ^ 2) / 2) ^ N
    ∂circleProduct n

theorem pure_harmonic_partition_function_degeneracy (n N : ℕ) {j : ℕ} (hj : 0 < j) :
    pureHarmonicPartition n j N = pureHarmonicPartition n 1 N := by
  classical
  let f (x : Fin n → ℝ) := ((1 + orderParam (fun i => x i / 2) ^ 2) / 2) ^ N
  have hf : Continuous f := by
    unfold f orderParam nematicCos nematicSin
    fun_prop
  have hbound (x : Fin n → ℝ) : ‖f x‖ ≤ 1 := by
    obtain ⟨hm, hm'⟩ := orderParam_bounds (fun i : Fin n => x i / 2)
    dsimp [f]
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (by nlinarith)
  have hp (i : Fin n) (x : Fin n → ℝ) :
      Function.Periodic (fun t => f (Function.update x i t)) (2 * Real.pi) := by
    intro t
    have hcos (k : Fin n) : Real.cos (Function.update x i (t + 2 * Real.pi) k) =
        Real.cos (Function.update x i t k) := by
      by_cases hk : k = i
      · subst k
        simp only [Function.update_self, Real.cos_add_two_pi]
      · simp [Function.update_of_ne hk]
    have hsin (k : Fin n) : Real.sin (Function.update x i (t + 2 * Real.pi) k) =
        Real.sin (Function.update x i t k) := by
      by_cases hk : k = i
      · subst k
        simp only [Function.update_self, Real.sin_add_two_pi]
      · simp [Function.update_of_ne hk]
    have he (y : ℝ) : 2 * (y / 2) = y := by ring
    simp [f, orderParam, nematicCos, nematicSin, he, hcos, hsin]
  simpa [pureHarmonicPartition, f] using circleProduct_harmonic_scaling hj f hf ⟨1, hbound⟩ hp

theorem attenuation_critical_value (j : ℕ) (σ : ℝ) :
    1 / attenuation j σ = Real.exp ((j : ℝ)^2 * σ^2) := by
  rw [attenuation, Real.exp_neg, one_div, inv_inv]

def attenuatedJointPhi {J : ℕ} (γ σ : ℝ) (a : Fin J → ℝ) (ρ : ℝ → ℝ) : ℝ :=
  γ * Real.log (1 + ∑ j, a j * attenuation (j.val+1) σ * modeMagSq (j.val+1) ρ) -
    densityKL μ_circle ρ 1

private theorem attenuation_strictAnti {σ : ℝ} (hσ : 0 < σ) :
    StrictAnti (fun j : ℕ => attenuation j σ) := by
  intro j k hjk
  have hnon : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hlt : (j : ℝ) < k := by exact_mod_cast hjk
  have hsq : (j : ℝ)^2 < (k : ℝ)^2 :=
    (sq_lt_sq₀ hnon (hnon.trans hlt.le)).mpr hlt
  exact Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right hsq (sq_pos_of_pos hσ)))

set_option maxHeartbeats 900000 in
theorem lowest_harmonic_strict_selection {J : ℕ} (hJ : 0 < J) {σ γ : ℝ}
    (hσ : 0 < σ) (hγ : Real.exp (σ^2) < γ) :
    let j₀ : Fin J := ⟨0, hJ⟩
    ∃ h > 0, ∀ (a : Fin J → ℝ) (ρ : ℝ → ℝ), InLawSimplex a →
      Integrable ρ μ_circle → Integrable (fun x => ρ x * Real.log (ρ x)) μ_circle →
      (∀ᵐ x ∂μ_circle, 0 ≤ ρ x) → (∫ x, ρ x ∂μ_circle) = 1 →
      attenuatedJointPhi γ σ a ρ ≤
        attenuatedJointPhi γ σ (Pi.single j₀ 1) (harmonicDensity 1 h 0) ∧
      (a ≠ Pi.single j₀ 1 → attenuatedJointPhi γ σ a ρ <
        attenuatedJointPhi γ σ (Pi.single j₀ 1) (harmonicDensity 1 h 0)) := by
  classical
  let j₀ : Fin J := ⟨0, hJ⟩
  let b : Fin J → ℝ := fun j => attenuation (j.val+1) σ
  let B := b j₀
  have hB : 0 < B := Real.exp_pos _
  have hBγ : 1 / B < γ := by
    change 1 / attenuation 1 σ < γ
    rw [attenuation_critical_value]
    simpa using hγ
  have hg : 0 < γ := (Real.exp_pos _).trans hγ
  obtain ⟨h, ⟨hh, _, _, hp, hopt⟩, _⟩ :=
    (attenuated_circle_global_phase_transition γ hB).2 hBγ
  have hval : attenuatedJointPhi γ σ (Pi.single j₀ 1) (harmonicDensity 1 h 0) =
      circlePhiAtt γ B (besselRatio h) := by
    have hm := harmonicDensity_centered_moments (by decide : 0 < (1 : ℕ)) h 0
    have hc : modeCos 1 (harmonicDensity 1 h 0) = besselRatio h := by
      simpa [modeCos] using hm.1
    have hD : densityKL μ_circle (harmonicDensity 1 h 0) 1 = cramerRate (besselRatio h) := by
      let q := harmonicDensity 1 h 0
      have hq := harmonicGibbs_integrable 1 h 0
      have hi : Integrable (fun x => q x * Real.log (q x)) μ_circle := by
        have he (x : ℝ) : Real.log (q x) =
            h * Real.cos x - Real.log (besselI0 h) := by
          simp [q, harmonicDensity, Real.log_div (Real.exp_ne_zero _)
            (show besselI0 h ≠ 0 by linarith [besselI0_ge_one h])]
        simp_rw [he, mul_sub, mul_left_comm _ h, mul_comm (q _) (Real.cos _)]
        apply Integrable.sub _ (hq.mul_const _)
        simpa using (circle_cos_weight_integrable hq 1 0).const_mul h
      have hin := harmonicDensity_integral (by decide : 0 < (1 : ℕ)) h 0
      have hnn : ∀ᵐ x ∂μ_circle, 0 ≤ q x := Eventually.of_forall
        (fun x => (harmonicDensity_pos 1 h 0 x).le)
      rw [cramerRate_at_besselRatio hh.le]
      simpa [hc, q] using (circle_harmonic_kl_lower_bound (by decide : 0 < (1 : ℕ))
        h 0 hq hi hnn hin).2.mpr (EventuallyEq.rfl)
    have hterm : (∑ j, (Pi.single j₀ 1 : Fin J → ℝ) j * b j * modeMagSq (j.val+1) (harmonicDensity 1 h 0)) =
        B * besselRatio h^2 := by
      rw [Finset.sum_eq_single j₀]
      · simp [j₀, B, pure_mode_magnitude (by decide : 0 < (1 : ℕ))]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · exact fun hn => (hn (Finset.mem_univ j₀)).elim
    change γ * Real.log (1 + ∑ j, (Pi.single j₀ 1 : Fin J → ℝ) j * b j *
      modeMagSq (j.val+1) (harmonicDensity 1 h 0)) -
      densityKL μ_circle (harmonicDensity 1 h 0) 1 = _
    rw [hD, hterm]
    rfl
  refine ⟨h, hh, fun a ρ ha hρ hH hn h₁ => ?_⟩
  change _ ≤ attenuatedJointPhi γ σ (Pi.single j₀ 1) (harmonicDensity 1 h 0) ∧
    (a ≠ Pi.single j₀ 1 → _ < attenuatedJointPhi γ σ (Pi.single j₀ 1) (harmonicDensity 1 h 0))
  rw [hval]
  let v (j : Fin J) := modeMagSq (j.val+1) ρ
  have hv₀ (j : Fin J) : 0 ≤ v j := by unfold v modeMagSq; positivity
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ v ⟨j₀, Finset.mem_univ _⟩
  let m := Real.sqrt (v k)
  have hm : m ∈ Ico 0 1 := ⟨Real.sqrt_nonneg _, mode_lt_one (Nat.succ_pos _) hρ hn h₁⟩
  have hm₂ : m^2 = v k := Real.sq_sqrt (hv₀ k)
  have hrate := circle_harmonic_cramer_lower_bound (Nat.succ_pos k.val) hρ hH hn h₁
  have hb (j : Fin J) : 0 < b j := Real.exp_pos _
  have hb_lt (j : Fin J) (hj : j ≠ j₀) : b j < B :=
    attenuation_strictAnti hσ (Nat.succ_lt_succ (Nat.pos_of_ne_zero (fun hz => hj (Fin.ext hz))))
  have hb_le j : b j ≤ B := by
    by_cases hj : j = j₀
    · subst j; exact le_rfl
    · exact (hb_lt j hj).le
  have hsum := simplex_weighted_sum_le_max a b ha j₀ hb_le hB.le
  have hstrict (ha' : a ≠ Pi.single j₀ 1) : (∑ j, a j * b j) < B := by
    refine lt_of_le_of_ne hsum.1 (fun he => ha' ?_)
    obtain ⟨h₁', hsup⟩ := (hsum.2 hB).mp he
    have hz (j : Fin J) (hj : j ≠ j₀) : a j = 0 := by
      by_cases h : a j = 0
      · exact h
      · exact ((hb_lt j hj).ne (hsup j h)).elim
    funext j
    by_cases hj : j = j₀
    · subst j
      rw [Pi.single_eq_same, ← Finset.sum_eq_single j₀ (fun j _ hj => hz j hj)
        (fun hn => (hn (Finset.mem_univ j₀)).elim), h₁']
    · rw [Pi.single_eq_of_ne hj, hz j hj]
  let S := ∑ j, a j * b j * v j
  have hS₀ : 0 ≤ S := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (ha.1 j) (hb j).le) (hv₀ j))
  have hS : S ≤ (∑ j, a j * b j) * m^2 := by
    change (∑ j, a j * b j * v j) ≤ (∑ j, a j * b j) * m^2
    rw [Finset.sum_mul, hm₂]
    exact Finset.sum_le_sum (fun j hj =>
      mul_le_mul_of_nonneg_left (hk j hj) (mul_nonneg (ha.1 j) (hb j).le))
  have hcmp : S ≤ B * m^2 :=
    hS.trans (mul_le_mul_of_nonneg_right hsum.1 (sq_nonneg _))
  have he : circlePhiAtt γ B m ≤ circlePhiAtt γ B (besselRatio h) := by
    by_cases he : m = besselRatio h
    · rw [he]
    · exact (hopt m hm he).le
  have hlog : 0 < 1+S := by positivity
  change γ * Real.log (1+S) - _ ≤ _ ∧
    (a ≠ Pi.single j₀ 1 → γ * Real.log (1+S) - _ < _)
  refine ⟨(sub_le_sub (mul_le_mul_of_nonneg_left
    (Real.log_le_log hlog (add_le_add_left hcmp _)) hg.le) hrate).trans he, fun ha' => ?_⟩
  by_cases hm₀ : m = 0
  · rw [hm₀, pow_two, mul_zero, mul_zero] at hcmp
    have hSZ := le_antisymm hcmp hS₀
    have hD : 0 ≤ densityKL μ_circle ρ 1 := by
      have he₀ := hrate
      change cramerRate m ≤ _ at he₀
      rwa [hm₀, cramerRate_zero] at he₀
    simp only [hSZ, add_zero, Real.log_one, mul_zero, zero_sub]
    linarith
  · have hlt := hS.trans_lt (mul_lt_mul_of_pos_right (hstrict ha') (sq_pos_of_ne_zero hm₀))
    have henergy := mul_lt_mul_of_pos_left
      (Real.log_lt_log hlog (add_lt_add_left hlt 1)) hg
    exact ((sub_lt_sub_right henergy _).trans_le (sub_le_sub_left hrate _)).trans_le he

end

end TongWorld
