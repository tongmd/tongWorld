import TongWorld.ConfigurationSpaceCrystallization
import TongWorld.ContinuousSelection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi

/-! # Identifiability of continuous configuration ensembles and stability of posterior odds -/

namespace TongWorld

open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

noncomputable section

private theorem period_pos : 0 < 2 * Real.pi := by positivity

/-- Normalized Lebesgue measure on a full period of the circle. -/
def μ_circle : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) • volume.restrict (Ioc 0 (2 * Real.pi))

instance : IsProbabilityMeasure μ_circle := by
  refine ⟨?_⟩
  rw [μ_circle, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * Real.pi)),
    one_div_mul_cancel period_pos.ne', ENNReal.ofReal_one]

theorem circle_integral_eq_interval (f : ℝ → ℝ) :
    ∫ x, f x ∂μ_circle = (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
  rw [μ_circle, MeasureTheory.integral_smul_measure, intervalIntegral.integral_of_le period_pos.le]
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi))]
  rfl

theorem harmonic_scaling_preserves_circle_integral {F : ℝ → ℝ}
    (hp : Function.Periodic F (2 * Real.pi))
    (hi : IntervalIntegrable F volume 0 (2 * Real.pi)) {j : ℕ} (hj : 0 < j) (ψ : ℝ) :
    (∫ x, F ((j : ℝ) * x - ψ) ∂μ_circle) = ∫ x, F x ∂μ_circle := by
  have hj' : (j : ℝ) ≠ 0 := by positivity
  simp only [circle_integral_eq_interval]
  rw [intervalIntegral.integral_comp_mul_sub F hj']
  simp only [mul_zero, zero_sub]
  have h := hp.intervalIntegral_add_zsmul_eq (j : ℤ) (-ψ)
    (hp.intervalIntegrable₀ period_pos hi)
  simp only [zsmul_eq_mul, Int.cast_natCast] at h
  rw [hp.intervalIntegral_add_eq (-ψ) 0, zero_add] at h
  rw [show (j : ℝ) * (2 * Real.pi) - ψ = -ψ + (j : ℝ) * (2 * Real.pi) by ring, h]
  field_simp

def harmonicDensity (j : ℕ) (h ψ θ : ℝ) : ℝ :=
  Real.exp (h * Real.cos ((j : ℝ) * θ - ψ)) / besselI0 h

private theorem exp_cos_periodic (h : ℝ) :
    Function.Periodic (fun x => Real.exp (h * Real.cos x)) (2 * Real.pi) := by
  intro x
  simp [Real.cos_add_two_pi]

theorem harmonicDensity_integral {j : ℕ} (hj : 0 < j) (h ψ : ℝ) :
    ∫ x, harmonicDensity j h ψ x ∂μ_circle = 1 := by
  simp only [harmonicDensity, MeasureTheory.integral_div]
  rw [harmonic_scaling_preserves_circle_integral (exp_cos_periodic h) (by
        apply Continuous.intervalIntegrable
        fun_prop) hj ψ, circle_integral_eq_interval, ← besselI0_eq_circle_integral]
  exact div_self (by linarith [besselI0_ge_one h])

def circleProduct (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => μ_circle

instance (n : ℕ) : IsProbabilityMeasure (circleProduct n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => μ_circle))

def modelA_density {n : ℕ} (_ : Fin n → ℝ) : ℝ := 1

def modelB_density {n : ℕ} (h : ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∫ φ, ∏ i, harmonicDensity 2 h (2 * φ) (θ i) ∂μ_circle

theorem modelB_permutation_invariant {n : ℕ} (h : ℝ) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : modelB_density h (θ ∘ σ) = modelB_density h θ := by
  unfold modelB_density
  exact integral_congr_ae (Filter.Eventually.of_forall (fun φ =>
    Equiv.prod_comp σ (fun i => harmonicDensity 2 h (2 * φ) (θ i))))

theorem modelB_rotational_invariant {n : ℕ} (h α : ℝ) (θ : Fin n → ℝ) :
    modelB_density h (fun i => θ i + α) = modelB_density h θ := by
  let F := fun φ => ∏ i, harmonicDensity 2 h (2 * φ) (θ i)
  have hp : Function.Periodic F (2 * Real.pi) := by
    intro x
    apply Finset.prod_congr rfl
    intro i _
    unfold harmonicDensity
    rw [show (↑(2 : ℕ) : ℝ) * θ i - 2 * (x + 2 * Real.pi) =
      (↑(2 : ℕ) : ℝ) * θ i - 2 * x - 2 * Real.pi - 2 * Real.pi by ring]
    simp [Real.cos_sub_two_pi]
  have hi : IntervalIntegrable F volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    dsimp [F, harmonicDensity]
    fun_prop
  have he : (fun φ => ∏ i, harmonicDensity 2 h (2 * φ) (θ i + α)) =
      fun φ => F ((1 : ℕ) * (φ : ℝ) - α) := by
    funext φ
    apply Finset.prod_congr rfl
    intro i _
    dsimp [F, harmonicDensity]
    congr 3
    norm_num
    ring
  unfold modelB_density
  rw [he, harmonic_scaling_preserves_circle_integral hp hi (by decide) α]

theorem harmonicDensity_pos (j : ℕ) (h ψ x : ℝ) :
    0 < harmonicDensity j h ψ x :=
  div_pos (Real.exp_pos _) (by linarith [besselI0_ge_one h])

theorem harmonicDensity_le (j : ℕ) (h ψ x : ℝ) :
    harmonicDensity j h ψ x ≤ Real.exp |h| := by
  unfold harmonicDensity
  apply (div_le_self (Real.exp_pos _).le (besselI0_ge_one h)).trans
  rw [Real.exp_le_exp]
  calc
    _ ≤ |h * Real.cos ((j : ℝ) * x - ψ)| := le_abs_self _
    _ ≤ |h| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

private theorem integrable_density_product {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {n : ℕ} (h : ℝ)
    (ψ : Y → ℝ) (x : Fin n → Y → ℝ) (hψ : Measurable ψ) (hx : ∀ i, Measurable (x i)) :
    Integrable (fun y => ∏ i, harmonicDensity 2 h (ψ y) (x i y)) μ := by
  apply (integrable_const (Real.exp |h| ^ n)).mono'
  · exact (Finset.measurable_prod _ (fun i _ => by unfold harmonicDensity; fun_prop)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun i _ => (harmonicDensity_pos ..).le))]
    simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => (harmonicDensity_pos 2 h (ψ y) (x i y)).le)
      (fun i _ => harmonicDensity_le 2 h (ψ y) (x i y))

private theorem circleProduct_integral_prod {n : ℕ} (f : Fin n → ℝ → ℝ) :
    (∫ x, ∏ i, f i (x i) ∂circleProduct n) = ∏ i, ∫ x, f i x ∂μ_circle := by
  letI : MeasureSpace ℝ := ⟨μ_circle⟩
  letI : IsProbabilityMeasure (volume : Measure ℝ) := inferInstanceAs (IsProbabilityMeasure μ_circle)
  exact integral_fintype_prod_eq_prod (Fin n) f

set_option maxHeartbeats 1200000 in
theorem modelB_nonneg_and_normalized {n : ℕ} (h : ℝ) (θ : Fin n → ℝ) :
    0 < modelB_density h θ ∧ (∫ x, modelB_density h x ∂circleProduct n) = 1 := by
  constructor
  · unfold modelB_density
    have hp (φ : ℝ) : 0 < ∏ i, harmonicDensity 2 h (2 * φ) (θ i) :=
      Finset.prod_pos (fun _ _ => harmonicDensity_pos ..)
    rw [integral_pos_iff_support_of_nonneg (fun φ => (hp φ).le)
      (integrable_density_product (μ := μ_circle) h (fun φ : ℝ => 2 * φ) (fun i _ => θ i) (by fun_prop) (fun _ => measurable_const))]
    have hs : Function.support (fun φ => ∏ i, harmonicDensity 2 h (2 * φ) (θ i)) = univ :=
      Set.eq_univ_of_forall (fun φ => (hp φ).ne')
    simp [hs]
  · unfold modelB_density
    let F (x : Fin n → ℝ) (φ : ℝ) := ∏ i, harmonicDensity 2 h (2 * φ) (x i)
    have hF : Integrable (Function.uncurry F) ((circleProduct n).prod μ_circle) := by
      exact integrable_density_product (μ := (circleProduct n).prod μ_circle) h
        (fun p : (Fin n → ℝ) × ℝ => 2 * p.2) (fun (i : Fin n) p => p.1 i)
        (measurable_const.mul measurable_snd) (fun i => (measurable_pi_apply i).comp measurable_fst)
    change (∫ x, (∫ φ, F x φ ∂μ_circle) ∂circleProduct n) = 1
    rw [integral_integral_swap hF]
    dsimp only [F]
    simp_rw [circleProduct_integral_prod, harmonicDensity_integral (by decide : 0 < (2 : ℕ)),
      Finset.prod_const_one]
    simp

set_option maxHeartbeats 1200000 in
theorem modelB_projective_consistent {n : ℕ} (h : ℝ) (θ : Fin n → ℝ) :
    (∫ x, modelB_density h (Fin.snoc (α := fun _ => ℝ) θ x) ∂μ_circle) = modelB_density h θ := by
  unfold modelB_density
  let F (x φ : ℝ) := ∏ i, harmonicDensity 2 h (2 * φ) (Fin.snoc (α := fun _ => ℝ) θ x i)
  have hx (i : Fin (n + 1)) : Measurable (fun p : ℝ × ℝ => Fin.snoc (α := fun _ => ℝ) θ p.1 i) := by
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
    | cast j => simpa only [Fin.snoc_castSucc] using
        (measurable_const : Measurable (fun _ : ℝ × ℝ => θ j))
  have hF : Integrable (Function.uncurry F) (μ_circle.prod μ_circle) :=
    integrable_density_product (μ := μ_circle.prod μ_circle) h
      (fun p : ℝ × ℝ => 2 * p.2) _ (measurable_const.mul measurable_snd) hx
  change (∫ x, (∫ φ, F x φ ∂μ_circle) ∂μ_circle) = _
  rw [integral_integral_swap hF]
  dsimp only [F]
  simp_rw [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  simp_rw [integral_const_mul, harmonicDensity_integral (by decide : 0 < (2 : ℕ)), mul_one]

theorem modelB_one_coord_marginal_haar (h : ℝ) (θ : Fin 1 → ℝ) :
    modelB_density h θ = 1 ∧ modelB_density h θ = modelA_density θ := by
  have he : (fun i => θ i + -(θ 0)) = fun _ : Fin 1 => 0 := by
    funext i
    rw [Subsingleton.elim i 0, add_neg_cancel]
  have hr := modelB_rotational_invariant h (-(θ 0)) θ
  rw [he] at hr
  have hc : modelB_density h (fun _ : Fin 1 => 0) = 1 := by
    simp only [modelB_density, Fin.prod_univ_one, harmonicDensity, Nat.cast_ofNat,
      mul_zero, zero_sub, Real.cos_neg]
    simpa only [harmonicDensity, Nat.cast_ofNat, sub_zero] using
      (harmonicDensity_integral (by decide : 0 < (2 : ℕ)) h 0)
  exact ⟨hr.symm.trans hc, hr.symm.trans hc⟩

theorem harmonicDensity_centered_moments {j : ℕ} (hj : 0 < j) (h ψ : ℝ) :
    (∫ x, Real.cos ((j : ℝ) * x - ψ) * harmonicDensity j h ψ x ∂μ_circle) = besselRatio h ∧
    (∫ x, Real.sin ((j : ℝ) * x - ψ) * harmonicDensity j h ψ x ∂μ_circle) = 0 := by
  have hc : Function.Periodic (fun x => Real.cos x * Real.exp (h * Real.cos x))
      (2 * Real.pi) := by
    intro x
    simp [Real.cos_add_two_pi]
  have hs : Function.Periodic (fun x => Real.sin x * Real.exp (h * Real.cos x))
      (2 * Real.pi) := by
    intro x
    simp [Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hzero : (∫ x in (0 : ℝ)..2 * Real.pi, Real.sin x * Real.exp (h * Real.cos x)) = 0 := by
    have he := intervalIntegral.integral_comp_sub_left
      (fun x => Real.sin x * Real.exp (h * Real.cos x)) (2 * Real.pi)
      (a := 0) (b := 2 * Real.pi)
    simp only [sub_self, sub_zero] at he
    simp_rw [Real.sin_sub, Real.cos_sub, Real.sin_two_pi, Real.cos_two_pi, zero_mul, one_mul,
      zero_sub, add_zero, neg_mul, intervalIntegral.integral_neg] at he
    linarith
  simp_rw [harmonicDensity, mul_div_assoc', MeasureTheory.integral_div]
  rw [harmonic_scaling_preserves_circle_integral hc (by
    apply Continuous.intervalIntegrable; fun_prop) hj ψ,
    harmonic_scaling_preserves_circle_integral hs (by
    apply Continuous.intervalIntegrable; fun_prop) hj ψ]
  rw [circle_integral_eq_interval, circle_integral_eq_interval, ← besselI1_eq_circle_integral, hzero]
  simp [besselRatio]

private theorem circleProduct_pair_integral {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (ρ f g : ℝ → ℝ) (hn : ∫ t, ρ t ∂μ_circle = 1) :
    (∫ x, f (x i) * g (x j) * (∏ k, ρ (x k)) ∂circleProduct n) =
      (∫ t, f t * ρ t ∂μ_circle) * (∫ t, g t * ρ t ∂μ_circle) := by
  classical
  let F (k : Fin n) (t : ℝ) := (if k = i then f t else 1) * (if k = j then g t else 1) * ρ t
  have hprod (x : Fin n → ℝ) : (∏ k, F k (x k)) =
      f (x i) * g (x j) * (∏ k, ρ (x k)) := by
    simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  simp_rw [← hprod, circleProduct_integral_prod]
  have hF (k : Fin n) : (∫ t, F k t ∂μ_circle) =
      (if k = i then ∫ t, f t * ρ t ∂μ_circle else 1) *
      (if k = j then ∫ t, g t * ρ t ∂μ_circle else 1) := by
    by_cases hki : k = i
    · subst k
      simp [F, hij]
    · by_cases hkj : k = j <;> simp [F, hki, hkj, hn, hij.symm]
  simp_rw [hF, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

private theorem ordered_sq_eq_pair_sum {n : ℕ} (x : Fin n → ℝ) :
    orderParam x ^ 2 =
      (1 / (n : ℝ)^2) * ∑ i, ∑ j, Real.cos (2 * x i - 2 * x j) := by
  unfold orderParam
  rw [Real.sq_sqrt (by positivity)]
  simp only [nematicCos, nematicSin, mul_pow, one_div, inv_pow, ← mul_add, Real.cos_sub,
    Finset.sum_add_distrib]
  rw [pow_two (∑ j, Real.cos (2 * x j)), pow_two (∑ j, Real.sin (2 * x j))]
  simp only [Finset.sum_mul_sum]

private theorem conditional_nematic_sq {n : ℕ} (h φ : ℝ) :
    (∫ x, orderParam x ^ 2 * (∏ i, harmonicDensity 2 h (2*φ) (x i)) ∂circleProduct n) =
      (1 / (n : ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n,
        if i = j then 1 else besselRatio h ^ 2 := by
  let ρ := harmonicDensity 2 h (2*φ)
  let c := fun t => Real.cos (2*t - 2*φ)
  let s := fun t => Real.sin (2*t - 2*φ)
  have hh := harmonicDensity_integral (by decide : 0 < (2 : ℕ)) h (2*φ)
  have hcs := harmonicDensity_centered_moments (by decide : 0 < (2 : ℕ)) h (2*φ)
  have hi : Integrable (fun x : Fin n → ℝ => ∏ k, ρ (x k)) (circleProduct n) :=
    integrable_density_product (μ := circleProduct n) h _ _ measurable_const measurable_pi_apply
  have hc (i j : Fin n) : Integrable (fun x : Fin n → ℝ =>
      Real.cos (2 * x i - 2 * x j) * (∏ k, ρ (x k))) (circleProduct n) :=
    hi.bdd_mul' (c := 1) ((show Continuous (fun x : Fin n → ℝ => Real.cos (2 * x i - 2 * x j)) by fun_prop).aestronglyMeasurable) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have hpair (i j : Fin n) :
      (∫ x, Real.cos (2 * x i - 2 * x j) * (∏ k, ρ (x k)) ∂circleProduct n) =
        if i = j then 1 else besselRatio h ^ 2 := by
    split_ifs with hij
    · subst j
      simp [circleProduct_integral_prod, ρ, hh]
    · have he (x : Fin n → ℝ) : Real.cos (2 * x i - 2 * x j) =
          c (x i) * c (x j) + s (x i) * s (x j) := by
        rw [show 2 * x i - 2 * x j = (2*x i - 2*φ) - (2*x j - 2*φ) by ring, Real.cos_sub]
      have hcc : Integrable (fun x : Fin n → ℝ => c (x i) * c (x j) *
          (∏ k, ρ (x k))) (circleProduct n) := by
        apply hi.bdd_mul' (c := 1) ((show Continuous (fun x : Fin n → ℝ => c (x i) * c (x j)) by unfold c; fun_prop).aestronglyMeasurable)
        apply Eventually.of_forall
        intro x
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← one_mul (1 : ℝ)]
        exact mul_le_mul (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
          (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (abs_nonneg _) zero_le_one
      have hss : Integrable (fun x : Fin n → ℝ => s (x i) * s (x j) *
          (∏ k, ρ (x k))) (circleProduct n) := by
        apply hi.bdd_mul' (c := 1) ((show Continuous (fun x : Fin n → ℝ => s (x i) * s (x j)) by unfold s; fun_prop).aestronglyMeasurable)
        apply Eventually.of_forall
        intro x
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← one_mul (1 : ℝ)]
        exact mul_le_mul (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
          (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) (abs_nonneg _) zero_le_one
      simp_rw [he, add_mul]
      rw [integral_add hcc hss, circleProduct_pair_integral i j hij _ _ _ hh,
        circleProduct_pair_integral i j hij _ _ _ hh]
      simpa [c, s, ρ, pow_two] using congrArg (fun (p : ℝ × ℝ) => p.1 * p.1 + p.2 * p.2)
        (Prod.ext (by simpa using hcs.1) (by simpa using hcs.2) :
          ((∫ t, c t * ρ t ∂μ_circle), (∫ t, s t * ρ t ∂μ_circle)) = (besselRatio h, 0))
  simp_rw [ordered_sq_eq_pair_sum, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hc i j))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hc i j)]
  exact Finset.sum_congr rfl (fun j _ => hpair i j)

theorem modelB_nematic_order_sq_expectation {n : ℕ} (hn : 0 < n) (h : ℝ) :
    (∫ x, orderParam x ^ 2 * modelB_density h x ∂circleProduct n) =
      besselRatio h ^ 2 + (1 - besselRatio h ^ 2) / (n : ℝ) := by
  let F (x : Fin n → ℝ) (φ : ℝ) := orderParam x ^ 2 * ∏ i, harmonicDensity 2 h (2 * φ) (x i)
  have hi : Integrable (Function.uncurry F) ((circleProduct n).prod μ_circle) := by
    apply (integrable_density_product (μ := (circleProduct n).prod μ_circle) h
      (fun p : (Fin n → ℝ) × ℝ => 2 * p.2) (fun (i : Fin n) p => p.1 i)
      (measurable_const.mul measurable_snd) (fun i => (measurable_pi_apply i).comp measurable_fst)).bdd_mul'
        (c := 1)
    · exact (show Continuous (fun p : (Fin n → ℝ) × ℝ => orderParam p.1 ^ 2) by
        unfold orderParam nematicCos nematicSin
        fun_prop).aestronglyMeasurable
    · apply Eventually.of_forall
      intro p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := orderParam_bounds p.1
      nlinarith
  unfold modelB_density
  simp_rw [← integral_const_mul]
  change (∫ x, (∫ φ, F x φ ∂μ_circle) ∂circleProduct n) = _
  rw [integral_integral_swap hi]
  dsimp only [F]
  simp_rw [conditional_nematic_sq]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have he (i j : Fin n) : (if i = j then 1 else besselRatio h ^ 2) =
      besselRatio h ^ 2 + (if i = j then 1 - besselRatio h ^ 2 else 0) := by
    split_ifs <;> ring
  simp_rw [he, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

theorem modelA_nematic_order_sq_expectation {n : ℕ} (hn : 0 < n) :
    (∫ x, orderParam x ^ 2 * modelA_density x ∂circleProduct n) = 1 / (n : ℝ) := by
  have hratio : besselRatio 0 = 0 := besselRatio_strictMono_range.1
  have he (x : Fin n → ℝ) : modelB_density 0 x = modelA_density x := by
    simp [modelA_density, modelB_density, harmonicDensity, besselI0_zero]
  simpa only [he, hratio, zero_pow (by decide : 2 ≠ 0), zero_add, sub_zero] using
    (modelB_nematic_order_sq_expectation hn 0)

theorem model_nematic_order_sq_limits {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n => ∫ x, orderParam x ^ 2 * modelA_density x ∂circleProduct n) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, orderParam x ^ 2 * modelB_density h x ∂circleProduct n)
      atTop (𝓝 (besselRatio h ^ 2)) ∧ 0 < besselRatio h ^ 2 := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_, ?_⟩
  · apply hi.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [modelA_nematic_order_sq_expectation hn, one_div]
  · have ht := ((hi.const_mul (1 - besselRatio h ^ 2)).const_add (besselRatio h ^ 2))
    rw [mul_zero, add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [modelB_nematic_order_sq_expectation hn, div_eq_mul_inv]
  · have hb := besselRatio_strictMono_range.2.2 (mem_Ici.mpr (le_refl (0 : ℝ)))
      (show h ∈ Ici 0 from hh.le) hh
    rw [besselRatio_strictMono_range.1] at hb
    positivity

section Prior

variable {X : Type*} [Fintype X]

def weightedMass (μ w : X → ℝ) (A : Finset X) : ℝ := ∑ x ∈ A, μ x * w x

def posteriorMass (μ w : X → ℝ) (A : Finset X) : ℝ :=
  weightedMass μ w A / weightedMass μ w Finset.univ

omit [Fintype X] in
private theorem weightedMass_pos {μ w : X → ℝ} (hμ : ∀ x, 0 < μ x)
    (hw : ∀ x, 0 < w x) {A : Finset X} (hA : A.Nonempty) :
    0 < weightedMass μ w A :=
  Finset.sum_pos (fun x _ => mul_pos (hμ x) (hw x)) hA

omit [Fintype X] in
private theorem weightedMass_compare {μ ν w : X → ℝ} {δ : ℝ}
    (hμ : ∀ x, 0 < μ x) (hν : ∀ x, 0 < ν x) (hw : ∀ x, 0 < w x)
    (hd : ∀ x, |Real.log (ν x / μ x)| ≤ δ) (A : Finset X) :
    Real.exp (-δ) * weightedMass μ w A ≤ weightedMass ν w A ∧
    weightedMass ν w A ≤ Real.exp δ * weightedMass μ w A := by
  have h x := abs_le.mp (hd x)
  have hex x : Real.exp (-δ) ≤ Real.exp (Real.log (ν x / μ x)) ∧
      Real.exp (Real.log (ν x / μ x)) ≤ Real.exp δ := ⟨Real.exp_le_exp.mpr (h x).1, Real.exp_le_exp.mpr (h x).2⟩
  unfold weightedMass
  simp only [Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro x _
  · have hx := (hex x).1
    rw [Real.exp_log (div_pos (hν x) (hμ x))] at hx
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (hμ x)).mp hx) (hw x).le
  · have hx := (hex x).2
    rw [Real.exp_log (div_pos (hν x) (hμ x))] at hx
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hμ x)).mp hx) (hw x).le

theorem posterior_ratio_perturbation_bounds {μ ν w : X → ℝ} {δ : ℝ}
    (hμ : ∀ x, 0 < μ x) (hν : ∀ x, 0 < ν x) (hw : ∀ x, 0 < w x)
    (hd : ∀ x, |Real.log (ν x / μ x)| ≤ δ) {A B : Finset X}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    Real.exp (-2 * δ) * (posteriorMass μ w A / posteriorMass μ w B) ≤
      posteriorMass ν w A / posteriorMass ν w B ∧
    posteriorMass ν w A / posteriorMass ν w B ≤
      Real.exp (2 * δ) * (posteriorMass μ w A / posteriorMass μ w B) := by
  have hu : (Finset.univ : Finset X).Nonempty := hA.mono (Finset.subset_univ _)
  have hμu := (weightedMass_pos hμ hw hu).ne'
  have hνu := (weightedMass_pos hν hw hu).ne'
  have hμB := weightedMass_pos hμ hw hB
  have hνB := weightedMass_pos hν hw hB
  have hμA := weightedMass_pos hμ hw hA
  have ha := weightedMass_compare hμ hν hw hd A
  have hb := weightedMass_compare hμ hν hw hd B
  unfold posteriorMass
  rw [div_div_div_cancel_right₀ hμu, div_div_div_cancel_right₀ hνu]
  constructor
  · calc
      _ = (Real.exp (-δ) * weightedMass μ w A) /
          (Real.exp δ * weightedMass μ w B) := by
            rw [mul_div_mul_comm, ← Real.exp_sub]; congr 2 <;> ring
      _ ≤ _ := div_le_div₀ (weightedMass_pos hν hw hA).le ha.1 hνB hb.2
  · calc
      _ ≤ (Real.exp δ * weightedMass μ w A) /
          (Real.exp (-δ) * weightedMass μ w B) :=
        div_le_div₀ (mul_nonneg (Real.exp_pos _).le hμA.le) ha.2
          (mul_pos (Real.exp_pos _) hμB) hb.1
      _ = _ := by rw [mul_div_mul_comm, ← Real.exp_sub]; congr 2 <;> ring

theorem subextensive_prior_perturbation_rate_invariant
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)]
    (μ ν w : ∀ n, Y n → ℝ) (A : ∀ n, Finset (Y n)) (δ : ℕ → ℝ) (r : ℝ)
    (hμ : ∀ n x, 0 < μ n x) (hν : ∀ n x, 0 < ν n x) (hw : ∀ n x, 0 < w n x)
    (hA : ∀ n, (A n).Nonempty) (hd : ∀ n x, |Real.log (ν n x / μ n x)| ≤ δ n)
    (hsmall : Tendsto (fun n => δ n / (n : ℝ)) atTop (𝓝 0))
    (hr : Tendsto (fun n => Real.log (posteriorMass (μ n) (w n) (A n)) / (n : ℝ))
      atTop (𝓝 (-r))) :
    Tendsto (fun n => Real.log (posteriorMass (ν n) (w n) (A n)) / (n : ℝ))
      atTop (𝓝 (-r)) := by
  have hclose n : |Real.log (posteriorMass (ν n) (w n) (A n)) -
      Real.log (posteriorMass (μ n) (w n) (A n))| ≤ 2 * δ n := by
    have hu : (Finset.univ : Finset (Y n)).Nonempty := (hA n).mono (Finset.subset_univ _)
    have hmp : 0 < posteriorMass (μ n) (w n) (A n) :=
      div_pos (weightedMass_pos (hμ n) (hw n) (hA n)) (weightedMass_pos (hμ n) (hw n) hu)
    have hnp : 0 < posteriorMass (ν n) (w n) (A n) :=
      div_pos (weightedMass_pos (hν n) (hw n) (hA n)) (weightedMass_pos (hν n) (hw n) hu)
    have hb := posterior_ratio_perturbation_bounds (hμ n) (hν n) (hw n) (hd n) (hA n) hu
    have hself (q : Y n → ℝ) (hq : ∀ x, 0 < q x) :
        posteriorMass q (w n) Finset.univ = 1 :=
      div_self (weightedMass_pos hq (hw n) hu).ne'
    rw [hself _ (hμ n), hself _ (hν n), div_one, div_one] at hb
    have hlow := Real.log_le_log (mul_pos (Real.exp_pos _) hmp) hb.1
    have hhigh := Real.log_le_log hnp hb.2
    rw [Real.log_mul (Real.exp_ne_zero _) hmp.ne', Real.log_exp] at hlow hhigh
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : Tendsto (fun n => (Real.log (posteriorMass (ν n) (w n) (A n)) -
      Real.log (posteriorMass (μ n) (w n) (A n))) / (n : ℝ)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero (g := fun n => 2 * δ n / (n : ℝ)) (fun _ => abs_nonneg _) (fun n => ?_) ?_
    · change |(_ : ℝ) / (n : ℝ)| ≤ _
      have hn : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
      rw [abs_div, hn]
      exact div_le_div_of_nonneg_right (hclose n) (Nat.cast_nonneg n)
    · simpa [mul_div_assoc] using hsmall.const_mul 2
  convert hr.add he using 1
  · ext n
    rw [← add_div]
    ring
  · ring_nf

end Prior

set_option maxHeartbeats 800000 in
/-- The ordered state is `true` and has likelihood advantage `exp (Δ * n)`.
The perturbed prior puts relative weight `exp (-c * n)` on that state. -/
theorem exponential_prior_perturbation_flips_phase {Δ c : ℝ}
    (hΔ : 0 < Δ) (hc : Δ < c) :
    let μ : Bool → ℝ := fun _ => 1 / 2
    let ν : ℕ → Bool → ℝ := fun n x =>
      (if x then Real.exp (-c * n) else 1) / (1 + Real.exp (-c * n))
    let w : ℕ → Bool → ℝ := fun n x => if x then Real.exp (Δ * n) else 1
    (∀ n x, |Real.log (ν n x / μ x)| ≤ c * n) ∧
    Tendsto (fun n => posteriorMass μ (w n) {true}) atTop (𝓝 1) ∧
    Tendsto (fun n => posteriorMass (ν n) (w n) {true}) atTop (𝓝 0) := by
  let E (n : ℕ) := Real.exp (-c * n)
  let W (n : ℕ) := Real.exp (Δ * n)
  have he (n) : 0 < E n := Real.exp_pos _
  have hw (n) : 0 < W n := Real.exp_pos _
  have hc' := hΔ.trans hc
  have hb (n : ℕ) : E n ≤ 1 := by
    unfold E
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc'.le) (Nat.cast_nonneg n)
  dsimp only
  refine ⟨fun n x => ?_, ?_, ?_⟩
  · change |Real.log (((if x then E n else 1) / (1 + E n)) / (1 / 2))| ≤ c * n
    have hden : 0 < 1 + E n := by linarith [he n]
    have hle (a : ℝ) (ha : a = E n ∨ a = 1) :
        E n ≤ (a / (1 + E n)) / (1 / 2) ∧
        (a / (1 + E n)) / (1 / 2) ≤ 1 / E n := by
      rw [show (a / (1 + E n)) / (1 / 2) = (2 * a) / (1 + E n) by ring,
        le_div_iff₀ hden, div_le_div_iff₀ hden (he n)]
      rcases ha with rfl | rfl
      · constructor <;> nlinarith [mul_nonneg (he n).le (sub_nonneg.mpr (hb n))]
      · constructor <;> nlinarith [mul_nonneg (he n).le (sub_nonneg.mpr (hb n))]
    have hh := hle (if x then E n else 1) (by cases x <;> simp)
    have h₀ := Real.log_le_log (he n) hh.1
    have h₁ := Real.log_le_log ((he n).trans_le hh.1) hh.2
    rw [Real.log_div one_ne_zero (he n).ne', Real.log_one] at h₁
    dsimp [E] at h₀ h₁
    rw [Real.log_exp] at h₀ h₁
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hform (n : ℕ) : posteriorMass (fun _ : Bool => 1 / 2)
        (fun x => if x then W n else 1) {true} = 1 / (1 + Real.exp (-Δ * n)) := by
      simp [posteriorMass, weightedMass, Fintype.sum_bool]
      rw [Real.exp_neg, ← show W n = Real.exp (Δ * n) from rfl]
      field_simp [(hw n).ne']
      <;> ring
    change Tendsto (fun n => posteriorMass (fun _ : Bool => 1 / 2)
      (fun x => if x then W n else 1) {true}) atTop (𝓝 1)
    simp only [hform]
    have hlim : Tendsto (fun n : ℕ => Real.exp (-Δ * n)) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hΔ)
    simpa using (hlim.const_add 1).inv₀ (by norm_num : 1 + (0 : ℝ) ≠ 0)
  · have hform (n : ℕ) : posteriorMass
        (fun x : Bool => (if x then E n else 1) / (1 + E n))
        (fun x => if x then W n else 1) {true} =
        Real.exp ((Δ - c) * n) / (1 + Real.exp ((Δ - c) * n)) := by
      simp [posteriorMass, weightedMass, Fintype.sum_bool]
      rw [show Real.exp ((Δ - c) * (n : ℝ)) = E n * W n by
        dsimp [E, W]
        rw [← Real.exp_add]; congr 1; ring]
      have hd : 0 < 1 + E n := by linarith [he n]
      have ht : 0 < 1 + E n * W n := by linarith [mul_pos (he n) (hw n)]
      field_simp [hd.ne', ht.ne']
      <;> ring
    change Tendsto (fun n => posteriorMass (fun x : Bool => (if x then E n else 1) / (1 + E n))
      (fun x => if x then W n else 1) {true}) _ _
    simp only [hform]
    have hlim : Tendsto (fun n : ℕ => Real.exp ((Δ - c) * n)) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      simpa only [Function.comp_def, ← neg_mul, neg_sub] using
        tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (sub_pos.mpr hc))
    simpa using hlim.div (hlim.const_add 1) (by norm_num : 1 + (0 : ℝ) ≠ 0)


end

end TongWorld
