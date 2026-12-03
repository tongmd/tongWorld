import TongWorld.ConfigurationLawSelection
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Tannery

namespace TongWorld

open MeasureTheory Set Filter
open scoped Topology BigOperators

noncomputable section

def orderParamSq {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  ((1 / (n : ℝ)) * ∑ i, Real.cos (θ i)) ^ 2 +
  ((1 / (n : ℝ)) * ∑ i, Real.sin (θ i)) ^ 2

theorem orderParamSq_mem_Icc {n : ℕ} (θ : Fin n → ℝ) : orderParamSq θ ∈ Icc 0 1 := by
  let φ : Fin n → ℝ := fun i => θ i / 2
  have he : orderParamSq θ = orderParam φ ^ 2 := by
    rw [orderParam, Real.sq_sqrt (by positivity)]
    have ht (i : Fin n) : 2 * (θ i / 2) = θ i := by ring
    simp [orderParamSq, nematicCos, nematicSin, φ, ht]
  rw [he]
  exact ⟨sq_nonneg _, pow_le_one₀ (orderParam_bounds φ).1 (orderParam_bounds φ).2⟩

private theorem continuous_orderParamSq (n : ℕ) : Continuous (@orderParamSq n) := by
  unfold orderParamSq
  fun_prop

def circlePartition (n N : ℕ) (b : ℝ) : ℝ :=
  ∫ θ, (1 + b * orderParamSq θ) ^ N ∂circleProduct n

def circleTiltedExp (n N : ℕ) (b : ℝ) : ℝ :=
  (∫ θ, (orderParamSq θ / (1 + b * orderParamSq θ)) *
    (1 + b * orderParamSq θ) ^ N ∂circleProduct n) / circlePartition n N b

def circleTiltedProb (n N : ℕ) (b : ℝ) (E : Set (Fin n → ℝ)) : ℝ :=
  (∫ θ in E, (1 + b * orderParamSq θ) ^ N ∂circleProduct n) / circlePartition n N b

private theorem circle_weight_integrable (n N : ℕ) (b : ℝ) :
    Integrable (fun θ => (1 + b * orderParamSq θ) ^ N) (circleProduct n) := by
  have hc : Continuous (fun θ : Fin n → ℝ => (1 + b * orderParamSq θ) ^ N) :=
    (continuous_const.add (continuous_const.mul (continuous_orderParamSq n))).pow N
  refine ⟨hc.aestronglyMeasurable, hasFiniteIntegral_of_bounded (C := (1 + |b|) ^ N) ?_⟩
  exact ae_of_all _ fun θ => by
    obtain ⟨h₀, h₁⟩ := orderParamSq_mem_Icc θ
    simp only [Real.norm_eq_abs, abs_pow]
    gcongr
    exact (abs_add_le _ _).trans (by
      rw [abs_one, abs_mul, abs_of_nonneg h₀]
      exact add_le_add_left (mul_le_of_le_one_right (abs_nonneg b) h₁) _)

theorem circlePartition_bounds (n N : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    1 ≤ circlePartition n N b ∧ circlePartition n N b ≤ (1 + b) ^ N := by
  constructor
  · calc
      1 = ∫ _θ, (1 : ℝ) ∂circleProduct n := by simp
      _ ≤ _ := integral_mono (integrable_const _) (circle_weight_integrable n N b) fun θ =>
        one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hb (orderParamSq_mem_Icc θ).1))
  · calc
      circlePartition n N b ≤ ∫ _θ, (1 + b) ^ N ∂circleProduct n :=
        integral_mono (circle_weight_integrable n N b) (integrable_const _) fun θ => by
          obtain ⟨h₀, h₁⟩ := orderParamSq_mem_Icc θ
          exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left h₁ hb]) _
      _ = _ := by simp

private theorem circlePartition_pos (n N : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    0 < circlePartition n N b := zero_lt_one.trans_le (circlePartition_bounds n N hb).1

theorem continuous_log_partition_attenuation_derivative (n N : ℕ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun t => Real.log (circlePartition n N t))
      ((N : ℝ) * circleTiltedExp n N b) b := by
  let F (t : ℝ) (θ : Fin n → ℝ) := (1 + t * orderParamSq θ) ^ N
  let D (t : ℝ) (θ : Fin n → ℝ) :=
    (N : ℝ) * (1 + t * orderParamSq θ) ^ (N - 1) * orderParamSq θ
  have hD : Continuous (D b) := by
    unfold D
    exact (continuous_const.mul
      ((continuous_const.add (continuous_const.mul (continuous_orderParamSq n))).pow _)).mul
      (continuous_orderParamSq n)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := circleProduct n) (F := F) (F' := D)
    (bound := fun _ => (N : ℝ) * (1 + (b + b)) ^ (N - 1)) hb
    (Eventually.of_forall fun t => (circle_weight_integrable n N t).aestronglyMeasurable)
    (circle_weight_integrable n N b) hD.aestronglyMeasurable
    (ae_of_all _ fun θ t ht => by
      obtain ⟨h₀, h₁⟩ := orderParamSq_mem_Icc θ
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have ht₀ : 0 ≤ t := by linarith only [ht.1]
      have ht₁ : t ≤ b + b := by linarith only [ht.2]
      have hbase : 1 + t * orderParamSq θ ≤ 1 + (b + b) := by
        nlinarith only [mul_le_mul_of_nonneg_left h₁ ht₀, ht₁]
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold D; positivity)]
      calc
        D t θ ≤ (N : ℝ) * (1 + (b + b)) ^ (N - 1) * 1 := by
          unfold D
          gcongr
        _ = _ := mul_one _)
    (integrable_const _)
    (ae_of_all _ fun θ t _ => by
      simpa [F, D] using
        ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).mul_const (orderParamSq θ))).pow N)).2
  have hp := (hd.log (circlePartition_pos n N hb.le).ne')
  convert hp using 1
  have he (θ : Fin n → ℝ) : D b θ =
      (N : ℝ) * (orderParamSq θ / (1 + b * orderParamSq θ) * F b θ) := by
    cases N with
    | zero => simp [D]
    | succ k =>
      have := (orderParamSq_mem_Icc θ).1
      simp only [D, Nat.add_sub_cancel, F, pow_succ]
      field_simp
      <;> ring
  simp_rw [he]
  rw [integral_const_mul]
  simp [circleTiltedExp, F, circlePartition, mul_div_assoc]

theorem continuous_log_attenuation_ratio_bound {b s : ℝ} (hb : 0 ≤ b)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    |Real.log ((1 + b * s) / (1 + s))| ≤ |b - 1| := by
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 < 1 + x * s := fun x hx => by positivity
  rw [Real.log_div (hpos b hb).ne' (by positivity)]
  have hlog (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun y => Real.log (1 + y * s)) (s / (1 + x * s)) x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).add
      ((hasDerivAt_id x).mul_const s)).log (hpos x hx).ne'
  have hbound (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) :
      |Real.log (1 + y * s) - Real.log (1 + x * s)| ≤ y - x := by
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope
      (fun y => Real.log (1 + y * s)) (fun t => s / (1 + t * s)) hxy
      (fun t ht => (hlog t (hx.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hlog t (hx.trans ht.1.le))
    have ht₀ := hx.trans ht.1.le
    have he' := (eq_div_iff (sub_pos.mpr hxy).ne').mp he
    rw [← he', abs_mul, abs_of_nonneg (div_nonneg hs₀ (hpos t ht₀).le),
      abs_of_nonneg (sub_nonneg.mpr hxy.le)]
    apply mul_le_of_le_one_left (sub_nonneg.mpr hxy.le)
    exact (div_le_one (hpos t ht₀)).mpr (hs₁.trans (le_add_of_nonneg_right (mul_nonneg ht₀ hs₀)))
  rcases lt_trichotomy b 1 with h | rfl | h
  · rw [abs_of_neg (sub_neg.mpr h), ← abs_sub_comm]
    simpa using hbound b 1 hb h
  · simp
  · rw [abs_of_pos (sub_pos.mpr h)]
    simpa using hbound 1 b (by norm_num) h

theorem continuous_tilted_density_ratio_bound (n N : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (E : Set (Fin n → ℝ)) :
    circleTiltedProb n N b E ≤
      Real.exp (2 * (N : ℝ) * |b - 1|) * circleTiltedProb n N 1 E := by
  let c := Real.exp ((N : ℝ) * |b - 1|)
  have hc : 0 < c := Real.exp_pos _
  have hmono (θ : Fin n → ℝ) :
      (1 + b * orderParamSq θ) ^ N ≤ c * (1 + orderParamSq θ) ^ N ∧
      (1 + orderParamSq θ) ^ N ≤ c * (1 + b * orderParamSq θ) ^ N := by
    obtain ⟨h₀, h₁⟩ := orderParamSq_mem_Icc θ
    have ha : 0 < 1 + b * orderParamSq θ := by positivity
    have hd : 0 < 1 + orderParamSq θ := by positivity
    have hl := abs_le.mp (continuous_log_attenuation_ratio_bound hb h₀ h₁)
    rw [Real.log_div ha.ne' hd.ne'] at hl
    have step (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
        (h : Real.log x - Real.log y ≤ |b - 1|) : x ^ N ≤ c * y ^ N := by
      have h' : (N : ℝ) * Real.log x ≤ (N : ℝ) * |b - 1| + (N : ℝ) * Real.log y := by
        linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N : 0 ≤ (N : ℝ))]
      have hexp := Real.exp_le_exp.mpr h'
      simpa only [Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hx _),
        Real.exp_log (pow_pos hy _)] using hexp
    exact ⟨step _ _ ha hd hl.2, step _ _ hd ha (by linarith only [hl.1])⟩
  have hi := circle_weight_integrable n N b
  have hj : Integrable (fun θ : Fin n → ℝ => (1 + orderParamSq θ) ^ N) (circleProduct n) := by
    simpa using circle_weight_integrable n N 1
  have hp : circlePartition n N 1 ≤ c * circlePartition n N b := by
    unfold circlePartition
    rw [← integral_const_mul]
    simpa using integral_mono hj (hi.const_mul c) fun θ => (hmono θ).2
  have he : (∫ θ in E, (1 + b * orderParamSq θ) ^ N ∂circleProduct n) ≤
      c * (∫ θ in E, (1 + orderParamSq θ) ^ N ∂circleProduct n) := by
    rw [← integral_const_mul]
    exact integral_mono hi.integrableOn (hj.const_mul c).integrableOn fun θ => (hmono θ).1
  have hn : 0 ≤ ∫ θ in E, (1 + orderParamSq θ) ^ N ∂circleProduct n :=
    integral_nonneg fun θ => by have := (orderParamSq_mem_Icc θ).1; positivity
  have hZ := circlePartition_pos n N hb
  have hZ₁ := circlePartition_pos n N (by norm_num : (0 : ℝ) ≤ 1)
  have hex : Real.exp (2 * (N : ℝ) * |b - 1|) = c * c := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [circleTiltedProb, circleTiltedProb, hex]
  simp only [one_mul]
  calc
    _ ≤ (c * ∫ θ in E, (1 + orderParamSq θ) ^ N ∂circleProduct n) /
        circlePartition n N b := div_le_div_of_nonneg_right he hZ.le
    _ ≤ _ := by
      rw [mul_div_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc.le
      rw [← mul_div_assoc, div_le_div_iff₀ hZ hZ₁]
      convert mul_le_mul_of_nonneg_left hp hn using 1 <;> ring

private theorem attenuation_pos (j : ℕ) (σ : ℝ) : 0 < attenuation j σ := Real.exp_pos _

private theorem attenuation_le_one (j : ℕ) (σ : ℝ) : attenuation j σ ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private theorem attenuation_antitone (σ : ℝ) : Antitone fun j => attenuation j σ := by
  intro i j hij
  apply Real.exp_le_exp.mpr
  have h : (i : ℝ) ≤ j := by exact_mod_cast hij
  nlinarith only [mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg i) h 2) (sq_nonneg σ)]

private theorem attenuation_distance {j : ℕ} {σ b : ℝ}
    (hb : b ∈ Icc (attenuation j σ) 1) :
    |b - 1| ≤ (j : ℝ)^2 * σ^2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr hb.2)]
  have he := hb.1
  unfold attenuation at he
  linarith only [he, Real.add_one_le_exp (-((j : ℝ)^2 * σ^2))]

/-- Concentration for the unattenuated continuous ensemble at exponential speed. -/
def CircleExponentialConcentration (γ m : ℝ) : Prop :=
  ∀ δ > 0, ∃ r > 0, ∀ᶠ n : ℕ in atTop,
    circleTiltedProb n ⌊γ * n⌋₊ 1 {θ | δ ≤ |orderParamSq θ - m^2|} ≤ Real.exp (-r * n)

theorem circle_concentration_radius_bound {γ m : ℝ} (hconc : CircleExponentialConcentration γ m) :
    m^2 ≤ 1 := by
  by_contra! hm
  obtain ⟨r, hr, h⟩ := hconc (m^2-1) (sub_pos.mpr hm)
  have hE (n : ℕ) : {θ : Fin n → ℝ | m^2-1 ≤ |orderParamSq θ-m^2|} = univ := by
    apply eq_univ_of_forall
    intro θ
    have hs := (orderParamSq_mem_Icc θ).2
    change m^2-1 ≤ |orderParamSq θ-m^2|
    rw [abs_of_nonpos (sub_nonpos.mpr (hs.trans hm.le))]
    linarith only [hs]
  obtain ⟨n, hn, hn₀⟩ := (h.and (eventually_gt_atTop (0 : ℕ))).exists
  rw [hE, circleTiltedProb, setIntegral_univ] at hn
  change circlePartition n ⌊γ * n⌋₊ 1 / circlePartition n ⌊γ * n⌋₊ 1 ≤ _ at hn
  rw [div_self (circlePartition_pos n ⌊γ * n⌋₊ (by norm_num)).ne'] at hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn₀
  exact (not_le_of_gt (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hr) hp))) hn

private theorem circle_tilted_error (n N : ℕ) {b m δ : ℝ} (hb : 0 ≤ b)
    (hm : m ^ 2 ≤ 1) (hδ : 0 ≤ δ) :
    |circleTiltedExp n N b - m^2 / (1 + m^2)| ≤
      δ + |b - 1| + circleTiltedProb n N b {θ | δ ≤ |orderParamSq θ - m^2|} := by
  let w (θ : Fin n → ℝ) := (1 + b * orderParamSq θ) ^ N
  let q (θ : Fin n → ℝ) := orderParamSq θ / (1 + b * orderParamSq θ)
  let a := m^2 / (1 + m^2)
  let E : Set (Fin n → ℝ) := {θ | δ ≤ |orderParamSq θ - m^2|}
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (((continuous_orderParamSq n).sub continuous_const).abs.measurable)
  have hp (θ : Fin n → ℝ) : 0 < 1 + b * orderParamSq θ := by
    have := (orderParamSq_mem_Icc θ).1
    positivity
  have hw (θ : Fin n → ℝ) : 0 ≤ w θ := (pow_pos (hp θ) _).le
  have hq (θ : Fin n → ℝ) : 0 ≤ q θ ∧ q θ ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := orderParamSq_mem_Icc θ
    exact ⟨div_nonneg h₀ (hp θ).le,
      (div_le_one (hp θ)).mpr (h₁.trans (le_add_of_nonneg_right (mul_nonneg hb h₀)))⟩
  have ha : 0 ≤ a ∧ a ≤ 1 :=
    ⟨by unfold a; positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hd (θ : Fin n → ℝ) : |q θ - a| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [(hq θ).1, ha.2], by linarith [(hq θ).2, ha.1]⟩
  have hclose (θ : Fin n → ℝ) (hθ : θ ∈ Eᶜ) : |q θ - a| ≤ δ + |b - 1| := by
    obtain ⟨h₀, h₁⟩ := orderParamSq_mem_Icc θ
    have hθ' : |orderParamSq θ - m^2| ≤ δ := le_of_lt (lt_of_not_ge hθ)
    have hN : 1 ≤ (1 + b * orderParamSq θ) * (1 + m^2) :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (mul_nonneg hb h₀))
        (le_add_of_nonneg_right (sq_nonneg m))
    have hEq : q θ - a =
        ((orderParamSq θ - m^2) + (1-b) * orderParamSq θ * m^2) /
          ((1 + b * orderParamSq θ) * (1 + m^2)) := by
      unfold q a
      field_simp [(hp θ).ne']
      <;> ring
    rw [hEq, abs_div, abs_of_pos (zero_lt_one.trans_le hN)]
    apply (div_le_iff₀ (zero_lt_one.trans_le hN)).mpr
    calc
      _ ≤ |orderParamSq θ - m^2| + |(1-b) * orderParamSq θ * m^2| := abs_add_le _ _
      _ ≤ δ + |b - 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h₀, abs_of_nonneg (sq_nonneg m), abs_sub_comm 1]
        gcongr
        exact (mul_le_of_le_one_right (by positivity) hm).trans
          (mul_le_of_le_one_right (abs_nonneg _) h₁)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hN
  have hwi : Integrable w (circleProduct n) := circle_weight_integrable n N b
  have hqc : Continuous q :=
    (continuous_orderParamSq n).div
      (continuous_const.add (continuous_const.mul (continuous_orderParamSq n))) fun x => (hp x).ne'
  have hqi : Integrable (fun θ => q θ * w θ) (circleProduct n) := by
    apply hwi.mono' (hqc.aestronglyMeasurable.mul hwi.aestronglyMeasurable)
    exact ae_of_all _ fun θ => by
      change |q θ * w θ| ≤ w θ
      rw [abs_of_nonneg (mul_nonneg (hq θ).1 (hw θ))]
      exact mul_le_of_le_one_left (hw θ) (hq θ).2
  have hf : Integrable (fun θ => (q θ - a) * w θ) (circleProduct n) := by
    simp_rw [sub_mul]
    exact hqi.sub (hwi.const_mul a)
  have hZ := circlePartition_pos n N hb
  change |(∫ θ, q θ * w θ ∂circleProduct n) / circlePartition n N b - a| ≤ _
  have hsub (z : ℝ) : z / circlePartition n N b - a =
      (z - a * circlePartition n N b) / circlePartition n N b := by
    field_simp [hZ.ne']
    <;> ring
  rw [hsub]
  change |((∫ θ, q θ * w θ ∂circleProduct n) - a * (∫ θ, w θ ∂circleProduct n)) /
    circlePartition n N b| ≤ _
  rw [← integral_const_mul]
  change |((∫ θ, q θ * w θ ∂circleProduct n) - ∫ θ, a * w θ ∂circleProduct n) /
    circlePartition n N b| ≤ _
  rw [← integral_sub hqi (hwi.const_mul a), abs_div, abs_of_pos hZ]
  simp_rw [← sub_mul]
  refine (div_le_div_of_nonneg_right abs_integral_le_integral_abs hZ.le).trans ?_
  have hbound : ∫ θ, |(q θ - a) * w θ| ∂circleProduct n ≤
      (∫ θ in E, w θ ∂circleProduct n) + (δ + |b - 1|) * circlePartition n N b := by
    rw [← integral_add_compl hE hf.abs]
    change _ ≤ (∫ θ in E, w θ ∂circleProduct n) +
      (δ + |b - 1|) * (∫ θ, w θ ∂circleProduct n)
    rw [← integral_const_mul]
    apply add_le_add
    · apply setIntegral_mono_on hf.abs.integrableOn hwi.integrableOn hE
      intro θ _
      rw [abs_mul, abs_of_nonneg (hw θ)]
      exact mul_le_of_le_one_left (hw θ) (hd θ)
    · refine (setIntegral_mono_on hf.abs.integrableOn (hwi.const_mul (δ + |b - 1|)).integrableOn
        hE.compl fun θ hθ => ?_).trans ?_
      · rw [abs_mul, abs_of_nonneg (hw θ)]
        exact mul_le_mul_of_nonneg_right (hclose θ hθ) (hw θ)
      · exact setIntegral_le_integral (hwi.const_mul _)
          (ae_of_all _ fun θ => mul_nonneg (by positivity) (hw θ))
  refine (div_le_div_of_nonneg_right hbound hZ.le).trans_eq ?_
  rw [add_div, mul_div_cancel_right₀ _ hZ.ne', add_comm]
  simp only [circleTiltedProb, E, w]

set_option maxHeartbeats 1000000 in
theorem continuous_uniform_tilted_convergence {γ m : ℝ} (hγ : 0 < γ)
    (hconc : CircleExponentialConcentration γ m) (j : ℕ) (σ : ℕ → ℝ)
    (hσ : Tendsto σ atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ b ∈ Icc (attenuation j (σ n)) 1,
      |circleTiltedExp n ⌊γ * n⌋₊ b - m^2 / (1 + m^2)| < ε := by
  intro ε hε
  have hm := circle_concentration_radius_bound hconc
  obtain ⟨r, hr, hconc⟩ := hconc (ε / 3) (by positivity)
  have hs : Tendsto (fun n => (j : ℝ)^2 * σ n ^ 2) atTop (𝓝 0) := by
    simpa using (hσ.pow 2).const_mul ((j : ℝ)^2)
  have he : Tendsto (fun n : ℕ => Real.exp (-(r/2) * n)) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (show -(r/2) < 0 by linarith))
  filter_upwards [hconc, (tendsto_order.mp hs).2 _ (show 0 < ε/3 by positivity),
    (tendsto_order.mp hs).2 _ (show 0 < r/(4*γ) by positivity),
    (tendsto_order.mp he).2 _ (show 0 < ε/3 by positivity)] with n hn hnε hnr hne b hb
  have hb₀ := (attenuation_pos j (σ n)).le.trans hb.1
  have hdist := attenuation_distance hb
  have hfloor : (⌊γ * (n : ℝ)⌋₊ : ℝ) ≤ γ * n := Nat.floor_le (by positivity)
  have hR : 2 * (⌊γ * (n : ℝ)⌋₊ : ℝ) * |b-1| ≤ r/2 * n := by
    calc
      _ ≤ 2 * (γ * n) * ((j : ℝ)^2 * σ n ^ 2) := by gcongr
      _ ≤ 2 * (γ * n) * (r/(4*γ)) := by gcongr
      _ = _ := by field_simp; ring
  have hprob := continuous_tilted_density_ratio_bound n ⌊γ * n⌋₊ hb₀
    {θ | ε/3 ≤ |orderParamSq θ - m^2|}
  have hsmall : circleTiltedProb n ⌊γ * n⌋₊ b {θ | ε/3 ≤ |orderParamSq θ - m^2|}
      < ε/3 := by
    refine (hprob.trans (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le)).trans_lt ?_
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [hR])).trans_lt hne
  have herr := circle_tilted_error n ⌊γ * n⌋₊ hb₀ hm (show 0 ≤ ε/3 by positivity)
  exact herr.trans_lt (by linarith only [hsmall, hdist, hnε])

theorem continuous_joint_noise_size_three_regimes {γ m : ℝ} (hγ : 0 < γ)
    (hm : 0 < m) {j : ℕ} (hj : 1 < j)
    (σ : ℕ → ℝ) (hσ : Tendsto σ atTop (𝓝 0))
    (hconc : CircleExponentialConcentration γ m) :
    let R := fun n => Real.log
      (circlePartition n ⌊γ * n⌋₊ (attenuation 1 (σ n)) /
        circlePartition n ⌊γ * n⌋₊ (attenuation j (σ n)))
    let scale := fun n : ℕ => (n : ℝ) * σ n ^ 2
    (Tendsto scale atTop (𝓝 0) → Tendsto R atTop (𝓝 0)) ∧
    (∀ c, Tendsto scale atTop (𝓝 c) →
      Tendsto R atTop (𝓝 (c * ((j : ℝ)^2 - 1) * γ * m^2 / (1 + m^2)))) ∧
    (Tendsto scale atTop atTop → Tendsto R atTop atTop) := by
  classical
  have hunif := continuous_uniform_tilted_convergence hγ hconc j σ hσ
  let N (n : ℕ) : ℕ := ⌊γ * (n : ℝ)⌋₊
  let a (n : ℕ) := attenuation j (σ n)
  let b (n : ℕ) := attenuation 1 (σ n)
  let Q n := circleTiltedExp n (N n)
  let L n t := Real.log (circlePartition n (N n) t)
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
        continuous_log_partition_attenuation_derivative n (N n)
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
    exact ⟨M, fun n hn => by simpa [Real.dist_eq] using hM n hn (t n) ⟨(ht n).1, (ht n).2.trans (attenuation_le_one 1 _)⟩⟩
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
      (circlePartition n (N n) (b n) /
        circlePartition n (N n) (a n))) =ᶠ[atTop]
      (fun n : ℕ => (n : ℝ) * σ n^2 * (dp (u n) * ((N n : ℝ) / n) * Q n (t n))) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [Real.log_div (circlePartition_pos n (N n) ((ha n).le.trans (hab n))).ne' (circlePartition_pos n (N n) (ha n).le).ne']
    change L n (b n) - L n (a n) = _
    rw [hte n, hgap n]
    field_simp [show (n : ℝ) ≠ 0 by positivity]
    <;> ring
  dsimp only
  have hfinite (c : ℝ) (hc : Tendsto (fun n : ℕ => (n : ℝ) * σ n^2) atTop (𝓝 c)) :
      Tendsto (fun n => Real.log (circlePartition n (N n) (b n) /
        circlePartition n (N n) (a n))) atTop (𝓝 (c * ((j : ℝ)^2 - 1) * γ * m^2 / (1 + m^2))) := by
    convert (hc.mul hco).congr' hform.symm using 1
    ring
  refine ⟨fun h => by simpa using hfinite 0 h, hfinite, fun h => ?_⟩
  have hp : 0 < (((j : ℝ)^2 - 1) * γ) * (m^2 / (1+m^2)) := by
    have hj' : (1 : ℝ) < j := by exact_mod_cast hj
    exact mul_pos (mul_pos (by nlinarith) hγ) (by positivity)
  exact (h.atTop_mul_pos hp hco).congr' hform.symm

def circlePosteriorOdds (n N J : ℕ) (σ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (J-1),
    circlePartition n N (attenuation (k+2) σ) / circlePartition n N (attenuation 1 σ)

def circleFirstPosterior (n N J : ℕ) (σ : ℝ) : ℝ :=
  (1 + circlePosteriorOdds n N J σ)⁻¹

private theorem circle_odds_nonneg (n N j : ℕ) (σ : ℝ) :
    0 ≤ circlePartition n N (attenuation j σ) / circlePartition n N (attenuation 1 σ) :=
  div_nonneg (circlePartition_pos n N (attenuation_pos j σ).le).le
    (circlePartition_pos n N (attenuation_pos 1 σ).le).le

theorem uv_cutoff_exponential_overwhelm (N J : ℕ → ℕ) (σ : ℕ → ℝ)
    (hJ : Tendsto (fun n => (J n : ℝ) / (2 : ℝ) ^ N n) atTop atTop) :
    Tendsto (fun n => circleFirstPosterior n (N n) (J n) (σ n)) atTop (𝓝 0) := by
  have hbound (n : ℕ) : (J n : ℝ) / (2 : ℝ) ^ N n ≤
      1 + circlePosteriorOdds n (N n) (J n) (σ n) := by
    let q := (2 : ℝ) ^ N n
    have hq : 0 < q := by unfold q; positivity
    have hq₁ : 1 ≤ q := one_le_pow₀ (by norm_num)
    have hz := circlePartition_bounds n (N n) (attenuation_pos 1 (σ n)).le
    have hz' : circlePartition n (N n) (attenuation 1 (σ n)) ≤ q :=
      hz.2.trans (pow_le_pow_left₀ (by have := attenuation_pos 1 (σ n); positivity)
        (by linarith [attenuation_le_one 1 (σ n)]) _)
    have hsum : ((J n - 1 : ℕ) : ℝ) / q ≤ circlePosteriorOdds n (N n) (J n) (σ n) := by
      unfold circlePosteriorOdds
      calc
        _ = ∑ _k ∈ Finset.range (J n-1), 1 / q := by simp [div_eq_mul_inv]
        _ ≤ _ := Finset.sum_le_sum fun k _ => by
          apply (div_le_div_iff₀ hq (zero_lt_one.trans_le hz.1)).mpr
          simpa using hz'.trans (le_mul_of_one_le_left hq.le
            (circlePartition_bounds n (N n) (attenuation_pos (k+2) (σ n)).le).1)
    apply (le_trans ?_ (add_le_add_left hsum 1))
    change (J n : ℝ) / q ≤ 1 + ((J n - 1 : ℕ) : ℝ) / q
    rw [div_le_iff₀ hq, add_mul, one_mul, div_mul_cancel₀ _ hq.ne']
    by_cases hj : 1 ≤ J n
    · push_cast [Nat.cast_sub hj]
      linarith only [hq₁]
    · have hj' : J n = 0 := by omega
      simp [hj', hq.le]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono hbound hJ)

private theorem circle_partition_comparison (n N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    circlePartition n N a ≤ circlePartition n N b ∧
    circlePartition n N b ≤ Real.exp ((N : ℝ)*(b-a)) * circlePartition n N a := by
  have hi (t : ℝ) := circle_weight_integrable n N t
  constructor
  · apply integral_mono (hi a) (hi b)
    intro θ
    obtain ⟨h₀, _⟩ := orderParamSq_mem_Icc θ
    exact pow_le_pow_left₀ (by positivity) (by gcongr) _
  · unfold circlePartition
    rw [← integral_const_mul]
    apply integral_mono (hi b) ((hi a).const_mul _)
    intro θ
    obtain ⟨h₀, h₁⟩ := orderParamSq_mem_Icc θ
    have hbase : 1 + b * orderParamSq θ ≤ Real.exp (b-a) * (1+a*orderParamSq θ) := by
      calc
        _ ≤ (1+(b-a))*(1+a*orderParamSq θ) := by
          nlinarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hab),
            mul_nonneg (sub_nonneg.mpr hab) (mul_nonneg ha h₀)]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          simpa [add_comm] using Real.add_one_le_exp (b-a)) (by positivity)
    have h := pow_le_pow_left₀ (show 0 ≤ 1 + b * orderParamSq θ by
      have hb := ha.trans hab
      positivity) hbase N
    rwa [mul_pow, ← Real.exp_nat_mul] at h

theorem uv_cutoff_subcritical_noise_vanishes (J : ℕ → ℕ) (σ : ℕ → ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (hs : Tendsto (fun n : ℕ => (n : ℝ) * σ n ^ 2) atTop (𝓝 0))
    (hJ : Tendsto J atTop atTop) :
    Tendsto (fun n => circleFirstPosterior n ⌊γ * n⌋₊ (J n) (σ n)) atTop (𝓝 0) := by
  let z (n j : ℕ) := circlePartition n ⌊γ * n⌋₊ (attenuation j (σ n))
  have hpos (n j : ℕ) : 0 < z n j := circlePartition_pos _ _ (attenuation_pos j _).le
  have hratio (k : ℕ) : Tendsto (fun n => z n (k+2) / z n 1) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ => Real.exp (-(γ * ((k+2 : ℕ) : ℝ)^2) * ((n : ℝ)*σ n ^ 2)))
        atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
        (hs.const_mul (-(γ * ((k+2 : ℕ) : ℝ)^2)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds ?_ ?_
    · intro n
      let a := attenuation (k+2) (σ n)
      let b := attenuation 1 (σ n)
      have hab : a ≤ b := attenuation_antitone _ (by omega)
      have hb : b ≤ 1 := attenuation_le_one 1 (σ n)
      have hdist := attenuation_distance (b := a) (j := k+2) (σ := σ n)
        ⟨le_rfl, hab.trans hb⟩
      rw [abs_of_nonpos (sub_nonpos.mpr (hab.trans hb))] at hdist
      have hh : (⌊γ * (n : ℝ)⌋₊ : ℝ) * (b-a) ≤ γ * n * (((k+2 : ℕ) : ℝ)^2 * σ n^2) := by
        exact mul_le_mul (Nat.floor_le (show 0 ≤ γ * (n : ℝ) by positivity))
          (by linarith only [hdist, hb]) (sub_nonneg.mpr hab) (by positivity)
      have hp := (circle_partition_comparison n ⌊γ * n⌋₊ (attenuation_pos (k+2) _).le hab).2
      have hm : Real.exp (-(γ * ((k+2 : ℕ) : ℝ)^2) * ((n : ℝ)*σ n ^ 2)) ≤
          Real.exp (-(⌊γ * (n : ℝ)⌋₊ : ℝ) * (b-a)) := by
        apply Real.exp_le_exp.mpr
        linarith only [hh]
      refine hm.trans ?_
      apply (le_div_iff₀ (hpos n 1)).mpr
      calc
        _ ≤ Real.exp (-(⌊γ * (n : ℝ)⌋₊ : ℝ) * (b-a)) *
            (Real.exp ((⌊γ * (n : ℝ)⌋₊ : ℝ) * (b-a)) * z n (k+2)) :=
          mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
        _ = _ := by rw [← mul_assoc, ← Real.exp_add]; simp
    · intro n
      exact (div_le_one (hpos n 1)).mpr
        (circle_partition_comparison n ⌊γ * n⌋₊ (attenuation_pos (k+2) _).le
          (attenuation_antitone _ (by omega : 1 ≤ k+2))).1
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop.mpr
  intro R
  obtain ⟨K, hK⟩ := exists_nat_ge R
  have hsum : Tendsto (fun n => ∑ k ∈ Finset.range K, z n (k+2) / z n 1) atTop (𝓝 (K : ℝ)) := by
    simpa using tendsto_finset_sum (Finset.range K) (fun k _ => hratio k)
  filter_upwards [(tendsto_order.mp hsum).1 (R-1) (by linarith only [hK]),
    (tendsto_atTop.mp hJ) (K+1)] with n hn hj
  have hle : (∑ k ∈ Finset.range K, z n (k+2) / z n 1) ≤
      circlePosteriorOdds n ⌊γ * n⌋₊ (J n) (σ n) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun k _ _ => circle_odds_nonneg n _ _ _)
  linarith only [hn, hle]

private theorem circle_odds_split_bound (n N : ℕ) {a b m : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hm : 0 < m) :
    circlePartition n N a / circlePartition n N b ≤
      Real.exp (-(m^2 / 4) * (N : ℝ) * (b-a)) +
      circleTiltedProb n N b {θ | m^2/2 ≤ |orderParamSq θ - m^2|} := by
  let E : Set (Fin n → ℝ) := {θ | m^2/2 ≤ |orderParamSq θ - m^2|}
  let w (t : ℝ) (θ : Fin n → ℝ) := (1 + t * orderParamSq θ) ^ N
  let X := Real.exp (-(m^2 / 4) * (N : ℝ) * (b-a))
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (((continuous_orderParamSq n).sub continuous_const).abs.measurable)
  have hi t : Integrable (w t) (circleProduct n) := circle_weight_integrable n N t
  have hb₀ := ha.trans hab
  have hle (θ : Fin n → ℝ) : w a θ ≤ w b θ := by
    obtain ⟨h₀, _⟩ := orderParamSq_mem_Icc θ
    exact pow_le_pow_left₀ (by positivity) (by gcongr) _
  have hgood (θ : Fin n → ℝ) (hθ : θ ∈ Eᶜ) : w a θ ≤ X * w b θ := by
    obtain ⟨h₀,h₁⟩ := orderParamSq_mem_Icc θ
    have hs : m^2/2 ≤ orderParamSq θ := by
      have ht : |orderParamSq θ - m^2| < m^2/2 := lt_of_not_ge hθ
      linarith only [(abs_lt.mp ht).1]
    have hden : 0 < 1 + b * orderParamSq θ := by positivity
    have hden' : 1 + b * orderParamSq θ ≤ 2 := by
      nlinarith only [mul_le_mul hb h₁ h₀ (zero_le_one : 0 ≤ (1 : ℝ))]
    have hq : m^2/4 ≤ orderParamSq θ / (1 + b * orderParamSq θ) := by
      apply (le_div_iff₀ hden).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hden' (show 0 ≤ m^2/4 by positivity), hs]
    have hr : (1+a*orderParamSq θ)/(1+b*orderParamSq θ) ≤ Real.exp (-(m^2/4)*(b-a)) := by
      calc
        _ = 1 - (orderParamSq θ / (1+b*orderParamSq θ)) * (b-a) := by
          field_simp [hden.ne']; ring
        _ ≤ 1 + (-(m^2/4)*(b-a)) := by
          linarith only [mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hab)]
        _ ≤ _ := by linarith only [Real.add_one_le_exp (-(m^2/4)*(b-a))]
    have hh := pow_le_pow_left₀ (show 0 ≤ (1+a*orderParamSq θ)/(1+b*orderParamSq θ) by positivity) hr N
    rw [div_pow, ← Real.exp_nat_mul] at hh
    have he : (N : ℝ) * (-(m^2/4)*(b-a)) = -(m^2/4)*(N : ℝ)*(b-a) := by ring
    rw [he] at hh
    exact (div_le_iff₀ (pow_pos hden N)).mp hh
  have hZ := circlePartition_pos n N hb₀
  have hmain : circlePartition n N a ≤
      (∫ θ in E, w b θ ∂circleProduct n) + X * circlePartition n N b := by
    change (∫ θ, w a θ ∂circleProduct n) ≤
      (∫ θ in E, w b θ ∂circleProduct n) + X * (∫ θ, w b θ ∂circleProduct n)
    rw [← integral_add_compl hE (hi a), ← integral_const_mul]
    exact add_le_add (setIntegral_mono_on (hi a).integrableOn (hi b).integrableOn hE (fun θ _ => hle θ))
      ((setIntegral_mono_on (hi a).integrableOn ((hi b).const_mul X).integrableOn hE.compl hgood).trans
        (setIntegral_le_integral ((hi b).const_mul X) (ae_of_all _ fun θ => by
          have := (orderParamSq_mem_Icc θ).1
          unfold X w
          positivity)))
  refine (div_le_div_of_nonneg_right hmain hZ.le).trans_eq ?_
  rw [add_div, mul_div_cancel_right₀ _ hZ.ne', add_comm]
  rfl

private theorem attenuation_gap_lower {j : ℕ} (hj : 1 ≤ j) {σ : ℝ} (hσ : σ^2 ≤ 1/2) :
    min (((j : ℝ)^2-1)*σ^2) 1 / 4 ≤ attenuation 1 σ - attenuation j σ := by
  let x := ((j : ℝ)^2-1)*σ^2
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hx : 0 ≤ x := mul_nonneg (by nlinarith only [hj']) (sq_nonneg σ)
  have hq : 1/2 ≤ Real.exp (-σ^2) := by linarith only [Real.add_one_le_exp (-σ^2), hσ]
  have he : attenuation 1 σ - attenuation j σ = Real.exp (-σ^2) * (1-Real.exp (-x)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    unfold attenuation x
    norm_num
    congr 2
    ring
  have hx' : min x 1 / 2 ≤ 1-Real.exp (-x) := by
    have hp : 0 < 1+x := by positivity
    have h := (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hp
      (by simpa [add_comm] using Real.add_one_le_exp x))
    rw [one_div, one_div, ← Real.exp_neg] at h
    apply le_trans ?_ (sub_le_sub_left h 1)
    rw [le_sub_iff_add_le]
    by_cases hh : x ≤ 1
    · rw [min_eq_left hh]
      have ht : (x/2 + (1+x)⁻¹) * (1+x) ≤ 1 * (1+x) := by
        rw [add_mul, inv_mul_cancel₀ hp.ne']
        nlinarith only [mul_le_mul_of_nonneg_left hh hx]
      exact le_of_mul_le_mul_right ht hp
    · rw [min_eq_right (le_of_not_ge hh)]
      have ht : (1/2 + (1+x)⁻¹) * (1+x) ≤ 1 * (1+x) := by
        rw [add_mul, inv_mul_cancel₀ hp.ne']
        linarith only [le_of_not_ge hh]
      exact le_of_mul_le_mul_right ht hp
  rw [he]
  have hm : 0 ≤ min x 1 / 2 := by positivity
  nlinarith only [mul_le_mul hq hx' hm (Real.exp_pos (-σ^2)).le]

private theorem cutoff_exp_error_tendsto (J : ℕ → ℕ)
    (hJ : Tendsto (fun n : ℕ => Real.log (J n) / n) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => (J n : ℝ) * Real.exp (-a*n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => Real.exp (-(a/2)*n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith))
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ he
  filter_upwards [(tendsto_order.mp hJ).2 (a/2) (by positivity), eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  by_cases h : J n = 0
  · simp [h, (Real.exp_pos _).le]
  · have hp : 0 < (J n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [← Real.exp_log hp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := (div_lt_iff₀ (show (0 : ℝ) < n by exact_mod_cast hn₀)).mp hn
    linarith only [hh]

theorem circle_theta_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℕ => Real.exp (-a * (((k : ℝ)+2)^2-1))) := by
  have hgeom := summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hgeom
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hk : (k : ℝ) ≤ ((k : ℝ)+2)^2-1 := by
    nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  simpa only [mul_comm] using mul_le_mul_of_nonpos_left hk (neg_nonpos.mpr ha.le)

set_option maxHeartbeats 1200000 in
theorem uv_cutoff_critical_window_theta_bound (J : ℕ → ℕ) (σ : ℕ → ℝ) {γ m c : ℝ}
    (hγ : 0 < γ) (hm : 0 < m) (hc : 0 < c)
    (hconc : CircleExponentialConcentration γ m) (hσ : Tendsto σ atTop (𝓝 0))
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * σ n ^ 2) atTop (𝓝 c))
    (hJ : Tendsto J atTop atTop)
    (hlogJ : Tendsto (fun n : ℕ => Real.log (J n) / n) atTop (𝓝 0)) :
    let α := γ * m^2 / (1+m^2)
    Tendsto (fun n => circlePosteriorOdds n ⌊γ * n⌋₊ (J n) (σ n)) atTop
      (𝓝 (∑' k : ℕ, Real.exp (-c * α * (((k : ℝ)+2)^2-1)))) := by
  let α := γ * m^2 / (1+m^2)
  let N (n : ℕ) : ℕ := ⌊γ * (n : ℝ)⌋₊
  let w (n k : ℕ) := circlePartition n (N n) (attenuation (k+2) (σ n)) /
    circlePartition n (N n) (attenuation 1 (σ n))
  let limit (k : ℕ) := Real.exp (-c * α * (((k : ℝ)+2)^2-1))
  let A := (m^2/4) * (γ/2) * (1/4) * min (c/2) 1
  have hA : 0 < A := by unfold A; positivity
  let major (k : ℕ) := Real.exp (-A * (((k : ℝ)+2)^2-1))
  obtain ⟨r, hr, hconc'⟩ := hconc (m^2/2) (by positivity)
  let err (n : ℕ) := Real.exp (-A*n) + Real.exp (-(r/2)*n)
  have hN : ∀ᶠ n : ℕ in atTop, γ/2 * (n : ℝ) ≤ (N n : ℝ) := by
    have h := (tendsto_atTop.mp (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)) 2
    filter_upwards [h] with n hn
    have hf := Nat.lt_floor_add_one (γ * (n : ℝ))
    dsimp [N]
    linarith only [hf, hn]
  have htail : ∀ᶠ n in atTop, ∀ k, w n k ≤ major k + err n := by
    have hsmall : Tendsto (fun n => σ n ^ 2) atTop (𝓝 0) := by simpa using hσ.pow 2
    filter_upwards [hN, hconc', (tendsto_order.mp hs).1 (c/2) (by linarith),
      (tendsto_order.mp hsmall).2 (min (1/2) (r/(4*γ))) (by positivity)] with n hNn hcn hsn hsm k
    let a := attenuation (k+2) (σ n)
    let b := attenuation 1 (σ n)
    let d := ((k:ℝ)+2)^2-1
    have hd : 0 ≤ d := by dsimp [d]; nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    have hab : a ≤ b := attenuation_antitone _ (by omega)
    have hb := attenuation_le_one 1 (σ n)
    have ha := (attenuation_pos (k+2) (σ n)).le
    have hbn := (attenuation_pos 1 (σ n)).le
    have hbnd : |b-1| ≤ σ n ^ 2 := by
      simpa [b] using attenuation_distance (b := b) (j := 1) (σ := σ n) ⟨le_rfl, hb⟩
    have hfloor : (N n : ℝ) ≤ γ * n := Nat.floor_le (by positivity)
    have hp := continuous_tilted_density_ratio_bound n (N n) hbn
      {θ | m^2/2 ≤ |orderParamSq θ - m^2|}
    have hp' : circleTiltedProb n (N n) b {θ | m^2/2 ≤ |orderParamSq θ - m^2|} ≤
        Real.exp (-(r/2)*n) := by
      refine (hp.trans (mul_le_mul_of_nonneg_left hcn (Real.exp_pos _).le)).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hM : 2 * (N n : ℝ) * |b-1| ≤ 2 * (γ*n) * (r/(4*γ)) := by
        gcongr
        exact hbnd.trans (hsm.le.trans (min_le_right _ _))
      have he : 2 * (γ*(n : ℝ)) * (r/(4*γ)) = r/2*n := by field_simp; ring
      linarith only [hM, he]
    have hgap : min (d*σ n^2) 1 / 4 ≤ b-a := by
      simpa [a,b,d, Nat.cast_add] using attenuation_gap_lower (j := k+2)
        (by omega) (hsm.le.trans (min_le_left _ _))
    have hmin : min (c/2) 1 * min d (n : ℝ) ≤ (n : ℝ) * min (d*σ n^2) 1 := by
      rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]
      apply le_min
      · exact (mul_le_mul (min_le_left _ _) (min_le_left _ _)
          (le_min hd (Nat.cast_nonneg n)) (by positivity)).trans (by
            nlinarith only [mul_le_mul_of_nonneg_right hsn.le hd])
      · exact (mul_le_mul (min_le_right _ _) (min_le_right _ _)
          (le_min hd (Nat.cast_nonneg n)) (by norm_num)).trans_eq (mul_comm _ _)
    have hprod : A * min d (n : ℝ) ≤ m^2/4 * (N n : ℝ) * (b-a) := by
      calc
        _ ≤ (m^2/4 * (γ/2) * (1/4)) * ((n : ℝ) * min (d*σ n^2) 1) := by
          unfold A
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hmin (by positivity)
        _ = m^2/4 * (γ/2 * (n : ℝ)) * (min (d * σ n^2) 1 / 4) := by ring
        _ ≤ _ := by gcongr
    have hw := circle_odds_split_bound n (N n) ha hab hb hm
    have hE : Real.exp (-(m^2 / 4) * (N n : ℝ) * (b-a)) ≤ major k + Real.exp (-A*n) := by
      refine (Real.exp_le_exp.mpr (show -(m^2/4)*(N n : ℝ)*(b-a) ≤ -(A * min d (n : ℝ)) by
        linarith only [hprod])).trans ?_
      rcases le_total d (n : ℝ) with hh | hh
      · rw [min_eq_left hh]
        change Real.exp (-(A*d)) ≤ Real.exp (-A*d) + Real.exp (-A*n)
        rw [neg_mul]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [min_eq_right hh, neg_mul]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    exact hw.trans (by dsimp [err]; linarith only [hE, hp'])
  have herr : Tendsto (fun n => (J n : ℝ) * err n) atTop (𝓝 0) := by
    simpa [err, mul_add] using (cutoff_exp_error_tendsto J hlogJ hA).add
      (cutoff_exp_error_tendsto J hlogJ (show 0 < r/2 by positivity))
  have hlim (k : ℕ) : Tendsto (fun n => w n k) atTop (𝓝 (limit k)) := by
    have hl := (continuous_joint_noise_size_three_regimes hγ hm
      (j := k+2) (by omega) σ hσ hconc).2.1 c hs
    have hp (n j : ℕ) : 0 < circlePartition n (N n) (attenuation j (σ n)) :=
      circlePartition_pos _ _ (attenuation_pos j _).le
    have h : Tendsto (fun n => Real.exp (-Real.log
        (circlePartition n (N n) (attenuation 1 (σ n)) /
          circlePartition n (N n) (attenuation (k+2) (σ n))))) atTop
        (𝓝 (Real.exp (-(c * (((k+2 : ℕ) : ℝ)^2-1) * γ * m^2 / (1+m^2))))) :=
      Real.continuous_exp.continuousAt.tendsto.comp hl.neg
    have htarget : Real.exp (-(c * (((k+2 : ℕ) : ℝ)^2-1) * γ * m^2 / (1+m^2))) = limit k := by
      unfold limit α
      push_cast
      congr 1
      ring
    rw [htarget] at h
    apply h.congr
    intro n
    rw [Real.exp_neg, Real.exp_log (div_pos (hp n 1) (hp n (k+2))), inv_div]
  have hmj : Summable major := circle_theta_summable hA
  have herr₀ : Tendsto err atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n : ℕ => -A * (n : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hA)
    have h₂ : Tendsto (fun n : ℕ => -(r/2) * (n : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith only [hr])
    simpa only [add_zero] using
      (Real.tendsto_exp_atBot.comp h₁).add (Real.tendsto_exp_atBot.comp h₂)
  have hle (k : ℕ) : limit k ≤ major k := by
    have hM : Tendsto (fun n => major k + err n) atTop (𝓝 (major k)) := by
      simpa only [add_zero] using tendsto_const_nhds.add herr₀
    exact le_of_tendsto_of_tendsto (hlim k) hM (htail.mono fun n hn => hn k)
  let v (n k : ℕ) := if k < J n-1 then min (w n k) (major k) else 0
  have hv (k : ℕ) : Tendsto (fun n => v n k) atTop (𝓝 (limit k)) := by
    have ht : Tendsto (fun n => min (w n k) (major k)) atTop (𝓝 (limit k)) := by
      simpa only [min_eq_left (hle k)] using (hlim k).min (tendsto_const_nhds (x := major k))
    apply ht.congr'
    filter_upwards [(tendsto_atTop.mp hJ) (k+2)] with n hn
    simp [v, show k < J n-1 by omega]
  have hts := tendsto_tsum_of_dominated_convergence hmj hv
    (Eventually.of_forall fun n k => by
      unfold v
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (circle_odds_nonneg _ _ _ _) (Real.exp_pos _).le)]
        exact min_le_right _ _
      · simpa using (Real.exp_pos (-A * (((k:ℝ)+2)^2-1))).le)
  have hfinite (n : ℕ) : (∑' k, v n k) = ∑ k ∈ Finset.range (J n-1), v n k := by
    apply tsum_eq_sum
    intro k hk
    simp only [Finset.mem_range] at hk
    simp [v, hk]
  simp_rw [hfinite] at hts
  have hupper : Tendsto (fun n => (∑ k ∈ Finset.range (J n-1), v n k) +
      (J n : ℝ) * err n) atTop (𝓝 (∑' k, limit k)) := by
    simpa only [add_zero] using hts.add herr
  change Tendsto (fun n => circlePosteriorOdds n (N n) (J n) (σ n)) atTop (𝓝 (∑' k, limit k))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hts hupper
    (Eventually.of_forall fun n => Finset.sum_le_sum fun k hk => ?_) ?_
  · simp only [Finset.mem_range] at hk
    exact (if_pos hk).trans_le (min_le_left _ _)
  · filter_upwards [htail] with n hn
    change (∑ k ∈ Finset.range (J n-1), w n k) ≤ _
    have hh : ∀ k ∈ Finset.range (J n-1), w n k ≤ v n k + err n := by
      intro k hk
      rw [show v n k = min (w n k) (major k) from if_pos (Finset.mem_range.mp hk)]
      rcases le_total (w n k) (major k) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (by unfold err; positivity)
      · rw [min_eq_right h]
        exact hn k
    refine (Finset.sum_le_sum hh).trans ?_
    rw [Finset.sum_add_distrib]
    apply add_le_add_left
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (J n) 1) (by unfold err; positivity)

end
end TongWorld
