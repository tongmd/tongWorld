import TongWorld.CriticalFluctuations
import TongWorld.ConfigurationLawSelection
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Joint size and attenuation critical scaling -/

namespace TongWorld

open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

noncomputable section

theorem joint_critical_window_tail_bound {m u C b : ℝ} {n N : ℕ}
    (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (hn : 1 ≤ n)
    (hN : |(N : ℝ) - ((n : ℝ) + u * Real.sqrt n)| ≤ C) :
    let r := (n : ℝ) ^ (1/4 : ℝ) * m
    (-(n : ℝ) * m^2 + (N : ℝ) * Real.log (1 + b*m^2) ≤ (|u|+C)*r^2 - r^4/4) := by
  apply le_trans _ (critical_window_tail_bound hm₀ hm₁ hn hN)
  gcongr
  exact mul_le_of_le_one_left (sq_nonneg _) hb₁

private theorem critical_floor_ratio (u : ℝ) :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) + u * Real.sqrt n⌋₊ : ℝ) / n) atTop (𝓝 1) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (show 0 < (1/2 : ℝ) by norm_num)).comp tendsto_natCast_atTop_atTop
  have hinv := hs.inv_tendsto_atTop
  have hninv := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hu : Tendsto (fun n : ℕ => 1 + u * (Real.sqrt n)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul u)
  have hl : Tendsto (fun n : ℕ => 1 + u * (Real.sqrt n)⁻¹ - (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using hu.sub hninv
  have hrewrite (n : ℕ) (hn : 0 < (n : ℝ)) :
      (1 + u * (Real.sqrt n)⁻¹) * n = (n : ℝ) + u * Real.sqrt n := by
    have hs₀ := Real.sqrt_pos_of_pos hn
    field_simp
    linear_combination u * (Real.sq_sqrt hn.le).symm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hn₀, sub_mul, hrewrite n hn₀, inv_mul_cancel₀ hn₀.ne']
    linarith only [Nat.lt_floor_add_one ((n : ℝ) + u * Real.sqrt n)]
  · filter_upwards [(tendsto_atTop.mp hs) (|u|+1), eventually_gt_atTop (0 : ℕ)] with n hsn hn
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
    have hs₀ : 0 < Real.sqrt n := Real.sqrt_pos_of_pos hn₀
    have harg : 0 ≤ (n : ℝ) + u * Real.sqrt n := by
      nlinarith only [Real.sq_sqrt hn₀.le,
        mul_nonneg (show 0 ≤ Real.sqrt n + u by linarith [neg_abs_le u]) hs₀.le]
    rw [div_le_iff₀ hn₀, hrewrite n hn₀]
    exact Nat.floor_le harg

set_option maxHeartbeats 1200000 in
theorem joint_critical_window_local_exponent_limit {r v : ℝ} (hr : 0 ≤ r)
    (u : ℝ) (hv : 0 ≤ v) (j : ℕ) :
    let m (n : ℕ) := r * (n : ℝ) ^ (-(1/4 : ℝ))
    let N (n : ℕ) := ⌊(n : ℝ) + u * Real.sqrt n⌋₊
    let b (n : ℕ) := Real.exp (-((j : ℝ)^2 * (v / Real.sqrt n)))
    Tendsto (fun n => (N n : ℝ) * Real.log (1 + b n * m n^2) - (n : ℝ) * cramerRate (m n))
      atTop (𝓝 ((u - (j : ℝ)^2*v)*r^2 - (3/4)*r^4)) := by
  let a := (j : ℝ)^2 * v
  let m (n : ℕ) := r * (n : ℝ) ^ (-(1/4 : ℝ))
  let N (n : ℕ) := ⌊(n : ℝ) + u * Real.sqrt n⌋₊
  let x (n : ℕ) := (n : ℝ) ^ (-(1/4 : ℝ))
  let t (n : ℕ) := -a / Real.sqrt n
  let y (n : ℕ) := (Real.exp (t n) - 1) * m n^2 / (1 + m n^2)
  change Tendsto (fun n => (N n : ℝ) * Real.log
    (1 + Real.exp (-((j : ℝ)^2 * (v / Real.sqrt n))) * m n^2) -
    (n : ℝ) * cramerRate (m n)) atTop _
  by_cases hr₀ : r = 0
  · subst r
    simp [m, cramerRate_of_nonpos (show (0 : ℝ) ≤ 0 from le_rfl)]
  by_cases ha : a = 0
  · have he (n : ℕ) : -((j : ℝ)^2 * (v / Real.sqrt n)) = 0 := by
      rw [← mul_div_assoc]
      change -(a / _) = 0
      simp [ha]
    simp only [he, Real.exp_zero, one_mul]
    change Tendsto (fun n => (N n : ℝ) * Real.log (1 + m n^2) -
      (n : ℝ) * cramerRate (m n)) atTop (𝓝 ((u-a)*r^2 - (3/4)*r^4))
    rw [ha, sub_zero]
    exact critical_window_local_exponent_limit hr u
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (show 0 < (1/2 : ℝ) by norm_num)).comp tendsto_natCast_atTop_atTop
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t, div_eq_mul_inv] using hs.inv_tendsto_atTop.const_mul (-a)
  have htne : ∀ᶠ n in atTop, t n ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_ne_zero (neg_ne_zero.mpr ha) (by positivity)
  have htp : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_inf.mpr ⟨ht, tendsto_principal.mpr htne⟩
  have he : Tendsto (fun n => (Real.exp (t n) - 1) / t n) atTop (𝓝 1) := by
    simpa [slope_fun_def_field] using
      ((hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)).comp htp)
  have hx : Tendsto x atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have hm : Tendsto m atTop (𝓝 0) := by simpa [m, x] using hx.const_mul r
  have hden : Tendsto (fun n => 1 + m n^2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hm.pow 2)
  have hy : Tendsto y atTop (𝓝 0) := by
    have hp := (Real.continuous_exp.continuousAt.tendsto.comp ht).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [y] using (hp.mul (hm.pow 2)).div hden one_ne_zero
  have hyne : ∀ᶠ n in atTop, y n ≠ 0 := by
    filter_upwards [htne, eventually_gt_atTop (0 : ℕ)] with n htn hn
    apply div_ne_zero _ (by positivity)
    apply mul_ne_zero
    · rw [sub_ne_zero, ← Real.exp_zero, Real.exp_injective.ne_iff]
      exact htn
    · exact pow_ne_zero _ (mul_ne_zero hr₀ (by positivity))
  have hyp : Tendsto y atTop (𝓝[≠] 0) :=
    tendsto_inf.mpr ⟨hy, tendsto_principal.mpr hyne⟩
  have hlogD : HasDerivAt (fun z : ℝ => Real.log (1 + z)) 1 0 := by
    simpa using (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).log (by norm_num))
  have hlog : Tendsto (fun n => Real.log (1 + y n) / y n) atTop (𝓝 1) := by
    simpa [slope_fun_def_field] using (hasDerivAt_iff_tendsto_slope.mp hlogD).comp hyp
  have hmain : Tendsto (fun n => Real.log (1 + y n) / y n *
      ((Real.exp (t n) - 1) / t n) * ((N n : ℝ) / n) * (-a * r^2) / (1+m n^2))
      atTop (𝓝 (-a * r^2)) := by
    simpa only [Pi.div_def, N, Pi.mul_apply, one_mul, mul_one, div_one] using (((hlog.mul he).mul (critical_floor_ratio u)).mul_const (-a*r^2)).div hden one_ne_zero
  have hcorr : Tendsto (fun n => (N n : ℝ) * Real.log (1 + y n)) atTop (𝓝 (-a*r^2)) := by
    apply hmain.congr'
    filter_upwards [htne, hyne, eventually_gt_atTop (0 : ℕ)] with n htn hyn hn
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
    have hs₀ := Real.sqrt_pos_of_pos hn₀
    have hx₂ : Real.sqrt n * x n^2 = 1 := by
      unfold x
      rw [← Real.rpow_mul_natCast hn₀.le, Real.sqrt_eq_rpow, ← Real.rpow_add hn₀]
      norm_num
    have hscale : t n * m n^2 * (n : ℝ) = -a * r^2 := by
      unfold t
      change -a / Real.sqrt n * (r * x n)^2 * (n : ℝ) = _
      have hdiv : (n : ℝ) / Real.sqrt n = Real.sqrt n :=
        (div_eq_iff hs₀.ne').mpr (by nlinarith only [Real.sq_sqrt hn₀.le])
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, hdiv]
      linear_combination -a * r^2 * hx₂
    rw [← hscale]
    have hy_eq := show y n = (Real.exp (t n) - 1) * m n^2 / (1+m n^2) from rfl
    field_simp [htn, hyn, hn₀.ne', show 1 + m n^2 ≠ 0 by positivity]
    rw [hy_eq]
    field_simp [show 1 + m n^2 ≠ 0 by positivity]
    <;> ring
  have hbase := critical_window_local_exponent_limit hr u
  have hsum := hbase.add hcorr
  rw [show (u - (j : ℝ)^2*v)*r^2 - (3/4)*r^4 =
    u*r^2 - (3/4)*r^4 + -a*r^2 by dsimp [a]; ring]
  apply hsum.congr
  intro n
  have hp : 0 < 1 + Real.exp (t n) * m n^2 := by positivity
  have hden₀ : 0 < 1 + m n^2 := by positivity
  have hy_eq : 1 + y n = (1 + Real.exp (t n) * m n^2) / (1+m n^2) := by
    dsimp [y]
    field_simp
    <;> ring
  have ht_eq : -((j : ℝ)^2 * (v / Real.sqrt n)) = t n := by
    simp [t, a, ← mul_div_assoc, neg_div]
  change (N n : ℝ) * Real.log (1 + m n^2) - (n : ℝ) * cramerRate (m n) +
    (N n : ℝ) * Real.log (1 + y n) = _
  rw [hy_eq, Real.log_div hp.ne' hden₀.ne', ht_eq]
  ring

def Z_crit (w : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r * Real.exp (w*r^2 - (3/4)*r^4)

private theorem positive_radial_integral {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioi 0)) (hp : ∀ r : ℝ, 0 < r → 0 < f r) :
    0 < ∫ r in Ioi (0 : ℝ), f r := by
  have hmeas : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  apply (integral_pos_iff_support_of_nonneg_ae ?_ hi).mpr
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support f := fun r hr => (hp r hr).ne'
    have hs : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ)) := by simp
    exact hs.trans_le (by simpa [Measure.restrict_apply hmeas] using
      (measure_mono (μ := volume.restrict (Ioi (0 : ℝ))) hsub))
  · filter_upwards [ae_restrict_mem hmeas] with r hr
    exact (hp r hr).le

theorem joint_critical_Z_integrable_and_pos (w : ℝ) :
    IntegrableOn (fun r : ℝ => r * Real.exp (w*r^2 - (3/4)*r^4)) (Ioi 0) ∧ 0 < Z_crit w := by
  have htail : IntegrableOn (fun r : ℝ => r * Real.exp (-(1/4)*r^4)) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 4) (b := 1/4)
        (by norm_num) (by norm_num) (by norm_num)
  have hi : IntegrableOn (fun r : ℝ => r * Real.exp (w*r^2 - (3/4)*r^4)) (Ioi 0) := by
    apply (htail.const_mul (Real.exp (w^2/2))).mono'
    · exact (show Continuous (fun r : ℝ => r * Real.exp (w*r^2 - (3/4)*r^4)) by fun_prop).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
      have hr₀ : 0 < r := hr
      rw [Real.norm_of_nonneg (by positivity), mul_left_comm, ← Real.exp_add]
      gcongr
      nlinarith only [sq_nonneg (r^2 - w)]
  exact ⟨hi, positive_radial_integral hi fun r hr => mul_pos hr (Real.exp_pos _)⟩

theorem joint_critical_Z_strictMono : StrictMono Z_crit := by
  intro w₁ w₂ hw
  have h₁ := (joint_critical_Z_integrable_and_pos w₁).1
  have h₂ := (joint_critical_Z_integrable_and_pos w₂).1
  have h := positive_radial_integral (h₂.sub h₁) (by
    intro r hr
    apply sub_pos.mpr
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by
      linarith only [mul_lt_mul_of_pos_right hw (sq_pos_of_pos hr)])) hr)
  change 0 < ∫ r in Ioi (0 : ℝ),
    r * Real.exp (w₂*r^2 - (3/4)*r^4) - r * Real.exp (w₁*r^2 - (3/4)*r^4) at h
  rw [integral_sub h₂ h₁] at h
  exact sub_pos.mp h

def jointCriticalPosterior {J : ℕ} (π : Fin J → ℝ) (u v : ℝ) (j : Fin J) : ℝ :=
  π j * Z_crit (u - ((j.val+1 : ℕ) : ℝ)^2*v) /
    ∑ k, π k * Z_crit (u - ((k.val+1 : ℕ) : ℝ)^2*v)

theorem joint_critical_posterior_limit {J : ℕ} (π : Fin J → ℝ) (u v : ℝ)
    (Z : Fin J → ℕ → ℝ) (c : ℕ → ℝ) (hπ : ∀ k, 0 < π k) (hc : ∀ n, 0 < c n)
    (hZ : ∀ k, Tendsto (fun n => c n * Z k n) atTop
      (𝓝 (Z_crit (u - ((k.val+1 : ℕ) : ℝ)^2*v)))) (j : Fin J) :
    Tendsto (fun n => π j * Z j n / ∑ k, π k * Z k n) atTop
      (𝓝 (jointCriticalPosterior π u v j)) := by
  have hd : 0 < ∑ k, π k * Z_crit (u - ((k.val+1 : ℕ) : ℝ)^2*v) :=
    Finset.sum_pos' (fun k _ => mul_nonneg (hπ k).le
      (joint_critical_Z_integrable_and_pos _).2.le)
      ⟨j, Finset.mem_univ _, mul_pos (hπ j) (joint_critical_Z_integrable_and_pos _).2⟩
  have h := ((hZ j).const_mul (π j)).div
    (tendsto_finset_sum Finset.univ fun k _ => (hZ k).const_mul (π k)) hd.ne'
  apply h.congr
  intro n
  change π j * (c n * Z j n) / (∑ k, π k * (c n * Z k n)) = _
  simp_rw [mul_left_comm _ (c n), ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (hc n).ne']

theorem joint_critical_lowest_harmonic_preferred {J : ℕ} (u v p : ℝ) (hv : 0 < v) (hp : 0 < p)
    {k₁ k₂ : Fin J} (hk : k₁ < k₂) :
    jointCriticalPosterior (fun _ => p) u v k₂ < jointCriticalPosterior (fun _ => p) u v k₁ := by
  have hd : 0 < ∑ k : Fin J, p * Z_crit (u - ((k.val+1 : ℕ) : ℝ)^2*v) :=
    Finset.sum_pos' (fun _ _ => mul_nonneg hp.le (joint_critical_Z_integrable_and_pos _).2.le)
      ⟨k₁, Finset.mem_univ _, mul_pos hp (joint_critical_Z_integrable_and_pos _).2⟩
  apply div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (joint_critical_Z_strictMono ?_) hp) hd
  have hk' : (k₁.val : ℝ) < k₂.val := by exact_mod_cast hk
  push_cast
  have hsq : ((k₁.val : ℝ)+1)^2 < ((k₂.val : ℝ)+1)^2 := by gcongr
  linarith only [mul_lt_mul_of_pos_right hsq hv]

end

end TongWorld
