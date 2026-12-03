import TongWorld.ConfigurationSpaceCrystallization
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace TongWorld

open MeasureTheory Set Filter Asymptotics
open scoped Topology

noncomputable section

open private besselI0_exp_lower_on_arc from TongWorld.ConfigurationSpaceCrystallization

theorem besselI0_le_exp_sq_div_four (h : ℝ) : besselI0 h ≤ Real.exp (h ^ 2 / 4) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  unfold besselI0
  exact (besselI0_hasSum h).summable.tsum_le_tsum
    (fun k => by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have hk : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
      simpa [sq] using mul_le_mul_of_nonneg_left hk (show 0 ≤ (k.factorial : ℝ) by positivity))
    (Real.summable_pow_div_factorial _)

private theorem power_series_tail {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/4)
    (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) (d : ℕ) :
    |(∑' k : ℕ, x^k * a k) - ∑ k ∈ Finset.range d, x^k * a k| ≤ 2 * x^d := by
  have hx₁ : x < 1 := by linarith
  have hg := summable_geometric_of_lt_one hx hx₁
  have hs : Summable (fun k => x^k * a k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hx k) (ha k).1)
      (fun k => mul_le_of_le_one_right (pow_nonneg hx k) (ha k).2) hg
  have hg' := hg.mul_right (x^d)
  have ht : Summable (fun k : ℕ => x^(k+d) * a (k+d)) :=
    (summable_nat_add_iff d).mpr hs
  rw [← hs.sum_add_tsum_nat_add d, add_sub_cancel_left,
    abs_of_nonneg (tsum_nonneg fun k => mul_nonneg (pow_nonneg hx _) (ha _).1)]
  calc
    _ ≤ ∑' k : ℕ, x^k * x^d :=
      ht.tsum_le_tsum (fun k => by
        rw [← pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hx _) (ha _).2) hg'
    _ = (1-x)⁻¹ * x^d := by rw [tsum_mul_right, tsum_geometric_of_lt_one hx hx₁]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((inv_le_iff_one_le_mul₀ (sub_pos.mpr hx₁)).mpr (by linarith)) (pow_nonneg hx _)

private theorem besselI0_expansion_bound {h : ℝ} (hh : |h| ≤ 1) :
    |besselI0 h - (1 + h^2/4 + h^4/64)| ≤ |h|^6 / 32 := by
  let x := h^2/4
  have hsq : h^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hh
  have ht := power_series_tail (x := x) (by dsimp [x]; positivity) (by dsimp [x]; linarith)
    (fun k => ((k.factorial : ℝ)^2)⁻¹)
    (fun k => ⟨by positivity, inv_le_one_of_one_le₀
      (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos k))⟩) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, Nat.cast_ofNat, pow_zero, one_pow, inv_one, zero_add, mul_one] at ht
  norm_num at ht
  have he : 2 * x^3 = |h|^6 / 32 := by
    dsimp [x]
    have hab : |h|^6 = h^6 := by simpa [abs_pow] using
      (abs_of_nonneg ((show Even (6 : ℕ) by decide).pow_nonneg h))
    rw [hab]
    ring
  rw [he] at ht
  unfold besselI0
  simp_rw [div_eq_mul_inv]
  refine le_trans (le_of_eq ?_) ht
  congr 1
  dsimp [x]
  ring

private theorem besselI1_expansion_bound {h : ℝ} (hh : |h| ≤ 1) :
    |besselI1 h - (h/2 + h^3/16)| ≤ |h|^5/16 := by
  let x := h^2/4
  have hsq : h^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hh
  have ht := power_series_tail (x := x) (by dsimp [x]; positivity) (by dsimp [x]; linarith)
    (fun k => ((k.factorial : ℝ)^2 * (k+1 : ℕ))⁻¹)
    (fun k => ⟨by positivity, inv_le_one_of_one_le₀
      (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos k))
        (by exact_mod_cast Nat.succ_pos k))⟩) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, one_mul, zero_add, mul_one] at ht
  have he : h/2 + h^3/16 = (h/2) * (1 + x * (2 : ℝ)⁻¹) := by dsimp [x]; ring
  norm_num at ht
  rw [besselI1, he, ← mul_sub, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ (|h|/2) * (2 * x^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [x, div_eq_mul_inv, mul_inv_rev, Nat.cast_add, Nat.cast_one, one_div] using ht
    _ = _ := by
      dsimp [x]
      rw [← sq_abs h]
      ring

private theorem eventually_abs_le_one : ∀ᶠ h : ℝ in 𝓝 0, |h| ≤ 1 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  exact (by simpa [Metric.mem_ball, Real.dist_eq] using hh : |h| < 1).le

theorem besselI0_quartic_expansion :
    (fun h => besselI0 h - (1 + h^2/4 + h^4/64)) =O[𝓝 0] fun h => h^6 := by
  refine isBigO_iff.mpr ⟨1/32, ?_⟩
  filter_upwards [eventually_abs_le_one] with h hh
  simpa [Real.norm_eq_abs, abs_pow, div_eq_mul_inv, mul_comm] using besselI0_expansion_bound hh

private theorem log_one_add_taylor_bound {x : ℝ} (hx : |x| ≤ 1/2) :
    |Real.log (1+x) - (x - x^2/2)| ≤ 2 * |x|^3 := by
  have ht := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_ofNat,
    Nat.cast_one, pow_one, div_one, abs_neg, sub_neg_eq_add] at ht
  have he : -x + x^2/2 + Real.log (1+x) = Real.log (1+x) - (x - x^2/2) := by ring
  norm_num at ht
  rw [he] at ht
  exact ht.trans ((div_le_iff₀ (by linarith)).mpr (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (pow_nonneg (abs_nonneg x) 3)]))

private theorem besselI0_small_bounds {h : ℝ} (hh : |h| ≤ 1) :
    0 ≤ besselI0 h - 1 ∧ besselI0 h - 1 ≤ |h|^2/2 ∧
      |besselI0 h - 1 - h^2/4| ≤ |h|^4 := by
  have hb := besselI0_expansion_bound hh
  have hsq : |h|^2 = h^2 := sq_abs h
  have h64 : |h|^6 ≤ |h|^4 := pow_le_pow_of_le_one (abs_nonneg _) hh (by decide)
  have h42 : |h|^4 ≤ |h|^2 := pow_le_pow_of_le_one (abs_nonneg _) hh (by decide)
  have hh4 : |h|^4 = h^4 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq, ← pow_mul]
  rw [abs_le] at hb ⊢
  refine ⟨by linarith [besselI0_ge_one h], ?_, ?_, ?_⟩ <;>
    linarith only [hb.1, hb.2, hsq, hh4, h64, h42, pow_nonneg (abs_nonneg h) 4]

private theorem log_besselI0_expansion_bound {h : ℝ} (hh : |h| ≤ 1) :
    |Real.log (besselI0 h) - (h^2/4 - h^4/64)| ≤ 4 * |h|^6 := by
  let t := besselI0 h - 1
  let x := h^2/4
  obtain ⟨ht, htx, he⟩ := besselI0_small_bounds hh
  have hsq : |h|^2 = h^2 := sq_abs h
  have ht₁ : |t| ≤ 1/2 := by
    rw [abs_of_nonneg ht]
    exact htx.trans (by have := pow_le_one₀ (abs_nonneg h) hh (n := 2); linarith)
  have hlog := log_one_add_taylor_bound ht₁
  have hr : 1+t = besselI0 h := by dsimp [t]; ring
  rw [hr] at hlog
  have heq : Real.log (besselI0 h) - (h^2/4 - h^4/64) =
      (Real.log (besselI0 h) - (t-t^2/2)) +
      (besselI0 h - (1+h^2/4+h^4/64)) - (t-x)*(t+x)/2 := by dsimp [t,x]; ring
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hsum : t + x ≤ |h|^2 := by dsimp [x]; linarith only [htx, hsq, sq_nonneg |h|]
  have hprod : |(t-x)*(t+x)/2| ≤ |h|^6 / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (add_nonneg ht hx)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [show |h|^6 = |h|^4 * |h|^2 by ring]
    exact mul_le_mul he hsum (add_nonneg ht hx) (by positivity)
  have hlog' : |Real.log (besselI0 h) - (t-t^2/2)| ≤ 2 * |h|^6 := by
    refine hlog.trans ?_
    rw [show |h|^6 = (|h|^2)^3 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by
      rw [abs_of_nonneg ht]
      linarith only [htx, sq_nonneg |h|]) _) (by norm_num)
  have hb := besselI0_expansion_bound hh
  rw [heq, sub_eq_add_neg]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ (2 * |h|^6 + |h|^6/32) + |h|^6/2 := by
      rw [abs_neg]
      exact add_le_add ((abs_add_le _ _).trans (add_le_add hlog' hb)) hprod
    _ ≤ _ := by linarith only [pow_nonneg (abs_nonneg h) 6]

private theorem besselRatio_expansion_bound {h : ℝ} (hh : |h| ≤ 1) :
    |besselRatio h - (h/2 - h^3/16)| ≤ 4 * |h|^5 := by
  let q := h/2 - h^3/16
  let x := h^2/4
  have hi := besselI1_expansion_bound hh
  obtain ⟨_, _, he⟩ := besselI0_small_bounds hh
  have hq : |q| ≤ |h| := by
    unfold q
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
    have hp : |h|^3 ≤ |h| := by
      simpa using pow_le_pow_of_le_one (abs_nonneg h) hh (show 1 ≤ 3 by decide)
    linarith only [hp, abs_nonneg h]
  have hpos := zero_lt_one.trans_le (besselI0_ge_one h)
  have hform : besselRatio h - q =
      ((besselI1 h - (h/2+h^3/16)) - q * (besselI0 h - 1 - x) + h^5/64) / besselI0 h := by
    unfold besselRatio q x
    field_simp [hpos.ne']
    <;> ring
  have hp : |q * (besselI0 h - 1 - x)| ≤ |h|^5 := by
    rw [abs_mul, show |h|^5 = |h| * |h|^4 by ring]
    exact mul_le_mul hq he (abs_nonneg _) (abs_nonneg _)
  have hlast : |h^5/64| = |h|^5/64 := by
    rw [abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
  rw [hform, abs_div, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  calc
    _ ≤ (|h|^5/16 + |h|^5) + |h|^5/64 := by
      exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hi hp)) hlast.le)
    _ ≤ 4 * |h|^5 := by linarith only [pow_nonneg (abs_nonneg h) 5]
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (besselI0_ge_one h)

theorem log_besselI0_quartic_gap :
    (∀ h, besselI0 h ≤ Real.exp (h^2/4)) ∧
    ((fun h => besselI0 h - (1+h^2/4+h^4/64)) =O[𝓝 0] fun h => h^6) ∧
    ((fun h => Real.log (besselI0 h) - (h^2/4-h^4/64)) =O[𝓝 0] fun h => h^6) ∧
    ((fun h => besselRatio h - (h/2-h^3/16)) =O[𝓝 0] fun h => h^5) := by
  refine ⟨besselI0_le_exp_sq_div_four, besselI0_quartic_expansion,
    isBigO_iff.mpr ⟨4, ?_⟩, isBigO_iff.mpr ⟨4, ?_⟩⟩
  · filter_upwards [eventually_abs_le_one] with h hh
    simpa [Real.norm_eq_abs, abs_pow] using log_besselI0_expansion_bound hh
  · filter_upwards [eventually_abs_le_one] with h hh
    simpa [Real.norm_eq_abs, abs_pow] using besselRatio_expansion_bound hh

theorem cramerRate_ge_sq {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) : m ^ 2 ≤ cramerRate m := by
  obtain ⟨B, hB⟩ := besselI0_exp_lower_on_arc hm₁
  have hbd : BddAbove {v : ℝ | ∃ h ≥ 0, v = h * m - Real.log (besselI0 h)} :=
    ⟨B, by rintro _ ⟨h, hh, rfl⟩; exact hB h hh⟩
  have hlog := Real.log_le_log (zero_lt_one.trans_le (besselI0_ge_one (2*m)))
    (besselI0_le_exp_sq_div_four (2*m))
  rw [Real.log_exp] at hlog
  exact (show m ^ 2 ≤ 2*m*m - Real.log (besselI0 (2*m)) by nlinarith).trans
    (le_csSup hbd ⟨2*m, by positivity, rfl⟩)

theorem cramerRate_of_nonpos {m : ℝ} (hm : m ≤ 0) : cramerRate m = 0 := by
  unfold cramerRate
  have hm0 : (0 : ℝ) ∈ {v : ℝ | ∃ h ≥ 0, v = h * m - Real.log (besselI0 h)} :=
    ⟨0, le_rfl, by simp [besselI0_zero]⟩
  have hb : ∀ v ∈ {v : ℝ | ∃ h ≥ 0, v = h * m - Real.log (besselI0 h)}, v ≤ 0 := by
    rintro v ⟨h, hh, rfl⟩
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hh hm).trans
      (Real.log_nonneg (besselI0_ge_one h)))
  exact le_antisymm (csSup_le ⟨0, hm0⟩ hb) (le_csSup ⟨0, hb⟩ hm0)

open private cramerRate_at_besselRatio besselRatio_surjective_Ico from
  TongWorld.ConfigurationSpaceCrystallization

private theorem cramer_at_ratio_expansion_bound {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1/8) :
    |cramerRate (besselRatio h) - ((besselRatio h)^2 + (besselRatio h)^4/4)| ≤
      20 * h^6 := by
  let m := besselRatio h
  have hh : |h| ≤ 1 := by rw [abs_of_nonneg h₀]; linarith
  have hr := besselRatio_expansion_bound hh
  have hl := log_besselI0_expansion_bound hh
  rw [abs_of_nonneg h₀] at hr hl
  have h53 : h^5 ≤ h^3 / 64 := by
    have hp : h^2 ≤ (1/8 : ℝ)^2 := pow_le_pow_left₀ h₀ h₁ 2
    nlinarith only [mul_le_mul_of_nonneg_right hp (pow_nonneg h₀ 3)]
  have h31 : h^3 ≤ h / 64 := by
    have hp : h^2 ≤ (1/8 : ℝ)^2 := pow_le_pow_left₀ h₀ h₁ 2
    nlinarith only [mul_le_mul_of_nonneg_right hp h₀]
  have hm : h / 4 ≤ m ∧ m ≤ h := by
    change |m - (h/2-h^3/16)| ≤ 4*h^5 at hr
    obtain ⟨ha, hb⟩ := abs_le.mp hr
    constructor <;> linarith only [ha, hb, h53, h31, pow_nonneg h₀ 3, h₀]
  have hc : |h - 2*m| ≤ h^3 := by
    obtain ⟨ha, hb⟩ := abs_le.mp hr
    change -(4 * h^5) ≤ m - (h/2-h^3/16) at ha
    change m - (h/2-h^3/16) ≤ 4 * h^5 at hb
    exact abs_le.mpr ⟨by linarith only [ha, hb, h53, pow_nonneg h₀ 3],
      by linarith only [ha, hb, h53, pow_nonneg h₀ 3]⟩
  have hs : (h - 2*m)^2 ≤ h^6 := by
    have hp := pow_le_pow_left₀ (abs_nonneg (h-2*m)) hc 2
    rw [sq_abs, ← pow_mul] at hp
    exact hp
  have hq : |h^4/64-m^4/4| ≤ h^6 := by
    have hm₀ : 0 ≤ m := (by positivity : 0 ≤ h/4).trans hm.1
    have hf : h^4/64-m^4/4 = (h-2*m)*(h+2*m)*(h^2+(2*m)^2)/64 := by ring
    rw [hf, abs_div, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h+2*m),
      abs_of_nonneg (by positivity : 0 ≤ h^2+(2*m)^2),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
    apply (div_le_iff₀ (by norm_num)).mpr
    calc
      _ ≤ h^3 * (3*h) * (5*h^2) := by
        have hq' := pow_le_pow_left₀ hm₀ hm.2 2
        gcongr
        · linarith only [hm.2]
        · nlinarith only [hq']
      _ ≤ _ := by nlinarith only [pow_nonneg h₀ 6]
  change |cramerRate m - (m^2+m^4/4)| ≤ _
  rw [show cramerRate m = h*m - Real.log (besselI0 h) from cramerRate_at_besselRatio h₀]
  have he : h*m - Real.log (besselI0 h) - (m^2+m^4/4) =
      (h^4/64-m^4/4) - ((h-2*m)^2/4 + (Real.log (besselI0 h) - (h^2/4-h^4/64))) := by ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add hq (abs_add_le _ _)).trans ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ (h-2*m)^2/4)]
  linarith only [hs, hl, pow_nonneg h₀ 6]

/-- The radial rate function has its quartic expansion from nonnegative radii. -/
theorem cramerRate_quartic_expansion :
    ((fun m => cramerRate m - (m^2+m^4/4)) =O[𝓝[≥] 0] fun m => m^6) ∧
      ∀ m ∈ Ico (0 : ℝ) 1, m^2 ≤ cramerRate m := by
  refine ⟨isBigO_iff.mpr ⟨20 * 4^6, ?_⟩, fun _ hm => cramerRate_ge_sq hm.1 hm.2⟩
  have hmono := besselRatio_strictMono_range.2.2
  have hδ : 0 < besselRatio (1/8) := by
    have hh := hmono (show (0 : ℝ) ∈ Ici 0 by simp)
      (show (1/8 : ℝ) ∈ Ici 0 by norm_num) (by norm_num)
    rwa [besselRatio_strictMono_range.1] at hh
  have hnear : Iio (min 1 (besselRatio (1/8))) ∈ 𝓝[≥] (0 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min zero_lt_one hδ))
  filter_upwards [hnear, self_mem_nhdsWithin] with m hm hm₀
  have hm' : m ∈ Ico (0 : ℝ) 1 := ⟨hm₀, hm.trans_le (min_le_left _ _)⟩
  obtain ⟨h, hh, hh'⟩ := besselRatio_surjective_Ico hm'
  have h₁ : h ≤ 1/8 := by
    by_contra! hn
    have hm'' := hmono (show (1/8 : ℝ) ∈ Ici 0 by norm_num) (show h ∈ Ici 0 from hh) hn
    exact (not_lt_of_ge (hm.trans_le (min_le_right _ _)).le) (hh' ▸ hm'')
  have hr := besselRatio_expansion_bound (h := h) (by rw [abs_of_nonneg hh]; linarith)
  rw [hh', abs_of_nonneg hh] at hr
  have hm₁ : h ≤ 4*m := by
    have hs : h^2 ≤ (1/8 : ℝ)^2 := pow_le_pow_left₀ hh h₁ 2
    have h31 : h^3 ≤ h/64 := by nlinarith only [mul_le_mul_of_nonneg_right hs hh]
    have h53 : h^5 ≤ h^3/64 := by
      nlinarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg hh 3)]
    linarith only [(abs_le.mp hr).1, h31, h53, hh]
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (show 0 ≤ m from hm₀)]
  refine (hh' ▸ cramer_at_ratio_expansion_bound hh h₁).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hm₁ 6) (by norm_num)

theorem log_one_add_quartic_gap {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x ^ 2 / 4 ≤ x - Real.log (1 + x) ∧ Real.log (1 + x) ≤ x := by
  let f (t : ℝ) := t - Real.log (1 + t) - t ^ 2 / 4
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f (1 - 1 / (1 + t) - 2*t / 4) t := by
    have hlog := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log
      (show 1 + t ≠ 0 by positivity)
    convert (((hasDerivAt_id t).sub hlog).sub ((hasDerivAt_pow 2 t).div_const 4)) using 1
    simp
  have hmono : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t ht.1).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hd t ht.1.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ht.1.le).deriv]
      have he : 1 - 1 / (1 + t) - 2*t/4 = t * (1-t) / (2*(1+t)) := by
        have hne : 1 + t ≠ 0 := by have := ht.1; positivity
        field_simp [hne, show 2 * (1+t) ≠ 0 by positivity]
        <;> ring
      rw [he]
      exact div_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)) (by have := ht.1; positivity)
  have hf := hmono (show (0 : ℝ) ∈ Icc 0 1 by norm_num) ⟨hx₀, hx₁⟩ hx₀
  simp [f] at hf
  exact ⟨by linarith only [hf],
    by simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + x by positivity)⟩

theorem critical_window_tail_bound {m u C : ℝ} {n N : ℕ}
    (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1) (hn : 1 ≤ n)
    (hN : |(N : ℝ) - ((n : ℝ) + u * Real.sqrt n)| ≤ C) :
    let r := (n : ℝ) ^ (1 / 4 : ℝ) * m
    (-(n : ℝ) * m ^ 2 + (N : ℝ) * Real.log (1 + m ^ 2) ≤
      (|u| + C) * r ^ 2 - r ^ 4 / 4) := by
  dsimp
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 ≤ (n : ℝ) := by positivity
  obtain ⟨hg, hl⟩ := log_one_add_quartic_gap (sq_nonneg m) (pow_le_one₀ hm₀ hm₁)
  have hlog := Real.log_nonneg (show 1 ≤ 1 + m ^ 2 by linarith [sq_nonneg m])
  have hC := (abs_nonneg _).trans hN
  have hs := Real.sqrt_le_sqrt hn₁
  rw [Real.sqrt_one] at hs
  have hdiff : (N : ℝ) - n ≤ (|u| + C) * Real.sqrt n := by
    nlinarith only [(abs_le.mp hN).2,
      mul_le_mul_of_nonneg_right (le_abs_self u) (Real.sqrt_nonneg n),
      mul_le_mul_of_nonneg_left hs hC]
  have hr₂ : ((n : ℝ) ^ (1 / 4 : ℝ) * m) ^ 2 = Real.sqrt n * m ^ 2 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hn₀, Real.sqrt_eq_rpow]
    norm_num
  have hr₄ : ((n : ℝ) ^ (1 / 4 : ℝ) * m) ^ 4 = (n : ℝ) * m ^ 4 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hn₀]
    norm_num
  rw [hr₂, hr₄]
  calc
    _ = (n : ℝ) * (Real.log (1 + m ^ 2) - m ^ 2) +
        ((N : ℝ) - n) * Real.log (1 + m ^ 2) := by ring
    _ ≤ (n : ℝ) * (-(m ^ 2)^2 / 4) +
        ((|u| + C) * Real.sqrt n) * m ^ 2 := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (by linarith only [hg]) hn₀
      · exact (mul_le_mul_of_nonneg_right hdiff hlog).trans
          (mul_le_mul_of_nonneg_left hl (by positivity))
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
theorem critical_window_local_exponent_limit {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    let m (n : ℕ) := r * (n : ℝ) ^ (-(1/4 : ℝ))
    let N (n : ℕ) := ⌊(n : ℝ) + u * Real.sqrt n⌋₊
    Tendsto (fun n => (N n : ℝ) * Real.log (1 + m n ^ 2) - (n : ℝ) * cramerRate (m n))
      atTop (𝓝 (u*r^2 - (3/4)*r^4)) := by
  let x (n : ℕ) := (n : ℝ) ^ (-(1/4 : ℝ))
  let m (n : ℕ) := r * x n
  let N (n : ℕ) := ⌊(n : ℝ) + u * Real.sqrt n⌋₊
  let A (n : ℕ) := Real.log (1 + m n ^ 2)
  let e (n : ℕ) := A n - (m n ^ 2 - m n ^ 4/2)
  let f (n : ℕ) := cramerRate (m n) - (m n ^ 2 + m n ^ 4/4)
  change Tendsto (fun n => (N n : ℝ) * A n - (n : ℝ) * cramerRate (m n)) atTop _
  have hx : Tendsto x atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have hm : Tendsto m atTop (𝓝 0) := by simpa only [mul_zero] using hx.const_mul r
  have hm₀ (n : ℕ) : 0 ≤ m n := by unfold m x; positivity
  have hmp : Tendsto m atTop (𝓝[≥] 0) :=
    tendsto_inf.mpr ⟨hm, tendsto_principal.mpr (Eventually.of_forall hm₀)⟩
  have hx₂ (n : ℕ) (hn : 0 < n) : Real.sqrt n * x n ^ 2 = 1 := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    unfold x
    rw [← Real.rpow_mul_natCast hn'.le, Real.sqrt_eq_rpow, ← Real.rpow_add hn']
    norm_num
  have hx₄ (n : ℕ) (hn : 0 < n) : (n : ℝ) * x n ^ 4 = 1 := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    unfold x
    rw [← Real.rpow_mul_natCast hn'.le]
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn']
    norm_num
  have hscale (n : ℕ) (hn : 0 < n) : (n : ℝ) * m n ^ 6 = r^6 * x n ^ 2 := by
    dsimp [m]
    linear_combination (r^6 * x n ^ 2) * hx₄ n hn
  have hdecay (C : ℝ) : Tendsto (fun n => C * r^6 * x n ^ 2) atTop (𝓝 0) := by
    simpa using (hx.pow 2).const_mul (C*r^6)
  have hsmall {g : ℕ → ℝ} {C : ℝ} (hg : ∀ᶠ n in atTop, |g n| ≤ C * m n ^ 6) :
      Tendsto (fun n : ℕ => (n : ℝ) * g n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (hdecay C)
    filter_upwards [hg, eventually_gt_atTop (0 : ℕ)] with n hgn hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc
      _ ≤ (n : ℝ) * (C * m n ^ 6) := mul_le_mul_of_nonneg_left hgn (by positivity)
      _ = _ := by rw [mul_left_comm, hscale n hn, ← mul_assoc]
  have he : Tendsto (fun n : ℕ => (n : ℝ) * e n) atTop (𝓝 0) := by
    apply hsmall (C := 2)
    have h₂ : Tendsto (fun n => m n ^ 2) atTop (𝓝 0) := by simpa using hm.pow 2
    filter_upwards [(tendsto_order.mp h₂).2 (1/2) (by norm_num)] with n hn
    have hh := log_one_add_taylor_bound (x := m n ^ 2) (by rw [abs_of_nonneg (sq_nonneg _)]; exact hn.le)
    simpa [e, A, abs_of_nonneg (sq_nonneg (m n)), ← pow_mul] using hh
  have hf : Tendsto (fun n : ℕ => (n : ℝ) * f n) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp cramerRate_quartic_expansion.1
    apply hsmall (C := C)
    filter_upwards [hmp.eventually hC] with n hn
    simpa [f, Real.norm_eq_abs, abs_pow, abs_of_nonneg (hm₀ n)] using hn
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (show 0 < (1/2 : ℝ) by norm_num)).comp tendsto_natCast_atTop_atTop
  have hN : Tendsto (fun n : ℕ => ((N n : ℝ) - n) / Real.sqrt n) atTop (𝓝 u) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => u - (Real.sqrt n)⁻¹) (h := fun _ => u)
    · simpa using tendsto_const_nhds.sub hsqrt.inv_tendsto_atTop
    · exact tendsto_const_nhds
    · filter_upwards [(tendsto_atTop.mp hsqrt) (|u|+1), eventually_gt_atTop (0 : ℕ)] with n hs hn
      have hs₀ : 0 < Real.sqrt n := by positivity
      have hn₀ : 0 ≤ (n : ℝ) + u * Real.sqrt n := by
        nlinarith only [Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ)),
          mul_nonneg (show 0 ≤ Real.sqrt n + u by linarith [neg_abs_le u]) hs₀.le]
      have hfloor := Nat.lt_floor_add_one ((n : ℝ) + u * Real.sqrt n)
      rw [le_div_iff₀ hs₀]
      field_simp [hs₀.ne']
      dsimp [N]
      nlinarith only [hfloor, hs₀.le]
    · filter_upwards [(tendsto_atTop.mp hsqrt) (|u|+1), eventually_gt_atTop (0 : ℕ)] with n hs hn
      have hs₀ : 0 < Real.sqrt n := by positivity
      have hn₀ : 0 ≤ (n : ℝ) + u * Real.sqrt n := by
        nlinarith only [Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ)),
          mul_nonneg (show 0 ≤ Real.sqrt n + u by linarith [neg_abs_le u]) hs₀.le]
      exact (div_le_iff₀ hs₀).mpr (by dsimp [N]; linarith only [Nat.floor_le hn₀])
  have hA : Tendsto (fun n : ℕ => Real.sqrt n * A n) atTop (𝓝 (r^2)) := by
    have hmain : Tendsto (fun n => r^2 - r^4 * x n ^ 2/2 +
          (Real.sqrt n)⁻¹ * ((n : ℝ) * e n)) atTop (𝓝 (r^2)) := by
      simpa using (tendsto_const_nhds.sub (((hx.pow 2).const_mul (r^4)).div_const 2)).add
        (hsqrt.inv_tendsto_atTop.mul he)
    apply hmain.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hs₀ : 0 < Real.sqrt n := by positivity
    have hsq := Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    have he' : (Real.sqrt n)⁻¹ * ((n : ℝ) * e n) = Real.sqrt n * e n := by
      calc
        _ = (Real.sqrt n)⁻¹ * (Real.sqrt n ^ 2 * e n) :=
          congrArg (fun z : ℝ => (Real.sqrt n)⁻¹ * (z * e n)) hsq.symm
        _ = _ := by
          rw [pow_two, mul_assoc, ← mul_assoc ((Real.sqrt n)⁻¹), inv_mul_cancel₀ hs₀.ne', one_mul]
    rw [he']
    dsimp [e, m]
    linear_combination (-r^2 + r^4 * x n ^ 2 / 2) * hx₂ n hn
  have hlim := (hN.mul hA).sub (tendsto_const_nhds (x := (3/4)*r^4))
  have hlim' : Tendsto (fun n : ℕ => ((N n : ℝ)-n)/Real.sqrt n * (Real.sqrt n * A n) -
      (3/4)*r^4 + ((n : ℝ)*e n - (n : ℝ)*f n)) atTop (𝓝 (u*r^2-(3/4)*r^4)) := by
    simpa using hlim.add (he.sub hf)
  apply hlim'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hs₀ : 0 < Real.sqrt n := by positivity
  have hcancel : ((N n : ℝ)-n)/Real.sqrt n * (Real.sqrt n * A n) =
      ((N n : ℝ)-n)*A n := by field_simp; ring
  rw [hcancel]
  dsimp [e,f,m]
  linear_combination (3/4*r^4) * hx₄ n hn

def quarticRadialIntegral (a : ℝ) (p : ℕ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (p + 1) * Real.exp (-a * r ^ 4)

private theorem quarticRadialIntegral_gamma {a : ℝ} (ha : 0 < a) (p : ℕ) :
    quarticRadialIntegral a p =
      a ^ (-((p : ℝ) + 2) / 4) * (1 / 4) * Real.Gamma (((p : ℝ) + 2) / 4) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 4) (q := (p + 1 : ℕ))
    (by norm_num) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) ha
  push_cast at h
  rw [show -((p : ℝ) + 1 + 1) = -((p : ℝ) + 2) by ring,
    show (p : ℝ) + 1 + 1 = (p : ℝ) + 2 by ring] at h
  have he : (fun r : ℝ => r ^ ((p : ℝ) + 1) * Real.exp (-a * r ^ (4 : ℝ))) =
      fun r => r ^ (p + 1) * Real.exp (-a * r ^ (4 : ℕ)) := by
    funext r
    rw [show (p : ℝ) + 1 = ((p + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [he] at h
  exact h

theorem quarticRadialIntegral_zero {a : ℝ} (ha : 0 < a) :
    quarticRadialIntegral a 0 = Real.sqrt Real.pi / (4 * Real.sqrt a) := by
  rw [quarticRadialIntegral_gamma ha]
  norm_num
  rw [Real.rpow_neg ha.le,
    ← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq]
  ring

theorem quarticRadialIntegral_two {a : ℝ} (ha : 0 < a) :
    quarticRadialIntegral a 2 = 1 / (4 * a) := by
  rw [quarticRadialIntegral_gamma ha]
  norm_num [Real.rpow_neg_one, Real.Gamma_one]

theorem quarticRadialIntegral_four {a : ℝ} (ha : 0 < a) :
    quarticRadialIntegral a 4 = Real.sqrt Real.pi / (8 * a * Real.sqrt a) := by
  rw [quarticRadialIntegral_gamma ha]
  norm_num
  rw [show -(3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num,
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    Real.rpow_neg ha.le, Real.rpow_add ha, Real.rpow_one, ← Real.sqrt_eq_rpow]
  ring

def quarticRadialMoment (a : ℝ) (p : ℕ) :=
  quarticRadialIntegral a p / quarticRadialIntegral a 0

def quarticBinderRatio (a : ℝ) :=
  quarticRadialMoment a 4 / quarticRadialMoment a 2 ^ 2

private theorem quartic_moments {a : ℝ} (ha : 0 < a) :
    quarticRadialMoment a 2 = 1 / Real.sqrt (a * Real.pi) ∧
    quarticRadialMoment a 4 = 1 / (2 * a) ∧ quarticBinderRatio a = Real.pi / 2 := by
  have hp := Real.pi_pos
  have hs := Real.sq_sqrt ha.le
  have hsp := Real.sq_sqrt (show 0 ≤ a * Real.pi by positivity)
  have h₂ : quarticRadialMoment a 2 = 1 / Real.sqrt (a * Real.pi) := by
    rw [quarticRadialMoment, quarticRadialIntegral_two ha, quarticRadialIntegral_zero ha,
      Real.sqrt_mul ha.le]
    field_simp
    linear_combination 4 * Real.sqrt Real.pi * hs
  have h₄ : quarticRadialMoment a 4 = 1 / (2 * a) := by
    rw [quarticRadialMoment, quarticRadialIntegral_four ha, quarticRadialIntegral_zero ha]
    field_simp
    <;> ring
  refine ⟨h₂, h₄, ?_⟩
  rw [quarticBinderRatio, h₂, h₄]
  field_simp
  rw [mul_pow, hs, Real.sq_sqrt hp.le]
  ring

theorem critical_log_selection_exact_moments :
    quarticRadialMoment (3/4) 2 = 2 / Real.sqrt (3 * Real.pi) ∧
    quarticRadialMoment (3/4) 4 = 2/3 ∧ quarticBinderRatio (3/4) = Real.pi / 2 := by
  obtain ⟨h₂, h₄, hB⟩ := quartic_moments (by norm_num : (0 : ℝ) < 3/4)
  refine ⟨?_, by rw [h₄]; norm_num, hB⟩
  rw [h₂, show (3/4 : ℝ) * Real.pi = (3 * Real.pi) / 4 by ring,
    Real.sqrt_div (by positivity)]
  norm_num

theorem log_selection_vs_mean_field_xy_comparison :
    quarticBinderRatio (1/4) = Real.pi / 2 ∧
    quarticBinderRatio (3/4) = Real.pi / 2 ∧
    quarticRadialMoment (3/4) 2 / quarticRadialMoment (1/4) 2 = 1 / Real.sqrt 3 ∧
    quarticRadialMoment (3/4) 4 / quarticRadialMoment (1/4) 4 = 1/3 := by
  obtain ⟨hx₂, hx₄, hxB⟩ := quartic_moments (by norm_num : (0 : ℝ) < 1/4)
  obtain ⟨hl₂, hl₄, hlB⟩ := critical_log_selection_exact_moments
  refine ⟨hxB, hlB, ?_, by rw [hl₄, hx₄]; norm_num⟩
  rw [hl₂, hx₂, show (1/4 : ℝ) * Real.pi = Real.pi / 4 by ring,
    Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num
  field_simp [Real.pi_pos]
  <;> ring

end
end TongWorld
