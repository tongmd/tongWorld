import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-! # Products over uniform subsets of a grid

Double counting gives a recurrence for products over distinct sites. The
contribution of the sites already chosen vanishes for each fixed subset size.
For continuous test functions, the one-site mean is a right Riemann sum.
-/

namespace TongWorld.TemporalSelection

open Filter Finset
open scoped Topology BigOperators
noncomputable section

/-- The sum of products over distinct indices before normalization. -/
private def gridWeight (D k : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ S ∈ (range D).powersetCard k, ∏ i ∈ S, w i

/-- Mark the newly inserted index. Each enlarged set has exactly k + 1 marks. -/
private theorem gridWeight_extend (D k : ℕ) (w : ℕ → ℝ) :
    (∑ S ∈ (range D).powersetCard k, (∏ i ∈ S, w i) * ∑ j ∈ range D \ S, w j) =
      gridWeight D (k + 1) w * ((k : ℝ) + 1) := by
  calc
    _ = ∑ T ∈ (range D).powersetCard (k + 1), ∑ _j ∈ T, ∏ i ∈ T, w i := by
      simp_rw [Finset.mul_sum]
      rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩)
        (fun p => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨S, j⟩ hp
        obtain ⟨hS, hj⟩ := mem_sigma.mp hp
        obtain ⟨hs, hc⟩ := mem_powersetCard.mp hS
        obtain ⟨hr, hn⟩ := mem_sdiff.mp hj
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset hr hs, (card_insert_of_not_mem hn).trans (congrArg Nat.succ hc)⟩,
          mem_insert_self _ _⟩
      · rintro ⟨T, j⟩ hp
        obtain ⟨hT, hj⟩ := mem_sigma.mp hp
        obtain ⟨ht, hc⟩ := mem_powersetCard.mp hT
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr
          ⟨(erase_subset _ _).trans ht, by rw [card_erase_of_mem hj, hc, Nat.add_sub_cancel]⟩,
          mem_sdiff.mpr ⟨ht hj, not_mem_erase _ _⟩⟩
      · rintro ⟨S, j⟩ hp
        simp only [mem_sigma, mem_sdiff] at hp
        simp [erase_insert hp.2.2]
      · rintro ⟨T, j⟩ hp
        simp only [mem_sigma] at hp
        simp [insert_erase hp.2]
      · rintro ⟨S, j⟩ hp
        simp only [mem_sigma, mem_sdiff] at hp
        simp only [prod_insert hp.2.2, mul_comm]
    _ = _ := by
      rw [gridWeight, sum_mul]
      refine sum_congr rfl fun T hT => ?_
      rw [sum_const, (mem_powersetCard.mp hT).2, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]

/-- At most k units of weight are unavailable after k distinct choices. -/
private theorem gridWeight_bounds (D k : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i < D, w i ∈ Set.Icc (0 : ℝ) 1) :
    gridWeight D k w * ((∑ i ∈ range D, w i) - k) ≤
      gridWeight D (k + 1) w * ((k : ℝ) + 1) ∧
    gridWeight D (k + 1) w * ((k : ℝ) + 1) ≤
      gridWeight D k w * (∑ i ∈ range D, w i) := by
  have hbounds (S : Finset ℕ) (hS : S ∈ (range D).powersetCard k) :
      (∏ i ∈ S, w i) * ((∑ i ∈ range D, w i) - k) ≤
        (∏ i ∈ S, w i) * (∑ j ∈ range D \ S, w j) ∧
      (∏ i ∈ S, w i) * (∑ j ∈ range D \ S, w j) ≤
        (∏ i ∈ S, w i) * (∑ i ∈ range D, w i) := by
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hS
    have hwS (i) (hi : i ∈ S) := hw i (mem_range.mp (hs hi))
    have hp := prod_nonneg (fun i hi => (hwS i hi).1)
    have h₀ := sum_nonneg (fun i hi => (hwS i hi).1)
    have h₁ : ∑ i ∈ S, w i ≤ (k : ℝ) := by
      simpa only [hc, nsmul_eq_mul, mul_one] using sum_le_card_nsmul S w 1 (fun i hi => (hwS i hi).2)
    have he := sum_sdiff (f := w) hs
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) hp,
      mul_le_mul_of_nonneg_left (by linarith) hp⟩
  rw [← gridWeight_extend, gridWeight, sum_mul, sum_mul]
  exact ⟨sum_le_sum fun S hS => (hbounds S hS).1, sum_le_sum fun S hS => (hbounds S hS).2⟩

/-- At fixed size, the average product over distinct grid sites converges to the
corresponding power of the limiting one-site average. Rows may vary arbitrarily. -/
theorem distinctGrid_limit (m : ℕ) (f : ℕ → ℕ → ℝ) {a : ℝ}
    (hf : ∀ D i, i < D → f D i ∈ Set.Icc (0 : ℝ) 1)
    (ha : Tendsto (fun D => (∑ i ∈ range D, f D i) / (D : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun D => (∑ S ∈ (range D).powersetCard m, ∏ i ∈ S, f D i) /
      (D.choose m : ℝ)) atTop (𝓝 (a ^ m)) := by
  change Tendsto (fun D : ℕ => gridWeight D m (f D) / (D.choose m : ℝ)) atTop _
  induction m with
  | zero => simp [gridWeight, tendsto_const_nhds]
  | succ k ih =>
    have hk := tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)
    have hlow := ih.mul (ha.sub hk)
    rw [sub_zero] at hlow
    have hstep : Tendsto (fun D : ℕ =>
        gridWeight D (k + 1) (f D) * ((k : ℝ) + 1) / ((D.choose k : ℝ) * D))
        atTop (𝓝 (a ^ k * a)) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (ih.mul ha)
      · filter_upwards with D
        simp only [Pi.mul_apply, Pi.sub_apply, ← sub_div, div_mul_div_comm]
        exact div_le_div_of_nonneg_right (gridWeight_bounds D k (f D) (hf D)).1 (by positivity)
      · filter_upwards with D
        simp only [Pi.mul_apply, div_mul_div_comm]
        exact div_le_div_of_nonneg_right (gridWeight_bounds D k (f D) (hf D)).2 (by positivity)
    have hratio : Tendsto (fun D : ℕ => 1 - (k : ℝ) / D) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hk
    have hlim := hstep.div hratio one_ne_zero
    rw [div_one, ← pow_succ] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with D hD
    have h₀ : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hc : (D.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (D.choose k : ℝ) * (D - (k : ℝ)) := by
      rw [← Nat.cast_sub (show k ≤ D by omega)]
      exact_mod_cast Nat.choose_succ_right_eq D k
    rw [Pi.div_apply, div_div, mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ h₀.ne',
      ← hc, mul_div_mul_right _ _ (by positivity)]

/-- Right endpoint Riemann sums on the uniform grid converge to the integral. -/
theorem rightGrid_limit (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun D : ℕ => (∑ i ∈ range D, g (((i : ℝ) + 1) / D)) / (D : ℝ))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : UniformContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 2) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat 1).eventually (gt_mem_nhds hδ)] with D hD hmesh
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  let t (i : ℕ) : ℝ := (i : ℝ) / D
  have hsplit : (∑ i ∈ range D, ∫ x in t i..t (i + 1), g x) = ∫ x in (0 : ℝ)..1, g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun i _ => hg.intervalIntegrable (t i) (t (i + 1)))]
    simp [t, hd.ne']
  rw [dist_eq_norm, ← hsplit, sum_div, ← sum_sub_distrib]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans ?_) (half_lt_self hε)
  calc
    _ ≤ ∑ _i ∈ range D, ε / 2 * (1 / (D : ℝ)) := by
      refine sum_le_sum ?_
      intro i hi
      have hstep : t (i + 1) - t i = 1 / (D : ℝ) := by
        simp [t, ← sub_div]
      have hle : t i ≤ t (i + 1) := sub_nonneg.mp (by rw [hstep]; positivity)
      have h₀ : 0 ≤ t i := by unfold t; positivity
      have h₁ : t (i + 1) ≤ 1 := (div_le_one hd).mpr (by exact_mod_cast mem_range.mp hi)
      have hconst : g (((i : ℝ) + 1) / D) / D =
          ∫ _x in t i..t (i + 1), g (t (i + 1)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hstep]
        simp [t, div_eq_mul_inv, mul_comm]
      rw [hconst, ← intervalIntegral.integral_sub
        (continuous_const.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) ?_).trans ?_
      · intro x hx
        rw [Set.uIoc_of_le hle] at hx
        have hdist : dist (t (i + 1)) x < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]
          exact (sub_le_sub_left hx.1.le _).trans_lt (hstep.trans_lt hmesh)
        rw [← dist_eq_norm]
        exact (hmod _ ⟨h₀.trans hle, h₁⟩ _ ⟨h₀.trans hx.1.le, hx.2.trans h₁⟩ hdist).le
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), hstep]
    _ = ε / 2 := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_left_comm, mul_div_cancel₀ _ hd.ne', mul_one]

/-- A uniform distinct subset of the right endpoints tests a continuous
function as independent uniform points do in the fixed-size limit. -/
theorem continuous_distinctGrid_limit (m : ℕ) (g : ℝ → ℝ) (hg : Continuous g)
    (hu : Set.MapsTo g (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun D : ℕ => (∑ S ∈ (range D).powersetCard m,
      ∏ i ∈ S, g (((i : ℝ) + 1) / D)) / (D.choose m : ℝ))
      atTop (𝓝 ((∫ x in (0 : ℝ)..1, g x) ^ m)) := by
  refine distinctGrid_limit m (fun D i => g (((i : ℝ) + 1) / D)) ?_ (rightGrid_limit g hg)
  intro D i hi
  have hd : (0 : ℝ) < D := by exact_mod_cast Nat.zero_lt_of_lt hi
  exact hu ⟨by positivity, (div_le_one hd).mpr (by exact_mod_cast hi)⟩

end

end TongWorld.TemporalSelection
