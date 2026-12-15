import TongWorld.OrderedPressure

/-! # Vanishing attenuation and the growth of the first harmonic evidence -/

namespace TongWorld

open Filter
open scoped Topology
open private circle_partition_comparison attenuation_pos attenuation_le_one circlePartition_pos
  from TongWorld.ContinuousLawSelectionLimits
open private pressure_at_max from TongWorld.OrderedSaddle
open private sparse_exponential_summable from TongWorld.SparseConcentration

theorem circlePressure_pos_att {γ b : ℝ} (hb : 0 < b) (hg : 1 < γ*b) :
    0 < circlePressure γ b := by
  obtain ⟨_, ⟨_, _, hm, hp, hmax⟩, _⟩ :=
    (attenuated_circle_global_phase_transition γ hb).2 ((div_lt_iff₀ hb).mpr hg)
  rwa [pressure_at_max ⟨hm.1.le, hm.2⟩ hmax]

theorem circlePressure_pos {γ : ℝ} (hγ : 1 < γ) : 0 < circlePressure γ 1 :=
  circlePressure_pos_att zero_lt_one (by simpa using hγ)

private theorem circleEvidence_log_bounds {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ) (s : ℝ) :
    Real.log (circlePartition n ⌊γ * n⌋₊ 1) / n - γ * s ^ 2 ≤
      Real.log (circlePartition n ⌊γ * n⌋₊ (attenuation 1 s)) / n ∧
    Real.log (circlePartition n ⌊γ * n⌋₊ (attenuation 1 s)) / n ≤
      Real.log (circlePartition n ⌊γ * n⌋₊ 1) / n := by
  let N := ⌊γ * n⌋₊
  have ha := attenuation_pos 1 s
  have hb := attenuation_le_one 1 s
  obtain ⟨hu, hl⟩ := circle_partition_comparison n N ha.le hb
  have hz := circlePartition_pos n N ha.le
  have hz1 := circlePartition_pos n N zero_le_one
  have hdist : 1 - attenuation 1 s ≤ s ^ 2 := by
    simp only [attenuation, Nat.cast_one, one_pow, one_mul]
    linarith only [Real.add_one_le_exp (-(s ^ 2))]
  have hfloor : (N : ℝ) ≤ γ * n := Nat.floor_le (by positivity)
  have hscale := mul_le_mul hfloor hdist (sub_nonneg.mpr hb) (by positivity)
  have hp := Real.log_le_log hz1 hl
  rw [Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp] at hp
  have hn' : (0 : ℝ) < n := by positivity
  refine ⟨?_, div_le_div_of_nonneg_right (Real.log_le_log hz hu) hn'.le⟩
  rw [sub_le_iff_le_add, div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  change Real.log (circlePartition n N 1) ≤ Real.log (circlePartition n N (attenuation 1 s)) + _
  linarith only [hp, hscale]

theorem circleEvidence_pressure {γ : ℝ} (hγ : 0 ≤ γ) (σ : ℕ → ℝ)
    (hσ : Tendsto σ atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.log (circlePartition n ⌊γ * n⌋₊ (attenuation 1 (σ n))) / n)
      atTop (𝓝 (circlePressure γ 1)) := by
  have hu := circlePartition_pressure hγ zero_le_one le_rfl
  have hl := hu.sub ((hσ.pow 2).const_mul γ)
  norm_num at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (circleEvidence_log_bounds hn hγ (σ n)).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (circleEvidence_log_bounds hn hγ (σ n)).2

theorem circleEvidence_dominates {γ : ℝ} (hγ : 1 < γ) (σ : ℕ → ℝ)
    (hσ : Tendsto σ atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) / circlePartition n ⌊γ * n⌋₊ (attenuation 1 (σ n)))
      atTop (𝓝 0) := by
  let r := circlePressure γ 1 / 2
  have hp := circlePressure_pos hγ
  have hr : 0 < r := half_pos hp
  have ht := circleEvidence_pressure (zero_le_one.trans hγ.le) σ hσ
  have he := ht.eventually (lt_mem_nhds (half_lt_self hp))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (sparse_exponential_summable 1 hr).tendsto_atTop_zero ?_ ?_
  · exact Eventually.of_forall fun n =>
      div_nonneg (Nat.cast_nonneg _) (circlePartition_pos _ _ (attenuation_pos _ _).le).le
  · filter_upwards [he, eventually_gt_atTop 0] with n hne hn
    have hz := circlePartition_pos n ⌊γ * n⌋₊ (attenuation_pos 1 (σ n)).le
    have hbound : r * n ≤ Real.log (circlePartition n ⌊γ * n⌋₊ (attenuation 1 (σ n))) :=
      ((lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp hne).le
    rw [one_mul, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.exp_pos _)
      ((Real.le_log_iff_exp_le hz).mp hbound)

end TongWorld
