import TongWorld.ContinuousLawSelectionLimits
import TongWorld.SparseConcentration

/-! # Uniform control of all modes beyond the sample size -/

noncomputable section
namespace TongWorld
open Filter Topology

def firstEvidence (γ : ℝ) (σ : ℕ → ℝ) (n : ℕ) :=
  circlePartition n ⌊γ*n⌋₊ (attenuation 1 (σ n))

theorem firstEvidence_ge_one (γ : ℝ) (σ : ℕ → ℝ) (n : ℕ) :
    1 ≤ firstEvidence γ σ n :=
  (circlePartition_bounds n ⌊γ*n⌋₊ (Real.exp_pos _).le).1

def farModeBound (γ δ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (γ * ((n:ℝ) * Real.exp (-δ*n)))

theorem farModeBound_limit (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (farModeBound γ δ) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ) * Real.exp (-δ*n)) atTop (𝓝 0) := by
    simpa only [pow_one] using (Real.summable_pow_mul_exp_neg_nat_mul 1 hδ).tendsto_atTop_zero
  simpa only [farModeBound,mul_zero,Real.exp_zero] using (h.const_mul γ).rexp

theorem far_mode_le {n j : ℕ} {γ δ σ : ℝ} (hγ : 0 ≤ γ) (hj : n ≤ j)
    (hσ : δ ≤ (n:ℝ) * σ^2) :
    circlePartition n ⌊γ*n⌋₊ (attenuation j σ) ≤ farModeBound γ δ n := by
  have ha : 0 ≤ attenuation j σ := (Real.exp_pos _).le
  have hu : attenuation j σ ≤ Real.exp (-δ*n) := by
    apply Real.exp_le_exp.mpr
    have hh : (n:ℝ)^2 ≤ (j:ℝ)^2 := by gcongr
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg σ),
      mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg n)]
  refine (circlePartition_bounds n ⌊γ*n⌋₊ ha).2.trans ?_
  calc
    _ ≤ (Real.exp (attenuation j σ)) ^ ⌊γ*n⌋₊ :=
      pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,farModeBound,← mul_assoc]
      exact Real.exp_le_exp.mpr
        (mul_le_mul (Nat.floor_le (by positivity)) hu ha (by positivity))

/-- The estimate is uniform in J, even if the number of modes is superexponential. -/
theorem cutoff_odds_difference {n J : ℕ} {γ δ : ℝ} (hγ : 0 ≤ γ) (σ : ℕ → ℝ)
    (hσ : δ ≤ (n:ℝ) * σ n ^ 2) (hn : 0 < n) :
    let w := fun K => circlePosteriorOdds n ⌊γ*n⌋₊ K (σ n)
    let H := firstEvidence γ σ n
    ((J:ℝ) - min J n) / H ≤ w J - w (min J n) ∧
      w J - w (min J n) ≤ (J:ℝ) / H * farModeBound γ δ n := by
  have hp := zero_lt_one.trans_le (firstEvidence_ge_one γ σ n)
  dsimp only
  rcases le_or_gt J n with h|h
  · rw [min_eq_left h, sub_self, sub_self, zero_div]
    exact ⟨le_rfl,mul_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le) (Real.exp_pos _).le⟩
  rw [min_eq_right h.le]
  let H := firstEvidence γ σ n
  let z (k : ℕ) := circlePartition n ⌊γ*n⌋₊ (attenuation (k+2) (σ n))
  change _ ≤ (∑ k ∈ Finset.range (J-1), z k / H) -
    (∑ k ∈ Finset.range (n-1), z k / H) ∧
    (∑ k ∈ Finset.range (J-1), z k / H) - (∑ k ∈ Finset.range (n-1), z k / H) ≤ _
  rw [show J-1 = n-1+(J-n) by omega, Finset.sum_range_add,add_sub_cancel_left]
  constructor
  · have he : ((J:ℝ) - n) / H = ∑ _k ∈ Finset.range (J-n), 1 / H := by
      simp [Nat.cast_sub h.le,div_eq_mul_inv]
    rw [he]
    exact Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right
      (circlePartition_bounds n ⌊γ*n⌋₊ (b := attenuation (n-1+k+2) (σ n))
        (Real.exp_pos _).le).1 hp.le
  · calc
      _ ≤ ∑ _k ∈ Finset.range (J-n), farModeBound γ δ n / H :=
        Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right
          (far_mode_le hγ (show n ≤ n-1+k+2 by omega) hσ) hp.le
      _ = (((J-n:ℕ):ℝ) / H) * farModeBound γ δ n := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le J n) hp.le) (Real.exp_pos _).le

theorem cutoff_truncation_log (J : ℕ → ℕ) (hJ : Tendsto J atTop atTop) :
    Tendsto (fun n : ℕ => Real.log (min (J n) n : ℕ) / n) atTop (𝓝 0) := by
  refine sparse_log_linear_limit (fun n => (min (J n) n : ℕ)) (C := 1) ?_
  filter_upwards [hJ.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with n hj hn
  rw [one_mul]
  exact ⟨by exact_mod_cast le_min hj hn, by exact_mod_cast min_le_right (J n) n⟩

end TongWorld
end
