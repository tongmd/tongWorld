import TongWorld.CutoffTail

/-!
# Posterior probabilities from centered cutoff odds

Adding back the scaled cutoff determines the full odds. Their
nonnegativity ensures that the reciprocal map is continuous at every
finite denominator limit without assumptions on the centered limit.
-/

namespace TongWorld
open Filter Topology

private theorem cutoff_odds_nonneg (n N K : ℕ) (s : ℝ) :
    0 ≤ circlePosteriorOdds n N K s := by
  unfold circlePosteriorOdds
  have hp (j : ℕ) : 0 ≤ circlePartition n N (attenuation j s) :=
    zero_le_one.trans (circlePartition_bounds n N (Real.exp_pos _).le).1
  exact Finset.sum_nonneg fun k _ => div_nonneg (hp (k+2)) (hp 1)

variable {γ θ ρ : ℝ} {σ : ℕ → ℝ} {J : ℕ → ℕ}

/-- A finite scaled cutoff adds to the limiting centered odds. -/
theorem cutoff_posterior_finite
    (h : Tendsto (fun n => circlePosteriorOdds n ⌊γ*n⌋₊ (J n) (σ n) -
      (J n : ℝ) / firstEvidence γ σ n) atTop (𝓝 θ))
    (hr : Tendsto (fun n => (J n : ℝ) / firstEvidence γ σ n) atTop (𝓝 ρ)) :
    Tendsto (fun n => circleFirstPosterior n ⌊γ*n⌋₊ (J n) (σ n))
      atTop (𝓝 (1 + θ + ρ)⁻¹) := by
  have ht : Tendsto (fun n => circlePosteriorOdds n ⌊γ*n⌋₊ (J n) (σ n))
      atTop (𝓝 (θ + ρ)) := by
    simpa only [sub_add_cancel] using h.add hr
  have hp : 0 ≤ θ + ρ :=
    ge_of_tendsto ht (Eventually.of_forall fun _ => cutoff_odds_nonneg _ _ _ _)
  rw [add_assoc]
  exact (ht.const_add 1).inv₀ (by linarith)

/-- An unbounded scaled cutoff overwhelms any finite centered limit. -/
theorem cutoff_posterior_infinite
    (h : Tendsto (fun n => circlePosteriorOdds n ⌊γ*n⌋₊ (J n) (σ n) -
      (J n : ℝ) / firstEvidence γ σ n) atTop (𝓝 θ))
    (hr : Tendsto (fun n => (J n : ℝ) / firstEvidence γ σ n) atTop atTop) :
    Tendsto (fun n => circleFirstPosterior n ⌊γ*n⌋₊ (J n) (σ n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => circlePosteriorOdds n ⌊γ*n⌋₊ (J n) (σ n)) atTop atTop := by
    refine (hr.atTop_add h).congr fun n => ?_
    ring
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 ht)

/-- When the centered odds vanish, concentration on the first mode is
equivalent to a vanishing scaled cutoff. -/
theorem cutoff_posterior_one_iff
    (h : Tendsto (fun n => circlePosteriorOdds n ⌊γ*n⌋₊ (J n) (σ n) -
      (J n : ℝ) / firstEvidence γ σ n) atTop (𝓝 0)) :
    Tendsto (fun n => circleFirstPosterior n ⌊γ*n⌋₊ (J n) (σ n)) atTop (𝓝 1) ↔
      Tendsto (fun n => (J n : ℝ) / firstEvidence γ σ n) atTop (𝓝 0) := by
  constructor
  · intro hp
    have ht := ((hp.inv₀ one_ne_zero).sub h).sub_const 1
    rw [inv_one, sub_zero, sub_self] at ht
    refine ht.congr fun n => ?_
    rw [circleFirstPosterior, inv_inv]
    ring
  · intro hr
    simpa only [add_zero, inv_one] using cutoff_posterior_finite h hr

end TongWorld
