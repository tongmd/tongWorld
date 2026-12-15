import TongWorld.OrderedSelection
import TongWorld.OrderedEvidence
import TongWorld.CutoffExcess

/-! # Subtracting the unit evidence per candidate

For any diverging cutoff the corrected odds have a finite limit, even
if the ratio of the cutoff to first-mode evidence has no limit.
-/

noncomputable section
namespace TongWorld
open Filter Topology

variable {γ c : ℝ} (hγ : 1 < γ) (σ : ℕ → ℝ) (hσ : Tendsto σ atTop (𝓝 0))
    (J : ℕ → ℕ)
include hγ hσ

theorem centered_cutoff_transfer {δ L : ℝ} (hδ : 0 < δ)
    (hs : ∀ᶠ n : ℕ in atTop, δ ≤ (n:ℝ)*σ n^2)
    (h : Tendsto (fun n => circlePosteriorOdds n ⌊γ*n⌋₊ (min (J n) n) (σ n))
      atTop (𝓝 L)) :
    Tendsto (fun n => circlePosteriorOdds n ⌊γ*n⌋₊ (J n) (σ n) -
      (J n:ℝ) / firstEvidence γ σ n) atTop (𝓝 L) := by
  have h0 := circleEvidence_dominates hγ σ hσ
  have hu := h.add (((h0.const_mul γ).mul (farModeBound_limit γ hδ)).mul_const
    (1-Real.exp (-δ))⁻¹)
  have hl := h.sub h0
  simp only [mul_zero,zero_mul,add_zero] at hu
  rw [sub_zero] at hl
  have hg := (zero_lt_one.trans hγ).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hs,eventually_gt_atTop 0] with n hsn hn
    have hlow := (cutoff_odds_difference (J := J n) hg σ hsn hn).1
    have hpos := (zero_le_one.trans (firstEvidence_ge_one γ σ n))
    have hle : ((J n:ℝ) - n) / firstEvidence γ σ n ≤
        circlePosteriorOdds n ⌊γ*n⌋₊ (J n) (σ n) -
          circlePosteriorOdds n ⌊γ*n⌋₊ (min (J n) n) (σ n) :=
      (div_le_div_of_nonneg_right (sub_le_sub_left
        (Nat.cast_le.mpr (min_le_right (J n) n)) _) hpos).trans hlow
    rw [sub_div] at hle
    unfold firstEvidence at *
    linarith only [hle]
  · filter_upwards [hs,eventually_gt_atTop 0] with n hsn hn
    have hhi := cutoff_excess_upper (J := J n) hg hδ σ hsn hn
    dsimp only at hhi ⊢
    unfold firstEvidence at *
    linarith only [hhi]

theorem centered_cutoff_finite (hJ : Tendsto J atTop atTop) (hc : 0 < c)
    (hs : Tendsto (fun n : ℕ => (n:ℝ)*σ n^2) atTop (𝓝 c)) :
    Tendsto (fun n => circlePosteriorOdds n ⌊γ*n⌋₊ (J n) (σ n) -
      (J n:ℝ) / firstEvidence γ σ n) atTop (𝓝 (thetaOdds γ c)) :=
  centered_cutoff_transfer hγ σ hσ J (half_pos hc)
    ((hs.eventually (lt_mem_nhds (half_lt_self hc))).mono fun _ h => h.le) (ordered_low_modes hγ σ hσ J hJ hc hs)

theorem centered_cutoff_infinite (hJ : Tendsto J atTop atTop)
    (hs : Tendsto (fun n : ℕ => (n:ℝ)*σ n^2) atTop atTop) :
    Tendsto (fun n => circlePosteriorOdds n ⌊γ*n⌋₊ (J n) (σ n) -
      (J n:ℝ) / firstEvidence γ σ n) atTop (𝓝 0) :=
  centered_cutoff_transfer hγ σ hσ J zero_lt_one
    (hs.eventually (eventually_ge_atTop 1)) (ordered_low_modes_infinite hγ σ hσ J hJ hs)

end TongWorld
end
