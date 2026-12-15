import TongWorld.OrderedGap
import TongWorld.OrderedLower
import TongWorld.SparseConcentration

/-! # Exponential concentration of the tilted squared amplitude -/

namespace TongWorld

open Filter
open private sparse_exponential_summable from TongWorld.SparseConcentration

theorem circleTiltedProb_stationary {n : ℕ} (hn : 0 < n) {γ b h δ : ℝ} (hγ : 0 ≤ γ)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hh : 0 ≤ h)
    (hs : h = 2 * (γ * b / (1 + b * besselRatio h ^ 2)) * besselRatio h)
    (h0 : h = 0 → γ * b ≤ 1) (hδ : 0 ≤ δ) :
    circleTiltedProb n ⌊γ * n⌋₊ b {θ | δ ≤ |orderParamSq θ - besselRatio h ^ 2|} ≤
      ((1 + b) * Real.exp (γ * b)) * n * Real.exp (-(γ * (b * δ)^2 / 16) * n) := by
  have hu := ordered_tail_mass hn hγ hb hb' hh hs h0 hδ
  have hl := circlePartition_ordered_lower hn hγ hb hb' hh hs
  unfold circleTiltedProb
  refine (div_le_div₀ (by positivity) hu (by positivity) hl).trans_eq ?_
  field_simp
  ring

/-- The exponent is explicit. In particular, it stays positive at the critical coupling. -/
theorem circle_exponential_concentration_att {γ b h : ℝ} (hγ : 0 < γ)
    (hb : 0 < b) (hb' : b ≤ 1) (hh : 0 ≤ h)
    (hs : h = 2 * (γ * b / (1 + b * besselRatio h ^ 2)) * besselRatio h)
    (h0 : h = 0 → γ * b ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      circleTiltedProb n ⌊γ * n⌋₊ b {θ | δ ≤ |orderParamSq θ - besselRatio h ^ 2|} ≤
        Real.exp (-(γ * (b * δ)^2 / 32) * n) := by
  let r := γ * (b * δ)^2 / 32
  let C := (1 + b) * Real.exp (γ * b)
  have hr : 0 < r := by unfold r; positivity
  have ht := (sparse_exponential_summable C hr).tendsto_atTop_zero
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds zero_lt_one)] with n hn ht'
  refine (circleTiltedProb_stationary hn hγ.le hb.le hb' hh hs h0 hδ.le).trans ?_
  rw [show -(γ * (b * δ)^2 / 16) * (n : ℝ) = -r * n + -r * n by unfold r; ring,
    Real.exp_add, ← mul_assoc]
  have hsmall : C * n * Real.exp (-r * n) < 1 := ht'
  exact mul_le_of_le_one_left (Real.exp_pos _).le hsmall.le

theorem circle_exponential_concentration {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h)
    (hs : h = 2 * (γ / (1 + besselRatio h ^ 2)) * besselRatio h) (h0 : h = 0 → γ ≤ 1) :
    CircleExponentialConcentration γ (besselRatio h) := by
  intro δ hδ
  refine ⟨γ * (1 * δ)^2 / 32, by positivity, ?_⟩
  exact circle_exponential_concentration_att hγ zero_lt_one le_rfl hh
    (by simpa only [mul_one, one_mul] using hs) (by simpa only [mul_one] using h0) hδ

end TongWorld
