import TongWorld.SparsePressure
import TongWorld.OrderedPressure
import TongWorld.HarmonicPartition

/-! # Annealed pressure on simple graphs at every finite density -/

noncomputable section
namespace TongWorld
open Filter Topology

variable {n M j : ℕ} {γ b : ℝ}

def graphAnnealed (n M j : ℕ) (b : ℝ) :=
  finiteMean (fun G : CircleGraphEnsemble n M => circleGraphPartition G.val j b)

theorem graphAnnealed_compare (hj : 0 < j) (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hn : 4*(1+2*γ) ≤ (n:ℝ)) (hM : (M:ℝ) ≤ γ*n) :
    Real.exp (-4*γ*(1+2*γ)) * circlePartition n M b ≤ 2^M * graphAnnealed n M j b ∧
      2^M * graphAnnealed n M j b ≤ circlePartition n M b := by
  have hp : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  rw [graphAnnealed,← finiteMean_const_mul,← mean_shift_identity,← harmonicWeight_eq_partition hj]
  exact ⟨mean_shiftedPartition_lower hγ hM hn hb hb' j,mean_shiftedPartition_upper hp hb hb' j⟩

theorem graphAnnealed_gap (hj : 0 < j) (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hn : 4*(1+2*γ) ≤ (n:ℝ)) (hM : (M:ℝ) ≤ γ*n) :
    let gap := Real.log (circlePartition n M b) - M*Real.log 2 - Real.log (graphAnnealed n M j b)
    0 ≤ gap ∧ gap ≤ 4*γ*(1+2*γ) := by
  have h := graphAnnealed_compare hj hγ hb hb' hn hM
  have hp := zero_lt_one.trans_le (circlePartition_bounds n M hb).1
  have ha := mul_pos (Real.exp_pos _) hp |>.trans_le h.1
  have hz : 0 < graphAnnealed n M j b := pos_of_mul_pos_right ha (by positivity)
  have h₁ := Real.log_le_log (mul_pos (Real.exp_pos _) hp) h.1
  have h₂ := Real.log_le_log ha h.2
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp,
    Real.log_mul (by positivity) hz.ne',Real.log_pow] at h₁
  rw [Real.log_mul (by positivity) hz.ne',Real.log_pow] at h₂
  dsimp only
  constructor <;> linarith

theorem graphAnnealed_pressure (hj : 0 < j) (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    Tendsto (fun n : ℕ => Real.log (graphAnnealed n ⌊γ*n⌋₊ j b) / n) atTop
      (𝓝 (circlePressure γ b - γ * Real.log 2)) := by
  have hl := (circlePartition_pressure hγ hb hb').sub ((sparse_floor_limit hγ).mul_const (Real.log 2))
  have hl' := hl.sub (tendsto_const_div_atTop_nhds_zero_nat (4*γ*(1+2*γ)))
  rw [sub_zero] at hl'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' hl ?_ ?_
  · filter_upwards [sparse_size_eventually γ] with n hn
    have hu := (graphAnnealed_gap hj hγ hb hb' hn
      (Nat.floor_le (mul_nonneg hγ (Nat.cast_nonneg n)))).2
    rw [div_mul_eq_mul_div,← sub_div,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · filter_upwards [sparse_size_eventually γ] with n hn
    have hu := (graphAnnealed_gap hj hγ hb hb' hn
      (Nat.floor_le (mul_nonneg hγ (Nat.cast_nonneg n)))).1
    rw [div_mul_eq_mul_div,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end TongWorld
end
