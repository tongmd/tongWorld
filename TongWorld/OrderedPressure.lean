import TongWorld.OrderedUpper
import TongWorld.OrderedLower
import TongWorld.SparseConcentration

/-! # Variational pressure of the circle model at every finite edge density -/

namespace TongWorld

open Filter
open scoped Topology

/-- A linear upper prefactor and a constant lower prefactor disappear under
the normalized logarithm. -/
theorem pressure_of_exp_bounds {Z : ℕ → ℝ} {P D C : ℝ} (hD : 0 < D)
    (h : ∀ᶠ n : ℕ in atTop, Real.exp (n * P) / D ≤ Z n ∧
      Z n ≤ n * C * Real.exp (n * P)) :
    Tendsto (fun n => Real.log (Z n) / n) atTop (𝓝 P) := by
  let X (n : ℕ) := D * Z n / Real.exp (n * P)
  have hx : ∀ᶠ n in atTop, 1 ≤ X n ∧ X n ≤ (D * C) * n := by
    filter_upwards [h] with n hn
    unfold X
    rw [le_div_iff₀ (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _), one_mul]
    constructor
    · rw [mul_comm D]
      exact (div_le_iff₀ hD).mp hn.1
    · exact (mul_le_mul_of_nonneg_left hn.2 hD.le).trans_eq (by ring)
  have ht := ((sparse_log_linear_limit X hx).sub
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log D))).add
      (tendsto_const_nhds (x := P))
  rw [sub_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hz : 0 < Z n := lt_of_lt_of_le (by positivity) hn.1
  change Real.log (D * Z n / Real.exp (n * P)) / n - Real.log D / n + P = _
  rw [Real.log_div (mul_pos hD hz).ne' (Real.exp_pos _).ne',
    Real.log_mul hD.ne' hz.ne', Real.log_exp]
  field_simp
  ring

theorem circlePartition_pressure_bounds {n : ℕ} (hn : 0 < n) {γ b : ℝ}
    (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    Real.exp (n * circlePressure γ b) / (1 + b) ≤ circlePartition n ⌊γ * n⌋₊ b ∧
      circlePartition n ⌊γ * n⌋₊ b ≤
        n * Real.exp (1 + γ * b) * Real.exp (n * circlePressure γ b) := by
  obtain ⟨h, hh, hs, h0, hp⟩ := circlePressure_saddle (γ := γ) hb
  rw [hp]
  exact ⟨circlePartition_ordered_lower hn hγ hb hb' hh hs,
    circlePartition_ordered_upper hn hγ hb hh hs h0⟩

theorem circlePartition_pressure {γ b : ℝ} (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    Tendsto (fun n : ℕ => Real.log (circlePartition n ⌊γ * n⌋₊ b) / n)
      atTop (𝓝 (circlePressure γ b)) := by
  refine pressure_of_exp_bounds (Z := fun n => circlePartition n ⌊γ * n⌋₊ b)
    (D := 1 + b) (C := Real.exp (1 + γ * b)) (by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact circlePartition_pressure_bounds hn hγ hb hb'

end TongWorld
