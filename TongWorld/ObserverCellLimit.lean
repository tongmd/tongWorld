import TongWorld.ObserverCellERM

/-! # Vanishing cost of fitting independent cell noise

A fixed positive deviation has an exponential penalty in the area.
The logarithm of the code count grows only linearly in the two side lengths.
No condition on the aspect ratio is needed.
-/

noncomputable section
open Filter Topology
namespace TongWorld.ObserverExtension

variable (K D : Type*) [Fintype K] [Fintype D] [Nonempty K] [Nonempty D]

theorem cellPenalty_le {r c : ℕ} {t : ℝ}
    (hr : 2 * Real.log (Fintype.card K) ≤ (r : ℝ) * t^2)
    (hc : 2 * Fintype.card K * Real.log (Fintype.card D) ≤ (c : ℝ) * t^2) :
    (Fintype.card K : ℝ)^c * (Fintype.card D : ℝ)^(r * Fintype.card K) *
      Real.exp (-2 * (r : ℝ) * c * t^2) ≤ Real.exp (-((r : ℝ) * c * t^2)) := by
  have hk : 0 < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he (x : ℝ) (hx : 0 < x) (n : ℕ) : x^n = Real.exp (n * Real.log x) := by
    rw [Real.exp_nat_mul, Real.exp_log hx]
  rw [he _ hk, he _ hd, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg c),
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg r)]

theorem cellPenalty_tendsto {α : Type*} {l : Filter α} {r c : α → ℕ}
    (hr : Tendsto r l atTop) (hc : Tendsto c l atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => (Fintype.card K : ℝ)^c n *
      (Fintype.card D : ℝ)^(r n * Fintype.card K) *
      Real.exp (-2 * (r n : ℝ) * c n * t^2)) l (𝓝 0) := by
  have hu : Tendsto (fun n => (r n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hr
  have hv : Tendsto (fun n => (c n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hc
  have ht₂ := sq_pos_of_pos ht
  have harea := ((hu.atTop_mul_atTop₀ hv).atTop_mul_const ht₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harea))
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [(hu.atTop_mul_const ht₂).eventually_ge_atTop
    (2 * Real.log (Fintype.card K)), (hv.atTop_mul_const ht₂).eventually_ge_atTop
    (2 * Fintype.card K * Real.log (Fintype.card D))] with n hn hn'
  exact cellPenalty_le K D hn hn'

theorem cellPenalty_diag_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (Fintype.card K : ℝ)^n *
      (Fintype.card D : ℝ)^(n * Fintype.card K) *
      Real.exp (-2 * (n : ℝ) * n * t^2)) atTop (𝓝 0) :=
  cellPenalty_tendsto K D (r := id) (c := id) tendsto_id tendsto_id ht

end TongWorld.ObserverExtension
end
