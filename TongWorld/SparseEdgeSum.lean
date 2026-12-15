import TongWorld.SparseCircle
import TongWorld.SparseSampling

/-! # Complete-graph averages of the angular edge weights -/
noncomputable section
open MeasureTheory Filter
namespace TongWorld
variable {n M : ℕ} {j : ℕ} {b γ : ℝ}

theorem shiftedEdge_sum (hn : 0 < n) (j : ℕ) (b : ℝ) (θ : Fin n → ℝ) :
    2 * (∑ e, shiftedEdge j b θ e) =
      (n:ℝ)^2 * (1 + b * harmonicPower j θ) - n * (1+b) := by
  let w (i k : Fin n) := 1 + b * Real.cos ((j:ℝ) * (θ i - θ k))
  have hs (i k) : w i k = w k i := by
    unfold w
    rw [← neg_sub (θ i) (θ k),mul_neg,Real.cos_neg]
  have diag : (∑ i, w i i) = (n:ℝ) * (1+b) := by simp [w,mul_add]
  have hsum : (∑ i, ∑ k, Real.cos ((j:ℝ) * (θ i - θ k))) =
      (n:ℝ)^2 * harmonicPower j θ := by
    simp_rw [mul_sub,Real.cos_sub,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    unfold harmonicPower orderParamSq
    field_simp
    ring
  have hw : (∑ i, ∑ k, w i k) = (n:ℝ)^2 * (1 + b * harmonicPower j θ) := by
    simp only [w,Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← Finset.mul_sum,hsum]
    ring
  exact (circle_edge_sum w hs).trans (by rw [hw,diag])

theorem shiftedEdge_sum_bounds (hn : 0 < n) (j : ℕ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (θ : Fin n → ℝ) :
    let X := 1 + b * harmonicPower j θ
    (n:ℝ)^2 / 2 * X - n ≤ ∑ e, shiftedEdge j b θ e ∧
    (∑ e, shiftedEdge j b θ e) ≤ (n:ℝ)^2 / 2 * X := by
  have h := shiftedEdge_sum hn j b θ
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hb
  have hu := mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α := ℝ) n)
  dsimp only
  constructor <;> linarith

def harmonicWeight (j M : ℕ) (b : ℝ) (θ : Fin n → ℝ) : ℝ :=
  (1 + b * harmonicPower j θ)^M

theorem harmonicWeight_integrable (n j M : ℕ) (hb : 0 ≤ b) :
    Integrable (harmonicWeight j M b) (circleProduct n) := by
  have hc : Continuous (harmonicWeight (n := n) j M b) :=
    (continuous_const.add (continuous_const.mul (harmonicPower_continuous j))).pow _
  refine (integrable_const ((1+b)^M)).mono' hc.aestronglyMeasurable (Eventually.of_forall ?_)
  intro θ
  have h := harmonicPower_mem j θ
  have h0 := mul_nonneg hb h.1
  unfold harmonicWeight
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left h.2 hb]) M

theorem weight_exponential (hM : (M:ℝ) ≤ γ*n) (hb : 0 ≤ b) (j : ℕ) (θ : Fin n → ℝ) :
    harmonicWeight j M b θ ≤ Real.exp (γ*b*n*harmonicPower j θ) := by
  have h0 := mul_nonneg hb (harmonicPower_mem j θ).1
  unfold harmonicWeight
  calc
    _ ≤ Real.exp (b * harmonicPower j θ)^M :=
      pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) M
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hM h0]

end TongWorld
end
