import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter MeasureTheory
open scoped Topology
namespace TongWorld

/-! # Logarithmic growth under a linear first-moment bound

A uniform draw from a finite ensemble realizes its arithmetic mean.
Exponential Markov bounds are summable at every fixed positive rate,
so the almost sure conclusion holds for any coupling across sizes.
-/

noncomputable section

/-- The uniform mean, with value zero on the empty type. -/
def finiteMean {I : Type*} [Fintype I] (f : I → ℝ) : ℝ :=
  (1 / (Fintype.card I : ℝ)) * ∑ i, f i

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A finite uniform law specified by the masses of its measurable fibers. -/
theorem finiteMean_integral {I : Type*} [Fintype I] (μ : Measure Ω) [IsFiniteMeasure μ]
    (G : Ω → I) (hG : ∀ i, MeasurableSet {ω | G ω = i} ∧
      μ.real {ω | G ω = i} = 1 / (Fintype.card I : ℝ)) (f : I → ℝ) :
    Integrable (fun ω => f (G ω)) μ ∧ (∫ ω, f (G ω) ∂μ) = finiteMean f := by
  classical
  let F (i : I) := {ω | G ω = i}.indicator (fun _ => f i)
  have hi (i : I) : Integrable (F i) μ := (integrable_const _).indicator (hG i).1
  have he : (fun ω => f (G ω)) = fun ω => ∑ i, F i ω := by
    funext ω
    simp [F, Set.indicator]
  change Integrable (fun ω => f (G ω)) μ ∧ (∫ ω, (fun x => f (G x)) ω ∂μ) = _
  rw [he]
  refine ⟨integrable_finset_sum _ fun i _ => hi i, ?_⟩
  rw [integral_finset_sum _ fun i _ => hi i, finiteMean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    unfold F
    rw [integral_indicator_const _ (hG i).1, (hG i).2, smul_eq_mul]

private theorem sparse_exponential_summable (C : ℝ) {η : ℝ} (hη : 0 < η) :
    Summable (fun n : ℕ => C * n * Real.exp (-η * n)) := by
  simpa only [pow_one, mul_assoc] using (Real.summable_pow_mul_exp_neg_nat_mul 1 hη).mul_left C

theorem sparse_log_linear_limit (X : ℕ → ℝ) {C : ℝ}
    (hX : ∀ᶠ n in atTop, 1 ≤ X n ∧ X n ≤ C * n) :
    Tendsto (fun n => Real.log (X n) / n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hX] with n hn
    exact ha.trans_le (div_nonneg (Real.log_nonneg hn.1) (Nat.cast_nonneg _))
  · intro η hη
    have ht := (sparse_exponential_summable C hη).tendsto_atTop_zero
    filter_upwards [hX, ht.eventually (gt_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with n hn hlt hn0
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn0 : (0:ℝ) < n),
      Real.log_lt_iff_lt_exp (zero_lt_one.trans_le hn.1)]
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at hlt
    exact hn.2.trans_lt hlt

/-- A Markov estimate at an exponential threshold. -/
theorem sparse_markov (μ : Measure Ω) (X : Ω → ℝ) (hX : Integrable X μ)
    (hx : ∀ ω, 1 ≤ X ω) {n : ℕ} {C : ℝ} (hmean : (∫ ω, X ω ∂μ) ≤ C * n) (η : ℝ) :
    μ.real {ω | Real.exp (η * n) ≤ X ω} ≤ C * n * Real.exp (-η * n) := by
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => zero_le_one.trans (hx ω)) hX _).trans hmean

/-- No independence or consistency between different sizes is required. -/
theorem sparse_log_linear_ae (μ : Measure Ω) [IsFiniteMeasure μ] (X : ℕ → Ω → ℝ)
    {C : ℝ} (hX : ∀ᶠ n in atTop, (∀ ω, 1 ≤ X n ω) ∧ Integrable (X n) μ ∧
      (∫ ω, X n ω ∂μ) ≤ C * n) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => Real.log (X n ω) / n) atTop (𝓝 0) := by
  have hb (η : ℝ) (hη : 0 < η) :
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω < Real.exp (η * n) := by
    let S (n : ℕ) := {ω | Real.exp (η * n) ≤ X n ω}
    have hs : Summable (fun n => μ.real (S n)) := by
      refine Summable.of_norm_bounded_eventually_nat _ (sparse_exponential_summable C hη) ?_
      filter_upwards [hX] with n hn
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact sparse_markov μ (X n) hn.2.1 hn.1 hn.2.2 η
    have hsum := (ENNReal.tsum_coe_ne_top_iff_summable_coe
      (f := fun n => (μ (S n)).toNNReal)).mpr hs
    simp only [ENNReal.coe_toNNReal (measure_ne_top μ _)] at hsum
    filter_upwards [ae_eventually_not_mem (s := S) (μ := μ) hsum] with ω hω
    exact hω.mono fun n hn => lt_of_not_ge hn
  have hall := ae_all_iff.mpr fun k : ℕ => hb (1 / ((k:ℝ) + 1)) (by positivity)
  filter_upwards [hall] with ω hω
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hX] with n hn
    exact ha.trans_le (div_nonneg (Real.log_nonneg (hn.1 ω)) (Nat.cast_nonneg _))
  · intro a ha
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt ha
    filter_upwards [hX, hω k, eventually_gt_atTop 0] with n hn hn' hn0
    refine lt_trans ?_ hk
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn0 : (0:ℝ) < n),
      Real.log_lt_iff_lt_exp (zero_lt_one.trans_le (hn.1 ω))]
    exact hn'

end
end TongWorld
