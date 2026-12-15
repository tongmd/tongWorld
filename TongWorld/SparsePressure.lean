import TongWorld.SparseAverages
import TongWorld.SparseHaarBounds

/-! # Uniform simple graphs up to and including the tree threshold -/

noncomputable section
namespace TongWorld
open MeasureTheory Filter Topology

variable {n M j : ℕ} {γ b : ℝ}

theorem sparse_size_eventually (γ : ℝ) :
    ∀ᶠ n : ℕ in atTop, 4*(1+2*γ) ≤ (n:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

theorem sparse_floor_limit (hγ : 0 ≤ γ) :
    Tendsto (fun n : ℕ => (⌊γ*n⌋₊:ℝ) / n) atTop (𝓝 γ) :=
  (tendsto_nat_floor_mul_div_atTop hγ).comp tendsto_natCast_atTop_atTop

theorem sparse_card_eventually (hγ : 0 ≤ γ) :
    ∀ᶠ n : ℕ in atTop, 0 < Fintype.card (CircleGraphEnsemble n ⌊γ*n⌋₊) := by
  filter_upwards [sparse_size_eventually γ] with n hn
  exact sparse_ensemble_card_pos hγ (Nat.floor_le (mul_nonneg hγ (Nat.cast_nonneg n))) (by linarith)

theorem sparse_graph_floor (hb : 0 ≤ b) (j : ℕ) (G : CircleGraphEnsemble n M) :
    1 ≤ (2:ℝ)^M * circleGraphPartition G.val j b := by
  simpa only [shiftedPartition_eq, G.property] using shiftedPartition_ge_one G.val j hb

theorem mean_shift_identity (n M j : ℕ) (b : ℝ) :
    finiteMean (fun G : CircleGraphEnsemble n M => shiftedPartition G.val j b) =
      finiteMean (fun G : CircleGraphEnsemble n M => (2:ℝ)^M * circleGraphPartition G.val j b) := by
  apply congrArg finiteMean
  funext G
  rw [shiftedPartition_eq,G.property]

theorem sparse_first_moment (hj : 0 < j) (hγ : 0 ≤ γ) (hb : 0 ≤ b)
    (hb' : b ≤ 1) (ht : γ*b ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      finiteMean (fun G : CircleGraphEnsemble n ⌊γ*n⌋₊ =>
        (2:ℝ)^⌊γ*n⌋₊ * circleGraphPartition G.val j b) ≤ Real.exp 1 * n := by
  filter_upwards [eventually_gt_atTop 0] with n hp
  have hM := Nat.floor_le (mul_nonneg hγ (Nat.cast_nonneg n))
  rw [← mean_shift_identity]
  exact (mean_shiftedPartition_upper hp hb hb' j).trans (harmonicWeight_upper hp hj hγ hb hM ht)

theorem sparse_graph_pressures (hj : 0 < j) (hγ : 0 ≤ γ) (hb : 0 ≤ b)
    (hb' : b ≤ 1) (ht : γ*b ≤ 1) :
    Tendsto (fun n : ℕ => Real.log (finiteMean (fun G : CircleGraphEnsemble n ⌊γ*n⌋₊ =>
      circleGraphPartition G.val j b)) / n) atTop (𝓝 (-γ * Real.log 2)) ∧
    Tendsto (fun n : ℕ => finiteMean (fun G : CircleGraphEnsemble n ⌊γ*n⌋₊ =>
      Real.log (circleGraphPartition G.val j b)) / n) atTop (𝓝 (-γ * Real.log 2)) :=
  sparse_pressure_means (fun n => CircleGraphEnsemble n ⌊γ*n⌋₊) (fun n => ⌊γ*(n:ℝ)⌋₊)
    (fun _ G => circleGraphPartition G.val j b) (sparse_floor_limit hγ)
    (sparse_card_eventually hγ) (Eventually.of_forall fun _ => sparse_graph_floor hb j)
    (sparse_first_moment hj hγ hb hb' ht)

/-- Uniform marginal graph laws suffice. No independence is needed across sizes. -/
theorem sparse_graph_pressure_ae (hj : 0 < j) (hγ : 0 ≤ γ) (hb : 0 ≤ b)
    (hb' : b ≤ 1) (ht : γ*b ≤ 1) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ)
    (hZ : ∀ᶠ n : ℕ in atTop, ∃ G : Ω → CircleGraphEnsemble n ⌊γ*n⌋₊,
      (∀ g, MeasurableSet {ω | G ω = g} ∧
        μ.real {ω | G ω = g} = 1 / (Fintype.card (CircleGraphEnsemble n ⌊γ*n⌋₊) : ℝ)) ∧
      ∀ ω, Z n ω = circleGraphPartition (G ω).val j b) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => Real.log (Z n ω) / n) atTop (𝓝 (-γ * Real.log 2)) :=
  sparse_pressure_ae (fun n => CircleGraphEnsemble n ⌊γ*n⌋₊) (fun n => ⌊γ*(n:ℝ)⌋₊)
    (fun _ G => circleGraphPartition G.val j b) (sparse_floor_limit hγ)
    (sparse_card_eventually hγ) (Eventually.of_forall fun _ => sparse_graph_floor hb j)
    (sparse_first_moment hj hγ hb hb' ht) μ Z hZ

end TongWorld
end
