import TongWorld.InterventionRepair
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-! # Repair under heterogeneous intervention prices

The charged resource is the actual sum of the prices of replaced constraints.
Every strictly positive price vector gives the same zero-budget obstruction,
so the temporal-selection gap persists throughout the positive price cone.
-/

namespace TongWorld.InterventionRepair
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

noncomputable def weightedCost (price : V → ℝ) (clamps : Finset V) : ℝ :=
  ∑ v ∈ clamps, price v

def WeightedWithinBudget (parent : V → Option V) (bias : V → Bool)
    (price : V → ℝ) (budget : ℝ) : Prop :=
  ∃ clamps : Finset V, weightedCost price clamps ≤ budget ∧
    Repairable parent bias clamps

omit [DecidableEq V] in
theorem weightedCost_unit (clamps : Finset V) :
    weightedCost (fun _ => 1) clamps = (clamps.card : ℝ) := by
  simp [weightedCost]

theorem weightedWithinBudget_unit_iff (parent : V → Option V) (bias : V → Bool)
    (budget : ℕ) :
    WeightedWithinBudget parent bias (fun _ => 1) (budget : ℝ) ↔
      WithinBudget parent bias budget := by
  constructor
  · rintro ⟨clamps, hc, hs⟩
    refine ⟨clamps, ?_, hs⟩
    simpa [weightedCost_unit] using hc
  · rintro ⟨clamps, hc, hs⟩
    refine ⟨clamps, ?_, hs⟩
    simpa [weightedCost_unit] using hc

omit [DecidableEq V] in
theorem weightedCost_nonneg (price : V → ℝ) (hprice : ∀ v, 0 ≤ price v)
    (clamps : Finset V) : 0 ≤ weightedCost price clamps := by
  exact Finset.sum_nonneg (fun v _ => hprice v)

omit [DecidableEq V] in
theorem weightedCost_pos (price : V → ℝ) (hprice : ∀ v, 0 < price v)
    (clamps : Finset V) (hne : clamps.Nonempty) :
    0 < weightedCost price clamps := by
  obtain ⟨v, hv⟩ := hne
  exact (hprice v).trans_le
    (Finset.single_le_sum (fun u _ => (hprice u).le) hv)

omit [DecidableEq V] in
theorem weightedCost_eq_zero_iff (price : V → ℝ) (hprice : ∀ v, 0 < price v)
    (clamps : Finset V) : weightedCost price clamps = 0 ↔ clamps = ∅ := by
  constructor
  · intro hz
    by_contra hne
    have hp := weightedCost_pos price hprice clamps (Finset.nonempty_iff_ne_empty.2 hne)
    exact hp.ne' hz
  · intro h
    subst clamps
    simp [weightedCost]

/-- Zero budget can change no equation when every intervention has positive cost. -/
theorem weightedWithinBudget_zero_iff (parent : V → Option V) (bias : V → Bool)
    (price : V → ℝ) (hprice : ∀ v, 0 < price v) :
    WeightedWithinBudget parent bias price 0 ↔ Repairable parent bias ∅ := by
  constructor
  · rintro ⟨clamps, hc, hs⟩
    have hz : weightedCost price clamps = 0 :=
      le_antisymm hc (weightedCost_nonneg price (fun v => (hprice v).le) clamps)
    have he := (weightedCost_eq_zero_iff price hprice clamps).1 hz
    exact he ▸ hs
  · intro hs
    exact ⟨∅, by simp [weightedCost], hs⟩

theorem acyclic_weightedWithinBudget [Fintype V]
    (parent : V → Option V) (bias : V → Bool) (price : V → ℝ)
    (budget : ℝ) (hbudget : 0 ≤ budget)
    (hacyclic : ∀ v, ¬ Relation.TransGen (ParentEdge parent) v v) :
    WeightedWithinBudget parent bias price budget := by
  refine ⟨∅, ?_, ?_⟩
  · simpa [weightedCost] using hbudget
  · exact (minimumRepair_eq_zero_iff parent bias).1
      (acyclic_minimumRepair_zero parent bias hacyclic)

theorem odd_triangle_not_weightedWithinBudget_zero
    (parent : V → Option V) (bias : V → Bool) (price : V → ℝ)
    (hprice : ∀ v, 0 < price v) (u v w : V)
    (hu : parent u = some v) (hv : parent v = some w)
    (hw : parent w = some u)
    (hodd : Bool.xor (Bool.xor (bias u) (bias v)) (bias w) = true) :
    ¬ WeightedWithinBudget parent bias price 0 := by
  intro h
  exact odd_triangle_not_repairable parent bias u v w hu hv hw hodd
    ((weightedWithinBudget_zero_iff parent bias price hprice).1 h)

/-- The same obstruction applies at any budget below all three repair prices. -/
theorem odd_triangle_not_weightedWithinBudget_of_lt_prices
    (parent : V → Option V) (bias : V → Bool) (price : V → ℝ)
    (hprice : ∀ v, 0 ≤ price v) (budget : ℝ) (u v w : V)
    (hu : parent u = some v) (hv : parent v = some w)
    (hw : parent w = some u)
    (hodd : Bool.xor (Bool.xor (bias u) (bias v)) (bias w) = true)
    (hbu : budget < price u) (hbv : budget < price v) (hbw : budget < price w) :
    ¬ WeightedWithinBudget parent bias price budget := by
  rintro ⟨clamps, hc, values, state, hs⟩
  have hle : ∀ z ∈ clamps, price z ≤ budget := by
    intro z hz
    exact (Finset.single_le_sum (fun j _ => hprice j) hz).trans hc
  rcases odd_triangle_needs_clamp parent bias u v w hu hv hw hodd clamps values state hs with
    h | h | h
  · exact (not_le_of_gt hbu) (hle u h)
  · exact (not_le_of_gt hbv) (hle v h)
  · exact (not_le_of_gt hbw) (hle w h)

theorem weightedWithinBudget_of_totalCost_le [Fintype V]
    (parent : V → Option V) (bias : V → Bool) (price : V → ℝ)
    (budget : ℝ) (hbudget : weightedCost price Finset.univ ≤ budget) :
    WeightedWithinBudget parent bias price budget := by
  exact ⟨Finset.univ, hbudget, fun _ => false, fun _ => false,
    all_clamped_satisfies parent bias _⟩

/-- If overrides are free, every network can be repaired at zero budget. -/
theorem zero_prices_weightedWithinBudget [Fintype V]
    (parent : V → Option V) (bias : V → Bool) :
    WeightedWithinBudget parent bias (fun _ => 0) 0 := by
  apply weightedWithinBudget_of_totalCost_le
  simp [weightedCost]

end TongWorld.InterventionRepair
