import TongWorld.MarkedEnumeration
import TongWorld.IntervalGrid

/-!
# Trimer counts on half-open intervals

A component of zero-based rank `i` among `D` components has location
`(i + 1) / D`. Products of interval marks give joint probability generating
functions for counts at these locations.
-/

namespace TongWorld.TemporalSelection

open scoped Classical
noncomputable section

/-- Count trimer components in the interval `(l,r]` of the condensation order. -/
def trimerIntervalCount (l r : ℝ) (sizes : List ℕ) : ℕ :=
  ((trimerRanks sizes).filter fun i : ℕ => ((i : ℝ) + 1) / sizes.length ∈ Set.Ioc l r).card

/-- Each trimer contributes one factor to every interval containing its location.
The identity also holds for overlapping intervals and the empty world. -/
theorem markedProduct_intervals {ι : Type*} [Fintype ι] (l r z : ι → ℝ) (sizes : List ℕ) :
    markedProduct (fun i => intervalMark l r z (((i : ℝ) + 1) / sizes.length)) sizes =
      ∏ j, (z j) ^ (trimerIntervalCount (l j) (r j) sizes) := by
  rw [markedProduct_eq_prod]
  unfold intervalMark
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Finset.prod_filter, Finset.prod_const]
  rfl

end
end TongWorld.TemporalSelection
