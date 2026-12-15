import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Integral lifts of weighted addition with real CP rank at most the group order -/

namespace TongWorld.ArithmeticCuts

/-- An integral tensor in the residue class of a weighted addition table.
The real factors need not be integral. -/
def TwistedTable (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I] (m : ℕ) (s : I → I → ℤ) : Prop :=
  ∃ (a b c : I → I → ℝ) (U : I → I → I → ℤ),
    (∀ i j k, ∑ l, a l i * b l j * c l k = (U i j k : ℝ)) ∧
    ∀ i j k, (m:ℤ) ∣ U i j k - (if i + j = k then s i j else 0)

end TongWorld.ArithmeticCuts
