import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.ModEq

/-! # Real CP decompositions of an integral residue class -/

namespace TongWorld.ArithmeticCuts

def ResidueCP {I : Type*} (M R : ℕ) (T : I → I → I → ℤ) : Prop :=
  ∃ (a b c : Fin R → I → ℝ) (U : I → I → I → ℤ),
    (∀ i j k, ∑ l, a l i * b l j * c l k = (U i j k:ℝ)) ∧
    ∀ i j k, U i j k ≡ T i j k [ZMOD (M:ℤ)]

end TongWorld.ArithmeticCuts
