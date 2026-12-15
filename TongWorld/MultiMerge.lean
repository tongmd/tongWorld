import TongWorld.MergePrecision

/-! # Denominators when several products are allowed -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The denominator clears the sum. No rationality condition is imposed
on any particular term in its real CP decomposition. -/
def MultiFeasible (D : I → I → I) (m R d : ℕ) (ε : ℝ) : Prop :=
  0 < d ∧ ∃ (a b c : Fin R → I → ℝ) (A G : I → I → I → ℤ) (E : I → I → I → ℝ),
    (∀ i j k, ∑ l, a l i * b l j * c l k = (A i j k:ℝ)/d) ∧
    (∀ i j k, (∑ l, a l i * b l j * c l k) + (m:ℝ)*G i j k + E i j k =
      if D i j = k then 1 else 0) ∧
    (∑ i, ∑ j, ∑ k, E i j k ^ 2) ≤ ε^2 * (Fintype.card I:ℝ)^2

noncomputable def multiMinimum (D : I → I → I) (m R L r : ℕ) (ε : ℝ) : ℕ :=
  sInf {d | MultiFeasible D m R d ε ∧ d ≡ r [MOD L]}

end TongWorld.ArithmeticCuts
