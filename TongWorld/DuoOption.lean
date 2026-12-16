import TongWorld.DuoRule

/-! # A pivot criterion for two affine families of contractions -/

namespace TongWorld.ArithmeticCuts.Pencil
open TriCut Module
variable {n : ℕ}

/-- A single displacement reaches every hole in the requested suffix. -/
def SafeShift (Y : Fin n → Prop) (u a : ℕ) : Prop :=
  ∀ j : Fin n, n-u ≤ j.val → ¬ Y j → ∃ i : Fin n, Y i ∧ i.val + a = j.val

/-- A source pivot, or a pair of source pivots, filling the target. -/
def Options (X Y : Fin n → Prop) (t u : ℕ) : Prop :=
  (∃ i : Fin n, X i ∧ t < i.val ∧ SafeShift Y u (i.val-t)) ∨
  (∃ i j : Fin n, X i ∧ X j ∧ t < i.val ∧ i.val < j.val ∧ SafePair Y u (i.val-t) (j.val-t))

def DuoCriterion (n R d : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ {t : ℕ} {X S : Submodule K (V n K)}, t ≤ R → d+2 ≤ t →
    n-R ≤ finrank K X → n-R ≤ finrank K S →
    X ≤ tail n K t → S ≤ tail n K t → PreferMissing X S t →
    Options (Pivot X) (Pivot S) t (t-d)

end TongWorld.ArithmeticCuts.Pencil
