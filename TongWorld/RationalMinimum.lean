import TongWorld.CapacityDecision
import TongWorld.RationalBudget

/-! # Integer evaluation of the tensor minimum for rational squared tolerance -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

/-- Compute the common minimum using only the dimensions, modulus,
squared tolerance a/b and choice of coprimality convention. -/
def denominatorSearch (s R m a b : ℕ) (restrict : Bool) : ℕ :=
  capacityDecision (s+R) R m (signedSearch m s (s+R) a b)
    (integerAllowance (s+R) a b) restrict

variable {s R m a b : ℕ} {ε : ℝ}

theorem denominator_search (hs : 0 < s) (hm : 2 ≤ m) (ha : 0 < a) (hb : 0 < b)
    (he : 0 < ε) (heq : ε^2 = (a:ℝ)/b) (restrict : Bool) :
    denominatorSearch s R m a b restrict = capacityMinimum (Fin (s+R)) s R m ε restrict := by
  exact capacity_decision hm (signed_search hm hs (show 0 < s+R by omega) ha hb he heq)
    (integer_allowance hb heq) restrict

/-- The integer returned by the search gives the optimum for real outputs
even when the alphabets and support change. -/
theorem tensor_search {V J : Type*} {A : V → Type*}
    [Fintype V] [∀ v, Fintype (A v)] [Fintype J]
    (e : Fin (s+R) ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j)) (hi : ∀ i j, i ≠ j → IndependentBlock e (C i) (C j))
    (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m) (hk : sufficientCuts m s ≤ Fintype.card J)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → ∀ j, (tabulate (C j) Z).rank ≤ R)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) (heq : ε^2 = (a:ℝ)/b) (restrict : Bool) :
    tensorMinimum (supportTensor e) P m ε restrict = denominatorSearch s R m a b restrict :=
  (capacity_minimum e C hc hi (Fintype.card_fin _) hs hr hm hk P hp hz he restrict).trans
    (denominator_search hs hm ha hb he heq restrict).symm

theorem diagonal_search (J : Type*) [Fintype J]
    (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m) (hk : sufficientCuts m s ≤ 2^Fintype.card J-1)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) (heq : ε^2 = (a:ℝ)/b) (restrict : Bool) :
    let T := supportTensor (manyDiagonalWords (Fin (s+R)) J)
    let d := denominatorSearch s R m a b restrict
    tensorMinimum T (CPBound R) m ε restrict = d ∧ tensorMinimum T (EveryCut R) m ε restrict = d := by
  rw [denominator_search hs hm ha hb he heq]
  exact diagonal_capacity_minimum J (Fintype.card_fin _) hs hr hm hk he restrict

end TongWorld.ArithmeticCuts
