import TongWorld.MiddleChoice
import TongWorld.ParamCriterion

/-! # Two shifts in the source kernel and two independent parameters -/

namespace TongWorld.ArithmeticCuts.Pencil
open TriCut
variable {n : ℕ} {K : Type*} [Field K]

/-- A closed set of unanchored coordinates in the suffix must be empty.
The two endpoints of each active edge are either both present or both absent. -/
def SafePair (Y : Fin n → Prop) (u a b : ℕ) : Prop :=
  ∃ c ≤ n-u, ∀ J : ℕ → Prop, (∀ j, J j → c ≤ j ∧ j < n) →
    (∀ i : Fin n, Y i → ¬J i.val) →
    (∀ i : Fin n, Y i → c ≤ i.val+a → i.val+a<n → (J (i.val+a) ↔ J (i.val+b))) →
    ∀ j, ¬ J j

/-- Arithmetic progression in a vector space, with indeterminate step. -/
noncomputable def lineVec (g h : V n K) : V n (RatFunc K) :=
  fun i => RatFunc.C (g i) + RatFunc.X * RatFunc.C (h i)

variable [NeZero n]

/-- The first parameter combines shifts, the second combines the two targets. -/
def DuoParam (L : ℕ) (B : Table n K) : Prop :=
  ∃ f g g' h h' : V n K, 2*L ≤
    (block (slice (paramTable (paramTable B)) (paramVec (paramVec f)))
      (slice (paramTable (paramTable B)) (fun i =>
        (1-RatFunc.X)*paramVec (lineVec g g') i + RatFunc.X*paramVec (lineVec h h') i))
      (slice (paramTable (paramTable B)) (Pi.single 0 1))).rank

def DuoTest (n R L : ℕ) (K : Type*) [Field K] [NeZero n] : Prop :=
  ∀ {A B : Table n K}, Splits A B →
    (flat A).rank ≤ R → (flat (turn A)).rank ≤ R →
    (flat (turn (turn A))).rank ≤ R →
    DuoParam L B ∨ DuoParam L (turn B) ∨ DuoParam L (turn (turn B))

end TongWorld.ArithmeticCuts.Pencil
