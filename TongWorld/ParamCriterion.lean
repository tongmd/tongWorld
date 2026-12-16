import TongWorld.PencilBridge
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # A three-slice rank test over a rational function field -/

namespace TongWorld.ArithmeticCuts.Pencil
open TriCut
variable {n : ℕ} {K : Type*} [Field K]

noncomputable def paramTable (B : Table n K) : Table n (RatFunc K) :=
  fun i j k => RatFunc.C (B i j k)

noncomputable def paramVec (f : V n K) : V n (RatFunc K) :=
  fun i => RatFunc.C (f i)

variable [NeZero n]

/-- Only the second contraction varies. The two endpoints may be
chosen independently in the ground field. -/
def Param (L : ℕ) (B : Table n K) : Prop :=
  ∃ f g h : V n K, 2*L ≤
    (block (slice (paramTable B) (paramVec f))
      (slice (paramTable B) (fun i => (1-RatFunc.X) * paramVec g i + RatFunc.X * paramVec h i))
      (slice (paramTable B) (Pi.single 0 1))).rank

/-- A rank bound in any cyclic ordering suffices. -/
def ParamTest (n R L : ℕ) (K : Type*) [Field K] [NeZero n] : Prop :=
  ∀ {A B : Table n K}, Splits A B →
    (flat A).rank ≤ R → (flat (turn A)).rank ≤ R →
    (flat (turn (turn A))).rank ≤ R →
    Param L B ∨ Param L (turn B) ∨ Param L (turn (turn B))

end TongWorld.ArithmeticCuts.Pencil
