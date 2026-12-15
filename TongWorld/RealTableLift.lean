import TongWorld.TwistedTable

/-! # Integral lifts of addition with real CP rank at most the group order -/

namespace TongWorld.ArithmeticCuts

/-- An integral tensor in the residue class of the addition table.
The real factors need not be integral. -/
def RealTableLift (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I] (m : ℕ) : Prop :=
  TwistedTable I m (fun _ _ => 1)

end TongWorld.ArithmeticCuts
