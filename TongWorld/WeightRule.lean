import TongWorld.PolyDetect

/-! # Coordinate weights and the retained coefficient tensor -/

namespace TongWorld.ArithmeticCuts.TriCut
variable {n : ℕ}

/-- At total weight through d a triple must contain a marked index.
On the critical diagonal only weight d may occur in this range. -/
def DropOK (m : ℕ × ℕ × ℕ) (a b c : Fin n → ℕ) (d : ℕ) : Prop :=
  ∀ i j k : Fin n, a i+b j+c k ≤ d →
    (m.1.testBit i.val = true ∨ m.2.1.testBit j.val = true ∨ m.2.2.testBit k.val = true) ∧
    n ≤ i.val+j.val+k.val+1 ∧ (i.val+j.val+k.val+1 = n → a i+b j+c k = d)

/-- Retain the critical diagonal at total weight d. -/
def initial (K : Type*) [Field K] (a b c : Fin n → ℕ) (d : ℕ) : Table n K :=
  fun i j k => if a i+b j+c k=d ∧ i.val+j.val+k.val+1=n then 1 else 0

end TongWorld.ArithmeticCuts.TriCut
