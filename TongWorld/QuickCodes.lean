import TongWorld.QuickRows

/-! # Encoding a factored mask by one binary column -/

namespace TongWorld.ArithmeticCuts.TriCut.Quick

/-- Repeat the low m-1 bits in consecutive words of width m-1.
Keeping every m-th bit places each at the beginning of its row.
The final bit is inserted separately. -/
def spread (m c : ℕ) : ℕ :=
  let k := m-1
  let top := (1 <<< (m*k))-1
  let copies := top / ((1 <<< k)-1)
  let heads := top / ((1 <<< m)-1)
  ((c % (1 <<< k) * copies) &&& heads) ||| ((c >>> k) <<< (m*k))

/-- Both projections are checked against the original definition. -/
def coded {labels : List ℕ} (mask col : ℕ) (h : Rows.stripe labels 1 mask 1 = col ∧
    Rows.stripe labels labels.length mask 1 = spread labels.length col) : Factor labels :=
  ⟨mask,col,spread labels.length col,h⟩

end TongWorld.ArithmeticCuts.TriCut.Quick
