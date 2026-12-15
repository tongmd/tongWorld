import TongWorld.CycleSequence

/-! # Cubic and quartic recurrence operators on the seven-element cycle -/

namespace TongWorld.ArithmeticCuts

def sevenC (a b c : ℤ) (x : ℕ → ℤ) (k : ℕ) : ℤ :=
  x (k+3) + a*x (k+2) + b*x (k+1) + c*x k

def sevenQ (u v w z : ℤ) (x : ℕ → ℤ) (k : ℕ) : ℤ :=
  x (k+4) + u*x (k+3) + v*x (k+2) + w*x (k+1) + z*x k

end TongWorld.ArithmeticCuts
