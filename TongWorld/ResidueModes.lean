import TongWorld.ResidueCP
import Mathlib.Data.ZMod.Basic

/-! # Integer changes of coordinates in the three tensor factors -/

namespace TongWorld.ArithmeticCuts

def modeChange {I J : Type*} [Fintype I] (T : I → I → I → ℤ) (A B C : J → I → ℤ)
    (x y z : J) : ℤ :=
  ∑ i, ∑ j, ∑ k, A x i * B y j * C z k * T i j k

def topSum {n : ℕ} (t : ℕ) (i j k : Fin n) : ℤ :=
  if i.val + j.val + k.val = t then 1 else 0

end TongWorld.ArithmeticCuts
