import TongWorld.SwitchBits
import TongWorld.SwitchRescue

/-! # Delayed pivots and terminal tests -/

namespace TongWorld.ArithmeticCuts.Pencil.Duo

def lateCheck (p : Ladder) (src : List ℕ) (s m u : ℕ) : Leaf :=
  fun full y w =>
    if w % 8 = 0 then full && level p y == 3
    else rescue src s m u y w

def LaterChecked (p : Ladder) (src : List ℕ) (s m u q : ℕ) : Prop :=
  src = [] ∨ (u+s ≤ m-s ∧ src.all (fun x => x.testBit s) = true ∧
    Checked (lateCheck p src s m u) m q 0)

structure Verified (m q u : ℕ) (p : Ladder) : Prop where
  plain : Checked (baseCheck p m u q) m q 0
  first : LaterChecked p p.later 1 m u q
  second : LaterChecked p p.last 2 m u q

end TongWorld.ArithmeticCuts.Pencil.Duo
