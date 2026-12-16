import TongWorld.QuickCodes

/-! # Binary columns for nonempty tables of masks -/

namespace TongWorld.ArithmeticCuts.TriCut.Quick

/-- Each matching label contributes one bit at its own stride. -/
def hits (d a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: l => Nat.lor (if Nat.beq (Nat.land b a) a then 1 else 0)
      (Nat.shiftLeft (hits d a l) d)

private theorem hits_eq (l : List ℕ) {d : ℕ} (hd : 0 < d) (a : ℕ) :
    Rows.stripe l d a 1 = hits d a l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : (Nat.beq (Nat.land b a) a = true) = (b &&& a = a) := by simp; rfl
    change ((if b &&& a = a then 1 % 2^d else 0) ||| (Rows.stripe l d a 1 <<< d)) = _
    simp only [hits,hb,ih,Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : d ≠ 0))]
    rfl

def strided {l : List ℕ} (h : 0 < l.length) (a col : ℕ)
    (e : hits 1 a l = col ∧ hits l.length a l = spread l.length col) : Factor l :=
  coded a col (by rwa [hits_eq l (by decide : 0 < 1),hits_eq l h])

end TongWorld.ArithmeticCuts.TriCut.Quick
