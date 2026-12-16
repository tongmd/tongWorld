import TongWorld.TriRows

/-! # Factoring two-dimensional masks into row and column indices -/

namespace TongWorld.ArithmeticCuts.TriCut.Quick
open Rows

private theorem push (d x y : ℕ) (h : x < 2^d) :
    x ||| (y <<< d) = x + y * 2^d := by
  rw [Nat.shiftLeft_eq,Nat.mul_comm y,Nat.or_comm,Nat.add_comm,
    Nat.two_pow_add_eq_or_of_lt h]

theorem stripe_factor (xs : List ℕ) (d a z : ℕ) :
    stripe xs d a z = stripe xs d a 1 * (z % 2^d) := by
  induction xs with
  | nil => simp [stripe]
  | cons x xs ih =>
    change ((if x &&& a = a then z % 2^d else 0) ||| (stripe xs d a z <<< d)) =
      ((if x &&& a = a then 1 % 2^d else 0) ||| (stripe xs d a 1 <<< d)) * (z % 2^d)
    have hu (y : ℕ) : (if x &&& a = a then y % 2^d else 0) < 2^d := by
      split
      · exact Nat.mod_lt _ (Nat.two_pow_pos d)
      · exact Nat.two_pow_pos d
    rw [push d _ _ (hu z),push d _ _ (hu 1),ih,Nat.add_mul,Nat.mul_right_comm]
    by_cases hd : d = 0
    · simp [hd,Nat.mod_one]
    have ht : 1 < 2^d := Nat.one_lt_two_pow hd
    split <;> simp [Nat.mod_eq_of_lt ht,Nat.mul_right_comm]

structure Factor (labels : List ℕ) where
  mask : ℕ
  col : ℕ
  row : ℕ
  valid : stripe labels 1 mask 1 = col ∧ stripe labels labels.length mask 1 = row

variable {L : List ℕ}
abbrev Tile (L : List ℕ) := Factor L × Factor L × Factor L
def keys (t : Tile L) := (t.1.mask,t.2.1.mask,t.2.2.mask)
def fastBox (x : ℕ) (a b c : Factor L) :=
  if x &&& a.mask = a.mask then b.row * (c.col % 2^L.length) else 0

def fast (bank : List (Tile L)) (x : ℕ) :=
  bank.foldr (fun s v =>
    fastBox x s.1 s.2.1 s.2.2 ||| fastBox x s.2.2 s.1 s.2.1 |||
    fastBox x s.2.1 s.2.2 s.1 ||| v) 0

private theorem box_eq (x : ℕ) (a b c : Factor L) :
    box L x a.mask b.mask c.mask = fastBox x a b c := by
  unfold box fastBox
  rw [c.valid.1,stripe_factor,b.valid.2]

theorem fast_eq (bank : List (Tile L)) (x : ℕ) :
    coverRow L (bank.map keys) x = fast bank x := by
  induction bank with
  | nil => rfl
  | cons s bank ih =>
    simp only [List.map_cons,coverRow,fast,List.foldr_cons,keys,box_eq] at *
    rw [ih]

theorem cert {bank : List (Tile L)}
    (h : ∀ x ∈ L, fast bank x = 2^(L.length*L.length)-1) :
    RowsCover L (bank.map keys) := by
  intro x hx
  rw [fast_eq,h x hx]

end TongWorld.ArithmeticCuts.TriCut.Quick
