import TongWorld.QuickSubset

/-! # Factored masks for different lists of row and column labels -/

namespace TongWorld.ArithmeticCuts.TriCut.QuickRect
open RectRows

structure Factor (Y Z : List ℕ) where
  mask : ℕ
  col : ℕ
  row : ℕ
  valid : stripe Z 1 mask 1 = col ∧ stripe Y Z.length mask 1 = row

variable {X Y Z : List ℕ}

abbrev Tile (Y Z : List ℕ) := Factor Y Z × Factor Y Z × Factor Y Z

def keys (t : Tile Y Z) := (t.1.mask,t.2.1.mask,t.2.2.mask)

def fastBox (x : ℕ) (a b c : Factor Y Z) :=
  if x &&& a.mask = a.mask then b.row * (c.col % 2^Z.length) else 0

def fast (bank : List (Tile Y Z)) (x : ℕ) :=
  bank.foldr (fun s v =>
    fastBox x s.1 s.2.1 s.2.2 ||| fastBox x s.2.2 s.1 s.2.1 |||
    fastBox x s.2.1 s.2.2 s.1 ||| v) 0

private theorem box_eq (x : ℕ) (a b c : Factor Y Z) :
    box Y Z x a.mask b.mask c.mask = fastBox x a b c := by
  unfold box fastBox
  rw [c.valid.1]
  have h : stripe Y Z.length b.mask c.col =
      stripe Y Z.length b.mask 1 * (c.col % 2^Z.length) :=
    Quick.stripe_factor Y Z.length b.mask c.col
  rw [h,b.valid.2]

private theorem fast_eq (bank : List (Tile Y Z)) (x : ℕ) :
    rectCoverRow Y Z (bank.map keys) x = fast bank x := by
  induction bank with
  | nil => rfl
  | cons s bank ih =>
    simp only [List.map_cons,rectCoverRow,fast,List.foldr_cons,keys,box_eq] at *
    rw [ih]

private theorem fast_append (s t : List (Tile Y Z)) (x : ℕ) :
    fast (s ++ t) x = fast s x ||| fast t x := by
  induction s with
  | nil => simp [fast]
  | cons a s ih =>
    simp only [List.cons_append,fast,List.foldr_cons] at *
    rw [ih]
    simp only [Nat.or_assoc]

def gather (bank : List (List (Tile Y Z))) (x : ℕ) :=
  bank.foldr (fun p z => fast p x ||| z) 0

private theorem gather_eq (bank : List (List (Tile Y Z))) (x : ℕ) :
    fast bank.flatten x = gather bank x := by
  induction bank with
  | nil => rfl
  | cons a b ih =>
    rw [List.flatten_cons,fast_append,ih]
    rfl

def Covered (bank : List (List (Tile Y Z))) (xs : List ℕ) : Prop :=
  ∀ x ∈ xs, gather bank x = 2^(Y.length*Z.length)-1

theorem join {bank : List (List (Tile Y Z))} {xs ys : List ℕ}
    (h : Covered bank xs) (k : Covered bank ys) : Covered bank (xs ++ ys) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (h x) (k x)

theorem finish {bank : List (List (Tile Y Z))} {xs : List ℕ}
    (h : Covered bank xs) (hx : xs = X) :
    RectRowsCover X Y Z (bank.flatten.map keys) := by
  intro x hp
  rw [fast_eq,gather_eq]
  exact h x (hx.symm ▸ hp)

end TongWorld.ArithmeticCuts.TriCut.QuickRect
