import TongWorld.QuickRows

namespace TongWorld.ArithmeticCuts.TriCut.Quick
variable {L : List ℕ}

def gather (bank : List (List (Tile L))) (x : ℕ) :=
  bank.foldr (fun p z => fast p x ||| z) 0

private theorem fast_append (s t : List (Tile L)) (x : ℕ) :
    fast (s ++ t) x = fast s x ||| fast t x := by
  induction s with
  | nil => simp [fast]
  | cons a s ih =>
    simp only [List.cons_append,fast,List.foldr_cons] at *
    rw [ih]
    simp only [Nat.or_assoc]

theorem gather_eq (bank : List (List (Tile L))) (x : ℕ) :
    fast bank.flatten x = gather bank x := by
  induction bank with
  | nil => rfl
  | cons a b ih =>
    rw [List.flatten_cons,fast_append,ih]
    rfl

def Covered (bank : List (List (Tile L))) (xs : List ℕ) : Prop :=
  ∀ x ∈ xs, gather bank x = 2^(L.length*L.length)-1

theorem join {bank : List (List (Tile L))} {xs ys : List ℕ}
    (h : Covered bank xs) (k : Covered bank ys) : Covered bank (xs ++ ys) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (h x) (k x)

theorem finish {bank : List (List (Tile L))} {xs : List ℕ}
    (h : Covered bank xs) (hx : xs = L) :
    RowsCover L (bank.flatten.map keys) := by
  apply cert
  intro x hp
  rw [gather_eq]
  exact h x (hx.symm ▸ hp)

end TongWorld.ArithmeticCuts.TriCut.Quick
