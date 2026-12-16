import TongWorld.TriPattern

/-! # Reading triangular certificates in hexadecimal notation

Each record specifies the required masks and then two integers. The
first integer has three digits for the slice indices. Each group of
four digits in the second integer gives one pivot, in row-block,
row-index, column-block, column-index order. The dimensions determine
the number of digits, including leading zeros. All conditions are
checked on the decoded indices.
-/

namespace TongWorld.ArithmeticCuts.TriCut.HexCert

abbrev Record := (ℕ × ℕ × ℕ) × ℕ × ℕ

private def digit (u i : ℕ) := (u >>> (4*i)) % 16

private def slices (n : ℕ) [NeZero n] (u : ℕ) (i : Fin 3) : Fin n :=
  Fin.ofNat' _ (digit u (2-i.val))

private def pivots (n l : ℕ) [NeZero n] (u : ℕ) : Arm n l := fun i =>
  let j := 4*(l-1-i.val)
  ((Fin.ofNat' _ (digit u (j+3)), Fin.ofNat' _ (digit u (j+2))),
   (Fin.ofNat' _ (digit u (j+1)), Fin.ofNat' _ (digit u j)))

/-- Every decoded row list has a nonzero diagonal and zeros above it. -/
def Valid (n r : ℕ) [NeZero n] (records : List Record) : Prop :=
  ∀ v ∈ records, Chain v.1 (slices n v.2.1) (pivots n (r+r) v.2.2)

theorem certified {n r : ℕ} [NeZero n] {records : List Record} (h : Valid n r records)
    {m : ℕ × ℕ × ℕ} (hm : m ∈ records.map Prod.fst) : MinorCert n r m := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  exact ⟨_,_,h v hv⟩

end TongWorld.ArithmeticCuts.TriCut.HexCert
