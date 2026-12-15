import TongWorld.TensorSplice
import TongWorld.TensorSignedUpper

/-! # Three copies of each label and the signed identity construction -/

namespace TongWorld.ArithmeticCuts

def diagonalWords (I : Type*) : I ↪ Entries (fun _ : Fin 3 => I) :=
  ⟨fun i _ => i, fun _ _ h => congrFun h 0⟩

theorem diagonal_separates (I : Type*) (u : Fin 3) :
    Separates (diagonalWords I) (· = u) := by
  constructor
  · intro i j h
    exact congrFun h ⟨u, rfl⟩
  · intro i j h
    have hu : u + 1 ≠ u := by fin_cases u <;> decide
    exact congrFun h ⟨u + 1, hu⟩

/-- The two spliced supports meet only on the original diagonal. -/
theorem diagonal_splice (I : Type*) (i j k l : I)
    (h : splice (diagonalWords I) (· = 0) (i,j) =
      splice (diagonalWords I) (· = 1) (k,l)) : i = j := by
  have h₀ : i = l := by
    simpa [splice, Equiv.piEquivPiSubtypeProd, diagonalWords] using congrFun h 0
  have h₂ : j = l := by
    simpa [splice, Equiv.piEquivPiSubtypeProd, diagonalWords, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide] using congrFun h 2
  exact h₀.trans h₂.symm

theorem identity_signed_upper {s R m d : ℕ} {ε : ℝ} (hs : 0 < s) (hr : s ≤ R)
    (hm : 2 ≤ m) (hd : 0 < d)
    (hres : (m:ℤ) ∣ (d:ℤ) - 1 ∨ (m:ℤ) ∣ (d:ℤ) + 1)
    (herr : (s:ℝ) / (d:ℝ)^2 ≤ ε^2 * ↑(s+R:ℕ)) :
    CutFeasible (1 : Matrix (Fin (s+R)) (Fin (s+R)) ℝ) m R d ε := by
  let e := diagonalWords (Fin (s+R))
  have hn := Fintype.card_fin (s+R)
  have ht := support_signed_upper e hn hs hr hm hd hres (by rwa [hn])
  exact tensor_identity_lower e (· = 0) (diagonal_separates _ 0) (CPBound R)
    (fun _ h => cp_every_cut h _) hn hs ht

end TongWorld.ArithmeticCuts
