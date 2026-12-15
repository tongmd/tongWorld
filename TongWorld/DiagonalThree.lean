import TongWorld.AlignedGap

/-! # The three separating blocks of the three-way diagonal -/

namespace TongWorld.ArithmeticCuts

/-- Two distinct singleton cuts on a three-way diagonal share only
diagonal points. A third coordinate identifies the repeated label. -/
theorem diagonal_independent (I : Type*) {u v : Fin 3} (huv : u ≠ v) :
    IndependentBlock (diagonalWords I) (· = u) (· = v) := by
  refine ⟨diagonal_separates I v,?_⟩
  intro i j k l h
  have third : ∀ x y : Fin 3, ∃ z : Fin 3, z ≠ x ∧ z ≠ y := by decide
  obtain ⟨w,hwu,hwv⟩ := third u v
  have hi : i = l := by
    simpa [splice,Equiv.piEquivPiSubtypeProd,diagonalWords,huv] using congrFun h u
  have hj : j = l := by
    simpa [splice,Equiv.piEquivPiSubtypeProd,diagonalWords,hwu,hwv] using congrFun h w
  exact hi.trans hj.symm

theorem diagonal_three_blocks (I : Type*) :
    Separates (diagonalWords I) (· = 0) ∧
      IndependentBlock (diagonalWords I) (· = 0) (· = 1) ∧
      IndependentBlock (diagonalWords I) (· = 0) (· = 2) ∧
      IndependentBlock (diagonalWords I) (· = 1) (· = 2) :=
  ⟨diagonal_separates I 0,diagonal_independent I (by decide),
    diagonal_independent I (by decide),diagonal_independent I (by decide)⟩

/-- At rank two, the three-by-three identity attains denominator five,
while three copies of each of the same labels require denominator six. -/
theorem diagonal_three_five_gap :
    let ε := Real.sqrt (1/3) / 5
    let T := supportTensor (diagonalWords (Fin 3))
    identityMinimum 3 5 2 ε false = 5 ∧
      identityMinimum 3 5 2 ε true = 6 ∧
      tensorMinimum T (CPBound 2) 5 ε false = 6 ∧
      tensorMinimum T (EveryCut 2) 5 ε false = 6 := by
  simpa only [Nat.reduceAdd,Nat.cast_one,Nat.cast_ofNat] using
    aligned_denominator_gap (s := 1) (R := 2) (m := 5) (u := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide)

end TongWorld.ArithmeticCuts
