import TongWorld.ThreeTest

/-! # The quadratic obstruction modulo five and seven -/

namespace TongWorld.ArithmeticCuts

private theorem quadratic_test_mod (m d : ℕ) :
    quadraticResidueTest m d ↔
      let x := (d : ZMod m)
      x^2 = 0 ∨ x*(x-1) = 0 ∨ x*(x+1) = 0 ∨ x^2-1 = 0 ∨ x^2+1 = 0 := by
  simp only [quadraticResidueTest,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_pow,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_natCast]

/-- Every residue modulo five passes the quadratic test. -/
theorem five_quadratic (d : ℕ) : quadraticResidueTest 5 d := by
  have test : ∀ x : ZMod 5,
      x^2 = 0 ∨ x*(x-1) = 0 ∨ x*(x+1) = 0 ∨ x^2-1 = 0 ∨ x^2+1 = 0 := by decide
  exact (quadratic_test_mod 5 d).mpr (test _)

/-- Modulo seven, the only possible residues are zero and the two signed units. -/
theorem seven_quadratic_iff (d : ℕ) :
    quadraticResidueTest 7 d ↔ (7 ∣ d ∨ (7:ℤ) ∣ (d:ℤ)-1 ∨ (7:ℤ) ∣ (d:ℤ)+1) := by
  have test : ∀ x : ZMod 7,
      (x^2 = 0 ∨ x*(x-1) = 0 ∨ x*(x+1) = 0 ∨ x^2-1 = 0 ∨ x^2+1 = 0) ↔
      (x = 0 ∨ x-1 = 0 ∨ x+1 = 0) := by decide
  change quadraticResidueTest 7 d ↔
    (7 ∣ d ∨ ((7:ℕ):ℤ) ∣ (d:ℤ)-1 ∨ ((7:ℕ):ℤ) ∣ (d:ℤ)+1)
  simp only [quadratic_test_mod,← ZMod.natCast_zmod_eq_zero_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_natCast]
  exact test _

end TongWorld.ArithmeticCuts
