import TongWorld.CharacterWeights
import Mathlib.Data.Matrix.Basic

/-! # Convolution matrices on a finite abelian group of records -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} [AddCommGroup I]

def recordMatrix (w : I → ℤ) : Matrix I I ℤ := Matrix.of fun i j => w (j-i)

/-- Translation of the column index extracts the character at the row. -/
theorem record_eigenvector [Fintype I] (w : I → ℤ) (χ : AddChar I ℂ) (i : I) :
    ∑ j, (recordMatrix w i j:ℂ) * χ j = recordEigen w χ * χ i := by
  rw [← Equiv.sum_comp (Equiv.addRight i) (fun j => (recordMatrix w i j:ℂ) * χ j),
    recordEigen, Finset.sum_mul]
  simp [recordMatrix, AddChar.map_add_eq_mul, mul_assoc]

end TongWorld.ArithmeticCuts
