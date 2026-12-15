import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int

/-! # Minimum squared error in an integral residue class -/

namespace TongWorld.ArithmeticCuts

/-- The representative of least absolute value, choosing the negative
representative at the midpoint of an even modulus. -/
def centeredResidue (M : ℕ) (x : ℤ) : ℤ := x.bmod M

theorem centered_mod (M : ℕ) (x : ℤ) : (M:ℤ) ∣ x - centeredResidue M x := by
  rw [centeredResidue,Int.bmod_eq_self_sub_mul_bdiv,sub_sub_cancel]
  exact dvd_mul_right _ _

theorem centered_congr {M : ℕ} {x y : ℤ} (h : (M:ℤ) ∣ x-y) :
    centeredResidue M x = centeredResidue M y := by
  obtain ⟨k,hk⟩ := h
  rw [sub_eq_iff_eq_add'.mp hk]
  exact Int.bmod_add_mul_cancel y M k

/-- Inside the open half-modulus interval the representative is unchanged.
Outside it, the universal half-modulus bound already gives minimality. -/
theorem centered_min {M : ℕ} (hM : 0 < M) {x y : ℤ} (h : (M:ℤ) ∣ x-y) :
    centeredResidue M x ^ 2 ≤ y^2 := by
  rw [centered_congr h,centeredResidue,sq_le_sq]
  by_cases hsmall : 2*|y| < (M:ℤ)
  · have h₁ := le_abs_self y
    have h₂ := neg_le_abs y
    rw [Int.bmod_eq_self_of_le (by omega) (by omega)]
  · have h₁ := Int.le_bmod (x := y) hM
    have h₂ := Int.bmod_lt (x := y) hM
    exact abs_le.mpr ⟨by omega,by omega⟩

end TongWorld.ArithmeticCuts
