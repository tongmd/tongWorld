import TongWorld.TorsionSize
import Mathlib.GroupTheory.OrderOfElement

/-! # Reduction of the torsion parameter to a divisor of the group order -/

namespace TongWorld.ArithmeticCuts

variable (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]

/-- Multiplication by m and by gcd(m, |I|) have the same kernel. -/
theorem torsion_reduce (m : ℕ) :
    torsionSize I m = torsionSize I (Nat.gcd m (Fintype.card I)) := by
  unfold torsionSize
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  apply gcd_nsmul_card_eq_zero_iff

theorem torsion_one : torsionSize I 1 = 1 := by
  simp [torsionSize]

theorem torsion_positive (m : ℕ) : 0 < torsionSize I m :=
  Fintype.card_pos_iff.mpr ⟨⟨0,smul_zero m⟩⟩

theorem torsion_le_order (m : ℕ) : torsionSize I m ≤ Fintype.card I :=
  Fintype.card_subtype_le (fun x : I => m • x = 0)

end TongWorld.ArithmeticCuts
