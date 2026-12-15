import TongWorld.KleinPairing
import TongWorld.MergePrecision

/-! # The four sign characters of the Klein group -/

namespace TongWorld.ArithmeticCuts

theorem klein_card : Fintype.card KleinLabel = 4 := by decide

/-- The trivial character, the two coordinate characters, and their product. -/
def kleinSign (r : Fin 4) (x : KleinLabel) : ℤ :=
  match r with
  | 0 => 1
  | 1 => if x.1 = 0 then 1 else -1
  | 2 => if x.2 = 0 then 1 else -1
  | 3 => if x.1 = x.2 then 1 else -1

theorem klein_sign_abs (r : Fin 4) (i : KleinLabel) : |(kleinSign r i : ℝ)| = 1 := by
  have h : ∀ r i, |kleinSign r i| = 1 := by decide
  exact_mod_cast h r i

/-- Character orthogonality recovers four times the addition tensor. -/
theorem klein_sign_sum (i j k : KleinLabel) :
    kleinSign 0 i*kleinSign 0 j*kleinSign 0 k + kleinSign 1 i*kleinSign 1 j*kleinSign 1 k +
    kleinSign 2 i*kleinSign 2 j*kleinSign 2 k + kleinSign 3 i*kleinSign 3 j*kleinSign 3 k =
      4*(if i+j=k then 1 else 0) := by
  revert i j k
  decide

/-- Squaring the inverse of two gives a positive integral lift of the inverse of four. -/
theorem klein_inverse {m : ℕ} (hm : 2 ≤ m) (ho : Odd m) :
    ∃ c : ℕ, 0 < c ∧ (m:ℤ) ∣ (c:ℤ)*4-1 := by
  obtain ⟨t,rfl⟩ := ho
  refine ⟨(t+1)^2,pow_pos (by omega) _,2*(t:ℤ)+3,?_⟩
  push_cast
  ring

end TongWorld.ArithmeticCuts
