import Mathlib.Data.Nat.Prime.Basic

/-! # Assigning the successive prime power degree increments to two factors -/

namespace TongWorld.ArithmeticCuts

/-- Take the largest available degree increment whenever it fits the budget.
At precision one the remaining degree can be split freely. -/
def ramCap (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, R => min 1 R
  | a+1, 0, R => min (p^(a+1)) R
  | a+1, 1, R => min (p^(a+1)) R
  | a+1, b+2, R =>
    let d := p^(a+1) - p^a
    if d ≤ R then d + ramCap p a (b+1) (R-d) else ramCap p a (b+1) R

private theorem ramCap_growth {p a : ℕ} (hp : p.Prime) : p^a + p^a ≤ p^(a+1) := by
  rw [pow_succ, ← Nat.mul_two]
  exact Nat.mul_le_mul_left _ hp.two_le

theorem ramCap_le {p a b R : ℕ} (hp : p.Prime) :
    ramCap p a b R ≤ R ∧ ramCap p a b R ≤ p^a := by
  induction a generalizing b R with
  | zero => simp [ramCap, min_le_left, min_le_right]
  | succ a ih =>
    match b with
    | 0 => simp [ramCap, min_le_left, min_le_right]
    | 1 => simp [ramCap, min_le_left, min_le_right]
    | b+2 =>
      have h := ramCap_growth (a := a) hp
      have h₁ := ih (b := b+1) (R := R)
      have h₂ := ih (b := b+1) (R := R-(p^(a+1)-p^a))
      simp only [ramCap]
      split <;> omega

theorem ramCap_full {p a b R : ℕ} (hp : p.Prime) (h : p^a ≤ R) :
    ramCap p a b R = p^a := by
  induction a generalizing b R with
  | zero => simpa [ramCap] using min_eq_left h
  | succ a ih =>
    match b with
    | 0 => exact min_eq_left h
    | 1 => exact min_eq_left h
    | b+2 =>
      have h₁ := ramCap_growth (a := a) hp
      have hd : p^(a+1) - p^a ≤ R := by omega
      have hr : p^a ≤ R-(p^(a+1)-p^a) := by omega
      simp only [ramCap, if_pos hd, ih (b := b+1) hr]
      omega

/-- When the right budget can take the top increment, any successful
assignment to the left also leaves enough room on the left for all
remaining degrees. -/
theorem ramCap_step {p a b L R : ℕ} (hp : p.Prime) :
    p^(a+1) ≤ L + ramCap p (a+1) (b+2) R ↔
      ((p^(a+1)-p^a ≤ L ∧ p^a ≤ (L-(p^(a+1)-p^a)) + ramCap p a (b+1) R) ∨
       (p^(a+1)-p^a ≤ R ∧ p^a ≤ L + ramCap p a (b+1) (R-(p^(a+1)-p^a)))) := by
  have h := ramCap_growth (a := a) hp
  have h₁ := ramCap_le (a := a) (b := b+1) (R := R) hp
  simp only [ramCap]
  split <;> omega

end TongWorld.ArithmeticCuts
