import TongWorld.PowerSteps

/-! # Bounds on the loss of attainable degree at a single precision step -/

namespace TongWorld.ArithmeticCuts

variable {p a b k t R : ℕ}

private theorem ramCap_one : ramCap p a 1 R = min (p^a) R := by
  cases a <;> simp [ramCap]

theorem ramCap_loss (hp : p.Prime) :
    ramCap p (k+t+1) (t+1) R ≤
      ramCap p (k+t+1) (t+2) R + (p^(k+1)-p^k-1-p^k) := by
  induction t generalizing R with
  | zero =>
    have h : p^k ≤ p^(k+1) := Nat.pow_le_pow_right hp.pos (by omega)
    simp only [Nat.add_zero, Nat.zero_add, ramCap, ramCap_one]
    split <;> omega
  | succ t ih =>
    change ramCap p (k+t+1+1) (t+2) R ≤ ramCap p (k+t+1+1) (t+3) R + _
    simp only [ramCap]
    split
    · exact (Nat.add_le_add_left ih _).trans_eq (Nat.add_assoc _ _ _).symm
    · exact ih

theorem ramCap_floor (hp : p.Prime) :
    min (p^k) R ≤ ramCap p (k+t) (t+1) R := by
  induction t with
  | zero => simp only [Nat.add_zero, Nat.zero_add, ramCap_one, le_refl]
  | succ t ih =>
    have h : p^k ≤ p^(k+t) := Nat.pow_le_pow_right hp.pos (by omega)
    have hd : 2 * p^(k+t) ≤ p^(k+t+1) := by
      rw [pow_succ, mul_comm 2]
      exact Nat.mul_le_mul_left _ hp.two_le
    change min (p^k) R ≤ ramCap p (k+t+1) (t+2) R
    simp only [ramCap]
    split <;> omega

theorem ramCap_decrease (hp : p.Prime) :
    ramCap p a (b+1) R ≤ ramCap p a b R := by
  induction a generalizing b R with
  | zero => simp [ramCap]
  | succ a ih =>
    match b with
    | 0 => exact le_refl _
    | 1 =>
      rw [ramCap_one]
      exact le_min (ramCap_le hp).2 (ramCap_le hp).1
    | b+2 =>
      simp only [ramCap]
      split
      · exact Nat.add_le_add_left ih _
      · exact ih

end TongWorld.ArithmeticCuts
