import TongWorld.PowerDigits

/-! # Stabilization and strict changes of the prime power degree bound -/

namespace TongWorld.ArithmeticCuts

variable {p a b k t R : ℕ}

theorem ramCap_stable (h : a + 1 ≤ b) :
    ramCap p a b R = ramCap p a (a+1) R := by
  induction a generalizing b R with
  | zero => simp [ramCap]
  | succ a ih =>
    match b with
    | 0 | 1 => omega
    | b+2 =>
      have hab : a+1 ≤ b+1 := by omega
      simp only [ramCap, ih hab]

theorem ramCap_two : ramCap 2 a b R = min (2^a) R := by
  induction a generalizing b R with
  | zero => simp [ramCap]
  | succ a ih =>
    match b with
    | 0 | 1 => rfl
    | b+2 =>
      simp only [ramCap, ih, pow_succ]
      split <;> omega

theorem ramCap_three_stable (ha : a ≤ b) (hb : 0 < b) :
    ramCap 3 a b R = ramCap 3 a a R := by
  induction a generalizing b R with
  | zero => simp [ramCap]
  | succ a ih =>
    match b with
    | 0 => omega
    | 1 =>
      have h : a = 0 := by omega
      subst a
      rfl
    | b+2 =>
      match a with
      | 0 =>
        simp [ramCap]
        split <;> omega
      | a+1 =>
        have hab : a+1 ≤ b+1 := by omega
        simp only [ramCap, ih hab (Nat.succ_pos b)]

private theorem ramCap_threshold (hp : p.Prime) (h : R < p^(k+1)-p^k) :
    R < p^(k+t+1) - p^(k+t) := by
  cases t with
  | zero => exact h
  | succ t =>
    have hge : p^(k+1) ≤ p^(k+(t+1)) := Nat.pow_le_pow_right hp.pos (by omega)
    have hdouble : 2 * p^(k+(t+1)) ≤ p^(k+(t+1)+1) := by
      rw [pow_succ, mul_comm 2]
      exact Nat.mul_le_mul_left _ hp.two_le
    omega

theorem ramCap_small (hp : p.Prime) (h : R < p^(k+1)-p^k) :
    ramCap p (k+t) (t+1) R = min (p^k) R := by
  induction t with
  | zero => cases k <;> simp [ramCap]
  | succ t ih =>
    have ht := ramCap_threshold (t := t) hp h
    change ramCap p (k+t+1) (t+2) R = _
    simp only [ramCap, if_neg (not_le.mpr ht), ih]

/-- On this interval the next precision constrains one more layer,
so the whole interval has the same attainable degree. -/
theorem ramCap_change (hp : p.Prime) (hl : p^k ≤ R) (hu : R < p^(k+1)-p^k) :
    ramCap p (k+t+1) (t+1) R = R ∧ ramCap p (k+t+1) (t+2) R = p^k := by
  have h := ramCap_threshold (t := 1) hp hu
  constructor
  · rw [Nat.add_right_comm, ramCap_small hp h, min_eq_right (by omega)]
  · rw [Nat.add_assoc, ramCap_small hp hu, min_eq_left hl]

theorem ramCap_jump (hp : p.Prime) (h5 : 5 ≤ p) :
    ramCap p (k+t+1) (t+1) (2*p^k) = 2*p^k ∧
    ramCap p (k+t+1) (t+2) (2*p^k) = p^k := by
  have h := Nat.mul_le_mul_left (p^k) h5
  have hpos := Nat.pow_pos hp.pos (n := k)
  apply ramCap_change hp (by omega)
  rw [pow_succ]
  omega

theorem ramCap_three_jump (hk : 0 < k) :
    ramCap 3 (k+t+1) (t+1) (3^k+1) = 3^k+1 ∧
    ramCap 3 (k+t+1) (t+2) (3^k+1) = 3^k := by
  have h : 3^1 ≤ 3^k := Nat.pow_le_pow_right (by decide) hk
  apply ramCap_change Nat.prime_three (by omega)
  rw [pow_succ]
  omega

end TongWorld.ArithmeticCuts
