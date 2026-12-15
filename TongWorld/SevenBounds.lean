import TongWorld.PrimeSlices

/-! # Obstructions and general lower bounds for the seven-element cycle -/

namespace TongWorld.ArithmeticCuts

/-- Obstruction at the two-product budget. -/
def sevenLow (m : ℕ) : Prop :=
  49 ∣ m ∨ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ 7 ∧ ¬ (p % 7 = 1 ∨ p % 7 = 6)

/-- Obstruction through the five-product budget. -/
def sevenHigh (m : ℕ) : Prop :=
  49 ∣ m ∨ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (p % 7 = 3 ∨ p % 7 = 5)

theorem seven_low_obstruction {m : ℕ} (h : sevenLow m) : primeObstruction 7 m 2 := by
  rcases h with h49 | ⟨p,hp,hd,hne,hres⟩
  · exact .inl h49
  refine .inr ⟨p,hp,hd,hne,fun j hj hJ => ?_⟩
  change p^j % 7 ≠ 1 % 7
  rw [Nat.pow_mod]
  have h : p % 7 = 0 ∨ p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 4 ∨ p % 7 = 5 := by omega
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl <;>
    rcases h with h | h | h | h | h <;> rw [h] <;> decide

theorem seven_high_obstruction {m R : ℕ} (h : sevenHigh m) (hR : R ≤ 5) :
    primeObstruction 7 m R := by
  rcases h with h49 | ⟨p,hp,hd,hres⟩
  · exact .inl h49
  refine .inr ⟨p,hp,hd,by omega,fun j hj hJ => ?_⟩
  change p^j % 7 ≠ 1 % 7
  rw [Nat.pow_mod]
  have h : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    rcases hres with h | h <;> rw [h] <;> decide

theorem seven_high_low {m : ℕ} (h : sevenHigh m) : sevenLow m := by
  rcases h with h49 | ⟨p,hp,hd,hres⟩
  · exact .inl h49
  exact .inr ⟨p,hp,hd,by omega,by omega⟩

/-- One translation slice gives the volume bound at any proper rank. -/
theorem seven_volume_lower {m R : ℕ} (hm : 2 ≤ m) (hr : 0 < R) (hR : R < 7) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (multiMinimum (fun i j : ZMod 7 => i+j) m R 1 0 ε:ℝ)^R * ε^(7-R) := by
  refine ⟨Real.exp (-(R:ℝ)/2),Real.exp_pos _,fun ε he hu => ?_⟩
  have hf := (multi_minimum_spec (ZMod 7) hr hm Nat.one_pos 0 he).1
  have hd := hf.1
  have h := multi_log_lower hm he hu hf
  rw [ZMod.card,Real.log_inv] at h
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_sub hR.le]
  linarith only [h]

/-- At a proper rank, a nonzero residual costs at least one grid unit. -/
theorem seven_spacing_lower {m R : ℕ} (hm : 2 ≤ m) (hr : 0 < R) (hR : R < 7) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (multiMinimum (fun i j : ZMod 7 => i+j) m R 1 0 ε:ℝ)^1 * ε^1 := by
  refine ⟨1/7,by norm_num,fun ε he _ => ?_⟩
  have hf := (multi_minimum_spec (ZMod 7) hr hm Nat.one_pos 0 he).1
  simpa only [ZMod.card,Nat.cast_ofNat,pow_one] using
    multi_spacing hm he (by rwa [ZMod.card]) hf

end TongWorld.ArithmeticCuts
