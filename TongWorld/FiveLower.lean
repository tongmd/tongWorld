import TongWorld.FiveCut
import TongWorld.FiveSquare
import TongWorld.FlatCut
import TongWorld.MultiExponent

/-! # Three lower bounds for denominator growth on the group of order five -/

namespace TongWorld.ArithmeticCuts

/-- The two arithmetic obstructions detected on the four selected slices. -/
def fiveObstruction (m : ℕ) : Prop :=
  25 ∣ m ∨ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (p % 5 = 2 ∨ p % 5 = 3)

/-- In the obstructed case a four-row residual minor forces a fourth power of the tolerance
even when the permitted rank is three. -/
theorem five_obstruction_lower {m R : ℕ} (hm : 2 ≤ m) (hr : 0 < R) (hR : R ≤ 3)
    (ho : fiveObstruction m) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (multiMinimum (fun i j : ZMod 5 => i+j) m R 1 0 ε : ℝ)^R * ε^4 := by
  refine ⟨1 / 5^4, by norm_num, fun ε he _ => ?_⟩
  let d := multiMinimum (fun i j : ZMod 5 => i+j) m R 1 0 ε
  have hf := (multi_minimum_spec (ZMod 5) hr hm Nat.one_pos 0 he).1
  have h : 1 ≤ (d : ℝ)^R * ((Fintype.card (ZMod 5) : ℝ) * |ε|)^Fintype.card (Fin 4) := by
    rcases ho with h25 | ⟨p,hp,hpm,hres⟩
    · exact flat_pair_lower fiveEmb fiveEmb (by decide : Nat.Prime 5) h25
        (by rw [Fintype.card_fin]; omega) five_square_cut hf
    · letI : Fact p.Prime := ⟨hp⟩
      exact flat_cut_lower fiveEmb hp hpm hm
        (fun x hx => lt_of_le_of_lt hR (five_cut_four hres x hx)) hf
  rw [ZMod.card, Fintype.card_fin, Nat.cast_ofNat, abs_of_pos he] at h
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5^4)]
  exact h.trans_eq (by dsimp only [d]; ring)

/-- The residual volume bound for rank two, valid for every modulus. -/
theorem five_volume_lower {m : ℕ} (hm : 2 ≤ m) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (multiMinimum (fun i j : ZMod 5 => i+j) m 2 1 0 ε : ℝ)^2 * ε^3 := by
  refine ⟨Real.exp (-1), Real.exp_pos _, fun ε he hu => ?_⟩
  have hf := (multi_minimum_spec (ZMod 5) (by decide : 0 < 2) hm Nat.one_pos 0 he).1
  have hd := hf.1
  have h := multi_log_lower hm he hu hf
  rw [ZMod.card, Real.log_inv] at h
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  norm_num at h ⊢
  linarith only [h]

/-- The integral spacing bound for rank three, valid for every modulus. -/
theorem five_spacing_lower {m : ℕ} (hm : 2 ≤ m) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (multiMinimum (fun i j : ZMod 5 => i+j) m 3 1 0 ε : ℝ)^1 * ε^1 := by
  refine ⟨1 / 5, by norm_num, fun ε he _ => ?_⟩
  have hf := (multi_minimum_spec (ZMod 5) (by decide : 0 < 3) hm Nat.one_pos 0 he).1
  simpa only [ZMod.card, Nat.cast_ofNat, pow_one] using
    multi_spacing hm he (by rw [ZMod.card]; decide) hf

end TongWorld.ArithmeticCuts
