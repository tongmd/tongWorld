import TongWorld.DeficitGrid
import TongWorld.MultiExponent

/-! # Precision at and above a complementary divisor rank -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    {s n R m L r : ℕ}

/-- At every rank from N−s to N−1 with s a proper divisor, the error
has a sharp denominator exponent of one. The finite upper bound is
uniform over all groups of order s n. -/
theorem deficit_bounds (hs : 0 < s) (hn : 2 ≤ n) (hN : Fintype.card I = s*n)
    (hR : Fintype.card I - s ≤ R)
    (hm : 2 ≤ m) (hL : 0 < L) (hr : Nat.gcd n L ∣ r)
    {ε : ℝ} (he : 0 < ε) :
    let D := multiMinimum (fun i j : I => i+j) m R L r ε
    (Fintype.card I:ℝ) - R ≤ ((D:ℝ)*ε)^2 * Fintype.card I ∧
    (D:ℝ)*ε ≤ L*(Real.sqrt n + (n+(m:ℝ)*n^2*L)*ε) := by
  have hs' : s < Fintype.card I := by
    rw [hN]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hn hs
  have hp : 0 < R := by omega
  intro D
  refine ⟨multi_integral_energy hm (multi_minimum_spec I hp hm hL r he).1,?_⟩
  obtain ⟨q,hlo,hhi⟩ := deficit_scale hm hn hL he
  let d := n*(1+m*n*(L*q))
  have hf := multi_promote hR (deficit_grid I hs hn hN hm (L*q) hlo)
  have hcon : d ≡ n [MOD L] := by
    have hz : m*n*(L*q) ≡ 0 [MOD L] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_right L q) _)
    simpa only [add_zero,mul_one] using ((Nat.ModEq.refl 1).add hz).mul_left n
  obtain ⟨u,hu,hres,hud⟩ := multi_class_lift hL hf
    (show Nat.gcd d L ∣ r by rw [hcon.gcd_eq]; exact hr)
  have hle : D ≤ u :=
    Nat.sInf_le (s := {t | MultiFeasible (fun i j : I => i+j) m R t ε ∧ t ≡ r [MOD L]})
      ⟨hu,hres⟩
  have hx := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (hle.trans hud)) he.le
  rw [Nat.cast_mul d, mul_comm (d:ℝ),mul_assoc] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg L))

theorem deficit_limit (hs : 0 < s) (hn : 2 ≤ n) (hN : Fintype.card I = s*n)
    (hR : Fintype.card I - s ≤ R) (hl : R < Fintype.card I)
    (hm : 2 ≤ m) (hL : 0 < L) (hr : Nat.gcd n L ∣ r) :
    Tendsto (fun ε : ℝ => Real.log (multiMinimum (fun i j : I => i+j) m R L r ε:ℝ) /
      Real.log ε⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have hs' : s < Fintype.card I := by
    rw [hN]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hn hs
  have hp : 0 < R := by omega
  have hi : 0 < Fintype.card I := Fintype.card_pos
  let A := (n:ℝ) + m*n^2*L
  have ha : 0 < A := by unfold A; positivity
  rw [← Nat.cast_one (R := ℝ)]
  refine denominator_exponent (show (0:ℝ) < 1/Fintype.card I by positivity)
    (show (0:ℝ) < L*(Real.sqrt n + A) by positivity) ?_
  intro ε he hu
  rw [pow_one]
  refine ⟨multi_spacing hm he hl (multi_minimum_spec I hp hm hL r he).1,?_⟩
  exact (deficit_bounds I hs hn hN hR hm hL hr he).2.trans
    (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_of_le_one_right ha.le (by linarith : ε ≤ 1)) _) (Nat.cast_nonneg L))

end TongWorld.ArithmeticCuts
