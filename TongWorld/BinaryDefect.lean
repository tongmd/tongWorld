import TongWorld.BinarySquareBudget

/-! # The defect of a binary square at reciprocal integer tolerances -/

namespace TongWorld.ArithmeticCuts

/-- Above the uncorrected threshold, the additional corner cost rules out
a candidate exactly when the integral defect is below 4m²/3. -/
theorem binary_defect_iff {a n m : ℕ} (hm : 2 ≤ m) (hn : 2*m^2 ≤ n)
    (ha : 0 < a) (hr : binaryRoot m a) (hb : 3*n^2 ≤ 4*a^2) :
    ¬squareBudget m (1/(n:ℝ)) a ↔ 3*(4*a^2 - 3*n^2) < 4*m^2 := by
  let Δ := 4*a^2 - 3*n^2
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hid : 4*(4*((a:ℝ)^2)^2 - (3*(a:ℝ)^2+(m:ℝ)^2)*(n:ℝ)^2) =
      3*(Δ:ℝ)*(n:ℝ)^2 + (Δ:ℝ)^2 - 4*(m:ℝ)^2*(n:ℝ)^2 := by
    unfold Δ
    rw [Nat.cast_sub hb]
    push_cast
    ring
  rw [squareBudget, and_iff_right ha, and_iff_right hr, not_le, div_pow, one_pow,
    ← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
  have he : 4*((a:ℝ)^2)^2 < (3*(a:ℝ)^2+(m:ℝ)^2)*(n:ℝ)^2 ↔
      3*Δ*n^2 + Δ^2 < 4*m^2*n^2 := by
    have hc : 4*((a:ℝ)^2)^2 < (3*(a:ℝ)^2+(m:ℝ)^2)*(n:ℝ)^2 ↔
        3*(Δ:ℝ)*(n:ℝ)^2 + (Δ:ℝ)^2 < 4*(m:ℝ)^2*(n:ℝ)^2 := by
      constructor <;> intro h <;> linarith only [hid,h]
    exact hc.trans (by norm_cast)
  rw [he]
  change _ ↔ 3*Δ < 4*m^2
  constructor
  · intro h
    exact Nat.lt_of_mul_lt_mul_right ((Nat.le_add_right _ _).trans_lt h)
  · intro h
    have hl : Δ < n := by omega
    calc
      _ < 3*Δ*n^2 + n^2 := Nat.add_lt_add_left (Nat.pow_lt_pow_left hl (by decide)) _
      _ = (3*Δ+1)*n^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h

private theorem binary_square_mod_sixteen (n : ℕ) :
    n^2%16 = 0 ∨ n^2%16 = 1 ∨ n^2%16 = 4 ∨ n^2%16 = 9 := by
  have h : ∀ t : Fin 16, t.val^2%16 = 0 ∨ t.val^2%16 = 1 ∨
      t.val^2%16 = 4 ∨ t.val^2%16 = 9 := by decide
  rw [Nat.pow_mod]
  exact h ⟨n%16,Nat.mod_lt _ (by decide)⟩

/-- At modulus two the possible rejected defects are exactly one and
four. The square of the signed root is odd. -/
theorem binary_defect_two {a n : ℕ} (hn : 8 ≤ n) (ha : 0 < a)
    (hr : binaryRoot 2 a) (hb : 3*n^2 ≤ 4*a^2) :
    ¬squareBudget 2 (1/(n:ℝ)) a ↔ 4*a^2 = 3*n^2+1 ∨ 4*a^2 = 3*n^2+4 := by
  rw [binary_defect_iff le_rfl hn ha hr hb]
  obtain ⟨t,ht,hm⟩ := hr
  have hodd : a^2 ≡ 1 [MOD 2] := by
    apply Int.natCast_modEq_iff.mp
    simpa only [ht,Int.natCast_pow,Int.natCast_one,one_pow] using hm.pow 2
  unfold Nat.ModEq at hodd
  have h₁ := binary_square_mod_sixteen a
  have h₂ := binary_square_mod_sixteen n
  omega

end TongWorld.ArithmeticCuts
