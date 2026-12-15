import TongWorld.RepunitProduct
import TongWorld.CyclicRadix

/-! # Fixed-length bounds for the cyclic minimum denominator -/

namespace TongWorld.ArithmeticCuts

variable {N m : ℕ} {ε : ℝ}

/-- Rounding 2/ε up to a multiple of m and adding one makes the
repunit congruent to its number of digits modulo m. -/
private theorem fixed_repunit_radix (hm : 2 ≤ m) (he : 0 < ε) (hu : ε ≤ 1/3) :
    ∃ B : ℕ, 2 ≤ B ∧ B ≡ 1 [MOD m] ∧ 2/(B:ℝ)^2 ≤ ε^2 ∧ (B:ℝ)*ε ≤ (m:ℝ)+4 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let k := ⌈2 / (ε * m)⌉₊
  let B := 1 + m*k
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hB : 2 ≤ B := by
    have := Nat.le_mul_of_pos_right m hk
    unfold B
    omega
  have hmul : (B:ℝ)*ε = ε + (k:ℝ)*(ε*m) := by
    unfold B
    push_cast
    ring
  refine ⟨B,hB,?_,?_,?_⟩
  · apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (show 1 ≤ B by omega)).mpr
    simp [B]
  · have hlo : (2:ℝ) ≤ (k:ℝ)*(ε*m) :=
      (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
    have hscale : (2:ℝ) ≤ ε*B := by linarith only [he,hmul,hlo]
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    exact le_trans (by norm_num : (2:ℝ) ≤ 2^2) (pow_le_pow_left₀ (by norm_num) hscale 2)
  · have hhi := mul_lt_mul_of_pos_right
      (show (k:ℝ) < 2/(ε*m)+1 from Nat.ceil_lt_add_one (by positivity))
      (show 0 < ε*m by positivity)
    rw [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at hhi
    have hb : ε*m ≤ (m:ℝ) := mul_le_of_le_one_left hm0.le (by linarith)
    linarith only [hhi, hmul, hb, hu]

/-- The repunit saves one power of the reciprocal tolerance. For
coprime denominators it suffices that N be coprime to the modulus. -/
theorem fixed_cyclic_upper (hn : 2 ≤ N) (hm : 2 ≤ m) (he : 0 < ε)
    (hu : ε ≤ 1/3) (r : Bool) (hc : r = true → Nat.Coprime N m) :
    (cyclicMinimum N m ε r:ℝ) * ε^(N-1) ≤ N*((m:ℝ)+4)^(N-1) := by
  have hN : 0 < N := by omega
  obtain ⟨B,hB,hmB,hε,hscale⟩ := fixed_repunit_radix hm he hu
  have hf := repunit_product hN hB hmB hε
  have hmin : cyclicMinimum N m ε r ≤ N*B^(N-1) :=
    (cyclic_minimum_le hf (fun h => cyclic_repunit_coprime hN hmB (hc h))).trans
      (repunit_le hN hB)
  calc
    _ ≤ (N:ℝ)*(B:ℝ)^(N-1) * ε^(N-1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hmin) (by positivity)
    _ = (N:ℝ)*((B:ℝ)*ε)^(N-1) := by rw [mul_assoc, mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale _)
      (Nat.cast_nonneg _)

/-- The full cyclic denominator gives an upper bound for either
coprimality convention, with no arithmetic restriction on N. -/
theorem fixed_cyclic_upper_all (hn : 2 ≤ N) (hm : 2 ≤ m) (he : 0 < ε)
    (hu : ε ≤ 1/3) (r : Bool) :
    (cyclicMinimum N m ε r:ℝ) * ε^N ≤ ((m:ℝ)+4)^N := by
  have hmin := (cyclic_radix_minimum (by omega : 0 < N) hm he r).2.le
  have hscale : ((m:ℝ) + ⌈ε⁻¹⌉₊) * ε ≤ (m:ℝ)+4 := by
    have hceil := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ ε⁻¹)) he
    rw [add_mul, inv_mul_cancel₀ he.ne', one_mul] at hceil
    have hmul : (m:ℝ)*ε ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)
    linarith only [hu,hceil,hmul]
  calc
    _ ≤ ((m:ℝ) + ⌈ε⁻¹⌉₊)^N * ε^N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hmin) (by positivity)
    _ = (((m:ℝ) + ⌈ε⁻¹⌉₊) * ε)^N := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hscale _

end TongWorld.ArithmeticCuts
