import TongWorld.CyclicPrecision

/-!
# A radix for every positive cyclic tolerance

Take the first multiple of the modulus strictly above the ceiling of the
reciprocal tolerance. This gives a feasible product with denominator prime
to the modulus even when the modulus itself is too small to serve as radix.
-/

namespace TongWorld.ArithmeticCuts
noncomputable section

variable {N m : ℕ} {ε : ℝ}

/-- The chosen radix is at most one modulus above the rounded reciprocal. -/
theorem cyclic_admissible_radix (hm : 2 ≤ m) (he : 0 < ε) :
    ∃ B : ℕ, 2 ≤ B ∧ m ∣ B ∧ 1 / ((B:ℝ) - 1) ≤ ε ∧
      B ≤ m + ⌈ε⁻¹⌉₊ ∧ (B:ℝ) ≤ 3 * max (m:ℝ) ε⁻¹ := by
  let K := ⌈ε⁻¹⌉₊
  let B := m * (K / m + 1)
  have hB : B = m * (K / m) + m := by simp [B, mul_add]
  have hb : 2 ≤ B := by omega
  have hK : K + 1 ≤ B := by
    have := Nat.mod_lt K (show 0 < m by omega)
    have := Nat.mod_add_div K m
    omega
  have hle : B ≤ m + K := by
    have := Nat.mul_div_le K m
    omega
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hk : ε⁻¹ ≤ (K:ℝ) := Nat.le_ceil _
  have ha : (K:ℝ) + 1 ≤ B := by exact_mod_cast hK
  refine ⟨B, hb, dvd_mul_right _ _, ?_, hle, ?_⟩
  · have hpos : (0:ℝ) < B - 1 := by
      have : (2:ℝ) ≤ B := by exact_mod_cast hb
      linarith
    rw [div_le_iff₀ hpos]
    have h : ε⁻¹ ≤ (B:ℝ) - 1 := by linarith
    simpa only [mul_inv_cancel₀ he.ne'] using mul_le_mul_of_nonneg_left h he.le
  · have h₁ : (B:ℝ) ≤ (m:ℝ) + K := by exact_mod_cast hle
    have h₂ : (K:ℝ) < ε⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [le_max_left (m:ℝ) ε⁻¹, le_max_right (m:ℝ) ε⁻¹]

/-- A finite bound before taking logarithms. Both minimum problems have
an actual minimizer for every positive tolerance. -/
theorem cyclic_radix_minimum (hN : 0 < N) (hm : 2 ≤ m) (he : 0 < ε) (restrict : Bool) :
    let d := cyclicMinimum N m ε restrict
    (CyclicFeasible N m d ε ∧ (restrict = true → Nat.Coprime d m)) ∧
      d < (m + ⌈ε⁻¹⌉₊)^N := by
  obtain ⟨B, hB, hmB, hε, hle, _⟩ := cyclic_admissible_radix hm he
  let S := {d | CyclicFeasible N m d ε ∧ (restrict = true → Nat.Coprime d m)}
  obtain ⟨hf,hc⟩ := cyclic_product hN hB hmB hε
  have hs : B^N - 1 ∈ S := ⟨hf, fun _ => hc⟩
  have hpow := Nat.one_lt_pow hN.ne' (show 1 < B from hB)
  refine ⟨Nat.sInf_mem (s := S) ⟨_, hs⟩, ?_⟩
  exact (Nat.sInf_le hs).trans_lt
    ((show B^N - 1 < B^N by omega).trans_le (Nat.pow_le_pow_left hle N))

/-- The rounded reciprocal gives a sharper upper bound than a constant
multiple of the larger of the modulus and the reciprocal tolerance. -/
theorem cyclic_radix_log (hN : 0 < N) (hm : 2 ≤ m) (he : 0 < ε) (restrict : Bool) :
    Real.log (cyclicMinimum N m ε restrict) <
      (N:ℝ) * Real.log ((m:ℝ) + (⌈ε⁻¹⌉₊:ℝ)) := by
  obtain ⟨⟨hf, _⟩, hlt⟩ := cyclic_radix_minimum hN hm he restrict
  rw [← Real.log_pow]
  exact Real.log_lt_log (by exact_mod_cast hf.1) (by exact_mod_cast hlt)

/-- At reciprocal integer tolerances the logarithmic penalty above log m
is bounded by log (1 + 1/(m ε)) per cyclic index. -/
theorem cyclic_radix_reciprocal (hN : 0 < N) (hm : 2 ≤ m) (he : 0 < ε)
    {k : ℕ} (hk : ε⁻¹ = (k:ℝ)) (restrict : Bool) :
    Real.log (cyclicMinimum N m ε restrict) <
      (N:ℝ) * Real.log m + (N:ℝ) * Real.log (1 + (m:ℝ)⁻¹ * ε⁻¹) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h := cyclic_radix_log hN hm he restrict
  rw [hk, Nat.ceil_natCast] at h
  rw [hk, ← mul_add, ← Real.log_mul hm'.ne' (by positivity), mul_add, mul_one,
    ← mul_assoc, mul_inv_cancel₀ hm'.ne', one_mul]
  exact h

/-- A uniform upper bound with no lower bound on the positive tolerance. -/
theorem cyclic_radix_spec {N m : ℕ} (hN : 0 < N) (hm : 2 ≤ m) {ε : ℝ}
    (he : 0 < ε) (restrict : Bool) :
    let d := cyclicMinimum N m ε restrict
    (CyclicFeasible N m d ε ∧ (restrict = true → Nat.Coprime d m)) ∧
      Real.log d ≤ (N:ℝ) * (Real.log (max (m:ℝ) ε⁻¹) + Real.log 3) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < max (m:ℝ) ε⁻¹ := lt_max_of_lt_right (by positivity)
  refine ⟨(cyclic_radix_minimum hN hm he restrict).1,
    (cyclic_radix_log hN hm he restrict).le.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  rw [← Real.log_mul hp.ne' (by norm_num)]
  apply Real.log_le_log (by positivity)
  have hk : (⌈ε⁻¹⌉₊:ℝ) < ε⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith [le_max_left (m:ℝ) ε⁻¹, le_max_right (m:ℝ) ε⁻¹]

end
end TongWorld.ArithmeticCuts
