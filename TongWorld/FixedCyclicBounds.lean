import TongWorld.FixedCyclicUpper
import TongWorld.FixedCyclicLower
import TongWorld.RecordLower

/-! # Explicit two-sided bounds for fixed cyclic addition -/

namespace TongWorld.ArithmeticCuts

/-- Cyclic feasibility is ordinary merge feasibility for addition on Fin N. -/
theorem cyclic_feasible_iff_merge (N m d : ℕ) (ε : ℝ) :
    CyclicFeasible N m d ε ↔ MergeFeasible (@cyclicDecoder N) m d ε := by
  simp only [CyclicFeasible,MergeFeasible,Fintype.card_fin]

/-- The same set of denominators is minimized under either convention. -/
theorem cyclic_minimum_eq_merge (N m : ℕ) (ε : ℝ) (r : Bool) :
    cyclicMinimum N m ε r = mergeMinimum (@cyclicDecoder N) m ε r := by
  unfold cyclicMinimum mergeMinimum
  simp_rw [cyclic_feasible_iff_merge]

variable {N m : ℕ} {ε : ℝ}

/-- Unrestricted denominators always have exponent N−1. The same bounds
apply under the coprimality convention if N and m are coprime. -/
theorem fixed_cyclic_bounds (hn : 2 ≤ N) (hm : 2 ≤ m) (he : 0 < ε)
    (hu : ε ≤ 1/3) (r : Bool) (hc : r = true → Nat.Coprime N m) :
    1/2 ≤ (cyclicMinimum N m ε r:ℝ)*ε^(N-1) ∧
      (cyclicMinimum N m ε r:ℝ)*ε^(N-1) ≤ N*((m:ℝ)+4)^(N-1) := by
  have hf := (cyclic_radix_minimum (by omega : 0 < N) hm he r).1.1
  have hl := fixed_cyclic_lower_const hn hm he (by linarith only [hu]) hf
  exact ⟨by linarith only [hl], fixed_cyclic_upper hn hm he hu r hc⟩

/-- If N and m share a prime, the coprime minimum has exponent N. -/
theorem fixed_cyclic_coprime_bounds (hn : 2 ≤ N) (hm : 2 ≤ m) (he : 0 < ε)
    (hu : ε ≤ 1/3) (hnm : ¬ Nat.Coprime N m) :
    1 / (((m:ℝ)+1)*(N:ℝ)^2)^N ≤ (cyclicMinimum N m ε true:ℝ)*ε^N ∧
      (cyclicMinimum N m ε true:ℝ)*ε^N ≤ ((m:ℝ)+4)^N := by
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨hf,hc⟩ := (cyclic_radix_minimum (by omega : 0 < N) hm he true).1
  have hlow := record_coprime_lower (0 : Fin N) cyclicDecoder (cyclicDecoder_reach N)
    (cyclicDecoder_exact N) (by simpa only [Fintype.card_fin] using hn) hm he
    (by simpa only [Fintype.card_fin] using hnm) (hc rfl)
    ((cyclic_feasible_iff_merge N m _ ε).mp hf)
  exact ⟨by simpa only [Fintype.card_fin] using hlow, fixed_cyclic_upper_all hn hm he hu true⟩

/-- In the shared-prime case the ratio grows as 1/ε. Both constants
below depend only on the fixed order and modulus. -/
theorem fixed_cyclic_ratio_bounds (hn : 2 ≤ N) (hm : 2 ≤ m) (he : 0 < ε)
    (hu : ε ≤ 1/3) (hnm : ¬ Nat.Coprime N m) :
    let ratio := (cyclicMinimum N m ε true:ℝ) / (cyclicMinimum N m ε false:ℝ)
    1 / ((((m:ℝ)+1)*(N:ℝ)^2)^N * (N*((m:ℝ)+4)^(N-1))) ≤ ε*ratio ∧
      ε*ratio ≤ 2*((m:ℝ)+4)^N := by
  obtain ⟨hu₁,hu₂⟩ := fixed_cyclic_bounds hn hm he hu false (by simp)
  obtain ⟨hc₁,hc₂⟩ := fixed_cyclic_coprime_bounds hn hm he hu hnm
  have hp : ε^N = ε*ε^(N-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have heq : ε*((cyclicMinimum N m ε true:ℝ) / (cyclicMinimum N m ε false:ℝ)) =
      ((cyclicMinimum N m ε true:ℝ)*ε^N) / ((cyclicMinimum N m ε false:ℝ)*ε^(N-1)) := by
    rw [hp, ← mul_assoc, mul_div_mul_right _ _ (by positivity),mul_comm _ ε,mul_div_assoc]
  dsimp only
  rw [heq,← div_div]
  refine ⟨div_le_div₀ (by positivity) hc₁ (lt_of_lt_of_le (by norm_num) hu₁) hu₂,?_⟩
  exact (div_le_div₀ (by positivity) hc₂ (by norm_num) hu₁).trans_eq (by ring)

end TongWorld.ArithmeticCuts
