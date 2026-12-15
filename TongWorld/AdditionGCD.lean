import TongWorld.AdditionRecords
import TongWorld.ClassExponent

/-! # Consequences for addition tables and the first repeated prime -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    {N m L : ℕ} {ε : ℝ}

/-- The gcd stabilizes even when the action is given just by translations. -/
theorem addition_minimum_gcd (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Nat.gcd (mergeMinimum (fun i j : I => i+j) m ε false) m =
      Nat.gcd (Fintype.card I) m :=
  record_minimum_gcd 0 _ (addition_reach I) (addition_exact I) hn hm

theorem addition_class_limit (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : L ∣ m) (r : ℕ) :
    Tendsto (fun ε : ℝ =>
      Real.log (classMinimum (fun i j : I => i+j) m L r ε:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 (classExponent (Fintype.card I) m L r:ℝ)) :=
  record_class_limit 0 (addition_reach I) (addition_exact I) hn hm hL r

theorem cyclic_minimum_gcd (hn : 2 ≤ N) (hm : 2 ≤ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Nat.gcd (cyclicMinimum N m ε false) m = Nat.gcd N m := by
  letI : NeZero N := ⟨by omega⟩
  simpa only [cyclic_minimum_eq_merge,Fintype.card_fin] using
    record_minimum_gcd (0:Fin N) cyclicDecoder (cyclicDecoder_reach N)
      (cyclicDecoder_exact N) (by simpa using hn) hm

/-- An explicit sufficient precision for the unrestricted cyclic minimum. -/
theorem cyclic_minimum_gcd_of_small (hn : 2 ≤ N) (hm : 2 ≤ m)
    (he : 0 < ε) (hu : ε ≤ 1/3)
    (hs : (N:ℝ)*((m:ℝ)+4)^(N-1)*ε*(Real.sqrt N)^N < 1) :
    Nat.gcd (cyclicMinimum N m ε false) m = Nat.gcd N m := by
  letI : NeZero N := ⟨by omega⟩
  have hf := (cyclic_radix_minimum (by omega : 0 < N) hm he false).1.1
  rw [cyclic_feasible_iff_merge] at hf
  have hb := fixed_cyclic_upper hn hm he hu false (by simp)
  have hl := mul_le_mul_of_nonneg_right hb he.le
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ N)] at hl
  have h := record_grid_gcd (0:Fin N) cyclicDecoder (cyclicDecoder_reach N)
    (cyclicDecoder_exact N) he hf
  rw [Fintype.card_fin] at h
  refine (h ?_).2 (cyclic_minimum_eq_merge N m ε false)
  rw [mul_pow,mul_comm ((Real.sqrt N)^N),← mul_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl (by positivity)) hs

/-- With cyclic order four and modulus two, a single power of two suffices
throughout a family with the optimal exponent. -/
theorem order_four_single_two :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, CyclicFeasible 4 2 d ε ∧ d ≡ 2 [MOD 4] ∧ (d:ℝ)*ε^3 ≤ C := by
  have h := shifted_repunit (N := 4) (m := 2) (h := 2) (M := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun ε he hu => ?_⟩
  obtain ⟨d,hf,hr,hb⟩ := h ε he hu
  exact ⟨d,hf,hr.trans (by decide),hb⟩

/-- Modulo four the two even classes have exponent three, the odd classes four. -/
theorem order_four_class_limit (r : ℕ) :
    Tendsto (fun ε : ℝ =>
      Real.log (classMinimum (@cyclicDecoder 4) 2 4 r ε:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 (if 2 ∣ r then (3:ℝ) else 4)) := by
  have h := cyclic_class_limit (N := 4) (m := 2) (L := 4) (by decide) (by decide) (by decide) r
  have he : Nat.gcd (Nat.gcd 4 2) 4 = 2 := by decide
  simpa [classExponent,he,apply_ite Nat.cast] using h

end TongWorld.ArithmeticCuts
