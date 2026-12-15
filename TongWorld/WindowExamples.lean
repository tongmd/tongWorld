import TongWorld.WindowReturns

/-! # Intermediate exponents and incompatible local degrees at order thirteen -/

namespace TongWorld.ArithmeticCuts

/-- Two consecutive finite tests certify the exact exponent. -/
theorem prime_return_growth {n m R L : ℕ} [NeZero n] (hn : n.Prime)
    (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) (hd : ¬ n^2 ∣ m)
    (h : ReturnTest n m R L) (h' : ¬ ReturnTest n m R (L-1)) :
    CycleGrowth n m R L R := by
  have hl (l : ℕ) : primeLevel n m R ≤ l ↔ ReturnTest n m R l := by
    rw [prime_level_le hn hm hr hR,if_neg hd]
  have he := (hl L).mpr h
  have hf := mt (hl (L-1)).mp h'
  rw [show L = primeLevel n m R by omega]
  exact prime_rank_growth hn hm hr hR

/-- Three different powers for a fixed table at a fixed rank. -/
theorem thirteen_five :
    CycleGrowth 13 2 5 12 5 ∧ CycleGrowth 13 3 5 9 5 ∧ CycleGrowth 13 5 5 8 5 := by
  refine ⟨?_,?_,?_⟩ <;> apply prime_return_growth <;> decide

/-- The two primes require different degrees in the optimal interval.
The combined upper bound still attains the larger local cost. -/
theorem thirteen_mixed :
    CycleGrowth 13 15 6 8 6 ∧
    (∀ s ∈ Finset.Icc 5 6, (3^s ≡ 1 [MOD 13] ∨ 3^(s-1) ≡ 1 [MOD 13]) ↔ s = 6) ∧
    (∀ s ∈ Finset.Icc 5 6, (5^s ≡ 1 [MOD 13] ∨ 5^(s-1) ≡ 1 [MOD 13]) ↔ s = 5) := by
  refine ⟨?_,by decide,by decide⟩
  apply prime_return_growth <;> decide

end TongWorld.ArithmeticCuts
