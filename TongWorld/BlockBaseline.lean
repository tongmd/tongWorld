import TongWorld.WindowSearch

/-! # The unrestricted denominator exponent at prime-power order -/

namespace TongWorld.ArithmeticCuts
open Polynomial

/-- In characteristic p the entire period polynomial is a power of
X − 1, so it has a monic factor of each requested degree. -/
theorem block_baseline {n p e R : ℕ} [NeZero n] (hp : p.Prime) (hn : n = p^e)
    (hr : 0 < R) (hR : R < n) : CycleGrowth n p R (max R (n-R)) R := by
  letI : Fact p.Prime := ⟨hp⟩
  have h : (X-1 : Polynomial (ZMod p)).Monic := by
    simpa using monic_X_sub_C (1 : ZMod p)
  have hd : (X-1 : Polynomial (ZMod p)).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1 : ZMod p)
  rw [max_comm]
  refine window_split_growth hp.two_le hr hR _ _ (h.pow (n-R)) ?_ (h.pow R) ?_ ?_
  · rw [natDegree_pow,hd,mul_one]
  · rw [natDegree_pow,hd,mul_one]
  · rw [← pow_add,Nat.sub_add_cancel hR.le,hn,sub_pow_char_pow,one_pow]

theorem block_baseline_level {n p e R : ℕ} [NeZero n] (hp : p.Prime) (hn : n = p^e)
    (hr : 0 < R) (hR : R < n) : cycleLevel n p R = max R (n-R) :=
  (cycle_growth_iff hp.two_le hr hR).mp (block_baseline hp hn hr hR)

end TongWorld.ArithmeticCuts
