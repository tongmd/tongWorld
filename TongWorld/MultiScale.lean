import TongWorld.MultiMerge
import TongWorld.ScaleGrid

/-! # Scaling a sum of real products on a common denominator grid -/

namespace TongWorld.ArithmeticCuts

variable {I : Type*} [Fintype I] [DecidableEq I] {D : I → I → I}
    {m R u c d : ℕ} {ε : ℝ}

/-- Scale one factor of every summand by c. Only the sum is required
to have an integral numerator on the prescribed grid. -/
theorem multi_strip (hc : 0 < c) (huc : u ∣ c) (hr : c ≡ 1 [MOD m])
    (hf : MultiFeasible D m R (u*d) (ε / (c:ℝ))) : MultiFeasible D m R d ε := by
  obtain ⟨hud,a,b,w,A,G,E,ha,hg,hE⟩ := hf
  have hd : 0 < d := Nat.pos_of_mul_pos_left hud
  obtain ⟨q,hq⟩ := huc
  obtain ⟨s,hs⟩ := hr.symm.dvd
  have hs' : (c:ℝ)-1 = (m:ℝ)*s := by exact_mod_cast hs
  have hsum (i j k : I) : (∑ l, (c:ℝ)*a l i*b l j*w l k) =
      (c:ℝ)*(∑ l, a l i*b l j*w l k) := by
    simp only [mul_assoc (c:ℝ),← Finset.mul_sum]
  refine ⟨hd,fun l i => (c:ℝ)*a l i,b,w,fun i j k => (q:ℤ)*A i j k,
    fun i j k => (c:ℤ)*G i j k - s*(if D i j = k then 1 else 0),
    fun i j k => (c:ℝ)*E i j k,?_,?_,?_⟩
  · intro i j k
    rw [hsum,ha,← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity),hq]
    push_cast
    ring
  · intro i j k
    rw [hsum]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ite,Int.cast_one,Int.cast_zero]
    linear_combination (c:ℝ) * (hg i j k) + (if D i j = k then (1:ℝ) else 0) * hs'
  · simp only [mul_pow,← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hE (sq_nonneg (c:ℝ))).trans_eq ?_
    rw [← mul_assoc,← mul_pow,mul_div_cancel₀ _ (by positivity)]

/-- Passing to a divisor of the modulus only changes the integer correction. -/
theorem multi_reduce_modulus {n : ℕ} (h : m ∣ n) (hf : MultiFeasible D n R d ε) :
    MultiFeasible D m R d ε := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨hd,a,b,w,A,G,E,ha,hg,hE⟩ := hf
  refine ⟨hd,a,b,w,A,fun i j k => (v:ℤ)*G i j k,E,ha,?_,hE⟩
  intro i j k
  simpa only [Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_assoc] using hg i j k

end TongWorld.ArithmeticCuts
