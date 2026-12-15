import TongWorld.PrimeSlices
import TongWorld.WindowPairs
import TongWorld.WindowGlue
import TongWorld.WindowUpper
import Mathlib.RingTheory.Polynomial.Basic

/-! # Growth at split and obstructed rank budgets -/

namespace TongWorld.ArithmeticCuts
open Polynomial

variable {n m R : ℕ} [NeZero n]

/-- Use the volume estimate until the residual grid spacing is stronger. -/
theorem window_lower (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε:ℝ)^R * ε^(max (n-R) R) := by
  rcases le_total R (n-R) with h|h
  · rw [max_eq_left h]
    refine ⟨Real.exp (-(R:ℝ)/2),Real.exp_pos _,fun ε he hu => ?_⟩
    have hf := (multi_minimum_spec (ZMod n) hr hm Nat.one_pos 0 he).1
    have hd := hf.1
    have hv := multi_log_lower hm he hu hf
    rw [ZMod.card,Real.log_inv] at hv
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_sub hR.le]
    linarith only [hv]
  · rw [max_eq_right h]
    have hn := NeZero.pos n
    refine ⟨(1/(n:ℝ))^R,by positivity,fun ε he _ => ?_⟩
    have hf := (multi_minimum_spec (ZMod n) hr hm Nat.one_pos 0 he).1
    have hs := multi_spacing hm he (by rwa [ZMod.card]) hf
    rw [ZMod.card] at hs
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hs R

/-- A monic factorization of the period at degrees n−R and R gives the
best exponent allowed by volume and grid spacing. Pad the first factor
by a power of X when the budget exceeds half the table size. -/
theorem window_split_growth (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n)
    (P Q : Polynomial (ZMod m)) (hp : P.Monic) (hpL : P.natDegree = n-R)
    (hq : Q.Monic) (hqR : Q.natDegree = R) (h : P*Q = X^n - 1) :
    CycleGrowth n m R (max (n-R) R) R := by
  letI : Fact (1 < m) := ⟨hm⟩
  let k := R - (n-R)
  have hx : (X^k : Polynomial (ZMod m)).Monic := monic_X_pow k
  refine cycle_growth_bounds (hr.trans_le (le_max_right _ _)) hr
    (window_lower hm hr hR) (window_upper hm hr (le_max_right _ _)
      (X^k*P) Q (hx.mul hp) ?_ hq hqR ?_)
  · rw [hx.natDegree_mul hp,natDegree_X_pow,hpL]
    unfold k
    omega
  · rw [mul_assoc,h]
    exact dvd_mul_left _ _

/-- The sum of powers handles every obstruction. Put the remaining
linear factor in the second polynomial and pad it up to rank R. -/
theorem window_obstruction_growth (hn : n.Prime) (hm : 2 ≤ m) (hr : 0 < R)
    (hR : R < n-1) (ho : primeObstruction n m R) :
    CycleGrowth n m R (n-1) R := by
  letI : Fact (1 < m) := ⟨hm⟩
  let P := ∑ i ∈ Finset.range n, (X : Polynomial (ZMod m))^i
  have hp : P.Monic := monic_geom_sum_X hn.ne_zero
  have hl : (X-1 : Polynomial (ZMod m)).Monic := by simpa using monic_X_sub_C (1 : ZMod m)
  have dl : (X-1 : Polynomial (ZMod m)).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1 : ZMod m)
  have he : P*(X-1) = X^n-1 := geom_sum_mul X n
  have hd : P.natDegree = n-1 := by
    have hv := hp.natDegree_mul hl
    rw [he,dl] at hv
    have hn' : (X^n-1 : Polynomial (ZMod m)).natDegree = n := by
      simpa using (natDegree_X_pow_sub_C (n := n) (r := (1 : ZMod m)))
    rw [hn'] at hv
    omega
  have hx : (X^(R-1) : Polynomial (ZMod m)).Monic := monic_X_pow _
  refine cycle_growth_bounds (hr.trans hR) hr (prime_slice_lower hn hm hr hR ho)
    (window_upper hm hr hR.le P ((X-1)*X^(R-1)) hp hd (hl.mul hx) ?_ ?_)
  · rw [hl.natDegree_mul hx,dl,natDegree_X_pow]
    omega
  · rw [← mul_assoc,he]
    exact dvd_mul_right _ _

/-- A cover with the volume or spacing degree bound suffices even if
the two factors have larger total degree than the cycle polynomial. -/
theorem window_cover_growth {n m R : ℕ} [NeZero n] (hm : 2 ≤ m) (hr : 0 < R)
    (hR : R < n) (hc : WindowCover n m (max (n-R) R) R) :
    CycleGrowth n m R (max (n-R) R) R := by
  obtain ⟨P,Q,hp,dp,hq,dq,h⟩ := hc
  exact cycle_growth_bounds (hr.trans_le (le_max_right _ _)) hr (window_lower hm hr hR)
    (window_upper hm hr (le_max_right _ _) P Q hp dp hq dq h)

/-- Use the linear factor at either endpoint of the proper rank range. -/
theorem window_endpoint_growth {n m R : ℕ} [NeZero n] (hm : 2 ≤ m) (hr : 0 < R)
    (hR : R < n) (he : R = 1 ∨ R = n-1) :
    CycleGrowth n m R (max (n-R) R) R := by
  letI : Fact (1 < m) := ⟨hm⟩
  let P := ∑ i ∈ Finset.range n, (X : Polynomial (ZMod m))^i
  have hp : P.Monic := monic_geom_sum_X (NeZero.ne n)
  have hl : (X-1 : Polynomial (ZMod m)).Monic := by simpa using monic_X_sub_C (1 : ZMod m)
  have dl : (X-1 : Polynomial (ZMod m)).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1 : ZMod m)
  have h : P*(X-1) = X^n-1 := geom_sum_mul X n
  have dp : P.natDegree = n-1 := by
    have hd := hp.natDegree_mul hl
    have dn : (X^n-1 : Polynomial (ZMod m)).natDegree = n := by
      simpa using (natDegree_X_pow_sub_C (n := n) (r := (1 : ZMod m)))
    rw [h,dn,dl] at hd
    omega
  rcases he with h1|hn
  · exact window_split_growth hm hr hR P _ hp (by omega) hl (dl.trans h1.symm) h
  · exact window_split_growth hm hr hR _ P hl (by omega) hp (dp.trans hn.symm)
      ((mul_comm _ _).trans h)

/-- A reciprocal splitting of an odd cycle supplies the sharp degree
bound at all proper ranks, over arbitrary correction moduli. -/
theorem odd_split_all_growth {r m R : ℕ} (hm : 2 ≤ m) (hr : 0 < R)
    (hR : R < 2*r+1) (hs : OddSplit r m) :
    CycleGrowth (2*r+1) m R (max (2*r+1-R) R) R := by
  obtain ⟨P,Q,hp,dp,hq,dq,h⟩ := window_pairs hm hs hR.le
  exact window_split_growth hm hr hR P Q hp dp hq dq h

end TongWorld.ArithmeticCuts
