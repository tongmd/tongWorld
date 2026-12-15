import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Lemmas

/-! # Binomial moments of a cyclic convolution kernel in prime characteristic -/

namespace TongWorld.ArithmeticCuts
open Polynomial

variable {p n e L t : ℕ} [Fact p.Prime] [NeZero n]

/-- Cyclic coordinates in the basis of powers of 1+X. -/
private noncomputable def momentPoly (x : ZMod n → ZMod p) : Polynomial (ZMod p) :=
  ∑ i, C (x i) * (X+1)^i.val

private theorem moment_coeff (x : ZMod n → ZMod p) (a : ℕ) :
    (momentPoly x).coeff a = ∑ i, x i * (i.val.choose a : ZMod p) := by
  simp only [momentPoly,finset_sum_coeff,coeff_C_mul,coeff_X_add_one_pow]

/-- The last nonzero coordinate survives as a coefficient of the transformed polynomial. -/
private theorem moment_support (y : ZMod n → ZMod p) (hy : y ≠ 0)
    (hs : ∀ i : ZMod n, L < i.val → y i = 0) :
    ∃ a ≤ L, (momentPoly y).coeff a ≠ 0 := by
  let s := Finset.univ.filter fun i => y i ≠ 0
  have hne : s.Nonempty := by
    by_contra h
    apply hy
    funext i
    by_contra hi
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s ZMod.val hne
  have hj' := (Finset.mem_filter.mp hj).2
  refine ⟨j.val,le_of_not_gt (fun h => hj' (hs j h)),?_⟩
  rw [moment_coeff,Finset.sum_eq_single j]
  · simpa using hj'
  · intro i hi hij
    by_cases h : y i = 0
    · rw [h,zero_mul]
    have hlt : i.val < j.val := lt_of_le_of_ne
      (hmax i (Finset.mem_filter.mpr ⟨hi,h⟩)) (fun h => hij (ZMod.val_injective n h))
    rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,mul_zero]
  · simp

/-- The image of 1+X modulo X^n has order dividing n, so multiplication
in this quotient sends cyclic convolution to ordinary multiplication. -/
private theorem moment_product (hn : n = p^e) (x y : ZMod n → ZMod p)
    (hc : ∀ k : ZMod n, ∑ i : ZMod n, ∑ j : ZMod n,
      x i * y j * (if i+j=k then (1:ZMod p) else 0) = 0) :
    X^n ∣ momentPoly x * momentPoly y := by
  let φ := AdjoinRoot.mk (X^n : Polynomial (ZMod p))
  let z := φ (X+1)
  have hz : z^n = 1 := by
    have hf : ((X:Polynomial (ZMod p))+1)^n = X^n+1 := by
      rw [hn,add_pow_char_pow _ _ p e,one_pow]
    have hh : φ (X^n) = 0 := AdjoinRoot.mk_self
    rw [show z = φ (X+1) from rfl,← map_pow,hf,map_add,hh,map_one,zero_add]
  rw [← AdjoinRoot.mk_eq_zero,map_mul]
  trans ∑ k : ZMod n, φ (C (∑ i, ∑ j, x i * y j * (if i+j=k then 1 else 0))) * z^k.val
  · simp only [momentPoly,map_sum,map_mul,map_pow,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [apply_ite C,apply_ite φ,map_one,map_zero,mul_ite,mul_one,mul_zero,
      ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [ZMod.val_add,← pow_eq_pow_mod _ hz,pow_add]
    unfold z φ
    ac_rfl
  · simp only [hc,map_zero,zero_mul,Finset.sum_const_zero]

/-- An annihilator supported in 0,...,L forces vanishing of the first
t binomial moments whenever t+L is at most the prime-power period. -/
theorem block_moments (hn : n = p^e) (ht : t+L ≤ n) (x y : ZMod n → ZMod p)
    (hy : y ≠ 0) (hs : ∀ i : ZMod n, L < i.val → y i = 0)
    (hc : ∀ k : ZMod n, ∑ i : ZMod n, ∑ j : ZMod n,
      x i * y j * (if i+j=k then (1:ZMod p) else 0) = 0) :
    ∀ a : Fin t, ∑ i : ZMod n, x i * (i.val.choose a.val : ZMod p) = 0 := by
  obtain ⟨b,hb,hby⟩ := moment_support y hy hs
  have hY : momentPoly y ≠ 0 := fun h => hby (by rw [h,coeff_zero])
  have hy' := natTrailingDegree_le_of_ne_zero hby
  intro a
  rw [← moment_coeff]
  by_contra ha
  have hX : momentPoly x ≠ 0 := fun h => ha (by rw [h,coeff_zero])
  have hx' := natTrailingDegree_le_of_ne_zero ha
  have hlt : (momentPoly x * momentPoly y).natTrailingDegree < n := by
    rw [natTrailingDegree_mul hX hY]
    omega
  exact (trailingCoeff_nonzero_iff_nonzero.mpr (mul_ne_zero hX hY))
    (X_pow_dvd_iff.mp (moment_product hn x y hc) _ hlt)

end TongWorld.ArithmeticCuts
