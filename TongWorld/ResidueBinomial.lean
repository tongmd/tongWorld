import TongWorld.ResidueModes
import Mathlib.Data.Nat.Choose.Lucas

/-! # The cyclic addition tensor from a binomial change of basis -/

namespace TongWorld.ArithmeticCuts

open Polynomial

private theorem residue_binomial_expand {p a : ℕ} (ha : a < p) :
    (X+1 : ℤ[X])^a = ∑ i : Fin p, C (a.choose i.val : ℤ) * X^i.val := by
  have hd : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
  have h : ((X+1 : ℤ[X])^a).natDegree < p := by rw [natDegree_pow,hd,mul_one]; exact ha
  rw [Fin.sum_univ_eq_sum_range (fun i => C (a.choose i : ℤ) * X^i)]
  simpa only [coeff_X_add_one_pow,C_mul_X_pow_eq_monomial] using
    ((X+1 : ℤ[X])^a).as_sum_range' p h

/-- Extract a coefficient of the product of three binomial expansions. -/
private theorem residue_binomial_sum {p a b c : ℕ} (ha : a < p) (hb : b < p) (hc : c < p)
    (t : ℕ) :
    (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p,
      (a.choose i.val : ℤ) * b.choose j.val * c.choose k.val * topSum t i j k) =
        ((a+b+c).choose t : ℤ) := by
  rw [← coeff_X_add_one_pow ℤ, pow_add, pow_add, residue_binomial_expand ha,
    residue_binomial_expand hb, residue_binomial_expand hc]
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum,finset_sum_coeff]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm (C _) _ (C _),← C_mul,← pow_add,
    mul_mul_mul_comm (C _) _ (C _),← C_mul,← pow_add,
    coeff_C_mul,coeff_X_pow]
  simp only [topSum,eq_comm]

/-- Lucas' formula only uses the first t base-p digits of the upper
argument when the lower argument is below p^t. -/
private theorem residue_choose_period {p t k : ℕ} (hp : p.Prime) (hk : k < p^t) (s : ℕ) :
    (s.choose k : ℤ) ≡ ((s%(p^t)).choose k : ℤ) [ZMOD (p:ℤ)] := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mul_prod_range_choose (n:=s) (k:=k) (p:=p) t
  simp only [Nat.div_eq_of_lt hk,Nat.choose_zero_right,Nat.cast_one,one_mul] at h
  have h' := Choose.choose_modEq_prod_range_choose (Nat.mod_lt s (pow_pos hp.pos t)) hk
  refine h.trans (Int.ModEq.trans ?_ h'.symm)
  apply congrArg (fun z : ℤ => z % (p:ℤ))
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hd : p^i*p ∣ p^t := by
    rw [← pow_succ]
    exact pow_dvd_pow p (Finset.mem_range.mp hi)
  rw [← Nat.mod_mul_right_div_self (s % p^t),Nat.mod_mod_of_dvd _ hd,
    Nat.mod_mul_right_div_self]

private theorem residue_binomial_digit {p n t : ℕ} [NeZero n] (hp : p.Prime)
    (hn : n = p^t) (s : ℕ) :
    (s.choose (n-1) : ℤ) ≡ (if (s : ZMod n) = -1 then 1 else 0) [ZMOD (p:ℤ)] := by
  have hp' := NeZero.pos n
  have hl : n-1 < n := Nat.sub_lt hp' Nat.one_pos
  have h : (s.choose (n-1) : ℤ) ≡ ((s%n).choose (n-1) : ℤ) [ZMOD (p:ℤ)] := by
    rw [hn] at hl ⊢
    exact residue_choose_period hp hl s
  have hneg : (-1 : ZMod n).val = n-1 := by
    have he : ((n-1:ℕ) : ZMod n) = -1 := by
      rw [Nat.cast_sub hp',Nat.cast_one,ZMod.natCast_self,zero_sub]
    rw [← he,ZMod.val_natCast_of_lt hl]
  have he : (s : ZMod n) = -1 ↔ s%n = n-1 := by
    rw [← (ZMod.val_injective n).eq_iff,hneg,ZMod.val_natCast]
  simp only [he]
  split_ifs with hs
  · simpa only [hs,Nat.choose_self,Nat.cast_one] using h
  · have := Nat.mod_lt s hp'
    simpa only [Nat.choose_eq_zero_of_lt (by omega : s%n < n-1),Nat.cast_zero] using h

theorem residue_binomial_entries {p t n : ℕ} [NeZero n] (hp : p.Prime) (hn : n = p^t)
    (i j k : ZMod n) :
    let A : ZMod n → Fin n → ℤ := fun u v => u.val.choose v.val
    modeChange (topSum (n-1)) A A (fun z => A (-z-1)) i j k ≡
      (if i+j=k then 1 else 0) [ZMOD (p:ℤ)] := by
  intro A
  unfold modeChange A
  rw [residue_binomial_sum i.val_lt j.val_lt (-k-1).val_lt]
  have h := residue_binomial_digit hp hn (i.val+j.val+(-k-1).val)
  simpa only [Nat.cast_add,ZMod.natCast_zmod_val,← add_sub_assoc,sub_eq_iff_eq_add,
    neg_add_cancel,add_neg_eq_zero] using h

/-- For a cyclic table of order n = p^t, the degree n−1 coefficient
detects addition modulo n after a shift of the third input. -/
theorem residue_power_binomial {p t n : ℕ} [NeZero n] (hp : p.Prime) (_ht : 0 < t)
    (hn : n = p^t) :
    ∃ A B C : ZMod n → Fin n → ℤ, ∀ i j k,
      modeChange (topSum (n-1)) A B C i j k ≡
        (if i+j=k then 1 else 0) [ZMOD (p:ℤ)] := by
  let A : ZMod n → Fin n → ℤ := fun i t => i.val.choose t.val
  exact ⟨A,A,fun k => A (-k-1),residue_binomial_entries hp hn⟩

/-- The degree p−1 coefficient detects addition after shifting the third input. -/
theorem residue_binomial {p : ℕ} [NeZero p] (hp : p.Prime) :
    ∃ A B C : ZMod p → Fin p → ℤ, ∀ i j k,
      modeChange (topSum (p-1)) A B C i j k ≡
        (if i+j=k then 1 else 0) [ZMOD (p:ℤ)] :=
  residue_power_binomial hp Nat.one_pos (pow_one p).symm

end TongWorld.ArithmeticCuts
