import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! # Simultaneous bounds for the prime powers in values of n² + 1 -/

namespace TongWorld.ArithmeticCuts
open Finset

/-- Small primes use their largest possible powers. For larger primes,
the fourth power is enough throughout the interval. -/
theorem root_envelope (b C : ℕ) (hb : 1 ≤ b) :
    ∃ W : ℕ, 0 < W ∧ W ≤ 2^((5+8*C)*(b^2)) ∧
      ∀ p : ℕ, Nat.Prime p → p ≤ C*(b^2) → ∀ x : ℕ, 0 < x → x ≤ (b^2)^2+1 →
        x.factorization p ≤ W.factorization p := by
  let B := (b^2)^2+1
  let L := ∏ q ∈ Icc 1 b, q ^ Nat.log q B
  let P := primorial (C*b^2)
  have hL : 0 < L := prod_pos fun _ hq => pow_pos (mem_Icc.mp hq).1 _
  have hP : 0 < P := primorial_pos _
  have hW := Nat.mul_pos hL (pow_pos hP 4)
  have hbound {q : ℕ} (h : b < q) : B ≤ q^4 := by
    have hlt := Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)
    rw [show B = b^4+1 by unfold B; ring]
    exact hlt
  refine ⟨L*P^4,hW,?_,?_⟩
  · have hbnd : B ≤ 2^(5*b) := by
      have ht := hbound (q := 2^b) Nat.lt_two_pow_self
      rw [← pow_mul] at ht
      exact ht.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hsmall : L ≤ (2^(5*b))^b := by
      have hsize : (Icc 1 b).card = b := by rw [Nat.card_Icc]; omega
      calc
        L ≤ ∏ _q ∈ Icc 1 b, 2^(5*b) := by
          exact prod_le_prod (fun _ _ => Nat.zero_le _) fun q _ =>
            (Nat.pow_log_le_self q (Nat.succ_ne_zero _)).trans hbnd
        _ = _ := by rw [prod_const,hsize]
    have hlarge : P ≤ 4^(C*b^2) := primorial_le_4_pow _
    refine (Nat.mul_le_mul hsmall (Nat.pow_le_pow_left hlarge 4)).trans_eq ?_
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  intro p hp hpc x hx hxb
  apply (hp.pow_dvd_iff_le_factorization hW.ne').mp
  by_cases hpb : p ≤ b
  · have hlog : x.factorization p ≤ Nat.log p B :=
      Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hx.ne').trans hxb)
    have hdiv : p ^ Nat.log p B ∣ L :=
      dvd_prod_of_mem (fun q => q ^ Nat.log q B) (mem_Icc.mpr ⟨hp.pos,hpb⟩)
    exact dvd_mul_of_dvd_left ((pow_dvd_pow p hlog).trans hdiv) _
  have hfour : x.factorization p ≤ 4 :=
    Nat.factorization_le_of_le_pow (hxb.trans (hbound (lt_of_not_ge hpb)))
  have hdiv : p ∣ P := dvd_prod_of_mem (fun q => q)
    (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpc),hp⟩)
  exact dvd_mul_of_dvd_right ((pow_dvd_pow p hfour).trans (pow_dvd_pow_of_dvd hdiv _)) _

end TongWorld.ArithmeticCuts
