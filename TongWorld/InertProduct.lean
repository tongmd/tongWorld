import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A factorial divisor supported on primes inert in the Gaussian integers -/

namespace TongWorld.ArithmeticCuts
open Finset

def inertProduct (S : Finset ℕ) (N : ℕ) := ∏ p ∈ S, p ^ (N/p)

variable {S : Finset ℕ} {N : ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p % 4 = 3)

include hs

theorem inert_coprime :
    Nat.Coprime (inertProduct S N) (∏ i ∈ Icc 1 N, (i^2+1)) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  obtain ⟨hpr,hm⟩ := hs p hp
  apply Nat.Coprime.pow_left
  apply Nat.coprime_prod_right_iff.mpr
  intro i _
  apply hpr.coprime_iff_not_dvd.mpr
  intro hdiv
  apply hpr.mod_four_ne_three_of_dvd_isSquare_neg_one (dvd_refl p) _ hm
  have he : ((i:ZMod p)^2+1) = 0 := by
    simpa using (ZMod.natCast_zmod_eq_zero_iff_dvd (i^2+1) p).mpr hdiv
  exact ⟨i,(eq_neg_of_add_eq_zero_left he).symm.trans (sq _)⟩

theorem inert_dvd_factorial (N : ℕ) :
    inertProduct S N ∣ Nat.factorial N := by
  induction S using Finset.induction_on with
  | empty => simp [inertProduct]
  | @insert p S hp ih =>
    have hpr := (hs p (mem_insert_self _ _)).1
    have hs' (q) (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p^(N/p)) (inertProduct S N) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hpr (hs' q hq).1).mpr
        (fun he => hp (he.symm ▸ hq)))
    have hdiv : p^(N/p) ∣ Nat.factorial N := by
      apply (hpr.pow_dvd_factorial_iff (by omega : Nat.log p N < Nat.log p N + 2)).mpr
      have h := Finset.single_le_sum (f := fun i => N/p^i)
        (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p N + 2) from
          mem_Ico.mpr ⟨le_rfl,by omega⟩)
      simpa only [pow_one] using h
    unfold inertProduct
    rw [prod_insert hp]
    exact hcop.mul_dvd_of_dvd_of_dvd hdiv (ih hs')

theorem inert_growth {A : ℕ} (hn : 0 < N) (hd : ∀ p ∈ S, p ∣ N)
    (hm : (A:ℝ) < ∑ p ∈ S, Real.log p / p) :
    2 ^ (A*N) < inertProduct S N := by
  have hp : 0 < inertProduct S N :=
    Finset.prod_pos (fun p h => pow_pos (hs p h).1.pos _)
  suffices (2:ℝ)^(A*N) < (inertProduct S N:ℝ) by exact_mod_cast this
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  have hlog : Real.log (inertProduct S N:ℝ) = (∑ p ∈ S, Real.log p / p)*N := by
    unfold inertProduct
    rw [Nat.cast_prod,Real.log_prod,Finset.sum_mul]
    · apply Finset.sum_congr rfl
      intro p h
      have hpr := (hs p h).1.pos
      rw [Nat.cast_pow,Real.log_pow,Nat.cast_div (hd p h) (by positivity)]
      ring
    intro p h
    have hpr := (hs p h).1.pos
    positivity
  rw [hlog,Real.log_pow,Nat.cast_mul]
  have h2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_of_le_one_right (by positivity) h2).trans_lt
    (mul_lt_mul_of_pos_right hm (by positivity))

end TongWorld.ArithmeticCuts
