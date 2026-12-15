import TongWorld.OddAction
import Mathlib.Algebra.LinearRecurrence

/-! # Monic annihilators and exact lifts of modular sequences -/

namespace TongWorld.ArithmeticCuts
open Polynomial

private theorem window_term (a : ℤ) (i : ℕ) (x : ℕ → ℤ) (k : ℕ) :
    oddAct (C a * X^i) x k = a * x (k+i) := by
  rw [map_mul,map_pow,Module.End.mul_apply,show oddAct (C a) = _ from aeval_C oddShift _,
    Module.algebraMap_end_apply,Pi.smul_apply,smul_eq_mul,show oddAct X = oddShift from aeval_X _]
  congr 1
  induction i generalizing k with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (oddShift^i) x (k+1) = _
    rw [ih,Nat.add_right_comm,Nat.add_assoc]

theorem window_coeff {P : ℤ[X]} {L : ℕ} (h : P.natDegree < L) (x : ℕ → ℤ) (k : ℕ) :
    oddAct P x k = ∑ i ∈ Finset.range L, P.coeff i * x (k+i) := by
  conv_lhs => rw [P.as_sum_range' L h]
  simp only [← C_mul_X_pow_eq_monomial,map_sum,LinearMap.sum_apply,Finset.sum_apply,window_term]

private theorem window_monic {P : ℤ[X]} {L : ℕ} (hp : P.Monic)
    (hL : P.natDegree = L) (x : ℕ → ℤ) (k : ℕ) :
    oddAct P x k = x (k+L) - ∑ i : Fin L, -P.coeff i * x (k+i.val) := by
  have he : P = C 1 * X^L + ∑ i ∈ Finset.range L, C (P.coeff i) * X^i := by
    rw [_root_.map_one,one_mul,← hL]
    exact hp.as_sum
  conv_lhs => rw [he]
  simp only [map_add,LinearMap.add_apply,Pi.add_apply,map_sum,LinearMap.sum_apply,
    Finset.sum_apply,window_term,one_mul,neg_mul,Finset.sum_neg_distrib,sub_neg_eq_add]
  rw [Fin.sum_univ_eq_sum_range (fun i => P.coeff i * x (k+i))]

theorem window_recur {P : ℤ[X]} {L m : ℕ} (hp : P.Monic) (hL : P.natDegree = L)
    (x : ℕ → ℤ) (hx : ∀ k, (m:ℤ) ∣ oddAct P x k) :
    ∃ c : Fin L → ℤ, ∀ k, x (k+L) ≡ ∑ i, c i * x (k+i.val) [ZMOD (m:ℤ)] := by
  refine ⟨fun i => -P.coeff i,fun k => Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)⟩
  rw [← window_monic hp hL]
  exact hx k

theorem window_exact {P : ℤ[X]} {m : ℕ} (hp : P.Monic) (x : ℕ → ℤ)
    (hx : ∀ k, (m:ℤ) ∣ oddAct P x k) :
    ∃ y : ℕ → ℤ, oddAct P y = 0 ∧ ∀ k, (m:ℤ) ∣ x k - y k := by
  let E : LinearRecurrence ℤ := ⟨P.natDegree,fun i => -P.coeff i⟩
  let a : Fin E.order → ℤ := fun i => x i
  let y := E.mkSol a
  have hy (k : ℕ) : y (k+P.natDegree) =
      ∑ i : Fin P.natDegree, -P.coeff i * y (k+i.val) := E.is_sol_mkSol a k
  refine ⟨y,funext fun k => ?_,fun k => ?_⟩
  · rw [window_monic hp rfl,hy,sub_self]
    rfl
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < P.natDegree
    · have he : y k = x k := E.mkSol_eq_init a ⟨k,hk⟩
      rw [he,sub_self]
      exact dvd_zero _
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hk)
    rw [hl,hy]
    have hu := hx l
    rw [window_monic hp rfl] at hu
    rw [← sub_add_sub_cancel (x (l+P.natDegree))
      (∑ i : Fin P.natDegree, -P.coeff i * x (l+i.val)) _]
    refine dvd_add hu ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (ih (l+i.val) (by omega)) _

end TongWorld.ArithmeticCuts
