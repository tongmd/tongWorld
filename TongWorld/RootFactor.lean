import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finset.Max

/-! # Removing the largest prime-power factor from a quadratic product -/

namespace TongWorld.ArithmeticCuts
open scoped Nat
open Finset

private theorem product_dvd_factorial {S : Finset ℕ} {n : ℕ}
    (h : S ⊆ Icc 1 n) : (∏ i ∈ S, i) ∣ n ! := by
  rw [← prod_Ico_id_eq_factorial, Nat.Ico_succ_right]
  exact prod_dvd_prod_of_subset _ _ _ h

/-- The sums d+i and the positive differences d-i occupy distinct slots
in (N+d)!. The remaining differences i-d occupy distinct slots in (N-d)!. -/
private theorem root_differences {N d : ℕ} (hd : d ∈ Icc 1 N) :
    (∏ i ∈ (Icc 1 N).erase d, (d+i) * (if i < d then d-i else i-d)) ∣ (2*N)! := by
  let S := (Icc 1 N).erase d
  let A := S.filter (· < d)
  let B := S.filter (fun i => ¬ i < d)
  let U := S.image (d+·)
  let V := A.image (d-·)
  let W := B.image (·-d)
  have hS (i : ℕ) : i ∈ S ↔ i ≠ d ∧ 1 ≤ i ∧ i ≤ N := by
    simp only [S, mem_erase, mem_Icc]
  have hA (i : ℕ) : i ∈ A ↔ i ∈ S ∧ i < d := mem_filter
  have hB (i : ℕ) : i ∈ B ↔ i ∈ S ∧ ¬ i < d := mem_filter
  have hUV : Disjoint U V := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,he⟩ := mem_image.mp hy
    have := (hS i).mp hi
    omega
  have hUVsub : U ∪ V ⊆ Icc 1 (N+d) := by
    intro x hx
    apply mem_Icc.mpr
    rcases mem_union.mp hx with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have := (hS i).mp hi
      omega
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have := (hA i).mp hi
      omega
  have hWsub : W ⊆ Icc 1 (N-d) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi',hi''⟩ := (hB i).mp hi
    have := (hS i).mp hi'
    exact mem_Icc.mpr (by omega)
  have hu : (∏ x ∈ U, x) = ∏ i ∈ S, (d+i) := by
    exact prod_image (fun _ _ _ _ he => Nat.add_left_cancel he)
  let gap (i : ℕ) := if i < d then d-i else i-d
  have hv : (∏ x ∈ V, x) = ∏ i ∈ A, gap i := by
    unfold V
    rw [prod_image]
    · exact prod_congr rfl (fun i hi => (if_pos ((hA i).mp hi).2).symm)
    · intro i hi j hj he
      have := (hA i).mp hi
      have := (hA j).mp hj
      omega
  have hw : (∏ x ∈ W, x) = ∏ i ∈ B, gap i := by
    unfold W
    rw [prod_image]
    · exact prod_congr rfl (fun i hi => (if_neg ((hB i).mp hi).2).symm)
    · intro i hi j hj he
      have := (hB i).mp hi
      have := (hB j).mp hj
      omega
  have hprod := Nat.mul_dvd_mul (product_dvd_factorial hUVsub) (product_dvd_factorial hWsub)
  rw [prod_union hUV, hu, hv, hw, mul_assoc, show (∏ i ∈ A, gap i) * ∏ i ∈ B, gap i =
    ∏ i ∈ S, gap i from prod_filter_mul_prod_filter_not S (· < d) gap, ← prod_mul_distrib] at hprod
  have hdn := (mem_Icc.mp hd).2
  rw [show 2*N = N+d+(N-d) by omega]
  exact hprod.trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

/-- After deleting one term with maximum p-adic valuation, the remaining
product has p-adic valuation at most that of (2N)!. -/
theorem root_factor {p N : ℕ} (hp : Nat.Prime p) (hn : 0 < N) :
    ∃ d ∈ Icc 1 N, (∏ i ∈ Icc 1 N, (i^2+1)).factorization p ≤
      (Nat.factorial (2*N)).factorization p + (d^2+1).factorization p := by
  let v (i : ℕ) := (i^2+1).factorization p
  obtain ⟨d,hd,hmax⟩ := exists_max_image (Icc 1 N) v ⟨1, mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  refine ⟨d,hd,?_⟩
  rw [Nat.factorization_prod (fun i _ => Nat.succ_ne_zero (i^2)), Finsupp.finset_sum_apply]
  change (∑ i ∈ Icc 1 N, v i) ≤ _ + v d
  rw [← sum_erase_add _ v hd]
  apply Nat.add_le_add_right
  rw [← hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _), ← prod_pow_eq_pow_sum]
  refine dvd_trans (prod_dvd_prod_of_dvd _ _ ?_) (root_differences hd)
  intro i hi
  have hi' : p^(v i) ∣ i^2+1 := Nat.ordProj_dvd _ _
  have hd' : p^(v i) ∣ d^2+1 :=
    (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr (hmax i (mem_erase.mp hi).2)
  by_cases h : i < d
  · rw [if_pos h, ← Nat.sq_sub_sq]
    simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hd' hi'
  · rw [if_neg h, Nat.add_comm d i, ← Nat.sq_sub_sq]
    simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hi' hd'

end TongWorld.ArithmeticCuts
