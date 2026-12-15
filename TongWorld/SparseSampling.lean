import TongWorld.QuenchedGraphSelection
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Weighted sampling without replacement

Deleting one distinguished element of a subset counts each larger subset
exactly once for each of its elements. This gives a recurrence depending
on the remaining total weight, also when some of the weights vanish.
-/

namespace TongWorld

variable {α : Type*} [Fintype α]

/-- Double count a subset with a distinguished element, weighted by
the product of its entries. -/
theorem subset_prod_step (k : ℕ) (w : α → ℝ) :
    ((k : ℝ) + 1) * (∑ S : {s : Finset α // s.card = k + 1}, ∏ i ∈ S.val, w i) =
    ∑ S : {s : Finset α // s.card = k}, ((∑ i, w i) - ∑ i ∈ S.val, w i) *
      ∏ i ∈ S.val, w i := by
  classical
  let A (m : ℕ) := {s : Finset α // s.card = m}
  calc
    _ = ∑ i : α, ∑ S : A (k+1), if i ∈ S.val then ∏ j ∈ S.val, w j else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter, show Finset.univ.filter (fun i => i ∈ S.val) = S.val
        from by ext; simp, Finset.sum_const, S.property, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ = ∑ i : α, ∑ S : A k, if i ∉ S.val then w i * (∏ j ∈ S.val, w j) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij'
        (fun S h => ⟨S.val.erase i, by
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp h).2, S.property, Nat.add_sub_cancel]⟩)
        (fun S h => ⟨insert i S.val, by
          rw [Finset.card_insert_of_not_mem (Finset.mem_filter.mp h).2, S.property]⟩)
        (by intro S h; simp) (by intro S h; simp) ?_ ?_ ?_
      · intro S h
        exact Subtype.ext (Finset.insert_erase (Finset.mem_filter.mp h).2)
      · intro S h
        exact Subtype.ext (Finset.erase_insert (Finset.mem_filter.mp h).2)
      · intro S h
        exact (Finset.mul_prod_erase S.val w (Finset.mem_filter.mp h).2).symm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      congr 1
      have hs := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (fun i => i ∈ S.val) w
      rw [show Finset.univ.filter (fun i => i ∈ S.val) = S.val from by ext; simp] at hs
      exact eq_sub_of_add_eq (by rw [add_comm]; exact hs)

theorem subset_prod_zero (w : α → ℝ) :
    (∑ S : {s : Finset α // s.card = 0}, ∏ i ∈ S.val, w i) = 1 := by
  have hz (S : {s : Finset α // s.card = 0}) : S.val = ∅ := Finset.card_eq_zero.mp S.property
  simp [hz, Fintype.card_finset_len]

/-- Removing the distinctness requirement only adds nonnegative terms. -/
theorem factorial_mul_subset_prod_le (M : ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (M.factorial : ℝ) * (∑ S : {s : Finset α // s.card = M}, ∏ e ∈ S.val, w e) ≤
      (∑ e, w e)^M := by
  induction M with
  | zero => simp [subset_prod_zero]
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm (_ + 1), mul_assoc,
      subset_prod_step, pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun i _ => hw i))
    rw [mul_left_comm (∑ i, w i), Finset.mul_sum _ _ (∑ i, w i)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (Finset.sum_nonneg fun i _ => hw i))
      (Finset.prod_nonneg fun i _ => hw i)

/-- The ordered-pair sum of a symmetric function counts every simple edge
twice and counts each diagonal entry once. -/
theorem circle_edge_sum {n : ℕ} (w : Fin n → Fin n → ℝ) (hs : ∀ i j, w i j = w j i) :
    2 * (∑ e : CircleGraphEdge n, w e.val.1 e.val.2) =
      (∑ i, ∑ j, w i j) - ∑ i, w i i := by
  have hh : (∑ e : CircleGraphEdge n, w e.val.1 e.val.2) =
      ∑ i, ∑ j, if i < j then w i j else 0 := by
    let s := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
    rw [← Finset.sum_subtype (p := fun p : Fin n × Fin n => p.1 < p.2)
      s (by simp [s]) (fun p => w p.1 p.2)]
    unfold s
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  have rev : (∑ i, ∑ j, if i < j then w i j else 0) =
      ∑ i, ∑ j, if j < i then w i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hs i j]
  rw [hh, two_mul]
  conv_lhs => rhs; rw [rev]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdiag : (∑ j, if i = j then w i j else 0) = w i i := by simp
  rw [← Finset.sum_add_distrib, ← hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt_of_ge h.le, h.ne]
  · subst j; simp
  · simp [h, not_lt_of_ge h.le, h.ne']

/-- Cardinality formula avoiding subtraction in the natural numbers. -/
theorem circle_edge_card (n : ℕ) :
    2 * (Fintype.card (CircleGraphEdge n) : ℝ) = (n : ℝ)^2 - n := by
  simpa [sq] using circle_edge_sum (n := n) (fun _ _ => 1) (fun _ _ => rfl)

end TongWorld
