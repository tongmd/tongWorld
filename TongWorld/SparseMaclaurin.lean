import TongWorld.SparseEdgeSum
import TongWorld.SparsePressureTransfer
import Mathlib.Algebra.Order.Chebyshev

/-!
# Maclaurin's bound for the mean product of a simple edge sample

The weight of subsets containing a given element increases with its
weight. Chebyshev's sum inequality therefore controls the average weight
removed by a draw, improving the elementary sparse comparison to a
constant-one bound at every sample size.
-/

noncomputable section
namespace TongWorld
open scoped Classical

variable {α : Type*} [Fintype α]

private def markedSubset (k : ℕ) (w : α → ℝ) (i : α) : ℝ :=
  ∑ S : {s : Finset α // s.card = k}, if i ∈ S.val then ∏ x ∈ S.val, w x else 0

/-- Swap the marked elements. Subsets containing both retain their weight. -/
private theorem markedSubset_monovary (k : ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Monovary (markedSubset k w) w := by
  intro i j hij
  let σ := Equiv.swap i j
  let e : Equiv.Perm {s : Finset α // s.card = k} :=
    σ.finsetCongr.subtypeEquiv (fun s => by simp)
  unfold markedSubset
  rw [← Equiv.sum_comp e (fun S => if j ∈ S.val then ∏ x ∈ S.val, w x else 0)]
  refine Finset.sum_le_sum fun S _ => ?_
  have he : (e S).val = S.val.map σ.toEmbedding := rfl
  simp only [he, Finset.mem_map_equiv, show σ.symm j = i by simp [σ], Finset.prod_map]
  by_cases hi : i ∈ S.val
  · simp only [if_pos hi]
    by_cases hj : j ∈ S.val
    · have hfix : {a | σ a ≠ a} ⊆ (S.val : Set α) := by
        intro x hx
        by_cases hxi : x = i
        · exact hxi.symm ▸ hi
        by_cases hxj : x = j
        · exact hxj.symm ▸ hj
        exact (hx (Equiv.swap_apply_of_ne_of_ne hxi hxj)).elim
      exact (σ.prod_comp S.val w hfix).ge
    · refine Finset.prod_le_prod (fun x _ => hw x) fun x hx => ?_
      change w x ≤ w (σ x)
      by_cases hxi : x = i
      · simpa [σ,hxi] using hij.le
      · have hxj : x ≠ j := fun h => hj (h ▸ hx)
        rw [show σ x = x from Equiv.swap_apply_of_ne_of_ne hxi hxj]
  · simp [hi]

private theorem markedSubset_sum (k : ℕ) (w f : α → ℝ) :
    ∑ i, markedSubset k w i * f i =
      ∑ S : {s : Finset α // s.card = k}, (∑ i ∈ S.val, f i) * ∏ i ∈ S.val, w i := by
  simp only [markedSubset, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, show Finset.univ.filter (fun i => i ∈ S.val) = S.val
    from by ext; simp]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem maclaurin_step (k : ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (Fintype.card α : ℝ) * (((k:ℝ)+1) *
      ∑ S : {s : Finset α // s.card = k+1}, ∏ i ∈ S.val, w i) ≤
      ((Fintype.card α:ℝ) - k) * (∑ i, w i) *
        ∑ S : {s : Finset α // s.card = k}, ∏ i ∈ S.val, w i := by
  have hm := (markedSubset_monovary k w hw).sum_mul_sum_le_card_mul_sum
  have ht := markedSubset_sum k w (fun _ => 1)
  have hcard (S : {s : Finset α // s.card = k}) : S.val.card = k := S.property
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum] at ht
  rw [ht, markedSubset_sum] at hm
  rw [subset_prod_step]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith only [hm]

/-- Elementary symmetric sums are bounded by their values at equal weights. -/
theorem subset_product_le_choose (M : ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    {X : ℝ} (hX : 0 ≤ X) (hs : ∑ i, w i ≤ Fintype.card α * X) :
    (∑ S : {s : Finset α // s.card = M}, ∏ e ∈ S.val, w e) ≤
      ((Fintype.card α).choose M : ℝ) * X^M := by
  induction M with
  | zero => simp [subset_prod_zero]
  | succ k ih =>
    by_cases h : k + 1 ≤ Fintype.card α
    · have hD : (0 : ℝ) < Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α by omega)
      have hk : k ≤ Fintype.card α := by omega
      have hcoeff : 0 ≤ (Fintype.card α : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hk)
      have hchoose := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (Fintype.card α) k)
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] at hchoose
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+1)
      apply le_of_mul_le_mul_left _ hD
      refine (maclaurin_step k w hw).trans ?_
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hs hcoeff) ih
        (Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun i _ => hw i)
        (mul_nonneg hcoeff (by positivity))).trans_eq ?_
      rw [pow_succ]
      linear_combination -(Fintype.card α:ℝ) * X * X^k * hchoose
    · haveI : IsEmpty {s : Finset α // s.card = k+1} :=
        ⟨fun S => h (S.property ▸ Finset.card_le_univ S.val)⟩
      simp [Nat.choose_eq_zero_of_lt (not_le.mp h)]

/-- Sampling any number of distinct elements without replacement.
The finite mean is zero by convention if the subset type is empty. -/
theorem subset_maclaurin (M : ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    {X : ℝ} (hX : 0 ≤ X) (hs : ∑ i, w i ≤ Fintype.card α * X) :
    finiteMean (fun S : {s : Finset α // s.card = M} => ∏ e ∈ S.val, w e) ≤ X^M := by
  unfold finiteMean
  rw [Fintype.card_finset_len]
  by_cases hc : (Fintype.card α).choose M = 0
  · simp [hc, pow_nonneg hX]
  · have hp : 0 < ((Fintype.card α).choose M : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    rw [one_div, inv_mul_le_iff₀ hp]
    exact subset_product_le_choose M w hw hX hs

/-- The diagonal has maximal angular weight, so omitting it only decreases
the single-edge mean. Distinct sampling then gives the same upper bound
as independent ordered endpoints, with no density-dependent loss. -/
theorem sparse_maclaurin {n M : ℕ} {b : ℝ} (hn : 0 < n) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (j : ℕ) (θ : Fin n → ℝ) :
    finiteMean (fun G : CircleGraphEnsemble n M => shiftedWeight G.val j b θ) ≤
      harmonicWeight j M b θ := by
  have hm := harmonicPower_mem j θ
  have hX := mul_nonneg hb hm.1
  refine subset_maclaurin M (shiftedEdge j b θ) (fun i => (shiftedEdge_mem hb hb' j θ i).1)
    (show 0 ≤ 1 + b * harmonicPower j θ by positivity) ?_
  have hdiag := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm.2 hb)
    (Nat.cast_nonneg (α := ℝ) n)
  linarith only [shiftedEdge_sum hn j b θ, hdiag,
    congrArg (fun t : ℝ => t * (1 + b * harmonicPower j θ)) (circle_edge_card n)]

end TongWorld
end
