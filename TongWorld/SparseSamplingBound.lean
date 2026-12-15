import TongWorld.SparseSampling

/-!
# Uniform comparison for sparse simple graphs

The finite set of possible edges has size D = n(n-1)/2. Its descending
factorial counts ordered samples without replacement. For M ≤ γ n,
the losses from depletion and removal of the diagonal cost constant
multiplicative factors independent of the vertex count.
-/

namespace TongWorld

variable {n M : ℕ} {γ X : ℝ}

theorem sparse_edge_capacity (hγ : 0 ≤ γ) (hM : (M : ℝ) ≤ γ * n)
    (hn : 2 * (1 + 2*γ) ≤ (n : ℝ)) :
    M ≤ Fintype.card (CircleGraphEdge n) := by
  have h : γ * n + γ * n ≤ Fintype.card (CircleGraphEdge n) := by
    linarith only [circle_edge_card n, mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n),
      Nat.cast_nonneg (α := ℝ) n]
  have hcap := hM.trans ((le_add_of_nonneg_right (mul_nonneg hγ (Nat.cast_nonneg n))).trans h)
  exact_mod_cast hcap

theorem sparse_ensemble_card_pos (hγ : 0 ≤ γ) (hM : (M:ℝ) ≤ γ * n)
    (hn : 2 * (1 + 2*γ) ≤ (n:ℝ)) : 0 < Fintype.card (CircleGraphEnsemble n M) := by
  unfold CircleGraphEnsemble
  rw [Fintype.card_finset_len]
  exact Nat.choose_pos (sparse_edge_capacity hγ hM hn)

/-- At most an order-n loss per factor in a quantity of order n squared
costs only a constant factor after taking the M-th power. -/
private theorem sparse_cost_pow {A B c : ℝ} (hn : (0 : ℝ) < n)
    (hM : (M : ℝ) ≤ γ * n) (hc : 0 ≤ c) (ha : 0 ≤ A)
    (hb : (n : ℝ)^2 / 4 ≤ B) (hd : A ≤ B + c * n / 4) :
    A^M ≤ Real.exp (c * γ) * B^M := by
  have hB : 0 ≤ B := le_trans (by positivity) hb
  have hc' : 0 ≤ c / n := by positivity
  have he : (c / n) * ((n : ℝ)^2 / 4) = c * n / 4 := by field_simp; ring
  have hs : A ≤ Real.exp (c / n) * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hB)
    linarith only [mul_le_mul_of_nonneg_left hb hc', he, hd]
  have he' : (M : ℝ) * (c / n) ≤ c * γ := by
    calc
      _ ≤ γ * n * (c / n) := mul_le_mul_of_nonneg_right hM hc'
      _ = _ := by field_simp; ring
  refine (pow_le_pow_left₀ ha hs M).trans ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he') (pow_nonneg hB _)

private theorem sparse_ordered_count (n M : ℕ) :
    (M.factorial : ℝ) * Fintype.card (CircleGraphEnsemble n M) =
      ((Fintype.card (CircleGraphEdge n)).descFactorial M : ℝ) := by
  unfold CircleGraphEnsemble
  rw [Fintype.card_finset_len, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]

private theorem sparse_count_lower (hγ : 0 ≤ γ) (hM : (M : ℝ) ≤ γ * n)
    (hn : 2 * (1 + 2*γ) ≤ (n : ℝ)) :
    ((n:ℝ)^2 / 2)^M ≤ Real.exp (2 * γ * (1 + 2*γ)) *
      ((M.factorial : ℝ) * Fintype.card (CircleGraphEnsemble n M)) := by
  let D := Fintype.card (CircleGraphEdge n)
  have hm : M ≤ D := sparse_edge_capacity hγ hM hn
  have hd : 2 * (D : ℝ) = (n : ℝ)^2 - n := circle_edge_card n
  have hp : (0 : ℝ) < n := by linarith
  have hcard : (((D+1-M : ℕ) : ℝ))^M ≤ (D.descFactorial M : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial D M
  rw [sparse_ordered_count]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le)
  rw [Nat.cast_sub (show M ≤ D + 1 by omega), Nat.cast_add, Nat.cast_one,
    show 2 * γ * (1 + 2*γ) = 2 * (1 + 2*γ) * γ by ring]
  refine sparse_cost_pow hp hM (by positivity) (by positivity) ?_ ?_
  · linarith only [hd, hM, mul_le_mul_of_nonneg_right hn hp.le]
  · linarith only [hd, hM]

/-- Upper comparison with independent pairs, allowing arbitrary
nonnegative edge weights. -/
theorem sparse_sampling_bound (hγ : 0 ≤ γ) (hM : (M:ℝ) ≤ γ * n)
    (hn : 2 * (1 + 2*γ) ≤ (n:ℝ)) (hX : 0 ≤ X) (w : CircleGraphEdge n → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hs : ∑ e, w e ≤ (n:ℝ)^2 / 2 * X) :
    (1 / (Fintype.card (CircleGraphEnsemble n M) : ℝ)) *
      (∑ G : CircleGraphEnsemble n M, ∏ e ∈ G.val, w e) ≤
      Real.exp (2 * γ * (1 + 2*γ)) * X^M := by
  have hcard : 0 < (Fintype.card (CircleGraphEnsemble n M) : ℝ) :=
    Nat.cast_pos.mpr (sparse_ensemble_card_pos hγ hM hn)
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hcard]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr M.factorial_pos : (0 : ℝ) < M.factorial)
  refine (factorial_mul_subset_prod_le M w hw).trans
    ((pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => hw e) hs M).trans ?_)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right (sparse_count_lower hγ hM hn) (pow_nonneg hX M)).trans_eq ?_
  ring

/-- A uniform bound on the remaining weight after deleting fewer than
M elements gives a lower bound on the weighted subset sum. -/
theorem subset_prod_lower {α : Type*} [Fintype α] (M : ℕ) (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) {B : ℝ} (hb : 0 ≤ B)
    (hs : ∀ S : Finset α, S.card < M → B ≤ (∑ i, w i) - ∑ i ∈ S, w i) :
    B^M ≤ (M.factorial : ℝ) * (∑ S : {s : Finset α // s.card = M}, ∏ e ∈ S.val, w e) := by
  induction M with
  | zero => simp [subset_prod_zero]
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm (_ + 1), mul_assoc,
      subset_prod_step, pow_succ']
    refine le_trans (mul_le_mul_of_nonneg_left
      (ih fun S h => hs S (Nat.lt_succ_of_lt h)) hb) ?_
    rw [mul_left_comm B, Finset.mul_sum _ _ B]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (hs S.val (by rw [S.property]; omega))
      (Finset.prod_nonneg fun i _ => hw i)

/-- A matching lower comparison for bounded weights with a total weight
loss of at most n relative to independent ordered pairs. -/
theorem sparse_sampling_lower (hγ : 0 ≤ γ) (hM : (M:ℝ) ≤ γ * n)
    (hn : 4 * (1 + 2*γ) ≤ (n:ℝ)) (hX : 1 ≤ X) (w : CircleGraphEdge n → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hu : ∀ e, w e ≤ 2)
    (hs : (n:ℝ)^2 / 2 * X - n ≤ ∑ e, w e) :
    Real.exp (-4 * γ * (1 + 2*γ)) * X^M ≤
      (1 / (Fintype.card (CircleGraphEnsemble n M) : ℝ)) *
      (∑ G : CircleGraphEnsemble n M, ∏ e ∈ G.val, w e) := by
  have hp : (0 : ℝ) < n := by linarith
  have hcard : 0 < (Fintype.card (CircleGraphEnsemble n M) : ℝ) :=
    Nat.cast_pos.mpr (sparse_ensemble_card_pos hγ hM (by linarith))
  have hXp : 0 < X := by linarith
  let B := (∑ e, w e) - 2 * (M:ℝ)
  have hb : (n : ℝ)^2 / 4 ≤ B := by
    unfold B
    linarith only [hs, hM, mul_le_mul_of_nonneg_right hn hp.le,
      mul_le_mul_of_nonneg_left hX (sq_nonneg (n:ℝ))]
  have hs' : ∀ S : Finset (CircleGraphEdge n), S.card < M →
      B ≤ (∑ i, w i) - ∑ i ∈ S, w i := by
    intro S hS
    unfold B
    have h := Finset.sum_le_sum (s := S) (fun e _ => hu e)
    rw [Finset.sum_const, nsmul_eq_mul] at h
    linarith only [h, show (S.card:ℝ) ≤ M from Nat.cast_le.mpr hS.le]
  have hupper : (M.factorial : ℝ) * Fintype.card (CircleGraphEnsemble n M) ≤
      ((n:ℝ)^2 / 2)^M := by
    rw [sparse_ordered_count]
    have hc := Nat.descFactorial_le_pow (Fintype.card (CircleGraphEdge n)) M
    refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [circle_edge_card n]) M
  have hcoef : ((n:ℝ)^2 / 2 * X)^M ≤ Real.exp (4 * (1 + 2*γ) * γ) * B^M := by
    refine sparse_cost_pow hp hM (by positivity) (by positivity) hb ?_
    unfold B
    linarith only [hs, hM]
  have hbase : 0 ≤ B := le_trans (by positivity) hb
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hcard]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr M.factorial_pos : (0 : ℝ) < M.factorial)
  refine le_trans ?_ (subset_prod_lower M w hw hbase hs')
  rw [show -4 * γ * (1 + 2*γ) = -(4 * (1 + 2*γ) * γ) by ring, Real.exp_neg]
  rw [show (M.factorial : ℝ) * ((Real.exp (4 * (1 + 2*γ) * γ))⁻¹ * X^M *
      Fintype.card (CircleGraphEnsemble n M)) =
      (Real.exp (4 * (1 + 2*γ) * γ))⁻¹ *
        ((M.factorial : ℝ) * Fintype.card (CircleGraphEnsemble n M) * X^M) by ring,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  rw [mul_pow] at hcoef
  exact (mul_le_mul_of_nonneg_right hupper (by positivity : 0 ≤ X^M)).trans hcoef

end TongWorld
