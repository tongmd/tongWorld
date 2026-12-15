import TongWorld.TournamentPosterior

/-!
# Transfer of bounded observables from the modular classes

Use lower bounds from finitely many disjoint classes twice, first for the
observable and then for its complement. Their limiting masses add up to
the limit of the full partition function. No uniform bound on moments
of the exceptional tournaments is needed.
-/

namespace TongWorld.TemporalSelection
open Filter Set
open scoped Classical
noncomputable section

private theorem class_sum_le (n M : ℕ) (F : TournamentWorld n → ℝ)
    (hf : ∀ w, 0 ≤ F w) :
    (∑ m ∈ Finset.range M, ∑ w ∈ Finset.univ.filter (modularClass m n), F w) ≤
      ∑ w, F w := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases h : ∃ i ∈ Finset.range M, modularClass i n w
  · obtain ⟨i, hi, hw⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi, if_pos hw]
    intro j _ hj
    exact if_neg (fun h => hj (h.2.1.symm.trans hw.2.1))
  · push_neg at h
    rw [Finset.sum_eq_zero (fun j hj => if_neg (h j hj))]
    exact hf w

private theorem eventual_lower_of_classes (F : ∀ n, TournamentWorld n → ℝ)
    (hf : ∀ n w, 0 ≤ F n w) {b : ℕ → ℝ} {B : ℝ} (hb : HasSum b B)
    (hl : ∀ m, Tendsto (fun n => ∑ w ∈ Finset.univ.filter (modularClass m n), F n w)
      atTop (nhds (b m))) {x : ℝ} (hx : x < B) :
    ∀ᶠ n in atTop, x < ∑ w, F n w := by
  obtain ⟨M, hM⟩ := (hb.tendsto_sum_nat.eventually (lt_mem_nhds hx)).exists
  have ht := tendsto_finset_sum (Finset.range M) (fun m _ => hl m)
  filter_upwards [ht.eventually (lt_mem_nhds hM)] with n hn
  exact lt_of_lt_of_le hn (class_sum_le n M (F n) (hf n))

/-- A complete limiting class decomposition transfers a bounded statistic,
even when the classes omit some positive mass at every finite size. -/
theorem marked_class_transfer (W H : ∀ n, TournamentWorld n → ℝ)
    (hW : ∀ n w, 0 ≤ W n w) (hH : ∀ n w, H n w ∈ Icc (0:ℝ) 1)
    {a b : ℕ → ℝ} {A B : ℝ}
    (ha : HasSum a A) (hb : HasSum b B)
    (ht : Tendsto (fun n => ∑ w, W n w) atTop (nhds A))
    (hc : ∀ m, Tendsto (fun n => ∑ w ∈ Finset.univ.filter (modularClass m n), W n w)
      atTop (nhds (a m)))
    (hm : ∀ m, Tendsto (fun n => ∑ w ∈ Finset.univ.filter (modularClass m n), W n w * H n w)
      atTop (nhds (b m))) :
    Tendsto (fun n => ∑ w, W n w * H n w) atTop (nhds B) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    exact eventual_lower_of_classes _ (fun n w => mul_nonneg (hW n w) (hH n w).1) hb hm hx
  · intro y hy
    let U (n) (w : TournamentWorld n) := W n w - W n w * H n w
    have hu (n w) : 0 ≤ U n w :=
      sub_nonneg.mpr (mul_le_of_le_one_right (hW n w) (hH n w).2)
    have he (m) : Tendsto (fun n =>
        ∑ w ∈ Finset.univ.filter (modularClass m n), U n w)
        atTop (nhds ((a - b) m)) := by
      simp only [U, Finset.sum_sub_distrib, Pi.sub_apply]
      exact (hc m).sub (hm m)
    have hl := eventual_lower_of_classes U hu (ha.sub hb) he
      (show A - (B+y)/2 < A - B by linarith)
    have hh := ht.eventually (gt_mem_nhds (show A < A + (y-B)/2 by linarith))
    filter_upwards [hl, hh] with n hn hn'
    simp only [U, Finset.sum_sub_distrib] at hn
    change (∑ w, W n w) < _ at hn'
    linarith

/-- The exponential generating series of the unnormalised marked masses. -/
theorem marked_exp_series (μ a : ℝ) :
    HasSum (fun m : ℕ => μ^m / (m.factorial : ℝ) * a^m) (Real.exp (μ*a)) := by
  have h : HasSum (fun m : ℕ => (μ*a)^m / (m.factorial : ℝ)) (Real.exp (μ*a)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial _).hasSum
  refine h.congr_fun fun m => ?_
  rw [mul_pow, div_mul_eq_mul_div]

end
end TongWorld.TemporalSelection
