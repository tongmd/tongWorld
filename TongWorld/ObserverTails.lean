import TongWorld.ObserverExtension

/-! # Vanishing tails for growing observer arrays

The sum of the three variance contributions is at most three divided by
the smaller array dimension. An increasing family of tests therefore
retains a vanishing union bound under subexponential growth in that size.
-/

namespace TongWorld.ObserverExtension
open Filter
open scoped Topology

private theorem proxy_scaled_le {r c : ℕ} (hr : 1 ≤ (r:ℝ)) (hc : 1 ≤ (c:ℝ)) :
    varianceProxy r c * min (r:ℝ) (c:ℝ) ≤ 3 := by
  have hr' : (0:ℝ) < r := zero_lt_one.trans_le hr
  have hc' : (0:ℝ) < c := zero_lt_one.trans_le hc
  have hrc : min (r:ℝ) (c:ℝ) ≤ (r:ℝ) * c :=
    (min_le_left _ _).trans (le_mul_of_one_le_right hr'.le hc)
  simp only [varianceProxy, add_mul, div_mul_eq_mul_div, one_mul]
  linarith only [(div_le_one hr').mpr (min_le_left (r:ℝ) c),
    (div_le_one hc').mpr (min_le_right (r:ℝ) c),
    (div_le_one (mul_pos hr' hc')).mpr hrc]

/-- The union bound for M tests vanishes when log M is little-o of the
smaller dimension. The bound does not require independence across tests. -/
theorem many_tail_limit (r c M : ℕ → ℕ)
    (hr : Tendsto r atTop atTop) (hc : Tendsto c atTop atTop) (hM : ∀ n, 0 < M n)
    (hg : Tendsto (fun n => Real.log (M n) / min (r n : ℝ) (c n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (M n:ℝ) * tail (r n) (c n) ε) atTop (𝓝 0) := by
  let d (n : ℕ) := min (r n : ℝ) (c n : ℝ)
  have hd : Tendsto d atTop atTop := by
    have h₁ : Tendsto (fun n => (r n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
    have h₂ : Tendsto (fun n => (c n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hc
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [h₁.eventually_ge_atTop b, h₂.eventually_ge_atTop b] with n hn hn'
    exact le_min hn hn'
  have hε : 0 < ε^2 / 3 := by positivity
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hd.const_mul_atTop hε)
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) ?_ ht
  filter_upwards [hd.eventually_ge_atTop 1, hg.eventually (gt_mem_nhds hε)] with n hn hn'
  have h₁ : 1 ≤ (r n:ℝ) := hn.trans (min_le_left _ _)
  have h₂ : 1 ≤ (c n:ℝ) := hn.trans (min_le_right _ _)
  have hp : 0 < varianceProxy (r n) (c n) := by
    have hr' := zero_lt_one.trans_le h₁
    have hc' := zero_lt_one.trans_le h₂
    unfold varianceProxy
    positivity
  have hlog : Real.log (M n) < ε^2 / 3 * d n :=
    (div_lt_iff₀ (zero_lt_one.trans_le hn)).mp hn'
  have hbound : varianceProxy (r n) (c n) * d n ≤ 3 := proxy_scaled_le h₁ h₂
  have hpow : -2 * ε^2 / varianceProxy (r n) (c n) ≤ -2 * (ε^2 / 3 * d n) := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hbound (sq_nonneg ε)]
  have hm : (0:ℝ) < M n := by exact_mod_cast hM n
  change (M n:ℝ) * Real.exp _ ≤ Real.exp (-(ε^2 / 3 * d n))
  rw [← Real.exp_log hm, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hlog, hpow]

/-- For a single test it suffices for both array dimensions to diverge. -/
theorem single_tail_limit (r c : ℕ → ℕ)
    (hr : Tendsto r atTop atTop) (hc : Tendsto c atTop atTop)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => tail (r n) (c n) ε) atTop (𝓝 0) := by
  simpa using many_tail_limit r c (fun _ => 1) hr hc (fun _ => Nat.one_pos)
    (by simp [tendsto_const_nhds]) he

end TongWorld.ObserverExtension
