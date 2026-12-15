import TongWorld.DistinctGrid

/-! # Grid averages for disjoint left-open, right-closed intervals

The prefix ending at x contains exactly floor(xD) right endpoints.
Subtracting prefix counts accommodates shared interval boundaries.
-/

namespace TongWorld.TemporalSelection

open Filter Finset
open scoped Topology BigOperators
noncomputable section

private theorem gridPrefix_limit (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun D : ℕ => (∑ i ∈ range D, if ((i : ℝ) + 1) / D ≤ x then (1 : ℝ) else 0)
      / (D : ℝ)) atTop (𝓝 x) := by
  refine ((tendsto_nat_floor_mul_div_atTop hx.1).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hb : ⌊x * (D : ℝ)⌋₊ ≤ D := by
    simpa using Nat.floor_mono (mul_le_mul_of_nonneg_right hx.2 hd.le)
  have hfilter : (range D).filter (fun i : ℕ => ((i : ℝ) + 1) / D ≤ x) =
      range ⌊x * (D : ℝ)⌋₊ := by
    ext i
    rw [mem_filter, mem_range, mem_range, div_le_iff₀ hd, ← Nat.cast_succ,
      ← Nat.le_floor_iff (mul_nonneg hx.1 hd.le), Nat.succ_le_iff]
    exact ⟨And.right, fun h => ⟨h.trans_le hb, h⟩⟩
  rw [← sum_filter, hfilter]
  simp

private theorem gridIoc_limit (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) :
    Tendsto (fun D : ℕ => (∑ i ∈ range D,
      if ((i : ℝ) + 1) / D ∈ Set.Ioc l r then (1 : ℝ) else 0) / (D : ℝ))
      atTop (𝓝 (r - l)) := by
  refine ((gridPrefix_limit r ⟨hl.trans hlr, hr⟩).sub
    (gridPrefix_limit l ⟨hl, hlr.trans hr⟩)).congr' ?_
  filter_upwards with D
  rw [← sub_div, ← sum_sub_distrib]
  refine congrArg (· / (D : ℝ)) (sum_congr rfl ?_)
  intro i _
  by_cases h : ((i : ℝ) + 1) / D ≤ l
  · simp [h, h.trans hlr, Set.mem_Ioc, not_lt.mpr h]
  · simp [h, Set.mem_Ioc, lt_of_not_ge h]

variable {ι : Type*} [Fintype ι]

/-- Each interval contributes its own mark at the sites it contains. -/
def intervalMark (l r z : ι → ℝ) (x : ℝ) : ℝ :=
  ∏ j, if x ∈ Set.Ioc (l j) (r j) then z j else 1

theorem intervalMark_mem (l r z : ι → ℝ) (hz : ∀ j, z j ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    intervalMark l r z x ∈ Set.Icc (0 : ℝ) 1 := by
  have h (j : ι) : (if x ∈ Set.Ioc (l j) (r j) then z j else 1) ∈ Set.Icc (0 : ℝ) 1 := by
    split
    · exact hz j
    · exact ⟨zero_le_one, le_rfl⟩
  exact ⟨prod_nonneg (fun j _ => (h j).1),
    prod_le_one (fun j _ => (h j).1) (fun j _ => (h j).2)⟩

private theorem intervalMark_eq_sum (l r z : ι → ℝ)
    (hd : Pairwise (fun j k => Disjoint (Set.Ioc (l j) (r j)) (Set.Ioc (l k) (r k))))
    (x : ℝ) :
    intervalMark l r z x =
      1 + ∑ j, (z j - 1) * (if x ∈ Set.Ioc (l j) (r j) then (1 : ℝ) else 0) := by
  classical
  by_cases hx : ∃ j, x ∈ Set.Ioc (l j) (r j)
  · obtain ⟨j, hj⟩ := hx
    have hn (k : ι) (hne : k ≠ j) := Set.disjoint_left.mp (hd hne.symm) hj
    rw [intervalMark, prod_eq_single_of_mem j (mem_univ _) (fun k _ h => if_neg (hn k h)),
      sum_eq_single_of_mem j (mem_univ _) (fun k _ h => by simp [hn k h])]
    simp [hj]
  · push_neg at hx
    simp [intervalMark, hx]

/-- The mean of a finite family of disjoint interval marks on a uniform grid. -/
theorem intervalGrid_limit (l r z : ι → ℝ) (hl : ∀ j, 0 ≤ l j) (hr : ∀ j, r j ≤ 1)
    (hlr : ∀ j, l j ≤ r j)
    (hd : Pairwise (fun j k => Disjoint (Set.Ioc (l j) (r j)) (Set.Ioc (l k) (r k))))
    (_hz : ∀ j, z j ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun D : ℕ => (∑ i ∈ range D, intervalMark l r z (((i : ℝ) + 1) / D)) / (D : ℝ))
      atTop (𝓝 (1 + ∑ j, (z j - 1) * (r j - l j))) := by
  have hs := tendsto_finset_sum univ (fun j _ =>
    (gridIoc_limit (l j) (r j) (hl j) (hr j) (hlr j)).const_mul (z j - 1))
  refine ((tendsto_const_nhds (x := (1 : ℝ))).add hs).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  have hd' : (D : ℝ) ≠ 0 := by positivity
  simp_rw [intervalMark_eq_sum l r z hd]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, add_div, div_self hd',
    sum_comm (s := range D), sum_div]
  refine congrArg ((1 : ℝ) + ·) (sum_congr rfl ?_)
  intro j _
  rw [← mul_sum, mul_div_assoc]

/-- The product over a uniform fixed-size subset of distinct right endpoints
converges in mean to the corresponding power of the interval average. -/
theorem interval_distinctGrid_limit (m : ℕ) (l r z : ι → ℝ)
    (hl : ∀ j, 0 ≤ l j) (hr : ∀ j, r j ≤ 1) (hlr : ∀ j, l j ≤ r j)
    (hd : Pairwise (fun j k => Disjoint (Set.Ioc (l j) (r j)) (Set.Ioc (l k) (r k))))
    (hz : ∀ j, z j ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun D : ℕ => (∑ S ∈ (range D).powersetCard m,
      ∏ i ∈ S, intervalMark l r z (((i : ℝ) + 1) / D)) / (D.choose m : ℝ))
      atTop (𝓝 ((1 + ∑ j, (z j - 1) * (r j - l j)) ^ m)) :=
  distinctGrid_limit m (fun D i => intervalMark l r z (((i : ℝ) + 1) / D))
    (fun _ _ _ => intervalMark_mem l r z hz _) (intervalGrid_limit l r z hl hr hlr hd hz)

end

end TongWorld.TemporalSelection
