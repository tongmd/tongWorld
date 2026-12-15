import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Choose

/-! # Distinct real roots for a perturbed cyclic shift -/

namespace TongWorld.ArithmeticCuts

/-- At the two integer endpoints only the distinguished factor changes
sign. Both endpoint values are nonzero multiples of the radius. -/
private theorem shift_root_near {n : ℕ} (d : Fin n → ℤ) (z r : ℤ) (hr : |z| < r)
    (hs : ∀ i j, i < j → d i + r < d j - r) (j : Fin n) :
    ∃ x ∈ Set.Icc ((d j - r : ℤ) : ℝ) ((d j + r : ℤ) : ℝ),
      ∏ i : Fin n, (x - (d i : ℝ)) = (z : ℝ) := by
  let a := d j - r
  let b := d j + r
  have hr0 := (abs_nonneg z).trans_lt hr
  let P (x : ℤ) := ∏ i, (x - d i)
  have hsign : P a * P b < 0 := by
    unfold P
    rw [← Finset.prod_mul_distrib,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    apply mul_neg_of_neg_of_pos
    · exact mul_neg_of_neg_of_pos (by unfold a; omega) (by unfold b; omega)
    apply Finset.prod_pos
    intro i hi
    have h := (Finset.mem_erase.mp hi).1
    unfold a b
    rcases lt_or_gt_of_ne h with h | h
    · have := hs i j h
      exact mul_pos (by omega) (by omega)
    · have := hs j i h
      exact mul_pos_of_neg_of_neg (by omega) (by omega)
  have hlarge (x : ℤ) (h : r ∣ x - d j) (hne : P x ≠ 0) : |z| < |P x| := by
    refine hr.trans_le (Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr ?_))
    exact h.trans (Finset.dvd_prod_of_mem (fun i => x - d i) (Finset.mem_univ j))
  have h₁ := hlarge a (by simp [a]) (left_ne_zero_of_mul hsign.ne)
  have h₂ := hlarge b (by simp [b]) (right_ne_zero_of_mul hsign.ne)
  have hz := le_abs_self z
  have hz' := neg_le_abs z
  let f (x : ℝ) := ∏ i, (x - (d i : ℝ))
  have hf : Continuous f :=
    continuous_finset_prod _ (fun i _ => continuous_id.sub continuous_const)
  have hcast (y : ℤ) : f y = (P y : ℝ) := by simp [f,P]
  have hab : (a : ℝ) ≤ b := Int.cast_le.mpr (by unfold a b; omega)
  change (z : ℝ) ∈ f '' Set.Icc (a : ℝ) (b : ℝ)
  rcases mul_neg_iff.mp hsign with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · apply intermediate_value_Icc' hab hf.continuousOn
    rw [Set.mem_Icc,hcast,hcast]
    rw [abs_of_pos ha] at h₁
    rw [abs_of_neg hb] at h₂
    exact ⟨Int.cast_le.mpr (by omega),Int.cast_le.mpr (by omega)⟩
  · apply intermediate_value_Icc hab hf.continuousOn
    rw [Set.mem_Icc,hcast,hcast]
    rw [abs_of_neg ha] at h₁
    rw [abs_of_pos hb] at h₂
    exact ⟨Int.cast_le.mpr (by omega),Int.cast_le.mpr (by omega)⟩

/-- Place a separate real root in the interval of radius |z|+1 around
each diagonal entry. The diagonal vanishes modulo m. -/
theorem shift_roots {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (z : ℤ) :
    ∃ (d : Fin n → ℤ) (x : Fin n → ℝ), (∀ i, (m:ℤ) ∣ d i) ∧
      Function.Injective x ∧ ∀ j, ∏ i : Fin n, (x j - (d i:ℝ)) = (z:ℝ) := by
  let r := |z| + 1
  have hr : |z| < r := lt_add_one _
  have hr0 := (abs_nonneg z).trans_lt hr
  let step := (m:ℤ) * (2*r+n)
  have hstep : 2*r < step := by
    exact lt_of_lt_of_le (by omega : 2*r < 2*r+n)
      (le_mul_of_one_le_left (by omega) (by omega : 1 ≤ (m:ℤ)))
  let d (i : Fin n) := step * i.val
  have hs (i j : Fin n) (h : i < j) : d i + r < d j - r := by
    have hi : (i.val:ℤ) + 1 ≤ j.val := by omega
    have hb := mul_le_mul_of_nonneg_left hi (by omega : 0 ≤ step)
    rw [mul_add,mul_one] at hb
    unfold d
    omega
  choose x hx he using shift_root_near d z r hr hs
  have hmono : StrictMono x := by
    intro i j hij
    exact lt_of_le_of_lt (hx i).2 (lt_of_lt_of_le (Int.cast_lt.mpr (hs i j hij)) (hx j).1)
  exact ⟨d,x,fun i => dvd_mul_of_dvd_left (dvd_mul_right _ _) _,hmono.injective,he⟩

end TongWorld.ArithmeticCuts
