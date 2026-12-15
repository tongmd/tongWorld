import TongWorld.StrongComponentTail

/-! # Critical renewal limits with a finite ambient population

Each row of the partition array is required to satisfy the renewal equation
only up to its ambient size. We bound the row by extending an auxiliary
sequence past the endpoint by the pure trimer recurrence.
-/

namespace TongWorld.TemporalSelection

open Filter
open scoped BigOperators
noncomputable section

/-- The fugacity limit holds for arbitrary positive penalties bounded by one.
The error from the logarithm and the floor is uniform even when κ tends to zero. -/
theorem group_fugacity_limit_varying (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hu : ∀ n, κ n ≤ 1) (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * groupCriticalTrimerFugacity (κ n) t n) atTop
      (nhds (Real.exp (-t) / 3)) := by
  let p (n : ℕ) : ℝ := κ n / (n : ℝ) ^ 3
  let episode (n : ℕ) : ℝ := groupCriticalEpisodes (κ n) t n
  let error (n : ℕ) : ℝ := Real.log n + episode n * Real.log (1 - p n)
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hinv := tendsto_inv_atTop_zero.comp hcast
  have hp0 (n) : 0 ≤ p n := div_nonneg (hκ n).le (by positivity)
  have hp1 (n) : p n ≤ ((n : ℝ)⁻¹) ^ 3 := by
    rw [inv_pow, ← one_div]
    exact div_le_div_of_nonneg_right (hu n) (by positivity)
  have hp : Tendsto p atTop (nhds 0) := by
    apply squeeze_zero hp0 hp1
    simpa using hinv.pow 3
  have hnp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (hp0 n))
      ?_ (show Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) atTop (nhds 0) by simpa using hinv.pow 2)
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    refine (mul_le_mul_of_nonneg_left (hp1 n) (Nat.cast_nonneg _)).trans_eq ?_
    field_simp
    ring
  have hbound : Tendsto (fun n : ℕ => p n + 2 * ((n : ℝ) * p n + |t| * p n)) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using hp.add ((hnp.add (hp.const_mul |t|)).const_mul 2)
  have hA : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log (n : ℝ) + t :=
    (tendsto_atTop_add_const_right _ t (Real.tendsto_log_atTop.comp hcast)).eventually_ge_atTop 0
  have herr : Tendsto error atTop (nhds (-t)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hbound
    filter_upwards [hA, eventually_ge_atTop 2] with n hA hn
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos := hκ n
    have hκ₁ := hu n
    let D : ℝ := (n : ℝ) ^ 3 / κ n
    let A : ℝ := Real.log n + t
    have hD : 0 < D := by dsimp [D]; positivity
    have hD2 : 2 ≤ D := by
      dsimp [D]
      rw [le_div_iff₀ hpos]
      have hn3 : (2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by gcongr
      linarith
    have hpn : p n = 1 / D := by simp [p, D, one_div_div]
    have hp0 : 0 ≤ p n := by rw [hpn]; positivity
    have hp2 : p n ≤ 1 / 2 := by rw [hpn]; exact one_div_le_one_div_of_le (by norm_num) hD2
    have hle : episode n ≤ D * A := Nat.floor_le (mul_nonneg hD.le hA)
    have hlt : D * A < episode n + 1 := Nat.lt_floor_add_one _
    have hN0 : 0 ≤ episode n := Nat.cast_nonneg _
    have hNp : episode n * p n ≤ A := by
      rw [hpn, mul_one_div, div_le_iff₀ hD, mul_comm A D]
      exact hle
    have hdelta : |A - episode n * p n| ≤ p n := by
      rw [abs_of_nonneg (sub_nonneg.mpr hNp), hpn, le_div_iff₀ hD, sub_mul,
        mul_assoc, one_div_mul_cancel hD.ne', mul_one]
      linarith
    have hlog : |p n + Real.log (1 - p n)| ≤ 2 * (p n)^2 := by
      have hh := Real.abs_log_sub_add_sum_range_le (x := p n)
        (by rw [abs_of_nonneg hp0]; linarith) 1
      simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_one, Nat.cast_zero,
        div_one, abs_of_nonneg hp0] at hh
      change _ ≤ (p n)^2 / (1 - p n) at hh
      apply hh.trans
      rw [div_le_iff₀ (by linarith : 0 < 1 - p n)]
      nlinarith [mul_nonneg (sq_nonneg (p n)) (show 0 ≤ 1 - 2 * p n by linarith)]
    have hAn : A ≤ (n : ℝ) + |t| := by
      dsimp [A]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by linarith), le_abs_self t]
    rw [Real.norm_eq_abs]
    change |Real.log n + episode n * Real.log (1 - p n) - -t| ≤ _
    rw [show Real.log n + episode n * Real.log (1 - p n) - -t =
      (A - episode n * p n) + episode n * (p n + Real.log (1 - p n)) by dsimp [A]; ring]
    refine (abs_add_le _ _).trans ((add_le_add hdelta
      (show |episode n * (p n + Real.log (1 - p n))| ≤ 2 * (((n : ℝ) + |t|) * p n) from ?_)).trans_eq (by ring))
    rw [abs_mul, abs_of_nonneg hN0]
    calc
      _ ≤ episode n * (2 * (p n)^2) := mul_le_mul_of_nonneg_left hlog hN0
      _ = 2 * ((episode n * p n) * p n) := by ring
      _ ≤ 2 * (((n : ℝ) + |t|) * p n) := by
        gcongr
        exact hNp.trans hAn
  apply ((Real.continuous_exp.continuousAt.tendsto.comp herr).div_const 3).congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp2 : p n ≤ 1 / 2 := by
    have hκ₁ := hu n
    dsimp [p]
    rw [div_le_iff₀ (by positivity)]
    have hn3 : (2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by gcongr
    linarith
  change Real.exp (Real.log n + (groupCriticalEpisodes (κ n) t n : ℝ) * Real.log (1 - p n)) / 3 = _
  rw [Real.exp_add, Real.exp_log (show (0 : ℝ) < n by linarith),
    ← Real.log_pow, Real.exp_log (pow_pos (by linarith) _)]
  unfold groupCriticalTrimerFugacity p
  ring

private theorem split_renewal_sum (f : ℕ → ℝ) (j m : ℕ) :
    (∑ s ∈ Finset.Icc j m, f s) =
      (if j ≤ m then f j else 0) + ∑ s ∈ Finset.Icc (j + 1) m, f s := by
  by_cases hj : j ≤ m
  · rw [← Nat.Icc_insert_succ_left hj, Finset.sum_insert (by simp), if_pos hj]
  · rw [if_neg hj, Finset.Icc_eq_empty_of_lt (by omega : m < j),
      Finset.Icc_eq_empty_of_lt (by omega : m < j + 1)]
    simp

-- This auxiliary extrapolation imposes no condition on a outside [0,n].
private def extendRenewal (a : ℕ → ℝ) (z : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => a 0
  | k + 1 => if k < n then a (k + 1) else
      extendRenewal a z n k + (if 2 ≤ k then z * extendRenewal a z n (k - 2) else 0)
termination_by k => k

private theorem extendRenewal_eq {a : ℕ → ℝ} {z : ℝ} {n k : ℕ} (hk : k ≤ n) :
    extendRenewal a z n k = a k := by
  cases k with
  | zero => rw [extendRenewal]
  | succ k => rw [extendRenewal, if_pos (by omega)]

/-- Row-wise transfer. Values of a beyond n are arbitrary. -/
theorem finite_renewal_excess_bound {n : ℕ} {z : ℝ} {w a : ℕ → ℝ}
    (hz : 0 ≤ z) (hw : ∀ s, 0 ≤ w s) (h0 : a 0 = 1)
    (hrec : ∀ k, 1 ≤ k → k ≤ n → a k = ∑ s ∈ Finset.Icc 1 k, w s * a (k - s))
    (h1 : 1 ≤ n → w 1 = 1) (h2 : 2 ≤ n → w 2 = 0) (h3 : 3 ≤ n → w 3 = z) :
    0 ≤ a n - hardTrimerZ z n ∧
      a n - hardTrimerZ z n ≤ (n : ℝ) * (∑ s ∈ Finset.Icc 4 n, w s) *
        Real.exp ((n : ℝ) * (z + ∑ s ∈ Finset.Icc 4 n, w s)) := by
  let b := extendRenewal a z n
  let r (k : ℕ) := if k ≤ n then ∑ s ∈ Finset.Icc 4 k, w s * b (k - s) else 0
  let S := ∑ s ∈ Finset.Icc 4 n, w s
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => hw _
  have hb0 : b 0 = 1 := (extendRenewal_eq (Nat.zero_le n)).trans h0
  have hstep (k : ℕ) : b (k + 1) =
      b k + (if 2 ≤ k then z * b (k - 2) else 0) + r (k + 1) := by
    by_cases hk : k + 1 ≤ n
    · have heq : b (k + 1) = ∑ s ∈ Finset.Icc 1 (k+1), w s * b (k + 1 - s) := by
        rw [show b (k + 1) = a (k + 1) from extendRenewal_eq hk, hrec _ (by omega) hk]
        exact Finset.sum_congr rfl fun s _ =>
          congrArg (w s * ·) (extendRenewal_eq (by omega : k + 1 - s ≤ n)).symm
      rw [heq, split_renewal_sum _ 1, split_renewal_sum _ 2, split_renewal_sum _ 3]
      have he₂ : (if 2 ≤ k + 1 then w 2 * b (k + 1 - 2) else 0) = 0 := by
        split_ifs
        · rw [h2 (by omega), zero_mul]
        · rfl
      have he₃ : (if 3 ≤ k + 1 then w 3 * b (k + 1 - 3) else 0) =
          (if 2 ≤ k then z * b (k - 2) else 0) := by
        simp only [show 3 ≤ k + 1 ↔ 2 ≤ k by omega, show k + 1 - 3 = k - 2 by omega]
        split_ifs
        · rw [h3 (by omega)]
        · rfl
      dsimp only [r]
      rw [if_pos hk, if_pos (show 1 ≤ k + 1 by omega), h1 (by omega), he₂, he₃]
      simp [add_assoc]
    · dsimp only [r, b]
      rw [extendRenewal, if_neg (by omega : ¬ k < n), if_neg hk, add_zero]
  have hb (k : ℕ) : 0 ≤ b k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => rw [hb0]; norm_num
      | succ k =>
        rw [hstep]
        refine add_nonneg (add_nonneg (ih k (by omega)) ?_) ?_
        · split_ifs
          · exact mul_nonneg hz (ih _ (by omega))
          · exact le_rfl
        · dsimp only [r]
          split_ifs
          · exact Finset.sum_nonneg fun s hs => mul_nonneg (hw s)
              (ih _ (by have := Finset.mem_Icc.mp hs; omega))
          · exact le_rfl
  have hr0 (k : ℕ) : 0 ≤ r k := by
    dsimp only [r]
    split_ifs
    · exact Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (hb _)
    · exact le_rfl
  have hmono : Monotone b := by
    apply monotone_nat_of_le_succ
    intro k
    rw [hstep]
    refine le_trans (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right (hr0 _))
    split_ifs
    · exact mul_nonneg hz (hb _)
    · exact le_rfl
  have hr (k : ℕ) : 0 ≤ r (k + 1) ∧ r (k + 1) ≤ S * b k := by
    refine ⟨hr0 _, ?_⟩
    dsimp only [r]
    split_ifs with hk
    · calc
        _ ≤ ∑ s ∈ Finset.Icc 4 (k + 1), w s * b k :=
          Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
            (hmono (by have := Finset.mem_Icc.mp hs; omega)) (hw s)
        _ ≤ S * b k := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hk)
              fun i _ _ => hw i) (hb k)
    · exact mul_nonneg hS (hb k)
  obtain ⟨hlo, hhi⟩ := (renewal_excess_bound hz hS hb hb0 hr hstep).2 n
  rw [show b n = a n from extendRenewal_eq le_rfl] at hlo hhi
  exact ⟨sub_nonneg.mpr hlo, hhi⟩

/-- Critical limits for a finite ambient triangular array. All component equations
are required only where the component fits. No limiting assumption on κ is needed. -/
theorem critical_renewal_poisson_limits (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hu : ∀ n, κ n ≤ 1) (t : ℝ) (a : ℕ → ℕ → ℝ) (h0 : ∀ n, a n 0 = 1)
    (hrec : ∀ n k, 1 ≤ k → k ≤ n → a n k = ∑ s ∈ Finset.Icc 1 k,
      strongWeight n (groupCriticalEpisodes (κ n) t n) (κ n) s * a n (k - s))
    (h1 : ∀ n, 1 ≤ n → strongWeight n (groupCriticalEpisodes (κ n) t n) (κ n) 1 = 1)
    (h2 : ∀ n, 2 ≤ n → strongWeight n (groupCriticalEpisodes (κ n) t n) (κ n) 2 = 0)
    (h3 : ∀ n, 3 ≤ n → strongWeight n (groupCriticalEpisodes (κ n) t n) (κ n) 3 =
      groupCriticalTrimerFugacity (κ n) t n) :
    Tendsto (fun n => hardTrimerZ (groupCriticalTrimerFugacity (κ n) t n) n / a n n)
      atTop (nhds 1) ∧
    (∀ m : ℕ, Tendsto (fun n => ((n - 2 * m).choose m : ℝ) *
      groupCriticalTrimerFugacity (κ n) t n ^ m / a n n) atTop
      (nhds (Real.exp (-(Real.exp (-t) / 3)) * (Real.exp (-t) / 3) ^ m / (m.factorial : ℝ)))) ∧
    Tendsto (fun n => 1 / a n n) atTop (nhds (Real.exp (-(Real.exp (-t) / 3)))) := by
  have hz (n) : 0 ≤ groupCriticalTrimerFugacity (κ n) t n := by
    unfold groupCriticalTrimerFugacity
    have hp : κ n / (n : ℝ) ^ 3 ≤ 1 := by
      by_cases hn : n = 0
      · simp [hn]
      · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        exact div_le_one_of_le₀ ((hu n).trans (one_le_pow₀ hnR)) (by positivity)
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr hp) _) (by norm_num)
  refine renewal_poisson_limits (a := fun n => a n n) hz
    (group_fugacity_limit_varying κ hκ hu t) (largeWeight_vanishes κ hκ hu t) ?_
  intro n
  unfold largeWeight
  rw [Finset.sum_Ico_add' _ 3 n 1, Nat.Ico_succ_right]
  exact finite_renewal_excess_bound (hz n) (strongWeight_nonnegative (hu n) n _)
    (h0 n) (hrec n) (h1 n) (h2 n) (h3 n)

end

end TongWorld.TemporalSelection
