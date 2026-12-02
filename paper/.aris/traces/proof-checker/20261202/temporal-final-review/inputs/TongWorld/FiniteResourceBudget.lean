import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! # Success from a sampled intervention budget

A task requiring k overrides succeeds precisely when the available budget is
at least k. Its weight is therefore the tail of an actual finite probability
law. A normalized truncated geometric budget yields the exponential resource
factor as a consequence. The charged resource here is the number of local
equation overrides, not program length, computation, or physical duration.
-/

namespace TongWorld.TemporalSelection
open scoped BigOperators

/-- The probability that a budget in {0,...,n} can pay for k overrides. -/
noncomputable def budgetSuccess (n : ℕ) (q : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  ∑ b : Fin (n + 1), if k ≤ (b : ℕ) then q b else 0

theorem budgetSuccess_nonneg (n : ℕ) (q : Fin (n + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (k : ℕ) : 0 ≤ budgetSuccess n q k := by
  unfold budgetSuccess
  exact Finset.sum_nonneg (fun b _ => by
    split_ifs
    · exact hq b
    · exact le_rfl)

theorem budgetSuccess_le_one (n : ℕ) (q : Fin (n + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1) (k : ℕ) :
    budgetSuccess n q k ≤ 1 := by
  rw [← hsum]
  exact Finset.sum_le_sum (fun b _ => by split_ifs <;> simp_all)

theorem budgetSuccess_zero (n : ℕ) (q : Fin (n + 1) → ℝ)
    (hsum : ∑ b, q b = 1) : budgetSuccess n q 0 = 1 := by
  simpa [budgetSuccess] using hsum

/-- A task needing any intervention fails whenever the sampled budget is zero. -/
theorem budgetSuccess_le_one_sub_zero (n : ℕ) (q : Fin (n + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1)
    (k : ℕ) (hk : 1 ≤ k) : budgetSuccess n q k ≤ 1 - q 0 := by
  have hk0 : ¬ k ≤ 0 := by omega
  have h : (∑ b : Fin (n+1),
      ((if k ≤ (b : ℕ) then q b else 0) + (if b = 0 then q 0 else 0))) ≤
      ∑ b, q b := by
    apply Finset.sum_le_sum
    intro b _
    by_cases hb : b = 0
    · subst b
      simp [hk0]
    · simp only [if_neg hb, add_zero]
      split_ifs <;> simp_all
  simp only [Finset.sum_add_distrib] at h
  have hz : (∑ b : Fin (n+1), if b = 0 then q 0 else 0) = q 0 := by simp
  rw [hz, hsum] at h
  exact (le_sub_iff_add_le).mpr h

/-- Full budget pays for every task with at most n overrides. -/
theorem budgetSuccess_ge_top (n : ℕ) (q : Fin (n + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (k : ℕ) (hk : k ≤ n) :
    q (Fin.last n) ≤ budgetSuccess n q k := by
  have h := Finset.single_le_sum
    (f := fun b : Fin (n+1) => if k ≤ (b : ℕ) then q b else 0)
    (fun b (_ : b ∈ Finset.univ) => by
      dsimp only
      split_ifs
      · exact hq b
      · exact le_rfl)
    (Finset.mem_univ (Fin.last n))
  simpa [budgetSuccess, hk] using h

theorem budgetSuccess_antitone (n : ℕ) (q : Fin (n + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) : Antitone (budgetSuccess n q) := by
  intro j k hjk
  apply Finset.sum_le_sum
  intro b _
  by_cases hkb : k ≤ (b : ℕ)
  · simp [hkb, hjk.trans hkb]
  · simp only [if_neg hkb]
    split_ifs
    · exact hq b
    · exact le_rfl

theorem budgetSuccess_eq_zero_of_lt (n : ℕ) (q : Fin (n + 1) → ℝ)
    (k : ℕ) (hk : n < k) : budgetSuccess n q k = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  have hb : ¬ k ≤ (b : ℕ) := by omega
  simp [hb]

/-- Censor a geometric resource budget at n: the terminal atom contains the
entire remaining tail. No infinite support or normalization limit is used. -/
noncomputable def truncatedGeometricBudget (n : ℕ) (t : ℝ)
    (b : Fin (n + 1)) : ℝ :=
  if (b : ℕ) < n then (1 - t) * t ^ (b : ℕ) else t ^ n

theorem truncatedGeometricBudget_nonneg (n : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (b : Fin (n+1)) :
    0 ≤ truncatedGeometricBudget n t b := by
  unfold truncatedGeometricBudget
  split_ifs
  · exact mul_nonneg (sub_nonneg.mpr ht1) (pow_nonneg ht _)
  · exact pow_nonneg ht _

private theorem finite_geometric_tail (t : ℝ) (n k : ℕ) (hk : k ≤ n) :
    (∑ b : Fin n, if k ≤ (b : ℕ) then (1-t) * t^(b : ℕ) else 0) =
      t^k - t^n := by
  induction n with
  | zero =>
      have hk0 : k = 0 := by omega
      subst k
      simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last]
      by_cases hkn : k ≤ n
      · rw [ih hkn, if_pos hkn, pow_succ]
        ring
      · have hk1 : k = n + 1 := by omega
        subst k
        have hz : ∀ b : Fin n, ¬ n+1 ≤ (b : ℕ) := fun b => by omega
        simp [hz]

/-- The actual survival probability is exactly t^k for every feasible cost,
including zero, maximum cost, n=0, and t=0 or t=1. -/
theorem truncatedGeometricBudget_tail (n : ℕ) (t : ℝ) (k : ℕ) (hk : k ≤ n) :
    budgetSuccess n (truncatedGeometricBudget n t) k = t^k := by
  have hsplit : budgetSuccess n (truncatedGeometricBudget n t) k =
      (∑ b : Fin n, if k ≤ (b : ℕ) then (1-t)*t^(b : ℕ) else 0) + t^n := by
    unfold budgetSuccess
    rw [Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro b _
      simp [truncatedGeometricBudget, b.isLt]
    · simp [truncatedGeometricBudget, hk]
  rw [hsplit, finite_geometric_tail t n k hk]
  ring

theorem truncatedGeometricBudget_sum (n : ℕ) (t : ℝ) :
    ∑ b, truncatedGeometricBudget n t b = 1 := by
  simpa [budgetSuccess] using truncatedGeometricBudget_tail n t 0 (Nat.zero_le n)

theorem truncatedGeometricBudget_top (n : ℕ) (t : ℝ) :
    truncatedGeometricBudget n t (Fin.last n) = t^n := by
  simp [truncatedGeometricBudget]

theorem truncatedGeometricBudget_zero (n : ℕ) (hn : 0 < n) (t : ℝ) :
    truncatedGeometricBudget n t 0 = 1-t := by
  simp [truncatedGeometricBudget, hn]

/-- Exponential intervention weights are probabilities under an actual
normalized budget law, obtained by choosing its geometric parameter. -/
theorem exponential_resource_weight_from_budget (n : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (k : ℕ) (hk : k ≤ n) :
    (∀ b, 0 ≤ truncatedGeometricBudget n (Real.exp (-c)) b) ∧
    (∑ b, truncatedGeometricBudget n (Real.exp (-c)) b) = 1 ∧
    budgetSuccess n (truncatedGeometricBudget n (Real.exp (-c))) k =
      Real.exp (-c * (k : ℝ)) := by
  refine ⟨truncatedGeometricBudget_nonneg n _ (le_of_lt (Real.exp_pos _))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)),
    truncatedGeometricBudget_sum n _, ?_⟩
  rw [truncatedGeometricBudget_tail n _ k hk, ← Real.exp_nat_mul]
  congr 1
  ring

end TongWorld.TemporalSelection
