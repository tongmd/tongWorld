import TongWorld.TemporalSelectionExperiments

/-! # A budget drawn only once

This control keeps independent tasks but shares a single zero/full budget
choice across all repetitions. Its actual likelihood has a positive floor,
so the concentration conclusion for freshly sampled budgets need not hold.
-/

namespace TongWorld.TemporalSelection
open scoped BigOperators
open Filter TongWorld.InterventionRepair

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

noncomputable def zeroBudgetSuccess (edge : V → V → Prop) : ℝ :=
  successMass trialMass (fun x : Trial V => jointSuccess edge (x, 0))

theorem zeroBudgetSuccess_eq_operational (edge : V → V → Prop) :
    zeroBudgetSuccess edge = operationalSuccess edge
      (fun b : Fin (Fintype.card V+1) => if b = 0 then 1 else 0) := by
  classical
  rw [operationalSuccess_actual_probability]
  unfold zeroBudgetSuccess successMass
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (0 : Fin (Fintype.card V+1))]
  · simp [successfulJointMass, jointSuccess]
  · intro b _ hb
    simp [successfulJointMass, hb]
  · simp

theorem zeroBudgetSuccess_nonneg (edge : V → V → Prop) :
    0 ≤ zeroBudgetSuccess edge := by
  rw [zeroBudgetSuccess_eq_operational]
  exact operationalSuccess_nonneg edge _ (fun b => by split_ifs <;> norm_num)

theorem zeroBudgetSuccess_ordered (edge : V → V → Prop)
    (hT : IsTournament edge) (htri : ¬ HasDirectedTriangle edge) :
    zeroBudgetSuccess edge = 1 := by
  rw [zeroBudgetSuccess_eq_operational]
  exact operationalSuccess_ordered edge hT htri _ (by simp)

theorem zeroBudgetSuccess_lt_one (edge : V → V → Prop)
    (hT : IsTournament edge) (htri : HasDirectedTriangle edge) :
    zeroBudgetSuccess edge < 1 := by
  rw [zeroBudgetSuccess_eq_operational]
  have h := operationalSuccess_cyclic_bound edge hT htri
    (fun b : Fin (Fintype.card V+1) => if b = 0 then (1 : ℝ) else 0)
    (fun b => by dsimp only; split_ifs <;> norm_num) (by simp)
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hd : 0 < (1 : ℝ) / (8 * (Fintype.card V : ℝ)^3) := by positivity
  simp only [ite_true] at h
  linarith

def sharedBudgetValue (full : Bool) : Fin (Fintype.card V+1) :=
  if full then Fin.last (Fintype.card V) else 0

def sharedBudgetChoiceMass (r : ℝ) (full : Bool) : ℝ := if full then 1-r else r

noncomputable def sharedExperimentMass (r : ℝ) (N : ℕ)
    (x : Bool × (Fin N → Trial V)) : ℝ :=
  sharedBudgetChoiceMass r x.1 * ∏ i, trialMass (x.2 i)

def sharedExperimentSuccess (edge : V → V → Prop) (N : ℕ)
    (x : Bool × (Fin N → Trial V)) : Prop :=
  ∀ i, jointSuccess edge (x.2 i, sharedBudgetValue x.1)

noncomputable instance sharedExperimentSuccessDecidable (edge : V → V → Prop)
    (N : ℕ) (x : Bool × (Fin N → Trial V)) :
    Decidable (sharedExperimentSuccess edge N x) := Classical.propDecidable _

private theorem independent_trial_mass_sum (N : ℕ) :
    (∑ x : Fin N → Trial V, ∏ i, trialMass (x i)) = 1 :=
  productMass_sum (fun _ => trialMass) (fun _ => trialMass_sum)

theorem sharedExperimentMass_nonneg (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (N : ℕ) (x : Bool × (Fin N → Trial V)) :
    0 ≤ sharedExperimentMass r N x := by
  apply mul_nonneg
  · unfold sharedBudgetChoiceMass
    split_ifs
    · exact sub_nonneg.mpr hr1
    · exact hr0
  · exact Finset.prod_nonneg (fun i _ => trialMass_nonneg _)

theorem sharedExperimentMass_sum (r : ℝ) (N : ℕ) :
    ∑ x : Bool × (Fin N → Trial V), sharedExperimentMass r N x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [sharedExperimentMass, ← Finset.mul_sum, independent_trial_mass_sum, mul_one]
  simp [sharedBudgetChoiceMass, Fintype.sum_bool]

private theorem fullBudget_trial_success (edge : V → V → Prop) (x : Trial V) :
    jointSuccess edge (x, Fin.last (Fintype.card V)) :=
  withinBudget_of_card_le _ _ _ (by simp)

private theorem shared_mode_likelihood (edge : V → V → Prop) (N : ℕ) (full : Bool) :
    (∑ x : Fin N → Trial V,
      if (∀ i, jointSuccess edge (x i, sharedBudgetValue full)) then
        (∏ i, trialMass (x i)) else 0) =
      if full then 1 else zeroBudgetSuccess edge ^ N := by
  cases full
  · simpa only [sharedBudgetValue, Bool.false_eq_true, if_false, zeroBudgetSuccess]
      using independent_all_success trialMass
        (fun x : Trial V => jointSuccess edge (x, 0)) N
  · simp only [sharedBudgetValue, if_true, fullBudget_trial_success]
    simpa using independent_trial_mass_sum (V := V) N

noncomputable def sharedBudgetLikelihood (r a : ℝ) (N : ℕ) : ℝ := (1-r) + r*a^N

/-- The budget mixture is outside the power: the one budget draw is shared by
every task. Both the mixture and task samples are summed explicitly. -/
theorem shared_budget_actual_likelihood (edge : V → V → Prop) (r : ℝ) (N : ℕ) :
    successMass (sharedExperimentMass (V := V) r N) (sharedExperimentSuccess edge N) =
      sharedBudgetLikelihood r (zeroBudgetSuccess edge) N := by
  classical
  rw [successMass, Fintype.sum_prod_type]
  have hmode (full : Bool) :
      (∑ x : Fin N → Trial V, if sharedExperimentSuccess edge N (full, x) then
        sharedExperimentMass r N (full, x) else 0) =
      sharedBudgetChoiceMass r full * (if full then 1 else zeroBudgetSuccess edge ^ N) := by
    rw [← shared_mode_likelihood edge N full, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [sharedExperimentSuccess, sharedExperimentMass]
    split_ifs <;> simp
  simp_rw [hmode]
  simp [sharedBudgetChoiceMass, sharedBudgetLikelihood, Fintype.sum_bool]

theorem sharedBudgetLikelihood_ordered (r : ℝ) (N : ℕ) :
    sharedBudgetLikelihood r 1 N = 1 := by simp [sharedBudgetLikelihood]

theorem sharedBudgetLikelihood_tendsto (r a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (sharedBudgetLikelihood r a) atTop (nhds (1-r)) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).const_mul r
  simpa [sharedBudgetLikelihood] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => 1-r) atTop (nhds (1-r))).add h

/-- Cyclic worlds keep a nonzero limiting likelihood whenever the shared
budget has a positive chance of being the maximum budget. -/
theorem shared_budget_cyclic_limit (edge : V → V → Prop)
    (hT : IsTournament edge) (htri : HasDirectedTriangle edge) (r : ℝ) :
    Tendsto (fun N => successMass (sharedExperimentMass (V := V) r N)
      (sharedExperimentSuccess edge N)) atTop (nhds (1-r)) := by
  simp_rw [shared_budget_actual_likelihood]
  exact sharedBudgetLikelihood_tendsto r _ (zeroBudgetSuccess_nonneg edge)
    (zeroBudgetSuccess_lt_one edge hT htri)

/-- The full finite world mixture for a budget sampled only once. -/
noncomputable def sharedBudgetPosterior {W : Type*} [Fintype W]
    (μ a : W → ℝ) (good : W → Prop) [DecidablePred good] (r : ℝ) (N : ℕ) : ℝ :=
  priorMass (fun w => μ w * sharedBudgetLikelihood r (a w) N) good /
    ∑ w, μ w * sharedBudgetLikelihood r (a w) N

private theorem priorMass_add_compl {W : Type*} [Fintype W]
    (μ : W → ℝ) (good : W → Prop) [DecidablePred good] :
    priorMass μ good + priorMass μ (fun w => ¬ good w) = ∑ w, μ w := by
  classical
  unfold priorMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : good w <;> simp [hw]

/-- With a normalized world prior, the limiting posterior retains positive
cyclic-world mass when 0<r<1. The result sums every world rather than replacing
the bad class by a representative success rate. -/
theorem sharedBudgetPosterior_tendsto {W : Type*} [Fintype W]
    (μ a : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) (hμ1 : ∑ w, μ w = 1)
    (hg : 0 < priorMass μ good) (ha0 : ∀ w, 0 ≤ a w)
    (hgood : ∀ w, good w → a w = 1) (hbad : ∀ w, ¬ good w → a w < 1)
    (r : ℝ) (hr1 : r ≤ 1) :
    Tendsto (sharedBudgetPosterior μ a good r) atTop
      (nhds (priorMass μ good /
        (priorMass μ good + (1-priorMass μ good)*(1-r)))) := by
  classical
  let g := priorMass μ good
  let b := priorMass μ (fun w => ¬ good w)
  have hb : b = 1-g := by
    have h := priorMass_add_compl μ good
    rw [hμ1] at h
    dsimp [b, g]
    linarith
  have hb0 : 0 ≤ b := priorMass_nonneg μ _ hμ
  have hden : 0 < g + b*(1-r) :=
    add_pos_of_pos_of_nonneg hg (mul_nonneg hb0 (sub_nonneg.mpr hr1))
  have hnum (N : ℕ) :
      priorMass (fun w => μ w * sharedBudgetLikelihood r (a w) N) good = g := by
    unfold priorMass
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : good w
    · simp [hw, hgood w hw, sharedBudgetLikelihood_ordered]
    · simp [hw]
  have hpoint (w : W) : Tendsto
      (fun N => μ w * sharedBudgetLikelihood r (a w) N) atTop
      (nhds (if good w then μ w else μ w*(1-r))) := by
    by_cases hw : good w
    · simp only [hgood w hw, sharedBudgetLikelihood_ordered, mul_one, if_pos hw]
      exact tendsto_const_nhds
    · rw [if_neg hw]
      exact (sharedBudgetLikelihood_tendsto r _ (ha0 w) (hbad w hw)).const_mul (μ w)
  have hsum := tendsto_finset_sum Finset.univ (fun w _ => hpoint w)
  have hlimit : (∑ w, if good w then μ w else μ w*(1-r)) = g + b*(1-r) := by
    dsimp [g, b]
    unfold priorMass
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : good w <;> simp [hw]
  rw [hlimit] at hsum
  have hquot := (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => g) atTop (nhds g)).div hsum (ne_of_gt hden)
  unfold sharedBudgetPosterior
  simp_rw [hnum]
  simpa only [Pi.div_apply, hb, g] using hquot

/-- The explicit limit is strictly below one when both world classes and the
permanently ample-budget observer class have positive mass. -/
theorem sharedBudgetPosterior_limit_lt_one (g r : ℝ)
    (hg0 : 0 < g) (hg1 : g < 1) (hr1 : r < 1) :
    g / (g + (1-g)*(1-r)) < 1 := by
  have hb : 0 < (1-g)*(1-r) :=
    mul_pos (sub_pos.mpr hg1) (sub_pos.mpr hr1)
  exact (div_lt_one (add_pos hg0 hb)).mpr (lt_add_of_pos_right g hb)

end TongWorld.TemporalSelection
