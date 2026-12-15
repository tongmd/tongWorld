import TongWorld.NoisyTournamentWindow

/-!
# Sharp thresholds and finite action observers

The offsets can diverge along arbitrary sequences. The action is evaluated
on its actual local trials, without assuming a formula for their score.
-/

namespace TongWorld.TemporalSelection

open Filter
open scoped Classical
noncomputable section

theorem acyclic_normalized_mass (κ : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    eventPartition κ t acyclicEvent n = 1 := by
  simp [acyclicEvent_eq, modularClass_partition]

theorem criticalPartition_ge_one (κ : ℕ → ℝ) (hκ : ∀ n, κ n ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ) (n : ℕ) : 1 ≤ criticalPartition κ t n := by
  rw [← acyclic_normalized_mass κ t n]
  unfold eventPartition criticalPartition tournamentPartition
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun w _ _ =>
      pow_nonneg (tournament_score_mem_Ioc (hκ n) w).1.le _) (by positivity)

theorem acyclic_posterior_mono (κ : ℕ → ℝ) (hκ : ∀ n, κ n ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    Monotone fun t => eventPosterior κ t acyclicEvent n := by
  intro t u htu
  simp only [eventPosterior, acyclic_normalized_mass]
  refine one_div_le_one_div_of_le (zero_lt_one.trans_le (criticalPartition_ge_one κ hκ u n)) ?_
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  obtain ⟨hp, hu⟩ := tournament_score_mem_Ioc (hκ n) w
  apply pow_le_pow_of_le_one hp.le hu
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left (add_le_add_left htu _)
    (div_nonneg (by positivity) (hκ n).1))

/-- The sharp threshold concerns the actual posteriors along the diagonal,
not just the two tails of a limiting curve. -/
theorem acyclic_posterior_threshold (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1)
    (u : ℕ → ℝ) :
    (Tendsto u atTop atTop → Tendsto (fun n => eventPosterior κ (u n) acyclicEvent n)
      atTop (nhds 1)) ∧
    (Tendsto u atTop atBot → Tendsto (fun n => eventPosterior κ (u n) acyclicEvent n)
      atTop (nhds 0)) := by
  have hk (n) : κ n ∈ Set.Icc (0 : ℝ) 1 := ⟨(hκ n).le, hu n⟩
  have hlim (t) : Tendsto (eventPosterior κ t acyclicEvent) atTop
      (nhds (Real.exp (-Real.exp (-t) / 3))) := by
    simpa only [neg_div] using (tournament_posterior_limits κ hκ hu t).2.2
  obtain ⟨hplus,hminus⟩ := full_ensemble_critical_threshold_sharp
  constructor
  · intro ht
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨t,ht'⟩ := (hplus.eventually (lt_mem_nhds ha)).exists
      filter_upwards [(hlim t).eventually (lt_mem_nhds ht'), ht.eventually (eventually_ge_atTop t)]
        with n hn hnt
      exact lt_of_lt_of_le hn (acyclic_posterior_mono κ hk n hnt)
    · intro a ha
      apply Eventually.of_forall
      intro n
      rw [eventPosterior, acyclic_normalized_mass]
      have hp := criticalPartition_ge_one κ hk (u n) n
      exact lt_of_le_of_lt (div_le_one_of_le₀ hp (zero_le_one.trans hp)) ha
  · intro ht
    apply tendsto_order.mpr
    constructor
    · intro a ha
      apply Eventually.of_forall
      intro n
      rw [eventPosterior, acyclic_normalized_mass]
      exact lt_of_lt_of_le ha (one_div_nonneg.mpr
        (zero_le_one.trans (criticalPartition_ge_one κ hk (u n) n)))
    · intro a ha
      obtain ⟨t,ht'⟩ := (hminus.eventually (gt_mem_nhds ha)).exists
      filter_upwards [(hlim t).eventually (gt_mem_nhds ht'), ht.eventually (eventually_le_atBot t)]
        with n hn hnt
      exact lt_of_le_of_lt (acyclic_posterior_mono κ hk n hnt) hn

section Observers
variable (Γ : Type*) {Ω : Type*} [Group Γ] [Fintype Γ]
  [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [MulAction Γ Ω]

def actionPosterior (o : Ω) (α : ℕ → ℝ) (t : ℝ) (P : ∀ n, TournamentWorld n → Prop)
    (n : ℕ) : ℝ :=
  let N := groupCriticalEpisodes (kappaEff Γ Ω (α n)) t n
  let wgt (w : TournamentWorld n) := observerAlphaScore (tournamentEdge w) o Γ (α n) ^ N
  (∑ w ∈ Finset.univ.filter (P n), wgt w) / ∑ w, wgt w

theorem actionPosterior_eq (o : Ω) (α : ℕ → ℝ) (t : ℝ) (P : ∀ n, TournamentWorld n → Prop) :
    actionPosterior Γ o α t P = eventPosterior (fun n => kappaEff Γ Ω (α n)) t P := by
  funext n
  simp only [actionPosterior, eventPosterior, eventPartition, criticalPartition, tournamentPartition,
    tournamentWeight, ambientAlphaScore_eq_observerAlphaScore (Γ := Γ) _ o]
  exact (div_div_div_cancel_right₀ (by positivity : (n.factorial : ℝ) ≠ 0) _ _).symm

theorem action_posterior_limits [MulAction.IsPretransitive Γ Ω] (hΩ : 2 ≤ Fintype.card Ω)
    (o : Ω) (α : ℕ → ℝ) (hα : ∀ n, α n < 1) (t : ℝ) :
    Tendsto (actionPosterior Γ o α t modularEvent) atTop (nhds 1) ∧
    (∀ m : ℕ, Tendsto (actionPosterior Γ o α t (modularClass m)) atTop
      (nhds (Real.exp (-(Real.exp (-t) / 3)) * (Real.exp (-t) / 3)^m / (m.factorial : ℝ)))) ∧
    Tendsto (actionPosterior Γ o α t acyclicEvent) atTop
      (nhds (Real.exp (-(Real.exp (-t) / 3)))) := by
  have h n := kappaEff_pos_lt_one_of_lt_one Γ Ω hΩ (hα n)
  simp only [actionPosterior_eq]
  exact tournament_posterior_limits _ (fun n => (h n).1) (fun n => (h n).2.le) t

theorem binary_action_window (o : Fin 2) (t : ℝ) (P : ∀ n, TournamentWorld n → Prop) :
    actionPosterior (Equiv.Perm (Fin 2)) o (fun _ => 0) t P =
      eventPosterior (fun _ => 1 / 2) t P := by
  simp only [actionPosterior_eq, kappaEff_zero, kappa_sym_two]

end Observers
end
end TongWorld.TemporalSelection
