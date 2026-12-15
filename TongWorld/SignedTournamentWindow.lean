import TongWorld.SharpTournamentWindow

/-! # From the original signed repair experiment to the critical window -/

namespace TongWorld.TemporalSelection

open TongWorld.InterventionRepair Filter
open scoped Classical
noncomputable section

private def signPerm (b : Bool) : Equiv.Perm Bool where
  toFun x := Bool.xor x b
  invFun x := Bool.xor x b
  left_inv x := by cases x <;> cases b <;> rfl
  right_inv x := by cases x <;> cases b <;> rfl

private def signEquiv : Bool ≃ Equiv.Perm Bool :=
  Equiv.ofBijective signPerm (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun b c h => ?_, by norm_num [Fintype.card_perm, Nat.factorial]⟩
    have he := congrArg (fun p : Equiv.Perm Bool => p false) h
    simpa [signPerm] using he)

theorem kappa_bool : kappa (Equiv.Perm Bool) Bool = 1 / 2 := by
  have hd : derangements (Equiv.Perm Bool) Bool = {signPerm true} := by
    ext g
    obtain ⟨b, rfl⟩ := signEquiv.surjective g
    change signPerm b ∈ _ ↔ signPerm b ∈ ({signPerm true} : Finset (Equiv.Perm Bool))
    rw [derangements, Finset.mem_filter, Finset.mem_singleton, fixCount,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    cases b
    · have hne : signPerm false ≠ signPerm true := fun h => Bool.false_ne_true (signEquiv.injective h)
      simp [hne, show ∀ x : Bool, (signPerm false) • x = x from fun x => by cases x <;> rfl]
    · simp [signPerm]
  rw [kappa, hd]
  norm_num [Fintype.card_perm, Nat.factorial]

variable {V : Type*} [Fintype V] [DecidableEq V]

def signedTrialEquiv (V : Type*) : Trial V ≃ LocalGroupTrial V (Equiv.Perm Bool) :=
  Equiv.piCongrRight fun _ => Equiv.prodCongr (Equiv.refl V) signEquiv

theorem signed_repair_iff (E : V → V → Prop) (x : Trial V) :
    trialRepair E x = 0 ↔ numFixedPoints E false (signedTrialEquiv V x) ≠ 0 := by
  have he (values state : V → Bool) :
      Satisfies (trialParent E x) (trialBias x) ∅ values state ↔
      IsFixedPointGen (fun v => groupLocalValue E false v (signedTrialEquiv V x v)) state := by
    unfold Satisfies IsFixedPointGen
    refine forall_congr' fun v => ?_
    have hx : signedTrialEquiv V x v = ((x v).1, signPerm (x v).2) := rfl
    simp only [hx, Finset.not_mem_empty, if_false, groupLocalValue, trialParent, trialBias]
    by_cases hv : E (x v).1 v
    · rw [if_pos hv, if_pos hv]; rfl
    · rw [if_neg hv, if_neg hv]
      change (state v = (x v).2) ↔ state v = Bool.xor false (x v).2
      simp
  rw [trialRepair, minimumRepair_eq_zero_iff, numFixedPoints, ← Nat.pos_iff_ne_zero,
    Finset.card_pos, Repairable]
  constructor
  · rintro ⟨values, state, h⟩
    exact ⟨state, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he values state).mp h⟩⟩
  · rintro ⟨state, h⟩
    exact ⟨state, state, (he state state).mpr (Finset.mem_filter.mp h).2⟩

/-- The point mass on zero interventions, including the empty system. -/
def noRepairs (n : ℕ) (b : Fin (n+1)) : ℝ := if b = 0 then 1 else 0

theorem zero_budget_value (n k : ℕ) :
    budgetSuccess n (noRepairs n) k = if k = 0 then 1 else 0 := by
  rw [budgetSuccess, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp [noRepairs]
  · intro b _ hb
    simp [noRepairs, hb]

theorem signed_score_identity (E : V → V → Prop) :
    operationalSuccess E (noRepairs (Fintype.card V)) =
      observerAlphaScore E false (Equiv.Perm Bool) 0 := by
  rw [operationalSuccess, observerAlphaScore, ← (signedTrialEquiv V).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hw : trialMass x = trialGroupMass (signedTrialEquiv V x) := by
    rw [trialGroupMass, ← Fintype.card_congr (signedTrialEquiv V)]
    simp [trialMass, productMass, localTrialMass, Trial, Fintype.card_fun]
    rw [← inv_pow, mul_inv_rev]
  rw [hw, zero_budget_value]
  by_cases h : numFixedPoints E false (signedTrialEquiv V x) = 0
  · simp [h, show trialRepair E x ≠ 0 from fun h' => (signed_repair_iff E x).mp h' h]
  · simp [h, (signed_repair_iff E x).mpr h]

theorem signed_score_as_cycle_moment {n : ℕ} (E : Fin n → Fin n → Prop) :
    operationalSuccess E (noRepairs (Fintype.card (Fin n))) = ambientAlphaScore n (1/2) E := by
  rw [signed_score_identity, ← ambientAlphaScore_eq_observerAlphaScore, kappaEff_zero, kappa_bool]

def signedPosterior (t : ℝ) (P : ∀ n, TournamentWorld n → Prop) (n : ℕ) : ℝ :=
  let N := ⌊2 * (n : ℝ)^3 * (Real.log n + t)⌋₊
  let wgt (w : TournamentWorld n) := operationalSuccess (tournamentEdge w)
    (noRepairs (Fintype.card (Fin n))) ^ N
  (∑ w ∈ Finset.univ.filter (P n), wgt w) / ∑ w, wgt w

theorem signedPosterior_eq (t : ℝ) (P : ∀ n, TournamentWorld n → Prop) :
    signedPosterior t P = eventPosterior (fun _ => 1 / 2) t P := by
  funext n
  have h : (n : ℝ)^3 / (1 / 2) = 2 * (n : ℝ)^3 := by ring
  simp only [signedPosterior, eventPosterior, eventPartition, criticalPartition, tournamentPartition,
    tournamentWeight, groupCriticalEpisodes, h, signed_score_as_cycle_moment]
  exact (div_div_div_cancel_right₀ (by positivity : (n.factorial : ℝ) ≠ 0) _ _).symm

theorem signed_posterior_limits (t : ℝ) :
    Tendsto (signedPosterior t modularEvent) atTop (nhds 1) ∧
    (∀ m : ℕ, Tendsto (signedPosterior t (modularClass m)) atTop
      (nhds (Real.exp (-(Real.exp (-t) / 3)) * (Real.exp (-t) / 3)^m / (m.factorial : ℝ)))) ∧
    Tendsto (signedPosterior t acyclicEvent) atTop (nhds (Real.exp (-(Real.exp (-t) / 3)))) := by
  simp only [signedPosterior_eq]
  exact tournament_posterior_limits (fun _ => 1/2) (by intro; norm_num) (by intro; norm_num) t

end
end TongWorld.TemporalSelection
