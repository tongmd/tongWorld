import TongWorld.TemporalSelectionExperiments

/-! # Positive success probability with unrestricted signs

The event fixes every candidate parent to its own vertex and leaves all Boolean
signs free. A tournament has no self edges, so every resulting equation is a
constant. Summing the entire event gives the stronger n⁻ⁿ lower bound.
-/

namespace TongWorld.TemporalSelection
open scoped BigOperators Classical
open TongWorld.InterventionRepair

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def SelfParentEvent (x : Trial V) : Prop := ∀ v, (x v).1 = v

theorem selfParent_event_mass :
    (∑ x : Trial V, if SelfParentEvent x then trialMass x else 0) =
      (1 / (Fintype.card V : ℝ)) ^ Fintype.card V := by
  have hfactor : ∀ x : Trial V,
      (if SelfParentEvent x then trialMass x else 0) =
        ∏ v, if (x v).1 = v then localTrialMass (V := V) else 0 := by
    intro x
    by_cases h : SelfParentEvent x
    · rw [if_pos h]
      unfold trialMass productMass
      apply Finset.prod_congr rfl
      intro v _
      simp [h v]
    · rw [if_neg h]
      symm
      have hnot : ∃ v, (x v).1 ≠ v := by simpa [SelfParentEvent] using h
      obtain ⟨v, hv⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun (v : V) (a : LocalTrial V) =>
    if a.1 = v then localTrialMass (V := V) else 0)]
  have hlocal : ∀ v : V,
      (∑ a : LocalTrial V, if a.1 = v then localTrialMass (V := V) else 0) =
        2 * localTrialMass (V := V) := by
    intro v
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool, ← two_mul]
  simp_rw [hlocal]
  have hmass : 2 * localTrialMass (V := V) = 1 / (Fintype.card V : ℝ) := by
    have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [localTrialMass, LocalTrial, Fintype.card_prod, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  rw [hmass]
  simp

omit [Nonempty V] in
/-- All signs are permitted: the original equations become constant constraints. -/
theorem selfParentEvent_repair_zero (edge : V → V → Prop)
    (hdiag : ∀ v, ¬ edge v v) (x : Trial V) (hx : SelfParentEvent x) :
    trialRepair edge x = 0 := by
  apply (minimumRepair_eq_zero_iff _ _).2
  refine ⟨fun _ => false, trialBias x, ?_⟩
  intro v
  simp [trialParent, hx v, hdiag v]

theorem operationalSuccess_ge_selfParent_mass (edge : V → V → Prop)
    (hdiag : ∀ v, ¬ edge v v) (q : Fin (Fintype.card V + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1) :
    (1 / (Fintype.card V : ℝ)) ^ Fintype.card V ≤ operationalSuccess edge q := by
  have h : (∑ x : Trial V, if SelfParentEvent x then trialMass x else 0) ≤
      ∑ x : Trial V,
        trialMass x * budgetSuccess (Fintype.card V) q (trialRepair edge x) := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : SelfParentEvent x
    · rw [if_pos hx, selfParentEvent_repair_zero edge hdiag x hx,
        budgetSuccess_zero _ q hsum, mul_one]
    · rw [if_neg hx]
      exact mul_nonneg (trialMass_nonneg x) (budgetSuccess_nonneg _ q hq _)
  rw [selfParent_event_mass] at h
  exact h

end TongWorld.TemporalSelection
