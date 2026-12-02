import TongWorld.TemporalSelectionModel
import TongWorld.TemporalPosterior
import TongWorld.TournamentPairEncoding

/-! # From intervention feasibility to concentration of a common order

This file instantiates the complete probability argument on the actual finite
world ensemble. The prior weights are all one, which normalizes to the uniform
prior. The success separation is derived from the Boolean task equations and
budget distribution, never supplied as a premise of the main theorem.
-/
namespace TongWorld.TemporalSelection
open scoped BigOperators
open Filter

noncomputable def orderedPredicate {n : ℕ} (w : TournamentWorld n) : Prop :=
  ¬ HasDirectedTriangle (tournamentEdge w)

noncomputable instance {n : ℕ} : DecidablePred (@orderedPredicate n) :=
  Classical.decPred _

/-- Uniform counting weights have the same posterior as their normalized prior. -/
theorem ordered_count_mass (n : ℕ) :
    priorMass (fun _ : TournamentWorld n => (1 : ℝ)) orderedPredicate =
      (n.factorial : ℝ) := by
  classical
  have hc : Fintype.card {w : TournamentWorld n // orderedPredicate w} =
      n.factorial := by
    calc
      _ = Fintype.card (OrderedWorld n) := @Fintype.card_congr {w : TournamentWorld n // orderedPredicate w}
        (OrderedWorld n) _ _ (Equiv.refl _)
      _ = n.factorial := card_orderedWorld n
  unfold priorMass
  rw [← hc, Fintype.card_subtype]
  simp

theorem unordered_count_mass (n : ℕ) :
    priorMass (fun _ : TournamentWorld n => (1 : ℝ))
      (fun w => ¬ orderedPredicate w) =
      (2 : ℝ) ^ (n.choose 2) - (n.factorial : ℝ) := by
  classical
  have h : priorMass (fun _ : TournamentWorld n => (1 : ℝ)) orderedPredicate +
      priorMass (fun _ : TournamentWorld n => (1 : ℝ))
        (fun w => ¬ orderedPredicate w) = (Fintype.card (TournamentWorld n) : ℝ) := by
    unfold priorMass
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _w : TournamentWorld n, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : orderedPredicate w <;> simp [hw]
      _ = _ := by simp
  rw [ordered_count_mass, card_tournamentWorld] at h
  push_cast at h
  linarith

variable {n : ℕ} [NeZero n]

/-- Fresh task/budget success probability in a particular world. -/
theorem cast_budget_sum (q : Fin (n + 1) → ℝ) :
    (∑ b : Fin (Fintype.card (Fin n) + 1), q (Fin.cast (by simp) b)) = ∑ b, q b := by
  exact Equiv.sum_comp (finCongr (by simp)) q

noncomputable def tournamentSuccess (q : Fin (n + 1) → ℝ)
    (w : TournamentWorld n) : ℝ :=
  operationalSuccess (tournamentEdge w) (fun b => q (Fin.cast (by simp) b))

theorem tournamentSuccess_nonneg (q : Fin (n + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (w : TournamentWorld n) :
    0 ≤ tournamentSuccess q w :=
  operationalSuccess_nonneg _ _ (fun b => hq _)

theorem tournamentSuccess_ordered (q : Fin (n + 1) → ℝ)
    (hsum : ∑ b, q b = 1) (w : TournamentWorld n) (hw : orderedPredicate w) :
    tournamentSuccess q w = 1 := by
  apply operationalSuccess_ordered _ w.property hw
  rw [cast_budget_sum]
  exact hsum

theorem tournamentSuccess_cyclic_bound (q : Fin (n + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1)
    (w : TournamentWorld n) (hw : ¬ orderedPredicate w) :
    tournamentSuccess q w ≤ 1 - q 0 / (8 * (n : ℝ) ^ 3) := by
  have htri : HasDirectedTriangle (tournamentEdge w) := Classical.not_not.mp hw
  have h := operationalSuccess_cyclic_bound (tournamentEdge w) w.property htri
    (fun b => q (Fin.cast (by simp) b)) (fun b => hq _) (by rw [cast_budget_sum]; exact hsum)
  simpa only [Fintype.card_fin, Fin.cast_zero] using h

theorem temporal_rate_mem_Ico (q : Fin (n + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1) (hq0 : 0 < q 0) :
    0 ≤ 1 - q 0 / (8 * (n : ℝ) ^ 3) ∧
      1 - q 0 / (8 * (n : ℝ) ^ 3) < 1 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hd : (0 : ℝ) < 8 * (n : ℝ) ^ 3 := by positivity
  have hd1 : (1 : ℝ) ≤ 8 * (n : ℝ) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hq1 : q 0 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun b _ => hq b) (Finset.mem_univ _)
  constructor
  · exact sub_nonneg.mpr ((div_le_one hd).2 (hq1.trans hd1))
  · exact sub_lt_self 1 (div_pos hq0 hd)

/-- Main finite selection bound: exact world counts and an operationally derived
resource gap, without an assumed common order or score advantage. -/
theorem uniform_temporal_selection_bound (q : Fin (n + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1) (N : ℕ) :
    (n.factorial : ℝ) /
      ((n.factorial : ℝ) + ((2 : ℝ) ^ (n.choose 2) - (n.factorial : ℝ)) *
        (1 - q 0 / (8 * (n : ℝ) ^ 3)) ^ N) ≤
    worldPosterior (fun _ => 1) (tournamentSuccess q) orderedPredicate N := by
  have hG : 0 < priorMass (fun _ : TournamentWorld n => (1 : ℝ)) orderedPredicate := by
    rw [ordered_count_mass]
    exact_mod_cast Nat.factorial_pos n
  simpa only [ordered_count_mass, unordered_count_mass] using
    worldPosterior_lower_bound (fun _ => 1) (tournamentSuccess q) orderedPredicate
      (fun _ => zero_le_one) (tournamentSuccess_nonneg q hq) hG
      (1 - q 0 / (8 * (n : ℝ) ^ 3)) (tournamentSuccess_ordered q hsum)
      (tournamentSuccess_cyclic_bound q hq hsum) N

/-- Every fixed positive mass on the ordered class is sufficient; the rate
retains the entire competing prior mass. -/
theorem temporal_selection_tendsto_one (q : Fin (n + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1) (hq0 : 0 < q 0)
    (μ : TournamentWorld n → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (hG : 0 < priorMass μ orderedPredicate) :
    Tendsto (fun N : ℕ => worldPosterior μ (tournamentSuccess q) orderedPredicate N)
      atTop (nhds 1) := by
  obtain ⟨hr0, hr1⟩ := temporal_rate_mem_Ico q hq hsum hq0
  exact worldPosterior_tendsto_one μ (tournamentSuccess q) orderedPredicate hμ
    (tournamentSuccess_nonneg q hq) hG 1 (1 - q 0 / (8 * (n : ℝ) ^ 3))
    zero_lt_one hr0 hr1 (fun w hw => (tournamentSuccess_ordered q hsum w hw).ge)
    (tournamentSuccess_cyclic_bound q hq hsum)

theorem uniform_temporal_selection_tendsto_one (q : Fin (n + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1) (hq0 : 0 < q 0) :
    Tendsto (fun N : ℕ => worldPosterior (fun _ => 1)
      (tournamentSuccess q) orderedPredicate N) atTop (nhds 1) := by
  apply temporal_selection_tendsto_one q hq hsum hq0 (fun _ => 1) (fun _ => zero_le_one)
  rw [ordered_count_mass]
  exact_mod_cast Nat.factorial_pos n

/-- Every world in the selected class supplies one rank for all supported tasks. -/
theorem selected_world_common_order (w : TournamentWorld n)
    (hw : orderedPredicate w) :
    ∃ rank : Fin n ≃ Fin n,
      (∀ u v, tournamentEdge w u v ↔ rank u < rank v) ∧
      (∀ x : Trial (Fin n), ∀ u v,
        TongWorld.InterventionRepair.ParentEdge (trialParent (tournamentEdge w) x) u v →
          rank u < rank v) := by
  let o : OrderedWorld n := ⟨w, hw⟩
  refine ⟨orderedRankPerm o, orderedRankPerm_edge o, ?_⟩
  intro x u v h
  exact (orderedRankPerm_edge o u v).1 (trialParent_supported _ x u v h)

end TongWorld.TemporalSelection
