import TongWorld.ReachableSelection

/-! # Posterior kernel events under the sampled record test

A kernel event includes only commuting reachable worlds. They pass every
round with certainty, so the conditional distribution of their kernels is
still uniform. Their total posterior mass supplies the other factor.
-/

namespace TongWorld.RecordQuotient

open RecordTest TemporalSelection
open scoped Classical
noncomputable section

variable {d : ℕ} {X : Type*}

/-- The underlying tuple is commuting and its lattice kernel satisfies P. -/
def selectedKernelEvent {o : X} (P : IndexKernel d X → Prop)
    (w : ReachableWorlds d o) : Prop :=
  ∃ u : Worlds d o, u.val = w.val ∧ P (kernelOf o u)

/-- Probability of the joint event after M independent passes. -/
def selectedKernelMass (o : X) [Fintype X] (P : IndexKernel d X → Prop) (M : ℕ) : ℝ :=
  worldPosterior (reachablePrior d o)
    (passRate (fun w : ReachableWorlds d o => sampledPair (markedButtons w.val) o))
    (selectedKernelEvent P) M

private theorem event_commutes {o : X} {P : IndexKernel d X → Prop}
    {w : ReachableWorlds d o} (h : selectedKernelEvent P w) :
    commutingWorld worldGroup w := by
  obtain ⟨u,he,_⟩ := h
  rw [commutingWorld_iff_buttons, ← he]
  exact u.property.2

private def selectedEquiv (o : X) (P : IndexKernel d X → Prop) :
    {u : Worlds d o // P (kernelOf o u)} ≃
      {w : ReachableWorlds d o // selectedKernelEvent P w} := by
  let f : {u : Worlds d o // P (kernelOf o u)} →
      {w : ReachableWorlds d o // selectedKernelEvent P w} :=
    fun u => ⟨⟨u.val.val,u.val.property.1⟩,u.val,rfl,u.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro u v h
    exact Subtype.ext (Subtype.ext (congrArg (fun x => x.val.val) h))
  · rintro ⟨w,u,he,hP⟩
    exact ⟨⟨u,hP⟩,Subtype.ext (Subtype.ext he)⟩

private theorem selectedPrior (o : X) [Fintype X] (P : IndexKernel d X → Prop) :
    priorMass (reachablePrior d o) (selectedKernelEvent P) =
      (Nat.card {u : Worlds d o // P (kernelOf o u)} : ℝ) / Nat.card (ReachableWorlds d o) := by
  rw [priorMass, ← Finset.sum_filter, Nat.card_congr (selectedEquiv o P)]
  simp only [reachablePrior, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
    Fintype.card_subtype (selectedKernelEvent P), ← mul_div_assoc, mul_one]

private theorem commuting_passes (o : X) [Fintype X] (hd : 0 < d) (w : ReachableWorlds d o)
    (hw : commutingWorld worldGroup w) :
    passRate (fun w : ReachableWorlds d o => sampledPair (markedButtons w.val) o) w = 1 := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  rw [passRate, sampledPair_commuting _ (markedButtons_generate _) o w.property hw, Rat.cast_one]

/-- The full posterior of a kernel event equals the posterior probability
of commutation times the uniform fraction of admissible kernels. -/
theorem selectedKernel_identity (o : X) [Fintype X] (P : IndexKernel d X → Prop)
    (M : ℕ) (hd : 0 < d) :
    selectedKernelMass o P M = (1 - reachableDeficit d o M) *
      ((Nat.card {L // P L} : ℝ) / Nat.card (IndexKernel d X)) := by
  rw [selectedKernelMass, reachableDeficit, sub_sub_cancel, worldPosterior, worldPosterior,
    selectedMass_eq_prior _ _ _ (fun w hw => commuting_passes o hd w (event_commutes hw)),
    selectedMass_eq_prior _ _ _ (commuting_passes o hd), selectedPrior, reachablePrior_commuting]
  have hu := congrArg (fun q : ℚ => (q:ℝ)) (uniform_kernel_law o P)
  dsimp only at hu
  push_cast at hu
  have hw : (Nat.card (Worlds d o) : ℝ) ≠ 0 := by exact_mod_cast (world_count_pos o hd).ne'
  rw [(div_eq_iff hw).mp hu]
  ring

theorem reachableDeficit_bounds (o : X) [Fintype X] (M : ℕ) (hd : 0 < d) :
    0 ≤ reachableDeficit d o M ∧ reachableDeficit d o M ≤ 1 := by
  refine ⟨(reachable_posterior o hd M).1, ?_⟩
  have hp (w : ReachableWorlds d o) :
      0 ≤ passRate (fun w : ReachableWorlds d o => sampledPair (markedButtons w.val) o) w := by
    unfold passRate
    exact_mod_cast agreement_nonneg _
  have hm (w : ReachableWorlds d o) : 0 ≤ reachablePrior d o w := by
    unfold reachablePrior
    positivity
  rw [reachableDeficit, worldPosterior]
  apply sub_le_self
  exact div_nonneg (selectedMass_nonneg _ _ _ hm hp M)
    (Finset.sum_nonneg fun w _ => mul_nonneg (hm w) (pow_nonneg (hp w) M))

end
end TongWorld.RecordQuotient
