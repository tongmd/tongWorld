import TongWorld.RecordQuotient
import TongWorld.LazyRecordTest

/-! # Selection from the uniform prior on reachable button tuples

For each labelled tuple, use the generated subgroup of permutations as
its actual transformation group. The experiment walks on pairs using the
original indexed buttons. Counting the commuting event identifies its
prior mass, so no positivity or uniform mixing hypothesis is needed.
-/

namespace TongWorld.RecordQuotient

open RecordTest TemporalSelection Filter
open scoped Classical Topology
noncomputable section

variable {d : ℕ} {X : Type*}

abbrev ReachableWorlds (d : ℕ) (o : X) := {σ : Buttons d X // Reachable o σ}

abbrev worldGroup {o : X} (w : ReachableWorlds d o) := ↥(generated w.val)

/-- The original indexed buttons viewed inside their transformation group. -/
def markedButtons (σ : Buttons d X) (i : Fin d) : generated σ :=
  ⟨σ i, Subgroup.subset_closure ⟨i,rfl⟩⟩

theorem markedButtons_generate (σ : Buttons d X) :
    Subgroup.closure (Set.range (markedButtons σ)) = ⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  rintro ⟨g,hg⟩
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    exact Subgroup.subset_closure ⟨i,rfl⟩
  | one => exact Subgroup.one_mem _
  | mul a b _ _ ha hb => exact Subgroup.mul_mem _ ha hb
  | inv a _ ha => exact Subgroup.inv_mem _ ha

theorem commutingWorld_iff_buttons {o : X} (w : ReachableWorlds d o) :
    commutingWorld worldGroup w ↔ ∀ i j, w.val i * w.val j = w.val j * w.val i := by
  constructor
  · intro h i j
    exact congrArg Subtype.val (h (markedButtons w.val i) (markedButtons w.val j))
  · intro h
    have hc : ∀ x ∈ Set.range w.val, ∀ y ∈ Set.range w.val, x*y = y*x := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact h i j
    letI : CommGroup (generated w.val) := Subgroup.closureCommGroupOfComm hc
    exact fun x y => mul_comm x y

private def commutingEquiv (d : ℕ) (o : X) :
    {w : ReachableWorlds d o // commutingWorld worldGroup w} ≃ Worlds d o where
  toFun w := ⟨w.val.val, w.val.property, (commutingWorld_iff_buttons w.val).mp w.property⟩
  invFun w := ⟨⟨w.val,w.property.1⟩,(commutingWorld_iff_buttons _).mpr w.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Independent uniform button permutations conditioned on reachability. -/
def reachablePrior (d : ℕ) (o : X) (_ : ReachableWorlds d o) : ℝ :=
  1 / (Nat.card (ReachableWorlds d o) : ℝ)

variable [Fintype X]

theorem reachablePrior_sum (o : X) (hd : 0 < d) : ∑ w, reachablePrior d o w = 1 := by
  obtain ⟨⟨w⟩,_⟩ := Nat.card_pos_iff.mp (world_count_pos o hd)
  letI : Nonempty (ReachableWorlds d o) := ⟨⟨w.val,w.property.1⟩⟩
  have hp : (Fintype.card (ReachableWorlds d o) : ℝ) ≠ 0 := by positivity
  simp only [reachablePrior, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card, mul_div_cancel₀ _ hp]

theorem reachablePrior_commuting (d : ℕ) (o : X) :
    priorMass (reachablePrior d o) (commutingWorld worldGroup) =
      (Nat.card (Worlds d o) : ℝ) / Nat.card (ReachableWorlds d o) := by
  rw [priorMass, ← Finset.sum_filter, ← Nat.card_congr (commutingEquiv d o)]
  simp only [reachablePrior, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
    Fintype.card_subtype (commutingWorld worldGroup), ← mul_div_assoc, mul_one]

theorem reachablePrior_lower (o : X) (hd : 0 < d) :
    1 / ((Nat.card X).factorial : ℝ)^d ≤
      priorMass (reachablePrior d o) (commutingWorld worldGroup) := by
  rw [reachablePrior_commuting]
  have ht := (Rat.cast_le (K := ℝ)).mpr (reachable_prior_lower o hd)
  push_cast at ht
  exact ht

/-- Posterior probability of noncommutation after M independent passes
of the specified lazy test on the same labelled world. -/
def reachableDeficit (d : ℕ) (o : X) (M : ℕ) : ℝ :=
  1 - worldPosterior (reachablePrior d o)
    (passRate (fun w : ReachableWorlds d o => sampledPair (markedButtons w.val) o))
    (commutingWorld worldGroup) M

theorem reachable_posterior (o : X) (hd : 0 < d) (M : ℕ) :
    0 ≤ reachableDeficit d o M ∧
    reachableDeficit d o M ≤ ((Nat.card X).factorial : ℝ)^d * (27/32)^M := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hl := reachablePrior_lower o hd
  have ha := lt_of_lt_of_le (by positivity) hl
  have h := sampledPair_posterior worldGroup
    (fun w : ReachableWorlds d o => markedButtons w.val)
    (fun w => markedButtons_generate w.val) o (fun w => w.property)
    (reachablePrior d o) (fun w => by unfold reachablePrior; positivity)
    (reachablePrior_sum o hd) ha M
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  apply (div_le_iff₀ ha).mpr
  have hp : 0 < ((Nat.card X).factorial : ℝ)^d := by positivity
  have hb := (div_le_iff₀ hp).mp hl
  rw [mul_comm]
  exact (sub_le_self _ ha.le).trans hb

/-- Number of rounds at state count n and button count d. -/
def selectionRounds (d n : ℕ) : ℕ := ⌈10 * (d:ℝ) * n * Real.log n⌉₊

/-- A finite-size envelope for the prescribed number of rounds. -/
theorem selectionRounds_bound {n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) :
    (n.factorial : ℝ)^d * (27/32)^selectionRounds d n ≤ 1 / (n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have hdn : (2:ℝ) ≤ (d:ℝ)*n := by
    exact_mod_cast ((Nat.mul_le_mul (show 1 ≤ d from hd) hn) : 1*2 ≤ d*n)
  have hfac : (n.factorial : ℝ)^d ≤ Real.exp ((d:ℝ) * ((n:ℝ) * Real.log n)) := by
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hn']
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.factorial_le_pow n) d
  have hbase : (27/32:ℝ) ≤ Real.exp (-5/32) := by
    linarith only [Real.add_one_le_exp (-5/32)]
  have hprob : (27/32:ℝ)^selectionRounds d n ≤
      Real.exp ((selectionRounds d n:ℝ)*(-5/32)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) hbase _
  have hm : 10 * (d:ℝ) * n * Real.log n ≤ (selectionRounds d n : ℝ) := Nat.le_ceil _
  refine (mul_le_mul hfac hprob (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add]
  refine (Real.exp_le_exp.mpr (show _ ≤ -Real.log (n:ℝ) from ?_)).trans_eq ?_
  · linarith only [hm, mul_le_mul_of_nonneg_right hdn hlog, hlog]
  · rw [Real.exp_neg, Real.exp_log hn', one_div]

theorem reachable_selection_bound (o : X) (hd : 0 < d) (hn : 2 ≤ Nat.card X) :
    reachableDeficit d o (selectionRounds d (Nat.card X)) ≤ 1 / (Nat.card X : ℝ) :=
  (reachable_posterior o hd _).2.trans (selectionRounds_bound hd hn)

/-- Any growing family of finite labelled state spaces has vanishing
posterior noncommuting probability after the displayed number of rounds. -/
theorem reachable_selection_limit (hd : 0 < d)
    (Y : ℕ → Type*) [∀ n, Fintype (Y n)] (o : ∀ n, Y n)
    (hg : Tendsto (fun n => Nat.card (Y n)) atTop atTop) :
    Tendsto (fun n => reachableDeficit d (o n) (selectionRounds d (Nat.card (Y n))))
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_one_div_atTop_nhds_zero_nat.comp hg)
  · exact Eventually.of_forall fun n => (reachable_posterior (o n) hd _).1
  · filter_upwards [hg.eventually (eventually_ge_atTop 2)] with n hn
    exact reachable_selection_bound (o n) hd hn

end
end TongWorld.RecordQuotient
