import TongWorld.TemporalSelectionModel
import TongWorld.WeightedInterventionRepair
import TongWorld.TemporalPosterior

/-! # Selection under heterogeneous task laws and intervention prices

The independent local draw law, the finite resource distribution, and every
intervention price may vary. The success event remains actual feasibility of
the Boolean constraints after a budget-admissible set of replacements.
-/

namespace TongWorld.TemporalSelection
open scoped BigOperators Classical
open Filter
open TongWorld.InterventionRepair

variable {V B : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype B]

noncomputable def weightedTrialSuccess (edge : V → V → Prop) (price : V → ℝ)
    (capacity : B → ℝ) (q : B → ℝ) (x : Trial V) : ℝ := by
  classical
  exact ∑ b, if WeightedWithinBudget (trialParent edge x) (trialBias x)
    price (capacity b) then q b else 0

noncomputable def weightedOperationalSuccess (edge : V → V → Prop)
    (p : V → LocalTrial V → ℝ) (price : V → ℝ)
    (capacity : B → ℝ) (q : B → ℝ) : ℝ :=
  ∑ x : Trial V, productMass p x * weightedTrialSuccess edge price capacity q x

omit [Nonempty V] in
/-- The operational score is the probability of one existential feasibility
event, independently of how many assignments or repair policies witness it. -/
theorem weightedOperationalSuccess_actual_probability (edge : V → V → Prop)
    (p : V → LocalTrial V → ℝ) (price : V → ℝ)
    (capacity : B → ℝ) (q : B → ℝ) :
    weightedOperationalSuccess edge p price capacity q =
      ∑ x : Trial V, ∑ b, if WeightedWithinBudget (trialParent edge x)
        (trialBias x) price (capacity b) then productMass p x * q b else 0 := by
  classical
  unfold weightedOperationalSuccess weightedTrialSuccess
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp

omit [Nonempty V] in
theorem weighted_joint_law_normalized (p : V → LocalTrial V → ℝ)
    (hpsum : ∀ v, ∑ a, p v a = 1) (q : B → ℝ) (hqsum : ∑ b, q b = 1) :
    (∑ y : Trial V × B, productMass p y.1 * q y.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hqsum, mul_one]
  exact productMass_sum p hpsum

omit [Nonempty V] in
theorem weightedOperationalSuccess_eq_successMass (edge : V → V → Prop)
    (p : V → LocalTrial V → ℝ) (price : V → ℝ)
    (capacity : B → ℝ) (q : B → ℝ) :
    weightedOperationalSuccess edge p price capacity q =
      successMass (fun y : Trial V × B => productMass p y.1 * q y.2)
        (fun y => WeightedWithinBudget (trialParent edge y.1) (trialBias y.1)
          price (capacity y.2)) := by
  rw [weightedOperationalSuccess_actual_probability, successMass, Fintype.sum_prod_type]

omit [Nonempty V] in
/-- Repeated-task likelihood is the actual all-feasible event under independent
copies of the joint local-draw and budget law. -/
theorem weighted_independent_success_likelihood (edge : V → V → Prop)
    (p : V → LocalTrial V → ℝ) (price : V → ℝ)
    (capacity : B → ℝ) (q : B → ℝ) (N : ℕ) :
    (∑ episode : Fin N → (Trial V × B),
      if (∀ i, WeightedWithinBudget (trialParent edge (episode i).1)
        (trialBias (episode i).1) price (capacity (episode i).2)) then
        (∏ i, productMass p (episode i).1 * q (episode i).2) else 0) =
      weightedOperationalSuccess edge p price capacity q ^ N := by
  rw [weightedOperationalSuccess_eq_successMass]
  exact independent_all_success
    (fun y : Trial V × B => productMass p y.1 * q y.2)
    (fun y => WeightedWithinBudget (trialParent edge y.1) (trialBias y.1)
      price (capacity y.2)) N

omit [Fintype V] [Nonempty V] in
theorem weightedTrialSuccess_nonneg (edge : V → V → Prop) (price : V → ℝ)
    (capacity : B → ℝ) (q : B → ℝ) (hq : ∀ b, 0 ≤ q b) (x : Trial V) :
    0 ≤ weightedTrialSuccess edge price capacity q x := by
  classical
  apply Finset.sum_nonneg
  intro b _
  split_ifs <;> simp_all

omit [Fintype V] [Nonempty V] in
theorem weightedTrialSuccess_le_one (edge : V → V → Prop) (price : V → ℝ)
    (capacity : B → ℝ) (q : B → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (x : Trial V) :
    weightedTrialSuccess edge price capacity q x ≤ 1 := by
  classical
  rw [← hsum]
  apply Finset.sum_le_sum
  intro b _
  split_ifs <;> simp_all

omit [Nonempty V] in
theorem weightedOperationalSuccess_nonneg (edge : V → V → Prop)
    (p : V → LocalTrial V → ℝ) (hp : ∀ v a, 0 ≤ p v a) (price : V → ℝ)
    (capacity : B → ℝ) (q : B → ℝ) (hq : ∀ b, 0 ≤ q b) :
    0 ≤ weightedOperationalSuccess edge p price capacity q := by
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (productMass_nonneg p hp x)
    (weightedTrialSuccess_nonneg edge price capacity q hq x)

omit [Nonempty V] in
theorem weightedOperationalSuccess_le_one (edge : V → V → Prop)
    (p : V → LocalTrial V → ℝ) (hp : ∀ v a, 0 ≤ p v a)
    (hpsum : ∀ v, ∑ a, p v a = 1) (price : V → ℝ)
    (capacity : B → ℝ) (q : B → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hqsum : ∑ b, q b = 1) :
    weightedOperationalSuccess edge p price capacity q ≤ 1 := by
  calc
    _ ≤ ∑ x : Trial V, productMass p x * 1 := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left
        (weightedTrialSuccess_le_one edge price capacity q hq hqsum x)
        (productMass_nonneg p hp x)
    _ = 1 := by simpa using productMass_sum p hpsum

/-- An acyclic world completes every local task without buying any override. -/
theorem weightedOperationalSuccess_ordered (edge : V → V → Prop)
    (hT : IsTournament edge) (htri : ¬ HasDirectedTriangle edge)
    (p : V → LocalTrial V → ℝ) (hpsum : ∀ v, ∑ a, p v a = 1)
    (price : V → ℝ) (capacity : B → ℝ) (hcapacity : ∀ b, 0 ≤ capacity b)
    (q : B → ℝ) (hqsum : ∑ b, q b = 1) :
    weightedOperationalSuccess edge p price capacity q = 1 := by
  classical
  have hfit : ∀ x : Trial V, ∀ b,
      WeightedWithinBudget (trialParent edge x) (trialBias x) price (capacity b) := by
    intro x b
    refine ⟨∅, ?_, ?_⟩
    · simpa [weightedCost] using hcapacity b
    · exact (minimumRepair_eq_zero_iff _ _).1
        (trialRepair_zero_of_acyclic edge (triangle_free_acyclic edge hT htri) x)
  have hvalue : ∀ x : Trial V, weightedTrialSuccess edge price capacity q x = 1 := by
    intro x
    simpa [weightedTrialSuccess, hfit] using hqsum
  simp only [weightedOperationalSuccess, hvalue, mul_one]
  exact productMass_sum p hpsum

/-- Under a certified odd triangle, the zero-capacity atom necessarily fails. -/
theorem weightedTriangle_budget_bound (edge : V → V → Prop)
    (hT : IsTournament edge) {a b c : V}
    (hab : edge a b) (hbc : edge b c) (hca : edge c a)
    (price : V → ℝ) (hprice : ∀ v, 0 < price v)
    (capacity : B → ℝ) (q : B → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hqsum : ∑ b, q b = 1) (b₀ : B) (hzero : capacity b₀ = 0)
    (x : Trial V) (hx : triangleCylinder a b c x) :
    weightedTrialSuccess edge price capacity q x ≤ 1 - q b₀ := by
  classical
  have hnot : ¬ WeightedWithinBudget (trialParent edge x) (trialBias x)
      price (capacity b₀) := by
    rw [hzero, weightedWithinBudget_zero_iff _ _ price hprice]
    intro hrep
    have hz : trialRepair edge x = 0 := (minimumRepair_eq_zero_iff _ _).2 hrep
    have hp := triangleCylinder_repair_positive edge hT hab hbc hca x hx
    omega
  have h : (∑ b : B,
      ((if WeightedWithinBudget (trialParent edge x) (trialBias x) price (capacity b)
        then q b else 0) + (if b = b₀ then q b₀ else 0))) ≤ ∑ b, q b := by
    apply Finset.sum_le_sum
    intro b _
    by_cases hb : b = b₀
    · subst b
      simp [hnot]
    · simp only [if_neg hb, add_zero]
      split_ifs <;> simp_all
  simp only [Finset.sum_add_distrib] at h
  have hsingle : (∑ b : B, if b = b₀ then q b₀ else 0) = q b₀ := by simp
  rw [hsingle, hqsum] at h
  exact (le_sub_iff_add_le).2 h

omit [Nonempty V] in
theorem triangleCylinder_mass_lower (p : V → LocalTrial V → ℝ)
    (hpsum : ∀ v, ∑ a, p v a = 1) (rho : ℝ) (hrho : 0 ≤ rho)
    (hplower : ∀ v a, rho ≤ p v a) (a b c : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    rho ^ 3 ≤ ∑ x : Trial V, if triangleCylinder a b c x then productMass p x else 0 := by
  classical
  rw [show (∑ x : Trial V, if triangleCylinder a b c x then productMass p x else 0) =
      ∏ v ∈ ({a, b, c} : Finset V), p v (triangleDraw a b c v) from
    productMass_cylinder p hpsum ({a, b, c} : Finset V) (triangleDraw a b c)]
  have hc : ({a, b, c} : Finset V).card = 3 := by
    simp [hab, hbc, hca, Ne.symm hab, Ne.symm hca]
  have hprod : (∏ _v ∈ ({a, b, c} : Finset V), rho) ≤
      ∏ v ∈ ({a, b, c} : Finset V), p v (triangleDraw a b c v) :=
    Finset.prod_le_prod (fun _ _ => hrho) (fun v _ => hplower v _)
  simpa only [Finset.prod_const, hc] using hprod

/-- The same derived failure gap holds for arbitrary positive intervention
prices and independent local laws with a positive lower bound on every draw. -/
theorem weightedOperationalSuccess_cyclic_bound (edge : V → V → Prop)
    (hT : IsTournament edge) (htri : HasDirectedTriangle edge)
    (p : V → LocalTrial V → ℝ) (hpsum : ∀ v, ∑ a, p v a = 1)
    (rho : ℝ) (hrho : 0 ≤ rho) (hplower : ∀ v a, rho ≤ p v a)
    (price : V → ℝ) (hprice : ∀ v, 0 < price v)
    (capacity : B → ℝ) (q : B → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hqsum : ∑ b, q b = 1) (b₀ : B) (hzero : capacity b₀ = 0) :
    weightedOperationalSuccess edge p price capacity q ≤ 1 - q b₀ * rho ^ 3 := by
  classical
  obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
  obtain ⟨hneab, hnebc, hneca⟩ := triangle_vertices_distinct edge hT hab hbc hca
  have hp : ∀ v a, 0 ≤ p v a := fun v a => hrho.trans (hplower v a)
  have h := weighted_bad_event_bound (productMass p)
    (weightedTrialSuccess edge price capacity q) (triangleCylinder a b c)
    (productMass_nonneg p hp) (productMass_sum p hpsum) (1 - q b₀)
    (weightedTrialSuccess_le_one edge price capacity q hq hqsum)
    (fun x hx => weightedTriangle_budget_bound edge hT hab hbc hca price hprice
      capacity q hq hqsum b₀ hzero x hx)
  have hmass := triangleCylinder_mass_lower p hpsum rho hrho hplower
    a b c hneab hnebc hneca
  have hmult := mul_le_mul_of_nonneg_left hmass (hq b₀)
  change weightedOperationalSuccess edge p price capacity q ≤ _ at h
  nlinarith

theorem weightedOperationalSuccess_eq_one_iff_ordered (edge : V → V → Prop)
    (hT : IsTournament edge) (p : V → LocalTrial V → ℝ)
    (hpsum : ∀ v, ∑ a, p v a = 1) (rho : ℝ) (hrho : 0 < rho)
    (hplower : ∀ v a, rho ≤ p v a) (price : V → ℝ) (hprice : ∀ v, 0 < price v)
    (capacity : B → ℝ) (hcapacity : ∀ b, 0 ≤ capacity b)
    (q : B → ℝ) (hq : ∀ b, 0 ≤ q b) (hqsum : ∑ b, q b = 1)
    (b₀ : B) (hzero : capacity b₀ = 0) (hq0 : 0 < q b₀) :
    weightedOperationalSuccess edge p price capacity q = 1 ↔ ¬ HasDirectedTriangle edge := by
  constructor
  · intro he htri
    have h := weightedOperationalSuccess_cyclic_bound edge hT htri p hpsum rho hrho.le
      hplower price hprice capacity q hq hqsum b₀ hzero
    have hgap : 0 < q b₀ * rho ^ 3 := mul_pos hq0 (pow_pos hrho 3)
    rw [he] at h
    linarith
  · intro htri
    exact weightedOperationalSuccess_ordered edge hT htri p hpsum price capacity
      hcapacity q hqsum

omit [DecidableEq V] in
/-- Normalization itself supplies the upper bounds needed for a contraction
factor. There is no independently imposed score-gap range assumption. -/
theorem weighted_gap_in_unitInterval (p : V → LocalTrial V → ℝ)
    (hpsum : ∀ v, ∑ a, p v a = 1) (rho : ℝ) (hrho : 0 < rho)
    (hplower : ∀ v a, rho ≤ p v a) (q : B → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hqsum : ∑ b, q b = 1) (b₀ : B) (hq0 : 0 < q b₀) :
    0 ≤ 1 - q b₀ * rho ^ 3 ∧ 1 - q b₀ * rho ^ 3 < 1 := by
  have hp : ∀ v a, 0 ≤ p v a := fun v a => hrho.le.trans (hplower v a)
  let v₀ : V := Classical.arbitrary V
  have hlocal : p v₀ (v₀, false) ≤ 1 := by
    rw [← hpsum v₀]
    exact Finset.single_le_sum (fun a _ => hp v₀ a) (Finset.mem_univ _)
  have hrho1 : rho ≤ 1 := (hplower v₀ (v₀, false)).trans hlocal
  have hq1 : q b₀ ≤ 1 := by
    rw [← hqsum]
    exact Finset.single_le_sum (fun b _ => hq b) (Finset.mem_univ b₀)
  have hpow : rho ^ 3 ≤ 1 := pow_le_one₀ hrho.le hrho1
  have hprod : q b₀ * rho ^ 3 ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul hq1 hpow (pow_nonneg hrho.le _) zero_le_one
      _ = 1 := one_mul 1
  have hpos : 0 < q b₀ * rho ^ 3 := mul_pos hq0 (pow_pos hrho 3)
  exact ⟨sub_nonneg.mpr hprod, sub_lt_self 1 hpos⟩

/-- Actual weighted feasibility selects the common-order class under arbitrary
nonnegative world priors with positive initial mass on that class. This combines
the derived task/price gap with the complete finite posterior calculation. -/
theorem weighted_worldPosterior_selection {W : Type*} [Fintype W]
    (edge : W → V → V → Prop) (hT : ∀ w, IsTournament (edge w))
    (p : V → LocalTrial V → ℝ) (hpsum : ∀ v, ∑ a, p v a = 1)
    (rho : ℝ) (hrho : 0 < rho) (hplower : ∀ v a, rho ≤ p v a)
    (price : V → ℝ) (hprice : ∀ v, 0 < price v)
    (capacity : B → ℝ) (hcapacity : ∀ b, 0 ≤ capacity b)
    (q : B → ℝ) (hq : ∀ b, 0 ≤ q b) (hqsum : ∑ b, q b = 1)
    (b₀ : B) (hzero : capacity b₀ = 0) (hq0 : 0 < q b₀)
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (hG : 0 < priorMass μ (fun w => ¬ HasDirectedTriangle (edge w))) :
    let score := fun w => weightedOperationalSuccess (edge w) p price capacity q
    let good := fun w => ¬ HasDirectedTriangle (edge w)
    let r := 1 - q b₀ * rho ^ 3
    (∀ N : ℕ,
      priorMass μ good / (priorMass μ good + priorMass μ (fun w => ¬ good w) * r ^ N)
        ≤ worldPosterior μ score good N ∧
      (0 ≤ 1 - worldPosterior μ score good N ∧
        1 - worldPosterior μ score good N ≤
          (priorMass μ (fun w => ¬ good w) / priorMass μ good) * r ^ N)) ∧
      Tendsto (fun N : ℕ => worldPosterior μ score good N) atTop (nhds 1) := by
  let score := fun w => weightedOperationalSuccess (edge w) p price capacity q
  let good := fun w => ¬ HasDirectedTriangle (edge w)
  let r := 1 - q b₀ * rho ^ 3
  have hp : ∀ v a, 0 ≤ p v a := fun v a => hrho.le.trans (hplower v a)
  have hs0 : ∀ w, 0 ≤ score w := fun w =>
    weightedOperationalSuccess_nonneg (edge w) p hp price capacity q hq
  have hgood : ∀ w, good w → score w = 1 := fun w hw =>
    weightedOperationalSuccess_ordered (edge w) (hT w) hw p hpsum price capacity
      hcapacity q hqsum
  have hbad : ∀ w, ¬ good w → score w ≤ r := by
    intro w hw
    exact weightedOperationalSuccess_cyclic_bound (edge w) (hT w) (not_not.mp hw)
      p hpsum rho hrho.le hplower price hprice capacity q hq hqsum b₀ hzero
  have hr := weighted_gap_in_unitInterval p hpsum rho hrho hplower q hq hqsum b₀ hq0
  constructor
  · intro N
    exact ⟨worldPosterior_lower_bound μ score good hμ hs0 hG r hgood hbad N,
      worldPosterior_deficit μ score good hμ hs0 hG r hgood hbad N⟩
  · exact worldPosterior_tendsto_one μ score good hμ hs0 hG 1 r zero_lt_one
      hr.1 hr.2 (fun w hw => (hgood w hw).ge) hbad

end TongWorld.TemporalSelection
