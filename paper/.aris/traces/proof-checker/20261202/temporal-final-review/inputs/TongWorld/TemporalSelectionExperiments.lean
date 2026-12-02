import TongWorld.TemporalSelectionModel
import TongWorld.TemporalPosterior

/-! # Actual repeated task and budget experiments

Each repetition samples both a fresh local-equation task and a fresh resource
budget. We normalize this joint law and its repeated product, then compute the
probability of actual resource-feasible success. Positive likelihood for every
world and two controls distinguish selection from hard exclusion of cycles.
-/

namespace TongWorld.TemporalSelection
open scoped BigOperators
open TongWorld.InterventionRepair

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

abbrev JointTrial (V : Type*) [Fintype V] :=
  Trial V × Fin (Fintype.card V + 1)

/-- The independently sampled task and budget have their actual product mass. -/
noncomputable def jointMass (q : Fin (Fintype.card V + 1) → ℝ)
    (x : JointTrial V) : ℝ := trialMass x.1 * q x.2

def jointSuccess (edge : V → V → Prop) (x : JointTrial V) : Prop :=
  WithinBudget (trialParent edge x.1) (trialBias x.1) x.2.val

noncomputable instance jointSuccessDecidable (edge : V → V → Prop)
    (x : JointTrial V) : Decidable (jointSuccess edge x) := Classical.propDecidable _

theorem jointMass_nonneg (q : Fin (Fintype.card V + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (x : JointTrial V) : 0 ≤ jointMass q x :=
  mul_nonneg (trialMass_nonneg x.1) (hq x.2)

theorem jointMass_sum (q : Fin (Fintype.card V + 1) → ℝ)
    (hsum : ∑ b, q b = 1) : ∑ x : JointTrial V, jointMass q x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [jointMass, ← Finset.mul_sum, hsum, mul_one]
  exact trialMass_sum

/-- The existing operational score is exactly the success event's probability
in the newly explicit task-budget sample space. -/
theorem jointSuccess_mass_eq_operationalSuccess (edge : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ) :
    successMass (jointMass q) (jointSuccess edge) = operationalSuccess edge q := by
  classical
  rw [successMass, Fintype.sum_prod_type]
  exact (operationalSuccess_actual_probability edge q).symm

/-- Fresh budgets, as well as fresh tasks, are sampled at every repetition. -/
noncomputable def jointSequenceMass (q : Fin (Fintype.card V + 1) → ℝ)
    (N : ℕ) (x : Fin N → JointTrial V) : ℝ :=
  productMass (fun _ => jointMass q) x

theorem jointSequenceMass_nonneg (q : Fin (Fintype.card V + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (N : ℕ) (x : Fin N → JointTrial V) :
    0 ≤ jointSequenceMass q N x :=
  productMass_nonneg _ (fun _ => jointMass_nonneg q hq) x

theorem jointSequenceMass_sum (q : Fin (Fintype.card V + 1) → ℝ)
    (hsum : ∑ b, q b = 1) (N : ℕ) :
    ∑ x : Fin N → JointTrial V, jointSequenceMass q N x = 1 :=
  productMass_sum _ (fun _ => jointMass_sum q hsum)

/-- This likelihood is an actual sum over all independent task-budget samples,
not an assumed power law for repeated observer compatibility. -/
theorem independent_joint_success_probability (edge : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ) (N : ℕ) :
    (∑ x : Fin N → JointTrial V, if (∀ i, jointSuccess edge (x i)) then
      jointSequenceMass q N x else 0) = operationalSuccess edge q ^ N := by
  simpa only [jointSequenceMass, productMass, jointSuccess_mass_eq_operationalSuccess]
    using independent_all_success (jointMass q) (jointSuccess edge) N

/-- A single explicit trial that is repair-free in every possible world. -/
def selfFalseTrial : Trial V := fun v => (v, false)

theorem selfFalseTrial_repair_zero (edge : V → V → Prop) :
    trialRepair edge (selfFalseTrial (V := V)) = 0 := by
  exact zero_bias_minimumRepair_zero (trialParent edge selfFalseTrial)

theorem selfFalseTrial_mass : trialMass (selfFalseTrial (V := V)) =
    localTrialMass (V := V) ^ Fintype.card V := by
  simp [trialMass, productMass]

/-- Even a cyclic world has a concrete positive-mass successful trial. This
bound does not require a tournament, a positive full-budget atom, or q(0)>0. -/
theorem operationalSuccess_ge_selfFalse_mass (edge : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) :
    localTrialMass (V := V) ^ Fintype.card V ≤ operationalSuccess edge q := by
  have h := Finset.single_le_sum
    (f := fun x : Trial V =>
      trialMass x * budgetSuccess (Fintype.card V) q (trialRepair edge x))
    (fun x (_ : x ∈ Finset.univ) => mul_nonneg (trialMass_nonneg x)
      (budgetSuccess_nonneg _ q hq _))
    (Finset.mem_univ (selfFalseTrial (V := V)))
  simpa only [selfFalseTrial_repair_zero, budgetSuccess_zero _ q hsum,
    mul_one, selfFalseTrial_mass, operationalSuccess] using h

theorem operationalSuccess_pos (edge : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) : 0 < operationalSuccess edge q :=
  (pow_pos (localTrialMass_pos (V := V)) _).trans_le
    (operationalSuccess_ge_selfFalse_mass edge q hq hsum)

theorem independent_joint_success_pos (edge : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (N : ℕ) :
    0 < (∑ x : Fin N → JointTrial V, if (∀ i, jointSuccess edge (x i)) then
      jointSequenceMass q N x else 0) := by
  rw [independent_joint_success_probability]
  exact pow_pos (operationalSuccess_pos edge q hq hsum) _

/-- The geometric endpoint t=1 is exactly the deterministic maximum budget. -/
theorem truncatedGeometricBudget_one (n : ℕ) (b : Fin (n+1)) :
    truncatedGeometricBudget n 1 b = if b = Fin.last n then 1 else 0 := by
  by_cases hb : (b : ℕ) < n
  · have hne : b ≠ Fin.last n := by
      intro he
      subst b
      simp at hb
    simp [truncatedGeometricBudget, hb, hne]
  · have he : b = Fin.last n := by
      apply Fin.ext
      change (b : ℕ) = n
      omega
    subst b
    simp [truncatedGeometricBudget]

/-- Unlimited local overrides erase the selection effect: every world passes. -/
theorem operationalSuccess_fullBudget (edge : V → V → Prop) :
    operationalSuccess edge (truncatedGeometricBudget (Fintype.card V) 1) = 1 := by
  have htail (x : Trial V) :
      budgetSuccess (Fintype.card V) (truncatedGeometricBudget (Fintype.card V) 1)
        (trialRepair edge x) = 1 := by
    rw [truncatedGeometricBudget_tail _ _ _ (trialRepair_le_card edge x)]
    simp
  simp only [operationalSuccess, htail, mul_one]
  exact trialMass_sum

/-- Keep arbitrary candidate parents while switching off all signed forcing. -/
def zeroBiasTrial (slots : V → V) : Trial V := fun v => (slots v, false)

theorem zeroBiasTrial_repair_zero (edge : V → V → Prop) (slots : V → V) :
    trialRepair edge (zeroBiasTrial slots) = 0 :=
  zero_bias_minimumRepair_zero (trialParent edge (zeroBiasTrial slots))

theorem zeroBiasTrial_jointSuccess (edge : V → V → Prop)
    (slots : V → V) (b : Fin (Fintype.card V + 1)) :
    jointSuccess edge (zeroBiasTrial slots, b) := by
  apply (withinBudget_iff_minimumRepair_le _ _ _).2
  change trialRepair edge (zeroBiasTrial slots) ≤ b.val
  rw [zeroBiasTrial_repair_zero]
  exact Nat.zero_le _

/-- Under any normalized nonnegative slot law and budget law, removing signed
forcing makes the actual success probability one, including cyclic worlds. -/
theorem zero_bias_success_probability (edge : V → V → Prop)
    (p : (V → V) → ℝ) (hp : ∀ slots, 0 ≤ p slots) (hp1 : ∑ slots, p slots = 1)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hq1 : ∑ b, q b = 1) :
    (∀ slots b, 0 ≤ p slots * q b) ∧
    (∑ slots : V → V, ∑ b : Fin (Fintype.card V + 1),
      if jointSuccess edge (zeroBiasTrial slots, b) then p slots * q b else 0) = 1 := by
  refine ⟨fun slots b => mul_nonneg (hp slots) (hq b), ?_⟩
  simp only [zeroBiasTrial_jointSuccess, if_true, ← Finset.mul_sum, hq1, mul_one]
  exact hp1

end TongWorld.TemporalSelection
