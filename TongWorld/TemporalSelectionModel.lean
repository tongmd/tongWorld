import TongWorld.FiniteProductLaw
import TongWorld.TournamentOrder
import TongWorld.InterventionRepair
import TongWorld.FiniteResourceBudget

/-! An operational ensemble with no supplied global order. Each vertex receives
an independently uniform candidate parent and Boolean sign. A candidate edge is
active only when supported by the world's pair direction; otherwise that vertex
is a constant boundary. A controller may replace equations, paying one unit per
replacement. The resource advantage is derived from actual satisfiability. -/
namespace TongWorld.TemporalSelection
open scoped BigOperators
open TongWorld.InterventionRepair

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

abbrev LocalTrial (V : Type*) := V × Bool
abbrev Trial (V : Type*) := V → LocalTrial V

noncomputable def localTrialMass : ℝ := 1 / (Fintype.card (LocalTrial V) : ℝ)

theorem localTrialMass_pos : 0 < localTrialMass (V := V) := by
  unfold localTrialMass
  exact one_div_pos.mpr (by exact_mod_cast Fintype.card_pos)

theorem localTrialMass_sum : ∑ _x : LocalTrial V, localTrialMass (V := V) = 1 := by
  have hn : (Fintype.card (LocalTrial V) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel hn

noncomputable def trialMass (x : Trial V) : ℝ :=
  productMass (fun (_ : V) (_ : LocalTrial V) => localTrialMass (V := V)) x

theorem trialMass_nonneg (x : Trial V) : 0 ≤ trialMass x :=
  productMass_nonneg _ (fun _ _ => (localTrialMass_pos (V := V)).le) x

theorem trialMass_sum : ∑ x : Trial V, trialMass x = 1 :=
  productMass_sum _ (fun _ => localTrialMass_sum)

noncomputable def trialParent (edge : V → V → Prop) (x : Trial V) (v : V) : Option V := by
  classical
  exact if edge (x v).1 v then some (x v).1 else none

def trialBias (x : Trial V) (v : V) : Bool := (x v).2

noncomputable def trialRepair (edge : V → V → Prop) (x : Trial V) : ℕ :=
  minimumRepair (trialParent edge x) (trialBias x)

theorem trialParent_supported (edge : V → V → Prop) (x : Trial V) :
    ∀ u v, ParentEdge (trialParent edge x) u v → edge u v := by
  intro u v h
  unfold ParentEdge trialParent at h
  split_ifs at h with he
  · have hu : (x v).1 = u := Option.some.inj h
    simpa [hu] using he

theorem trialRepair_le_card (edge : V → V → Prop) (x : Trial V) :
    trialRepair edge x ≤ Fintype.card V :=
  minimumRepair_le_card _ _

theorem trialRepair_zero_of_acyclic (edge : V → V → Prop)
    (hacyclic : ∀ v, ¬ Relation.TransGen edge v v) (x : Trial V) :
    trialRepair edge x = 0 := by
  exact supported_acyclic_minimumRepair_zero edge hacyclic
    (trialParent edge x) (trialBias x) (trialParent_supported edge x)

/-- A witness episode fixes only three local draws; every other vertex remains
free. The three complemented-copy equations have odd parity. -/
def triangleDraw (a b c v : V) : LocalTrial V :=
  if v = a then (c, true) else if v = b then (a, true) else (b, true)

def triangleCylinder (a b c : V) (x : Trial V) : Prop :=
  ∀ v ∈ ({a, b, c} : Finset V), x v = triangleDraw a b c v

instance triangleCylinderDecidable (a b c : V) (x : Trial V) :
    Decidable (triangleCylinder a b c x) :=
  inferInstanceAs (Decidable (∀ v ∈ ({a, b, c} : Finset V),
    x v = triangleDraw a b c v))

theorem triangleCylinder_mass (a b c : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (∑ x : Trial V, if triangleCylinder a b c x then trialMass x else 0) =
      localTrialMass (V := V) ^ 3 := by
  classical
  have h := productMass_cylinder
    (fun (_ : V) (_ : LocalTrial V) => localTrialMass (V := V))
    (fun _ => localTrialMass_sum) ({a, b, c} : Finset V) (triangleDraw a b c)
  simpa [triangleCylinder, trialMass, hab, hbc, hca, Ne.symm hab, Ne.symm hca] using h

theorem triangleCylinder_repair_positive (edge : V → V → Prop)
    (hT : IsTournament edge) {a b c : V}
    (hab : edge a b) (hbc : edge b c) (hca : edge c a)
    (x : Trial V) (hx : triangleCylinder a b c x) :
    1 ≤ trialRepair edge x := by
  obtain ⟨hneab, hnebc, hneca⟩ := triangle_vertices_distinct edge hT hab hbc hca
  have ha : x a = (c, true) := by
    simpa [triangleDraw] using hx a (by simp)
  have hb : x b = (a, true) := by
    simpa [triangleDraw, Ne.symm hneab] using hx b (by simp)
  have hc : x c = (b, true) := by
    simpa [triangleDraw, hneca, Ne.symm hnebc] using hx c (by simp)
  apply odd_triangle_minimumRepair_pos
    (trialParent edge x) (trialBias x) a c b
  · simp [trialParent, ha, hca]
  · simp [trialParent, hc, hbc]
  · simp [trialParent, hb, hab]
  · simp [trialBias, ha, hb, hc]

/-- The lower bound is polynomial in the number of components and comes from
three actual independently sampled parent/sign pairs. It is not a score-gap
assumption. The bound uses one of the four odd sign assignments. -/
theorem localTrialMass_cube : localTrialMass (V := V) ^ 3 =
    1 / (8 * (Fintype.card V : ℝ) ^ 3) := by
  simp only [localTrialMass, LocalTrial, Fintype.card_prod, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

noncomputable def operationalSuccess (edge : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ) : ℝ :=
  ∑ x : Trial V, trialMass x * budgetSuccess (Fintype.card V) q (trialRepair edge x)

noncomputable def successfulJointMass (edge : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ) (x : Trial V)
    (b : Fin (Fintype.card V + 1)) : ℝ := by
  classical
  exact if WithinBudget (trialParent edge x) (trialBias x) b.val
    then trialMass x * q b else 0

/-- The score is the probability of the actual existential resource-feasibility
event. Successful assignments and controllers are not counted multiple times. -/
theorem operationalSuccess_actual_probability (edge : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ) :
    operationalSuccess edge q = ∑ x : Trial V, ∑ b, successfulJointMass edge q x b := by
  classical
  unfold operationalSuccess budgetSuccess
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [successfulJointMass, withinBudget_iff_minimumRepair_le, trialRepair]
  split_ifs <;> simp

theorem operationalSuccess_nonneg (edge : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b) :
    0 ≤ operationalSuccess edge q := by
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (trialMass_nonneg x) (budgetSuccess_nonneg _ q hq _)

theorem operationalSuccess_le_one (edge : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) : operationalSuccess edge q ≤ 1 := by
  calc
    _ ≤ ∑ x : Trial V, trialMass x * 1 := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (budgetSuccess_le_one _ q hq hsum _)
        (trialMass_nonneg x)
    _ = 1 := by simpa using (trialMass_sum (V := V))

theorem operationalSuccess_ordered (edge : V → V → Prop) (hT : IsTournament edge)
    (htri : ¬ HasDirectedTriangle edge) (q : Fin (Fintype.card V + 1) → ℝ)
    (hsum : ∑ b, q b = 1) : operationalSuccess edge q = 1 := by
  have hzero : ∀ x : Trial V, trialRepair edge x = 0 :=
    trialRepair_zero_of_acyclic edge (triangle_free_acyclic edge hT htri)
  simp only [operationalSuccess, hzero, budgetSuccess_zero _ q hsum, mul_one]
  exact trialMass_sum

/-- Every cyclic tournament has a derived, uniform failure probability. The
proof counts an actual local inconsistent event and the zero-budget event. -/
theorem operationalSuccess_cyclic_bound (edge : V → V → Prop)
    (hT : IsTournament edge) (htri : HasDirectedTriangle edge)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) :
    operationalSuccess edge q ≤ 1 - q 0 / (8 * (Fintype.card V : ℝ) ^ 3) := by
  classical
  obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
  obtain ⟨hneab, hnebc, hneca⟩ := triangle_vertices_distinct edge hT hab hbc hca
  have h := weighted_bad_event_bound trialMass
    (fun x : Trial V => budgetSuccess (Fintype.card V) q (trialRepair edge x))
    (triangleCylinder a b c) trialMass_nonneg trialMass_sum (1 - q 0)
    (fun x => budgetSuccess_le_one _ q hq hsum _)
    (fun x hx => budgetSuccess_le_one_sub_zero _ q hq hsum _
      (triangleCylinder_repair_positive edge hT hab hbc hca x hx))
  rw [triangleCylinder_mass a b c hneab hnebc hneca, localTrialMass_cube] at h
  convert h using 1 <;> ring

/-- With a nonzero chance of zero resources, exactly the triangle-free worlds
attain perfect compatibility. This criterion was not assumed in the model. -/
theorem operationalSuccess_eq_one_iff_ordered (edge : V → V → Prop)
    (hT : IsTournament edge) (q : Fin (Fintype.card V + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1) (hq0 : 0 < q 0) :
    operationalSuccess edge q = 1 ↔ ¬ HasDirectedTriangle edge := by
  constructor
  · intro he htri
    have h := operationalSuccess_cyclic_bound edge hT htri q hq hsum
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have hd : 0 < q 0 / (8 * (Fintype.card V : ℝ) ^ 3) := by positivity
    rw [he] at h
    linarith
  · exact fun htri => operationalSuccess_ordered edge hT htri q hsum

/-- Operational compatibility constructs one common order that works for all
supported trials; there is no prescribed rank in the experiment distribution. -/
theorem operationalSuccess_constructs_common_order (edge : V → V → Prop)
    (hT : IsTournament edge) (q : Fin (Fintype.card V + 1) → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1) (hq0 : 0 < q 0)
    (hperfect : operationalSuccess edge q = 1) :
    ∃ rank : V ≃ Fin (Fintype.card V),
      (∀ u v, edge u v ↔ rank u < rank v) ∧
      (∀ x : Trial V, ∀ u v, ParentEdge (trialParent edge x) u v → rank u < rank v) := by
  obtain ⟨rank, hrank⟩ := exists_common_order_of_no_triangle edge hT
    ((operationalSuccess_eq_one_iff_ordered edge hT q hq hsum hq0).1 hperfect)
  exact ⟨rank, hrank, fun x u v h => (hrank u v).1 (trialParent_supported edge x u v h)⟩

end TongWorld.TemporalSelection
