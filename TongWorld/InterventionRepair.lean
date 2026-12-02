import Mathlib.Order.WellFoundedSet
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Push

/-! # Intervention repair in static Boolean dependency networks

Every vertex has either a constant constraint or one signed Boolean dependency.
A clamp replaces a vertex constraint by a prescribed constant. The repair cost
is the actual minimum number of clamps needed for a consistent assignment.
No temporal labels or order are part of a network's data.+-/

namespace TongWorld.InterventionRepair

variable {V : Type*}

/-- A parent dependency points from the required input to its consumer. -/
def ParentEdge (parent : V → Option V) (u v : V) : Prop := parent v = some u

/-- The actual Boolean equations after replacing the clamped constraints. -/
def Satisfies [DecidableEq V] (parent : V → Option V) (bias : V → Bool)
    (clamps : Finset V) (values state : V → Bool) : Prop :=
  ∀ v, state v = if v ∈ clamps then values v else
    match parent v with
    | none => bias v
    | some u => Bool.xor (state u) (bias v)

/-- Some choice of intervention values admits an actual consistent state. -/
def Repairable [DecidableEq V] (parent : V → Option V) (bias : V → Bool)
    (clamps : Finset V) : Prop :=
  ∃ values state, Satisfies parent bias clamps values state

theorem all_clamped_satisfies [Fintype V] [DecidableEq V]
    (parent : V → Option V) (bias values : V → Bool) :
    Satisfies parent bias Finset.univ values values := by
  intro v
  simp

theorem repair_cardinality_exists [Fintype V] [DecidableEq V]
    (parent : V → Option V) (bias : V → Bool) :
    ∃ k : ℕ, ∃ clamps : Finset V,
      clamps.card = k ∧ Repairable parent bias clamps := by
  refine ⟨Fintype.card V, Finset.univ, Finset.card_univ, ?_⟩
  exact ⟨fun _ => false, fun _ => false, all_clamped_satisfies parent bias _⟩

/-- The minimization ranges over all clamp sets, values, and consistent states. -/
noncomputable def minimumRepair [Fintype V] [DecidableEq V]
    (parent : V → Option V) (bias : V → Bool) : ℕ := by
  classical
  exact Nat.find (repair_cardinality_exists parent bias)

theorem minimumRepair_attained [Fintype V] [DecidableEq V]
    (parent : V → Option V) (bias : V → Bool) :
    ∃ clamps : Finset V, clamps.card = minimumRepair parent bias ∧
      Repairable parent bias clamps := by
  classical
  exact Nat.find_spec (repair_cardinality_exists parent bias)

theorem minimumRepair_le [Fintype V] [DecidableEq V]
    (parent : V → Option V) (bias : V → Bool)
    (clamps : Finset V) (h : Repairable parent bias clamps) :
    minimumRepair parent bias ≤ clamps.card := by
  classical
  exact Nat.find_min' (repair_cardinality_exists parent bias) ⟨clamps, rfl, h⟩

theorem minimumRepair_le_card [Fintype V] [DecidableEq V]
    (parent : V → Option V) (bias : V → Bool) :
    minimumRepair parent bias ≤ Fintype.card V := by
  simpa using minimumRepair_le parent bias Finset.univ
    ⟨fun _ => false, fun _ => false, all_clamped_satisfies parent bias _⟩

theorem minimumRepair_eq_zero_iff [Fintype V] [DecidableEq V]
    (parent : V → Option V) (bias : V → Bool) :
    minimumRepair parent bias = 0 ↔ Repairable parent bias ∅ := by
  constructor
  · intro h
    obtain ⟨clamps, hc, hs⟩ := minimumRepair_attained parent bias
    have he : clamps = ∅ := Finset.card_eq_zero.mp (hc.trans h)
    exact he ▸ hs
  · intro h
    exact Nat.eq_zero_of_le_zero (minimumRepair_le parent bias ∅ h)

/-- An observer with a finite control budget can realize a consistent state. -/
def WithinBudget [DecidableEq V] (parent : V → Option V) (bias : V → Bool)
    (budget : ℕ) : Prop :=
  ∃ clamps : Finset V, clamps.card ≤ budget ∧ Repairable parent bias clamps

theorem withinBudget_iff_minimumRepair_le [Fintype V] [DecidableEq V]
    (parent : V → Option V) (bias : V → Bool) (budget : ℕ) :
    WithinBudget parent bias budget ↔ minimumRepair parent bias ≤ budget := by
  constructor
  · rintro ⟨clamps, hc, hs⟩
    exact (minimumRepair_le parent bias clamps hs).trans hc
  · intro h
    obtain ⟨clamps, hc, hs⟩ := minimumRepair_attained parent bias
    exact ⟨clamps, hc.trans_le h, hs⟩

theorem withinBudget_of_card_le [Fintype V] [DecidableEq V]
    (parent : V → Option V) (bias : V → Bool) (budget : ℕ)
    (hbudget : Fintype.card V ≤ budget) :
    WithinBudget parent bias budget :=
  (withinBudget_iff_minimumRepair_le parent bias budget).2
    ((minimumRepair_le_card parent bias).trans hbudget)

/-- With no signed forcing, every dependency network admits the zero state. -/
theorem zero_bias_satisfies [DecidableEq V] (parent : V → Option V) :
    Satisfies parent (fun _ => false) ∅ (fun _ => false) (fun _ => false) := by
  intro v
  cases h : parent v <;> simp [h]

theorem zero_bias_minimumRepair_zero [Fintype V] [DecidableEq V]
    (parent : V → Option V) :
    minimumRepair parent (fun _ => false) = 0 := by
  apply (minimumRepair_eq_zero_iff parent _).2
  exact ⟨fun _ => false, fun _ => false, zero_bias_satisfies parent⟩

/-- The state is constructed recursively from the actual parent relation. -/
noncomputable def evaluate (parent : V → Option V) (bias : V → Bool)
    (hwf : WellFounded (ParentEdge parent)) : V → Bool :=
  hwf.fix fun v rec => match hp : parent v with
    | none => bias v
    | some u => Bool.xor (rec u hp) (bias v)

theorem evaluate_equation (parent : V → Option V) (bias : V → Bool)
    (hwf : WellFounded (ParentEdge parent)) (v : V) :
    evaluate parent bias hwf v = match parent v with
      | none => bias v
      | some u => Bool.xor (evaluate parent bias hwf u) (bias v) := by
  rw [evaluate, WellFounded.fix_eq]
  split <;> simp_all

theorem wellFounded_repairable [DecidableEq V]
    (parent : V → Option V) (bias : V → Bool)
    (hwf : WellFounded (ParentEdge parent)) :
    Repairable parent bias ∅ := by
  refine ⟨fun _ => false, evaluate parent bias hwf, ?_⟩
  intro v
  simpa using evaluate_equation parent bias hwf v

theorem acyclic_minimumRepair_zero [Fintype V] [DecidableEq V]
    (parent : V → Option V) (bias : V → Bool)
    (hacyclic : ∀ v, ¬ Relation.TransGen (ParentEdge parent) v v) :
    minimumRepair parent bias = 0 := by
  letI : IsStrictOrder V (Relation.TransGen (ParentEdge parent)) :=
    { irrefl := hacyclic
      trans := fun _ _ _ => Relation.TransGen.trans }
  have hwf' : WellFounded (Relation.TransGen (ParentEdge parent)) :=
    Set.wellFoundedOn_univ.mp Set.finite_univ.wellFoundedOn
  have hwf : WellFounded (ParentEdge parent) :=
    Subrelation.wf (fun h => Relation.TransGen.single h) hwf'
  exact (minimumRepair_eq_zero_iff parent bias).2
    (wellFounded_repairable parent bias hwf)

/-- Any episode supported by one acyclic world admits an unmodified state. -/
theorem supported_acyclic_minimumRepair_zero [Fintype V] [DecidableEq V]
    (edge : V → V → Prop)
    (hacyclic : ∀ v, ¬ Relation.TransGen edge v v)
    (parent : V → Option V) (bias : V → Bool)
    (hsupport : ∀ u v, parent v = some u → edge u v) :
    minimumRepair parent bias = 0 := by
  apply acyclic_minimumRepair_zero parent bias
  intro v hv
  exact hacyclic v (hv.mono (fun _ _ h => hsupport _ _ h))

theorem acyclic_withinBudget [Fintype V] [DecidableEq V]
    (parent : V → Option V) (bias : V → Bool) (budget : ℕ)
    (hacyclic : ∀ v, ¬ Relation.TransGen (ParentEdge parent) v v) :
    WithinBudget parent bias budget := by
  apply (withinBudget_iff_minimumRepair_le parent bias budget).2
  rw [acyclic_minimumRepair_zero parent bias hacyclic]
  exact Nat.zero_le budget

/-- An odd signed triangle has no simultaneous Boolean solution. -/
theorem odd_triangle_inconsistent (a b c p q r : Bool)
    (ha : a = Bool.xor b p) (hb : b = Bool.xor c q)
    (hc : c = Bool.xor a r)
    (hodd : Bool.xor (Bool.xor p q) r = true) : False := by
  revert a b c p q r
  decide

theorem odd_triangle_not_repairable [DecidableEq V]
    (parent : V → Option V) (bias : V → Bool) (u v w : V)
    (hu : parent u = some v) (hv : parent v = some w)
    (hw : parent w = some u)
    (hodd : Bool.xor (Bool.xor (bias u) (bias v)) (bias w) = true) :
    ¬ Repairable parent bias ∅ := by
  rintro ⟨values, state, hs⟩
  apply odd_triangle_inconsistent (state u) (state v) (state w)
    (bias u) (bias v) (bias w) _ _ _ hodd
  · simpa [Satisfies, hu] using hs u
  · simpa [Satisfies, hv] using hs v
  · simpa [Satisfies, hw] using hs w

/-- Every successful intervention must touch an inconsistent triangle itself. -/
theorem odd_triangle_needs_clamp [DecidableEq V]
    (parent : V → Option V) (bias : V → Bool) (u v w : V)
    (hu : parent u = some v) (hv : parent v = some w)
    (hw : parent w = some u)
    (hodd : Bool.xor (Bool.xor (bias u) (bias v)) (bias w) = true)
    (clamps : Finset V) (values state : V → Bool)
    (hs : Satisfies parent bias clamps values state) :
    u ∈ clamps ∨ v ∈ clamps ∨ w ∈ clamps := by
  by_contra h
  push_neg at h
  apply odd_triangle_inconsistent (state u) (state v) (state w)
    (bias u) (bias v) (bias w) _ _ _ hodd
  · simpa [Satisfies, h.1, hu] using hs u
  · simpa [Satisfies, h.2.1, hv] using hs v
  · simpa [Satisfies, h.2.2, hw] using hs w

theorem odd_triangle_minimumRepair_pos [Fintype V] [DecidableEq V]
    (parent : V → Option V) (bias : V → Bool) (u v w : V)
    (hu : parent u = some v) (hv : parent v = some w)
    (hw : parent w = some u)
    (hodd : Bool.xor (Bool.xor (bias u) (bias v)) (bias w) = true) :
    1 ≤ minimumRepair parent bias := by
  apply Nat.one_le_iff_ne_zero.mpr
  intro hz
  exact odd_triangle_not_repairable parent bias u v w hu hv hw hodd
    ((minimumRepair_eq_zero_iff parent bias).1 hz)

end TongWorld.InterventionRepair
