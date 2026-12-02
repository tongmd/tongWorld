import TongWorld.GeneralGraphSelection
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Independence applies to the disjoint vertex blocks of the witness events. -/
namespace TongWorld.TemporalSelection
open scoped BigOperators
open TongWorld.InterventionRepair

private def pins {V A : Type*} (s : Finset V) (a x : V → A) : Prop :=
  ∀ v ∈ s, x v = a v

private noncomputable def eventMass {X : Type*} [Fintype X]
    (p : X → ℝ) (E : X → Prop) : ℝ := by
  classical
  exact ∑ x, if E x then p x else 0

private theorem eventMass_compl {X : Type*} [Fintype X] (p : X → ℝ)
    (E : X → Prop) (hs : ∑ x, p x = 1) :
    eventMass p (fun x => ¬ E x) = 1 - eventMass p E := by
  classical
  unfold eventMass
  rw [← hs, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by by_cases hx : E x <;> simp [hx]

private theorem eventMass_mono {X : Type*} [Fintype X] (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) {E F : X → Prop} (h : ∀ x, E x → F x) :
    eventMass p E ≤ eventMass p F := by
  classical
  apply Finset.sum_le_sum
  intro x _
  by_cases he : E x
  · simp [eventMass, he, h x he]
  · by_cases hf : F x <;> simp [he, hf, hp x]

private theorem disjoint_avoid_pins_aux {V A I : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (p : V → A → ℝ) (hp : ∀ v, ∑ a, p v a = 1)
    (s : I → Finset V) (a : I → V → A) (T : Finset I)
    (hT : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (s i) (s j))
    (S : Finset V) (b : V → A) (hS : ∀ i ∈ T, Disjoint S (s i)) :
    eventMass (productMass p) (fun x => pins S b x ∧ ∀ i ∈ T, ¬ pins (s i) (a i) x) =
      (∏ v ∈ S, p v (b v)) * ∏ i ∈ T, (1 - ∏ v ∈ s i, p v (a i v)) := by
  classical
  induction T using Finset.induction_on generalizing S b with
  | empty =>
    simpa [eventMass, pins] using productMass_cylinder p hp S b
  | @insert i T hi ih =>
    have hit : ∀ j ∈ T, Disjoint (s i) (s j) := fun j hj =>
      hT i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun e => hi (e ▸ hj))
    have hSt : ∀ j ∈ T, Disjoint S (s j) := fun j hj => hS j (Finset.mem_insert_of_mem hj)
    have hSi := hS i (Finset.mem_insert_self _ _)
    have hT' : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → Disjoint (s j) (s k) :=
      fun j hj k hk => hT j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    let b' : V → A := fun v => if v ∈ S then b v else a i v
    have hmerge (x : V → A) : pins (S ∪ s i) b' x ↔ pins S b x ∧ pins (s i) (a i) x := by
      have hh v (hv : v ∈ s i) : v ∉ S :=
        fun hv' => Finset.disjoint_left.mp hSi hv' hv
      constructor
      · intro h
        exact ⟨fun v hv => by simpa [b', hv] using h v (Finset.mem_union_left _ hv),
          fun v hv => by simpa [b', hh v hv] using h v (Finset.mem_union_right _ hv)⟩
      · rintro ⟨h₁, h₂⟩ v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · simpa [b', hv] using h₁ v hv
        · simpa [b', hh v hv] using h₂ v hv
    have hprod : (∏ v ∈ S ∪ s i, p v (b' v)) =
        (∏ v ∈ S, p v (b v)) * ∏ v ∈ s i, p v (a i v) := by
      rw [Finset.prod_union hSi]
      congr 1
      · exact Finset.prod_congr rfl fun v hv => by simp [b', hv]
      · exact Finset.prod_congr rfl fun v hv => by
          have hn : v ∉ S := fun hv' => Finset.disjoint_left.mp hSi hv' hv
          simp [b', hn]
    have hsplit :
        eventMass (productMass p)
          (fun x => pins S b x ∧ ∀ j ∈ insert i T, ¬ pins (s j) (a j) x) =
        eventMass (productMass p) (fun x => pins S b x ∧ ∀ j ∈ T, ¬ pins (s j) (a j) x) -
        eventMass (productMass p)
          (fun x => pins (S ∪ s i) b' x ∧ ∀ j ∈ T, ¬ pins (s j) (a j) x) := by
      unfold eventMass
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp only [Finset.forall_mem_insert, hmerge]
      by_cases h₁ : pins S b x <;> by_cases h₂ : pins (s i) (a i) x <;>
        by_cases h₃ : ∀ j ∈ T, ¬ pins (s j) (a j) x <;> simp [h₁, h₂, h₃]
    rw [hsplit, ih hT' S b hSt, ih hT' (S ∪ s i) b'
      (fun j hj => Finset.disjoint_union_left.mpr ⟨hSt j hj, hit j hj⟩),
      hprod, Finset.prod_insert hi]
    ring

/-- Exact complement-product law for fixed cylinders with disjoint support. -/
theorem disjoint_cylinders_avoid_mass {V A I : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (p : V → A → ℝ) (hp : ∀ v, ∑ a, p v a = 1)
    (s : I → Finset V) (a : I → V → A) (b : V → A) (T : Finset I)
    (hT : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (s i) (s j)) :
    (∑ x : V → A, if (∀ i ∈ T, ¬ ∀ v ∈ s i, x v = a i v)
      then productMass p x else 0) = ∏ i ∈ T, (1 - ∏ v ∈ s i, p v (a i v)) := by
  classical
  simpa [eventMass, pins] using
    disjoint_avoid_pins_aux p hp s a T hT ∅ b (fun _ _ => by simp)

structure DirectedTriangle {V : Type*} (edge : V → V → Prop) where
  a : V
  b : V
  c : V
  ab : edge a b
  bc : edge b c
  ca : edge c a
  distinct_ab : a ≠ b
  distinct_bc : b ≠ c
  distinct_ca : c ≠ a

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {edge : V → V → Prop}

def DirectedTriangle.vertices (t : DirectedTriangle edge) : Finset V :=
  {t.a, t.b, t.c}

omit [Fintype V] [Nonempty V] in
private theorem triangle_pins_bad (t : DirectedTriangle edge) (x : Trial V)
    (hx : triangleCylinder t.a t.b t.c x) :
    ¬ Repairable (trialParent edge x) (trialBias x) ∅ := by
  have ha : x t.a = (t.c, true) := by simpa [triangleDraw] using hx t.a (by simp)
  have hb : x t.b = (t.a, true) := by
    simpa [triangleDraw, Ne.symm t.distinct_ab] using hx t.b (by simp)
  have hc : x t.c = (t.b, true) := by
    simpa [triangleDraw, t.distinct_ca, Ne.symm t.distinct_bc] using hx t.c (by simp)
  apply odd_triangle_not_repairable _ _ t.a t.c t.b
  · simp [trialParent, ha, t.ca]
  · simp [trialParent, hc, t.bc]
  · simp [trialParent, hb, t.ab]
  · simp [trialBias, ha, hb, hc]

/-- The equations on a triangle may use an outside parent's assigned value.
The event asks for a state meeting every equation at the specified vertices. -/
def trianglesSolvable {m : ℕ} (t : Fin m → DirectedTriangle edge) (x : Trial V) : Prop :=
  ∃ state : V → Bool, ∀ i v, v ∈ (t i).vertices →
    state v = match trialParent edge x v with
      | none => trialBias x v
      | some u => Bool.xor (state u) (trialBias x v)

noncomputable instance {m : ℕ} (t : Fin m → DirectedTriangle edge) :
    DecidablePred (trianglesSolvable t) := Classical.decPred _

omit [Fintype V] [Nonempty V] in
private theorem triangle_pins_prevent_solvability {m : ℕ} (t : Fin m → DirectedTriangle edge)
    (x : Trial V) (i : Fin m) (hx : triangleCylinder (t i).a (t i).b (t i).c x) :
    ¬ trianglesSolvable t x := by
  rintro ⟨state, hs⟩
  let j := t i
  change triangleCylinder j.a j.b j.c x at hx
  have ha : x j.a = (j.c, true) := by simpa [j, triangleDraw] using hx j.a (by simp)
  have hb : x j.b = (j.a, true) := by
    simpa [triangleDraw, Ne.symm j.distinct_ab] using hx j.b (by simp)
  have hc : x j.c = (j.b, true) := by
    change ∀ v ∈ ({j.a, j.b, j.c} : Finset V), x v = triangleDraw j.a j.b j.c v at hx
    simpa [triangleDraw, j.distinct_ca, Ne.symm j.distinct_bc] using hx j.c (by simp)
  apply odd_triangle_inconsistent (state j.a) (state j.c) (state j.b) true true true
  · simpa [trialParent, trialBias, ha, j.ca] using hs i j.a (by simp [DirectedTriangle.vertices, j])
  · simpa [trialParent, trialBias, hc, j.bc] using hs i j.c (by simp [DirectedTriangle.vertices, j])
  · simpa [trialParent, trialBias, hb, j.ab] using hs i j.b (by simp [DirectedTriangle.vertices, j])
  · decide

private theorem triangle_avoid_mass {m : ℕ} (t : Fin m → DirectedTriangle edge)
    (hd : ∀ i j, i ≠ j → Disjoint (t i).vertices (t j).vertices) :
    eventMass trialMass (fun x : Trial V =>
      ∀ i, ¬ triangleCylinder (t i).a (t i).b (t i).c x) =
      (1 - 1 / (8 * (Fintype.card V : ℝ) ^ 3)) ^ m := by
  classical
  have h := disjoint_cylinders_avoid_mass
    (fun (_ : V) (_ : LocalTrial V) => localTrialMass (V := V))
    (fun _ => localTrialMass_sum) (fun i => (t i).vertices)
    (fun i => triangleDraw (t i).a (t i).b (t i).c) (fun v => (v, false)) Finset.univ
    (fun i _ j _ hij => hd i j hij)
  have hc (i : Fin m) : (t i).vertices.card = 3 := by
    let j := t i
    simp [DirectedTriangle.vertices, j.distinct_ab, j.distinct_bc, Ne.symm j.distinct_ca, j]
  simp only [Finset.prod_const, hc, localTrialMass_cube, Finset.card_univ, Fintype.card_fin] at h
  simpa only [eventMass, trialMass, triangleCylinder, DirectedTriangle.vertices,
    Finset.mem_univ, true_implies] using h

theorem disjoint_triangles_solvable_bound {m : ℕ} (t : Fin m → DirectedTriangle edge)
    (hd : ∀ i j, i ≠ j → Disjoint (t i).vertices (t j).vertices) :
    (∑ x : Trial V, if trianglesSolvable t x then trialMass x else 0) ≤
      (1 - 1 / (8 * (Fintype.card V : ℝ) ^ 3)) ^ m := by
  classical
  rw [← triangle_avoid_mass t hd]
  exact eventMass_mono trialMass trialMass_nonneg fun x hx i hi =>
    triangle_pins_prevent_solvability t x i hi hx

theorem operationalSuccess_disjoint_triangles_bound {m : ℕ}
    (t : Fin m → DirectedTriangle edge)
    (hd : ∀ i j, i ≠ j → Disjoint (t i).vertices (t j).vertices)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1) :
    operationalSuccess edge q ≤
      1 - q 0 * (1 - (1 - 1 / (8 * (Fintype.card V : ℝ) ^ 3)) ^ m) := by
  classical
  let avoid := fun x : Trial V => ∀ i, ¬ triangleCylinder (t i).a (t i).b (t i).c x
  have h := weighted_bad_event_bound trialMass
    (fun x => budgetSuccess (Fintype.card V) q (trialRepair edge x))
    (fun x => ¬ avoid x) trialMass_nonneg trialMass_sum (1 - q 0)
    (fun x => budgetSuccess_le_one _ q hq hsum _)
    (fun x hx => budgetSuccess_le_one_sub_zero _ q hq hsum _
      (Nat.one_le_iff_ne_zero.mpr (fun hz => hx fun i hi =>
        triangle_pins_bad (t i) x hi ((minimumRepair_eq_zero_iff _ _).mp hz))))
  have hm : (∑ x : Trial V, if ¬ avoid x then trialMass x else 0) =
      eventMass trialMass (fun x => ¬ avoid x) := by
    unfold eventMass
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : avoid x <;> simp [hx]
  rw [hm, sub_sub_cancel, eventMass_compl _ _ trialMass_sum, triangle_avoid_mass t hd] at h
  exact h

end TongWorld.TemporalSelection
