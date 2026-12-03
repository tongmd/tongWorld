import TongWorld.JointLimitAndStratifiedHierarchy
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Graph-independent fixed-point bounds and exact models of computational crystallization. -/

namespace TongWorld.TemporalSelection

open scoped BigOperators
open Filter

section Memory

variable {V A : Type*}

def RespectsGraphGen (E : V → V → Prop) (F : V → (V → A) → A) : Prop :=
  ∀ v x y, (∀ u, E u v → x u = y u) → F v x = F v y

def IsFixedPointGen (F : V → (V → A) → A) (x : V → A) : Prop :=
  ∀ v, x v = F v x

def HasMultiStateMemory (E : V → V → Prop) (A : Type*) (m : ℕ) : Prop :=
  ∃ F : V → (V → A) → A, RespectsGraphGen E F ∧ Nonempty ((Fin m → A) ↪ {x // IsFixedPointGen F x})

theorem dag_unique_fixed_point_gen [Finite V] [Nonempty A] {E : V → V → Prop}
    {F : V → (V → A) → A} (h : DAG E) (hF : RespectsGraphGen E F) :
    ∃! x, IsFixedPointGen F x := by
  classical
  let wf := dag_wellFounded h
  let default : A := Classical.choice ‹Nonempty A›
  let step (v : V) (prev : ∀ u, E u v → A) :=
    F v (fun u => if hu : E u v then prev u hu else default)
  let x := wf.fix step
  have hx : IsFixedPointGen F x := by
    intro v
    change wf.fix step v = F v x
    rw [WellFounded.fix_eq]
    exact hF v _ _ (fun u hu => by simp [step, hu, x])
  refine ⟨x, hx, fun y hy => funext fun v => ?_⟩
  induction v using wf.induction with
  | h v ih => exact (hy v).trans ((hF v y x ih).trans (hx v).symm)

variable [Fintype V] [DecidableEq V]

noncomputable def fixedPointFintype [Fintype A] (F : V → (V → A) → A) :
    Fintype {x // IsFixedPointGen F x} := by
  classical
  exact Subtype.fintype _

theorem fixedPoint_restriction_injective {E : V → V → Prop} {S : Finset V}
    {F : V → (V → A) → A} (hS : IsFeedbackVertexSet E S) (hF : RespectsGraphGen E F) :
    Function.Injective (fun (x : {x // IsFixedPointGen F x}) (v : S) => x.1 v) := by
  intro x y he
  apply Subtype.ext
  apply funext
  intro v
  induction v using (dag_wellFounded hS).induction with
  | h v ih =>
    by_cases hv : v ∈ S
    · exact congrFun he ⟨v, hv⟩
    · exact (x.2 v).trans ((hF v _ _ (fun u hu => ih u ⟨hu, hv⟩)).trans (y.2 v).symm)

theorem fvs_bounds_fixed_points_gen [Fintype A] {E : V → V → Prop} {S : Finset V}
    {F : V → (V → A) → A} (hS : IsFeedbackVertexSet E S) (hF : RespectsGraphGen E F) :
    @Fintype.card _ (fixedPointFintype F) ≤ Fintype.card A ^ S.card := by
  letI := fixedPointFintype F
  simpa [Fintype.card_fun] using
    Fintype.card_le_of_injective _ (fixedPoint_restriction_injective hS hF)

theorem multistate_memory_requires_fvs [Fintype A] {E : V → V → Prop} {m : ℕ}
    (hq : 2 ≤ Fintype.card A) (hm : HasMultiStateMemory E A m)
    (S : Finset V) (hS : IsFeedbackVertexSet E S) : m ≤ S.card := by
  classical
  obtain ⟨F, hF, ⟨f⟩⟩ := hm
  letI := fixedPointFintype F
  have h := (Fintype.card_le_of_injective f f.injective).trans (fvs_bounds_fixed_points_gen hS hF)
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact (pow_right_strictMono₀ (by omega : 1 < Fintype.card A)).le_iff_le.mp h

omit [Fintype V] [DecidableEq V] in
theorem feedback_blocks_multistate_memory [Nonempty A] {E : V → V → Prop} {m : ℕ}
    (B : Fin m → FeedbackBlock E)
    (hd : ∀ i j, i ≠ j → Disjoint (B i).carrier (B j).carrier) :
    HasMultiStateMemory E A m := by
  classical
  let default : A := Classical.choice ‹Nonempty A›
  let index (v : V) : Option (Fin m) :=
    if h : ∃ i, v ∈ (B i).carrier then some (Classical.choose h) else none
  have index_eq (i : Fin m) (v : V) (hv : v ∈ (B i).carrier) : index v = some i := by
    have h : ∃ j, v ∈ (B j).carrier := ⟨i, hv⟩
    have he : Classical.choose h = i := by
      by_contra hn
      exact Set.disjoint_left.mp (hd _ _ hn) (Classical.choose_spec h) hv
    simp [index, h, he]
  let parent (v : V) (h : ∃ i, v ∈ (B i).carrier) :=
    Classical.choose ((B (Classical.choose h)).predecessor v (Classical.choose_spec h))
  let F (v : V) (x : V → A) :=
    if h : ∃ i, v ∈ (B i).carrier then x (parent v h) else default
  let state (bits : Fin m → A) (v : V) := (index v).elim default bits
  have hf (bits : Fin m → A) : IsFixedPointGen F (state bits) := by
    intro v
    by_cases h : ∃ i, v ∈ (B i).carrier
    · have hp := Classical.choose_spec
          ((B (Classical.choose h)).predecessor v (Classical.choose_spec h))
      simp only [F, dif_pos h, state]
      rw [index_eq _ _ (Classical.choose_spec h), index_eq _ _ hp.1]
    · simp [state, index, F, h]
  refine ⟨F, ?_, ⟨⟨fun b => ⟨state b, hf b⟩, ?_⟩⟩⟩
  · intro v x y hxy
    by_cases h : ∃ i, v ∈ (B i).carrier
    · simpa only [F, dif_pos h] using
        hxy (parent v h) (Classical.choose_spec
          ((B (Classical.choose h)).predecessor v (Classical.choose_spec h))).2
    · simp [F, h]
  · intro x y he
    funext i
    obtain ⟨v, hv⟩ := (B i).nonempty
    simpa [state, index_eq i v hv] using congrFun (congrArg Subtype.val he) v

omit [Fintype V] in
theorem disjoint_cycles_multistate_memory [Nonempty A] {E : V → V → Prop} {m : ℕ}
    (h : Nonempty (CyclePacking E m)) : HasMultiStateMemory E A m := by
  classical
  obtain ⟨C⟩ := h
  choose B hB using fun i => simple_cycle_feedback_block (C.cycle i)
  apply feedback_blocks_multistate_memory B
  intro i j hij
  rw [hB i, hB j]
  exact Set.disjoint_left.mpr fun v hi hj =>
    Finset.disjoint_left.mp (C.disjoint i j hij)
      (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)

end Memory


section Wiring

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def graphEdges (E : V → V → Prop) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun p => E p.1 p.2)

noncomputable def edgeCount (E : V → V → Prop) : ℕ := (graphEdges E).card

omit [DecidableEq V] in
@[simp] theorem mem_graphEdges {E : V → V → Prop} {u v : V} :
    (u, v) ∈ graphEdges E ↔ E u v := by
  classical
  simp [graphEdges]

private def deleteVertex (E : V → V → Prop) (a : V) (u v : V) : Prop :=
  E u v ∧ u ≠ a ∧ v ≠ a

omit [Fintype V] in
private theorem fvs_deleteVertex {E : V → V → Prop} {S : Finset V} {a : V}
    (hS : IsFeedbackVertexSet (deleteVertex E a) S) :
    IsFeedbackVertexSet E (insert a S) := by
  intro v hv
  have target {x y : V} (h : Relation.TransGen (fun u v => E u v ∧ v ∉ insert a S) x y) :
      y ≠ a := by
    cases h with
    | single h => exact fun e => h.2 (by simp [e])
    | tail _ h => exact fun e => h.2 (by simp [e])
  have lift {x y : V} (hx : x ≠ a)
      (h : Relation.TransGen (fun u v => E u v ∧ v ∉ insert a S) x y) :
      Relation.TransGen (fun u v => deleteVertex E a u v ∧ v ∉ S) x y := by
    induction h with
    | single h => exact .single ⟨⟨h.1, hx, fun e => h.2 (by simp [e])⟩,
        fun hs => h.2 (Finset.mem_insert_of_mem hs)⟩
    | tail h k ih => exact ih.tail ⟨⟨k.1, target h, fun e => k.2 (by simp [e])⟩,
        fun hs => k.2 (Finset.mem_insert_of_mem hs)⟩
  exact hS v (lift (target hv) hv)

private theorem incident_edges_bound {E : V → V → Prop} {a : V}
    (T : Finset (V × V))
    (hT : ∀ p ∈ T, E p.1 p.2 ∧ (p.1 = a ∨ p.2 = a)) :
    edgeCount (deleteVertex E a) + T.card ≤ edgeCount E := by
  classical
  have hd : Disjoint (graphEdges (deleteVertex E a)) T := by
    apply Finset.disjoint_left.mpr
    rintro ⟨u, v⟩ hp hq
    have h := mem_graphEdges.mp hp
    exact (hT _ hq).2.elim h.2.1 h.2.2
  rw [edgeCount, edgeCount, ← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  rintro ⟨u,v⟩ hp
  exact mem_graphEdges.mpr ((Finset.mem_union.mp hp).elim
    (fun h => (mem_graphEdges.mp h).1) (fun h => (hT _ h).1))

omit [Fintype V] [DecidableEq V] in
private theorem cycle_through_edge {E : V → V → Prop} {a b : V}
    (hab : E a b) (hba : Reaches E b a) :
    Relation.TransGen E a a :=
  (.single hab : Relation.TransGen E a b).trans_left hba

omit [Fintype V] [DecidableEq V] in
private theorem cycle_two_incident {E : V → V → Prop} {a : V}
    (h : Relation.TransGen E a a) :
    ∃ u w, E u a ∧ E a w ∧ Reaches E w a := by
  have incoming {b : V} (h : Relation.TransGen E a b) : ∃ u, E u b := by
    cases h with
    | single he => exact ⟨a, he⟩
    | tail _ he => exact ⟨_, he⟩
  have outgoing {b : V} (h : Relation.TransGen E a b) : ∃ w, E a w ∧ Reaches E w b := by
    induction h with
    | single he => exact ⟨_, he, .refl⟩
    | tail _ he ih => obtain ⟨w, hw, hr⟩ := ih; exact ⟨w, hw, hr.tail he⟩
  obtain ⟨u, hu⟩ := incoming h
  obtain ⟨w, hw, hr⟩ := outgoing h
  exact ⟨u, w, hu, hw, hr⟩

theorem loopless_fvs_two_edges_per_bit (m : ℕ) (E : V → V → Prop) (hirr : Irreflexive E)
    (hmin : ∀ S, IsFeedbackVertexSet E S → m ≤ S.card) : 2*m ≤ edgeCount E := by
  classical
  induction m generalizing E with
  | zero => simp
  | succ m ih =>
    have hnot : ¬ DAG E := fun h => by
      have := hmin ∅ (fun v hv => h v (hv.mono fun _ _ he => he.1))
      simp at this
    unfold DAG at hnot
    push_neg at hnot
    obtain ⟨a, ha⟩ := hnot
    obtain ⟨u, w, hu, hw, _⟩ := cycle_two_incident ha
    have hne : (u, a) ≠ (a, w) := fun h => hirr a ((Prod.mk.inj h).1 ▸ hu)
    have hcount := incident_edges_bound (E := E) (a := a) {(u,a), (a,w)} (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨hu, Or.inr rfl⟩
      · exact ⟨hw, Or.inl rfl⟩)
    have hrest := ih (deleteVertex E a) (fun v h => hirr v h.1) (by
      intro S hS
      have h := hmin (insert a S) (fvs_deleteVertex hS)
      have := Finset.card_insert_le a S
      omega)
    simp [hne] at hcount
    omega

theorem loopless_wiring_cost_lower_bound {A : Type*} [Fintype A] {m : ℕ}
    {E : V → V → Prop} (hirr : Irreflexive E)
    (hq : 2 ≤ Fintype.card A) (hm : HasMultiStateMemory E A m) :
    2*m ≤ edgeCount E :=
  loopless_fvs_two_edges_per_bit m E hirr (multistate_memory_requires_fvs hq hm)

/-- A labelled disjoint union of latches has a symmetric adjacency relation and
at most one neighbor per vertex. The edge count fixes the number of latches. -/
def DisjointLatches (E : V → V → Prop) (m : ℕ) : Prop :=
  Symmetric E ∧ (∀ a b c, E a b → E a c → b = c) ∧ edgeCount E = 2*m

private theorem no_three_incident {E : V → V → Prop} {m : ℕ}
    (hirr : Irreflexive E) (hmin : ∀ S, IsFeedbackVertexSet E S → m+1 ≤ S.card)
    (hex : edgeCount E = 2*(m+1)) (a : V) :
    ∀ (p q r : V × V), p ≠ q → p ≠ r → q ≠ r →
      (∀ t ∈ ({p,q,r} : Finset _), E t.1 t.2 ∧ (t.1 = a ∨ t.2 = a)) → False := by
  intro p q r hpq hpr hqr h
  have hc := incident_edges_bound _ h
  have hl := loopless_fvs_two_edges_per_bit m (deleteVertex E a) (fun v h => hirr v h.1)
    (fun S hS => by
      have := hmin _ (fvs_deleteVertex hS)
      have := Finset.card_insert_le a S
      omega)
  simp [hpq, hpr, hqr] at hc
  omega

private theorem unique_neighbor_of_latch {E : V → V → Prop} {m : ℕ}
    (hirr : Irreflexive E) (hmin : ∀ S, IsFeedbackVertexSet E S → m+1 ≤ S.card)
    (hex : edgeCount E = 2*(m+1)) {a b : V} (hab : E a b) (hba : E b a) :
    (∀ c, E a c → c = b) ∧ (∀ c, E c a → c = b) := by
  have hne : a ≠ b := fun e => hirr a (e ▸ hab)
  constructor
  · intro c hac
    by_contra hcb
    apply no_three_incident hirr hmin hex a (a,b) (b,a) (a,c)
      (by simp [hne]) (by simp [Ne.symm hcb]) (by simp [Ne.symm hne])
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨hab, Or.inl rfl⟩
    · exact ⟨hba, Or.inr rfl⟩
    · exact ⟨hac, Or.inl rfl⟩
  · intro c hca
    by_contra hcb
    apply no_three_incident hirr hmin hex a (a,b) (b,a) (c,a)
      (by simp [hne]) (by simp [Ne.symm hne]) (by simp [Ne.symm hcb])
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨hab, Or.inl rfl⟩
    · exact ⟨hba, Or.inr rfl⟩
    · exact ⟨hca, Or.inr rfl⟩

theorem loopless_wiring_cost_exact_characterization (m : ℕ) (E : V → V → Prop)
    (hirr : Irreflexive E) (hmin : ∀ S, IsFeedbackVertexSet E S → m ≤ S.card) :
    edgeCount E = 2*m ↔ DisjointLatches E m := by
  classical
  refine ⟨?_, fun h => h.2.2⟩
  intro hex
  induction m generalizing E with
  | zero =>
    have hnil : graphEdges E = ∅ := Finset.card_eq_zero.mp (by simpa [edgeCount] using hex)
    have hno (a b : V) (h : E a b) : False := by
      have := mem_graphEdges.mpr h
      rw [hnil] at this
      exact Finset.not_mem_empty _ this
    exact ⟨fun _ _ h => (hno _ _ h).elim, fun _ _ _ h _ => (hno _ _ h).elim, hex⟩
  | succ m ih =>
    have hnot : ¬ DAG E := fun h => by
      have := hmin ∅ (fun v hv => h v (hv.mono fun _ _ he => he.1))
      simp at this
    unfold DAG at hnot
    push_neg at hnot
    obtain ⟨a, ha⟩ := hnot
    obtain ⟨u,w,hu,hw,hwa⟩ := cycle_two_incident ha
    let R := deleteVertex E a
    have hR : Irreflexive R := fun v h => hirr v h.1
    have hminR : ∀ S, IsFeedbackVertexSet R S → m ≤ S.card := fun S hS => by
      have := hmin _ (fvs_deleteVertex hS)
      have := Finset.card_insert_le a S
      omega
    have hne : (u,a) ≠ (a,w) := fun h => hirr a ((Prod.mk.inj h).1 ▸ hu)
    have hcount := incident_edges_bound (E := E) (a := a) {(u,a),(a,w)} (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨hu, Or.inr rfl⟩
      · exact ⟨hw, Or.inl rfl⟩)
    have hlow := loopless_fvs_two_edges_per_bit m R hR hminR
    change edgeCount R + _ ≤ _ at hcount
    simp [hne] at hcount
    obtain ⟨hsym,huniq,_⟩ := ih R hR hminR (by omega)
    have hwa' : E w a := by
      apply Classical.byContradiction
      intro hn
      have hne' : w ≠ a := fun e => hirr a (e ▸ hw)
      have hpath : Relation.TransGen E w a :=
        (Relation.reflTransGen_iff_eq_or_transGen.mp hwa).resolve_left hne'.symm
      have hout {x : V} (h : Relation.TransGen E w x) : ∃ b, E w b := by
        induction h with
        | single he => exact ⟨_,he⟩
        | tail _ _ ih => exact ih
      obtain ⟨b,hwb⟩ := hout hpath
      have hba : b ≠ a := fun h => hn (h ▸ hwb)
      have hwb' : w ≠ b := fun h => hirr w (h ▸ hwb)
      have hbw := (hsym (show R w b from ⟨hwb,hne',hba⟩)).1
      apply no_three_incident hirr hmin hex w (a,w) (w,b) (b,w)
        (by simp [Ne.symm hne']) (by simp [Ne.symm hba]) (by simp [hwb'])
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨hw, Or.inr rfl⟩
      · exact ⟨hwb, Or.inl rfl⟩
      · exact ⟨hbw, Or.inr rfl⟩
    have han := unique_neighbor_of_latch hirr hmin hex hw hwa'
    have hwn := unique_neighbor_of_latch hirr hmin hex hwa' hw
    have hs : Symmetric E := by
      intro x y hxy
      by_cases hx : x = a
      · subst x
        rwa [han.1 y hxy]
      by_cases hy : y = a
      · subst y
        rwa [han.2 x hxy]
      exact (hsym (show R x y from ⟨hxy,hx,hy⟩)).1
    refine ⟨hs, fun x y z hxy hxz => ?_, hex⟩
    by_cases hx : x = a
    · subst x
      exact (han.1 y hxy).trans (han.1 z hxz).symm
    by_cases hw' : x = w
    · subst x
      exact (hwn.1 y hxy).trans (hwn.1 z hxz).symm
    have hy : y ≠ a := fun e => hw' (han.2 x (e ▸ hxy))
    have hz : z ≠ a := fun e => hw' (han.2 x (e ▸ hxz))
    exact huniq x y z ⟨hxy,hx,hy⟩ ⟨hxz,hx,hz⟩

theorem loopless_wiring_cost_crystallization {A : Type*} [Fintype A] {m : ℕ}
    {E : V → V → Prop} (hirr : Irreflexive E)
    (hq : 2 ≤ Fintype.card A) (hm : HasMultiStateMemory E A m) :
    2*m ≤ edgeCount E ∧ (edgeCount E = 2*m ↔ DisjointLatches E m) :=
  ⟨loopless_wiring_cost_lower_bound hirr hq hm,
    loopless_wiring_cost_exact_characterization m E hirr (multistate_memory_requires_fvs hq hm)⟩


theorem loopless_wiring_minimum_exists {A : Type*} [Nonempty A] (m : ℕ)
    (hm : 2*m ≤ Fintype.card V) :
    ∃ E : V → V → Prop, Irreflexive E ∧ HasMultiStateMemory E A m ∧ edgeCount E = 2*m := by
  classical
  obtain ⟨f⟩ : Nonempty ((Fin m × Bool) ↪ V) := Function.Embedding.nonempty_of_card_le (by
    simpa [Fintype.card_prod, mul_comm] using hm)
  let φ (p : Fin m × Bool) := (f p, f (p.1, !p.2))
  let E (u v : V) := ∃ p, φ p = (u,v)
  have hφ : Function.Injective φ := fun p q h => f.injective (congrArg Prod.fst h)
  have hirr : Irreflexive E := by
    rintro v ⟨⟨i,b⟩,h⟩
    have hfb : f (i,b) = f (i,!b) := (congrArg Prod.fst h).trans (congrArg Prod.snd h).symm
    have hb := congrArg Prod.snd (f.injective hfb)
    cases b <;> contradiction
  have hc : graphEdges E = Finset.univ.image φ := by
    ext ⟨u,v⟩
    simp [E, Finset.mem_image]
  refine ⟨E, hirr, ?_, ?_⟩
  · let B (i : Fin m) : FeedbackBlock E :=
      { carrier := Set.range (fun b => f (i,b))
        nonempty := ⟨f (i,false),false,rfl⟩
        predecessor := by
          rintro _ ⟨b,rfl⟩
          exact ⟨f (i,!b),⟨!b,rfl⟩,⟨(i,!b),by simp [φ]⟩⟩ }
    apply feedback_blocks_multistate_memory B
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha⟩ ⟨b,hb⟩
    exact hij (congrArg Prod.fst (f.injective (ha.trans hb.symm)))
  · rw [edgeCount, hc, Finset.card_image_of_injective _ hφ]
    simp [Fintype.card_prod, mul_comm]

open scoped Classical in
/-- A positive-temperature finite prior is supported on the memory-feasible
worlds. Its ground states must have positive total prior mass. -/
theorem wiring_cost_crystallization_selection {A : Type*} [Fintype A]
    {Ω : Type*} [Fintype Ω] (E : Ω → V → V → Prop)
    {m : ℕ} (hq : 2 ≤ Fintype.card A) (hirr : ∀ w, Irreflexive (E w))
    (hmem : ∀ w, HasMultiStateMemory (E w) A m)
    (μ : Ω → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (hG : 0 < priorMass μ (fun w => DisjointLatches (E w) m)) :
    (∀ w, DisjointLatches (E w) m ↔ γ*(edgeCount (E w) : ℝ) = γ*(2*m)) ∧
    Tendsto (fun β : ℝ =>
      (∑ w, if DisjointLatches (E w) m then μ w * Real.exp (-β*γ*edgeCount (E w)) else 0) /
      (∑ w, μ w * Real.exp (-β*γ*edgeCount (E w)))) atTop (nhds 1) := by
  classical
  let good (w : Ω) := DisjointLatches (E w) m
  let gap (w : Ω) : ℝ := γ*((edgeCount (E w) : ℝ) - (2*m : ℕ))
  have heq (w : Ω) : good w ↔ edgeCount (E w) = 2*m :=
    (loopless_wiring_cost_crystallization (hirr w) hq (hmem w)).2.symm
  have hg0 (w : Ω) (h : good w) : gap w = 0 := by
    simp [gap, (heq w).mp h]
  have hgp (w : Ω) (h : ¬ good w) : 0 < gap w := by
    have hl := loopless_wiring_cost_lower_bound (hirr w) hq (hmem w)
    have hn : 2*m < edgeCount (E w) := lt_of_le_of_ne hl (Ne.symm (mt (heq w).mpr h))
    exact mul_pos hγ (sub_pos.mpr (by exact_mod_cast hn))
  have hc (w : Ω) : good w ↔ γ*(edgeCount (E w) : ℝ) = γ*(2*m) := by
    rw [heq w]
    constructor
    · intro h
      exact congrArg (γ * ·) (by exact_mod_cast h)
    · intro h
      have hr := (mul_right_inj' hγ.ne').mp h
      exact_mod_cast hr
  refine ⟨hc, ?_⟩
  have hs (w : Ω) :
      Tendsto (fun β : ℝ => μ w * Real.exp (-β * gap w)) atTop
        (nhds (if good w then μ w else 0)) := by
    by_cases h : good w
    · simp [hg0 w h, h]
    · have ht : Tendsto (fun β : ℝ => -β * gap w) atTop atBot := by
        apply tendsto_atBot.2
        intro b
        filter_upwards [eventually_ge_atTop (-b / gap w)] with β hβ
        have hh := (div_le_iff₀ (hgp w h)).mp hβ
        linarith
      simpa [h] using (Real.tendsto_exp_atBot.comp ht).const_mul (μ w)
  have hsum := tendsto_finset_sum (Finset.univ : Finset Ω) (fun w _ => hs w)
  have hpos : (∑ w, if good w then μ w else 0) ≠ 0 := hG.ne'
  have ht := (tendsto_const_nhds (x := ∑ w, if good w then μ w else 0)).div hsum hpos
  rw [div_self hpos] at ht
  apply ht.congr'
  refine Eventually.of_forall fun β => ?_
  symm
  change (∑ w, if good w then μ w * Real.exp (-β*γ*edgeCount (E w)) else 0) /
    (∑ w, μ w * Real.exp (-β*γ*edgeCount (E w))) =
    (∑ w, if good w then μ w else 0) / (∑ w, μ w * Real.exp (-β * gap w))
  have he (w : Ω) : Real.exp (-β*γ*edgeCount (E w)) =
      Real.exp (-β*γ*(2*m : ℕ)) * Real.exp (-β * gap w) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [gap]
    ring
  have hnum : (∑ w, if good w then μ w * Real.exp (-β*γ*edgeCount (E w)) else 0) =
      Real.exp (-β*γ*(2*m : ℕ)) * (∑ w, if good w then μ w else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : good w
    · rw [if_pos h, if_pos h, he, hg0 w h]
      simp [mul_comm]
    · simp [h]
  have hden : (∑ w, μ w * Real.exp (-β*γ*edgeCount (E w))) =
      Real.exp (-β*γ*(2*m : ℕ)) * (∑ w, μ w * Real.exp (-β * gap w)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [he]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

end Wiring


section Pareto

variable {V : Type*} [Fintype V]

noncomputable def sccFiberSize (E : V → V → Prop) (a : SCCQuotient E) : ℕ := by
  classical
  exact Fintype.card {v : V // Quotient.mk (sccSetoid E) v = a}

theorem universal_pareto_depth_envelope (E : V → V → Prop) (g : ℕ)
    (hsize : ∀ a, 1 < sccFiberSize E a → g ≤ sccFiberSize E a) :
    letI := sccQuotientFintype E
    let k := (Finset.univ.filter fun a : SCCQuotient E => 1 < sccFiberSize E a).card
    Fintype.card (SCCQuotient E) ≤ Fintype.card V - (g-1)*k := by
  classical
  letI := sccQuotientFintype E
  let f := Quotient.mk (sccSetoid E)
  letI (a : SCCQuotient E) : Fintype {v : V // f v = a} := Subtype.fintype _
  have hsum : ∑ a : SCCQuotient E, sccFiberSize E a = Fintype.card V := by
    have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
    rw [Fintype.card_sigma] at hc
    exact hc
  have hnonempty (a : SCCQuotient E) : 1 ≤ sccFiberSize E a := by
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective a
    haveI : Nonempty {x : V // f x = f v} := ⟨⟨v,rfl⟩⟩
    exact Fintype.card_pos
  have he : ∑ a : SCCQuotient E, (1 + if 1 < sccFiberSize E a then g-1 else 0) ≤
      ∑ a : SCCQuotient E, sccFiberSize E a := by
    apply Finset.sum_le_sum
    intro a _
    have hn := hnonempty a
    by_cases h : 1 < sccFiberSize E a
    · have := hsize a h
      simp only [if_pos h]
      omega
    · simpa [h] using hn
  rw [hsum, Finset.sum_add_distrib, ← Finset.sum_filter] at he
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_one] at he
  dsimp only
  rw [mul_comm (g-1)]
  omega



theorem universal_pareto_depth_equality (E : V → V → Prop) {g : ℕ} (hg : 2 ≤ g)
    (hsize : ∀ a, 1 < sccFiberSize E a → g ≤ sccFiberSize E a) :
    let k := (Finset.univ.filter fun a : SCCQuotient E => 1 < sccFiberSize E a).card
    Fintype.card (SCCQuotient E) + (g-1)*k = Fintype.card V ↔
      ∀ a, 1 < sccFiberSize E a → sccFiberSize E a = g := by
  classical
  let f := Quotient.mk (sccSetoid E)
  letI (a : SCCQuotient E) : Fintype {v : V // f v = a} := Subtype.fintype _
  let A := SCCQuotient E
  let C (a : A) := sccFiberSize E a
  let count := (Finset.univ.filter fun a : A => 1 < C a).card
  let bound (a : A) := 1 + if 1 < C a then g-1 else 0
  have hs : ∑ a : A, C a = Fintype.card V := by
    have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
    rwa [Fintype.card_sigma] at hc
  have hb : ∑ a : A, bound a = Fintype.card A + (g-1)*count := by
    simp only [bound, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
      smul_eq_mul, Finset.card_univ, mul_one, count, mul_comm (g-1)]
  have hsingle (a : A) (h : ¬ 1 < C a) : C a = 1 := by
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective a
    haveI : Nonempty {x : V // f x = f v} := ⟨⟨v,rfl⟩⟩
    have hp : 0 < C (f v) := Fintype.card_pos
    change ¬ 1 < C (f v) at h
    change C (f v) = 1
    omega
  have hgt (a : A) (h : 1 < C a) : bound a = g := by
    dsimp only [bound]
    rw [if_pos h]
    omega
  have hB (a : A) : bound a ≤ C a := by
    by_cases h : 1 < C a
    · exact (hgt a h).le.trans (hsize a h)
    · simp [bound,h,hsingle a h]
  change Fintype.card A + (g-1)*count = Fintype.card V ↔ ∀ a, 1 < C a → C a = g
  rw [← hb, ← hs]
  constructor
  · intro H a ha
    have hlo : g ≤ C a := hsize a ha
    apply Classical.byContradiction
    intro hn
    have hlt : bound a < C a := (hgt a ha).trans_lt (lt_of_le_of_ne hlo (Ne.symm hn))
    exact (Finset.sum_lt_sum (fun b _ => hB b) ⟨a,Finset.mem_univ _,hlt⟩).ne H
  · intro H
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : 1 < C a
    · exact (hgt a ha).trans (H a ha).symm
    · simp [bound,ha,hsingle a ha]


private theorem latch_reaches {V : Type*} {E : V → V → Prop}
    (hs : Symmetric E) (hu : ∀ a b c, E a b → E a c → b = c) (a b : V) :
    Reaches E a b ↔ a = b ∨ E a b := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ h ih =>
      rcases ih with rfl | he
      · exact Or.inr h
      · exact Or.inl (hu _ _ _ (hs he) h)
  · rintro (rfl | h)
    · exact .refl
    · exact .single h

theorem disjoint_latches_scc_depth {V : Type*} [Fintype V] {E : V → V → Prop} {m : ℕ}
    (hirr : Irreflexive E) (h : DisjointLatches E m) :
    (∀ a, sccFiberSize E a = 1 ∨ sccFiberSize E a = 2) ∧
    Fintype.card (SCCQuotient E) = Fintype.card V - m := by
  classical
  let f := Quotient.mk (sccSetoid E)
  let B (a : SCCQuotient E) := Finset.univ.filter (fun v => f v = a)
  let T := Finset.univ.filter (fun v : V => ∃ w : V, E v w)
  have hcard (a : SCCQuotient E) : sccFiberSize E a = (B a).card := by
    simp [sccFiberSize, B, f, Fintype.card_subtype]
  have hcls (x y : V) : f x = f y ↔ x = y ∨ E x y := by
    constructor
    · intro he
      exact (latch_reaches h.1 h.2.1 x y).mp (Quotient.exact he).1
    · rintro (rfl | he)
      · rfl
      · exact Quotient.sound ⟨.single he,.single (h.1 he)⟩
  have hb (a : SCCQuotient E) :
      ((B a).card = 1 ∧ (T.filter (fun v => f v = a)).card = 0) ∨
      ((B a).card = 2 ∧ (T.filter (fun v => f v = a)).card = 2) := by
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective a
    change ((B (f v)).card = 1 ∧ (T.filter (fun u => f u = f v)).card = 0) ∨
      ((B (f v)).card = 2 ∧ (T.filter (fun u => f u = f v)).card = 2)
    by_cases hex : ∃ w, E v w
    · obtain ⟨w,hw⟩ := hex
      have hne : v ≠ w := fun e => hirr v (e ▸ hw)
      have hc : B (f v) = {v,w} := by
        ext u
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and,
          hcls, Finset.mem_insert, Finset.mem_singleton]
        exact or_congr Iff.rfl ⟨fun he => h.2.1 _ _ _ (h.1 he) hw, fun he => he ▸ h.1 hw⟩
      have ht : T.filter (fun u => f u = f v) = B (f v) := by
        ext u
        simp only [T, B, Finset.mem_filter, Finset.mem_univ, true_and, hcls]
        refine ⟨And.right, fun he => ⟨?_,he⟩⟩
        rcases he with rfl | he
        · exact ⟨w,hw⟩
        · exact ⟨v,he⟩
      exact Or.inr ⟨by rw [hc, Finset.card_pair hne], by rw [ht,hc,Finset.card_pair hne]⟩
    · have hc : B (f v) = {v} := by
        ext u
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hcls, Finset.mem_singleton]
        exact ⟨fun h' => h'.resolve_right (fun he => hex ⟨u,h.1 he⟩), Or.inl⟩
      have ht : T.filter (fun u => f u = f v) = ∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro u hu
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hcls] at hu
        rcases hu.2 with rfl | he
        · exact hex hu.1
        · exact hex ⟨u,h.1 he⟩
      exact Or.inl ⟨by simp [hc], by simp [ht]⟩
  let map : {p // p ∈ graphEdges E} → T := fun p =>
    ⟨p.1.1, by simp [T]; exact ⟨p.1.2, mem_graphEdges.mp p.2⟩⟩
  have hmap : Function.Bijective map := by
    constructor
    · rintro ⟨⟨x,y⟩,hy⟩ ⟨⟨v,w⟩,hw⟩ he
      have hu : x = v := congrArg Subtype.val he
      subst v
      have hyw := h.2.1 _ _ _ (mem_graphEdges.mp hy) (mem_graphEdges.mp hw)
      subst w
      rfl
    · rintro ⟨v,hv⟩
      obtain ⟨w,hw⟩ : ∃ w, E v w := by simpa [T] using hv
      exact ⟨⟨(v,w),mem_graphEdges.mpr hw⟩,rfl⟩
  have hT : T.card = 2*m := by
    have hc := Fintype.card_congr (Equiv.ofBijective map hmap)
    simpa [edgeCount] using hc.symm.trans (show Fintype.card {p // p ∈ graphEdges E} = 2*m by simpa [edgeCount] using h.2.2)
  have hsV : Fintype.card V = ∑ a : SCCQuotient E, (B a).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (by simp)
  have hsT : T.card = ∑ a : SCCQuotient E, (T.filter (fun v => f v = a)).card :=
    Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (by intro u hu; simp)
  have hsum : 2 * (∑ a : SCCQuotient E, (B a).card) =
      2*Fintype.card (SCCQuotient E) + T.card := by
    rw [hsT, Finset.mul_sum, ← Finset.card_univ (α := SCCQuotient E),
      Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rcases hb a with ⟨ha,ht⟩ | ⟨ha,ht⟩ <;> simp [ha,ht]
  refine ⟨fun a => ?_, by omega⟩
  rw [hcard]
  exact (hb a).imp And.left And.left

end Pareto

section Shift

variable {A : Type*} [AddCommGroup A]

/-- Successive prefix sums give a cyclic solution precisely when the total shift vanishes. -/
theorem zq_cycle_consistent_iff (L : ℕ) (b : Fin (L+1) → A) :
    (∃ x : Fin (L+1) → A,
      (∀ i : Fin L, x i.succ = x i.castSucc + b i.castSucc) ∧
        x 0 = x (Fin.last L) + b (Fin.last L)) ↔ ∑ i, b i = 0 := by
  let pref (k : ℕ) : A := ∑ j : Fin k, if h : j.val < L+1 then b ⟨j.val, h⟩ else 0
  have hp (k : ℕ) (hk : k < L+1) : pref (k+1) = pref k + b ⟨k,hk⟩ := by
    change (∑ j : Fin (k+1), if h : j.val < L+1 then b ⟨j.val,h⟩ else 0) =
      pref k + b ⟨k,hk⟩
    rw [Fin.sum_univ_castSucc]
    simp [pref, hk]
  have htot : pref (L+1) = ∑ i, b i := by simp [pref]
  constructor
  · rintro ⟨x, hx, hlast⟩
    have hstep (k : ℕ) (hk : k ≤ L) : x ⟨k, by omega⟩ = x 0 + pref k := by
      induction k with
      | zero => simp [pref, Fin.zero_eta]
      | succ k ih =>
        have h := hx ⟨k, by omega⟩
        change x ⟨k+1, _⟩ = x ⟨k, _⟩ + b ⟨k, _⟩ at h
        rw [h, ih (by omega), hp, add_assoc]
    rw [← htot, hp L (by omega)]
    have he := hstep L le_rfl
    change x (Fin.last L) = x 0 + pref L at he
    rw [he, add_assoc] at hlast
    exact (add_left_cancel (show x 0 + (pref L + b (Fin.last L)) = x 0 + 0 by simpa using hlast.symm))
  · intro h
    refine ⟨fun i => pref i.val, fun i => ?_, ?_⟩
    · exact hp i.val (by have := i.isLt; omega)
    · rw [← htot, hp L (by omega)] at h
      simpa [pref] using h.symm

theorem zq_cycle_frustration_exact [Fintype A] (L : ℕ) (hA : 0 < Fintype.card A) :
    letI : Fintype {b : Fin (L+1) → A // (∑ i, b i) ≠ 0} := by
      classical
      exact Subtype.fintype _
    (Fintype.card {b : Fin (L+1) → A // (∑ i, b i) ≠ 0} : ℝ) /
      (Fintype.card A : ℝ)^(L+1) = 1 - 1 / Fintype.card A := by
  classical
  letI : Fintype {b : Fin (L+1) → A // (∑ i, b i) ≠ 0} := Subtype.fintype _
  let f (b : Fin L → A) (a : {a : A // a ≠ 0}) : Fin (L+1) → A :=
    Fin.snoc b (a.1 - ∑ i, b i)
  have hsum (b : Fin L → A) (a : {a : A // a ≠ 0}) : ∑ i, f b a i = a.1 := by
    rw [Fin.sum_univ_castSucc]
    simp [f, sub_eq_add_neg, add_comm, add_left_comm]
  let e : ((Fin L → A) × {a : A // a ≠ 0}) ≃ {b : Fin (L+1) → A // (∑ i, b i) ≠ 0} :=
    { toFun := fun p => ⟨f p.1 p.2, by rw [hsum]; exact p.2.2⟩
      invFun := fun b => (fun i => b.1 i.castSucc, ⟨∑ i, b.1 i, b.2⟩)
      left_inv := by
        rintro ⟨b,a⟩
        apply Prod.ext
        · funext i; simp [f]
        · exact Subtype.ext (hsum b a)
      right_inv := by
        intro b
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [f, Fin.sum_univ_castSucc, add_comm]
        · simp [f] }
  have hc := (Fintype.card_congr e).symm
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hc
  have ha : Fintype.card {a : A // a ≠ 0} = Fintype.card A - 1 := by
    rw [Fintype.card_subtype_compl (fun a : A => a = 0)]
    simp
  rw [hc, ha, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one, pow_succ]
  have hpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  field_simp
  ring

end Shift


section Trimer

noncomputable def hardTrimerZ (z : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n / 3 + 1), (Nat.choose (n - 2*m) m : ℝ)*z^m

private theorem hardTrimerZ_padded (z : ℝ) (n k : ℕ) (hk : n / 3 + 1 ≤ k) :
    hardTrimerZ z n = ∑ m ∈ Finset.range k, (Nat.choose (n - 2*m) m : ℝ)*z^m := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : n / 3 + 1 ≤ k
    · rw [Finset.sum_range_succ, ← ih h, Nat.choose_eq_zero_of_lt (by omega : n - 2*k < k)]
      simp
    · have he : k+1 = n/3+1 := by omega
      simp [hardTrimerZ, he]

theorem hardTrimerZ_initial (z : ℝ) :
    hardTrimerZ z 0 = 1 ∧ hardTrimerZ z 1 = 1 ∧ hardTrimerZ z 2 = 1 := by
  norm_num [hardTrimerZ, Finset.sum_range_succ]

theorem hardTrimerZ_recurrence (z : ℝ) (n : ℕ) :
    hardTrimerZ z (n+3) = hardTrimerZ z (n+2) + z*hardTrimerZ z n := by
  rw [hardTrimerZ_padded z (n+3) (n+4) (by omega),
      hardTrimerZ_padded z (n+2) (n+4) (by omega),
      hardTrimerZ_padded z n (n+3) (by omega)]
  rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  rw [Finset.mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  apply congrArg (· + 1)
  apply Finset.sum_congr rfl
  intro m _
  have hc : (n+3-2*(m+1)).choose (m+1) =
      (n+2-2*(m+1)).choose (m+1) + (n-2*m).choose m := by
    by_cases h : 2*m ≤ n
    · rw [show n+3-2*(m+1) = (n-2*m)+1 by omega,
        Nat.choose_succ_succ, show n+2-2*(m+1) = n-2*m by omega, add_comm]
    · rw [Nat.choose_eq_zero_of_lt (by omega : n+3-2*(m+1) < m+1),
        Nat.choose_eq_zero_of_lt (by omega : n+2-2*(m+1) < m+1),
        Nat.choose_eq_zero_of_lt (by omega : n-2*m < m)]
  rw [hc, Nat.cast_add, pow_succ]
  ring

private theorem trimerPolynomial_strictMono :
    StrictMonoOn (fun r : ℝ => r^3-r^2) (Set.Ici 1) := by
  intro x hx y hy hxy
  change 1 ≤ x at hx
  change 1 ≤ y at hy
  change x^3-x^2 < y^3-y^2
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have h : x^2 ≤ y^2 := pow_le_pow_left₀ hx0 hxy.le _
  calc
    x^3-x^2 = x^2*(x-1) := by ring
    _ ≤ y^2*(x-1) := mul_le_mul_of_nonneg_right h (by linarith)
    _ < y^2*(y-1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = y^3-y^2 := by ring

theorem hardTrimer_unique_root {z : ℝ} (hz : 0 < z) :
    ∃! r : ℝ, 1 < r ∧ r^3-r^2 = z := by
  let f (x : ℝ) := x^3-x^2
  have htop : z ≤ f (z+2) := by
    dsimp [f]
    nlinarith [sq_nonneg z, pow_nonneg hz.le 3]
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc (show (1:ℝ) ≤ z+2 by linarith)
    hf.continuousOn (show z ∈ Set.Icc (f 1) (f (z+2)) from ⟨by norm_num [f]; exact hz.le, htop⟩)
  have hr1 : 1 < r := by
    apply lt_of_le_of_ne hr.1
    intro he
    rw [← he] at h
    norm_num [f] at h
    linarith
  exact ⟨r, ⟨hr1,h⟩, fun x hx =>
    trimerPolynomial_strictMono.injOn hx.1.le hr1.le (hx.2.trans h.symm)⟩

noncomputable def hardTrimerRoot (z : ℝ) : ℝ := by
  classical
  exact if hz : 0 < z then Classical.choose (hardTrimer_unique_root hz).exists else 1

theorem hardTrimerRoot_spec {z : ℝ} (hz : 0 < z) :
    1 < hardTrimerRoot z ∧ hardTrimerRoot z ^ 3 - hardTrimerRoot z ^ 2 = z := by
  unfold hardTrimerRoot
  rw [dif_pos hz]
  exact Classical.choose_spec (hardTrimer_unique_root hz).exists

theorem hardTrimerZ_bounds (z r : ℝ) (hz : 0 < z) (hr : 1 < r)
    (he : r^3-r^2 = z) (n : ℕ) :
    (r^2)⁻¹*r^n ≤ hardTrimerZ z n ∧ hardTrimerZ z n ≤ r^n := by
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r^2 := by positivity
  have hr2ge : 1 ≤ r^2 := one_le_pow₀ hr.le
  have hinv : (r^2)⁻¹*r^2 = 1 := inv_mul_cancel₀ hr2.ne'
  obtain ⟨h0,h1,h2⟩ := hardTrimerZ_initial z
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | n
    · rw [h0, pow_zero, mul_one]
      exact ⟨inv_le_one_of_one_le₀ hr2ge, le_rfl⟩
    · rw [h1, pow_one]
      exact ⟨(mul_le_mul_of_nonneg_left (by nlinarith : r ≤ r^2) (by positivity)).trans_eq hinv,
        hr.le⟩
    · rw [h2, hinv]
      exact ⟨le_rfl, hr2ge⟩
    · rw [hardTrimerZ_recurrence]
      have hA := ih n (by omega)
      have hB := ih (n+2) (by omega)
      have hpow : r^(n+2) + z*r^n = r^(n+3) := by rw [← he, pow_add, pow_add]; ring
      constructor
      · rw [← hpow]
        calc
          _ = (r^2)⁻¹*r^(n+2) + z*((r^2)⁻¹*r^n) := by ring
          _ ≤ _ := add_le_add hB.1 (mul_le_mul_of_nonneg_left hA.1 hz.le)
      · rw [← hpow]
        exact add_le_add hB.2 (mul_le_mul_of_nonneg_left hA.2 hz.le)

theorem hardTrimer_free_energy_limit {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ => Real.log (hardTrimerZ z n) / (n : ℝ)) atTop
      (nhds (Real.log (hardTrimerRoot z))) := by
  let r := hardTrimerRoot z
  obtain ⟨hr,he⟩ := hardTrimerRoot_spec hz
  have hr0 : 0 < r := by change 1 < r at hr; linarith
  have hr2 : 0 < (r^2)⁻¹ := by positivity
  have hlim : Tendsto (fun n : ℕ => Real.log r + Real.log ((r^2)⁻¹)/(n : ℝ))
      atTop (nhds (Real.log r)) := by
    have h : Tendsto (fun n : ℕ => (Real.log ((r^2)⁻¹)) * (n : ℝ)⁻¹) atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (Real.log ((r^2)⁻¹))
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hb := hardTrimerZ_bounds z r hz hr he n
    have hl := Real.log_le_log (show 0 < (r^2)⁻¹*r^n by positivity) hb.1
    rw [Real.log_mul hr2.ne' (pow_ne_zero _ hr0.ne'), Real.log_pow] at hl
    apply (le_div_iff₀ hn0).mpr
    calc
      _ = Real.log ((r^2)⁻¹) + (n : ℝ)*Real.log r := by field_simp; ring
      _ ≤ _ := hl
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hb := hardTrimerZ_bounds z r hz hr he n
    have hl := Real.log_le_log ((show 0 < (r^2)⁻¹*r^n by positivity).trans_le hb.1) hb.2
    rw [Real.log_pow, mul_comm] at hl
    exact (div_le_iff₀ hn0).mpr hl

noncomputable def trimerModuleDensity (z : ℝ) : ℝ :=
  (hardTrimerRoot z - 1) / (3 * hardTrimerRoot z - 2)

noncomputable def trimerMacroDepth (z : ℝ) : ℝ :=
  hardTrimerRoot z / (3 * hardTrimerRoot z - 2)

theorem hardTrimer_order_parameters {z : ℝ} (hz : 0 < z) :
    (0 < trimerModuleDensity z ∧ trimerModuleDensity z < 1/3) ∧
    trimerMacroDepth z = 1 - 2*trimerModuleDensity z ∧
    (1/3 < trimerMacroDepth z ∧ trimerMacroDepth z < 1) := by
  have hr := (hardTrimerRoot_spec hz).1
  have hd : 0 < 3*hardTrimerRoot z-2 := by linarith
  unfold trimerModuleDensity trimerMacroDepth
  refine ⟨⟨div_pos (by linarith) hd, (div_lt_iff₀ hd).mpr (by linarith)⟩, ?_, ?_⟩
  · field_simp
    ring
  · exact ⟨(lt_div_iff₀ hd).mpr (by linarith), (div_lt_iff₀ hd).mpr (by linarith)⟩


private theorem trimerRoot_nonexpansive {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    |hardTrimerRoot z-hardTrimerRoot w| ≤ |z-w| := by
  obtain ⟨hz1,hze⟩ := hardTrimerRoot_spec hz
  obtain ⟨hw1,hwe⟩ := hardTrimerRoot_spec hw
  let x := hardTrimerRoot z
  let y := hardTrimerRoot w
  change 1 < x at hz1
  change x^3-x^2 = z at hze
  change 1 < y at hw1
  change y^3-y^2 = w at hwe
  have mono (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
      b-a ≤ (b^3-b^2)-(a^3-a^2) := by
    have h₁ := mul_nonneg (show 0 ≤ b-a by linarith)
      (show 0 ≤ b^2-1 by nlinarith [sq_nonneg (b-1)])
    have hsq : a^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) hab _
    have h₂ := mul_nonneg (show 0 ≤ a-1 by linarith) (sub_nonneg.mpr hsq)
    nlinarith
  change |x-y| ≤ |z-w|
  rcases le_total x y with h | h
  · have hl := mono x y hz1.le h
    rw [hze,hwe] at hl
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have hl := mono y x hw1.le h
    rw [hze,hwe] at hl
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

theorem hardTrimer_density_derivative {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun w => Real.log (hardTrimerRoot w)) (trimerModuleDensity z/z) z := by
  let r := hardTrimerRoot z
  obtain ⟨hr,he⟩ := hardTrimerRoot_spec hz
  change 1 < r at hr
  change r^3-r^2 = z at he
  have hcont : ContinuousAt hardTrimerRoot z := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min ε z, lt_min hε hz, fun w hw => ?_⟩
    rw [Real.dist_eq] at hw ⊢
    have hw' : 0 < w := by
      have h := (abs_lt.mp (hw.trans_le (min_le_right _ _))).1
      linarith
    exact (trimerRoot_nonexpansive hw' hz).trans_lt (hw.trans_le (min_le_left _ _))
  have hlocal : (fun w : ℝ => hardTrimerRoot w ^ 3 - hardTrimerRoot w ^ 2) =ᶠ[nhds z] id := by
    filter_upwards [eventually_gt_nhds hz] with w hw
    exact (hardTrimerRoot_spec hw).2
  have hd : HasStrictDerivAt (fun w : ℝ => w^3-w^2) (3*r^2-2*r) r := by
    have h := hasStrictDerivAt_id r
    convert ((h.mul h).mul h).sub (h.mul h) using 1 <;> simp [id_eq] <;> ring_nf
  have hr0 : 0 < r := by linarith
  have hd0 : 0 < 3*r^2-2*r := by nlinarith [sq_nonneg (r-1)]
  have hdR := hd.of_local_left_inverse hcont hd0.ne' hlocal
  convert (Real.hasDerivAt_log hr0.ne').comp z hdR.hasDerivAt using 1
  unfold trimerModuleDensity
  change (r-1)/(3*r-2)/z = r⁻¹*(3*r^2-2*r)⁻¹
  have hden : 3*r-2 ≠ 0 := by linarith
  field_simp
  nlinarith [congrArg (fun x : ℝ => x*r) he]

theorem hardTrimer_order_parameter_limits :
    Tendsto trimerModuleDensity (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto trimerMacroDepth (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    Tendsto trimerModuleDensity atTop (nhds (1/3)) ∧
    Tendsto trimerMacroDepth atTop (nhds (1/3)) := by
  have Hpos : ∀ ⦃w : ℝ⦄, 0 < w → 1 ≤ hardTrimerRoot w ∧ hardTrimerRoot w ≤ 1+w := by
    intro w hw
    obtain ⟨hr,he⟩ := hardTrimerRoot_spec hw
    refine ⟨hr.le, ?_⟩
    have h := mul_nonneg (show 0 ≤ hardTrimerRoot w - 1 by linarith)
      (show 0 ≤ hardTrimerRoot w^2-1 by nlinarith [sq_nonneg (hardTrimerRoot w-1)])
    nlinarith
  have h₀ : Tendsto hardTrimerRoot (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hId : Tendsto (fun w : ℝ => 1+w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hi : Tendsto (fun w : ℝ => w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hId
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (Hpos hw).1
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (Hpos hw).2
  have hInf : Tendsto hardTrimerRoot atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (max 1 (b ^ 3) + 1)] with w hw
    have hw0 : 0 < w :=
      (show (0:ℝ) < 1 by norm_num).trans_le
        ((le_max_left (1:ℝ) (b^3)).trans
          ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans hw))
    obtain ⟨hr,he⟩ := hardTrimerRoot_spec hw0
    apply le_of_not_gt
    intro h
    have hcube := pow_lt_pow_left₀ h (show 0 ≤ hardTrimerRoot w by linarith) (by decide : 3 ≠ 0)
    have hmax : b^3 ≤ max (1 : ℝ) (b^3) := le_max_right _ _
    nlinarith [sq_nonneg (hardTrimerRoot w)]
  have hden : Tendsto (fun w => 3*hardTrimerRoot w - 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    convert (h₀.const_mul 3).sub_const 2 using 2; norm_num
  have hInv : Tendsto (fun w => (hardTrimerRoot w)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hInf
  have hdenInf : Tendsto (fun w => 3-2*(hardTrimerRoot w)⁻¹) atTop (nhds 3) := by
    simpa using (tendsto_const_nhds (x := (3:ℝ))).sub (hInv.const_mul 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [trimerModuleDensity] using (show Tendsto (fun w => hardTrimerRoot w - 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) by simpa using h₀.sub_const 1).div hden one_ne_zero
  · simpa [trimerMacroDepth] using h₀.div hden one_ne_zero
  · have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hInv).div hdenInf (by norm_num)
    simp only [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
    have hr := (hardTrimerRoot_spec hw).1
    have hn : hardTrimerRoot w ≠ 0 := by linarith
    have hd : 3*hardTrimerRoot w-2 ≠ 0 := by linarith
    have hd' : 3-2*(hardTrimerRoot w)⁻¹ ≠ 0 := by
      intro h; field_simp at h; linarith
    unfold trimerModuleDensity
    field_simp
  · have h := (tendsto_const_nhds (x := (1:ℝ))).div hdenInf (by norm_num)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
    have hr := (hardTrimerRoot_spec hw).1
    have hn : hardTrimerRoot w ≠ 0 := by linarith
    have hd : 3*hardTrimerRoot w-2 ≠ 0 := by linarith
    have hd' : 3-2*(hardTrimerRoot w)⁻¹ ≠ 0 := by
      intro h; field_simp at h; linarith
    unfold trimerMacroDepth
    field_simp

end Trimer

theorem exact_two_phase_scaling_collapse (n N : ℕ) (q0 lam : ℝ)
    (hn : 3 ≤ n) (hq' : q0 ≤ 1) (hlam' : lam < 1) :
    let a : ℝ := 1 - q0/(2*(n : ℝ)^3)
    let b : ℝ := 1 - lam
    let c : ℝ := ((n : ℝ)-2)/3
    let x := Real.log c + (N : ℝ)*Real.log (a/b)
    (c*(n.factorial : ℝ)*a^N) / ((n.factorial : ℝ)*b^N + c*(n.factorial : ℝ)*a^N) =
      1/(1+Real.exp (-x)) := by
  dsimp only
  let a : ℝ := 1-q0/(2*(n : ℝ)^3)
  let b : ℝ := 1-lam
  let c : ℝ := ((n : ℝ)-2)/3
  change (c*(n.factorial : ℝ)*a^N)/((n.factorial : ℝ)*b^N+c*(n.factorial : ℝ)*a^N) =
    1/(1+Real.exp (-(Real.log c + (N : ℝ)*Real.log (a/b))))
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 < b := by dsimp [b]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have ha : 0 < a := by
    dsimp [a]
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity)).mpr
    have hp : (3 : ℝ)^3 ≤ (n : ℝ)^3 := pow_le_pow_left₀ (by norm_num) hn' _
    linarith
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [Real.exp_neg, Real.exp_add, Real.exp_log hc, ← Real.log_pow,
    Real.exp_log (pow_pos (div_pos ha hb) _), div_pow]
  have hpow : 0 < a^N := pow_pos ha N
  have hpow' : 0 < b^N := pow_pos hb N
  have hinv : (c * (a^N/b^N))⁻¹ = b^N / (c*a^N) := by field_simp
  rw [hinv]
  have hpos : 0 < (n.factorial : ℝ)*b^N + c*(n.factorial : ℝ)*a^N := by positivity
  have hpos' : 0 < 1 + b^N / (c*a^N) := by positivity
  apply (div_eq_div_iff hpos.ne' hpos'.ne').mpr
  field_simp
  ring


section SparseHierarchy

private abbrev TernaryWord (L : ℕ) := Fin L → Fin 3

private def rotateDigit {L : ℕ} (j : Fin L) (x y : TernaryWord L) : Prop :=
  y j = x j + 1 ∧ ∀ k, k ≠ j → x k = y k

private def ternaryLayer {L : ℕ} (i : Fin L) (x y : TernaryWord L) : Prop :=
  ∃ j ≤ i, rotateDigit j x y

private theorem ternaryLayer_reaches {L : ℕ} (i : Fin L) (x y : TernaryWord L) :
    Reaches (ternaryLayer i) x y ↔ ∀ j, i < j → x j = y j := by
  classical
  constructor
  · intro h
    induction h with
    | refl => exact fun _ _ => rfl
    | tail _ he ih =>
      obtain ⟨k,hk,_,hs⟩ := he
      exact fun j hj => (ih j hj).trans (hs j (ne_of_gt (hk.trans_lt hj)))
  · intro h
    let fill (s : Finset (Fin L)) (k : Fin L) := if k ∈ s then y k else x k
    have hfill (s : Finset (Fin L)) (hs : ∀ j ∈ s, j ≤ i) :
        Reaches (ternaryLayer i) x (fill s) := by
      induction s using Finset.induction_on with
      | empty =>
        have hf : fill ∅ = x := by funext k; simp [fill]
        rw [hf]
        exact .refl
      | @insert j s hj ih =>
        have hp := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
        have hji := hs j (Finset.mem_insert_self _ _)
        have help (a b : TernaryWord L) (he : ∀ k, k ≠ j → a k = b k) :
            Reaches (ternaryLayer i) a b := by
          have hc (u v : Fin 3) : v = u ∨ v = u+1 ∨ v = (u+1)+1 := by revert u v; decide
          rcases hc (a j) (b j) with h0 | h1 | h2
          · have he' : a = b := by
              funext k
              by_cases hk : k = j
              · subst k; exact h0.symm
              · exact he k hk
            rw [he']
            exact .refl
          · exact .single ⟨j,hji,h1,he⟩
          · let c := Function.update a j (a j+1)
            have hfirst : ternaryLayer i a c := ⟨j,hji,by simp [c],
              fun k hk => by simp [c, Function.update_of_ne hk]⟩
            have hsecond : ternaryLayer i c b := ⟨j,hji,by simpa [c] using h2,
              fun k hk => by simp [c, Function.update_of_ne hk, he k hk]⟩
            exact (Relation.ReflTransGen.single hfirst).tail hsecond
        apply hp.trans (help _ _ fun k hk => ?_)
        simp [fill, hk]
    let s := Finset.univ.filter (· ≤ i)
    have he : fill s = y := by
      funext k
      by_cases hk : k ≤ i
      · simp [fill, s, hk]
      · simp [fill, s, hk, h _ (lt_of_not_ge hk)]
    rw [← he]
    exact hfill s (by simp [s])

noncomputable def ternaryLabel (L : ℕ) : Fin (3^L) ≃ TernaryWord L :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_fun])).symm

noncomputable def localFastWorld (L : ℕ) : StratifiedWorld (Fin (3^L)) L where
  layer i u v := ternaryLayer i (ternaryLabel L u) (ternaryLabel L v)
  monotone {_ _} hij _ _ := fun ⟨j,hj,h⟩ => ⟨j,hj.trans hij,h⟩

theorem local_fast_stratified_scc_iff {L : ℕ} (i : Fin L) (u v : Fin (3^L)) :
    scaleSCC (localFastWorld L) i u v ↔ ∀ j, i < j → ternaryLabel L u j = ternaryLabel L v j := by
  have mapReach (a b : Fin (3^L)) :
      Reaches ((localFastWorld L).layer i) a b ↔
        Reaches (ternaryLayer i) (ternaryLabel L a) (ternaryLabel L b) := by
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ he ih => exact ih.tail he
    · intro h
      generalize ha : ternaryLabel L a = x at h
      generalize hb : ternaryLabel L b = y at h
      induction h generalizing b with
      | refl => exact (ternaryLabel L).injective (ha.trans hb.symm) ▸ Relation.ReflTransGen.refl
      | @tail v w _ he ih =>
        let v' := (ternaryLabel L).symm v
        refine (ih (b := v') (Equiv.apply_symm_apply _ _)).tail ?_
        change ternaryLayer i (ternaryLabel L v') (ternaryLabel L b)
        rwa [hb, Equiv.apply_symm_apply]
  constructor
  · intro h
    exact (ternaryLayer_reaches _ _ _).mp ((mapReach _ _).mp h.1)
  · intro h
    exact ⟨(mapReach _ _).mpr ((ternaryLayer_reaches _ _ _).mpr h),
      (mapReach _ _).mpr ((ternaryLayer_reaches _ _ _).mpr (fun j hj => (h j hj).symm))⟩

private theorem three_digit_oriented (a b : Fin 3) : b = a+1 → a ≠ b+1 := by revert a b; decide

private theorem ternary_coarse_iff {L : ℕ} (i : Fin L) (hi : 0 < i.val) (u v : Fin (3^L)) :
    let j : Fin L := ⟨i.val-1, by omega⟩
    inducedCoarseEdge ((localFastWorld L).layer j) ((localFastWorld L).layer i)
      (Quotient.mk _ u) (Quotient.mk _ v) ↔
    ternaryLabel L v i = ternaryLabel L u i+1 ∧
      ∀ k, i < k → ternaryLabel L u k = ternaryLabel L v k := by
  classical
  dsimp only
  let j : Fin L := ⟨i.val-1, by omega⟩
  have hj (k : Fin L) : j < k ↔ i ≤ k := by
    change i.val-1 < k.val ↔ i.val ≤ k.val
    omega
  have lift {a b : Fin (3^L)} (e : Quotient.mk (sccSetoid ((localFastWorld L).layer j)) a =
      Quotient.mk _ b) (k : Fin L) (hk : i ≤ k) : ternaryLabel L a k = ternaryLabel L b k :=
    (local_fast_stratified_scc_iff j a b).mp (Quotient.exact e) k ((hj k).mpr hk)
  constructor
  · rintro ⟨a,b,ha,hb,⟨k,hki,hrot,hrest⟩,hne⟩
    have he : k = i := by
      by_contra hki'
      apply hne
      refine ha.symm.trans ((Quotient.sound ((local_fast_stratified_scc_iff j a b).mpr ?_)).trans hb)
      intro t ht
      exact hrest t (fun h => hki' (le_antisymm hki (h ▸ (hj t).mp ht)))
    subst k
    refine ⟨?_, fun t ht => ?_⟩
    · rw [← lift ha i le_rfl, ← lift hb i le_rfl, hrot]
    · rw [← lift ha t ht.le, ← lift hb t ht.le, hrest t (ne_of_gt ht)]
  · rintro ⟨hrot,hrest⟩
    let b := (ternaryLabel L).symm (Function.update (ternaryLabel L u) i (ternaryLabel L v i))
    have hb : ternaryLabel L b = Function.update (ternaryLabel L u) i (ternaryLabel L v i) :=
      (ternaryLabel L).apply_symm_apply _
    refine ⟨u,b,rfl,Quotient.sound ((local_fast_stratified_scc_iff j b v).mpr ?_),
       ⟨i,le_rfl,by simpa [hb] using hrot,fun k hk => by simp [hb, Function.update_of_ne hk]⟩,?_⟩
    · intro k hk
      by_cases he : k = i
      · subst k; simp [hb]
      · have hk' := lt_of_le_of_ne ((hj k).mp hk) (Ne.symm he)
        simpa [hb, Function.update_of_ne he] using hrest k hk'
    · intro he
      have hh := lift he i le_rfl
      rw [hrot] at hh
      have hn (x : Fin 3) : x ≠ x+1 := by revert x; decide
      exact hn _ hh

theorem local_fast_stratified_multiscale_selection (L : ℕ) :
    ∃ W : StratifiedWorld (Fin (3^L)) L,
      (∀ i u v, scaleSCC W i u v ↔ ∀ j, i < j → ternaryLabel L u j = ternaryLabel L v j) ∧
      (∀ i : Fin L, Irreflexive (CoarseGraph W i) ∧
        ∀ a b, CoarseGraph W i a b → ¬ CoarseGraph W i b a) := by
  refine ⟨localFastWorld L, local_fast_stratified_scc_iff, fun i => ?_⟩
  have hor : ∀ a b, CoarseGraph (localFastWorld L) i a b → ¬ CoarseGraph (localFastWorld L) i b a := by
    rcases i with ⟨_ | k,hk⟩
    · intro a b hab hba
      obtain ⟨j,hj,h1,_⟩ := hab
      obtain ⟨t,ht,h2,_⟩ := hba
      have e₁ : j = ⟨0,hk⟩ := Fin.eq_of_val_eq (Nat.eq_zero_of_le_zero hj)
      have e₂ : t = ⟨0,hk⟩ := Fin.eq_of_val_eq (Nat.eq_zero_of_le_zero ht)
      rw [e₁] at h1
      rw [e₂] at h2
      exact three_digit_oriented _ _ h1 h2
    · intro a b hab hba
      obtain ⟨a,rfl⟩ := Quotient.mk_surjective a
      obtain ⟨b,rfl⟩ := Quotient.mk_surjective b
      exact three_digit_oriented _ _
        ((ternary_coarse_iff ⟨k+1,hk⟩ (by simp) a b).mp hab).1
        ((ternary_coarse_iff ⟨k+1,hk⟩ (by simp) b a).mp hba).1
  exact ⟨fun a h => hor a a h h, hor⟩


private def suffixIndex {L : ℕ} (i : Fin L) : {j : Fin L // i < j} ≃ Fin (L-1-i.val) where
  toFun j := ⟨j.1.val-1-i.val, by have := j.2; have := j.1.isLt; omega⟩
  invFun j := ⟨⟨i.val+1+j.val, by have := j.isLt; omega⟩, by
    change i.val < i.val+1+j.val; omega⟩
  left_inv j := by
    apply Subtype.ext
    apply Fin.ext
    have := j.2
    change i.val+1+(j.1.val-1-i.val) = j.1.val
    omega
  right_inv j := by apply Fin.ext; simp

theorem local_fast_stratified_scc_count {L : ℕ} (i : Fin L) :
    Fintype.card (SCCQuotient ((localFastWorld L).layer i)) = 3^(L-1-i.val) := by
  classical
  let proj : SCCQuotient ((localFastWorld L).layer i) → ({j : Fin L // i < j} → Fin 3) :=
    Quotient.lift (fun v j => ternaryLabel L v j.1) (fun u v h =>
      funext fun j => (local_fast_stratified_scc_iff i u v).mp h j.1 j.2)
  have hi : Function.Injective proj := by
    intro a b he
    obtain ⟨u,rfl⟩ := Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective b
    apply Quotient.sound
    exact (local_fast_stratified_scc_iff i u v).mpr (fun j hj => congrFun he ⟨j,hj⟩)
  have hs : Function.Surjective proj := by
    intro f
    let x (j : Fin L) := if hj : i < j then f ⟨j,hj⟩ else 0
    refine ⟨Quotient.mk _ ((ternaryLabel L).symm x), ?_⟩
    funext j
    change ternaryLabel L ((ternaryLabel L).symm x) j.1 = f j
    simp [x, j.2]
  rw [Fintype.card_congr (Equiv.ofBijective proj ⟨hi,hs⟩), Fintype.card_fun,
    Fintype.card_congr (suffixIndex i), Fintype.card_fin, Fintype.card_fin]

private theorem coarse_zero_iff {L : ℕ} (h : 0 < L) (u v : Fin (3^L)) :
    CoarseGraph (localFastWorld L) ⟨0,h⟩ u v ↔
      rotateDigit ⟨0,h⟩ (ternaryLabel L u) (ternaryLabel L v) := by
  constructor
  · rintro ⟨j,hj,he⟩
    have h0 : j = ⟨0,h⟩ := Fin.eq_of_val_eq (Nat.eq_zero_of_le_zero hj)
    rwa [h0] at he
  · exact fun he => ⟨⟨0,h⟩,le_rfl,he⟩

theorem local_fast_coarse_disjoint_triangles {L : ℕ} (i : Fin L) :
    (∀ a : CoarseVertex (localFastWorld L) i, ∃! b, CoarseGraph (localFastWorld L) i a b) ∧
    (∀ a b : CoarseVertex (localFastWorld L) i, CoarseGraph (localFastWorld L) i a b →
      ∃ c, CoarseGraph (localFastWorld L) i b c ∧ CoarseGraph (localFastWorld L) i c a) := by
  classical
  have one (x : Fin 3) : ((x+1)+1)+1 = x := by revert x; decide
  let turn (j : Fin L) (u : Fin (3^L)) :=
    (ternaryLabel L).symm (Function.update (ternaryLabel L u) j (ternaryLabel L u j+1))
  have ht (j : Fin L) (u : Fin (3^L)) :
      rotateDigit j (ternaryLabel L u) (ternaryLabel L (turn j u)) := by
    refine ⟨by simp [turn], fun k hk => ?_⟩
    simp [turn, Function.update_of_ne hk]
  rcases i with ⟨_ | k,hk⟩
  · let j : Fin L := ⟨0,hk⟩
    constructor
    · intro a
      refine ⟨turn j a, (coarse_zero_iff hk _ _).mpr (ht j a), fun b hb => ?_⟩
      have hb' := (coarse_zero_iff hk _ _).mp hb
      let a' := turn j a
      have ha' := ht j a
      apply (ternaryLabel L).injective
      funext l
      by_cases hl : l = j
      · subst l; exact hb'.1.trans ha'.1.symm
      · exact (hb'.2 l hl).symm.trans (ha'.2 l hl)
    · intro a b hab
      have h1 := (coarse_zero_iff hk _ _).mp hab
      have h2 := ht j b
      refine ⟨turn j b, (coarse_zero_iff hk _ _).mpr h2, (coarse_zero_iff hk _ _).mpr ?_⟩
      exact ⟨by rw [h2.1,h1.1,one], fun l hl => ((h1.2 l hl).trans (h2.2 l hl)).symm⟩
  · let i : Fin L := ⟨k+1,hk⟩
    let j : Fin L := ⟨k, by omega⟩
    have he (u v : Fin (3^L)) :
        CoarseGraph (localFastWorld L) i (Quotient.mk _ u) (Quotient.mk _ v) ↔
        ternaryLabel L v i = ternaryLabel L u i+1 ∧
          ∀ t, i < t → ternaryLabel L u t = ternaryLabel L v t :=
      ternary_coarse_iff i (by change 0 < k+1; omega) u v
    constructor
    · intro a
      obtain ⟨u,rfl⟩ := Quotient.mk_surjective a
      have h1 := ht i u
      refine ⟨Quotient.mk _ (turn i u), (he _ _).mpr ⟨h1.1,fun t h => h1.2 _ (ne_of_gt h)⟩, ?_⟩
      intro b hb
      obtain ⟨v,rfl⟩ := Quotient.mk_surjective b
      have h2 := (he _ _).mp hb
      apply Quotient.sound
      apply (local_fast_stratified_scc_iff j _ _).mpr
      intro t ht'
      by_cases ht0 : t = i
      · subst t; exact h2.1.trans h1.1.symm
      · have ht1 : i < t := by
          have he := Fin.val_ne_of_ne ht0
          change k < t.val at ht'
          change k+1 < t.val
          change t.val ≠ k+1 at he
          omega
        exact (h2.2 t ht1).symm.trans (h1.2 t ht0)
    · intro a b hab
      obtain ⟨u,rfl⟩ := Quotient.mk_surjective a
      obtain ⟨v,rfl⟩ := Quotient.mk_surjective b
      have h1 := (he _ _).mp hab
      have h2 := ht i v
      refine ⟨Quotient.mk _ (turn i v), (he _ _).mpr ⟨h2.1,fun t h => h2.2 _ (ne_of_gt h)⟩,
        (he _ _).mpr ⟨by rw [h2.1,h1.1,one], fun t h => ((h1.2 t h).trans (h2.2 t (ne_of_gt h))).symm⟩⟩


private def prefixIndex {L : ℕ} (i : Fin L) : {j : Fin L // j ≤ i} ≃ Fin (i.val+1) where
  toFun j := ⟨j.1.val, by have := j.2; exact Nat.lt_succ_of_le this⟩
  invFun j := ⟨⟨j.val, by have := j.isLt; have := i.isLt; omega⟩, Nat.le_of_lt_succ j.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem local_fast_stratified_scc_size {L : ℕ} (i : Fin L)
    (a : SCCQuotient ((localFastWorld L).layer i)) :
    sccFiberSize ((localFastWorld L).layer i) a = 3^(i.val+1) := by
  classical
  obtain ⟨u,rfl⟩ := Quotient.mk_surjective a
  let f := Quotient.mk (sccSetoid ((localFastWorld L).layer i))
  let read (v : {v // f v = f u}) (j : {j : Fin L // j ≤ i}) := ternaryLabel L v.1 j.1
  have hi : Function.Injective read := by
    intro x y he
    apply Subtype.ext
    apply (ternaryLabel L).injective
    funext j
    by_cases hj : j ≤ i
    · exact congrFun he ⟨j,hj⟩
    · exact (local_fast_stratified_scc_iff i _ _).mp (Quotient.exact (x.2.trans y.2.symm))
        j (lt_of_not_ge hj)
  have hs : Function.Surjective read := by
    intro g
    let x (j : Fin L) := if hj : j ≤ i then g ⟨j,hj⟩ else ternaryLabel L u j
    let v := (ternaryLabel L).symm x
    have hv : f v = f u := by
      apply Quotient.sound
      apply (local_fast_stratified_scc_iff i _ _).mpr
      intro j hj
      simp [v, x, not_le_of_gt hj]
    refine ⟨⟨v,hv⟩,?_⟩
    funext j
    simp [read, v, x, j.2]
  change Fintype.card {v // f v = f u} = _
  rw [Fintype.card_congr (Equiv.ofBijective read ⟨hi,hs⟩), Fintype.card_fun,
    Fintype.card_congr (prefixIndex i), Fintype.card_fin, Fintype.card_fin]


/-- A loopless graph in which every vertex belongs to a directed triangle
minimizes its edge count exactly when all those triangles are isolated. -/
theorem spanning_triangle_wiring_minimum {X : Type*} [Fintype X] {E : X → X → Prop}
    (htri : ∀ a, ∃ b c, E a b ∧ E b c ∧ E c a) :
    Fintype.card X ≤ edgeCount E ∧
      (edgeCount E = Fintype.card X ↔ ∀ a, ∃! b, E a b) := by
  classical
  let source : graphEdges E → X := fun p => p.1.1
  have hs : Function.Surjective source := by
    intro a
    obtain ⟨b,c,hab,_,_⟩ := htri a
    exact ⟨⟨(a,b),mem_graphEdges.mpr hab⟩,rfl⟩
  have hcard := Fintype.card_le_of_surjective source hs
  refine ⟨by simpa [edgeCount] using hcard, ?_⟩
  constructor
  · intro h a
    have hi : Function.Injective source :=
      (Finite.injective_iff_surjective_of_equiv
        (Fintype.equivOfCardEq (by simpa [edgeCount] using h))).mpr hs
    obtain ⟨b,c,hab,_,_⟩ := htri a
    refine ⟨b,hab, fun u hu => ?_⟩
    exact congrArg (fun p : graphEdges E => p.1.2)
      (hi (show source ⟨(a,u),mem_graphEdges.mpr hu⟩ =
        source ⟨(a,b),mem_graphEdges.mpr hab⟩ from rfl))
  · intro h
    have hi : Function.Injective source := by
      rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨c,d⟩,hcd⟩ he
      have ha : a = c := he
      subst c
      obtain ⟨_,_,hu⟩ := h a
      have hb := (hu b (mem_graphEdges.mp hab)).trans (hu d (mem_graphEdges.mp hcd)).symm
      subst d
      rfl
    simpa [edgeCount] using Fintype.card_congr (Equiv.ofBijective source ⟨hi,hs⟩)

theorem local_fast_quotient_wiring_minimum {L : ℕ} (i : Fin L) :
    edgeCount (CoarseGraph (localFastWorld L) i) = Fintype.card (CoarseVertex (localFastWorld L) i) := by
  obtain ⟨h1,h2⟩ := local_fast_coarse_disjoint_triangles i
  exact (spanning_triangle_wiring_minimum (fun a => by
    obtain ⟨b,hab,_⟩ := h1 a
    obtain ⟨c,hbc,hca⟩ := h2 a b hab
    exact ⟨b,c,hab,hbc,hca⟩)).2.mpr h1

/-- Independent optional edges with positive costs at each scale have joint
zero-defect mass tending to one. -/
theorem local_fast_defect_posterior_limit {L : ℕ} (γ : Fin L → ℝ) (hγ : ∀ i, 0 < γ i) :
    Tendsto (fun β : ℝ => ∏ i : Fin L,
      ((1 + Real.exp (-β*γ i))⁻¹)^(3^(L-1-i.val))) atTop (nhds 1) := by
  have h (i : Fin L) : Tendsto (fun β : ℝ => -β*γ i) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_ge_atTop (-b / γ i)] with β hβ
    have hh := (div_le_iff₀ (hγ i)).mp hβ
    linarith
  have hscale (i : Fin L) : Tendsto
      (fun β : ℝ => ((1+Real.exp (-β*γ i))⁻¹)^(3^(L-1-i.val))) atTop (nhds 1) := by
    have he := (tendsto_const_nhds (x := (1:ℝ))).add (Real.tendsto_exp_atBot.comp (h i))
    have he' : Tendsto (fun β : ℝ => 1 + Real.exp (-β*γ i)) atTop (nhds 1) := by simpa using he
    simpa using (he'.inv₀ one_ne_zero).pow (3^(L-1-i.val))
  simpa using tendsto_finset_prod (Finset.univ : Finset (Fin L)) (fun i _ => hscale i)


theorem local_fast_coarse_card {L : ℕ} (i : Fin L) :
    Fintype.card (CoarseVertex (localFastWorld L) i) = 3^(L-i.val) := by
  rcases i with ⟨_ | j,hj⟩
  · simp [CoarseVertex]
  · change Fintype.card (SCCQuotient ((localFastWorld L).layer ⟨j,by omega⟩)) = 3^(L-(j+1))
    rw [local_fast_stratified_scc_count]
    congr 1
    simp
    omega

theorem local_fast_top_tournament {L : ℕ} (hL : 0 < L) :
    IsTournament (CoarseGraph (localFastWorld L) ⟨L-1, by omega⟩) := by
  classical
  let i : Fin L := ⟨L-1,by omega⟩
  let X := CoarseVertex (localFastWorld L) i
  let E := CoarseGraph (localFastWorld L) i
  have hor (u v : X) (h : E u v) : ¬ E v u := by
    rcases i with ⟨_ | k,hk⟩
    · exact fun hb => three_digit_oriented _ _ ((coarse_zero_iff hk _ _).mp h).1
        ((coarse_zero_iff hk _ _).mp hb).1
    · intro hb
      obtain ⟨u,rfl⟩ := Quotient.mk_surjective u
      obtain ⟨v,rfl⟩ := Quotient.mk_surjective v
      exact three_digit_oriented _ _
        ((ternary_coarse_iff ⟨k+1,hk⟩ (by simp) u v).mp h).1
        ((ternary_coarse_iff ⟨k+1,hk⟩ (by simp) v u).mp hb).1
  have hir (u : X) : ¬ E u u := fun h => hor u u h h
  have hcard : Fintype.card X = 3 := by
    change Fintype.card (CoarseVertex (localFastWorld L) i) = _
    rw [local_fast_coarse_card, show L-i.val = 1 by dsimp [i]; omega]
    norm_num
  refine ⟨hir,hor,?_⟩
  intro a v hav
  obtain ⟨h1,h2⟩ := local_fast_coarse_disjoint_triangles i
  obtain ⟨b,hab,_⟩ := h1 a
  obtain ⟨c,hbc,hca⟩ := h2 a b hab
  have hnab : a ≠ b := fun e => hir a (e ▸ hab)
  have hnbc : b ≠ c := fun e => hir b (e ▸ hbc)
  have hnca : c ≠ a := fun e => hir c (e ▸ hca)
  let f : Fin 3 → X := ![a,b,c]
  have hinj : Function.Injective f := by
    intro j k he
    fin_cases j <;> fin_cases k <;> simp_all [f, Ne.symm hnab, Ne.symm hnbc, Ne.symm hnca]
  have hs : Function.Surjective f :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simp [hcard]))).mp hinj
  obtain ⟨k,rfl⟩ := hs v
  fin_cases k
  · exact (hav rfl).elim
  · exact Or.inl hab
  · exact Or.inr hca

end SparseHierarchy

end TongWorld.TemporalSelection
