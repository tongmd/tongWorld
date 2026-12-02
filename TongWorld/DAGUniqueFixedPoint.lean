import TongWorld.GeneralGraphSelection

namespace TongWorld.TemporalSelection

variable {V : Type*}

def RespectsGraph (E : V → V → Prop) (F : V → (V → Bool) → Bool) : Prop :=
  ∀ v x y, (∀ u, E u v → x u = y u) → F v x = F v y

def IsFixedPoint (F : V → (V → Bool) → Bool) (x : V → Bool) : Prop :=
  ∀ v, x v = F v x

def HasBistableMemory (E : V → V → Prop) : Prop :=
  ∃ F, RespectsGraph E F ∧ ∃ x y, x ≠ y ∧ IsFixedPoint F x ∧ IsFixedPoint F y

theorem dag_wellFounded [Finite V] {E : V → V → Prop} (h : DAG E) :
    WellFounded E := by
  letI : IsStrictOrder V (Relation.TransGen E) :=
    { irrefl := h, trans := fun _ _ _ => Relation.TransGen.trans }
  exact Subrelation.wf (fun h => Relation.TransGen.single h)
    (Set.wellFoundedOn_univ.mp Set.finite_univ.wellFoundedOn)

theorem dag_unique_fixed_point [Finite V] {E : V → V → Prop}
    {F : V → (V → Bool) → Bool} (h : DAG E) (hF : RespectsGraph E F) :
    ∃! x, IsFixedPoint F x := by
  classical
  let wf := dag_wellFounded h
  let step (v : V) (prev : ∀ u, E u v → Bool) :=
    F v (fun u => if hu : E u v then prev u hu else false)
  let x := wf.fix step
  have hx : IsFixedPoint F x := by
    intro v
    change wf.fix step v = F v x
    rw [WellFounded.fix_eq]
    exact hF v _ _ (fun u hu => by simp [step, hu, x])
  refine ⟨x, hx, fun y hy => funext fun v => ?_⟩
  induction v using wf.induction with
  | h v ih => exact (hy v).trans ((hF v y x ih).trans (hx v).symm)

theorem dag_no_bistable_memory [Finite V] {E : V → V → Prop} (h : DAG E) :
    ¬ HasBistableMemory E := by
  rintro ⟨F, hF, x, y, hne, hx, hy⟩
  obtain ⟨_, _, hu⟩ := dag_unique_fixed_point h hF
  exact hne ((hu x hx).trans (hu y hy).symm)

/-- A nonempty block with an internal predecessor at every vertex. -/
structure FeedbackBlock (E : V → V → Prop) where
  carrier : Set V
  nonempty : carrier.Nonempty
  predecessor : ∀ v ∈ carrier, ∃ u ∈ carrier, E u v

theorem simple_cycle_feedback_block {E : V → V → Prop} {a : V} {l : List V}
    (hc : SimpleDirectedCycle E a l) :
    ∃ B : FeedbackBlock E, B.carrier = {v | v ∈ a :: l} := by
  have aux : ∀ (v : V) (t : List V), List.Chain (flip E) v (t ++ [a]) →
      ∀ w ∈ v :: t, ∃ u ∈ a :: (v :: t), E u w := by
    intro v t
    induction t generalizing v with
    | nil =>
      intro h w hw
      have e : w = v := by simpa using hw
      subst w
      exact ⟨a, by simp, (List.chain_cons.mp h).1⟩
    | cons z t ih =>
      intro h w hw
      obtain ⟨he, ht⟩ := List.chain_cons.mp h
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨z, by simp, he⟩
      · obtain ⟨u, hu, he⟩ := ih z ht w hw
        exact ⟨u, by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons.mpr (Or.inl rfl)
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hu))), he⟩
  refine ⟨⟨{v | v ∈ (a :: l)}, ⟨a, List.mem_cons_self⟩, ?_⟩, rfl⟩
  intro v hv
  obtain ⟨u, hu, he⟩ := aux a l hc.2.2 v hv
  refine ⟨u, ?_, he⟩
  change u ∈ (a :: l)
  rcases List.mem_cons.mp hu with h | h
  · exact List.mem_cons.mpr (Or.inl h)
  · exact h

theorem disjoint_cycles_multi_memory {E : V → V → Prop} {m : ℕ}
    (B : Fin m → FeedbackBlock E)
    (hd : ∀ i j, i ≠ j → Disjoint (B i).carrier (B j).carrier) :
    ∃ F, RespectsGraph E F ∧ Nonempty ((Fin m → Bool) ↪ {x // IsFixedPoint F x}) := by
  classical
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
  let F (v : V) (x : V → Bool) :=
    if h : ∃ i, v ∈ (B i).carrier then x (parent v h) else false
  let state (bits : Fin m → Bool) (v : V) :=
    (index v).elim false bits
  have hf (bits : Fin m → Bool) : IsFixedPoint F (state bits) := by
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

theorem cycle_has_bistable_memory {E : V → V → Prop} {a : V} {l : List V}
    (hc : SimpleDirectedCycle E a l) : HasBistableMemory E := by
  obtain ⟨B, _⟩ := simple_cycle_feedback_block hc
  obtain ⟨F, hF, ⟨f⟩⟩ := disjoint_cycles_multi_memory (m := 1) (fun _ => B)
    (fun i j h => (h (Subsingleton.elim i j)).elim)
  refine ⟨F, hF, (f fun _ => false).1, (f fun _ => true).1, ?_,
    (f fun _ => false).2, (f fun _ => true).2⟩
  intro he
  have he' := f.injective (Subtype.ext he)
  exact Bool.noConfusion (congrFun he' 0)

end TongWorld.TemporalSelection
