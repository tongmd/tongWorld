import TongWorld.HierarchicalPatternSelection
import TongWorld.DisjointTriangleSelection

/-! Feedback sets bound autonomous Boolean memory. Triangle-minimal
tournaments attain this bound via disjoint strongly connected modules. -/
namespace TongWorld.TemporalSelection

open scoped BigOperators

variable {V : Type*} {E : V → V → Prop}

def HasMultiBitMemory (E : V → V → Prop) (m : ℕ) : Prop :=
  ∃ F, RespectsGraph E F ∧ Nonempty ((Fin m → Bool) ↪ {x // IsFixedPoint F x})

theorem fixedPoint_restrict_injective [Finite V] [DecidableEq V]
    {S : Finset V} (hS : IsFeedbackVertexSet E S)
    {F : V → (V → Bool) → Bool} (hF : RespectsGraph E F) :
    Function.Injective (fun x : {x // IsFixedPoint F x} => fun v : S => x.val v) := by
  intro x y he
  apply Subtype.ext
  funext v
  induction v using (dag_wellFounded hS).induction with
  | h v ih =>
    by_cases hv : v ∈ S
    · exact congrFun he ⟨v, hv⟩
    · exact (x.property v).trans ((hF v _ _ fun u hu => ih u ⟨hu, hv⟩).trans
        (y.property v).symm)

theorem fixedPoint_card_le_pow_fvs [Fintype V] [DecidableEq V]
    {S : Finset V} (hS : IsFeedbackVertexSet E S)
    {F : V → (V → Bool) → Bool} (hF : RespectsGraph E F) :
    Nat.card {x // IsFixedPoint F x} ≤ 2 ^ S.card := by
  classical
  have h := Fintype.card_le_of_injective _ (fixedPoint_restrict_injective hS hF)
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using h

theorem multibit_memory_requires_fvs [Fintype V] [DecidableEq V]
    {m : ℕ} {S : Finset V} (hm : HasMultiBitMemory E m)
    (hS : IsFeedbackVertexSet E S) : m ≤ S.card := by
  classical
  obtain ⟨F, hF, ⟨f⟩⟩ := hm
  have h := Fintype.card_le_of_injective _ ((fixedPoint_restrict_injective hS hF).comp f.injective)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe] at h
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp h

theorem cyclePacking_implies_multibit_memory [DecidableEq V] {m : ℕ}
    (hc : Nonempty (CyclePacking E m)) : HasMultiBitMemory E m := by
  classical
  obtain ⟨C⟩ := hc
  choose B hB using fun i => simple_cycle_feedback_block (C.cycle i)
  refine disjoint_cycles_multi_memory B ?_
  intro i j hij
  rw [hB i, hB j]
  exact Set.disjoint_left.mpr fun v hv hw =>
    Finset.disjoint_left.mp (C.disjoint i j hij) (List.mem_toFinset.mpr hv)
      (List.mem_toFinset.mpr hw)

variable [DecidableEq V]

def IsDirectedTriangle (E : V → V → Prop) (T : Finset V) : Prop :=
  T.card = 3 ∧ ∃ a b c, T = {a, b, c} ∧ E a b ∧ E b c ∧ E c a

theorem directedTriangle_of_edges (hE : IsTournament E) {a b c : V}
    (hab : E a b) (hbc : E b c) (hca : E c a) :
    IsDirectedTriangle E {a, b, c} := by
  obtain ⟨hab', hbc', hca'⟩ := triangle_vertices_distinct E hE hab hbc hca
  exact ⟨by simp [hab', hbc', hca'.symm], a, b, c, rfl, hab, hbc, hca⟩

theorem directedTriangle_vertices_sameSCC {T : Finset V} (hT : IsDirectedTriangle E T)
    {a b : V} (ha : a ∈ T) (hb : b ∈ T) : SameSCC E a b := by
  obtain ⟨_, u, v, w, rfl, huv, hvw, hwu⟩ := hT
  let r : Reaches E u v := .single huv
  let s : Reaches E v w := .single hvw
  let t : Reaches E w u := .single hwu
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first
    | exact ⟨.refl, .refl⟩
    | exact ⟨r, s.trans t⟩
    | exact ⟨r.trans s, t⟩
    | exact ⟨s.trans t, r⟩
    | exact ⟨s, t.trans r⟩
    | exact ⟨t, r.trans s⟩
    | exact ⟨t.trans r, s⟩

variable [Fintype V]

noncomputable def directedTriangles (E : V → V → Prop) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (IsDirectedTriangle E)

@[simp] theorem mem_directedTriangles {T : Finset V} :
    T ∈ directedTriangles E ↔ IsDirectedTriangle E T := by
  classical
  simp [directedTriangles]

theorem tournament_dag_iff_no_triangles (hE : IsTournament E) :
    DAG E ↔ directedTriangles E = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro T hT
    obtain ⟨_, a, b, c, _, hab, hbc, hca⟩ := mem_directedTriangles.mp hT
    exact h a ((Relation.TransGen.single hab).tail hbc |>.tail hca)
  · intro h
    apply triangle_free_acyclic E hE
    rintro ⟨a, b, c, hab, hbc, hca⟩
    have ht := mem_directedTriangles.mpr (directedTriangle_of_edges hE hab hbc hca)
    simp [h] at ht

/-- Hitting every triangle destroys all cycles. An edge into the feedback set
is absent in the residual relation, so a residual loop lies in the complement. -/
theorem fvs_of_hits_triangles (hE : IsTournament E) (S : Finset V)
    (hS : ∀ T ∈ directedTriangles E, ∃ v ∈ T, v ∈ S) : IsFeedbackVertexSet E S := by
  let R : V → V → Prop := fun u v => E u v ∧ u ∉ S ∧ v ∉ S
  intro a ha
  have hend : ∀ {u v}, Relation.TransGen (fun u v => E u v ∧ v ∉ S) u v → v ∉ S := by
    intro u v h
    cases h with
    | single h => exact h.2
    | tail _ h => exact h.2
  have lift : ∀ {u v}, Relation.TransGen (fun u v => E u v ∧ v ∉ S) u v →
      u ∉ S → Relation.TransGen R u v := by
    intro u v h hu
    induction h with
    | single h => exact .single ⟨h.1, hu, h.2⟩
    | tail hr h ih => exact (ih).tail ⟨h.1, hend hr, h.2⟩
  have ht : Transitive R := by
    intro u v w huv hvw
    refine ⟨?_, huv.2.1, hvw.2.2⟩
    have hne : u ≠ w := fun he => hE.2.1 u v huv.1 (he ▸ hvw.1)
    rcases hE.2.2 u w hne with he | he
    · exact he
    · obtain ⟨z, hz, hzS⟩ := hS _ (mem_directedTriangles.mpr
        (directedTriangle_of_edges hE huv.1 hvw.1 he))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (huv.2.1 hzS).elim
      · exact (huv.2.2 hzS).elim
      · exact (hvw.2.2 hzS).elim
  exact (hE.1 a) (Relation.transGen_minimal ht (fun _ _ h => h) (lift ha (hend ha))).1

theorem fvs_le_card_directedTriangles (hE : IsTournament E) :
    ∃ S : Finset V, IsFeedbackVertexSet E S ∧ S.card ≤ (directedTriangles E).card := by
  classical
  let pick (T : Finset V) (h : T ∈ directedTriangles E) : V :=
    (Finset.card_pos.mp (by rw [(mem_directedTriangles.mp h).1]; decide)).choose
  let S := (directedTriangles E).attach.image (fun T => pick T.val T.property)
  refine ⟨S, fvs_of_hits_triangles hE S ?_, ?_⟩
  · intro T hT
    exact ⟨pick T hT, Exists.choose_spec (Finset.card_pos.mp
      (by rw [(mem_directedTriangles.mp hT).1]; decide)),
      Finset.mem_image.mpr ⟨⟨T, hT⟩, Finset.mem_attach _ _, rfl⟩⟩
  · exact Finset.card_image_le.trans (by simp)

theorem multibit_memory_le_card_directedTriangles {m : ℕ}
    (hE : IsTournament E) (hm : HasMultiBitMemory E m) :
    m ≤ (directedTriangles E).card := by
  obtain ⟨S, hS, hc⟩ := fvs_le_card_directedTriangles hE
  exact (multibit_memory_requires_fvs hm hS).trans hc

theorem overlapping_triangles_strict_fvs (hE : IsTournament E)
    {T U : Finset V} (hT : T ∈ directedTriangles E) (hU : U ∈ directedTriangles E)
    (hne : T ≠ U) (hd : ¬ Disjoint T U) :
    ∃ S : Finset V, IsFeedbackVertexSet E S ∧ S.card < (directedTriangles E).card := by
  classical
  obtain ⟨v, hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hd
  obtain ⟨hvT, hvU⟩ := Finset.mem_inter.mp hv
  let R := ((directedTriangles E).erase T).erase U
  have hR : ∀ A ∈ R, A.Nonempty := fun A hA =>
    Finset.card_pos.mp (by rw [(mem_directedTriangles.mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))).1]; decide)
  let pick (A : R) : V := (hR A.val A.property).choose
  let S := insert v (R.attach.image pick)
  refine ⟨S, fvs_of_hits_triangles hE S ?_, ?_⟩
  · intro A hA
    by_cases ha : A = T
    · subst A
      exact ⟨v, hvT, Finset.mem_insert_self _ _⟩
    by_cases hb : A = U
    · subst A
      exact ⟨v, hvU, Finset.mem_insert_self _ _⟩
    have hr : A ∈ R := Finset.mem_erase.mpr ⟨hb, Finset.mem_erase.mpr ⟨ha, hA⟩⟩
    exact ⟨pick ⟨A, hr⟩, (hR A hr).choose_spec, Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨A, hr⟩, Finset.mem_attach _ _, rfl⟩)⟩
  · have hc := Finset.card_insert_le (s := R.attach.image pick) (a := v)
    have hi : (R.attach.image pick).card ≤ R.card := Finset.card_image_le.trans (by simp)
    have hr : U ∈ (directedTriangles E).erase T := Finset.mem_erase.mpr ⟨hne.symm, hU⟩
    have h₁ := Finset.card_erase_add_one hr
    have h₂ := Finset.card_erase_add_one hT
    change R.card + 1 = _ at h₁
    change (insert v (R.attach.image pick)).card < _
    omega

def ModularTournament (E : V → V → Prop) (m : ℕ) : Prop :=
  IsTournament E ∧ (directedTriangles E).card = m ∧
    ∀ T ∈ directedTriangles E, ∀ U ∈ directedTriangles E, T ≠ U → Disjoint T U

theorem min_triangles_rigidity (hE : IsTournament E) {m : ℕ}
    (hmin : ∀ S, IsFeedbackVertexSet E S → m ≤ S.card) :
    m ≤ (directedTriangles E).card ∧
      ((directedTriangles E).card = m ↔ ModularTournament E m) := by
  obtain ⟨S, hS, hcard⟩ := fvs_le_card_directedTriangles hE
  refine ⟨(hmin S hS).trans hcard, ?_, fun h => h.2.1⟩
  intro hc
  refine ⟨hE, hc, fun T hT U hU hne => ?_⟩
  by_contra hd
  obtain ⟨S, hS, hlt⟩ := overlapping_triangles_strict_fvs hE hT hU hne hd
  exact (not_lt_of_ge (hmin S hS)) (hc ▸ hlt)

theorem modularTournament_has_multibit_memory {m : ℕ} (h : ModularTournament E m) :
    HasMultiBitMemory E m := by
  classical
  let index := Fintype.equivFinOfCardEq ((Fintype.card_coe (directedTriangles E)).trans h.2.1)
  let T (i : Fin m) := index.symm i
  have ht : ∀ i : Fin m, IsDirectedTriangle E (T i).val :=
    fun i => mem_directedTriangles.mp (T i).property
  have pred : ∀ (A : Finset V), IsDirectedTriangle E A →
      ∀ v ∈ A, ∃ u ∈ A, E u v := by
    rintro A ⟨_, a, b, c, rfl, hab, hbc, hca⟩ v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨c, by simp, hca⟩
    · exact ⟨a, by simp, hab⟩
    · exact ⟨b, by simp, hbc⟩
  refine disjoint_cycles_multi_memory
    (fun i => ⟨(T i).val, Finset.card_pos.mp (by rw [(ht i).1]; decide), pred _ (ht i)⟩) ?_
  intro i j hij
  have hn : (T i).val ≠ (T j).val := fun he => hij (index.symm.injective (Subtype.ext he))
  exact Finset.disjoint_coe.mpr (h.2.2 _ (T i).property _ (T j).property hn)

omit [Fintype V] in
theorem modularTournament_condensation_total_order (hE : IsTournament E) :
    Std.Total (CondensationLe E) := by
  constructor
  intro a b
  induction a, b using Quotient.inductionOn₂ with
  | _ u v =>
    by_cases he : u = v
    · subst v
      exact Or.inl Relation.ReflTransGen.refl
    · exact (hE.2.2 u v he).imp Relation.ReflTransGen.single Relation.ReflTransGen.single


/-- The vertex set of the component containing the given vertex. -/
noncomputable def sccVertices (E : V → V → Prop) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (SameSCC E v)

omit [DecidableEq V] in
@[simp] theorem mem_sccVertices {v u : V} :
    u ∈ sccVertices E v ↔ SameSCC E v u := by
  classical
  simp [sccVertices]

omit [DecidableEq V] in
private theorem reaches_stays_in_scc {v a b : V} (ha : SameSCC E v a)
    (hb : SameSCC E v b) (hab : Reaches E a b) :
    Relation.ReflTransGen (fun u w : sccVertices E v => E u.val w.val)
      ⟨a, mem_sccVertices.mpr ha⟩ ⟨b, mem_sccVertices.mpr hb⟩ := by
  induction hab with
  | refl => exact .refl
  | @tail c b hac hcb ih =>
    have hc : SameSCC E v c := ⟨ha.1.trans hac, (Relation.ReflTransGen.single hcb).trans hb.2⟩
    exact (ih hc).tail hcb

private theorem scc_nontrivial_triangle (hE : IsTournament E) {v : V}
    (hn : 1 < (sccVertices E v).card) :
    ∃ T ∈ directedTriangles E, T ⊆ sccVertices E v := by
  let C := sccVertices E v
  let R : C → C → Prop := fun u w => E u.val w.val
  have hR : IsTournament R := ⟨fun u => hE.1 u.val,
    fun u w => hE.2.1 u.val w.val, fun u w h => hE.2.2 u.val w.val
      (fun he => h (Subtype.ext he))⟩
  have h : ¬ DAG R := by
    intro hd
    have he : Subsingleton C := ⟨fun u w => (dag_iff_singleton_scc R hR.1).mp hd _ _ ⟨
      reaches_stays_in_scc (mem_sccVertices.mp u.property) (mem_sccVertices.mp w.property)
        ((mem_sccVertices.mp u.property).2.trans (mem_sccVertices.mp w.property).1),
      reaches_stays_in_scc (mem_sccVertices.mp w.property) (mem_sccVertices.mp u.property)
        ((mem_sccVertices.mp w.property).2.trans (mem_sccVertices.mp u.property).1)⟩⟩
    have hc := Fintype.card_le_one_iff_subsingleton.mpr he
    rw [Fintype.card_coe] at hc
    exact (not_le_of_gt hn) hc
  have htri : HasDirectedTriangle R := Classical.byContradiction fun ht =>
    h (triangle_free_acyclic R hR ht)
  obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
  refine ⟨{a.val, b.val, c.val}, mem_directedTriangles.mpr
    (directedTriangle_of_edges hE hab hbc hca), ?_⟩
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact a.property
  · exact b.property
  · exact c.property

theorem scc_size_ge_four_has_overlapping_triangles (hE : IsTournament E) (v : V)
    (hcard : 4 ≤ (sccVertices E v).card) :
    ∃ T ∈ directedTriangles E, ∃ U ∈ directedTriangles E,
      T ⊆ sccVertices E v ∧ U ⊆ sccVertices E v ∧ T ≠ U ∧ ¬ Disjoint T U := by
  classical
  let C := sccVertices E v
  obtain ⟨T, hT, hTC⟩ := scc_nontrivial_triangle hE (v := v) (by omega)
  obtain ⟨hc, a, b, c, rfl, hab, hbc, hca⟩ := mem_directedTriangles.mp hT
  let T : Finset V := {a, b, c}
  change T ∈ directedTriangles E at hT
  change T ⊆ C at hTC
  change T.card = 3 at hc
  have ha : a ∈ T := by simp [T]
  have hb : b ∈ T := by simp [T]
  have hcc : c ∈ T := by simp [T]
  by_contra h
  have noOther {u w z : V} (hu : u ∈ C) (hw : w ∈ C) (hz : z ∈ C)
      (huw : E u w) (hwz : E w z) (hzu : E z u) (huT : u ∈ T) (hwT : w ∉ T) :
      False := by
    let U : Finset V := {u, w, z}
    have hU := mem_directedTriangles.mpr (directedTriangle_of_edges hE huw hwz hzu)
    apply h
    refine ⟨T, hT, U, hU, hTC, ?_, ?_, ?_⟩
    · intro t ht
      simp [U] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · intro he
      exact hwT (he ▸ (show w ∈ U by simp [U]))
    · intro hd
      exact Finset.disjoint_left.mp hd huT (show u ∈ U by simp [U])
  have uniform (w : V) (hw : w ∈ C) (hn : w ∉ T) :
      (∀ u ∈ T, E u w) ∨ (∀ u ∈ T, E w u) := by
    have oa := hE.2.2 a w (fun he => hn (he ▸ ha))
    have ob := hE.2.2 b w (fun he => hn (he ▸ hb))
    have oc := hE.2.2 c w (fun he => hn (he ▸ hcc))
    have na (h₁ : E a w) (h₂ : E w c) :=
      noOther (hTC ha) hw (hTC hcc) h₁ h₂ hca ha hn
    have nb (h₁ : E b w) (h₂ : E w a) :=
      noOther (hTC hb) hw (hTC ha) h₁ h₂ hab hb hn
    have nc (h₁ : E c w) (h₂ : E w b) :=
      noOther (hTC hcc) hw (hTC hb) h₁ h₂ hbc hcc hn
    simp only [T, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    tauto
  let P (u : V) : Prop := u ∈ T ∨ (∀ t ∈ T, E t u)
  have step {u w : V} (hu : u ∈ C) (hw : w ∈ C) (hp : P u) (he : E u w) : P w := by
    by_cases ht : w ∈ T
    · exact Or.inl ht
    rcases uniform w hw ht with hw' | hw'
    · exact Or.inr hw'
    · exfalso
      rcases hp with hu' | hu'
      · exact hE.2.1 _ _ he (hw' _ hu')
      · exact noOther (hTC ha) hu hw (hu' a ha) he (hw' a ha) ha
          (fun hmem => hE.1 u (hu' u hmem))
  have allP {u w : V} (hu : SameSCC E v u) (hw : SameSCC E v w)
      (r : Reaches E u w) (hp : P u) : P w := by
    induction r with
    | refl => exact hp
    | @tail z w huz hzw ih =>
      have hz : SameSCC E v z := ⟨hu.1.trans huz, (Relation.ReflTransGen.single hzw).trans hw.2⟩
      exact step (mem_sccVertices.mpr hz) (mem_sccVertices.mpr hw) (ih hz) hzw
  have hv (w : V) (hw : w ∈ C) : P w :=
    allP (mem_sccVertices.mp (hTC ha)) (mem_sccVertices.mp hw)
      ((mem_sccVertices.mp (hTC ha)).2.trans (mem_sccVertices.mp hw).1) (Or.inl ha)
  have hex : ∃ w ∈ C, w ∉ T := by
    by_contra hn
    push_neg at hn
    have hh := Finset.card_le_card (show C ⊆ T from hn)
    change 4 ≤ C.card at hcard
    omega
  obtain ⟨w, hw, hwt⟩ := hex
  -- If all outside vertices lose to T, an outside vertex cannot return to T.
  have stay {u z : V} (hn : u ∉ T) (hp : P u) (he : E u z) : z ∉ T := by
    intro ht
    exact hE.2.1 _ _ he ((hp.resolve_left hn) z ht)
  have avoid {z : V} (hz : SameSCC E v z) (r : Reaches E w z) : z ∉ T := by
    induction r with
    | refl => exact hwt
    | @tail u z hwu huz ih =>
      have hu : SameSCC E v u :=
        ⟨(mem_sccVertices.mp hw).1.trans hwu, (Relation.ReflTransGen.single huz).trans hz.2⟩
      exact stay (ih hu) (hv _ (mem_sccVertices.mpr hu)) huz
  exact avoid (mem_sccVertices.mp (hTC ha))
    ((mem_sccVertices.mp hw).2.trans (mem_sccVertices.mp (hTC ha)).1) ha

theorem modularTournament_no_giant_scc {m : ℕ} (h : ModularTournament E m) (v : V) :
    (sccVertices E v).card = 1 ∨
      (sccVertices E v).card = 3 ∧ sccVertices E v ∈ directedTriangles E := by
  have hn : 0 < (sccVertices E v).card :=
    Finset.card_pos.mpr ⟨v, mem_sccVertices.mpr ⟨.refl, .refl⟩⟩
  have hsmall : (sccVertices E v).card < 4 := by
    by_contra! hlarge
    obtain ⟨T, hT, U, hU, _, _, hne, hd⟩ :=
      scc_size_ge_four_has_overlapping_triangles h.1 v hlarge
    exact hd (h.2.2 T hT U hU hne)
  by_cases ho : (sccVertices E v).card = 1
  · exact Or.inl ho
  · obtain ⟨T, hT, hsub⟩ := scc_nontrivial_triangle h.1 (v := v) (by omega)
    have ht := (mem_directedTriangles.mp hT).1
    have hle := Finset.card_le_card hsub
    have he := Finset.eq_of_subset_of_card_le hsub (by omega : (sccVertices E v).card ≤ T.card)
    exact Or.inr ⟨by omega, he ▸ hT⟩


noncomputable instance sccQuotientFintype [Fintype V] (E : V → V → Prop) :
    Fintype (SCCQuotient E) := by
  classical
  exact Fintype.ofSurjective (Quotient.mk (sccSetoid E)) Quotient.mk_surjective

theorem modularTournament_scc_depth {m : ℕ} (h : ModularTournament E m) :
    3 * m ≤ Fintype.card V ∧ Fintype.card (SCCQuotient E) = Fintype.card V - 2 * m := by
  classical
  let q := Quotient.mk (sccSetoid E)
  let C (i : SCCQuotient E) := Finset.univ.filter (fun v => q v = i)
  have hC (v : V) : C (q v) = sccVertices E v := by
    ext u
    simpa [C] using (show q u = q v ↔ SameSCC E v u from
      ⟨fun he => Quotient.exact he.symm, fun he => (Quotient.sound he).symm⟩)
  have hc (i : SCCQuotient E) : (C i).card = 1 ∨
      (C i).card = 3 ∧ C i ∈ directedTriangles E := by
    obtain ⟨v, rfl⟩ := Quotient.mk_surjective i
    rw [hC]
    exact modularTournament_no_giant_scc h v
  let M := Finset.univ.filter (fun i => (C i).card = 3)
  have himage : M.image C = directedTriangles E := by
    ext T
    constructor
    · intro hT
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hT
      have hi' := (Finset.mem_filter.mp hi).2
      rcases hc i with hn | ht
      · omega
      · exact ht.2
    · intro hT
      have htri := mem_directedTriangles.mp hT
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [htri.1]; decide)
      have hsub : T ⊆ C (q v) := by
        rw [hC]
        exact fun u hu => mem_sccVertices.mpr (directedTriangle_vertices_sameSCC htri hv hu)
      have hle := Finset.card_le_card hsub
      have hthree := htri.1
      rcases hc (q v) with hn | hn
      · omega
      · have he := Finset.eq_of_subset_of_card_le hsub (by omega : (C (q v)).card ≤ T.card)
        exact Finset.mem_image.mpr ⟨q v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.1⟩, he.symm⟩
  have hi : Function.Injective C := by
    intro i j he
    obtain ⟨v, hv⟩ := Quotient.mk_surjective i
    have hvi : v ∈ C i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have hvj : v ∈ C j := he ▸ hvi
    exact hv.symm.trans (Finset.mem_filter.mp hvj).2
  have hm : M.card = m := by
    rw [← Finset.card_image_of_injective M hi, himage, h.2.1]
  have hs : Fintype.card V = ∑ i : SCCQuotient E, (C i).card := by
    classical
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := q) (t := Finset.univ) (by simp)
  have hsplit : (∑ i : SCCQuotient E, (C i).card) =
      ∑ i : SCCQuotient E, (1 + if i ∈ M then 2 else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    rcases hc i with hn | hn
    · simp [M, hn]
    · simp [M, hn.1]
  rw [hsplit, Finset.sum_add_distrib] at hs
  have hterm : (∑ i : SCCQuotient E, if i ∈ M then (2 : ℕ) else 0) = M.card * 2 := by
    rw [← Finset.sum_filter, Finset.sum_const]
    simp
  rw [hterm, hm] at hs
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hs
  have hmle : m ≤ Fintype.card (SCCQuotient E) := hm ▸ Finset.card_le_univ M
  change Fintype.card V = Fintype.card (SCCQuotient E) + m * 2 at hs
  omega

theorem modularTournament_depth_ge_third {m : ℕ} (h : ModularTournament E m) :
    Fintype.card V / 3 ≤ Fintype.card (SCCQuotient E) := by
  obtain ⟨hn,hd⟩ := modularTournament_scc_depth h
  rw [hd]
  omega

/-- Increasing edges with the edge from the final vertex to zero reversed. -/
def giantTournamentEdge {n : ℕ} (u v : Fin n) : Prop :=
  (u.val < v.val ∧ ¬ (u.val = 0 ∧ v.val + 1 = n)) ∨
    (v.val = 0 ∧ u.val + 1 = n ∧ u.val ≠ 0)

theorem giant_scc_counterexample_at_budget_one (n : ℕ) (hn : 4 ≤ n) :
    let z : Fin n := ⟨0, by omega⟩
    let E := @giantTournamentEdge n
    IsTournament E ∧ IsFeedbackVertexSet E {z} ∧
      (∀ S, IsFeedbackVertexSet E S → 1 ≤ S.card) ∧
      ¬ Nonempty (CyclePacking E 2) ∧
      Fintype.card (SCCQuotient E) = 1 := by
  intro z E
  have hz : z.val = 0 := rfl
  have hT : IsTournament E := by
    refine ⟨?_, ?_, ?_⟩
    · intro u
      have hu := u.isLt
      unfold E giantTournamentEdge
      omega
    · intro u v
      have hu := u.isLt
      have hv := v.isLt
      unfold E giantTournamentEdge
      omega
    · intro u v hne
      have huv : u.val ≠ v.val := fun h => hne (Fin.ext h)
      have hu := u.isLt
      have hv := v.isLt
      unfold E giantTournamentEdge
      omega
  have hf : IsFeedbackVertexSet E {z} := by
    intro v hv
    have hs : ∀ u w, (E u w ∧ w ∉ ({z} : Finset (Fin n))) → u.val < w.val := by
      intro u w he
      have hw : w.val ≠ 0 := fun hw => he.2 (Finset.mem_singleton.mpr (Fin.ext (hw.trans hz.symm)))
      exact he.1.elim And.left (fun h => (hw h.1).elim)
    have hlt : Transitive (fun u w : Fin n => u.val < w.val) := fun _ _ _ => Nat.lt_trans
    exact (Nat.lt_irrefl _) (Relation.transGen_minimal hlt hs hv)
  let first : Fin n := ⟨1, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hfirst : first.val = 1 := rfl
  have hlast : last.val = n - 1 := rfl
  have ha : E z first := by unfold E giantTournamentEdge; omega
  have hb : E first last := by unfold E giantTournamentEdge; omega
  have hc : E last z := by unfold E giantTournamentEdge; omega
  have hm : HasMultiBitMemory E 1 := by
    let B : FeedbackBlock E := {
      carrier := {v | v = z ∨ v = first ∨ v = last}
      nonempty := ⟨z, Or.inl rfl⟩
      predecessor := by
        intro v hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨last, Or.inr (Or.inr rfl), hc⟩
        · exact ⟨z, Or.inl rfl, ha⟩
        · exact ⟨first, Or.inr (Or.inl rfl), hb⟩ }
    exact disjoint_cycles_multi_memory (fun _ : Fin 1 => B)
      (fun i j h => (h (Subsingleton.elim i j)).elim)
  refine ⟨hT, hf, fun _ hs => multibit_memory_requires_fvs hm hs, ?_, ?_⟩
  · intro hp
    have := multibit_memory_requires_fvs (cyclePacking_implies_multibit_memory hp) hf
    simp at this
  · apply Fintype.card_eq_one_iff.mpr
    refine ⟨Quotient.mk _ z, ?_⟩
    intro q
    obtain ⟨u, rfl⟩ := Quotient.mk_surjective q
    apply Quotient.sound
    have hforward : Reaches E z u := by
      by_cases he : u = z
      · subst u
        exact .refl
      by_cases hu : u = last
      · subst u
        exact (Relation.ReflTransGen.single ha).tail hb
      have hz' : u.val ≠ 0 := fun e => he (Fin.ext (e.trans hz.symm))
      have hl' : u.val ≠ n - 1 := fun e => hu (Fin.ext (e.trans hlast.symm))
      have hu' := u.isLt
      apply Relation.ReflTransGen.single
      unfold E giantTournamentEdge
      omega
    have hback : Reaches E u z := by
      by_cases he : u = z
      · subst u
        exact .refl
      by_cases hu : u = last
      · subst u
        exact .single hc
      have hu' := u.isLt
      have hl' : u.val ≠ n - 1 := fun e => hu (Fin.ext (e.trans hlast.symm))
      have hed : E u last := by unfold E giantTournamentEdge; omega
      exact (Relation.ReflTransGen.single hed).tail hc
    exact ⟨hback, hforward⟩


/-- Consecutive full triples are cyclic. Other edges are increasing. -/
def modularTournamentEdge (m : ℕ) {n : ℕ} (u v : Fin n) : Prop :=
  let same := u.val / 3 = v.val / 3 ∧ u.val / 3 < m
  (same ∧ (u.val + 1) % 3 = v.val % 3) ∨ (¬ same ∧ u.val < v.val)

theorem modularTournament_exists (n m : ℕ) (hm : 3 * m ≤ n) :
    ModularTournament (@modularTournamentEdge m n) m := by
  classical
  let E := @modularTournamentEdge m n
  have hT : IsTournament E := by
    refine ⟨?_, ?_, ?_⟩
    · intro u
      unfold E modularTournamentEdge
      dsimp
      omega
    · intro u v
      unfold E modularTournamentEdge
      dsimp
      omega
    · intro u v hne
      have hn : u.val ≠ v.val := fun he => hne (Fin.ext he)
      unfold E modularTournamentEdge
      dsimp
      omega
  let vertex (i : Fin m) (j : Fin 3) : Fin n :=
    ⟨3 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  have hv (i : Fin m) (j : Fin 3) : (vertex i j).val = 3 * i.val + j.val := rfl
  let B (i : Fin m) : Finset (Fin n) := {vertex i 0, vertex i 1, vertex i 2}
  have block_mem (i : Fin m) (u : Fin n) : u ∈ B i ↔ u.val / 3 = i.val := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hv]
    change (u.val = 3*i.val + 0 ∨ u.val = 3*i.val + 1 ∨ u.val = 3*i.val + 2) ↔ _
    omega
  have hB (i : Fin m) : B i ∈ directedTriangles E := by
    have hi := i.isLt
    apply mem_directedTriangles.mpr
    apply directedTriangle_of_edges hT <;>
      simp only [E, modularTournamentEdge, hv] <;>
      change _ at * <;> omega
  have increasing {u v : Fin n} (h : E u v) : u.val / 3 ≤ v.val / 3 := by
    unfold E modularTournamentEdge at h
    dsimp at h
    omega
  have hset : directedTriangles E = Finset.univ.image B := by
    ext T
    constructor
    · intro ht
      obtain ⟨hcard, a, b, c, rfl, hab, hbc, hca⟩ := mem_directedTriangles.mp ht
      have eqab : a.val / 3 = b.val / 3 := by
        have := increasing hab
        have := increasing hbc
        have := increasing hca
        omega
      have eqbc : b.val / 3 = c.val / 3 := by
        have := increasing hab
        have := increasing hbc
        have := increasing hca
        omega
      have hlt : a.val / 3 < m := by
        unfold E modularTournamentEdge at hab hbc hca
        dsimp at hab hbc hca
        omega
      let i : Fin m := ⟨a.val / 3, hlt⟩
      have hi : i.val = a.val / 3 := rfl
      have hsub : ({a,b,c} : Finset (Fin n)) ⊆ B i := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> apply (block_mem _ _).mpr <;> omega
      have hcardB := (mem_directedTriangles.mp (hB i)).1
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.eq_of_subset_of_card_le
        hsub (by omega : (B i).card ≤ ({a,b,c} : Finset (Fin n)).card)).symm⟩
    · intro ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact hB i
  have hinj : Function.Injective B := by
    intro i j he
    have hi : vertex i 0 ∈ B i := by simp [B]
    exact Fin.ext (((block_mem i _).mp hi).symm.trans ((block_mem j _).mp (he ▸ hi)))
  refine ⟨hT, ?_, ?_⟩
  · rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro T hT' U hU hn
    rw [hset] at hT' hU
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hU
    apply Finset.disjoint_left.mpr
    intro u hi hj
    exact hn (congrArg B (Fin.ext (((block_mem i u).mp hi).symm.trans ((block_mem j u).mp hj))))


omit [Fintype V] in
theorem tournament_condensation_trichotomy (hE : IsTournament E) (a b : SCCQuotient E) :
    a = b ∨ CondensationLt E a b ∨ CondensationLt E b a := by
  classical
  by_cases he : a = b
  · exact Or.inl he
  rcases (modularTournament_condensation_total_order hE).total a b with h | h
  · exact Or.inr (Or.inl ⟨h,he⟩)
  · exact Or.inr (Or.inr ⟨h,fun h => he h.symm⟩)

theorem modularTournament_exact_fvs {m : ℕ} (h : ModularTournament E m) :
    (∃ S : Finset V, IsFeedbackVertexSet E S ∧ S.card = m) ∧
      ∀ S, IsFeedbackVertexSet E S → m ≤ S.card := by
  have hmin : ∀ S, IsFeedbackVertexSet E S → m ≤ S.card :=
    fun _ => multibit_memory_requires_fvs (modularTournament_has_multibit_memory h)
  obtain ⟨S,hS,hc⟩ := fvs_le_card_directedTriangles h.1
  rw [h.2.1] at hc
  exact ⟨⟨S,hS,le_antisymm hc (hmin S hS)⟩,hmin⟩

theorem giantTournament_perfect_at_positive_floor (n : ℕ) (hn : 4 ≤ n)
    [Nonempty (Fin n)] (q : Fin (Fintype.card (Fin n) + 1) → ℝ)
    (hq0 : q 0 = 0) (hsum : ∑ b, q b = 1) :
    operationalSuccess (@giantTournamentEdge n) q = 1 := by
  have h := giant_scc_counterexample_at_budget_one n hn
  refine fvs_le_floor_perfect_consistency h.2.1 1 (by simp) q ?_ hsum
  intro b hb
  have he : b = 0 := by
    apply Fin.ext
    change b.val = 0
    change b.val < 1 at hb
    omega
  exact he ▸ hq0


theorem modularTournament_all_triples {m : ℕ} (h : ModularTournament E m)
    (hn : Fintype.card V = 3 * m) (v : V) : (sccVertices E v).card = 3 := by
  classical
  let triangles := directedTriangles E
  let covered := triangles.biUnion id
  have hcard : covered.card = Fintype.card V := by
    change (triangles.biUnion id).card = _
    have hpair : (triangles : Set (Finset V)).PairwiseDisjoint id :=
      fun T hT U hU hne => h.2.2 T hT U hU hne
    rw [Finset.card_biUnion hpair]
    simp only [id_eq]
    rw [Finset.sum_congr rfl (g := fun _ => 3) (fun _ hT => (mem_directedTriangles.mp hT).1),
      Finset.sum_const, nsmul_eq_mul, show triangles.card = m from h.2.1, hn, Nat.mul_comm]
    rfl
  have hcover : covered = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, hcard])
  have hv : v ∈ covered := by simp [hcover]
  obtain ⟨T,hT,hvT⟩ := Finset.mem_biUnion.mp hv
  have htri := mem_directedTriangles.mp hT
  have hsub : T ⊆ sccVertices E v := fun u hu =>
    mem_sccVertices.mpr (directedTriangle_vertices_sameSCC htri hvT hu)
  have hl := Finset.card_le_card hsub
  rw [htri.1] at hl
  rcases modularTournament_no_giant_scc h v with ho | ht
  · omega
  · exact ht.1

end TongWorld.TemporalSelection
