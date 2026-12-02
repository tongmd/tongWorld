import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation

/-! # Order reconstructed from a triangle-free tournament

The input supplies only one local direction for each pair of distinct vertices.
No linear order on vertices is assumed. Absence of a directed triangle implies
transitivity, and the number of incoming neighbors constructs a scalar rank.
The resulting rank enumerates all vertices and represents every directed edge.
This is an order theorem, not a reconstruction of a physical clock metric.
-/

namespace TongWorld.TemporalSelection

/-- An arbitrary orientation of every distinct pair, with no loops. -/
def IsTournament {V : Type*} (edge : V → V → Prop) : Prop :=
  (∀ v, ¬ edge v v) ∧
  (∀ u v, edge u v → ¬ edge v u) ∧
  (∀ u v, u ≠ v → edge u v ∨ edge v u)

/-- A directed triangle; distinctness follows from the tournament laws. -/
def HasDirectedTriangle {V : Type*} (edge : V → V → Prop) : Prop :=
  ∃ a b c, edge a b ∧ edge b c ∧ edge c a

/-- A local direction that has no directed triangle is automatically transitive.
In particular transitivity is not an assumption in the order reconstruction. -/
theorem triangle_free_transitive {V : Type*} (edge : V → V → Prop)
    (hT : IsTournament edge) (htri : ¬ HasDirectedTriangle edge) :
    Transitive edge := by
  intro a b c hab hbc
  by_contra hac
  have hne : a ≠ c := by
    intro he
    subst c
    exact hT.2.1 a b hab hbc
  rcases hT.2.2 a c hne with hac' | hca
  · exact hac hac'
  · exact htri ⟨a, b, c, hab, hbc, hca⟩

/-- A transitive irreflexive relation has no directed triangle. -/
theorem transitive_triangle_free {V : Type*} (edge : V → V → Prop)
    (hT : IsTournament edge) (htrans : Transitive edge) :
    ¬ HasDirectedTriangle edge := by
  rintro ⟨a, b, c, hab, hbc, hca⟩
  exact hT.1 a (htrans (htrans hab hbc) hca)

theorem triangle_free_iff_transitive {V : Type*} (edge : V → V → Prop)
    (hT : IsTournament edge) :
    (¬ HasDirectedTriangle edge) ↔ Transitive edge :=
  ⟨triangle_free_transitive edge hT, transitive_triangle_free edge hT⟩

/-- Every failure of transitivity produces an actual directed triangle. -/
theorem triangle_of_not_transitive {V : Type*} (edge : V → V → Prop)
    (hT : IsTournament edge) (htrans : ¬ Transitive edge) :
    HasDirectedTriangle edge := by
  by_contra htri
  exact htrans (triangle_free_transitive edge hT htri)

/-- The witness triangle really involves three distinct vertices. -/
theorem triangle_vertices_distinct {V : Type*} (edge : V → V → Prop)
    (hT : IsTournament edge) {a b c : V}
    (hab : edge a b) (hbc : edge b c) (hca : edge c a) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨?_, ?_, ?_⟩
  · intro he
    subst b
    exact hT.1 a hab
  · intro he
    subst c
    exact hT.1 b hbc
  · intro he
    subst a
    exact hT.1 c hca

/-- The coordinate is constructed by counting incoming neighbors. -/
noncomputable def tournamentPredecessors {V : Type*} [Fintype V]
    (edge : V → V → Prop) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => edge u v)

noncomputable def tournamentRank {V : Type*} [Fintype V]
    (edge : V → V → Prop) (v : V) : ℕ :=
  (tournamentPredecessors edge v).card

theorem mem_tournamentPredecessors {V : Type*} [Fintype V]
    (edge : V → V → Prop) (u v : V) :
    u ∈ tournamentPredecessors edge v ↔ edge u v := by
  classical
  simp [tournamentPredecessors]

/-- Along an edge the predecessor set grows strictly, giving strict rank growth. -/
theorem tournamentRank_lt_of_edge {V : Type*} [Fintype V]
    (edge : V → V → Prop) (hT : IsTournament edge)
    (htrans : Transitive edge) {u v : V} (huv : edge u v) :
    tournamentRank edge u < tournamentRank edge v := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro w hw
    apply (mem_tournamentPredecessors edge w v).2
    exact htrans ((mem_tournamentPredecessors edge w u).1 hw) huv
  · intro he
    have hu : u ∈ tournamentPredecessors edge u := by
      rw [he]
      exact (mem_tournamentPredecessors edge u v).2 huv
    exact hT.1 u ((mem_tournamentPredecessors edge u u).1 hu)

/-- Every local direction is exactly the order of the constructed coordinate. -/
theorem tournament_edge_iff_rank_lt {V : Type*} [Fintype V]
    (edge : V → V → Prop) (hT : IsTournament edge)
    (htri : ¬ HasDirectedTriangle edge) (u v : V) :
    edge u v ↔ tournamentRank edge u < tournamentRank edge v := by
  have ht := triangle_free_transitive edge hT htri
  constructor
  · exact tournamentRank_lt_of_edge edge hT ht
  · intro hlt
    have hne : u ≠ v := by
      intro he
      subst v
      exact (lt_irrefl _ hlt)
    rcases hT.2.2 u v hne with huv | hvu
    · exact huv
    · exact False.elim (lt_asymm hlt (tournamentRank_lt_of_edge edge hT ht hvu))

theorem tournamentRank_lt_card {V : Type*} [Fintype V]
    (edge : V → V → Prop) (hT : IsTournament edge) (v : V) :
    tournamentRank edge v < Fintype.card V := by
  classical
  change (tournamentPredecessors edge v).card < Finset.univ.card
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.subset_univ _, ?_⟩
  intro he
  have hv : v ∈ tournamentPredecessors edge v := by simp [he]
  exact hT.1 v ((mem_tournamentPredecessors edge v v).1 hv)

theorem tournamentRank_injective {V : Type*} [Fintype V]
    (edge : V → V → Prop) (hT : IsTournament edge)
    (htri : ¬ HasDirectedTriangle edge) :
    Function.Injective (tournamentRank edge) := by
  intro u v he
  by_contra hne
  rcases hT.2.2 u v hne with huv | hvu
  · have hlt := (tournament_edge_iff_rank_lt edge hT htri u v).1 huv
    exact (ne_of_lt hlt) he
  · have hlt := (tournament_edge_iff_rank_lt edge hT htri v u).1 hvu
    exact (ne_of_lt hlt) he.symm

/-- The constructed rank uses every integer from zero to the vertex count minus
one, so this is a complete common order rather than a merely feasible labeling. -/
noncomputable def tournamentRankEquiv {V : Type*} [Fintype V]
    (edge : V → V → Prop) (hT : IsTournament edge)
    (htri : ¬ HasDirectedTriangle edge) : V ≃ Fin (Fintype.card V) := by
  let f : V → Fin (Fintype.card V) := fun v =>
    ⟨tournamentRank edge v, tournamentRank_lt_card edge hT v⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).2
  constructor
  · intro u v he
    apply tournamentRank_injective edge hT htri
    exact congrArg Fin.val he
  · simp

theorem tournamentRankEquiv_val {V : Type*} [Fintype V]
    (edge : V → V → Prop) (hT : IsTournament edge)
    (htri : ¬ HasDirectedTriangle edge) (v : V) :
    (tournamentRankEquiv edge hT htri v).val = tournamentRank edge v := rfl

/-- The result presented directly as an order reconstructed from pair directions. -/
theorem exists_common_order_of_no_triangle {V : Type*} [Fintype V]
    (edge : V → V → Prop) (hT : IsTournament edge)
    (htri : ¬ HasDirectedTriangle edge) :
    ∃ rank : V ≃ Fin (Fintype.card V),
      ∀ u v, edge u v ↔ rank u < rank v := by
  refine ⟨tournamentRankEquiv edge hT htri, ?_⟩
  intro u v
  exact tournament_edge_iff_rank_lt edge hT htri u v

/-- Triangle-freeness excludes directed cycles of every length, not only three. -/
theorem triangle_free_acyclic {V : Type*} (edge : V → V → Prop)
    (hT : IsTournament edge) (htri : ¬ HasDirectedTriangle edge) :
    ∀ v, ¬ Relation.TransGen edge v v := by
  intro v hv
  exact hT.1 v (Relation.transGen_minimal
    (triangle_free_transitive edge hT htri) (fun _ _ h => h) hv)

/-- Vertex names have no mathematical role: this transports only pair directions. -/
def relabelRelation {V W : Type*} (edge : V → V → Prop) (e : V ≃ W) :
    W → W → Prop := fun u v => edge (e.symm u) (e.symm v)

theorem isTournament_relabel {V W : Type*} (edge : V → V → Prop)
    (hT : IsTournament edge) (e : V ≃ W) :
    IsTournament (relabelRelation edge e) := by
  refine ⟨fun v => hT.1 (e.symm v), ?_, ?_⟩
  · intro u v huv
    exact hT.2.1 (e.symm u) (e.symm v) huv
  · intro u v hne
    apply hT.2.2
    intro he
    exact hne (e.symm.injective he)

/-- The reconstructed coordinate is invariant under arbitrary renaming of
vertices. No label order is used to construct it. -/
theorem tournamentRank_relabel {V W : Type*} [Fintype V] [Fintype W]
    (edge : V → V → Prop) (e : V ≃ W) (v : V) :
    tournamentRank (relabelRelation edge e) (e v) = tournamentRank edge v := by
  classical
  unfold tournamentRank
  symm
  apply Finset.card_bij (fun u _ => e u)
  · intro u hu
    apply (mem_tournamentPredecessors _ _ _).2
    simpa [relabelRelation] using (mem_tournamentPredecessors edge u v).1 hu
  · intro u hu w hw he
    exact e.injective he
  · intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    apply (mem_tournamentPredecessors edge _ _).2
    simpa [relabelRelation] using (mem_tournamentPredecessors _ _ _).1 hw

/-- Any injective coordinate supplies a tournament, used here only to witness
that the class of ordered worlds is nonempty. The prior need not choose it. -/
theorem isTournament_of_injective_coordinate {V A : Type*} [LinearOrder A]
    (rank : V → A) (hinj : Function.Injective rank) :
    IsTournament (fun u v => rank u < rank v) := by
  refine ⟨fun v => lt_irrefl (rank v), ?_, ?_⟩
  · intro u v huv
    exact lt_asymm huv
  · intro u v huv
    exact lt_or_gt_of_ne (fun he => huv (hinj he))

theorem coordinate_triangle_free {V A : Type*} [LinearOrder A]
    (rank : V → A) : ¬ HasDirectedTriangle (fun u v => rank u < rank v) := by
  rintro ⟨a, b, c, hab, hbc, hca⟩
  exact lt_irrefl (rank a) (lt_trans (lt_trans hab hbc) hca)

/-- A finite vertex type always has at least one triangle-free tournament.
This makes positive mass of the good class provable for a full-support prior. -/
theorem exists_triangle_free_tournament (V : Type*) [Fintype V] :
    ∃ edge : V → V → Prop, IsTournament edge ∧ ¬ HasDirectedTriangle edge := by
  classical
  let rank := Fintype.equivFin V
  exact ⟨fun u v => rank u < rank v,
    isTournament_of_injective_coordinate rank rank.injective,
    coordinate_triangle_free rank⟩

end TongWorld.TemporalSelection
