import TongWorld.MarkedEnumeration
import TongWorld.TournamentTV

/-! # Component counts from the source decomposition

A path starting in the residual tournament stays there. Its components
therefore survive the source join with exactly the same vertex counts.
-/

namespace TongWorld.TemporalSelection

open scoped Classical

private theorem residual_scc {n s r : ℕ} (e : Fin s ⊕ Fin r ≃ Fin n)
    (u : TournamentWorld s) (v : TournamentWorld r) (i : Fin r) :
    sccVertices (tournamentEdge (sourceJoin e u v)) (e (.inr i)) =
      (sccVertices (tournamentEdge v) i).map (Function.Embedding.inr.trans e.toEmbedding) := by
  let b : Fin r ↪ Fin n := Function.Embedding.inr.trans e.toEmbedding
  let E := tournamentEdge (sourceJoin e u v)
  let F := tournamentEdge v
  have pull (a : Fin r) {x : Fin n} (h : Reaches E (b a) x) :
      ∃ j, b j = x ∧ Reaches F a j := by
    induction h with
    | refl => exact ⟨a, rfl, .refl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨j, rfl, hj⟩ := ih
      obtain ⟨k|k, rfl⟩ := e.surjective z
      · exact False.elim ((sourceJoin_edge e u v (.inr j) (.inl k)).mp hyz)
      · exact ⟨k, rfl, .tail hj ((sourceJoin_edge e u v (.inr j) (.inr k)).mp hyz)⟩
  have push (a c : Fin r) : F a c → E (b a) (b c) :=
    (sourceJoin_edge e u v (.inr a) (.inr c)).mpr
  ext x
  rw [mem_sccVertices, Finset.mem_map]
  constructor
  · intro hx
    obtain ⟨j, rfl, hj⟩ := pull i hx.1
    obtain ⟨k, hk, hk'⟩ := pull j hx.2
    obtain rfl := b.injective hk
    exact ⟨j, mem_sccVertices.mpr ⟨hj, hk'⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hij, hji⟩ := mem_sccVertices.mp hj
    exact ⟨Relation.ReflTransGen.lift b push hij, Relation.ReflTransGen.lift b push hji⟩

private theorem scc_sum_source {n : ℕ} (d : SourceData n) (f : ℕ → ℕ) :
    (∑ C ∈ Finset.univ.image (sccVertices (tournamentEdge (sourceCompose d))), f C.card) =
      (∑ C ∈ Finset.univ.image (sccVertices (tournamentEdge d.2.2.2)), f C.card) + f d.1.val := by
  obtain ⟨x, hx⟩ := (sourceCompose_isSource d).1
  rcases d with ⟨⟨s, hs⟩, ⟨S, hS⟩, ⟨u, hu⟩, v⟩
  let e := sourceLabels S hS
  let E := tournamentEdge (sourceJoin e u v)
  let F := tournamentEdge v
  let b : Fin (n-s) ↪ Fin n := Function.Embedding.inr.trans e.toEmbedding
  let B := (Finset.mapEmbedding b).toEmbedding
  let R := Finset.univ.image (sccVertices F)
  change S = sccVertices E x at hx
  change (∑ C ∈ Finset.univ.image (sccVertices E), f C.card) = (∑ C ∈ R, f C.card) + f s
  have hsrc (y : Fin n) (hy : y ∈ S) : sccVertices E y = S := by
    rw [hx] at hy ⊢
    obtain ⟨hxy, hyx⟩ := mem_sccVertices.mp hy
    ext z
    rw [mem_sccVertices, mem_sccVertices]
    exact ⟨fun h => ⟨hxy.trans h.1, h.2.trans hyx⟩, fun h => ⟨hyx.trans h.1, h.2.trans hxy⟩⟩
  have hparts : Finset.univ.image (sccVertices E) = insert S (R.map B) := by
    ext C
    rw [Finset.mem_image, Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro ⟨y, _, rfl⟩
      obtain ⟨i|i, rfl⟩ := e.surjective y
      · exact Or.inl (hsrc _ (sourceLabels_left _ _ i))
      · exact Or.inr ⟨sccVertices F i, Finset.mem_image_of_mem _ (Finset.mem_univ i),
          (residual_scc e u v i).symm⟩
    · rintro (rfl | ⟨T, hT, rfl⟩)
      · exact ⟨x, Finset.mem_univ _, hx.symm⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT
        exact ⟨e (.inr i), Finset.mem_univ _, residual_scc e u v i⟩
  have hnew : S ∉ R.map B := by
    intro h
    obtain ⟨T, _, he⟩ := Finset.mem_map.mp h
    have hmem : x ∈ T.map b := by
      change x ∈ B T
      rw [he, hx, mem_sccVertices]
      exact ⟨.refl, .refl⟩
    obtain ⟨i, hi, he'⟩ := Finset.mem_map.mp hmem
    have hxi : b i ∈ S := by
      rw [he', hx, mem_sccVertices]
      exact ⟨.refl, .refl⟩
    exact sourceLabels_right S hS i hxi
  rw [hparts, Finset.sum_insert hnew, Finset.sum_map, hS, Nat.add_comm]
  exact congrArg (· + f s) (Finset.sum_congr rfl (fun C _ => congrArg f (Finset.card_map b)))

/-- Counting component sizes in source order agrees with counting the
distinct vertex sets of strongly connected components on every tournament. -/
theorem componentSizes_countP {n : ℕ} (w : TournamentWorld n) (p : ℕ → Bool) :
    (componentSizes w).countP p =
      ((Finset.univ.image (sccVertices (tournamentEdge w))).filter (fun C => p C.card)).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp
    obtain ⟨d, rfl⟩ := sourceCompose_surjective (by omega : 0 < n) w
    have hs := (Finset.mem_Icc.mp d.1.property).1
    have hrec := ih _ (Nat.sub_lt (by omega : 0 < n) hs) d.2.2.2
    rw [componentSizes_sourceCompose, List.countP_cons, hrec, Finset.card_filter,
      Finset.card_filter, scc_sum_source d (fun k => if p k then 1 else 0)]

theorem componentSizes_length_eq_sccCount {n : ℕ} (w : TournamentWorld n) :
    (componentSizes w).length = (Finset.univ.image (sccVertices (tournamentEdge w))).card := by
  simpa using componentSizes_countP w (fun _ => true)

theorem componentSizes_count_three {n : ℕ} (w : TournamentWorld n) :
    (componentSizes w).count 3 = tournamentTrimerCount n w := by
  rw [List.count_eq_countP, componentSizes_countP]
  simp [tournamentTrimerCount]

theorem trimerRanks_card_eq_trimerCount {n : ℕ} (w : TournamentWorld n) :
    (trimerRanks (componentSizes w)).card = tournamentTrimerCount n w :=
  (trimerRanks_card _).trans (componentSizes_count_three w)

end TongWorld.TemporalSelection
