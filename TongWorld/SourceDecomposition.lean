import TongWorld.UnifiedCriticalWindow
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field

/-!
# Exact source decomposition of labelled tournaments

A nonempty tournament has one source strongly connected component.
A source, its labels, and the remaining tournament determine all edges.
The resulting equivalence yields a factorial-normalized renewal identity
for every weight multiplicative across a source cut.
-/

namespace TongWorld.TemporalSelection

open scoped Classical
noncomputable section

variable {s r k : ℕ}

/-- Orient the entire cut from the first block to the second. -/
def sourceJoinEdge (E : Fin s → Fin s → Prop) (F : Fin r → Fin r → Prop) :
    Fin s ⊕ Fin r → Fin s ⊕ Fin r → Prop
  | .inl i, .inl j => E i j
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr i, .inr j => F i j

theorem sourceJoinEdge_isTournament {E : Fin s → Fin s → Prop} {F : Fin r → Fin r → Prop}
    (hE : IsTournament E) (hF : IsTournament F) : IsTournament (sourceJoinEdge E F) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i|i)
    · exact hE.1 i
    · exact hF.1 i
  · rintro (i|i) (j|j)
    · exact hE.2.1 i j
    · exact fun _ => id
    · exact False.elim
    · exact hF.2.1 i j
  · rintro (i|i) (j|j) h
    · exact hE.2.2 i j (fun he => h (congrArg Sum.inl he))
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact hF.2.2 i j (fun he => h (congrArg Sum.inr he))

private theorem induce_tournament {A B : Type*} {E : A → A → Prop}
    (hE : IsTournament E) {f : B → A} (hi : Function.Injective f) :
    IsTournament (fun i j => E (f i) (f j)) :=
  ⟨fun _ => hE.1 _, fun _ _ => hE.2.1 _ _,
    fun _ _ hn => hE.2.2 _ _ (fun he => hn (hi he))⟩

/-- The labelled world resulting from gluing, for any bijective relabelling. -/
def sourceJoin (e : Fin s ⊕ Fin r ≃ Fin k) (u : TournamentWorld s) (v : TournamentWorld r) :
    TournamentWorld k := by
  let R := sourceJoinEdge (tournamentEdge u) (tournamentEdge v)
  refine ⟨fun i j => decide (R (e.symm i) (e.symm j)), ?_⟩
  simp only [decide_eq_true_eq]
  exact induce_tournament (sourceJoinEdge_isTournament u.property v.property) e.symm.injective

theorem sourceJoin_edge (e : Fin s ⊕ Fin r ≃ Fin k) (u : TournamentWorld s)
    (v : TournamentWorld r) (i j : Fin s ⊕ Fin r) :
    tournamentEdge (sourceJoin e u v) (e i) (e j) ↔
      sourceJoinEdge (tournamentEdge u) (tournamentEdge v) i j := by
  simp only [tournamentEdge, sourceJoin, Equiv.symm_apply_apply, decide_eq_true_eq]

/-- Labels are chosen once for each subset and reused in both directions. -/
def sourceLabels (S : Finset (Fin k)) (hS : S.card = s) : Fin s ⊕ Fin (k-s) ≃ Fin k :=
  let h : Fintype.card {x : Fin k // x ∈ S} = s := by
    simpa only [Fintype.card_coe] using hS
  let hc : Fintype.card {x : Fin k // x ∉ S} = k-s := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ S), h, Fintype.card_fin]
  (Equiv.sumCongr (Fintype.equivFinOfCardEq h).symm
    (Fintype.equivFinOfCardEq hc).symm).trans (Equiv.sumCompl (· ∈ S))

theorem sourceLabels_left (S : Finset (Fin k)) (hS : S.card = s) (i : Fin s) :
    sourceLabels S hS (.inl i) ∈ S := by
  unfold sourceLabels
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  exact Subtype.property _

theorem sourceLabels_right (S : Finset (Fin k)) (hS : S.card = s) (i : Fin (k-s)) :
    sourceLabels S hS (.inr i) ∉ S := by
  unfold sourceLabels
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
  exact (show ∀ x : {x : Fin k // x ∉ S}, x.val ∉ S from fun x => x.2) _

private theorem sourceLabels_cover {S : Finset (Fin k)} (hS : S.card = s)
    {x : Fin k} (hx : x ∈ S) : ∃ i, sourceLabels S hS (.inl i) = x := by
  obtain ⟨i|i, rfl⟩ := (sourceLabels S hS).surjective x
  · exact ⟨_, rfl⟩
  · exact False.elim (sourceLabels_right S hS i hx)

private theorem back_into_source {E : Fin k → Fin k → Prop} (hE : IsTournament E)
    {S : Finset (Fin k)} (hcut : ∀ x ∈ S, ∀ y ∉ S, E x y)
    {x y : Fin k} (h : Reaches E x y) (hy : y ∈ S) : x ∈ S := by
  induction h with
  | refl => exact hy
  | @tail y z _ hyz ih =>
    apply ih
    by_contra hny
    exact hE.2.1 _ _ (hcut z hy y hny) hyz

private theorem push_path {E : Fin s → Fin s → Prop} {F : Fin k → Fin k → Prop}
    {f : Fin s → Fin k} (hf : ∀ i j, E i j → F (f i) (f j)) {i j : Fin s}
    (h : Reaches E i j) : Reaches F (f i) (f j) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact .tail ih (hf _ _ he)

private theorem pull_path {E : Fin k → Fin k → Prop} (hE : IsTournament E)
    {S : Finset (Fin k)} (hcut : ∀ x ∈ S, ∀ y ∉ S, E x y) (hS : S.card = s)
    (i : Fin s) {x : Fin k} (h : Reaches E (sourceLabels S hS (.inl i)) x) :
    ∀ j : Fin s, sourceLabels S hS (.inl j) = x →
      Reaches (fun a b => E (sourceLabels S hS (.inl a)) (sourceLabels S hS (.inl b))) i j := by
  induction h with
  | refl =>
    intro j he
    have e : j = i := Sum.inl.inj ((sourceLabels S hS).injective he)
    subst j
    exact .refl
  | @tail y z _ hyz ih =>
    intro j he
    subst z
    have hy := back_into_source hE hcut (.single hyz) (sourceLabels_left S hS j)
    obtain ⟨l, rfl⟩ := sourceLabels_cover hS hy
    exact .tail (ih l rfl) hyz

/-- Possible source sizes, label sets, strong first blocks, and arbitrary residual blocks. -/
abbrev SourceData (k : ℕ) :=
  Σ s : {s // s ∈ Finset.Icc 1 k},
    {S : Finset (Fin k) // S.card = s.val} ×
      {u : TournamentWorld s.val // ∀ i j, SameSCC (tournamentEdge u) i j} ×
      TournamentWorld (k-s.val)

/-- Reassemble the original world from its two restrictions. -/
def sourceCompose (d : SourceData k) : TournamentWorld k :=
  sourceJoin (sourceLabels d.2.1.val d.2.1.property) d.2.2.1.val d.2.2.2

theorem sourceCompose_isSource (d : SourceData k) :
    IsSourceSCC (tournamentEdge (sourceCompose d)) d.2.1.val := by
  rcases d with ⟨⟨s, hs⟩, ⟨S,hS⟩, ⟨u,hu⟩, v⟩
  let e := sourceLabels S hS
  let w := sourceJoin e u v
  let a := fun i => e (.inl i)
  change IsSourceSCC (tournamentEdge w) S
  have cut : ∀ x ∈ S, ∀ y ∉ S, tournamentEdge w x y := by
    intro x hx y hy
    obtain ⟨i,rfl⟩ := sourceLabels_cover hS hx
    obtain ⟨j|j, rfl⟩ := e.surjective y
    · exact False.elim (hy (sourceLabels_left S hS j))
    · exact (sourceJoin_edge e u v (.inl i) (.inr j)).mpr trivial
  have push (i j : Fin s) : tournamentEdge u i j → tournamentEdge w (a i) (a j) :=
    (sourceJoin_edge e u v (.inl i) (.inl j)).mpr
  let b : Fin s := ⟨0, (Finset.mem_Icc.mp hs).1⟩
  refine ⟨⟨a b, ?_⟩, cut⟩
  ext x
  rw [mem_sccVertices]
  constructor
  · intro hx
    obtain ⟨i,rfl⟩ := sourceLabels_cover hS hx
    exact ⟨push_path push (hu b i).1, push_path push (hu b i).2⟩
  · exact fun h => back_into_source w.property cut h.2 (sourceLabels_left S hS b)

private theorem joined_injective (e : Fin s ⊕ Fin r ≃ Fin k)
    {u u' : TournamentWorld s} {v v' : TournamentWorld r}
    (h : sourceJoin e u v = sourceJoin e u' v') : u = u' ∧ v = v' := by
  have hrel (i j : Fin s ⊕ Fin r) :
      sourceJoinEdge (tournamentEdge u) (tournamentEdge v) i j ↔
      sourceJoinEdge (tournamentEdge u') (tournamentEdge v') i j := by
    rw [← sourceJoin_edge e, ← sourceJoin_edge e, h]
  constructor
  · apply Subtype.ext
    funext i j
    exact Bool.eq_iff_iff.mpr (hrel (.inl i) (.inl j))
  · apply Subtype.ext
    funext i j
    exact Bool.eq_iff_iff.mpr (hrel (.inr i) (.inr j))

theorem sourceCompose_injective (hk : 0 < k) : Function.Injective (@sourceCompose k) := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  intro a b h
  have eq : a.2.1.val = b.2.1.val := by
    have ha := sourceCompose_isSource a
    rw [h] at ha
    exact (tournament_unique_source_scc (sourceCompose b).property).unique ha
      (sourceCompose_isSource b)
  rcases a with ⟨⟨s,hs⟩, ⟨S,hS⟩, ⟨u,hu⟩, v⟩
  rcases b with ⟨⟨t,ht⟩, ⟨T,hT⟩, ⟨u',hu'⟩, v'⟩
  change S = T at eq
  subst T
  have ht' : s = t := hS.symm.trans hT
  subst t
  obtain ⟨e₁,e₂⟩ := joined_injective (sourceLabels S hS)
    (u := u) (v := v) (u' := u') (v' := v') h
  subst u'
  subst v'
  rfl

private def restrictWorld (w : TournamentWorld k) (a : Fin s → Fin k)
    (ha : Function.Injective a) : TournamentWorld s :=
  ⟨fun i j => w.val (a i) (a j), induce_tournament w.property ha⟩

theorem sourceCompose_surjective (hk : 0 < k) : Function.Surjective (@sourceCompose k) := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  intro w
  obtain ⟨S, ⟨⟨b, hb⟩, cut⟩, _⟩ := tournament_unique_source_scc w.property
  have hbS : b ∈ S := by
    rw [hb]
    exact mem_sccVertices.mpr ⟨.refl, .refl⟩
  have hs : S.card ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr
    ⟨Finset.card_pos.mpr ⟨b,hbS⟩, by simpa using S.card_le_univ⟩
  let e := sourceLabels S rfl
  let a := fun i => e (.inl i)
  let c := fun i => e (.inr i)
  let u := restrictWorld w a (fun _ _ h => Sum.inl.inj (e.injective h))
  let v := restrictWorld w c (fun _ _ h => Sum.inr.inj (e.injective h))
  have hscc (i : Fin S.card) : SameSCC (tournamentEdge w) b (a i) :=
    mem_sccVertices.mp (show a i ∈ sccVertices (tournamentEdge w) b from
      hb ▸ (show a i ∈ S from sourceLabels_left S rfl i))
  have path (i j : Fin S.card) : Reaches (tournamentEdge u) i j :=
    pull_path w.property cut rfl i ((hscc i).2.trans (hscc j).1) j rfl
  refine ⟨⟨⟨S.card,hs⟩, ⟨S,rfl⟩, ⟨u, fun i j => ⟨path i j,path j i⟩⟩,v⟩,?_⟩
  change sourceJoin e u v = w
  apply Subtype.ext
  funext x y
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := e.surjective y
  apply Bool.eq_iff_iff.mpr
  change tournamentEdge (sourceJoin e u v) (e i) (e j) ↔ tournamentEdge w (e i) (e j)
  rw [sourceJoin_edge]
  cases i with
  | inl i =>
    cases j with
    | inl j => rfl
    | inr j =>
      exact iff_of_true trivial (cut _ (sourceLabels_left S rfl i) _ (sourceLabels_right S rfl j))
  | inr i =>
    cases j with
    | inl j =>
      exact iff_of_false id (w.property.2.1 _ _
        (cut _ (sourceLabels_left S rfl j) _ (sourceLabels_right S rfl i)))
    | inr j => rfl

/-- The actual decomposition of a labelled tournament by its unique source SCC. -/
def sourceDecomposition (hk : 0 < k) : TournamentWorld k ≃ SourceData k :=
  (Equiv.ofBijective sourceCompose
    ⟨sourceCompose_injective hk, sourceCompose_surjective hk⟩).symm

/-- Exact labelled partition sum with the binomial factor for the source labels. -/
theorem source_renewal_labelled (f : ∀ k, TournamentWorld k → ℝ) (hk : 0 < k)
    (hmul : ∀ s ∈ Finset.Icc 1 k, ∀ (e : Fin s ⊕ Fin (k-s) ≃ Fin k)
      (u : TournamentWorld s) (v : TournamentWorld (k-s)),
      f k (sourceJoin e u v) = f s u * f (k-s) v) :
    (∑ w, f k w) = ∑ s ∈ Finset.Icc 1 k, (k.choose s : ℝ) *
      ((∑ w ∈ Finset.univ.filter (fun w : TournamentWorld s =>
        ∀ i j, SameSCC (tournamentEdge w) i j), f s w) * ∑ w, f (k-s) w) := by
  rw [← Equiv.sum_comp (sourceDecomposition hk).symm (f k), Fintype.sum_sigma]
  rw [Finset.sum_subtype (p := fun i => i ∈ Finset.Icc 1 k)
    (Finset.Icc 1 k) (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro s _
  change (∑ d : {S : Finset (Fin k) // S.card = s.val} ×
      {u : TournamentWorld s.val // ∀ i j, SameSCC (tournamentEdge u) i j} ×
      TournamentWorld (k-s.val), f k (sourceCompose ⟨s,d⟩)) = _
  simp_rw [Fintype.sum_prod_type, sourceCompose, hmul s.val s.property]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Finset.sum_subtype (p := fun w : TournamentWorld s.val =>
    ∀ i j, SameSCC (tournamentEdge w) i j) (F := inferInstance) (Finset.univ.filter _)
    (by intro x; simp)]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Factorials cancel the label counts. No sign or positivity assumption on the
weights is necessary for this algebraic identity. -/
theorem source_renewal (f : ∀ k, TournamentWorld k → ℝ) (hk : 0 < k)
    (hmul : ∀ s ∈ Finset.Icc 1 k, ∀ (e : Fin s ⊕ Fin (k-s) ≃ Fin k)
      (u : TournamentWorld s) (v : TournamentWorld (k-s)),
      f k (sourceJoin e u v) = f s u * f (k-s) v) :
    (∑ w, f k w) / k.factorial = ∑ s ∈ Finset.Icc 1 k,
      ((∑ w ∈ Finset.univ.filter (fun w : TournamentWorld s =>
        ∀ i j, SameSCC (tournamentEdge w) i j), f s w) / s.factorial) *
      ((∑ w, f (k-s) w) / (k-s).factorial) := by
  rw [source_renewal_labelled f hk hmul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s hs
  have hle := (Finset.mem_Icc.mp hs).2
  have he : (k.factorial : ℝ) =
      (k.choose s : ℝ) * s.factorial * (k-s).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle).symm
  have hc : 0 < (k.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hle
  rw [he]
  field_simp
  ring


end

end TongWorld.TemporalSelection
