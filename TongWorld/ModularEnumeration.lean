import TongWorld.SourceDecomposition
import TongWorld.SmallComponents

/-!
# Weighted enumeration of modular tournaments

Decompose at the first strongly connected component. Directed triangles
cannot straddle the resulting cut. A modular world starts with either a
singleton or a cyclic trimer. Its exact labelled weight follows from Pascal's rule.
-/

namespace TongWorld.TemporalSelection

open scoped Classical
noncomputable section

variable {s r k m : ℕ}

private def srcLeft (e : Fin s ⊕ Fin r ≃ Fin k) : Fin s ↪ Fin k :=
  ⟨fun i => e (.inl i), fun _ _ h => Sum.inl.inj (e.injective h)⟩

private def srcRight (e : Fin s ⊕ Fin r ≃ Fin k) : Fin r ↪ Fin k :=
  ⟨fun i => e (.inr i), fun _ _ h => Sum.inr.inj (e.injective h)⟩

private theorem src_maps_disjoint (e : Fin s ⊕ Fin r ≃ Fin k)
    (T : Finset (Fin s)) (U : Finset (Fin r)) :
    Disjoint (T.map (srcLeft e)) (U.map (srcRight e)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, _, he⟩ := Finset.mem_map.mp hy
  exact Sum.inr_ne_inl (e.injective he)

private theorem triangle_map {u : TournamentWorld s} {w : TournamentWorld k}
    (a : Fin s ↪ Fin k)
    (ha : ∀ i j, tournamentEdge u i j → tournamentEdge w (a i) (a j))
    {T : Finset (Fin s)} (hT : T ∈ directedTriangles (tournamentEdge u)) :
    T.map a ∈ directedTriangles (tournamentEdge w) := by
  obtain ⟨_,i,j,l,rfl,hij,hjl,hli⟩ := mem_directedTriangles.mp hT
  simpa only [Finset.map_insert, Finset.map_singleton] using mem_directedTriangles.mpr
    (directedTriangle_of_edges w.property (ha _ _ hij) (ha _ _ hjl) (ha _ _ hli))

private theorem src_triangles (e : Fin s ⊕ Fin r ≃ Fin k)
    (u : TournamentWorld s) (v : TournamentWorld r) :
    directedTriangles (tournamentEdge (sourceJoin e u v)) =
      (directedTriangles (tournamentEdge u)).image (Finset.map (srcLeft e)) ∪
      (directedTriangles (tournamentEdge v)).image (Finset.map (srcRight e)) := by
  ext T
  rw [Finset.mem_union]
  constructor
  · intro hT
    obtain ⟨_, x,y,z,rfl,hxy,hyz,hzx⟩ := mem_directedTriangles.mp hT
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    obtain ⟨l,rfl⟩ := e.surjective z
    rw [sourceJoin_edge] at hxy hyz hzx
    cases i <;> cases j <;> cases l <;> simp only [sourceJoinEdge] at hxy hyz hzx
    · exact Or.inl (Finset.mem_image.mpr ⟨_, mem_directedTriangles.mpr
        (directedTriangle_of_edges u.property hxy hyz hzx), by
          simp only [Finset.map_insert, Finset.map_singleton]; rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨_, mem_directedTriangles.mpr
        (directedTriangle_of_edges v.property hxy hyz hzx), by
          simp only [Finset.map_insert, Finset.map_singleton]; rfl⟩)
  · rintro (h|h)
    · obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp h
      exact triangle_map (srcLeft e)
        (fun i j => (sourceJoin_edge e u v (.inl i) (.inl j)).mpr) hU
    · obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp h
      exact triangle_map (srcRight e)
        (fun i j => (sourceJoin_edge e u v (.inr i) (.inr j)).mpr) hU

/-- Under a source join, triangle counts add and modularity factorizes. -/
theorem sourceJoin_modular_iff (e : Fin s ⊕ Fin r ≃ Fin k)
    (u : TournamentWorld s) (v : TournamentWorld r) (m : ℕ) :
    ModularTournament (tournamentEdge (sourceJoin e u v)) m ↔
      (directedTriangles (tournamentEdge u)).card + (directedTriangles (tournamentEdge v)).card = m ∧
      ModularTournament (tournamentEdge u) (directedTriangles (tournamentEdge u)).card ∧
      ModularTournament (tournamentEdge v) (directedTriangles (tournamentEdge v)).card := by
  let L := directedTriangles (tournamentEdge u)
  let R := directedTriangles (tournamentEdge v)
  have hd : Disjoint (L.image (Finset.map (srcLeft e))) (R.image (Finset.map (srcRight e))) := by
    apply Finset.disjoint_left.mpr
    intro A ha hb
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨U,_,he⟩ := Finset.mem_image.mp hb
    have he' := src_maps_disjoint e T U
    rw [he, disjoint_self, Finset.bot_eq_empty, Finset.map_eq_empty] at he'
    have ht := (mem_directedTriangles.mp hT).1
    simp [he'] at ht
  have hc : (directedTriangles (tournamentEdge (sourceJoin e u v))).card = L.card + R.card := by
    rw [src_triangles, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (Finset.map_injective _),
      Finset.card_image_of_injective _ (Finset.map_injective _)]
  constructor
  · intro h
    have hdis := h.2.2
    rw [src_triangles] at hdis
    refine ⟨hc.symm.trans h.2.1, ⟨u.property,rfl,?_⟩, ⟨v.property,rfl,?_⟩⟩
    · intro T hT U hU hn
      exact (Finset.disjoint_map (srcLeft e)).mp
        (hdis _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT))
          _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hU))
          (fun he => hn (Finset.map_injective _ he)))
    · intro T hT U hU hn
      exact (Finset.disjoint_map (srcRight e)).mp
        (hdis _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hT))
          _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hU))
          (fun he => hn (Finset.map_injective _ he)))
  · rintro ⟨hm,hu,hv⟩
    refine ⟨(sourceJoin e u v).property, hc.trans hm, ?_⟩
    rw [src_triangles]
    intro T hT U hU hn
    simp only [Finset.mem_union, Finset.mem_image] at hT hU
    rcases hT with ⟨A,hA,rfl⟩|⟨A,hA,rfl⟩ <;> rcases hU with ⟨B,hB,rfl⟩|⟨B,hB,rfl⟩
    · exact (Finset.disjoint_map _).mpr (hu.2.2 A hA B hB (fun he => hn (he ▸ rfl)))
    · exact src_maps_disjoint e A B
    · exact (src_maps_disjoint e B A).symm
    · exact (Finset.disjoint_map _).mpr (hv.2.2 A hA B hB (fun he => hn (he ▸ rfl)))

private theorem strong_modular_sizes (hs : 0 < s) {u : TournamentWorld s}
    (hu : u ∈ strongWorlds s)
    (hm : ModularTournament (tournamentEdge u) m) : s = 1 ∨ s = 3 := by
  let x : Fin s := ⟨0,hs⟩
  have h := modularTournament_no_giant_scc hm x
  have hall : sccVertices (tournamentEdge u) x = Finset.univ :=
    Finset.eq_univ_of_forall fun y => mem_sccVertices.mpr ((Finset.mem_filter.mp hu).2 x y)
  rw [hall, Finset.card_univ, Fintype.card_fin] at h
  exact h.imp_right And.left

private theorem triangle_card_lt_three (hs : s < 3) (w : TournamentWorld s) :
    (directedTriangles (tournamentEdge w)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro T hT
  have h := Finset.card_le_univ T
  rw [Fintype.card_fin, (mem_directedTriangles.mp hT).1] at h
  exact (not_le_of_gt hs) h

private theorem triangle_card_strong_three {u : TournamentWorld 3} (hu : u ∈ strongWorlds 3) :
    (directedTriangles (tournamentEdge u)).card = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨Finset.univ, ?_⟩
  ext T
  rw [Finset.mem_singleton, mem_directedTriangles]
  exact ⟨small_triangle_univ le_rfl, fun he => he.symm ▸ strong_three_triangle hu⟩


/-- An observable may change when the source is deleted. In this form the
residual observable is indexed by the size of the deleted block. -/
private theorem source_observable (hk : 0 < k) (f : TournamentWorld k → ℝ)
    (a : ∀ s, TournamentWorld s → ℝ) (b : ∀ s, TournamentWorld (k-s) → ℝ)
    (hmul : ∀ s ∈ Finset.Icc 1 k, ∀ (S : Finset (Fin k)) (hS : S.card = s)
      (u : TournamentWorld s) (v : TournamentWorld (k-s)), u ∈ strongWorlds s →
      f (sourceJoin (sourceLabels S hS) u v) = a s u * b s v) :
    (∑ w, f w) / k.factorial = ∑ s ∈ Finset.Icc 1 k,
      ((∑ w ∈ strongWorlds s, a s w) / s.factorial) *
      ((∑ w, b s w) / (k-s).factorial) := by
  rw [← Equiv.sum_comp (sourceDecomposition hk).symm f, Fintype.sum_sigma, Finset.sum_div]
  rw [Finset.sum_subtype (p := fun i => i ∈ Finset.Icc 1 k)
    (Finset.Icc 1 k) (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro s _
  have hh (S : {S : Finset (Fin k) // S.card = s.val})
      (u : {u : TournamentWorld s.val // ∀ i j, SameSCC (tournamentEdge u) i j})
      (v : TournamentWorld (k-s.val)) :
      f (sourceCompose ⟨s,S,u,v⟩) = a s.val u.val * b s.val v :=
    hmul s.val s.property S.val S.property u.val v
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩)
  change (∑ d : {S : Finset (Fin k) // S.card = s.val} ×
      {u : TournamentWorld s.val // ∀ i j, SameSCC (tournamentEdge u) i j} ×
      TournamentWorld (k-s.val), f (sourceCompose ⟨s,d⟩)) / k.factorial = _
  simp_rw [Fintype.sum_prod_type, hh]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Finset.sum_subtype (p := fun w : TournamentWorld s.val =>
    ∀ i j, SameSCC (tournamentEdge w) i j) (F := inferInstance) (strongWorlds s.val)
    (by intro x; simp [strongWorlds])]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hle := (Finset.mem_Icc.mp s.property).2
  have he : (k.factorial : ℝ) =
      (k.choose s.val : ℝ) * s.val.factorial * (k-s.val).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle).symm
  have hc : 0 < (k.choose s.val : ℝ) := by exact_mod_cast Nat.choose_pos hle
  rw [he]
  field_simp
  ring

/-- Sum of weights on a modular class, divided by the number of labellings. -/
def modPart (f : ∀ k, TournamentWorld k → ℝ) (k m : ℕ) : ℝ :=
  (∑ w ∈ Finset.univ.filter (fun w : TournamentWorld k =>
    ModularTournament (tournamentEdge w) m), f k w) / k.factorial

private def modSource (f : ∀ k, TournamentWorld k → ℝ) (m s : ℕ) (w : TournamentWorld s) : ℝ :=
  if s = 1 ∨ s = 3 ∧ 0 < m then f s w else 0

private def modTest (f : ∀ k, TournamentWorld k → ℝ) (m : ℕ) (w : TournamentWorld k) : ℝ :=
  if ModularTournament (tournamentEdge w) m then f k w else 0

/-- Removing the first component preserves the triangle count for a singleton
and reduces it by one for a trimer. These are the only modular possibilities. -/
theorem modular_source_iff (hs : 0 < s) (m : ℕ) (e : Fin s ⊕ Fin r ≃ Fin k)
    (u : TournamentWorld s) (v : TournamentWorld r) (hu : u ∈ strongWorlds s) :
    ModularTournament (tournamentEdge (sourceJoin e u v)) m ↔
      (s = 1 ∨ s = 3 ∧ 0 < m) ∧
      ModularTournament (tournamentEdge v) (if s = 1 then m else m-1) := by
  rw [sourceJoin_modular_iff]
  by_cases h : s = 1
  · subst s
    have hu' := small_tournament_modular (E := tournamentEdge u) (by decide) u.property
    have hv : ∀ m, ModularTournament (tournamentEdge v) m ↔
        (directedTriangles (tournamentEdge v)).card = m ∧
        ModularTournament (tournamentEdge v) (directedTriangles (tournamentEdge v)).card :=
      fun m => ⟨fun h => ⟨h.2.1, h.2.1.symm ▸ h⟩, fun ⟨h,hm⟩ => h ▸ hm⟩
    simp only [if_true, true_or, hu', true_and]
    rw [hv m]
    simp [triangle_card_lt_three (s := 1) (by decide)]
  by_cases h3 : s = 3
  · subst s
    have hu' := small_tournament_modular (E := tournamentEdge u) le_rfl u.property
    have hiff : (1 + (directedTriangles (tournamentEdge v)).card = m ∧
        ModularTournament (tournamentEdge v) (directedTriangles (tournamentEdge v)).card) ↔
        0 < m ∧ ModularTournament (tournamentEdge v) (m - 1) := by
      constructor
      · rintro ⟨hcard, hv⟩
        exact ⟨by omega, by rwa [show m-1 = (directedTriangles (tournamentEdge v)).card by omega]⟩
      · rintro ⟨hm, hv⟩
        have hc := hv.2.1
        exact ⟨by omega, by rwa [hc]⟩
    simp only [hu', true_and]
    simp only [triangle_card_strong_three hu, hiff, h, false_or, if_false]
  · have hbad : ¬ModularTournament (tournamentEdge u) (directedTriangles (tournamentEdge u)).card :=
      fun ht => h3 ((strong_modular_sizes hs hu ht).resolve_left h)
    simp [hbad,h,h3]

/-- The two source weights and the residual observable may depend on different
functions. This allows a change of coordinates after the source is removed. -/
theorem modPart_recurrence (f left right : ∀ k, TournamentWorld k → ℝ)
    (z : ℝ) (hk : 0 < k)
    (h1 : (∑ w ∈ strongWorlds 1, left 1 w) / (1 : ℕ).factorial = 1)
    (h3 : 3 ≤ k → (∑ w ∈ strongWorlds 3, left 3 w) / (3 : ℕ).factorial = z)
    (hmul : ∀ s ∈ Finset.Icc 1 k, ∀ (S : Finset (Fin k)) (hS : S.card = s)
      (u : TournamentWorld s) (v : TournamentWorld (k-s)), u ∈ strongWorlds s →
      f k (sourceJoin (sourceLabels S hS) u v) = left s u * right (k-s) v) (m : ℕ) :
    modPart f k m = modPart right (k-1) m +
      if 3 ≤ k ∧ 0 < m then z * modPart right (k-3) (m-1) else 0 := by
  let a := modSource left m
  let b := fun s => @modTest (k-s) right (if s = 1 then m else m-1)
  let F := fun s => ((∑ w ∈ strongWorlds s, a s w) / s.factorial) *
      ((∑ w, b s w) / (k-s).factorial)
  have hrec : modPart f k m = ∑ s ∈ Finset.Icc 1 k, F s := by
    unfold modPart
    rw [Finset.sum_filter]
    apply source_observable hk (modTest f m) a b
    intro s hs S hS u v hu
    unfold a b modTest modSource
    rw [modular_source_iff (Finset.mem_Icc.mp hs).1 m _ u v hu, hmul s hs S hS u v hu]
    by_cases ha : s = 1 ∨ s = 3 ∧ 0 < m <;> simp [ha, mul_ite]
  have hleft : F 1 = modPart right (k-1) m := by
    simp only [F, a, modSource, true_or, if_true, h1, one_mul, b, modTest, modPart, Finset.sum_filter]
  have hzero (s : ℕ) (h : s ≠ 1) (h' : ¬(s = 3 ∧ 0 < m)) : F s = 0 := by
    simp [F, a, modSource, h, h']
  have hi : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl,hk⟩
  rw [hrec, ← Finset.add_sum_erase _ F hi, hleft]
  congr 1
  split
  · rename_i h
    have hmem : 3 ∈ (Finset.Icc 1 k).erase 1 :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_Icc.mpr ⟨by decide,h.1⟩⟩
    rw [Finset.sum_eq_single_of_mem 3 hmem]
    · simp only [F, a, modSource, h.2, and_self, or_true, if_true, h3 h.1, b,
        if_neg (show (3:ℕ) ≠ 1 by decide), modTest, modPart, Finset.sum_filter]
    · intro s hs he
      exact hzero s (Finset.mem_erase.mp hs).1 (fun ht => he ht.1)
  · rename_i h
    apply Finset.sum_eq_zero
    intro s hs
    obtain ⟨h1', hI⟩ := Finset.mem_erase.mp hs
    exact hzero s h1' (fun ht => h ⟨ht.1 ▸ (Finset.mem_Icc.mp hI).2, ht.2⟩)


private theorem modPart_impossible (f : ∀ k, TournamentWorld k → ℝ)
    (h : k < 3 * m) : modPart f k m = 0 := by
  unfold modPart
  rw [Finset.sum_eq_zero, zero_div]
  intro w hw
  have hc := (modularTournament_scc_depth (Finset.mem_filter.mp hw).2).1
  rw [Fintype.card_fin] at hc
  exact (not_le_of_gt h hc).elim

/-- A modular class has the exact hard-trimer weight. The ambient size is fixed
throughout the recursion. A strong block's weight is normalized by its own factorial. -/
theorem weighted_modular_enumeration {n : ℕ} (f : ∀ k, TournamentWorld k → ℝ) (z : ℝ)
    (h0 : (∑ w, f 0 w) = 1)
    (h1 : 1 ≤ n → (∑ w ∈ strongWorlds 1, f 1 w) / (1 : ℕ).factorial = 1)
    (h3 : 3 ≤ n → (∑ w ∈ strongWorlds 3, f 3 w) / (3 : ℕ).factorial = z)
    (hmul : ∀ (k : ℕ), 0 < k → k ≤ n → ∀ s ∈ Finset.Icc 1 k,
      ∀ (e : Fin s ⊕ Fin (k-s) ≃ Fin k) (u : TournamentWorld s) (v : TournamentWorld (k-s)),
      f k (sourceJoin e u v) = f s u * f (k-s) v) (m : ℕ) :
    (∑ w ∈ Finset.univ.filter (fun w : TournamentWorld n =>
      ModularTournament (tournamentEdge w) m), f n w) / n.factorial =
      ((n-2*m).choose m : ℝ) * z^m := by
  suffices H : ∀ k ≤ n, ∀ j, modPart f k j = ((k-2*j).choose j : ℝ) * z^j from H n le_rfl m
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkn j
    by_cases hsize : k < 3*j
    · rw [modPart_impossible f hsize, Nat.choose_eq_zero_of_lt (by omega : k-2*j < j)]
      simp
    by_cases hk : k = 0
    · have hj : j = 0 := by omega
      subst j
      subst k
      have hall (w : TournamentWorld 0) : ModularTournament (tournamentEdge w) 0 := by
        have ht := small_tournament_modular (E := tournamentEdge w) (by decide) w.property
        rwa [triangle_card_lt_three (by decide) w] at ht
      simp [modPart, hall, h0]
    have hpos : 0 < k := by omega
    rw [modPart_recurrence f f f z hpos (h1 (by omega)) (fun h => h3 (h.trans hkn))
      (fun s hs S hS u v _ => hmul k hpos hkn s hs (sourceLabels S hS) u v),
      ih (k-1) (by omega) (by omega)]
    cases j with
    | zero => simp
    | succ j =>
      rw [if_pos (show 3 ≤ k ∧ 0 < j+1 by omega), ih (k-3) (by omega) (by omega),
        Nat.succ_sub_one, show k-1-2*(j+1) = k-3-2*j by omega,
        show k-2*(j+1) = k-3-2*j+1 by omega, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
      ring

/-- The labelled degeneracy is n! times the number of trimer placements divided
by three for each trimer. This includes the empty tournament and infeasible m. -/
theorem modular_enumeration (n m : ℕ) :
    ((Finset.univ.filter (fun w : TournamentWorld n =>
      ModularTournament (tournamentEdge w) m)).card : ℝ) / n.factorial =
      ((n-2*m).choose m : ℝ) * (1/3:ℝ)^m := by
  have h := weighted_modular_enumeration (n := n) (fun _ _ => 1) (1/3)
    (by simp [card_tournamentWorld])
    (fun _ => by simp [card_strongWorlds_one])
    (fun _ => by norm_num [card_strongWorlds_three, Nat.factorial])
    (fun _ _ _ _ _ _ _ _ => (one_mul _).symm) m
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h


end
end TongWorld.TemporalSelection
