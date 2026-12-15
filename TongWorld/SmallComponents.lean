import TongWorld.StrongComponentTail

/-!
# Exact strong-component weights below size four

The price of a trimer uses the ambient parent count n. The proof counts
labelled strong worlds by complementing the ordered class. In a modular
component the active parent cycles are exactly the active triangles.
-/

namespace TongWorld.TemporalSelection
open scoped Classical
noncomputable section

/-- At size at most three the only possible triangle uses every vertex. -/
theorem small_triangle_univ {s : ℕ} (hs : s ≤ 3)
    {R : Fin s → Fin s → Prop} {T : Finset (Fin s)} (h : IsDirectedTriangle R T) :
    T = Finset.univ := by
  apply Finset.eq_univ_of_card
  have ht := Finset.card_le_univ T
  rw [Fintype.card_fin] at ht ⊢
  exact le_antisymm ht (h.1.symm ▸ hs)

theorem small_tournament_modular {s : ℕ} (hs : s ≤ 3)
    {E : Fin s → Fin s → Prop} (he : IsTournament E) :
    ModularTournament E (directedTriangles E).card := by
  refine ⟨he, rfl, ?_⟩
  intro T hT U hU hne
  exact (hne ((small_triangle_univ hs (mem_directedTriangles.mp hT)).trans
    (small_triangle_univ hs (mem_directedTriangles.mp hU)).symm)).elim

/-- The canonical cycle count reduces to the number of active triangles. -/
theorem modular_activeCycleCount {V : Type*} [Fintype V] [DecidableEq V]
    {E : V → V → Prop} {m : ℕ} (hm : ModularTournament E m) (p : V → V) :
    activeCycleCount E p = (directedTriangles (fun u v => E u v ∧ p v = u)).card := by
  let c := parentCycleCover E p
  letI := c.finiteIndex
  exact cycle_cover_triangle_card hm (fun _ _ h => h.1) c.vertices c.cut c.wrap c.step

theorem small_count_indicator {s : ℕ} (hs : s ≤ 3)
    {E : Fin s → Fin s → Prop} (he : IsTournament E) (p : Fin s → Fin s) :
    activeCycleCount E p =
      if IsDirectedTriangle (fun u v => E u v ∧ p v = u) Finset.univ then 1 else 0 := by
  let R := fun u v => E u v ∧ p v = u
  rw [modular_activeCycleCount (small_tournament_modular hs he)]
  by_cases h : IsDirectedTriangle R Finset.univ
  · have ht : directedTriangles R = {Finset.univ} := by
      ext T
      rw [mem_directedTriangles, Finset.mem_singleton]
      exact ⟨small_triangle_univ hs, fun e => e.symm ▸ h⟩
    rw [if_pos h, ht, Finset.card_singleton]
  · have ht : directedTriangles R = ∅ := by
      refine Finset.eq_empty_iff_forall_not_mem.mpr ?_
      intro T hT
      have hh := mem_directedTriangles.mp hT
      exact h ((small_triangle_univ hs hh) ▸ hh)
    rw [if_neg h, ht, Finset.card_empty]

private theorem strong_has_triangle {s : ℕ} (hs : 2 ≤ s)
    {w : TournamentWorld s} (hw : w ∈ strongWorlds s) :
    HasDirectedTriangle (tournamentEdge w) := by
  by_contra h
  have tr := triangle_free_transitive _ w.property h
  have mono (i j : Fin s) (hr : Reaches (tournamentEdge w) i j) :
      tournamentRank (tournamentEdge w) i ≤ tournamentRank (tournamentEdge w) j := by
    induction hr with
    | refl => exact le_rfl
    | tail _ he ih => exact ih.trans (tournamentRank_lt_of_edge _ w.property tr he).le
  let x : Fin s := ⟨0, by omega⟩
  let y : Fin s := ⟨1, by omega⟩
  have hi := (Finset.mem_filter.mp hw).2 x y
  have he : x = y := tournamentRank_injective _ w.property h
    (le_antisymm (mono _ _ hi.1) (mono _ _ hi.2))
  exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val he)

theorem strong_three_triangle {w : TournamentWorld 3} (hw : w ∈ strongWorlds 3) :
    IsDirectedTriangle (tournamentEdge w) Finset.univ := by
  obtain ⟨_, _, _, hab, hbc, hca⟩ := strong_has_triangle (by decide) hw
  have h := directedTriangle_of_edges w.property hab hbc hca
  exact small_triangle_univ le_rfl h ▸ h

private theorem mem_strongWorlds_iff {s : ℕ} (hs : 2 ≤ s) (hs3 : s ≤ 3) (w : TournamentWorld s) :
    w ∈ strongWorlds s ↔ HasDirectedTriangle (tournamentEdge w) := by
  refine ⟨strong_has_triangle (w := w) hs, ?_⟩
  rintro ⟨_, _, _, hab, hbc, hca⟩
  have ht := directedTriangle_of_edges w.property hab hbc hca
  rw [small_triangle_univ hs3 ht] at ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j =>
    directedTriangle_vertices_sameSCC ht (Finset.mem_univ i) (Finset.mem_univ j)⟩

private theorem count_unordered (s : ℕ) :
    Fintype.card {w : TournamentWorld s // ¬ ¬ HasDirectedTriangle (tournamentEdge w)} =
      2 ^ (s.choose 2) - s.factorial := by
  let P := fun w : TournamentWorld s => ¬ HasDirectedTriangle (tournamentEdge w)
  have ho : Fintype.card {w // P w} = Nat.factorial s := card_orderedWorld s
  rw [Fintype.card_subtype_compl P, ho, card_tournamentWorld]

theorem card_strongWorlds_three : (strongWorlds 3).card = 2 := by
  rw [← Fintype.card_coe]
  let e : (strongWorlds 3) ≃
      {w : TournamentWorld 3 // ¬ ¬ HasDirectedTriangle (tournamentEdge w)} :=
    Equiv.subtypeEquivRight (fun w => (mem_strongWorlds_iff (s := 3) (by decide) le_rfl w).trans not_not.symm)
  exact (Fintype.card_congr e).trans ((count_unordered 3).trans (by decide))

theorem strongWorlds_two_empty : strongWorlds 2 = ∅ := by
  refine Finset.eq_empty_iff_forall_not_mem.mpr ?_
  intro w hw
  obtain ⟨_, _, _, hab, hbc, hca⟩ := strong_has_triangle le_rfl hw
  have h := directedTriangle_of_edges w.property hab hbc hca
  have hc := h.1
  rw [small_triangle_univ (by decide) h, Finset.card_univ, Fintype.card_fin] at hc
  contradiction

theorem card_strongWorlds_one : (strongWorlds 1).card = 1 := by
  have he : strongWorlds 1 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro w
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun i j => ?_⟩
    rw [Subsingleton.elim i j]
    exact ⟨.refl, .refl⟩
  rw [he, Finset.card_univ, card_tournamentWorld]
  decide

theorem singleton_ambient_score {n : ℕ} (hn : 1 ≤ n) (κ : ℝ) (w : TournamentWorld 1) :
    ambientAlphaScore n κ (tournamentEdge w) = 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hzero (p : Fin 1 → Fin 1) : activeCycleCount (tournamentEdge w) p = 0 := by
    rw [small_count_indicator (by decide) w.property, if_neg]
    intro h
    have hc := h.1
    rw [Finset.card_univ, Fintype.card_fin] at hc
    contradiction
  rw [ambientAlphaScore_as_mean]
  simp only [hzero, pow_zero, mul_one]
  exact ambientParentMass_sum 1 n

theorem trimer_ambient_score {n : ℕ} (hn : 3 ≤ n) (κ : ℝ)
    {w : TournamentWorld 3} (hw : w ∈ strongWorlds 3) :
    ambientAlphaScore n κ (tournamentEdge w) = 1 - κ / (n : ℝ)^3 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hm := ambient_triangle_mass hn w.property (strong_three_triangle hw)
  have he : 1 - κ / (n : ℝ)^3 = ∑ p : Fin 3 → Fin n,
      (ambientParentMass 3 n p -
        κ * (if ambientTriangleActive (tournamentEdge w) Finset.univ p
          then ambientParentMass 3 n p else 0)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ambientParentMass_sum]
    change _ = 1 - κ * finiteEventMass (ambientParentMass 3 n)
      (ambientTriangleActive (tournamentEdge w) Finset.univ)
    rw [hm]
    ring
  rw [he, ambientAlphaScore_as_mean]
  apply Finset.sum_congr rfl
  intro p _
  rw [small_count_indicator le_rfl w.property]
  unfold ambientTriangleActive
  split_ifs <;> ring

theorem strongWeight_one {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (κ : ℝ) :
    strongWeight n N κ 1 = 1 := by
  simp [strongWeight, singleton_ambient_score hn, card_strongWorlds_one]

theorem strongWeight_two (n N : ℕ) (κ : ℝ) : strongWeight n N κ 2 = 0 := by
  simp [strongWeight, strongWorlds_two_empty]

theorem strongWeight_three {n : ℕ} (hn : 3 ≤ n) (N : ℕ) (κ : ℝ) :
    strongWeight n N κ 3 = (1 - κ / (n : ℝ)^3)^N / 3 := by
  unfold strongWeight
  rw [Finset.sum_congr (s₂ := strongWorlds 3) (g := fun _ => (1 - κ / (n : ℝ)^3)^N)
    rfl (fun _ hw => congrArg (fun x : ℝ => x^N) (trimer_ambient_score hn κ hw)),
    Finset.sum_const, card_strongWorlds_three, nsmul_eq_mul]
  norm_num [Nat.factorial]
  ring

end
end TongWorld.TemporalSelection
