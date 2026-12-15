import TongWorld.TournamentPosterior

/-!
# Trimer ranks in labelled tournaments

Read the strongly connected components from source to sink. Marking each
trimer by a weight depending on its component rank gives the elementary
symmetric sum over the available ranks after factorial normalization.
-/

namespace TongWorld.TemporalSelection

open scoped Classical
noncomputable section

/-- Sizes of the successive source components, in condensation order. -/
def componentSizes {n : ℕ} (w : TournamentWorld n) : List ℕ :=
  if hn : 0 < n then
    let d := sourceDecomposition hn w
    d.1.val :: componentSizes d.2.2.2
  else []
termination_by n
decreasing_by
  have hs := (Finset.mem_Icc.mp d.1.property).1
  exact Nat.sub_lt hn hs

@[simp] theorem componentSizes_zero (w : TournamentWorld 0) : componentSizes w = [] := by
  rw [componentSizes, dif_neg (by decide)]

/-- Reassembling a decomposed world prepends exactly its source size. -/
theorem componentSizes_sourceCompose {n : ℕ} (d : SourceData n) :
    componentSizes (sourceCompose d) = d.1.val :: componentSizes d.2.2.2 := by
  have hn : 0 < n := (Finset.mem_Icc.mp d.1.property).1.trans (Finset.mem_Icc.mp d.1.property).2
  rw [componentSizes, dif_pos hn]
  have h : sourceDecomposition hn (sourceCompose d) = d :=
    (sourceDecomposition hn).apply_symm_apply d
  exact congrArg (fun b : SourceData n => b.1.val :: componentSizes b.2.2.2) h

/-- A trimer contributes the value of the test function at its zero-based rank.
Every component shifts the remaining ranks by one. -/
def markedProduct (g : ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | s :: l => (if s = 3 then g 0 else 1) * markedProduct (fun i => g (i+1)) l

@[simp] theorem markedProduct_nil (g : ℕ → ℝ) : markedProduct g [] = 1 := rfl

@[simp] theorem markedProduct_cons (g : ℕ → ℝ) (s : ℕ) (l : List ℕ) :
    markedProduct g (s :: l) = (if s = 3 then g 0 else 1) * markedProduct (fun i => g (i+1)) l :=
  rfl

/-- The modular class fixes both the number of components and the number marked. -/
theorem componentSizes_modular {m n : ℕ} {w : TournamentWorld n} (h : modularClass m n w) :
    (componentSizes w).length = n - 2*m ∧ (componentSizes w).count 3 = m := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    have hm := modular_size h
    by_cases hn : n = 0
    · subst n
      simp [show m = 0 by omega]
    obtain ⟨d, rfl⟩ := sourceCompose_surjective (by omega : 0 < n) w
    rw [componentSizes_sourceCompose]
    rcases d with ⟨⟨s,hs⟩, ⟨S,hS⟩, ⟨u,hu⟩, v⟩
    have hs' := Finset.mem_Icc.mp hs
    have hu' : u ∈ strongWorlds s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    obtain ⟨ha,hv⟩ := (modular_source_iff hs'.1 m (sourceLabels S hS) u v hu').mp h
    obtain ⟨hl,hc⟩ := ih (n-s) (by omega) (w := v)
      (show modularClass (if s = 1 then m else m-1) (n-s) v from hv)
    rcases ha with h1 | ⟨h3,hpos⟩
    · subst s
      simp at hl hc ⊢
      omega
    · subst s
      simp at hl hc ⊢
      omega

/-- Split a placement according as rank zero is vacant or occupied. -/
private theorem rank_sum_succ (d m : ℕ) (g : ℕ → ℝ) :
    (∑ S ∈ (Finset.range (d+1)).powersetCard (m+1), ∏ i ∈ S, g i) =
      (∑ S ∈ (Finset.range d).powersetCard (m+1), ∏ i ∈ S, g (i+1)) +
      g 0 * (∑ S ∈ (Finset.range d).powersetCard m, ∏ i ∈ S, g (i+1)) := by
  let e : ℕ ↪ ℕ := ⟨fun i => i+1, fun i j => by simp⟩
  let R := (Finset.range d).map e
  have h0 : 0 ∉ R := by simp [R,e]
  have hmiss {j : ℕ} {S : Finset ℕ} (hS : S ∈ R.powersetCard j) : 0 ∉ S :=
    fun h => h0 ((Finset.mem_powersetCard.mp hS).1 h)
  have hd : Disjoint (R.powersetCard (m+1)) ((R.powersetCard m).image (insert 0)) := by
    apply Finset.disjoint_left.mpr
    intro S hS hT
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hT
    exact hmiss hS (Finset.mem_insert_self _ _)
  have hin : Set.InjOn (insert 0) (↑(R.powersetCard m) : Set (Finset ℕ)) := by
    intro S hS T hT he
    have h := congrArg (fun U : Finset ℕ => U.erase 0) he
    simpa only [Finset.erase_insert (hmiss hS), Finset.erase_insert (hmiss hT)] using h
  have shift (j : ℕ) : (∑ S ∈ R.powersetCard j, ∏ i ∈ S, g i) =
      ∑ S ∈ (Finset.range d).powersetCard j, ∏ i ∈ S, g (i+1) := by
    rw [Finset.powersetCard_map, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro S _
    exact Finset.prod_map S e g
  rw [show Finset.range (d+1) = insert 0 R from Finset.range_add_one' d,
    Finset.powersetCard_succ_insert h0, Finset.sum_union hd, Finset.sum_image hin,
    shift, ← shift m, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ hS => Finset.prod_insert (hmiss hS)

/-- The exact marked weight of a modular class. Every placement has coefficient
`z ^ m`, including the empty placement. Infeasible classes give zero on both sides. -/
theorem weighted_marked_modular_enumeration {n : ℕ} (f : ∀ k, TournamentWorld k → ℝ) (z : ℝ)
    (h0 : (∑ w, f 0 w) = 1)
    (h1 : 1 ≤ n → (∑ w ∈ strongWorlds 1, f 1 w) / (1 : ℕ).factorial = 1)
    (h3 : 3 ≤ n → (∑ w ∈ strongWorlds 3, f 3 w) / (3 : ℕ).factorial = z)
    (hmul : ∀ (k : ℕ), 0 < k → k ≤ n → ∀ s ∈ Finset.Icc 1 k,
      ∀ (e : Fin s ⊕ Fin (k-s) ≃ Fin k) (u : TournamentWorld s) (v : TournamentWorld (k-s)),
      f k (sourceJoin e u v) = f s u * f (k-s) v) (m : ℕ) (g : ℕ → ℝ) :
    (∑ w ∈ Finset.univ.filter (fun w : TournamentWorld n =>
      ModularTournament (tournamentEdge w) m), f n w * markedProduct g (componentSizes w)) /
        n.factorial =
      z ^ m * ∑ S ∈ (Finset.range (n-2*m)).powersetCard m, ∏ i ∈ S, g i := by
  let F := fun (a : ℕ → ℝ) k (w : TournamentWorld k) => f k w * markedProduct a (componentSizes w)
  suffices H : ∀ k ≤ n, ∀ j (a : ℕ → ℝ), modPart (F a) k j =
      z ^ j * ∑ S ∈ (Finset.range (k-2*j)).powersetCard j, ∏ i ∈ S, a i from H n le_rfl m g
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkn j a
    by_cases hsize : k < 3*j
    · have he : (Finset.range (k-2*j)).powersetCard j = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_range]; omega)
      unfold modPart
      rw [he, Finset.sum_empty, mul_zero, Finset.sum_eq_zero, zero_div]
      intro w hw
      have h := modular_size (m := j) (w := w) (Finset.mem_filter.mp hw).2
      omega
    by_cases hk : k = 0
    · have hj : j = 0 := by omega
      subst j k
      have hall (w : TournamentWorld 0) : ModularTournament (tournamentEdge w) 0 := by
        have ht := small_tournament_modular (E := tournamentEdge w) (by decide) w.property
        have hm := modular_size (w := w) (m := (directedTriangles (tournamentEdge w)).card) ht
        rwa [show (directedTriangles (tournamentEdge w)).card = 0 by omega] at ht
      simp [modPart, F, hall, h0]
    have hpos : 0 < k := by omega
    let L := fun s (u : TournamentWorld s) => f s u * (if s = 3 then a 0 else 1)
    let b := fun i => a (i+1)
    have hl : (∑ u ∈ strongWorlds 1, L 1 u) / (1 : ℕ).factorial = 1 := by
      simpa [L] using h1 (by omega)
    have ht (h : 3 ≤ k) : (∑ u ∈ strongWorlds 3, L 3 u) / (3 : ℕ).factorial = z * a 0 := by
      simp only [L, if_true, ← Finset.sum_mul, mul_div_right_comm, h3 (h.trans hkn)]
    have hj (s : ℕ) (hs : s ∈ Finset.Icc 1 k) (S : Finset (Fin k)) (hS : S.card = s)
        (u : TournamentWorld s) (v : TournamentWorld (k-s)) (hu : u ∈ strongWorlds s) :
        F a k (sourceJoin (sourceLabels S hS) u v) = L s u * F b (k-s) v := by
      have he : componentSizes (sourceJoin (sourceLabels S hS) u v) = s :: componentSizes v :=
        componentSizes_sourceCompose (n := k) ⟨⟨s,hs⟩, ⟨S,hS⟩, ⟨u,(Finset.mem_filter.mp hu).2⟩, v⟩
      simp only [F, L, b, he, markedProduct_cons, hmul k hpos hkn s hs]
      ring
    rw [modPart_recurrence (F a) L (F b) (z * a 0) hpos hl ht hj,
      ih (k-1) (by omega) (by omega)]
    cases j with
    | zero => simp
    | succ j =>
      rw [if_pos (show 3 ≤ k ∧ 0 < j+1 by omega), ih (k-3) (by omega) (by omega),
        Nat.succ_sub_one, show k-1-2*(j+1) = k-3-2*j by omega,
        show k-2*(j+1) = k-3-2*j+1 by omega, rank_sum_succ, pow_succ]
      unfold b
      ring

/-- The exact placement sum for the critical tournament likelihood. -/
theorem marked_modularClass_partition (κ : ℕ → ℝ) (t : ℝ) (m n : ℕ) (g : ℕ → ℝ) :
    (∑ w ∈ Finset.univ.filter (modularClass m n),
      tournamentWeight n (groupCriticalEpisodes (κ n) t n) (κ n) n w *
        markedProduct g (componentSizes w)) / n.factorial =
      groupCriticalTrimerFugacity (κ n) t n ^ m *
        ∑ S ∈ (Finset.range (n-2*m)).powersetCard m, ∏ i ∈ S, g i := by
  let N := groupCriticalEpisodes (κ n) t n
  exact weighted_marked_modular_enumeration (n := n) (tournamentWeight n N (κ n))
    (groupCriticalTrimerFugacity (κ n) t n)
    (by simpa [tournamentPartition] using tournamentPartition_empty n N (κ n))
    (fun hn => strongWeight_one hn N (κ n)) (fun hn => strongWeight_three hn N (κ n))
    (fun _ _ hkn _ _ e u v => tournamentWeight_join hkn N (κ n) e u v) m g

/-- Zero-based ranks occupied by trimer components. -/
def trimerRanks (sizes : List ℕ) : Finset ℕ :=
  (Finset.range sizes.length).filter (fun i => sizes[i]? = some 3)

private theorem trimerRanks_cons (s : ℕ) (l : List ℕ) :
    trimerRanks (s :: l) =
      let R := (trimerRanks l).map ⟨fun i => i + 1, fun i j => by simp⟩
      if s = 3 then insert 0 R else R := by
  simp only [trimerRanks, List.length_cons, Finset.range_add_one', Finset.filter_insert,
    Finset.filter_map, Function.comp_def, Function.Embedding.coeFn_mk, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq]

theorem trimerRanks_card (l : List ℕ) : (trimerRanks l).card = l.count 3 := by
  induction l with
  | nil => simp [trimerRanks]
  | cons s l ih =>
    rw [trimerRanks_cons]
    by_cases h : s = 3 <;> simp [h, ih]

/-- The recursive marking is exactly the product over trimer ranks. -/
theorem markedProduct_eq_prod (g : ℕ → ℝ) (l : List ℕ) :
    markedProduct g l = ∏ i ∈ trimerRanks l, g i := by
  induction l generalizing g with
  | nil => simp [trimerRanks]
  | cons s l ih =>
    rw [trimerRanks_cons, markedProduct_cons, ih]
    by_cases h : s = 3 <;> simp [h, Finset.prod_map]

/-- A modular world's rank set is an admissible placement. -/
theorem trimerRanks_modular {m n : ℕ} {w : TournamentWorld n} (h : modularClass m n w) :
    trimerRanks (componentSizes w) ∈ (Finset.range (n-2*m)).powersetCard m := by
  obtain ⟨hl,hc⟩ := componentSizes_modular h
  exact Finset.mem_powersetCard.mpr
    ⟨by rw [← hl]; exact Finset.filter_subset _ _, (trimerRanks_card _).trans hc⟩

private theorem placement_weight {m n : ℕ} (W : TournamentWorld n → ℝ) (c : ℝ)
    (hW : ∀ g : ℕ → ℝ,
      (∑ w ∈ Finset.univ.filter (modularClass m n), W w * markedProduct g (componentSizes w)) /
        n.factorial = c * ∑ U ∈ (Finset.range (n-2*m)).powersetCard m, ∏ i ∈ U, g i)
    {S : Finset ℕ} (hS : S ∈ (Finset.range (n-2*m)).powersetCard m) :
    (∑ w ∈ Finset.univ.filter (fun w => modularClass m n w ∧ trimerRanks (componentSizes w) = S),
      W w) / n.factorial = c := by
  let g := fun i => if i ∈ S then (1 : ℝ) else 0
  have test (U : Finset ℕ) (hU : U ∈ (Finset.range (n-2*m)).powersetCard m) :
      (∏ i ∈ U, g i) = if U = S then 1 else 0 := by
    have he : (∀ i ∈ U, i ∈ S) ↔ U = S :=
      ⟨fun h => Finset.eq_of_subset_of_card_le (fun _ hi => h _ hi)
        ((Finset.mem_powersetCard.mp hS).2.trans (Finset.mem_powersetCard.mp hU).2.symm).le,
       fun h => by rw [h]; simp⟩
    simp only [g, Finset.prod_boole, he]
  have hs : (∑ U ∈ (Finset.range (n-2*m)).powersetCard m, ∏ i ∈ U, g i) = 1 := by
    rw [Finset.sum_congr rfl test]
    simp [hS]
  have h := hW g
  rw [hs, mul_one] at h
  rw [← h, ← Finset.filter_filter, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [markedProduct_eq_prod, test _ (trimerRanks_modular (Finset.mem_filter.mp hw).2)]
  simp only [mul_ite, mul_one, mul_zero]

/-- Every admissible trimer placement has exactly the same labelled multiplicity. -/
theorem modular_placement_enumeration {m n : ℕ} {S : Finset ℕ}
    (hS : S ∈ (Finset.range (n-2*m)).powersetCard m) :
    ((Finset.univ.filter (fun w => modularClass m n w ∧ trimerRanks (componentSizes w) = S)).card :
      ℝ) / n.factorial = (1/3:ℝ)^m := by
  have h := placement_weight (m := m) (n := n) (fun _ => 1) ((1/3:ℝ)^m)
    (weighted_marked_modular_enumeration (n := n) (fun _ _ => 1) (1/3)
      (by simp [card_tournamentWorld])
      (fun _ => by simp [card_strongWorlds_one])
      (fun _ => by norm_num [card_strongWorlds_three, Nat.factorial])
      (fun _ _ _ _ _ _ _ _ => (one_mul _).symm) m) hS
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h

/-- Each admissible placement has equal weight under the critical likelihood. -/
theorem modular_placement_partition (κ : ℕ → ℝ) (t : ℝ) {m n : ℕ} {S : Finset ℕ}
    (hS : S ∈ (Finset.range (n-2*m)).powersetCard m) :
    eventPartition κ t (fun k w => modularClass m k w ∧ trimerRanks (componentSizes w) = S) n =
      groupCriticalTrimerFugacity (κ n) t n ^ m := by
  unfold eventPartition
  convert placement_weight (tournamentWeight n (groupCriticalEpisodes (κ n) t n) (κ n) n)
    _ (marked_modularClass_partition κ t m n) hS using 1
  congr 3

end
end TongWorld.TemporalSelection
