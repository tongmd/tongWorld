import TongWorld.ComputationalCrystallization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Factorial.BigOperators

namespace TongWorld.TemporalSelection

open scoped BigOperators
open Filter

abbrev UpperPair (s : ℕ) := {p : Fin s × Fin s // p.1 < p.2}

def spanSum {s : ℕ} (B : Finset (UpperPair s)) : ℕ :=
  ∑ p ∈ B, (p.val.2.val - p.val.1.val)

noncomputable def outdeg {s : ℕ} (C : Fin s → Fin s → Prop) (v : Fin s) : ℕ := by
  classical
  exact (Finset.univ.filter fun u => C v u).card

noncomputable def scoreBackEdges {s : ℕ} (C : Fin s → Fin s → Prop)
    (π : Equiv.Perm (Fin s)) : Finset (UpperPair s) := by
  classical
  exact Finset.univ.filter fun p => C (π p.val.1) (π p.val.2)

noncomputable def backSpan {s : ℕ} (C : Fin s → Fin s → Prop) (π : Equiv.Perm (Fin s)) : ℕ :=
  spanSum (scoreBackEdges C π)

noncomputable def cutBackEdges {s : ℕ} (B : Finset (UpperPair s)) (k : ℕ) : Finset (UpperPair s) :=
  B.filter fun p => p.val.1.val < k ∧ k ≤ p.val.2.val

noncomputable def landauExcess {s : ℕ} (C : Fin s → Fin s → Prop)
    (π : Equiv.Perm (Fin s)) (k : ℕ) : ℕ :=
  (∑ i ∈ (Finset.univ : Finset (Fin s)).filter (fun i => i.val < k), outdeg C (π i)) -
    k * (k - 1) / 2

private noncomputable def arcIndicator {V : Type*} (E : V → V → Prop) (u v : V) : ℕ := by
  classical
  exact if E u v then 1 else 0

private def triangleSource {V : Type*} (E : V → V → Prop) (T : Finset V) (v : V) : Prop :=
  v ∈ T ∧ ∀ u ∈ T, u ≠ v → E v u

private theorem triangleSource_unique {V : Type*} {E : V → V → Prop} (hE : IsTournament E)
    {T : Finset V} {u v : V} (hu : triangleSource E T u) (hv : triangleSource E T v) : u = v := by
  by_contra h
  exact hE.2.1 u v (hu.2 v hv.1 (Ne.symm h)) (hv.2 u hu.1 h)

private theorem triangle_not_source {V : Type*} [DecidableEq V] {E : V → V → Prop}
    (hE : IsTournament E) {T : Finset V} (hT : IsDirectedTriangle E T)
    {v : V} (hv : triangleSource E T v) : False := by
  obtain ⟨_, a, b, c, rfl, hab, hbc, hca⟩ := hT
  obtain ⟨hneab, hnebc, hneca⟩ := triangle_vertices_distinct E hE hab hbc hca
  have hm := hv.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact hE.2.1 _ _ hca (hv.2 c (by simp) hneca)
  · exact hE.2.1 _ _ hab (hv.2 a (by simp) hneab)
  · exact hE.2.1 _ _ hbc (hv.2 b (by simp) hnebc)

private theorem nontriangle_has_source {V : Type*} [DecidableEq V] {E : V → V → Prop}
    (hE : IsTournament E) {T : Finset V} (hcard : T.card = 3)
    (hnot : ¬IsDirectedTriangle E T) : ∃ v, triangleSource E T v := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have ha (h₁ : E a b) (h₂ : E a c) : ∃ v, triangleSource E {a, b, c} v := by
    refine ⟨a, by simp, ?_⟩
    simp +contextual [h₁, h₂]
  have hb (h₁ : E b a) (h₂ : E b c) : ∃ v, triangleSource E {a, b, c} v := by
    refine ⟨b, by simp, ?_⟩
    simp +contextual [h₁, h₂]
  have hc (h₁ : E c a) (h₂ : E c b) : ∃ v, triangleSource E {a, b, c} v := by
    refine ⟨c, by simp, ?_⟩
    simp +contextual [h₁, h₂]
  rcases hE.2.2 a b hab with hab' | hba
  · rcases hE.2.2 a c hac with hac' | hca
    · exact ha hab' hac'
    · rcases hE.2.2 b c hbc with hbc' | hcb
      · exact (hnot (directedTriangle_of_edges hE hab' hbc' hca)).elim
      · exact hc hca hcb
  · rcases hE.2.2 b c hbc with hbc' | hcb
    · exact hb hba hbc'
    · rcases hE.2.2 a c hac with hac' | hca
      · exact (hnot ⟨hcard, a, c, b, by ext; simp [or_comm], hac', hcb, hba⟩).elim
      · exact hc hca hcb

private theorem triangle_count_add_score {s : ℕ} {C : Fin s → Fin s → Prop}
    (hC : IsTournament C) :
    (directedTriangles C).card + (∑ v : Fin s, (outdeg C v).choose 2) = s.choose 3 := by
  classical
  let triples := (Finset.univ : Finset (Fin s)).powersetCard 3
  let transitive := triples.filter (fun T => ¬IsDirectedTriangle C T)
  let wins (v : Fin s) := Finset.univ.filter (fun u => C v u)
  let forks := (Finset.univ : Finset (Fin s)).sigma (fun v => (wins v).powersetCard 2)
  have hforks : forks.card = transitive.card := by
    apply Finset.card_bij (fun p _ => insert p.1 p.2)
    · intro p hp
      have hm := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2
      have hn : p.1 ∉ p.2 := fun h => hC.1 _ ((Finset.mem_filter.mp (hm.1 h)).2)
      have hs : triangleSource C (insert p.1 p.2) p.1 := by
        refine ⟨by simp, ?_⟩
        intro u hu hne
        exact (Finset.mem_filter.mp (hm.1 ((Finset.mem_insert.mp hu).resolve_left hne))).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_not_mem hn, hm.2]⟩,
        fun h => triangle_not_source hC h hs⟩
    · rintro ⟨u, A⟩ hu ⟨v, B⟩ hv h
      have hA := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hu).2).1
      have hB := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hv).2).1
      change insert u A = insert v B at h
      have hsource (a : Fin s) (P : Finset (Fin s)) (hP : P ⊆ wins a) :
          triangleSource C (insert a P) a := by
        refine ⟨by simp, ?_⟩
        intro x hx hne
        exact (Finset.mem_filter.mp (hP ((Finset.mem_insert.mp hx).resolve_left hne))).2
      have huv := triangleSource_unique hC (hsource u A hA) (h ▸ hsource v B hB : triangleSource C (insert u A) v)
      subst v
      have he := congrArg (fun P : Finset (Fin s) => P.erase u) h
      have hna : u ∉ A := fun hu => hC.1 _ ((Finset.mem_filter.mp (hA hu)).2)
      have hnb : u ∉ B := fun hu => hC.1 _ ((Finset.mem_filter.mp (hB hu)).2)
      have hAB : A = B := by simpa [hna, hnb] using he
      subst B
      rfl
    · intro T hT
      obtain ⟨hT', hnot⟩ := Finset.mem_filter.mp hT
      have hc := (Finset.mem_powersetCard.mp hT').2
      obtain ⟨v, hv, hw⟩ := nontriangle_has_source hC hc hnot
      refine ⟨⟨v, T.erase v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ v, ?_⟩,
        Finset.insert_erase hv⟩
      exact Finset.mem_powersetCard.mpr ⟨fun u hu => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hw u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1⟩,
        by rw [Finset.card_erase_of_mem hv, hc]⟩
  have htri : triples.filter (IsDirectedTriangle C) = directedTriangles C := by
    ext T
    simp only [triples, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, mem_directedTriangles]
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  have htotal := Finset.filter_card_add_filter_neg_card_eq_card (s := triples) (IsDirectedTriangle C)
  have hf : forks.card = ∑ v : Fin s, (outdeg C v).choose 2 := by
    simp [forks, Finset.card_sigma, Finset.card_powersetCard, wins, outdeg]
  have ht : triples.card = s.choose 3 := by simp [triples]
  rw [htri] at htotal
  change (directedTriangles C).card + transitive.card = triples.card at htotal
  rwa [← hforks, hf, ht] at htotal

theorem tournament_triangle_count_score_formula {s : ℕ} {C : Fin s → Fin s → Prop}
    (hC : IsTournament C) :
    (directedTriangles C).card = s.choose 3 - ∑ v : Fin s, (outdeg C v).choose 2 := by
  have := triangle_count_add_score hC
  omega

private theorem sum_internal_arcs {V : Type*} {E : V → V → Prop} (hE : IsTournament E)
    (S : Finset V) : (∑ u ∈ S, ∑ v ∈ S, arcIndicator E u v) = S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_not_mem ha, Nat.choose_succ_succ, Nat.choose_one_right,
      Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha, arcIndicator, if_neg (hE.1 a), zero_add, Finset.sum_add_distrib]
    rw [show (∑ u ∈ S, ∑ v ∈ S, if E u v then 1 else 0) = S.card.choose 2 from ih]
    have hpair : (∑ v ∈ S, if E a v then 1 else 0) + (∑ v ∈ S, if E v a then 1 else 0) = S.card := by
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ _v ∈ S, 1 := by
          apply Finset.sum_congr rfl
          intro v hv
          have hne : a ≠ v := fun h => ha (h ▸ hv)
          rcases hE.2.2 a v hne with h | h
          · simp [h, hE.2.1 a v h]
          · simp [h, hE.2.1 v a h]
        _ = _ := by simp
    rw [show Nat.succ 1 = 2 by rfl]
    omega

private theorem score_prefix_eq_choose_add_cut {s k : ℕ} {C : Fin s → Fin s → Prop}
    (hC : IsTournament C) (π : Equiv.Perm (Fin s)) (hk : k ≤ s) :
    (∑ i ∈ (Finset.univ : Finset (Fin s)).filter (fun i => i.val < k), outdeg C (π i)) =
      k.choose 2 + (cutBackEdges (scoreBackEdges C π) k).card := by
  classical
  let E (u v : Fin s) := C (π u) (π v)
  have hE : IsTournament E := ⟨fun u => hC.1 _, fun u v => hC.2.1 _ _,
    fun u v h => hC.2.2 _ _ (fun heq => h (π.injective heq))⟩
  let S := (Finset.univ : Finset (Fin s)).filter (fun i => i.val < k)
  let T := (Finset.univ : Finset (Fin s)).filter (fun i => ¬i.val < k)
  have hS : S.card = k := by
    rw [← Fintype.card_fin k, ← Finset.card_univ]
    apply Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    · simp
    · intro i _ j _ heq
      exact Fin.ext (congrArg (fun v : Fin k => v.val) heq)
    · intro j _
      exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [S, j.isLt], rfl⟩
  have hdeg (i : Fin s) : outdeg C (π i) = (∑ v : Fin s, arcIndicator E i v) := by
    unfold outdeg
    rw [Finset.card_filter]
    exact (Equiv.sum_comp π (arcIndicator C (π i))).symm
  let arcs := (S ×ˢ T).filter (fun p => E p.1 p.2)
  have hcuts : (cutBackEdges (scoreBackEdges C π) k).card = arcs.card := by
    apply Finset.card_bij (fun p _ => p.val)
    · intro p hp
      simpa [cutBackEdges, scoreBackEdges, arcs, S, T, E, Finset.mem_product, and_assoc,
        and_comm, and_left_comm, not_lt] using hp
    · intro p _ q _ heq
      exact Subtype.ext heq
    · intro p hp
      have hh : p.1.val < k ∧ k ≤ p.2.val ∧ E p.1 p.2 := by
        simpa [arcs, S, T, Finset.mem_product, not_lt, and_assoc] using hp
      let edge : UpperPair s := ⟨p, by change p.1.val < p.2.val; omega⟩
      exact ⟨edge, by simpa [cutBackEdges, scoreBackEdges, edge, E, and_assoc, and_comm,
        and_left_comm] using hh, rfl⟩
  have hcount : (∑ u ∈ S, ∑ v ∈ T, arcIndicator E u v) = arcs.card := by
    rw [← Finset.sum_product S T (fun p => arcIndicator E p.1 p.2)]
    exact (Finset.card_filter (fun p => E p.1 p.2) (S ×ˢ T)).symm
  change (∑ i ∈ S, outdeg C (π i)) = _
  rw [hcuts, ← hS, ← sum_internal_arcs hE S, ← hcount]
  simp_rw [hdeg, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin s => i.val < k) (arcIndicator E _)]
  exact Finset.sum_add_distrib

theorem landau_excess_eq_cut_backEdges {s k : ℕ} {C : Fin s → Fin s → Prop}
    (hC : IsTournament C) (π : Equiv.Perm (Fin s)) (hk : k ≤ s) :
    landauExcess C π k = (cutBackEdges (scoreBackEdges C π) k).card := by
  classical
  rw [landauExcess, score_prefix_eq_choose_add_cut hC π hk, Nat.choose_two_right]
  exact Nat.add_sub_cancel_left _ _

theorem spanSum_eq_sum_cuts {s : ℕ} (B : Finset (UpperPair s)) :
    spanSum B = ∑ k ∈ Finset.Ico 1 s, (cutBackEdges B k).card := by
  classical
  unfold spanSum cutBackEdges
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.card_filter]
  have hfilter : ((Finset.Ico 1 s).filter fun k => p.val.1.val < k ∧ k ≤ p.val.2.val) =
      Finset.Ioc p.val.1.val p.val.2.val := by
    ext k
    have hlt := p.val.2.isLt
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [hfilter, Nat.card_Ioc]

theorem strongly_connected_cut_backEdges_pos {s k : ℕ} {C : Fin s → Fin s → Prop}
    (π : Equiv.Perm (Fin s)) (hC : ∀ u v, SameSCC C u v) (hk : 1 ≤ k) (hks : k < s) :
    1 ≤ (cutBackEdges (scoreBackEdges C π) k).card := by
  classical
  by_contra! h
  have hempty : cutBackEdges (scoreBackEdges C π) k = ∅ := by
    apply Finset.card_eq_zero.mp
    omega
  have hclosed : ∀ {u v}, C u v → (π.symm u).val < k → (π.symm v).val < k := by
    intro u v huv hu
    by_contra! hv
    let edge : UpperPair s := ⟨(π.symm u, π.symm v), by change (π.symm u).val < (π.symm v).val; omega⟩
    have hm : edge ∈ cutBackEdges (scoreBackEdges C π) k := by
      simpa [cutBackEdges, scoreBackEdges, edge] using And.intro huv (And.intro hu hv)
    simp [hempty] at hm
  let first : Fin s := ⟨0, by omega⟩
  let last : Fin s := ⟨k, hks⟩
  have hpath : Reaches C (π first) (π last) := (hC _ _).1
  have hp : (π.symm (π first)).val < k := by simpa [first] using hk
  have hstay (v : Fin s) (path : Reaches C (π first) v) : (π.symm v).val < k := by
    induction path with
    | refl => exact hp
    | tail _ hedge ih => exact hclosed hedge ih
  have hlast := hstay _ hpath
  simp [last] at hlast

theorem strongly_connected_backSpan_ge {s : ℕ} {C : Fin s → Fin s → Prop}
    (π : Equiv.Perm (Fin s)) (hC : ∀ u v, SameSCC C u v) : s - 1 ≤ backSpan C π := by
  rw [backSpan, spanSum_eq_sum_cuts]
  calc
    s - 1 = ∑ _k ∈ Finset.Ico 1 s, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun k hk =>
      strongly_connected_cut_backEdges_pos π hC (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2

theorem backSpan_eq_sum_landau {s : ℕ} {C : Fin s → Fin s → Prop}
    (hC : IsTournament C) (π : Equiv.Perm (Fin s)) :
    backSpan C π = ∑ k ∈ Finset.Ico 1 s, landauExcess C π k := by
  rw [backSpan, spanSum_eq_sum_cuts]
  exact Finset.sum_congr rfl fun k hk =>
    (landau_excess_eq_cut_backEdges hC π (Finset.mem_Ico.mp hk).2.le).symm

theorem strongly_connected_landau_pos {s k : ℕ} {C : Fin s → Fin s → Prop}
    (hC : IsTournament C) (π : Equiv.Perm (Fin s)) (hstrong : ∀ u v, SameSCC C u v)
    (hk : 1 ≤ k) (hks : k < s) : 1 ≤ landauExcess C π k := by
  rw [landau_excess_eq_cut_backEdges hC π hks.le]
  exact strongly_connected_cut_backEdges_pos π hstrong hk hks

theorem score_span_summation_by_parts {R : Type*} [CommRing R] (s : ℕ) (degree excess : ℕ → R)
    (hzero : excess 0 = 0) (hend : excess s = 0) :
    (∑ i ∈ Finset.range s, -degree i * (excess (i + 1) - excess i)) =
      ∑ i ∈ Finset.range s, excess (i + 1) * (degree (i + 1) - degree i) := by
  have htel := Finset.sum_range_sub (fun i => degree i * excess i) s
  rw [hzero, hend, mul_zero, mul_zero, sub_zero] at htel
  have hpoint (i : ℕ) : -degree i * (excess (i + 1) - excess i) =
      excess (i + 1) * (degree (i + 1) - degree i) -
        (degree (i + 1) * excess (i + 1) - degree i * excess i) := by ring
  simp_rw [hpoint, Finset.sum_sub_distrib]
  rw [Finset.sum_sub_distrib] at htel
  rw [htel, sub_zero]

noncomputable def indexedOutdeg {s : ℕ} (C : Fin s → Fin s → Prop) (π : Equiv.Perm (Fin s))
    (i : ℕ) : ℕ := by
  classical
  exact if hi : i < s then outdeg C (π ⟨i, hi⟩) else 0

private theorem sum_indexedOutdeg {s k : ℕ} {C : Fin s → Fin s → Prop}
    (π : Equiv.Perm (Fin s)) (hk : k ≤ s) :
    (∑ i ∈ Finset.range k, indexedOutdeg C π i) =
      ∑ i ∈ (Finset.univ : Finset (Fin s)).filter (fun i => i.val < k), outdeg C (π i) := by
  classical
  apply Finset.sum_bij fun i hi => (⟨i, (Finset.mem_range.mp hi).trans_le hk⟩ : Fin s)
  · intro i hi
    simp [Finset.mem_range.mp hi]
  · intro i _ j _ heq
    exact congrArg (fun v : Fin s => v.val) heq
  · intro i hi
    exact ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩
  · intro i hi
    simp [indexedOutdeg, (Finset.mem_range.mp hi).trans_le hk]

private theorem sum_shift_eq_Ico {R : Type*} [AddCommMonoid R] (s : ℕ) (f : ℕ → R)
    (hzero : f 0 = 0) (hend : f s = 0) :
    (∑ i ∈ Finset.range s, f (i + 1)) = ∑ i ∈ Finset.Ico 1 s, f i := by
  cases s with
  | zero => simp
  | succ s =>
    have h := Finset.sum_range_add_sum_Ico f (show 1 ≤ s + 1 by omega)
    calc
      (∑ i ∈ Finset.range (s + 1), f (i + 1)) = ∑ i ∈ Finset.range ((s + 1) + 1), f i := by
        rw [Finset.sum_range_succ' f (s + 1), hzero, add_zero]
      _ = ∑ i ∈ Finset.range (s + 1), f i := by rw [Finset.sum_range_succ f (s + 1), hend, add_zero]
      _ = _ := by simpa [hzero] using h.symm

private theorem sum_choose_two (s : ℕ) : (∑ i ∈ Finset.range s, i.choose 2) = s.choose 3 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]; exact Nat.add_comm _ _

theorem score_sort_exists {s : ℕ} (C : Fin s → Fin s → Prop) :
    ∃ π : Equiv.Perm (Fin s), Monotone (fun i => outdeg C (π i)) :=
  ⟨Tuple.sort (outdeg C), by simpa only [Function.comp_def] using Tuple.monotone_sort (outdeg C)⟩

theorem landau_span_identity {s : ℕ} {C : Fin s → Fin s → Prop}
    (hC : IsTournament C) (π : Equiv.Perm (Fin s)) :
    2 * ((directedTriangles C).card : ℝ) - (backSpan C π : ℝ) =
      ∑ k ∈ Finset.Ico 1 s, (landauExcess C π k : ℝ) *
        ((indexedOutdeg C π k : ℝ) - (indexedOutdeg C π (k - 1) : ℝ)) := by
  classical
  let degree (i : ℕ) : ℝ := indexedOutdeg C π i
  let excess (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, (degree i - (i : ℝ))
  have hdiff (i : ℕ) : excess (i + 1) - excess i = degree i - (i : ℝ) := by
    dsimp only [excess]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hcut (k : ℕ) (hk : k ≤ s) : excess k = (landauExcess C π k : ℝ) := by
    have hpre := (sum_indexedOutdeg (C := C) π hk).trans (score_prefix_eq_choose_add_cut hC π hk)
    rw [← landau_excess_eq_cut_backEdges hC π hk] at hpre
    have hreal : (∑ i ∈ Finset.range k, degree i) = (k.choose 2 : ℝ) + (landauExcess C π k : ℝ) := by
      dsimp [degree]
      exact_mod_cast hpre
    have hbase : (∑ i ∈ Finset.range k, (i : ℝ)) = (k.choose 2 : ℝ) := by
      rw [← Nat.cast_sum, (Finset.sum_range_id k).trans (Nat.choose_two_right k).symm]
    dsimp only [excess]
    rw [Finset.sum_sub_distrib, hreal, hbase]
    ring
  have hzero : excess 0 = 0 := by simp [excess]
  have hend : excess s = 0 := by
    rw [hcut s le_rfl, landau_excess_eq_cut_backEdges hC π le_rfl]
    have hempty : cutBackEdges (scoreBackEdges C π) s = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro p hp
      exact (not_le_of_gt p.val.2.isLt) (Finset.mem_filter.mp hp).2.2
    simp [hempty]
  have hspan : (backSpan C π : ℝ) =
      ∑ i ∈ Finset.range s, -(i : ℝ) * (degree i - (i : ℝ)) := by
    have hs := score_span_summation_by_parts s (fun i => (i : ℝ)) excess hzero hend
    simp only [hdiff, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one] at hs
    rw [hs, sum_shift_eq_Ico s excess hzero hend, backSpan_eq_sum_landau hC π, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k hk => (hcut k (Finset.mem_Ico.mp hk).2.le).symm
  have hscore : (∑ i ∈ Finset.range s, ((indexedOutdeg C π i).choose 2 : ℝ)) =
      ∑ v : Fin s, ((outdeg C v).choose 2 : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((indexedOutdeg C π i).choose 2 : ℝ))]
    simpa [indexedOutdeg, Fin.isLt] using
      (Equiv.sum_comp π (fun v => ((outdeg C v).choose 2 : ℝ)))
  have hchoose : (∑ i ∈ Finset.range s, (i.choose 2 : ℝ)) = (s.choose 3 : ℝ) := by
    exact_mod_cast sum_choose_two s
  have htriangle : ((directedTriangles C).card : ℝ) +
      (∑ v : Fin s, ((outdeg C v).choose 2 : ℝ)) = (s.choose 3 : ℝ) := by
    exact_mod_cast triangle_count_add_score hC
  have hdiffchoose : ((directedTriangles C).card : ℝ) =
      ∑ i ∈ Finset.range s, ((i.choose 2 : ℝ) - ((indexedOutdeg C π i).choose 2 : ℝ)) := by
    rw [Finset.sum_sub_distrib, hscore, hchoose]
    linarith
  calc
    _ = ∑ i ∈ Finset.range s, -degree i * (excess (i + 1) - excess i) := by
      rw [hdiffchoose, hspan, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc
        _ = ∑ i ∈ Finset.range s,
            (-degree i * (excess (i + 1) - excess i) + (degree i - (i : ℝ))) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hdiff, Nat.cast_choose_two, Nat.cast_choose_two]
          change 2 * ((i : ℝ) * (i - 1) / 2 - degree i * (degree i - 1) / 2) -
            (-(i : ℝ) * (degree i - i)) = -degree i * (degree i - i) + (degree i - i)
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib]
          change _ + excess s = _
          rw [hend, add_zero]
    _ = ∑ i ∈ Finset.range s, excess (i + 1) * (degree (i + 1) - degree i) :=
      score_span_summation_by_parts s degree excess hzero hend
    _ = _ := by
      let term (k : ℕ) := excess k * (degree k - degree (k - 1))
      have ht := sum_shift_eq_Ico s term (by simp [term, hzero]) (by simp [term, hend])
      calc
        _ = ∑ i ∈ Finset.range s, term (i + 1) := by simp [term]
        _ = ∑ k ∈ Finset.Ico 1 s, term k := ht
        _ = _ := Finset.sum_congr rfl fun k hk => by
          rw [← hcut k (Finset.mem_Ico.mp hk).2.le]

theorem landau_span_le_two_triangles {s : ℕ} {C : Fin s → Fin s → Prop}
    (hC : IsTournament C) (π : Equiv.Perm (Fin s))
    (hπ : Monotone (fun i => outdeg C (π i))) : backSpan C π ≤ 2 * (directedTriangles C).card := by
  have h : 0 ≤ 2 * ((directedTriangles C).card : ℝ) - (backSpan C π : ℝ) := by
    rw [landau_span_identity hC π]
    apply Finset.sum_nonneg
    intro k hk
    obtain ⟨hpositive, hlt⟩ := Finset.mem_Ico.mp hk
    have hprev : k - 1 < s := by omega
    have hmon := hπ (show (⟨k - 1, hprev⟩ : Fin s) ≤ ⟨k, hlt⟩ from Nat.sub_le _ _)
    apply mul_nonneg (Nat.cast_nonneg _)
    apply sub_nonneg.mpr
    simpa [indexedOutdeg, hprev, hlt] using (show
      (outdeg C (π ⟨k - 1, hprev⟩) : ℝ) ≤ (outdeg C (π ⟨k, hlt⟩) : ℝ) from by exact_mod_cast hmon)
  exact_mod_cast sub_nonneg.mp h

noncomputable def criticalEpisodes (t : ℝ) (n : ℕ) : ℕ :=
  ⌊2 * (n : ℝ) ^ 3 * (Real.log n + t)⌋₊

theorem span_generating_product (s : ℕ) (x : ℝ) :
    (∑ B ∈ (Finset.univ : Finset (UpperPair s)).powerset, x ^ spanSum B) =
      ∏ p : UpperPair s, (1 + x ^ (p.val.2.val - p.val.1.val)) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_congr rfl fun B _ => by rw [spanSum, Finset.prod_pow_eq_pow_sum]

private theorem half_sum_le_one (s : ℕ) :
    (∑ j ∈ Finset.range s, (1 / 2 : ℝ) ^ (j + 1)) ≤ 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ']
    calc
      _ = (1 / 2 : ℝ) * (∑ j ∈ Finset.range s, (1 / 2 : ℝ) ^ (j + 1)) + 1 / 2 := by
        rw [Finset.mul_sum, zero_add, pow_one]
        congr 1
        exact Finset.sum_congr rfl fun j _ => pow_succ' _ (j + 1)
      _ ≤ 1 := by linarith

theorem span_generating_half_bound (s : ℕ) :
    (∏ p : UpperPair s, (1 + (1 / 2 : ℝ) ^ (p.val.2.val - p.val.1.val))) ≤
      Real.exp s := by
  classical
  let pack (p : UpperPair s) : Fin s × Fin s :=
    (p.val.1, ⟨p.val.2.val - p.val.1.val - 1, by have := p.val.2.isLt; omega⟩)
  have hinj : Function.Injective pack := by
    intro p q heq
    have hfst := congrArg (fun v : Fin s × Fin s => v.1.val) heq
    have hsnd := congrArg (fun v : Fin s × Fin s => v.2.val) heq
    dsimp [pack] at hfst hsnd
    have hp := p.property
    have hq := q.property
    exact Subtype.ext (Prod.ext (Fin.ext hfst) (Fin.ext (by omega)))
  calc
    _ ≤ ∏ p : UpperPair s, Real.exp ((1 / 2 : ℝ) ^ (p.val.2.val - p.val.1.val)) :=
      Finset.prod_le_prod (fun _ _ => by positivity) fun p _ => by
        simpa only [add_comm] using Real.add_one_le_exp ((1 / 2 : ℝ) ^ (p.val.2.val - p.val.1.val))
    _ = Real.exp (∑ p : UpperPair s, (1 / 2 : ℝ) ^ (p.val.2.val - p.val.1.val)) :=
      (Real.exp_sum _ _).symm
    _ ≤ Real.exp s := by
      apply Real.exp_le_exp.mpr
      calc
        _ = ∑ v ∈ Finset.univ.image pack, (1 / 2 : ℝ) ^ (v.2.val + 1) := by
          rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
          apply Finset.sum_congr rfl
          intro p _
          have hp := p.property
          dsimp [pack]
          exact congrArg (fun a : ℕ => (1 / 2 : ℝ) ^ a) (by omega)
        _ ≤ ∑ v : Fin s × Fin s, (1 / 2 : ℝ) ^ (v.2.val + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
        _ = (s : ℝ) * ∑ j ∈ Finset.range s, (1 / 2 : ℝ) ^ (j + 1) := by
          rw [Fintype.sum_prod_type]
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ (j + 1)) s
        _ ≤ s := by simpa using mul_le_mul_of_nonneg_left (half_sum_le_one s) (Nat.cast_nonneg s)

theorem span_tail_chernoff_bound (s : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : 2 * q ≤ 1) :
    (∑ B ∈ (Finset.univ : Finset (UpperPair s)).powerset.filter (fun B => s - 1 ≤ spanSum B),
      q ^ spanSum B) ≤ (2 * q) ^ (s - 1) * Real.exp s := by
  classical
  let sets := (Finset.univ : Finset (UpperPair s)).powerset
  let tail := sets.filter (fun B => s - 1 ≤ spanSum B)
  have hc : 0 ≤ 2 * q := by positivity
  calc
    _ ≤ ∑ B ∈ tail, (2 * q) ^ (s - 1) * (1 / 2 : ℝ) ^ spanSum B := by
      apply Finset.sum_le_sum
      intro B hB
      have h := (Finset.mem_filter.mp hB).2
      calc
        _ = (2 * q) ^ spanSum B * (1 / 2 : ℝ) ^ spanSum B := by
          rw [← mul_pow, show 2 * q * (1 / 2) = q by ring]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc hq' h) (by positivity)
    _ ≤ ∑ B ∈ sets, (2 * q) ^ (s - 1) * (1 / 2 : ℝ) ^ spanSum B :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum, show sets = (Finset.univ : Finset (UpperPair s)).powerset from rfl,
        span_generating_product]
      exact mul_le_mul_of_nonneg_left (span_generating_half_bound s) (by positivity)

theorem hardTrimer_coefficient_poisson_limit (m : ℕ) {z : ℕ → ℝ} {μ : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * z n) atTop (nhds μ)) :
    Tendsto (fun n => ((n - 2 * m).choose m : ℝ) * z n ^ m) atTop
      (nhds (μ ^ m / (m.factorial : ℝ))) := by
  have hz : Tendsto z atTop (nhds 0) := by
    have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hprod := h.mul hinv
    rw [mul_zero] at hprod
    apply hprod.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have hfactor (i : ℕ) : Tendsto (fun n => ((n - (2 * m + i) : ℕ) : ℝ) * z n)
      atTop (nhds μ) := by
    have hc : Tendsto (fun _ : ℕ => ((2 * m + i : ℕ) : ℝ)) atTop
        (nhds ((2 * m + i : ℕ) : ℝ)) := tendsto_const_nhds
    have hl := h.sub (hc.mul hz)
    rw [mul_zero, sub_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (2 * m + i)] with n hn
    rw [Nat.cast_sub hn]
    ring
  have hprod := (tendsto_finset_prod (Finset.range m) (fun i _ => hfactor i)).div_const
    (m.factorial : ℝ)
  simp only [Finset.prod_const, Finset.card_range] at hprod
  apply hprod.congr'
  apply Eventually.of_forall
  intro n
  have hm : ((n - 2 * m).choose m : ℝ) =
      ((n - 2 * m).descFactorial m : ℝ) / (m.factorial : ℝ) := by
    apply (eq_div_iff (by positivity)).mpr
    rw [mul_comm, ← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose]
  dsimp only
  rw [hm, Nat.descFactorial_eq_prod_range, Nat.cast_prod, div_mul_eq_mul_div,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  congr 1
  apply congrArg (fun a : ℝ => a * z n ^ m)
  exact Finset.prod_congr rfl fun i _ => by rw [Nat.sub_sub]

theorem hardTrimerZ_poisson_limit {z : ℕ → ℝ} {μ : ℝ} (hz : ∀ n, 0 ≤ z n)
    (h : Tendsto (fun n : ℕ => (n : ℝ) * z n) atTop (nhds μ)) :
    Tendsto (fun n => hardTrimerZ (z n) n) atTop (nhds (Real.exp μ)) := by
  let term (n m : ℕ) : ℝ := ((n - 2 * m).choose m : ℝ) * z n ^ m
  have hb : ∀ᶠ n : ℕ in atTop, (n : ℝ) * z n < μ + 1 :=
    h.eventually (gt_mem_nhds (by linarith))
  have hbound : ∀ᶠ n in atTop, ∀ m, ‖term n m‖ ≤ (μ + 1) ^ m / (m.factorial : ℝ) := by
    filter_upwards [hb] with n hn m
    have hpos := mul_nonneg (Nat.cast_nonneg n) (hz n)
    calc
      _ = term n m := Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hz n) _))
      _ ≤ ((n - 2 * m : ℕ) : ℝ) ^ m / (m.factorial : ℝ) * z n ^ m := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (hz n) _)
        simpa only [Nat.cast_pow] using (Nat.choose_le_pow_div (α := ℝ) m (n - 2 * m))
      _ = (((n - 2 * m : ℕ) : ℝ) * z n) ^ m / (m.factorial : ℝ) := by
        rw [mul_pow, div_mul_eq_mul_div]
      _ ≤ _ := by
        gcongr
        · exact mul_nonneg (Nat.cast_nonneg _) (hz n)
        · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n (2 * m)) (hz n)).trans hn.le
  have hlimit := tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (μ + 1))
    (fun m => hardTrimer_coefficient_poisson_limit m h) hbound
  rw [← show Real.exp μ = ∑' m : ℕ, μ ^ m / (m.factorial : ℝ) by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]] at hlimit
  apply hlimit.congr
  intro n
  rw [hardTrimerZ, tsum_eq_sum (s := Finset.range (n / 3 + 1))]
  intro m hm
  change ((n - 2 * m).choose m : ℝ) * z n ^ m = 0
  rw [Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range, not_lt] at hm; omega),
    Nat.cast_zero, zero_mul]

noncomputable def criticalTrimerFugacity (t : ℝ) (n : ℕ) : ℝ :=
  (1 - 1 / (2 * (n : ℝ) ^ 3)) ^ criticalEpisodes t n / 3

theorem critical_fugacity_limit (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * criticalTrimerFugacity t n) atTop
      (nhds (Real.exp (-t) / 3)) := by
  let p (n : ℕ) : ℝ := 1 / (2 * (n : ℝ) ^ 3)
  let episode (n : ℕ) : ℝ := criticalEpisodes t n
  let error (n : ℕ) : ℝ := Real.log n + episode n * Real.log (1 - p n)
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hinv := tendsto_inv_atTop_zero.comp hcast
  have hp : Tendsto p atTop (nhds 0) := by
    have h := (hinv.pow 3).const_mul (1 / 2)
    simp only [zero_pow (by decide : 3 ≠ 0), mul_zero] at h
    apply h.congr
    intro n
    change (1 / 2 : ℝ) * ((n : ℝ)⁻¹) ^ 3 = 1 / (2 * (n : ℝ) ^ 3)
    simp only [inv_pow, one_div, mul_inv]
  have hnp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (nhds 0) := by
    have h := (hinv.pow 2).const_mul (1 / 2)
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    change (1 / 2 : ℝ) * ((n : ℝ)⁻¹) ^ 2 = (n : ℝ) * p n
    dsimp [p]
    field_simp
    ring
  have hbound : Tendsto (fun n : ℕ => p n + 2 * ((n : ℝ) * p n + |t| * p n)) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using hp.add ((hnp.add (hp.const_mul |t|)).const_mul 2)
  have hA : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log (n : ℝ) + t :=
    (tendsto_atTop_add_const_right _ t (Real.tendsto_log_atTop.comp hcast)).eventually_ge_atTop 0
  have herr : Tendsto error atTop (nhds (-t)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hbound
    filter_upwards [hA, eventually_ge_atTop 1] with n hA hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    let D : ℝ := 2 * (n : ℝ) ^ 3
    let A : ℝ := Real.log n + t
    have hD : 0 < D := by dsimp [D]; positivity
    have hD2 : 2 ≤ D := by dsimp [D]; nlinarith [one_le_pow₀ hnR (n := 3)]
    have hpn : p n = 1 / D := rfl
    have hp0 : 0 ≤ p n := by rw [hpn]; positivity
    have hp2 : p n ≤ 1 / 2 := by rw [hpn]; exact one_div_le_one_div_of_le (by norm_num) hD2
    have hle : episode n ≤ D * A := Nat.floor_le (mul_nonneg hD.le hA)
    have hlt : D * A < episode n + 1 := Nat.lt_floor_add_one _
    have hN0 : 0 ≤ episode n := Nat.cast_nonneg _
    have hNp : episode n * p n ≤ A := by
      rw [hpn, mul_one_div, div_le_iff₀ hD, mul_comm A D]
      exact hle
    have hdelta : |A - episode n * p n| ≤ p n := by
      rw [abs_of_nonneg (sub_nonneg.mpr hNp), hpn, le_div_iff₀ hD, sub_mul,
        mul_assoc, one_div_mul_cancel hD.ne', mul_one]
      linarith
    have hlog : |p n + Real.log (1 - p n)| ≤ 2 * (p n)^2 := by
      have hh := Real.abs_log_sub_add_sum_range_le (x := p n)
        (by rw [abs_of_nonneg hp0]; linarith) 1
      simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_one, Nat.cast_zero,
        div_one, abs_of_nonneg hp0] at hh
      change _ ≤ (p n)^2 / (1 - p n) at hh
      apply hh.trans
      rw [div_le_iff₀ (by linarith : 0 < 1 - p n)]
      nlinarith [mul_nonneg (sq_nonneg (p n)) (show 0 ≤ 1 - 2 * p n by linarith)]
    have hAn : A ≤ (n : ℝ) + |t| := by
      dsimp [A]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by linarith), le_abs_self t]
    rw [Real.norm_eq_abs]
    change |Real.log n + episode n * Real.log (1 - p n) - -t| ≤ _
    rw [show Real.log n + episode n * Real.log (1 - p n) - -t =
      (A - episode n * p n) + episode n * (p n + Real.log (1 - p n)) by dsimp [A]; ring]
    refine (abs_add_le _ _).trans ((add_le_add hdelta
      (show |episode n * (p n + Real.log (1 - p n))| ≤ 2 * (((n : ℝ) + |t|) * p n) from ?_)).trans_eq (by ring))
    rw [abs_mul, abs_of_nonneg hN0]
    calc
      _ ≤ episode n * (2 * (p n)^2) := mul_le_mul_of_nonneg_left hlog hN0
      _ = 2 * ((episode n * p n) * p n) := by ring
      _ ≤ 2 * (((n : ℝ) + |t|) * p n) := by
        gcongr
        exact hNp.trans hAn
  apply ((Real.continuous_exp.continuousAt.tendsto.comp herr).div_const 3).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp2 : p n ≤ 1 / 2 := by
    dsimp [p]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [one_le_pow₀ hnR (n := 3)]
  change Real.exp (Real.log n + (criticalEpisodes t n : ℝ) * Real.log (1 - p n)) / 3 = _
  rw [Real.exp_add, Real.exp_log (show (0 : ℝ) < n by linarith),
    ← Real.log_pow, Real.exp_log (pow_pos (by linarith) _)]
  unfold criticalTrimerFugacity p
  ring

end TongWorld.TemporalSelection
