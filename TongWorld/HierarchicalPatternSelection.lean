import TongWorld.DAGUniqueFixedPoint
import TongWorld.SCCCondensation
import TongWorld.NoisyOrderSelection
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Fin

namespace TongWorld.TemporalSelection
open scoped BigOperators
open Filter TongWorld.InterventionRepair

variable {V : Type*} [Fintype V] [DecidableEq V]

def IsFeedbackVertexSet (E : V → V → Prop) (S : Finset V) : Prop :=
  DAG (fun u v => E u v ∧ v ∉ S)

theorem fvs_bounds_min_repair {E : V → V → Prop} {S : Finset V}
    (hS : IsFeedbackVertexSet E S) (parent : V → Option V) (bias : V → Bool)
    (hs : ∀ u v, parent v = some u → E u v) :
    minimumRepair parent bias ≤ S.card := by
  let residual (v : V) := if v ∈ S then none else parent v
  have hw : WellFounded (ParentEdge residual) := by
    apply Subrelation.wf _ (dag_wellFounded hS)
    intro u v h
    by_cases hv : v ∈ S
    · simp [ParentEdge, residual, hv] at h
    · exact ⟨hs u v (by simpa [ParentEdge, residual, hv] using h), hv⟩
  obtain ⟨_, x, hx⟩ := wellFounded_repairable residual bias hw
  apply minimumRepair_le
  refine ⟨x, x, fun v => ?_⟩
  by_cases hv : v ∈ S
  · simp [Satisfies, hv]
  · simpa [Satisfies, hv, residual] using hx v

variable [Nonempty V]

private theorem perfect_consistency_of_repair_bound (E : V → V → Prop)
    (b0 : ℕ) (q : Fin (Fintype.card V + 1) → ℝ)
    (hfloor : ∀ b, b.val < b0 → q b = 0) (hsum : ∑ b, q b = 1)
    (ht : ∀ x : Trial V, trialRepair E x ≤ b0) : operationalSuccess E q = 1 := by
  classical
  have hbudget (x : Trial V) : budgetSuccess (Fintype.card V) q (trialRepair E x) = 1 := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : trialRepair E x ≤ b.val
    · simp [hb]
    · simp [hb, hfloor b (by have := ht x; omega)]
  simp only [operationalSuccess, hbudget, mul_one, trialMass_sum]

theorem fvs_le_floor_perfect_consistency {E : V → V → Prop} {S : Finset V}
    (hS : IsFeedbackVertexSet E S) (b0 : ℕ) (hcard : S.card ≤ b0)
    (q : Fin (Fintype.card V + 1) → ℝ) (hfloor : ∀ b, b.val < b0 → q b = 0)
    (hsum : ∑ b, q b = 1) : operationalSuccess E q = 1 := by
  exact perfect_consistency_of_repair_bound E b0 q hfloor hsum
    (fun x => (fvs_bounds_min_repair hS _ _ (trialParent_supported E x)).trans hcard)

private theorem forall₂_imp_left {V : Type*} {r s : V → V → Prop} {l t : List V}
    (h : List.Forall₂ r l t) (hs : ∀ u ∈ l, ∀ v, r u v → s u v) :
    List.Forall₂ s l t := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (hs _ (by simp) _ h) (ih (fun u hu => hs u (by simp [hu])))

omit [Fintype V] [Nonempty V] in
private theorem pin_cycle_needs_clamp {edge : V → V → Prop} {a : V} {l : List V}
    (hn : (a :: l).Nodup) (hc : List.Chain (flip edge) a (l ++ [a])) :
    ∃ draw : Trial V, ∀ x : Trial V,
      (∀ v ∈ (a :: l).toFinset, x v = draw v) →
      ∀ S, Disjoint S (a :: l).toFinset →
        ¬ Repairable (trialParent edge x) (trialBias x) S := by
  classical
  have getPins : ∀ (v : V) (rest : List V),
      (v :: rest).Nodup → List.Chain (flip edge) v (rest ++ [a]) →
      ∃ parent : V → V, List.Chain (fun u w => parent u = w ∧ edge w u)
        v (rest ++ [a]) := by
    intro v rest
    induction rest generalizing v with
    | nil =>
      intro _ h
      exact ⟨fun _ => a, .cons ⟨rfl, (List.chain_cons.mp h).1⟩ .nil⟩
    | cons w rest ih =>
      intro hn' h
      obtain ⟨he, ht⟩ := List.chain_cons.mp h
      obtain ⟨p, hp⟩ := ih w (List.nodup_cons.mp hn').2 ht
      let p' := Function.update p v w
      refine ⟨p', .cons ⟨by simp [p'], he⟩ ?_⟩
      change List.Chain _ w (rest ++ [a])
      rw [List.chain_append_singleton_iff_forall₂] at hp ⊢
      exact forall₂_imp_left hp fun u hu z hz =>
        ⟨by
          have huv : u ≠ v := fun e => (List.nodup_cons.mp hn').1 (e ▸ hu)
          simpa [p', Function.update_of_ne huv] using hz.1, hz.2⟩
  obtain ⟨p, hp⟩ := getPins a l hn hc
  let draw : Trial V := fun v => (p v, decide (v = a))
  refine ⟨draw, ?_⟩
  rintro x hx S hd ⟨values, state, hs⟩
  have eqChain : List.Chain
      (fun u w => state u = Bool.xor (state w) (decide (u = a))) a (l ++ [a]) := by
    rw [List.chain_append_singleton_iff_forall₂] at hp ⊢
    apply forall₂_imp_left hp
    intro u hu w h
    have hdraw := hx u (by simpa using hu)
    have huS : u ∉ S := fun h => Finset.disjoint_left.mp hd h (by simpa using hu)
    simpa [Satisfies, huS, trialParent, trialBias, hdraw, draw, h.1, h.2] using hs u
  have carry : ∀ (v : V) (rest : List V), v ∉ (a :: ([] : List V)) →
      a ∉ rest → List.Chain
        (fun u w => state u = Bool.xor (state w) (decide (u = a))) v (rest ++ [a]) →
      state v = state a := by
    intro v rest
    induction rest generalizing v with
    | nil =>
      intro hv _ h
      simpa [show v ≠ a by simpa using hv] using (List.chain_cons.mp h).1
    | cons w rest ih =>
      intro hv hrest h
      obtain ⟨he, ht⟩ := List.chain_cons.mp h
      have hw : w ∉ [a] := by
        intro hw
        simp at hw
        exact hrest (by simp [hw])
      have hv' : v ≠ a := by simpa using hv
      simpa [hv', ih w hw (fun hm => hrest (by simp [hm])) ht] using he
  have impossible : ∀ b : Bool, b ≠ Bool.xor b true := by decide
  cases l with
  | nil =>
    exact impossible (state a) (by simpa using (List.chain_cons.mp eqChain).1)
  | cons w rest =>
    have hnot := (List.nodup_cons.mp hn).1
    obtain ⟨he, ht⟩ := List.chain_cons.mp eqChain
    have hw : w ∉ [a] := by
      intro hw
      simp at hw
      exact hnot (by simp [hw])
    have hwa := carry w rest hw (fun hm => hnot (by simp [hm])) ht
    exact impossible (state a) (by simpa only [decide_true, hwa] using he)

/-- A family of mutually disjoint cycle witnesses in the world graph. -/
structure CyclePacking (E : V → V → Prop) (m : ℕ) where
  head : Fin m → V
  tail : Fin m → List V
  cycle : ∀ i, SimpleDirectedCycle E (head i) (tail i)
  disjoint : ∀ i j, i ≠ j →
    Disjoint (head i :: tail i).toFinset (head j :: tail j).toFinset

private def CyclePacking.vertices {E : V → V → Prop} {m : ℕ}
    (C : CyclePacking E m) (i : Fin m) : Finset V :=
  (C.head i :: C.tail i).toFinset

omit [Nonempty V] in
theorem disjoint_cycles_exceeding_floor_repair {E : V → V → Prop} {m : ℕ}
    (C : CyclePacking E m) :
    ∃ draw : Trial V, ∀ x : Trial V,
      (∀ v ∈ Finset.univ.biUnion C.vertices, x v = draw v) → m ≤ trialRepair E x := by
  classical
  choose pins hp using fun i => pin_cycle_needs_clamp (C.cycle i).1 (C.cycle i).2.2
  let draw : Trial V := fun v =>
    if h : ∃ i, v ∈ C.vertices i then pins (Classical.choose h) v else (v, false)
  refine ⟨draw, fun x hx => ?_⟩
  obtain ⟨S, hcard, hS⟩ := minimumRepair_attained (trialParent E x) (trialBias x)
  have hit (i : Fin m) : ∃ v, v ∈ S ∧ v ∈ C.vertices i := by
    by_contra hn
    apply hp i x _ S (Finset.disjoint_left.mpr fun v hv hw => hn ⟨v, hv, hw⟩) hS
    intro v hv
    have he : ∃ j, v ∈ C.vertices j := ⟨i, hv⟩
    rw [hx v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)]
    have eq : Classical.choose he = i := by
      by_contra hn'
      exact Finset.disjoint_left.mp (C.disjoint _ _ hn') (Classical.choose_spec he) hv
    simp [draw, he, eq]
  choose v hv using hit
  let f (i : Fin m) : {v // v ∈ S} := ⟨v i, (hv i).1⟩
  have hf : Function.Injective f := by
    intro i j he
    by_contra hn
    have eq : v i = v j := congrArg Subtype.val he
    exact Finset.disjoint_left.mp (C.disjoint _ _ hn) (hv i).2 (eq.symm ▸ (hv j).2)
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fin, Fintype.card_coe, hcard, trialRepair] using h

theorem disjoint_cycles_exceeding_floor_fail {E : V → V → Prop}
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1)
    (b0 : Fin (Fintype.card V + 1)) (C : CyclePacking E (b0.val + 1)) :
    operationalSuccess E q ≤
      1 - q b0 * ∏ i, (1 / (2 * (Fintype.card V : ℝ))) ^ ((C.tail i).length + 1) := by
  classical
  obtain ⟨draw, hdraw⟩ := disjoint_cycles_exceeding_floor_repair C
  let S := Finset.univ.biUnion C.vertices
  have hbudget (r : ℕ) (hr : b0.val + 1 ≤ r) : budgetSuccess (Fintype.card V) q r ≤ 1 - q b0 := by
    apply (le_sub_iff_add_le).mpr
    have hb0 : (∑ b : Fin (Fintype.card V + 1), if b = b0 then q b0 else 0) = q b0 := by simp
    rw [← hb0, ← hsum]
    rw [budgetSuccess, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    by_cases hb : b = b0
    · subst b
      simp [show ¬ r ≤ b0.val by omega]
    · simp only [if_neg hb, add_zero]
      split_ifs <;> simp_all
  have h := weighted_bad_event_bound trialMass
    (fun x : Trial V => budgetSuccess (Fintype.card V) q (trialRepair E x))
    (fun x => ∀ v ∈ S, x v = draw v) trialMass_nonneg trialMass_sum (1 - q b0)
    (fun x => budgetSuccess_le_one _ q hq hsum _)
    (fun x hx => hbudget _ (hdraw x hx))
  have hm := productMass_cylinder
    (fun (_ : V) (_ : LocalTrial V) => localTrialMass (V := V))
    (fun _ => localTrialMass_sum) S draw
  change (∑ x : Trial V, if (∀ v ∈ S, x v = draw v) then trialMass x else 0) = _ at hm
  have hlocal : localTrialMass (V := V) = 1 / (2 * (Fintype.card V : ℝ)) := by
    simp [localTrialMass, LocalTrial, Nat.cast_mul, mul_comm]
  rw [hm, sub_sub_cancel, hlocal] at h
  dsimp only [S] at h
  rw [Finset.prod_biUnion (t := C.vertices) (fun i _ j _ hij => C.disjoint i j hij)] at h
  have hcard (i : Fin (b0.val + 1)) : (C.vertices i).card = (C.tail i).length + 1 :=
    List.toFinset_card_of_nodup (C.cycle i).1
  simpa only [Finset.prod_const, hcard, operationalSuccess] using h

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private theorem cycle_vertices_scc {E : V → V → Prop} {a : V} {l : List V}
    (h : List.Chain (flip E) a (l ++ [a])) :
    ∀ v ∈ a :: l, SameSCC E a v := by
  have aux : ∀ b (t : List V), List.Chain (flip E) b (t ++ [a]) →
      Reaches E b a → ∀ v ∈ b :: t, SameSCC E a v := by
    intro b t
    induction t generalizing b with
    | nil =>
      intro h ha v hv
      have e : v = b := by simpa using hv
      subst v
      exact ⟨.single (List.chain_cons.mp h).1, ha⟩
    | cons c t ih =>
      intro h ha v hv
      obtain ⟨hc, ht⟩ := List.chain_cons.mp h
      have hd := ih c ht ((Relation.ReflTransGen.single (r := E) hc).trans ha)
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨(hd c List.mem_cons_self).1.tail hc, ha⟩
      · exact hd v hv
  exact aux a l h .refl

omit [Fintype V] [Nonempty V] in
private theorem functional_cycle_disjoint {E : V → V → Prop}
    (hu : ∀ u v w, E u w → E v w → u = v)
    {a b : V} {l t : List V}
    (ha : SimpleDirectedCycle E a l) (hb : SimpleDirectedCycle E b t)
    (hne : (a :: l).toFinset ≠ (b :: t).toFinset) :
    Disjoint (a :: l).toFinset (b :: t).toFinset := by
  classical
  obtain ⟨A, hA⟩ := simple_cycle_feedback_block ha
  obtain ⟨B, hB⟩ := simple_cycle_feedback_block hb
  have closed (C : FeedbackBlock E) {u v : V} (path : Reaches E u v) :
      v ∈ C.carrier → u ∈ C.carrier := by
    induction path with
    | refl => exact id
    | tail _ he ih =>
      intro hv
      obtain ⟨w, hw, hwv⟩ := C.predecessor _ hv
      exact ih (hu _ _ _ hwv he ▸ hw)
  apply Finset.disjoint_left.mpr
  intro z hza hzb
  have az := cycle_vertices_scc ha.2.2 z (List.mem_toFinset.mp hza)
  have bz := cycle_vertices_scc hb.2.2 z (List.mem_toFinset.mp hzb)
  have hza' : z ∈ A.carrier := by rw [hA]; exact List.mem_toFinset.mp hza
  have hzb' : z ∈ B.carrier := by rw [hB]; exact List.mem_toFinset.mp hzb
  apply hne
  ext v
  constructor
  · intro hv
    have vv := cycle_vertices_scc ha.2.2 v (List.mem_toFinset.mp hv)
    have h := closed B (vv.2.trans az.1) hzb'
    rw [hB] at h
    exact List.mem_toFinset.mpr h
  · intro hv
    have vv := cycle_vertices_scc hb.2.2 v (List.mem_toFinset.mp hv)
    have h := closed A (vv.2.trans bz.1) hza'
    rw [hA] at h
    exact List.mem_toFinset.mpr h

/-- In a single-parent task one clamp per active cycle is sufficient. Those
cycles themselves form a packing in the world graph. -/
theorem trial_repair_bounded_by_cycle_packing {E : V → V → Prop}
    (hirr : Irreflexive E) (b : ℕ) (hn : ¬ Nonempty (CyclePacking E (b + 1)))
    (x : Trial V) : trialRepair E x ≤ b := by
  classical
  let R := ParentEdge (trialParent E x)
  have hirrR : Irreflexive R := fun v h => hirr v (trialParent_supported E x v v h)
  let C := Finset.univ.filter (fun S : Finset V =>
    ∃ a l, SimpleDirectedCycle R a l ∧ (a :: l).toFinset = S)
  have hC (s : {s // s ∈ C}) := (Finset.mem_filter.mp s.2).2
  choose head tail hc he using hC
  have hd (i j : {s // s ∈ C}) (hij : i ≠ j) : Disjoint i.val j.val := by
    rw [← he i, ← he j]
    apply functional_cycle_disjoint (fun u v w h k => Option.some.inj (h.symm.trans k))
      (hc i) (hc j)
    rw [he i, he j]
    exact fun e => hij (Subtype.ext e)
  have hcard : C.card ≤ b := by
    by_contra! h
    let e := Fintype.equivFin {s // s ∈ C}
    have h' : b + 1 ≤ Fintype.card {s // s ∈ C} := by simpa using h
    let pick (i : Fin (b + 1)) := e.symm (Fin.castLE h' i)
    have hpick : Function.Injective pick := fun i j hij =>
      Fin.ext (congrArg (fun z : Fin (Fintype.card {s // s ∈ C}) => z.val) (e.symm.injective hij))
    have hmono (s : {s // s ∈ C}) : SimpleDirectedCycle E (head s) (tail s) := by
      refine ⟨(hc s).1, (hc s).2.1, ?_⟩
      rw [List.chain_append_singleton_iff_forall₂]
      exact (List.chain_append_singleton_iff_forall₂.mp (hc s).2.2).imp
        (fun _ _ h => trialParent_supported E x _ _ h)
    exact hn ⟨⟨head ∘ pick, tail ∘ pick, fun i => hmono (pick i), fun i j hij => by
      simp only [Function.comp_apply, he]
      exact hd _ _ (fun h => hij (hpick h))⟩⟩
  let clamps := Finset.univ.image head
  have hclamps : clamps.card ≤ b :=
    (Finset.card_image_le.trans (by simpa using hcard))
  have hS : IsFeedbackVertexSet R clamps := by
    apply Classical.byContradiction
    intro hn'
    obtain ⟨a, l, h⟩ := simpleDirectedCycle_of_not_dag
      (fun u v => R u v ∧ v ∉ clamps) (fun v h => hirrR v h.1) hn'
    have hc' : SimpleDirectedCycle R a l := ⟨h.1, h.2.1,
      List.chain_append_singleton_iff_forall₂.mpr
        ((List.chain_append_singleton_iff_forall₂.mp h.2.2).imp (fun _ _ h => h.1))⟩
    let s : {s // s ∈ C} := ⟨(a :: l).toFinset, by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, l, hc', rfl⟩⟩
    have hh : head s ∈ clamps := Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
    have hmem : head s ∈ a :: l := by
      apply List.mem_toFinset.mp
      change head s ∈ s.val
      rw [← he s]
      exact List.mem_toFinset.mpr List.mem_cons_self
    have aux : ∀ v t, List.Chain (fun v u => R u v ∧ v ∉ clamps) v (t ++ [a]) →
        ∀ w ∈ v :: t, w ∉ clamps := by
      intro v t
      induction t generalizing v with
      | nil =>
        intro hc w hw
        have e : w = v := by simpa using hw
        subst w
        exact (List.chain_cons.mp hc).1.2
      | cons z t ih =>
        intro hc w hw
        obtain ⟨he, ht⟩ := List.chain_cons.mp hc
        rcases List.mem_cons.mp hw with rfl | hw
        · exact he.2
        · exact ih z ht w hw
    exact aux a l h.2.2 _ hmem hh
  exact (fvs_bounds_min_repair hS _ _ (fun _ _ h => h)).trans hclamps

noncomputable def hierarchicalSuccess (E : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ) (lam : ℝ) : ℝ := by
  classical
  exact operationalSuccess E q * (if HasBistableMemory E then 1 else 1 - lam)

theorem hierarchicalSuccess_bounds (E : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    0 ≤ hierarchicalSuccess E q lam ∧ hierarchicalSuccess E q lam ≤ operationalSuccess E q := by
  classical
  have ho := operationalSuccess_nonneg E q hq
  unfold hierarchicalSuccess
  split_ifs <;> constructor <;> first | positivity | simp | nlinarith

theorem hierarchical_dag_score {E : V → V → Prop} (h : DAG E)
    (q : Fin (Fintype.card V + 1) → ℝ) (hsum : ∑ b, q b = 1) (lam : ℝ) :
    hierarchicalSuccess E q lam = 1 - lam := by
  classical
  simp [hierarchicalSuccess, dag_no_bistable_memory h, operationalSuccess_dag E h q hsum]

theorem hierarchical_repairable_score {E : V → V → Prop} {S : Finset V}
    (hm : HasBistableMemory E) (hS : IsFeedbackVertexSet E S)
    (b0 : ℕ) (hcard : S.card ≤ b0) (q : Fin (Fintype.card V + 1) → ℝ)
    (hfloor : ∀ b, b.val < b0 → q b = 0) (hsum : ∑ b, q b = 1) (lam : ℝ) :
    hierarchicalSuccess E q lam = 1 := by
  classical
  simp [hierarchicalSuccess, hm, fvs_le_floor_perfect_consistency hS b0 hcard q hfloor hsum]

theorem hierarchical_full_budget (E : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ)
    (hfloor : ∀ b, b.val < Fintype.card V → q b = 0)
    (hsum : ∑ b, q b = 1) (lam : ℝ) :
    hierarchicalSuccess E q lam = (by classical exact if HasBistableMemory E then 1 else 1 - lam) := by
  classical
  have hS : IsFeedbackVertexSet E Finset.univ := by
    intro v hv
    cases hv with
    | single he => exact he.2 (Finset.mem_univ _)
    | tail _ he => exact he.2 (Finset.mem_univ _)
  have hs := fvs_le_floor_perfect_consistency hS _ (by simp) q hfloor hsum
  simp [hierarchicalSuccess, hs]

omit [Nonempty V] in
theorem hierarchical_zero_memory (E : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ) :
    hierarchicalSuccess E q 0 = operationalSuccess E q := by
  classical
  simp [hierarchicalSuccess]

theorem hierarchical_phase_one {W : Type*} [Fintype W]
    (edge : W → V → V → Prop) (hirr : ∀ w, Irreflexive (edge w))
    [DecidablePred (fun w => DAG (edge w))]
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (hq0 : 0 < q 0)
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (hG : 0 < priorMass μ (fun w => DAG (edge w))) :
    Tendsto (fun N : ℕ => worldPosterior μ (fun w => hierarchicalSuccess (edge w) q 0)
      (fun w => DAG (edge w)) N) atTop (nhds 1) := by
  simpa only [hierarchical_zero_memory] using
    dag_selection_tendsto_one edge hirr q hq hsum hq0 μ hμ hG

theorem hierarchical_excess_score {E : V → V → Prop}
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1)
    (b0 : Fin (Fintype.card V + 1)) (C : CyclePacking E (b0.val + 1))
    {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    hierarchicalSuccess E q lam ≤
      1 - q b0 * ∏ i, (1 / (2 * (Fintype.card V : ℝ))) ^ ((C.tail i).length + 1) :=
  (hierarchicalSuccess_bounds E q hq hlam hlam₁).2.trans
    (disjoint_cycles_exceeding_floor_fail q hq hsum b0 C)

private theorem hierarchical_phase_two_of_certificates {W : Type*} [Fintype W]
    (edge : W → V → V → Prop) (good : W → Prop) [DecidablePred good]
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (b0 : Fin (Fintype.card V + 1))
    (hfloor : ∀ b, b.val < b0.val → q b = 0)
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w) (hG : 0 < priorMass μ good)
    {lam δ : ℝ} (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hδ : 0 < δ)
    (hgood : ∀ w, good w → HasBistableMemory (edge w) ∧
      ∀ x : Trial V, trialRepair (edge w) x ≤ b0.val)
    (hbad : ∀ w, ¬ good w → DAG (edge w) ∨
      ∃ C : CyclePacking (edge w) (b0.val + 1),
        δ ≤ q b0 * ∏ i, (1 / (2 * (Fintype.card V : ℝ))) ^ ((C.tail i).length + 1)) :
    let p := fun w => hierarchicalSuccess (edge w) q lam
    let gap := min lam δ
    (∀ N, 1 - worldPosterior μ p good N ≤
      (priorMass μ (fun w => ¬ good w) / priorMass μ good) * (1 - gap) ^ N) ∧
    Tendsto (fun N => worldPosterior μ p good N) atTop (nhds 1) ∧
    (∀ η, 0 ≤ η → η < gap →
      Tendsto (fun N => noisyPosterior μ p good η N) atTop (nhds 1)) := by
  dsimp only
  let p := fun w => hierarchicalSuccess (edge w) q lam
  let gap := min lam δ
  have hg : 0 < gap := lt_min hlam hδ
  have hg₁ : gap ≤ 1 := (min_le_left _ _).trans hlam₁
  have hp (w : W) : 0 ≤ p w ∧ p w ≤ 1 := by
    obtain ⟨h0, h1⟩ := hierarchicalSuccess_bounds (edge w) q hq hlam.le hlam₁
    exact ⟨h0, h1.trans (operationalSuccess_le_one (edge w) q hq hsum)⟩
  have hpg (w : W) (hw : good w) : p w = 1 := by
    classical
    obtain ⟨hm, ht⟩ := hgood w hw
    simp [p, hierarchicalSuccess, hm, perfect_consistency_of_repair_bound _ _ q hfloor hsum ht]
  have hpb (w : W) (hw : ¬ good w) : p w ≤ 1 - gap := by
    rcases hbad w hw with hd | ⟨C, hC⟩
    · rw [show p w = _ from hierarchical_dag_score hd q hsum lam]
      exact sub_le_sub_left (min_le_left _ _) _
    · exact (hierarchical_excess_score q hq hsum b0 C hlam.le hlam₁).trans
        (sub_le_sub_left ((min_le_right _ _).trans hC) _)
  refine ⟨fun N => (worldPosterior_deficit μ p good hμ (fun w => (hp w).1)
      hG _ hpg hpb N).2, ?_, fun η hη hgap => ?_⟩
  · exact worldPosterior_tendsto_one μ p good hμ (fun w => (hp w).1) hG 1 _
      zero_lt_one (sub_nonneg.mpr hg₁) (sub_lt_self _ hg) (fun w hw => (hpg w hw).ge) hpb
  · exact noisyPosterior_tendsto_one μ p good hμ (fun w => (hp w).1)
      (fun w => (hp w).2) hG hpg hη hgap hpb

omit [DecidableEq V] [Nonempty V] in
theorem bistable_iff_cyclic {E : V → V → Prop} (hirr : Irreflexive E) :
    HasBistableMemory E ↔ ¬ DAG E := by
  constructor
  · exact fun hm hd => dag_no_bistable_memory hd hm
  · intro hd
    obtain ⟨a, l, hc⟩ := simpleDirectedCycle_of_not_dag E hirr hd
    exact cycle_has_bistable_memory hc

theorem cycle_packing_uniform_gap {E : V → V → Prop} {m : ℕ}
    (C : CyclePacking E m) :
    (1 / (2 * (Fintype.card V : ℝ))) ^ Fintype.card V ≤
      ∏ i, (1 / (2 * (Fintype.card V : ℝ))) ^ ((C.tail i).length + 1) := by
  classical
  rw [Finset.prod_pow_eq_pow_sum]
  have hcard (i : Fin m) : (C.tail i).length + 1 = (C.vertices i).card :=
    (List.toFinset_card_of_nodup (C.cycle i).1).symm
  simp only [hcard]
  rw [← Finset.card_biUnion (t := C.vertices) (fun i _ j _ hij => C.disjoint i j hij)]
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  apply pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  exact Finset.card_le_univ _

theorem operationalSuccess_perfect_iff {E : V → V → Prop} (hirr : Irreflexive E)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (b0 : Fin (Fintype.card V + 1)) (hq0 : 0 < q b0)
    (hfloor : ∀ b, b.val < b0.val → q b = 0) :
    operationalSuccess E q = 1 ↔ ¬ Nonempty (CyclePacking E (b0.val + 1)) := by
  constructor
  · rintro he ⟨C⟩
    have hb := disjoint_cycles_exceeding_floor_fail q hq hsum b0 C
    rw [he] at hb
    have hp : 0 < ∏ i, (1 / (2 * (Fintype.card V : ℝ))) ^ ((C.tail i).length + 1) :=
      Finset.prod_pos fun _ _ => by positivity
    linarith [mul_pos hq0 hp]
  · intro hn
    exact perfect_consistency_of_repair_bound E b0.val q hfloor hsum
      (trial_repair_bounded_by_cycle_packing hirr _ hn)

def HierarchicalWorld (E : V → V → Prop) (b0 : ℕ) : Prop :=
  ¬ DAG E ∧ ¬ Nonempty (CyclePacking E (b0 + 1))

theorem three_phase_selection {W : Type*} [Fintype W]
    (edge : W → V → V → Prop) (hirr : ∀ w, Irreflexive (edge w))
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (b0 : Fin (Fintype.card V + 1)) (hq0 : 0 < q b0)
    (hfloor : ∀ b, b.val < b0.val → q b = 0)
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w) {lam : ℝ} (hlam₁ : lam ≤ 1) :
    (by
      classical
      let dag := fun w => DAG (edge w)
      let good := fun w => HierarchicalWorld (edge w) b0.val
      let p := fun w => hierarchicalSuccess (edge w) q lam
      let gap := min lam (q b0 * (1 / (2 * (Fintype.card V : ℝ))) ^ Fintype.card V)
      exact
        (b0 = 0 → lam = 0 → 0 < priorMass μ dag →
          Tendsto (fun N => worldPosterior μ p dag N) atTop (nhds 1)) ∧
        (0 < lam → 0 < priorMass μ good →
          (∀ N, 1 - worldPosterior μ p good N ≤
            (priorMass μ (fun w => ¬ good w) / priorMass μ good) * (1 - gap) ^ N) ∧
          Tendsto (fun N => worldPosterior μ p good N) atTop (nhds 1) ∧
          (∀ η, 0 ≤ η → η < gap →
            Tendsto (fun N => noisyPosterior μ p good η N) atTop (nhds 1))) ∧
        (b0.val = Fintype.card V → ∀ w, p w = if dag w then 1 - lam else 1)) := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl rfl hG
    exact hierarchical_phase_one edge hirr q hq hsum hq0 μ hμ hG
  · intro hlam hG
    refine hierarchical_phase_two_of_certificates edge _ q hq hsum b0 hfloor μ hμ hG
      hlam hlam₁ (mul_pos hq0 (by positivity)) ?_ ?_
    · intro w hw
      exact ⟨(bistable_iff_cyclic (hirr w)).mpr hw.1,
        trial_repair_bounded_by_cycle_packing (hirr w) _ hw.2⟩
    · intro w hw
      by_cases hd : DAG (edge w)
      · exact Or.inl hd
      · have hp : Nonempty (CyclePacking (edge w) (b0.val + 1)) := by
          by_contra h
          exact hw ⟨hd, h⟩
        obtain ⟨C⟩ := hp
        exact Or.inr ⟨C, mul_le_mul_of_nonneg_left (cycle_packing_uniform_gap C) (hq b0)⟩
  · intro hb w
    rw [hierarchical_full_budget (edge w) q (fun b h => hfloor b (hb.symm ▸ h)) hsum]
    by_cases hd : DAG (edge w)
    · simp [hd, dag_no_bistable_memory hd]
    · simp [hd, (bistable_iff_cyclic (hirr w)).mpr hd]

theorem hierarchical_full_budget_posterior {W : Type*} [Fintype W]
    (edge : W → V → V → Prop) (hirr : ∀ w, Irreflexive (edge w))
    (q : Fin (Fintype.card V + 1) → ℝ) (hsum : ∑ b, q b = 1)
    (hfloor : ∀ b, b.val < Fintype.card V → q b = 0)
    (μ : W → ℝ) (target : W → Prop) [DecidablePred target] (lam : ℝ) (N : ℕ) :
    (by
      classical
      let cyclic := fun w => ¬ DAG (edge w)
      exact worldPosterior μ (fun w => hierarchicalSuccess (edge w) q lam) target N =
        (priorMass μ (fun w => target w ∧ cyclic w) +
          (1 - lam) ^ N * priorMass μ (fun w => target w ∧ ¬ cyclic w)) /
        (priorMass μ cyclic + (1 - lam) ^ N * priorMass μ (fun w => ¬ cyclic w))) := by
  classical
  dsimp only
  have hs (w : W) : hierarchicalSuccess (edge w) q lam =
      if DAG (edge w) then 1 - lam else 1 := by
    rw [hierarchical_full_budget (edge w) q hfloor hsum, bistable_iff_cyclic (hirr w)]
    by_cases hd : DAG (edge w) <;> simp [hd]
  unfold worldPosterior selectedMass worldEvidence priorMass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro w _
    by_cases ht : target w <;> by_cases hd : DAG (edge w) <;> simp [ht, hd, hs, mul_comm]
  · apply Finset.sum_congr rfl
    intro w _
    by_cases hd : DAG (edge w) <;> simp [hd, hs, mul_comm]

private def withinBlockPermutations (k : ℕ) :
    (Fin k → Equiv.Perm (Fin 3)) →* Equiv.Perm (Fin k × Fin 3) where
  toFun perm :=
    { toFun := fun x => (x.1, perm x.1 x.2)
      invFun := fun x => (x.1, (perm x.1).symm x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  map_one' := by ext x <;> rfl
  map_mul' _ _ := by ext x <;> rfl

private theorem withinBlockPermutations_injective (k : ℕ) :
    Function.Injective (withinBlockPermutations k) := by
  intro p q he
  funext i
  apply Equiv.Perm.ext
  intro j
  exact congrArg (fun f : Equiv.Perm (Fin k × Fin 3) => (f (i, j)).2) he

/-- A layout identifies label permutations that differ only within their
ordered blocks. Local pair orientations can be indexed using the sorted
labels in each triple. -/
def BlockTournamentCode (k : ℕ) :=
  (Equiv.Perm (Fin k × Fin 3) ⧸ (withinBlockPermutations k).range) ×
    (Fin k → Fin 3 → Bool)

theorem card_block_tournament_code (k : ℕ) :
    (Nat.card (BlockTournamentCode k) : ℝ) =
      ((3 * k).factorial : ℝ) * (4 / 3 : ℝ) ^ k := by
  classical
  let G := Equiv.Perm (Fin k × Fin 3)
  let H := (withinBlockPermutations k).range
  have hG : Nat.card G = (3 * k).factorial := by
    simp [G, Nat.card_eq_fintype_card, Fintype.card_perm, Nat.mul_comm]
  have hH : Nat.card H = 6 ^ k := by
    change Nat.card (Set.range (withinBlockPermutations k)) = 6 ^ k
    rw [← Nat.card_congr (Equiv.ofInjective _ (withinBlockPermutations_injective k))]
    simp [Nat.card_pi, Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  have hbits : Nat.card (Fin k → Fin 3 → Bool) = 8 ^ k := by
    simp [Nat.card_pi, Nat.card_eq_fintype_card]
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  rw [hG, hH] at hcard
  have hreal : ((3 * k).factorial : ℝ) = (Nat.card (G ⧸ H) : ℝ) * 6 ^ k := by
    exact_mod_cast hcard
  have hquot : (Nat.card (G ⧸ H) : ℝ) = ((3 * k).factorial : ℝ) / 6 ^ k :=
    (eq_div_iff (by positivity)).mpr hreal.symm
  change (Nat.card ((G ⧸ H) × (Fin k → Fin 3 → Bool)) : ℝ) = _
  rw [Nat.card_prod, Nat.cast_mul, hquot, hbits, Nat.cast_pow]
  norm_num only [Nat.cast_ofNat]
  rw [div_eq_mul_inv, mul_assoc, ← inv_pow, ← mul_pow]
  norm_num

theorem hierarchical_multiplicity_beats_dag (k : ℕ) (hk : 0 < k) :
    ((3 * k).factorial : ℝ) < (Nat.card (BlockTournamentCode k) : ℝ) := by
  rw [card_block_tournament_code]
  have h : (1 : ℝ) < (4 / 3 : ℝ) ^ k := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hk)
  have hn : 0 < ((3 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  simpa only [mul_one] using mul_lt_mul_of_pos_left h hn

end TongWorld.TemporalSelection
