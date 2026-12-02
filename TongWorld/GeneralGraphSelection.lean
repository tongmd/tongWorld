import TongWorld.TemporalSelectionMain
import Mathlib.Data.List.Chain

/-! Sparse worlds use the same trial and budget laws as tournaments. -/
namespace TongWorld.TemporalSelection
open scoped BigOperators
open Filter
open TongWorld.InterventionRepair

def DAG {V : Type*} (edge : V → V → Prop) : Prop :=
  ∀ v, ¬ Relation.TransGen edge v v

/-- The list visits the other vertices in parent direction, then returns to its head. -/
def SimpleDirectedCycle {V : Type*} (edge : V → V → Prop) (a : V) (l : List V) : Prop :=
  (a :: l).Nodup ∧ l ≠ [] ∧ List.Chain (flip edge) a (l ++ [a])

private theorem transGen_flip {V : Type*} {r : V → V → Prop} {a b : V}
    (h : Relation.TransGen r a b) : Relation.TransGen (flip r) b a := by
  induction h with
  | single h => exact .single h
  | tail _ h ih => exact (Relation.TransGen.single (r := flip r) h).trans ih

private theorem chain_loop_of_mem {V : Type*} {r : V → V → Prop} {l : List V} {b : V}
    (h : List.Chain' r (l ++ [b])) (hb : b ∈ l) (hn : l.Nodup) :
    ∃ t, (b :: t).Nodup ∧ List.Chain r b (t ++ [b]) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
  refine ⟨t, (List.nodup_append.mp hn).2.1, ?_⟩
  have := List.Chain'.right_of_append (l₁ := s) (l₂ := (b :: t) ++ [b])
    (by simpa only [List.append_assoc] using h : List.Chain' r (s ++ ((b :: t) ++ [b])))
  exact this

theorem simpleDirectedCycle_of_not_dag {V : Type*} (edge : V → V → Prop)
    (hirr : ∀ v, ¬ edge v v) (h : ¬ DAG edge) :
    ∃ a l, SimpleDirectedCycle edge a l := by
  classical
  by_contra hn
  have hpath : ∀ {a b}, Relation.TransGen (flip edge) a b →
      ∃ l : List V, (a :: l).Nodup ∧ b ∉ a :: l ∧
        List.Chain (flip edge) a (l ++ [b]) := by
    intro a b hab
    induction hab with
    | @single b hab =>
      exact ⟨[], by simp, by simpa using (fun e : b = a => hirr a (e ▸ hab)),
        List.Chain.cons hab List.Chain.nil⟩
    | @tail b c _ hbc ih =>
      obtain ⟨l, hnod, hb, hl⟩ := ih
      have hnod' : ((a :: l) ++ [b]).Nodup := by
        exact List.nodup_append.mpr ⟨hnod, by simp, fun _ hu hv => hb ((List.mem_singleton.mp hv) ▸ hu)⟩
      have hc : List.Chain' (flip edge) (((a :: l) ++ [b]) ++ [c]) := by
        exact List.Chain'.append_overlap
          (show List.Chain' (flip edge) ((a :: l) ++ [b]) from hl)
          (show List.Chain' (flip edge) ([b] ++ [c]) from
            List.Chain.cons hbc List.Chain.nil) (by simp)
      by_cases hm : c ∈ (a :: l) ++ [b]
      · obtain ⟨t, ht, hchain⟩ := chain_loop_of_mem hc hm hnod'
        apply (hn ⟨c, t, ht, ?_, hchain⟩).elim
        rintro rfl
        exact hirr c (List.chain_cons.mp hchain).1
      · exact ⟨l ++ [b], hnod', hm, by
          change List.Chain' (flip edge) (a :: ((l ++ [b]) ++ [c]))
          exact hc⟩
  apply h
  intro a ha
  obtain ⟨_, _, hmem, _⟩ := hpath (transGen_flip ha)
  exact hmem (by simp)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem operationalSuccess_dag (edge : V → V → Prop) (h : DAG edge)
    (q : Fin (Fintype.card V + 1) → ℝ) (hsum : ∑ b, q b = 1) :
    operationalSuccess edge q = 1 := by
  simp only [operationalSuccess, trialRepair_zero_of_acyclic edge h,
    budgetSuccess_zero _ q hsum, mul_one]
  exact trialMass_sum

private theorem forall₂_imp_left {V : Type*} {r s : V → V → Prop} {l t : List V}
    (h : List.Forall₂ r l t) (hs : ∀ u ∈ l, ∀ v, r u v → s u v) :
    List.Forall₂ s l t := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (hs _ (by simp) _ h) (ih (fun u hu => hs u (by simp [hu])))

omit [Fintype V] [Nonempty V] in
private theorem pin_cycle {edge : V → V → Prop} {a : V} {l : List V}
    (hn : (a :: l).Nodup) (hc : List.Chain (flip edge) a (l ++ [a])) :
    ∃ draw : Trial V, ∀ x : Trial V,
      (∀ v ∈ (a :: l).toFinset, x v = draw v) →
      ¬ Repairable (trialParent edge x) (trialBias x) ∅ := by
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
  rintro x hx ⟨values, state, hs⟩
  have eqChain : List.Chain
      (fun u w => state u = Bool.xor (state w) (decide (u = a))) a (l ++ [a]) := by
    rw [List.chain_append_singleton_iff_forall₂] at hp ⊢
    apply forall₂_imp_left hp
    intro u hu w h
    have hdraw := hx u (by simpa using hu)
    simpa [Satisfies, trialParent, trialBias, hdraw, draw, h.1, h.2] using hs u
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

theorem operationalSuccess_simple_cycle_bound (edge : V → V → Prop)
    {a : V} {l : List V} (hc : SimpleDirectedCycle edge a l)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) :
    operationalSuccess edge q ≤ 1 - q 0 / (2 * (Fintype.card V : ℝ)) ^ (l.length + 1) := by
  classical
  obtain ⟨draw, hdraw⟩ := pin_cycle hc.1 hc.2.2
  let s := (a :: l).toFinset
  have h := weighted_bad_event_bound trialMass
    (fun x : Trial V => budgetSuccess (Fintype.card V) q (trialRepair edge x))
    (fun x => ∀ v ∈ s, x v = draw v) trialMass_nonneg trialMass_sum (1 - q 0)
    (fun x => budgetSuccess_le_one _ q hq hsum _)
    (fun x hx => budgetSuccess_le_one_sub_zero _ q hq hsum _
      (Nat.one_le_iff_ne_zero.mpr (fun hz =>
        hdraw x hx ((minimumRepair_eq_zero_iff _ _).mp hz))))
  have hm := productMass_cylinder
    (fun (_ : V) (_ : LocalTrial V) => localTrialMass (V := V))
    (fun _ => localTrialMass_sum) s draw
  simp only [Finset.prod_const] at hm
  have hs : s.card = l.length + 1 := List.toFinset_card_of_nodup hc.1
  change (∑ x : Trial V, if (∀ v ∈ s, x v = draw v) then trialMass x else 0) = _ at hm
  rw [hm, hs, sub_sub_cancel] at h
  have hlocal : localTrialMass (V := V) = 1 / (2 * (Fintype.card V : ℝ)) := by
    simp [localTrialMass, LocalTrial, Nat.cast_mul, mul_comm]
  rw [hlocal, div_pow, one_pow, ← mul_div_assoc, mul_one] at h
  exact h

/-- A fixed-size ensemble has a uniform gap even when its shortest cycles differ. -/
theorem operationalSuccess_non_dag_bound (edge : V → V → Prop)
    (hirr : ∀ v, ¬ edge v v) (h : ¬ DAG edge)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) :
    operationalSuccess edge q ≤ 1 - q 0 / (2 * (Fintype.card V : ℝ)) ^ Fintype.card V := by
  obtain ⟨a, l, hc⟩ := simpleDirectedCycle_of_not_dag edge hirr h
  have hl : l.length + 1 ≤ Fintype.card V := by
    rw [← List.length_cons, ← List.toFinset_card_of_nodup hc.1]
    exact Finset.card_le_univ _
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hb : (1 : ℝ) ≤ 2 * Fintype.card V := by linarith
  apply (operationalSuccess_simple_cycle_bound edge hc q hq hsum).trans
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (hq 0) (pow_pos (by linarith) _)
    (pow_le_pow_right₀ hb hl)

theorem dag_selection_tendsto_one {W : Type*} [Fintype W]
    (edge : W → V → V → Prop) (hirr : ∀ w v, ¬ edge w v v)
    [DecidablePred (fun w => DAG (edge w))]
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (hq0 : 0 < q 0)
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (hG : 0 < priorMass μ (fun w => DAG (edge w))) :
    Tendsto (fun N : ℕ => worldPosterior μ (fun w => operationalSuccess (edge w) q)
      (fun w => DAG (edge w)) N) atTop (nhds 1) := by
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hb : (1 : ℝ) ≤ 2 * Fintype.card V := by linarith
  have hd := one_le_pow₀ hb (n := Fintype.card V)
  have hq1 : q 0 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun b _ => hq b) (Finset.mem_univ _)
  let δ := q 0 / (2 * (Fintype.card V : ℝ)) ^ Fintype.card V
  have hδ : 0 < δ := div_pos hq0 (pow_pos (by linarith) _)
  have hδ1 : δ ≤ 1 := (div_le_one (by linarith)).mpr (hq1.trans hd)
  exact worldPosterior_tendsto_one μ _ _ hμ
    (fun w => operationalSuccess_nonneg (edge w) q hq) hG 1 (1 - δ)
    zero_lt_one (sub_nonneg.mpr hδ1) (sub_lt_self 1 hδ)
    (fun w hw => (operationalSuccess_dag (edge w) hw q hsum).ge)
    (fun w hw => operationalSuccess_non_dag_bound (edge w) (hirr w) hw q hq hsum)

end TongWorld.TemporalSelection
