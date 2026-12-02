import TongWorld.TournamentRigidity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Log

/-! Exact odd-parity witnesses, extremal score comparison and hierarchy depth. -/
namespace TongWorld.TemporalSelection

open scoped BigOperators
open Filter TongWorld.InterventionRepair

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {E : V → V → Prop}

/-! ## Odd activation events -/

noncomputable def triangleOddProbability (V : Type*) [Fintype V] : ℝ :=
  1 / (2 * (Fintype.card V : ℝ) ^ 3)

private def oddPins (a b c : V) (x : Trial V) : Prop :=
  (x a).1 = c ∧ (x b).1 = a ∧ (x c).1 = b ∧
    Bool.xor (Bool.xor (x a).2 (x b).2) (x c).2 = true

private instance (a b c : V) (x : Trial V) : Decidable (oddPins a b c x) := by
  unfold oddPins
  infer_instance

/-- A canonical oriented representative of a triangle. Rotations preserve
both the designated parents and odd parity. -/
noncomputable def triangleOddEvent (E : V → V → Prop) (T : Finset V) (x : Trial V) : Prop := by
  classical
  exact if h : IsDirectedTriangle E T then
    let a := h.2.choose
    let b := h.2.choose_spec.choose
    let c := h.2.choose_spec.choose_spec.choose
    oddPins a b c x
  else False

noncomputable instance (E : V → V → Prop) (T : Finset V) :
    DecidablePred (triangleOddEvent E T) := Classical.decPred _

omit [Fintype V] [Nonempty V] in
private theorem triangleOddEvent_rep {T : Finset V} (h : IsDirectedTriangle E T) :
    ∃ a b c, T = {a, b, c} ∧ E a b ∧ E b c ∧ E c a ∧
      ∀ x, triangleOddEvent E T x ↔ oddPins a b c x := by
  classical
  let a := h.2.choose
  let b := h.2.choose_spec.choose
  let c := h.2.choose_spec.choose_spec.choose
  have hs : T = {a, b, c} ∧ E a b ∧ E b c ∧ E c a := h.2.choose_spec.choose_spec.choose_spec
  exact ⟨a, b, c, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, fun x => by
    simp only [triangleOddEvent, dif_pos h, a, b, c]⟩

private def oddSignDraw (a b c : V) (s : Bool × Bool) (v : V) : LocalTrial V :=
  if v = a then (c, s.1) else if v = b then (a, s.2)
  else (b, !(Bool.xor s.1 s.2))

omit [Fintype V] [Nonempty V] in
private theorem oddSignDraw_pins_iff {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (x : Trial V) (s : Bool × Bool) :
    (∀ v ∈ ({a,b,c} : Finset V), x v = oddSignDraw a b c s v) ↔
      (x a).1 = c ∧ (x b).1 = a ∧ (x c).1 = b ∧
        (x a).2 = s.1 ∧ (x b).2 = s.2 ∧ (x c).2 = !(Bool.xor s.1 s.2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    oddSignDraw, if_true, if_neg hab.symm, if_neg hbc.symm, if_neg hca, Prod.mk.injEq]
  rcases x a with ⟨ua, ba⟩
  rcases x b with ⟨ub, bb⟩
  rcases x c with ⟨uc, bc⟩
  simp only [Prod.mk.injEq]
  tauto

omit [Nonempty V] in
private theorem oddPins_indicator {a b c : V} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) (x : Trial V) (w : ℝ) :
    (if oddPins a b c x then w else 0) = ∑ s : Bool × Bool,
      if (∀ v ∈ ({a,b,c} : Finset V), x v = oddSignDraw a b c s v) then w else 0 := by
  classical
  simp only [oddSignDraw_pins_iff hab hbc hca, oddPins, Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases ha : (x a).1 = c <;> by_cases hb : (x b).1 = a <;> by_cases hc : (x c).1 = b
  all_goals
    rcases Bool.eq_false_or_eq_true (x a).2 with hba | hba <;>
      rcases Bool.eq_false_or_eq_true (x b).2 with hbb | hbb <;>
      rcases Bool.eq_false_or_eq_true (x c).2 with hbc' | hbc' <;>
      simp [ha, hb, hc, hba, hbb, hbc']

theorem triangleOddEvent_mass (hE : IsTournament E) {T : Finset V}
    (hT : IsDirectedTriangle E T) :
    (∑ x : Trial V, if triangleOddEvent E T x then trialMass x else 0) =
      triangleOddProbability V := by
  classical
  obtain ⟨a, b, c, _, hab, hbc, hca, hr⟩ := triangleOddEvent_rep hT
  obtain ⟨ha, hb, hc⟩ := triangle_vertices_distinct E hE hab hbc hca
  simp_rw [hr, oddPins_indicator ha hb hc]
  rw [Finset.sum_comm]
  have hm (s : Bool × Bool) :
      (∑ x : Trial V, if (∀ v ∈ ({a,b,c} : Finset V), x v = oddSignDraw a b c s v)
        then trialMass x else 0) = localTrialMass (V := V) ^ 3 := by
    simpa [trialMass, ha, hb, hc.symm] using
      productMass_cylinder (fun (_ : V) (_ : LocalTrial V) => localTrialMass (V := V))
        (fun _ => localTrialMass_sum) {a,b,c} (oddSignDraw a b c s)
  simp_rw [hm, localTrialMass_cube]
  simp [triangleOddProbability, Fintype.card_prod, Fintype.card_bool]
  ring

omit [Fintype V] [Nonempty V] [DecidableEq V] in
private theorem oddPins_parents {a b c : V} (hab : E a b) (hbc : E b c) (hca : E c a)
    {x : Trial V} (h : oddPins a b c x) :
    trialParent E x a = some c ∧ trialParent E x b = some a ∧
      trialParent E x c = some b := by
  simp [trialParent, h.1, h.2.1, h.2.2.1, hab, hbc, hca]

omit [Nonempty V] in
private theorem triangleOddEvent_repair_pos {T : Finset V}
    (hT : IsDirectedTriangle E T) {x : Trial V} (hx : triangleOddEvent E T x) :
    1 ≤ trialRepair E x := by
  obtain ⟨a, b, c, _, hab, hbc, hca, hr⟩ := triangleOddEvent_rep hT
  have h := (hr x).mp hx
  obtain ⟨ha, hb, hc⟩ := oddPins_parents hab hbc hca h
  apply odd_triangle_minimumRepair_pos _ _ a c b ha hc hb
  have hh := h.2.2.2
  unfold trialBias
  cases hba : (x a).2 <;> cases hbb : (x b).2 <;> cases hbc' : (x c).2 <;>
    simp_all [hba, hbb, hbc']

omit [Fintype V] [Nonempty V] in
theorem overlapping_triangleOddEvents_disjoint {T U : Finset V}
    (hT : IsDirectedTriangle E T) (hU : IsDirectedTriangle E U)
    (hne : T ≠ U) (hd : ¬ Disjoint T U) (x : Trial V) :
    ¬ (triangleOddEvent E T x ∧ triangleOddEvent E U x) := by
  rintro ⟨hx, hy⟩
  let R := ParentEdge (trialParent E x)
  have active {S : Finset V} (hS : IsDirectedTriangle E S) (hs : triangleOddEvent E S x) :
      IsDirectedTriangle R S := by
    obtain ⟨a,b,c,he,hab,hbc,hca,hr⟩ := triangleOddEvent_rep hS
    obtain ⟨ha,hb,hc⟩ := oddPins_parents hab hbc hca ((hr x).mp hs)
    exact ⟨hS.1, a,b,c,he,hb,hc,ha⟩
  have closed {S : Finset V} (hS : IsDirectedTriangle R S) {u v : V}
      (hr : Reaches R u v) (hv : v ∈ S) : u ∈ S := by
    induction hr with
    | refl => exact hv
    | @tail z v _ he ih =>
      apply ih
      obtain ⟨_,a,b,c,rfl,hab,hbc,hca⟩ := hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · have hz := Option.some.inj (he.symm.trans hca)
        simp [hz]
      · have hz := Option.some.inj (he.symm.trans hab)
        simp [hz]
      · have hz := Option.some.inj (he.symm.trans hbc)
        simp [hz]
  obtain ⟨z,hz⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hd
  obtain ⟨hzT,hzU⟩ := Finset.mem_inter.mp hz
  have hsub : T ⊆ U := fun u hu => closed (active hU hy)
    (directedTriangle_vertices_sameSCC (active hT hx) hu hzT).1 hzU
  exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hT.1, hU.1]))

open scoped Classical in
private noncomputable def trialEventMass (A : Trial V → Prop) : ℝ :=
  ∑ x : Trial V, if A x then trialMass x else 0

omit [Nonempty V] in
private theorem trialEventMass_congr {A B : Trial V → Prop} (h : ∀ x, A x ↔ B x) :
    trialEventMass A = trialEventMass B := by
  classical
  exact Finset.sum_congr rfl fun x _ => if_congr (h x) rfl rfl

private theorem trialEventMass_compl (A : Trial V → Prop) :
    trialEventMass (fun x => ¬ A x) = 1 - trialEventMass A := by
  classical
  unfold trialEventMass
  rw [← trialMass_sum (V := V), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : A x <;> simp [h]

omit [Nonempty V] in
open scoped Classical in
private theorem trial_block_factor (S : Finset V)
    (A : (S → LocalTrial V) → Prop)
    (B : ({v // v ∉ S} → LocalTrial V) → Prop) :
    trialEventMass (fun x => A (fun v => x v) ∧ B (fun v => x v)) =
      (∑ a : S → LocalTrial V, if A a then
        productMass (fun _ _ => localTrialMass (V := V)) a else 0) *
      (∑ b : {v // v ∉ S} → LocalTrial V, if B b then
        productMass (fun _ _ => localTrialMass (V := V)) b else 0) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun v : V => v ∈ S) (fun _ => LocalTrial V)
  let f (a : S → LocalTrial V) :=
    if A a then productMass (fun _ _ => localTrialMass (V := V)) a else 0
  let g (b : {v // v ∉ S} → LocalTrial V) :=
    if B b then productMass (fun _ _ => localTrialMass (V := V)) b else 0
  change _ = (∑ a, f a) * ∑ b, g b
  calc
    _ = ∑ x : Trial V, f (e x).1 * g (e x).2 := by
      apply Finset.sum_congr rfl
      intro x _
      have h₁ : (e x).1 = (fun v : S => x v) := rfl
      have h₂ : (e x).2 = (fun v : {v // v ∉ S} => x v) := rfl
      rw [h₁, h₂]
      by_cases ha : A (fun v => x v) <;> by_cases hb : B (fun v => x v) <;>
        simp only [f, g, ha, hb, and_self, true_and, and_true, false_and, and_false,
          if_true, if_false, zero_mul, mul_zero, trialMass, productMass]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Fintype.card_subtype_compl]
      rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ S)]
    _ = ∑ z : (S → LocalTrial V) × ({v // v ∉ S} → LocalTrial V), f z.1 * g z.2 :=
      e.sum_comp (fun z => f z.1 * g z.2)
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

private theorem trialEventMass_inter_of_disjoint_support {S T : Finset V}
    {A B : Trial V → Prop} (hd : Disjoint S T)
    (hA : ∀ x y : Trial V, (∀ v ∈ S, x v = y v) → (A x ↔ A y))
    (hB : ∀ x y : Trial V, (∀ v ∈ T, x v = y v) → (B x ↔ B y)) :
    trialEventMass (fun x => A x ∧ B x) = trialEventMass A * trialEventMass B := by
  classical
  let a (f : S → LocalTrial V) := A (fun v => if hv : v ∈ S then f ⟨v,hv⟩ else (v,false))
  let b (g : {v // v ∉ S} → LocalTrial V) :=
    B (fun v => if hv : v ∉ S then g ⟨v,hv⟩ else (v,false))
  have ha (x : Trial V) : A x ↔ a (fun v => x v) :=
    hA _ _ (fun v hv => by simp [hv])
  have hb (x : Trial V) : B x ↔ b (fun v => x v) :=
    hB _ _ (fun v hv => by
      have hn : v ∉ S := fun hs => Finset.disjoint_left.mp hd hs hv
      simp [hn])
  rw [trialEventMass_congr (fun x => (ha x).and (hb x)), trial_block_factor S a b,
    trialEventMass_congr ha, trialEventMass_congr hb]
  have ha' := trial_block_factor S a (fun _ => True)
  have hb' := trial_block_factor S (fun _ => True) b
  have hs₁ : (∑ t : S → LocalTrial V, productMass (fun _ _ => localTrialMass (V := V)) t) = 1 :=
    productMass_sum _ (fun _ => localTrialMass_sum)
  have hs₂ : (∑ t : {v // v ∉ S} → LocalTrial V,
      productMass (fun _ _ => localTrialMass (V := V)) t) = 1 :=
    productMass_sum _ (fun _ => localTrialMass_sum)
  simp only [and_true, true_and, if_true, hs₁, hs₂, mul_one, one_mul] at ha' hb'
  rw [ha', hb']

omit [Fintype V] [Nonempty V] in
private theorem triangleOddEvent_congr {T : Finset V} (hT : IsDirectedTriangle E T)
    (x y : Trial V) (h : ∀ v ∈ T, x v = y v) :
    triangleOddEvent E T x ↔ triangleOddEvent E T y := by
  obtain ⟨a,b,c,rfl,_,_,_,hr⟩ := triangleOddEvent_rep hT
  rw [hr, hr]
  unfold oddPins
  rw [h a (by simp), h b (by simp), h c (by simp)]

theorem disjoint_triangleOddEvents_indep (hE : IsTournament E) {T U : Finset V}
    (hT : IsDirectedTriangle E T) (hU : IsDirectedTriangle E U) (hd : Disjoint T U) :
    (∑ x : Trial V, if triangleOddEvent E T x ∧ triangleOddEvent E U x
      then trialMass x else 0) = triangleOddProbability V ^ 2 := by
  classical
  have he : trialEventMass (fun x => triangleOddEvent E T x ∧ triangleOddEvent E U x) =
      triangleOddProbability V ^ 2 := by
    rw [trialEventMass_inter_of_disjoint_support hd (triangleOddEvent_congr hT)
      (triangleOddEvent_congr hU), trialEventMass, trialEventMass,
      triangleOddEvent_mass hE hT, triangleOddEvent_mass hE hU, pow_two]
  rw [← he]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : triangleOddEvent E T x ∧ triangleOddEvent E U x <;> simp [h]

private theorem disjoint_trial_profile_mass {I : Type*} [DecidableEq I]
    (s : Finset I) (support : I → Finset V) (A : I → Trial V → Prop)
    (hlocal : ∀ i ∈ s, ∀ x y : Trial V, (∀ v ∈ support i, x v = y v) → (A i x ↔ A i y))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (support i) (support j)) :
    trialEventMass (fun x => ∀ i ∈ s, A i x) = ∏ i ∈ s, trialEventMass (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [trialEventMass_congr (B := fun _ => True) (fun _ => by simp)]
    simpa only [trialEventMass, if_true, Finset.prod_empty] using (trialMass_sum (V := V))
  | @insert i s hn ih =>
    let U := s.biUnion support
    have hIU : Disjoint (support i) U := Finset.disjoint_left.mpr fun v hv hw => by
      obtain ⟨j,hj,hvJ⟩ := Finset.mem_biUnion.mp hw
      exact Finset.disjoint_left.mp (hd i (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) (fun he => hn (he ▸ hj))) hv hvJ
    have hl := fun j hj => hlocal j (Finset.mem_insert_of_mem hj)
    rw [trialEventMass_congr (fun x => Finset.forall_mem_insert i s (fun j => A j x)),
      Finset.prod_insert hn]
    rw [trialEventMass_inter_of_disjoint_support hIU (hlocal i (Finset.mem_insert_self _ _)) ?_,
      ih hl (fun j hj k hk hne => hd j (Finset.mem_insert_of_mem hj)
        k (Finset.mem_insert_of_mem hk) hne)]
    intro x y he
    apply forall₂_congr
    intro j hj
    exact hl j hj x y (fun v hv => he v (Finset.mem_biUnion.mpr ⟨j,hj,hv⟩))

private theorem trialEventMass_triangle (hE : IsTournament E) {T : Finset V}
    (hT : IsDirectedTriangle E T) :
    trialEventMass (triangleOddEvent E T) = triangleOddProbability V := by
  classical
  rw [← triangleOddEvent_mass hE hT]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : triangleOddEvent E T x <;> simp [hx]

private theorem modular_avoid_odd_mass (hE : IsTournament E) (Ts : Finset (Finset V))
    (hT : ∀ T ∈ Ts, IsDirectedTriangle E T)
    (hd : ∀ T ∈ Ts, ∀ U ∈ Ts, T ≠ U → Disjoint T U) :
    trialEventMass (fun x => ∀ T ∈ Ts, ¬ triangleOddEvent E T x) =
      (1 - triangleOddProbability V) ^ Ts.card := by
  classical
  rw [disjoint_trial_profile_mass Ts id (fun T x => ¬ triangleOddEvent E T x)
    (fun T h x y he => (triangleOddEvent_congr (hT T h) x y he).not) hd]
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro T h
  rw [trialEventMass_compl, trialEventMass_triangle hE (hT T h)]

/-! ## Exact repair and operational success -/

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private theorem cycle_support_sameSCC {R : V → V → Prop} {a : V} {l : List V}
    (h : List.Chain (flip R) a (l ++ [a])) :
    ∀ v ∈ a :: l, SameSCC R a v := by
  have aux : ∀ b (t : List V), List.Chain (flip R) b (t ++ [a]) →
      Reaches R b a → ∀ v ∈ b :: t, SameSCC R a v := by
    intro b t
    induction t generalizing b with
    | nil =>
      intro h hb v hv
      have e : v = b := List.mem_singleton.mp hv
      subst v
      exact ⟨.single (List.chain_cons.mp h).1, hb⟩
    | cons c t ih =>
      intro h hb v hv
      obtain ⟨hc, ht⟩ := List.chain_cons.mp h
      have hd := ih c ht ((Relation.ReflTransGen.single (r := R) hc).trans hb)
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨(hd c List.mem_cons_self).1.tail hc, hb⟩
      · exact hd v hv
  exact aux a l h .refl

omit [Nonempty V] in
private theorem modular_cycles_are_triangles {R : V → V → Prop} {m : ℕ}
    (h : ModularTournament E m) (hR : ∀ u v, R u v → E u v)
    {a : V} {l : List V} (hc : SimpleDirectedCycle R a l) :
    IsDirectedTriangle R (a :: l).toFinset := by
  classical
  have hcoe : (a :: l).toFinset ⊆ sccVertices E a := by
    intro v hv
    obtain ⟨ha, hb⟩ := cycle_support_sameSCC hc.2.2 v (List.mem_toFinset.mp hv)
    exact mem_sccVertices.mpr ⟨ha.mono hR, hb.mono hR⟩
  have hcard : (a :: l).toFinset.card ≤ 3 := by
    apply (Finset.card_le_card hcoe).trans
    rcases modularTournament_no_giant_scc h a with ho | ht
    · omega
    · omega
  rw [List.toFinset_card_of_nodup hc.1] at hcard
  cases l with
  | nil => exact (hc.2.1 rfl).elim
  | cons b l =>
    cases l with
    | nil =>
      obtain ⟨he, hf⟩ := List.chain_cons.mp hc.2.2
      exact (h.1.2.1 _ _ (hR _ _ he) (hR _ _ (List.chain_cons.mp hf).1)).elim
    | cons c l =>
      have hlen : l.length = 0 := by simpa using hcard
      have hl : l = [] := List.length_eq_zero_iff.mp hlen
      subst l
      obtain ⟨he, hf⟩ := List.chain_cons.mp hc.2.2
      obtain ⟨hg, hi⟩ := List.chain_cons.mp hf
      refine ⟨by rw [List.toFinset_card_of_nodup hc.1]; rfl, a,c,b,?_,
        (List.chain_cons.mp hi).1, hg, he⟩
      ext v
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton]
      tauto

omit [Fintype V] [Nonempty V] in
private theorem triangle_unique_incoming (hE : IsTournament E) {a b c u : V}
    (hab : E a b) (hbc : E b c) (hca : E c a)
    (hu : u ∈ ({a,b,c} : Finset V)) (he : E u a) : u = c := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact (hE.1 _ he).elim
  · exact (hE.2.1 _ _ hab he).elim
  · rfl

private theorem triangle_active_canonical (hE : IsTournament E) (x : Trial V)
    {a b c : V} (hab : E a b) (hbc : E b c) (hca : E c a)
    (h : IsDirectedTriangle (ParentEdge (trialParent E x)) {a,b,c}) :
    trialParent E x a = some c ∧ trialParent E x b = some a ∧
      trialParent E x c = some b := by
  have existsParent (v : V) (hv : v ∈ ({a,b,c} : Finset V)) :
      ∃ u ∈ ({a,b,c} : Finset V), trialParent E x v = some u := by
    obtain ⟨_,i,j,k,he,hi,hj,hk⟩ := h
    rw [he] at hv ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨k, by simp, hk⟩
    · exact ⟨i, by simp, hi⟩
    · exact ⟨j, by simp, hj⟩
  obtain ⟨u,hu,pa⟩ := existsParent a (by simp)
  obtain ⟨v,hv,pb⟩ := existsParent b (by simp)
  obtain ⟨w,hw,pc⟩ := existsParent c (by simp)
  have eu := triangle_unique_incoming hE hab hbc hca hu (trialParent_supported E x u a pa)
  have ev := triangle_unique_incoming hE hbc hca hab (u := v)
    (by simpa [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm] using hv)
    (trialParent_supported E x v b pb)
  have ew := triangle_unique_incoming hE hca hab hbc (u := w)
    (by simpa [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm] using hw)
    (trialParent_supported E x w c pc)
  exact ⟨eu ▸ pa, ev ▸ pb, ew ▸ pc⟩

private theorem active_triangle_has_local_solution (hE : IsTournament E) (x : Trial V)
    {T : Finset V} (hT : IsDirectedTriangle E T)
    (ha : IsDirectedTriangle (ParentEdge (trialParent E x)) T) :
    ∃ anchor ∈ T, ∃ state : V → Bool, ∀ v ∈ T,
      (v ≠ anchor ∨ ¬ triangleOddEvent E T x) → state v = match trialParent E x v with
        | none => trialBias x v
        | some u => Bool.xor (state u) (trialBias x v) := by
  obtain ⟨a,b,c,rfl,hab,hbc,hca,hr⟩ := triangleOddEvent_rep hT
  obtain ⟨pa,pb,pc⟩ := triangle_active_canonical hE x hab hbc hca ha
  have draw {u v : V} (he : trialParent E x v = some u) : (x v).1 = u := by
    unfold trialParent at he
    split_ifs at he with h
    exact Option.some.inj he
  have parity (hno : ¬ triangleOddEvent E {a,b,c} x) :
      Bool.xor (Bool.xor (x a).2 (x b).2) (x c).2 = false := by
    cases he : Bool.xor (Bool.xor (x a).2 (x b).2) (x c).2
    · rfl
    · exact (hno ((hr x).mpr ⟨draw pa, draw pb, draw pc, he⟩)).elim
  obtain ⟨ab,bc,ca⟩ := triangle_vertices_distinct E hE hab hbc hca
  let state (v : V) := if v = a then false else if v = b then (x b).2
    else Bool.xor (x b).2 (x c).2
  have closeCycle : ∀ i j k : Bool, Bool.xor (Bool.xor i j) k = false →
      Bool.xor (Bool.xor j k) i = false := by decide
  refine ⟨a, by simp, state, fun v hv hgood => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with hv | hv | hv <;> subst v
  · simpa [state, pa, ca, bc.symm, trialBias] using
      (closeCycle (x a).2 (x b).2 (x c).2 (parity (hgood.resolve_left (not_not_intro rfl)))).symm
  · simp [state, pb, ab.symm, trialBias]
  · simp [state, pc, ca, bc.symm, ab.symm, trialBias]

noncomputable def oddTriangleSet (E : V → V → Prop) (x : Trial V) : Finset (Finset V) :=
  (directedTriangles E).filter (fun T => triangleOddEvent E T x)

theorem modularTournament_repair_eq_odd_count {m : ℕ} (h : ModularTournament E m) (x : Trial V) :
    trialRepair E x = (oddTriangleSet E x).card := by
  classical
  let odd := oddTriangleSet E x
  let P := trialParent E x
  let R := ParentEdge P
  have hlower : odd.card ≤ trialRepair E x := by
    obtain ⟨clamps,hcard,values,state,hs⟩ := minimumRepair_attained P (trialBias x)
    have hit (T : odd) : ∃ v : clamps, v.val ∈ T.val := by
      have hT := mem_directedTriangles.mp (Finset.mem_filter.mp T.property).1
      obtain ⟨a,b,c,he,hab,hbc,hca,hr⟩ := triangleOddEvent_rep hT
      have hevent := (hr x).mp (Finset.mem_filter.mp T.property).2
      obtain ⟨pa,pb,pc⟩ := oddPins_parents hab hbc hca hevent
      have hparity : ∀ i j k : Bool, Bool.xor (Bool.xor i j) k = true →
          Bool.xor (Bool.xor i k) j = true := by decide
      have hodd := hparity _ _ _ hevent.2.2.2
      rcases odd_triangle_needs_clamp P (trialBias x) a c b pa pc pb hodd
          clamps values state hs with ha | hc | hb
      · exact ⟨⟨a,ha⟩, by rw [he]; simp⟩
      · exact ⟨⟨c,hc⟩, by rw [he]; simp⟩
      · exact ⟨⟨b,hb⟩, by rw [he]; simp⟩
    have hi : Function.Injective (fun T : odd => (hit T).choose) := by
      intro T U he
      apply Subtype.ext
      by_contra hn
      have hd := h.2.2 _ (Finset.mem_filter.mp T.property).1 _
        (Finset.mem_filter.mp U.property).1 hn
      have he' : (hit T).choose.val = (hit U).choose.val := congrArg Subtype.val he
      have hu : (hit U).choose.val ∈ U.val := (hit U).choose_spec
      rw [← he'] at hu
      exact Finset.disjoint_left.mp hd (hit T).choose_spec hu
    have hc := Fintype.card_le_of_injective _ hi
    simpa only [Fintype.card_coe, hcard] using hc
  refine le_antisymm ?_ hlower
  have supported : ∀ u v, R u v → E u v := trialParent_supported E x
  have worldTriangle {T : Finset V} (ht : IsDirectedTriangle R T) : T ∈ directedTriangles E := by
    obtain ⟨hc,a,b,c,he,hab,hbc,hca⟩ := ht
    exact mem_directedTriangles.mpr ⟨hc,a,b,c,he,supported _ _ hab,supported _ _ hbc,supported _ _ hca⟩
  let active := (directedTriangles E).filter (IsDirectedTriangle R)
  have localSolution (T : active) : ∃ anchor ∈ T.val, ∃ state : V → Bool, ∀ v ∈ T.val,
      (v ≠ anchor ∨ ¬ triangleOddEvent E T.val x) → state v = match P v with
        | none => trialBias x v
        | some u => Bool.xor (state u) (trialBias x v) :=
    active_triangle_has_local_solution h.1 x
      (mem_directedTriangles.mp (Finset.mem_filter.mp T.property).1)
      (Finset.mem_filter.mp T.property).2
  let anchor (T : active) : V := (localSolution T).choose
  let localState (T : active) : V → Bool := (localSolution T).choose_spec.2.choose
  have oddActive (T : odd) : T.val ∈ active := by
    have hT := (Finset.mem_filter.mp T.property).1
    obtain ⟨a,b,c,he,hab,hbc,hca,hr⟩ := triangleOddEvent_rep (mem_directedTriangles.mp hT)
    obtain ⟨pa,pb,pc⟩ := oddPins_parents hab hbc hca ((hr x).mp
      (Finset.mem_filter.mp T.property).2)
    exact Finset.mem_filter.mpr ⟨hT, (mem_directedTriangles.mp hT).1, a,b,c,he,pb,pc,pa⟩
  let clamps := odd.attach.image (fun T => anchor ⟨T.val,oddActive T⟩)
  have hclamps : clamps.card ≤ odd.card := Finset.card_image_le.trans (by simp)
  let union := active.biUnion id
  let which (v : V) (hv : v ∈ union) : active :=
    ⟨(Finset.mem_biUnion.mp hv).choose, (Finset.mem_biUnion.mp hv).choose_spec.1⟩
  have hwhich (v : V) (hv : v ∈ union) : v ∈ (which v hv).val :=
    (Finset.mem_biUnion.mp hv).choose_spec.2
  have identify {T : Finset V} (hT : T ∈ active) {v : V} (hv : v ∈ T)
      (hu : v ∈ union) : which v hu = ⟨T, hT⟩ := by
    apply Subtype.ext
    apply Classical.byContradiction
    intro hn
    exact Finset.disjoint_left.mp
      (h.2.2 _ (Finset.mem_filter.mp (which v hu).property).1 _
        (Finset.mem_filter.mp hT).1 hn) (hwhich v hu) hv
  let cut (v : V) := if v ∈ union then none else P v
  let bias (v : V) := if hv : v ∈ union then localState (which v hv) v
    else trialBias x v
  have hdag : DAG (ParentEdge cut) := by
    apply Classical.byContradiction
    intro hd
    have cutEdge {u v : V} (hv : ParentEdge cut u v) : v ∉ union ∧ R u v := by
      by_cases he : v ∈ union
      · simp [ParentEdge, cut, he] at hv
      · exact ⟨he, by simpa [ParentEdge, cut, he, R] using hv⟩
    obtain ⟨a,l,hcyc⟩ := simpleDirectedCycle_of_not_dag _
      (fun v hv => h.1.1 v (supported _ _ (cutEdge hv).2)) hd
    have hcR : SimpleDirectedCycle R a l :=
      ⟨hcyc.1, hcyc.2.1, hcyc.2.2.imp (fun _ _ hv => (cutEdge hv).2)⟩
    have ht := modular_cycles_are_triangles h supported hcR
    have hT : (a :: l).toFinset ∈ active := Finset.mem_filter.mpr ⟨worldTriangle ht, ht⟩
    have hau : a ∈ union := Finset.mem_biUnion.mpr ⟨_, hT, by simp⟩
    cases l with
    | nil => exact hcyc.2.1 rfl
    | cons b l => exact (cutEdge (List.chain_cons.mp hcyc.2.2).1).1 hau
  obtain ⟨_, state, hs⟩ := wellFounded_repairable cut bias (dag_wellFounded hdag)
  refine (minimumRepair_le P (trialBias x) clamps ⟨state, state, fun v => ?_⟩).trans hclamps
  by_cases hvc : v ∈ clamps
  · simp [Satisfies, hvc]
  by_cases hv : v ∈ union
  · let T := which v hv
    have hvT : v ∈ T.val := hwhich v hv
    have setState {u : V} (huT : u ∈ T.val) : state u = localState T u := by
      have hu : u ∈ union := Finset.mem_biUnion.mpr ⟨T.val, T.property, huT⟩
      have hi : which u hu = T := identify T.property huT hu
      have he : state u = localState (which u hu) u := by
        simpa [Satisfies, cut, bias, hu] using hs u
      rw [hi] at he
      exact he
    have hparent : ∃ u ∈ T.val, P v = some u := by
      obtain ⟨_,a,b,c,he,hab,hbc,hca⟩ := (Finset.mem_filter.mp T.property).2
      rw [he] at hvT ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with rfl | rfl | rfl
      · exact ⟨c, by simp, hca⟩
      · exact ⟨a, by simp, hab⟩
      · exact ⟨b, by simp, hbc⟩
    obtain ⟨u,hu,hpu⟩ := hparent
    have eligible : v ≠ anchor T ∨ ¬triangleOddEvent E T.val x := by
      by_cases he : v = anchor T
      · right
        intro hOdd
        have hT : T.val ∈ odd := Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp T.property).1, hOdd⟩
        exact hvc (Finset.mem_image.mpr ⟨⟨T.val,hT⟩, Finset.mem_attach _ _, he.symm⟩)
      · exact Or.inl he
    have hloc := (localSolution T).choose_spec.2.choose_spec v hvT eligible
    change localState T v = (match P v with
      | none => trialBias x v
      | some u => Bool.xor (localState T u) (trialBias x v)) at hloc
    rw [hpu] at hloc
    simpa [Satisfies, hvc, hpu, setState hvT, setState hu] using hloc
  · simpa [Satisfies, hvc, cut, bias, hv] using hs v

theorem modularTournament_repair_zero_iff {m : ℕ} (h : ModularTournament E m) (x : Trial V) :
    trialRepair E x = 0 ↔ ∀ T ∈ directedTriangles E, ¬ triangleOddEvent E T x := by
  classical
  rw [modularTournament_repair_eq_odd_count h x, Finset.card_eq_zero]
  exact Finset.filter_eq_empty_iff

omit [DecidableEq V] [Nonempty V] in
private theorem budgetSuccess_one (q : Fin (Fintype.card V + 1) → ℝ)
    (hsum : ∑ b, q b = 1) :
    budgetSuccess (Fintype.card V) q 1 = 1 - q 0 := by
  unfold budgetSuccess
  have he : (∑ b : Fin (Fintype.card V + 1),
      ((if 1 ≤ b.val then q b else 0) + if b = 0 then q b else 0)) = 1 := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b = 0
    · subst b
      simp
    · have hp : 1 ≤ b.val := by
        by_contra! hn
        exact hb (Fin.ext (by simpa using hn))
      simp [hb, hp]
  rw [Finset.sum_add_distrib] at he
  simp at he
  linarith

private theorem modular_no_odd_mass {m : ℕ} (h : ModularTournament E m) :
    trialEventMass (fun x => trialRepair E x = 0) = (1 - triangleOddProbability V) ^ m := by
  rw [trialEventMass_congr (modularTournament_repair_zero_iff h), ← h.2.1]
  exact modular_avoid_odd_mass h.1 _ (fun _ => mem_directedTriangles.mp) h.2.2

theorem modularTournament_zero_budget_success {m : ℕ} (h : ModularTournament E m)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (hq0 : q 0 = 1) :
    operationalSuccess E q = (1 - triangleOddProbability V) ^ m := by
  rw [← modular_no_odd_mass h]
  classical
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : trialRepair E x = 0
  · simp [hx, budgetSuccess_zero _ _ hsum]
  · have hzero : budgetSuccess (Fintype.card V) q (trialRepair E x) = 0 := by
      have hle := budgetSuccess_le_one_sub_zero _ q hq hsum _ (by omega : 1 ≤ trialRepair E x)
      rw [hq0, sub_self] at hle
      exact le_antisymm hle (budgetSuccess_nonneg _ _ hq _)
    simp [hx, hzero]

theorem single_triangle_modular_exact_success (h : ModularTournament E 1)
    (q : Fin (Fintype.card V + 1) → ℝ) (hsum : ∑ b, q b = 1) :
    operationalSuccess E q = 1 - q 0 * triangleOddProbability V := by
  classical
  obtain ⟨S,hS,hcard⟩ := fvs_le_card_directedTriangles h.1
  rw [h.2.1] at hcard
  have hre (x : Trial V) : trialRepair E x ≤ 1 :=
    (fvs_bounds_min_repair hS _ _ (trialParent_supported E x)).trans hcard
  have eqsum : operationalSuccess E q =
      (∑ x : Trial V, (trialMass x - q 0 * (if ¬ trialRepair E x = 0 then trialMass x else 0))) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hz : trialRepair E x = 0
    · simp [hz, budgetSuccess_zero _ _ hsum]
    · have h₁ : trialRepair E x = 1 := by have := hre x; omega
      simp [hz, h₁, budgetSuccess_one q hsum]
      ring
  rw [eqsum, Finset.sum_sub_distrib, ← Finset.mul_sum, trialMass_sum]
  have he : (∑ x : Trial V, if ¬ trialRepair E x = 0 then trialMass x else 0) =
      trialEventMass (fun x => ¬ trialRepair E x = 0) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : trialRepair E x = 0 <;> simp [hx]
  rw [he, trialEventMass_compl, modular_no_odd_mass h]
  ring

/-! ## Triangle abundance and the operational score gap -/

open scoped Classical in
/-- The mass of a finite event under an arbitrary weight function. -/
noncomputable def finiteEventMass {X : Type*} [Fintype X] (weight : X → ℝ)
    (A : X → Prop) : ℝ := ∑ x, if A x then weight x else 0

theorem bonferroni_two_lower_bound {X I : Type*} [Fintype X] [DecidableEq I]
    (weight : X → ℝ) (hw : ∀ x, 0 ≤ weight x) (s : Finset I) (A : I → X → Prop) :
    (∑ i ∈ s, finiteEventMass weight (A i)) -
      (∑ ij ∈ s.offDiag, finiteEventMass weight (fun x => A ij.1 x ∧ A ij.2 x)) / 2 ≤
      finiteEventMass weight (fun x => ∃ i ∈ s, A i x) := by
  classical
  unfold finiteEventMass
  rw [Finset.sum_comm (s := s), Finset.sum_comm (s := s.offDiag), div_eq_mul_inv, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  let active := s.filter (fun i => A i x)
  have hfilter : s.offDiag.filter (fun ij => A ij.1 x ∧ A ij.2 x) = active.offDiag := by
    ext ij
    simp only [active, Finset.mem_filter, Finset.mem_offDiag]
    tauto
  have hpair : (∑ ij ∈ s.offDiag,
      @ite ℝ (A ij.1 x ∧ A ij.2 x) (Classical.propDecidable _) (weight x) 0) =
      ∑ ij ∈ active.offDiag, weight x := by
    rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ij _
    by_cases he : A ij.1 x ∧ A ij.2 x <;> simp [he]
  rw [hpair, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, Finset.offDiag_card, ← div_eq_mul_inv]
  change (active.card : ℝ) * weight x - (↑(active.card * active.card - active.card) : ℝ) *
    weight x / 2 ≤ _
  by_cases hx : ∃ i ∈ s, A i x
  · rw [if_pos hx]
    have h₁ : 1 ≤ active.card := by
      obtain ⟨i,hi,ha⟩ := hx
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,ha⟩⟩
    have h₂ : active.card ≤ active.card * active.card := by
      simpa using Nat.mul_le_mul_left active.card h₁
    rw [Nat.cast_sub h₂, Nat.cast_mul]
    by_cases h₃ : active.card ≤ 2
    · have hcases : active.card = 1 ∨ active.card = 2 := by omega
      rcases hcases with h | h
      · simp [h]
      · simp [h]; linarith
    · have hlt : (2 : ℝ) ≤ active.card := by exact_mod_cast (by omega : 2 ≤ active.card)
      have hu : (0 : ℝ) ≤ (active.card : ℝ) - 1 := by linarith
      have hquad := mul_nonneg (sub_nonneg.mpr hlt) hu
      have hbound : (active.card : ℝ) - ((active.card : ℝ) * active.card - active.card) / 2 ≤ 1 := by
        linarith [hquad]
      nlinarith [mul_le_mul_of_nonneg_right hbound (hw x)]
  · have hzero : active = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr fun i hi =>
      hx ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
    simp [hx, hzero]

omit [DecidableEq V] in
private theorem triangleOddProbability_pos : 0 < triangleOddProbability V := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold triangleOddProbability
  positivity

omit [DecidableEq V] in
private theorem triangleOddProbability_lt_one : triangleOddProbability V < 1 := by
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hc := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hn 3
  unfold triangleOddProbability
  apply (div_lt_one (by positivity : 0 < 2 * (Fintype.card V : ℝ)^3)).mpr
  norm_num at hc
  linarith

private theorem pair_odd_mass_le (hE : IsTournament E) {T U : Finset V}
    (hT : IsDirectedTriangle E T) (hU : IsDirectedTriangle E U) (hne : T ≠ U) :
    finiteEventMass trialMass (fun x => triangleOddEvent E T x ∧ triangleOddEvent E U x) ≤
      triangleOddProbability V ^ 2 := by
  classical
  by_cases hd : Disjoint T U
  · apply le_of_eq
    rw [← disjoint_triangleOddEvents_indep hE hT hU hd]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : triangleOddEvent E T x ∧ triangleOddEvent E U x <;> simp [hx]
  · have hs := overlapping_triangleOddEvents_disjoint hT hU hne hd
    simp [finiteEventMass, hs, sq_nonneg]

private theorem operationalSuccess_triangle_union_bound (hE : IsTournament E)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1)
    (s : Finset (Finset V)) (hs : s ⊆ directedTriangles E) :
    operationalSuccess E q ≤ 1 - q 0 *
      (s.card * triangleOddProbability V -
        (s.card : ℝ) * ((s.card : ℝ) - 1) / 2 * triangleOddProbability V ^ 2) := by
  classical
  let A := triangleOddEvent E
  let p := triangleOddProbability V
  have hfirst : (∑ i ∈ s, finiteEventMass trialMass (A i)) = s.card * p := by
    have he (i : Finset V) (hi : i ∈ s) : finiteEventMass trialMass (A i) = p := by
      change finiteEventMass trialMass (triangleOddEvent E i) = triangleOddProbability V
      rw [← triangleOddEvent_mass hE (mem_directedTriangles.mp (hs hi))]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : triangleOddEvent E i x <;> simp [A, hx]
    rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
  have hsecond : (∑ ij ∈ s.offDiag, finiteEventMass trialMass (fun x => A ij.1 x ∧ A ij.2 x)) ≤
      ((s.card : ℝ) * ((s.card : ℝ) - 1)) * p ^ 2 := by
    calc
      _ ≤ ∑ _ij ∈ s.offDiag, p ^ 2 := by
        apply Finset.sum_le_sum
        intro ij hij
        obtain ⟨hi,hj,hne⟩ := Finset.mem_offDiag.mp hij
        exact pair_odd_mass_le hE (mem_directedTriangles.mp (hs hi))
          (mem_directedTriangles.mp (hs hj)) hne
      _ = _ := by
        have hcard : s.card ≤ s.card * s.card := by
          cases hk : s.card with
          | zero => simp
          | succ k => exact Nat.le_mul_of_pos_right _ (by omega)
        rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card, Nat.cast_sub hcard, Nat.cast_mul]
        ring
  have hlower := bonferroni_two_lower_bound trialMass trialMass_nonneg s A
  rw [hfirst] at hlower
  have hbound : s.card * p - (s.card : ℝ) * ((s.card : ℝ) - 1) / 2 * p ^ 2 ≤
      finiteEventMass trialMass (fun x => ∃ i ∈ s, A i x) := by
    linarith [div_le_div_of_nonneg_right hsecond (by norm_num : (0 : ℝ) ≤ 2)]
  have hoper := weighted_bad_event_bound trialMass
    (fun x => budgetSuccess (Fintype.card V) q (trialRepair E x))
    (fun x => ∃ i ∈ s, A i x) trialMass_nonneg trialMass_sum (1 - q 0)
    (fun x => budgetSuccess_le_one _ q hq hsum _)
    (fun x ⟨T,hT,he⟩ => budgetSuccess_le_one_sub_zero _ q hq hsum _
      (triangleOddEvent_repair_pos (mem_directedTriangles.mp (hs hT)) he))
  rw [sub_sub_cancel] at hoper
  have he : (∑ x : Trial V, if ∃ i ∈ s, A i x then trialMass x else 0) =
      finiteEventMass trialMass (fun x => ∃ i ∈ s, A i x) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : ∃ i ∈ s, A i x <;> simp [hx]
  rw [he] at hoper
  exact hoper.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hbound (hq 0)) 1)

theorem excess_triangles_general_budget_gap (hE : IsTournament E)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (hq0 : 0 < q 0) (hcard : 2 ≤ (directedTriangles E).card) :
    operationalSuccess E q ≤ 1 - q 0 * (2 * triangleOddProbability V - triangleOddProbability V ^ 2) ∧
      1 - q 0 * (2 * triangleOddProbability V - triangleOddProbability V ^ 2) <
        1 - q 0 * triangleOddProbability V := by
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq hcard
  have h := operationalSuccess_triangle_union_bound hE q hq hsum s hs
  rw [hc] at h
  have hp := triangleOddProbability_pos (V := V)
  have hp₁ := triangleOddProbability_lt_one (V := V)
  refine ⟨?_, ?_⟩
  · convert h using 1
    push_cast
    ring
  · have hp' : 0 < triangleOddProbability V * (1 - triangleOddProbability V) :=
      mul_pos hp (sub_pos.mpr hp₁)
    nlinarith [mul_pos hq0 hp']

theorem excess_triangles_zero_budget_gap (hE : IsTournament E)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (hq0 : q 0 = 1)
    {m : ℕ} (hm : 1 ≤ m) (hn : 3 * m ≤ Fintype.card V)
    (ht : m + 1 ≤ (directedTriangles E).card) :
    let p := triangleOddProbability V
    let δ := p * (1 - (m : ℝ) * (m + 1 : ℝ) / 2 * p)
    δ ≤ (1 - p) ^ m - operationalSuccess E q ∧
      (53 / 108 : ℝ) / (Fintype.card V : ℝ) ^ 3 ≤ δ ∧
      0 < (53 / 108 : ℝ) / (Fintype.card V : ℝ) ^ 3 := by
  intro p δ
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq ht
  have ho := operationalSuccess_triangle_union_bound hE q hq hsum s hs
  rw [hc, hq0, one_mul] at ho
  push_cast at ho
  have hp := triangleOddProbability_pos (V := V)
  have hp₁ := triangleOddProbability_lt_one (V := V)
  have hbern : 1 - (m : ℝ) * p ≤ (1 - p)^m := by
    simpa only [mul_neg, ← sub_eq_add_neg] using
      (one_add_mul_le_pow (a := -p) (by linarith : (-2 : ℝ) ≤ -p) m)
  refine ⟨?_, ?_, ?_⟩
  · change p * (1 - (m : ℝ) * (m + 1 : ℝ) / 2 * p) ≤ _
    change operationalSuccess E q ≤ 1 - ((↑m + 1) * p - (↑m + 1) * (↑m + 1 - 1) /
      2 * p ^ 2) at ho
    linarith
  · let n : ℝ := Fintype.card V
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hn' : 3 * (m : ℝ) ≤ n := by
      change 3 * (m : ℝ) ≤ (Fintype.card V : ℝ)
      exact_mod_cast hn
    have h3 : 3 ≤ n := by linarith
    have hmn : (m : ℝ) * (m + 1 : ℝ) ≤ 2 * (n / 3) ^ 2 := by
      have hm0 : (0 : ℝ) ≤ m := by positivity
      have hmul := mul_le_mul (show (m : ℝ) ≤ n / 3 by linarith)
        (show (m : ℝ) + 1 ≤ 2 * (n / 3) by linarith) (by positivity) (by positivity)
      nlinarith
    have hcube : 0 < n^3 := by positivity
    have hbound : (m : ℝ) * (m + 1 : ℝ) * 27 ≤ 2 * n^3 := by
      nlinarith [mul_nonneg (show 0 ≤ n - 3 by linarith) (sq_nonneg n)]
    have hfrac : (m : ℝ) * (m + 1 : ℝ) / 2 * p ≤ 1 / 54 := by
      change (m : ℝ) * (m + 1 : ℝ) / 2 * (1 / (2 * n ^ 3)) ≤ _
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have he : (53 / 108 : ℝ) / n^3 = p * (1 - 1/54) := by
      change _ = (1 / (2 * n^3)) * _
      ring
    change (53 / 108 : ℝ) / n^3 ≤ p * (1 - (m : ℝ) * (m + 1 : ℝ) / 2 * p)
    rw [he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hfrac _) hp.le
  · have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    positivity

/-- A common score for all modular tournaments, written as a sum over the
independent Bernoulli activation profiles of their modules. -/
noncomputable def modularBudgetScore (V : Type*) [Fintype V]
    (q : Fin (Fintype.card V + 1) → ℝ) (m : ℕ) : ℝ :=
  ∑ b : Fin m → Bool,
    (∏ i, if b i then triangleOddProbability V else 1 - triangleOddProbability V) *
      budgetSuccess (Fintype.card V) q (Finset.univ.filter (fun i => b i = true)).card

theorem modularTournament_exact_budget_success {m : ℕ} (h : ModularTournament E m)
    (q : Fin (Fintype.card V + 1) → ℝ) :
    operationalSuccess E q = modularBudgetScore V q m := by
  classical
  let triangles := directedTriangles E
  let enum : Fin m ≃ triangles :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe triangles).trans h.2.1)).symm
  let draw (x : Trial V) (i : Fin m) := decide (triangleOddEvent E (enum i).val x)
  let count (b : Fin m → Bool) := (Finset.univ.filter (fun i => b i = true)).card
  let budget (b : Fin m → Bool) := budgetSuccess (Fintype.card V) q (count b)
  have hcount (x : Trial V) : count (draw x) = trialRepair E x := by
    rw [modularTournament_repair_eq_odd_count h x]
    have h : Finset.image (fun i => (enum i).val)
        (Finset.univ.filter (fun i => draw x i = true)) = oddTriangleSet E x := by
      ext T
      constructor
      · intro hT
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hT
        exact Finset.mem_filter.mpr ⟨(enum i).property,
          of_decide_eq_true ((Finset.mem_filter.mp hi).2)⟩
      · intro hT
        obtain ⟨ht,ho⟩ := Finset.mem_filter.mp hT
        let i := enum.symm ⟨T, ht⟩
        have hi : enum i = ⟨T, ht⟩ := enum.apply_symm_apply _
        refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          congrArg Subtype.val hi⟩
        exact decide_eq_true (by simpa only [hi] using ho)
    change (Finset.univ.filter (fun i => draw x i = true)).card = _
    rw [← h, Finset.card_image_of_injective]
    exact fun _ _ hn => enum.injective (Subtype.ext hn)
  have profile (b : Fin m → Bool) :
      trialEventMass (fun x => draw x = b) =
        ∏ i, if b i then triangleOddProbability V else 1 - triangleOddProbability V := by
    have he (x : Trial V) : draw x = b ↔
        ∀ i ∈ (Finset.univ : Finset (Fin m)), (triangleOddEvent E (enum i).val x ↔ b i = true) := by
      simp only [Finset.mem_univ, true_implies, funext_iff]
      apply forall_congr'
      intro i
      cases hb : b i <;> simp [draw, hb]
    rw [trialEventMass_congr he,
      disjoint_trial_profile_mass _ (fun i => (enum i).val) _
        (fun i _ x y he => by
          rw [triangleOddEvent_congr (mem_directedTriangles.mp (enum i).property) x y he])
        (fun i _ j _ hne => h.2.2 _ (enum i).property _ (enum j).property
          (fun h => hne (enum.injective (Subtype.ext h))))]
    apply Finset.prod_congr rfl
    intro i _
    have ht := trialEventMass_triangle h.1 (mem_directedTriangles.mp (enum i).property)
    cases hb : b i
    · rw [trialEventMass_congr (B := fun x => ¬ triangleOddEvent E (enum i).val x)
        (fun x => by simp [hb])]
      simp [hb, trialEventMass_compl, ht]
    · rw [trialEventMass_congr (B := triangleOddEvent E (enum i).val)
        (fun x => by simp [hb])]
      simp [hb, ht]
  calc
    operationalSuccess E q =
        ∑ x : Trial V, ∑ b : Fin m → Bool, if draw x = b then trialMass x * budget b else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (draw x)]
      · simp [budget, hcount]
      · intro b _ hne
        simp [Ne.symm hne]
      · simp
    _ = modularBudgetScore V q m := by
      rw [Finset.sum_comm]
      unfold modularBudgetScore
      apply Finset.sum_congr rfl
      intro b _
      rw [← profile b, trialEventMass, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases he : draw x = b <;> simp [he, budget, count]


private theorem modular_odd_moments {m : ℕ} (h : ModularTournament E m) :
    let K := fun x : Trial V => ((oddTriangleSet E x).card : ℝ)
    let p := triangleOddProbability V
    (∑ x, K x * trialMass x) = m * p ∧
      (∑ x, K x * (K x - 1) * trialMass x) = (m : ℝ) * (m - 1 : ℝ) * p ^ 2 := by
  classical
  intro K p
  let s := directedTriangles E
  let A := triangleOddEvent E
  have h₁ (x : Trial V) : K x * trialMass x =
      ∑ i ∈ s, @ite ℝ (A i x) (Classical.propDecidable _) (trialMass x) 0 := by
    have he := Finset.sum_filter (s := s) (fun i => A i x) (fun _ => trialMass x)
    rw [Finset.sum_const, nsmul_eq_mul] at he
    exact he
  have h₂ (x : Trial V) : K x * (K x - 1) * trialMass x =
      ∑ ij ∈ s.offDiag,
        @ite ℝ (A ij.1 x ∧ A ij.2 x) (Classical.propDecidable _) (trialMass x) 0 := by
    let active := oddTriangleSet E x
    have hfilter : s.offDiag.filter (fun ij => A ij.1 x ∧ A ij.2 x) = active.offDiag := by
      ext ij
      simp only [active, oddTriangleSet, s, A, Finset.mem_filter, Finset.mem_offDiag]
      tauto
    have hl : active.card ≤ active.card * active.card := by
      cases hca : active.card with
      | zero => simp
      | succ k => exact Nat.le_mul_of_pos_right _ (by omega)
    have hs := Finset.sum_filter (s := s.offDiag) (fun ij => A ij.1 x ∧ A ij.2 x)
      (fun _ => trialMass x)
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card, Nat.cast_sub hl,
      Nat.cast_mul] at hs
    change (active.card : ℝ) * ((active.card : ℝ) - 1) * trialMass x = _
    rw [show (active.card : ℝ) * ((active.card : ℝ) - 1) * trialMass x =
        ((active.card : ℝ) * active.card - active.card) * trialMass x by ring, hs]
    apply Finset.sum_congr rfl
    intro ij _
    by_cases he : A ij.1 x ∧ A ij.2 x <;> simp [he]
  constructor
  · simp_rw [h₁]
    rw [Finset.sum_comm]
    change (∑ i ∈ s, trialEventMass (A i)) = _
    rw [Finset.sum_congr rfl (g := fun _ => p)
      (fun i hi => trialEventMass_triangle h.1 (mem_directedTriangles.mp hi)),
      Finset.sum_const, nsmul_eq_mul, show s.card = m from h.2.1]
  · simp_rw [h₂]
    rw [Finset.sum_comm]
    have he (ij : Finset V × Finset V) (hij : ij ∈ s.offDiag) :
        trialEventMass (fun x => A ij.1 x ∧ A ij.2 x) = p ^ 2 := by
      obtain ⟨hi,hj,hne⟩ := Finset.mem_offDiag.mp hij
      rw [trialEventMass_inter_of_disjoint_support (h.2.2 _ hi _ hj hne)
        (triangleOddEvent_congr (mem_directedTriangles.mp hi))
        (triangleOddEvent_congr (mem_directedTriangles.mp hj)),
        trialEventMass_triangle h.1 (mem_directedTriangles.mp hi),
        trialEventMass_triangle h.1 (mem_directedTriangles.mp hj), pow_two]
    change (∑ ij ∈ s.offDiag, trialEventMass (fun x => A ij.1 x ∧ A ij.2 x)) = _
    have hm : m ≤ m * m := by
      cases m with
      | zero => simp
      | succ m => exact Nat.le_mul_of_pos_right _ (by omega)
    rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card,
      show s.card = m from h.2.1, Nat.cast_sub hm, Nat.cast_mul]
    ring

private theorem modular_budget_lower {m : ℕ} (h : ModularTournament E m)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1) :
    1 - q 0 * ((m : ℝ) * triangleOddProbability V) -
      (1 - q 0) * ((m.choose 2 : ℝ) * triangleOddProbability V ^ 2) ≤ operationalSuccess E q := by
  classical
  let K := fun x : Trial V => ((oddTriangleSet E x).card : ℝ)
  let p := triangleOddProbability V
  obtain ⟨h₁,h₂⟩ := modular_odd_moments h
  change (∑ x, K x * trialMass x) = m * p at h₁
  change (∑ x, K x * (K x - 1) * trialMass x) = (m : ℝ) * (m - 1 : ℝ) * p ^ 2 at h₂
  have hq₁ : q 0 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun b _ => hq b) (Finset.mem_univ 0)
  have comparison (x : Trial V) :
      1 - q 0 * K x - ((1 - q 0) / 2) * (K x * (K x - 1)) ≤
        budgetSuccess (Fintype.card V) q (trialRepair E x) := by
    have hk := modularTournament_repair_eq_odd_count h x
    have hK : K x = (trialRepair E x : ℝ) := by
      change ((oddTriangleSet E x).card : ℝ) = _
      rw [hk]
    cases hz : trialRepair E x with
    | zero => simp [budgetSuccess_zero _ _ hsum, hK, hz]
    | succ k =>
      cases k with
      | zero => simp [budgetSuccess_one q hsum, hK, hz]
      | succ k =>
        have hk₂ : 2 ≤ K x := by
          change (2 : ℝ) ≤ ((oddTriangleSet E x).card : ℝ)
          exact_mod_cast (show 2 ≤ (oddTriangleSet E x).card by omega)
        have hk' : 1 ≤ K x - 1 := by linarith
        have hh := mul_le_mul hk₂ hk' zero_le_one (by positivity)
        have hl := mul_le_mul_of_nonneg_left hk₂ (hq 0)
        have hr := mul_le_mul_of_nonneg_left hh (show 0 ≤ (1-q 0)/2 by linarith)
        have hzero : 1 - q 0 * K x - (1-q 0)/2 * (K x * (K x - 1)) ≤ 0 := by
          linarith [hq 0]
        exact hzero.trans (budgetSuccess_nonneg _ _ hq _)
  calc
    _ = ∑ x : Trial V, (trialMass x - q 0 * (K x * trialMass x) -
      ((1-q 0)/2) * (K x * (K x - 1) * trialMass x)) := by
      rw [Nat.cast_choose_two, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, trialMass_sum, h₁, h₂]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      calc
        _ = trialMass x * (1-q 0 * K x - (1-q 0)/2 * (K x * (K x-1))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (comparison x) (trialMass_nonneg x)

theorem excess_triangles_general_multibit_gap (hE : IsTournament E) {E' : V → V → Prop}
    {m : ℕ} (hmod : ModularTournament E' m) (hm : 1 ≤ m)
    (ht : m + 1 ≤ (directedTriangles E).card)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1)
    (hzero : (m.choose 2 : ℝ) * triangleOddProbability V /
        (1 - m * triangleOddProbability V) < q 0) :
    let p := triangleOddProbability V
    let gap := q 0 * p * (1 - m * p) - (m.choose 2 : ℝ) * p ^ 2
    0 < gap ∧ gap ≤ operationalSuccess E' q - operationalSuccess E q := by
  intro p gap
  have hn := (modularTournament_scc_depth hmod).1
  have hp := triangleOddProbability_pos (V := V)
  have hn' : 3 * (m : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hposm : (0 : ℝ) < m := by exact_mod_cast hm
  have hcard₁ : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hden : 0 < 1 - m * p := by
    apply sub_pos.mpr
    change (m : ℝ) * (1 / (2 * (Fintype.card V : ℝ)^3)) < 1
    rw [mul_one_div, div_lt_one (by positivity)]
    have hsq := pow_le_pow_left₀ zero_le_one hcard₁ 2
    have hmul := mul_le_mul_of_nonneg_right hsq (show (0 : ℝ) ≤ Fintype.card V by positivity)
    norm_num at hmul
    nlinarith
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq ht
  have hu := operationalSuccess_triangle_union_bound hE q hq hsum s hs
  rw [hc] at hu
  push_cast at hu
  have hl := modular_budget_lower hmod q hq hsum
  refine ⟨?_, ?_⟩
  · have hh := (div_lt_iff₀ hden).mp hzero
    have hh' := mul_lt_mul_of_pos_right hh hp
    change 0 < q 0 * p * (1 - m * p) - (m.choose 2 : ℝ) * p ^ 2
    nlinarith
  · change q 0 * p * (1 - m * p) - (m.choose 2 : ℝ) * p ^ 2 ≤ _
    rw [Nat.cast_choose_two] at hl ⊢
    change operationalSuccess E q ≤ 1 - q 0 * ((↑m + 1) * p -
      (↑m + 1) * (↑m + 1 - 1) / 2 * p^2) at hu
    change 1 - q 0 * (↑m * p) - (1 - q 0) * (↑m * (↑m - 1) / 2 * p^2) ≤
      operationalSuccess E' q at hl
    linarith

/-! ## Posterior selection for a fixed memory demand -/

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem hasMultiBitMemory_mono {k m : ℕ} (hkm : k ≤ m)
    (h : HasMultiBitMemory E m) : HasMultiBitMemory E k := by
  obtain ⟨F,hF,⟨e⟩⟩ := h
  let extend (b : Fin k → Bool) (i : Fin m) :=
    if hi : i.val < k then b ⟨i.val, hi⟩ else false
  refine ⟨F,hF,⟨⟨e ∘ extend, e.injective.comp ?_⟩⟩⟩
  intro b c he
  funext i
  simpa [extend, i.isLt] using congrFun he (Fin.castLE hkm i)

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem one_bit_memory_iff_bistable : HasMultiBitMemory E 1 ↔ HasBistableMemory E := by
  constructor
  · rintro ⟨F,hF,⟨e⟩⟩
    let x := e (fun _ => false)
    let y := e (fun _ => true)
    refine ⟨F,hF,x.val,y.val,?_,x.property,y.property⟩
    intro h
    have he := e.injective (Subtype.ext h)
    exact Bool.noConfusion (congrFun he 0)
  · rintro ⟨F,hF,x,y,hne,hx,hy⟩
    let e (b : Fin 1 → Bool) : {x // IsFixedPoint F x} :=
      if b 0 then ⟨y,hy⟩ else ⟨x,hx⟩
    refine ⟨F,hF,⟨⟨e, ?_⟩⟩⟩
    intro b c he
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rcases Bool.eq_false_or_eq_true (b 0) with hb | hb <;>
      rcases Bool.eq_false_or_eq_true (c 0) with hc | hc <;> simp [e,hb,hc] at he ⊢
    · exact hne he.symm
    · exact hne he

noncomputable def multiBitSuccess (E : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ) (m : ℕ) (lam : ℝ) : ℝ := by
  classical
  exact operationalSuccess E q * (if HasMultiBitMemory E m then 1 else 1 - lam)

noncomputable def gradedMemorySuccess (E : V → V → Prop)
    (q : Fin (Fintype.card V + 1) → ℝ) {M : ℕ} (lam : Fin M → ℝ) : ℝ := by
  classical
  exact operationalSuccess E q *
    ∏ k, if HasMultiBitMemory E (k.val + 1) then 1 else 1 - lam k

open scoped Classical in
/-- Strict maximum on a finite class yields a geometric posterior deficit. -/
theorem finite_strict_class_selection {W : Type*} [Fintype W] (μ score : W → ℝ)
    (good : W → Prop) [DecidablePred good] (hμ : ∀ w, 0 ≤ μ w)
    (hp : ∀ w, 0 ≤ score w) (hG : 0 < priorMass μ good)
    (s : ℝ) (hs : 0 < s) (hgood : ∀ w, good w → score w = s)
    (hbad : ∀ w, ¬ good w → score w < s) :
    Tendsto (worldPosterior μ score good) atTop (nhds 1) ∧
      ∃ r, 0 ≤ r ∧ r < s ∧ (∀ w, ¬good w → score w ≤ r) ∧
        ∀ N, 1 - worldPosterior μ score good N ≤
          (priorMass μ (fun w => ¬ good w) / priorMass μ good) * (r / s) ^ N := by
  classical
  let losers := Finset.univ.filter (fun w => ¬good w)
  obtain ⟨r,hr0,hr,hl⟩ : ∃ r, 0 ≤ r ∧ r < s ∧ ∀ w, ¬good w → score w ≤ r := by
    by_cases hne : losers.Nonempty
    · let r := losers.sup' hne score
      obtain ⟨w,_,hw⟩ := Finset.exists_mem_eq_sup' hne score
      have hr0 : 0 ≤ r := by
        change 0 ≤ losers.sup' hne score
        rw [hw]
        exact hp w
      refine ⟨r, hr0, (Finset.sup'_lt_iff hne).mpr ?_, fun v hv => ?_⟩
      · exact fun v hv => hbad v (Finset.mem_filter.mp hv).2
      · exact Finset.le_sup' score (Finset.mem_filter.mpr ⟨Finset.mem_univ v,hv⟩)
    · refine ⟨0, le_rfl, hs, fun v hv => ?_⟩
      exact (hne ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v,hv⟩⟩).elim
  have hge := fun w hw => (hgood w hw).ge
  exact ⟨worldPosterior_tendsto_one μ score good hμ hp hG s r hs hr0 hr hge hl,
    r, hr0, hr, hl, fun N => (worldPosterior_robust_deficit μ score good hμ hp hG s r hs hge hl N).2⟩

private theorem selectedMass_constant_score {W : Type*} [Fintype W]
    (μ score : W → ℝ) (good : W → Prop) [DecidablePred good]
    (s : ℝ) (h : ∀ w, good w → score w = s) (N : ℕ) :
    selectedMass μ score good N = priorMass μ good * s ^ N := by
  unfold selectedMass priorMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : good w <;> simp [hw, h w]

private theorem noisyLikelihood_pos {s η : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hη : 0 ≤ η) (N : ℕ) : 0 < noisyLikelihood s η N := by
  classical
  rw [noisyLikelihood_eq_binomial_sum]
  let term (k : ℕ) := if (k : ℝ) ≤ η * N then
    (N.choose k : ℝ) * ((1-s)^k * s^(N-k)) else 0
  have hz : term 0 = s^N := by
    have hηN : 0 ≤ η * (N : ℝ) := by positivity
    simp [term,hηN]
  have hn (k : ℕ) (_ : k ∈ Finset.range (N+1)) : 0 ≤ term k := by
    unfold term
    split_ifs
    · exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (sub_nonneg.mpr hs₁) _)
        (pow_nonneg hs.le _))
    · exact le_rfl
  exact ((pow_pos hs N).trans_eq hz.symm).trans_le
    (Finset.single_le_sum hn (Finset.mem_range.mpr (Nat.zero_lt_succ _)))

private theorem noisyLikelihood_complement_bound {s η : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (N : ℕ) : 1 - noisyLikelihood s η N ≤ noisyLikelihood (1-s) (1-η) N := by
  classical
  let w := fun x : Fin N → Bool => productMass (fun _ => bernoulliFailureMass s) x
  have hsum : ∑ x, w x = 1 := by
    apply productMass_sum
    intro _
    simp [Fintype.sum_bool, bernoulliFailureMass]
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    ⟨fun x i => !x i, fun x i => !x i, fun x => by simp, fun x => by simp⟩
  have hcount (x : Fin N → Bool) : failureCount (e x) = (N : ℝ) - failureCount x := by
    unfold failureCount
    have he (i : Fin N) : (if e x i then (1 : ℝ) else 0) = 1 - if x i then 1 else 0 := by
      cases hx : x i <;> simp [e,hx]
    simp_rw [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hmass (x : Fin N → Bool) :
      productMass (fun _ => bernoulliFailureMass (1-s)) (e x) = w x := by
    unfold w productMass
    apply Finset.prod_congr rfl
    intro i _
    cases hx : x i <;> simp [e,hx,bernoulliFailureMass]
  have hsplit : 1 - noisyLikelihood s η N =
      ∑ x, (w x - if failureCount x ≤ η * N then w x else 0) := by
    unfold noisyLikelihood
    rw [← hsum, ← Finset.sum_sub_distrib]
  rw [hsplit]
  let g (x : Fin N → Bool) := if failureCount x ≤ (1-η) * N then
    productMass (fun _ => bernoulliFailureMass (1-s)) x else 0
  change _ ≤ ∑ x, g x
  rw [← e.sum_comp g]
  apply Finset.sum_le_sum
  intro x _
  unfold g
  rw [hcount, hmass]
  by_cases hx : failureCount x ≤ η * N
  · rw [if_pos hx, sub_self]
    split_ifs
    · apply productMass_nonneg
      intro i b
      cases b <;> simp [bernoulliFailureMass, hs, sub_nonneg.mpr hs₁]
    · exact le_rfl
  · have hle : (N : ℝ) - failureCount x ≤ (1-η) * N := by
      linarith [lt_of_not_ge hx]
    rw [if_neg hx, if_pos hle, sub_zero]

private theorem noisyLikelihood_loser_ratio {t s η : ℝ}
    (ht : 0 ≤ t) (hts : t < s) (hs : s ≤ 1) (hη : 0 ≤ η) (hcut : η < 1-t) :
    Tendsto (fun N : ℕ => noisyLikelihood t η N / noisyLikelihood s η N) atTop (nhds 0) := by
  have hs₀ := ht.trans_lt hts
  have hn (N : ℕ) : 0 ≤ noisyLikelihood t η N / noisyLikelihood s η N :=
    div_nonneg (noisyLikelihood_nonneg ht (hts.le.trans hs) N)
      (noisyLikelihood_pos hs₀ hs hη N).le
  by_cases htol : 1 - s < η
  · have hsmall {a δ b : ℝ} (ha : 0 ≤ a) (hδ : a ≤ 1-δ)
        (hb : 0 ≤ b) (hbd : b < δ) :
        Tendsto (fun N : ℕ => noisyLikelihood a b N) atTop (nhds 0) := by
      have hd : 0 < δ := hb.trans_lt hbd
      let C := (δ-b)^2/(4*δ)
      have hC : 0 < C := div_pos (sq_pos_of_pos (sub_pos.mpr hbd)) (by positivity)
      have hbound : Tendsto (fun N : ℕ => Real.exp (-C * N)) atTop (nhds 0) := by
        have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-C)).le
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hC))
        simpa only [← Real.exp_nat_mul, mul_comm (-(C))] using hpow
      exact squeeze_zero (fun N => noisyLikelihood_nonneg ha (by linarith) N)
        (fun N => noisyLikelihood_exponential ha hδ hb hbd N) hbound
    have htδ : t ≤ 1 - (1-t) := by linarith
    have htlim := hsmall ht htδ hη hcut
    have hcompl := hsmall (sub_nonneg.mpr hs) (le_refl (1-s))
      (show 0 ≤ 1-η by linarith) (show 1-η < s by linarith)
    have hdef : Tendsto (fun N => 1 - noisyLikelihood s η N) atTop (nhds 0) := by
      apply squeeze_zero _ (fun N => noisyLikelihood_complement_bound hs₀.le hs N) hcompl
      intro N
      unfold noisyLikelihood
      rw [← productMass_sum (fun (_ : Fin N) => bernoulliFailureMass s)
        (fun _ => by simp [Fintype.sum_bool, bernoulliFailureMass]), ← Finset.sum_sub_distrib]
      apply Finset.sum_nonneg
      intro x _
      split_ifs
      · simp
      · rw [sub_zero]
        apply productMass_nonneg
        intro _ b
        cases b <;> simp [bernoulliFailureMass, hs₀.le, sub_nonneg.mpr hs]
    have htarget : Tendsto (fun N => noisyLikelihood s η N) atTop (nhds 1) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).sub hdef using 1
      · funext N
        ring
      · norm_num
    simpa using htlim.div htarget one_ne_zero
  · have hηs : η ≤ 1-s := le_of_not_gt htol
    by_cases hs' : s = 1
    · subst s
      have hη0 : η = 0 := le_antisymm (by simpa using hηs) hη
      subst η
      have he (N : ℕ) : noisyLikelihood t 0 N = t ^ N := by
        rw [noisyLikelihood_eq_binomial_sum, Finset.sum_eq_single 0]
        · simp
        · intro k _ hk
          simp [hk]
        · simp
      simp_rw [he, noisyLikelihood_perfect (by norm_num : (0 : ℝ) ≤ 0), div_one]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one ht hts
    · have hs' : s < 1 := lt_of_le_of_ne hs hs'
      by_cases ht0 : t = 0
      · subst t
        have he {N : ℕ} (hN : 0 < N) : noisyLikelihood 0 η N = 0 := by
          rw [noisyLikelihood_eq_binomial_sum]
          apply Finset.sum_eq_zero
          intro k hk
          split_ifs with hkη
          · have hn : (0 : ℝ) < N := by exact_mod_cast hN
            have hηlt : η * (N : ℝ) < N := by
              nlinarith [mul_pos hn (show 0 < 1-η by linarith)]
            have hk' : k < N := by exact_mod_cast (hkη.trans_lt hηlt)
            simp [Nat.sub_ne_zero_of_lt hk']
          · rfl
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
        simp [he (by omega : 0 < N)]
      · have ht₀ : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        let u := (1-t)/(1-s)
        let v := t/s
        have hu : 1 < u := (one_lt_div (sub_pos.mpr hs')).mpr (by linarith)
        have hv₀ : 0 < v := div_pos ht₀ hs₀
        have hv : v < 1 := (div_lt_one hs₀).mpr hts
        have hu₀ := zero_lt_one.trans hu
        let L := (1-s) * Real.log u + s * Real.log v
        have hL : L < 0 := by
          have hu' := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hu₀ hu.ne')
            (sub_pos.mpr hs')
          have hv' := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hv₀ hv.ne) hs₀
          have he : (1-s)*(u-1) + s*(v-1) = 0 := by
            dsimp [u,v]
            field_simp [(sub_pos.mpr hs').ne', hs₀.ne']
            <;> ring
          dsimp [L]
          linarith
        have hterm (N k : ℕ) (hk : k ≤ N) (hkη : (k : ℝ) ≤ η*N) :
            (1-t)^k * t^(N-k) ≤
              ((1-s)^k * s^(N-k)) * Real.exp L ^ N := by
          have hNK : ((N-k : ℕ) : ℝ) = N-k := Nat.cast_sub hk
          have hKN : (k : ℝ) ≤ (1-s)*N :=
            hkη.trans (mul_le_mul_of_nonneg_right hηs (by positivity))
          have hlog : (k : ℝ)*Real.log u + ((N-k : ℕ) : ℝ)*Real.log v ≤ (N : ℝ)*L := by
            rw [hNK]
            have hsign : 0 ≤ Real.log u - Real.log v := by
              linarith [Real.log_pos hu, Real.log_neg hv₀ hv]
            have hg := mul_le_mul_of_nonneg_right hKN hsign
            dsimp [L]
            linarith
          have hpow : u^k * v^(N-k) ≤ Real.exp L ^ N := by
            have hh := Real.exp_le_exp.mpr hlog
            simpa only [Real.exp_add, Real.exp_nat_mul, Real.exp_log hu₀, Real.exp_log hv₀] using hh
          have hh := mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (pow_nonneg (sub_nonneg.mpr hs) k) (pow_nonneg hs₀.le (N-k)))
          have hu' : (1-s) * u = 1-t := by
            exact mul_div_cancel₀ _ (sub_pos.mpr hs').ne'
          have hv' : s * v = t := by
            exact mul_div_cancel₀ _ hs₀.ne'
          calc
            _ = ((1-s)*u)^k * (s*v)^(N-k) := by rw [hu', hv']
            _ = (1-s)^k * s^(N-k) * (u^k * v^(N-k)) := by simp only [mul_pow]; ring
            _ ≤ _ := hh
        apply squeeze_zero hn _ (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos L).le
          (Real.exp_lt_one_iff.mpr hL))
        intro N
        apply (div_le_iff₀ (noisyLikelihood_pos hs₀ hs hη N)).mpr
        rw [mul_comm, noisyLikelihood_eq_binomial_sum, noisyLikelihood_eq_binomial_sum, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k hk
        by_cases h : (k : ℝ) ≤ η*N
        · simp only [if_pos h]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hterm N k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) h)
            (by positivity)
        · simp [h]

open scoped Classical in
/-- Tolerance below the losing failure probabilities preserves selection,
including when the winning score is strictly below one. -/
theorem noisy_strict_class_selection {W : Type*} [Fintype W] (μ score : W → ℝ)
    (good : W → Prop) [DecidablePred good] (_hμ : ∀ w, 0 ≤ μ w)
    (hp : ∀ w, 0 ≤ score w) (hG : 0 < priorMass μ good)
    (s η : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (hη : 0 ≤ η)
    (hgood : ∀ w, good w → score w = s)
    (hbad : ∀ w, ¬good w → score w < s ∧ η < 1-score w) :
    Tendsto (fun N : ℕ => noisyPosterior μ score good η N) atTop (nhds 1) := by
  classical
  let ratio (N : ℕ) (w : W) := noisyLikelihood (score w) η N / noisyLikelihood s η N
  have hratio (w : W) : Tendsto (fun N => ratio N w) atTop (nhds (if good w then 1 else 0)) := by
    by_cases hw : good w
    · simp only [if_pos hw]
      have he (N : ℕ) : ratio N w = 1 := by
        simp only [ratio, hgood w hw, div_self (noisyLikelihood_pos hs hs₁ hη N).ne']
      simp_rw [he]
      exact tendsto_const_nhds
    · simpa only [if_neg hw] using
        noisyLikelihood_loser_ratio (hp w) (hbad w hw).1 hs₁ hη (hbad w hw).2
  have hden : Tendsto (fun N => ∑ w, μ w * ratio N w) atTop (nhds (priorMass μ good)) := by
    have hh := tendsto_finset_sum (Finset.univ : Finset W)
      (fun w _ => (hratio w).const_mul (μ w))
    convert hh using 1
    unfold priorMass
    apply congrArg
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : good w <;> simp [hw]
  have hex (N : ℕ) : noisyPosterior μ score good η N =
      priorMass μ good / ∑ w, μ w * ratio N w := by
    let L := noisyLikelihood s η N
    have hl : L ≠ 0 := (noisyLikelihood_pos hs hs₁ hη N).ne'
    unfold noisyPosterior worldPosterior worldEvidence
    rw [selectedMass_constant_score _ _ _ L (fun w hw => congrArg
      (fun t => noisyLikelihood t η N) (hgood w hw)), pow_one]
    simp only [pow_one]
    have he : (∑ w, μ w * noisyLikelihood (score w) η N) =
        (∑ w, μ w * ratio N w) * L := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      rw [mul_assoc]
      congr 1
      exact (div_mul_cancel₀ _ hl).symm
    rw [he, mul_div_mul_right _ _ hl]
  simp_rw [hex]
  simpa only [div_self hG.ne'] using (tendsto_const_nhds.div hden hG.ne' :
    Tendsto (fun N => priorMass μ good / ∑ w, μ w * ratio N w) atTop
      (nhds (priorMass μ good / priorMass μ good)))

open scoped Classical in
/-- Concentration, a geometric deficit bound, and persistence under failures. -/
structure SelectedPhase {W : Type*} [Fintype W] (μ score : W → ℝ)
    (good : W → Prop) [DecidablePred good] (s : ℝ) : Prop where
  strict : Tendsto (worldPosterior μ score good) atTop (nhds 1)
  separation : ∃ r, 0 ≤ r ∧ r < s ∧ (∀ w, ¬good w → score w ≤ r) ∧
    (∀ N, 1 - worldPosterior μ score good N ≤
      (priorMass μ (fun w => ¬ good w) / priorMass μ good) * (r / s) ^ N) ∧
    (∀ η, 0 ≤ η → η < 1-r →
      Tendsto (fun N => noisyPosterior μ score good η N) atTop (nhds 1))

private theorem selected_phase {W : Type*} [Fintype W]
    (μ score : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) (hp : ∀ w, 0 ≤ score w) (hp₁ : ∀ w, score w ≤ 1)
    (hG : 0 < priorMass μ good) (s : ℝ) (hs : 0 < s)
    (hgood : ∀ w, good w → score w = s) (hbad : ∀ w, ¬good w → score w < s) :
    SelectedPhase μ score good s := by
  classical
  obtain ⟨ht,r,hr₀,hr,hlose,hdef⟩ :=
    finite_strict_class_selection μ score good hμ hp hG s hs hgood hbad
  have hw : ∃ w, good w := by
    by_contra! hn
    simp [priorMass, hn] at hG
  obtain ⟨w,hw⟩ := hw
  have hs₁ : s ≤ 1 := (hgood w hw) ▸ hp₁ w
  refine ⟨ht,r,hr₀,hr,hlose,hdef,fun η hη ht => ?_⟩
  exact noisy_strict_class_selection μ score good hμ hp hG s η hs hs₁ hη hgood
    (fun v hv => ⟨(hlose v hv).trans_lt hr, ht.trans_le (sub_le_sub_left (hlose v hv) 1)⟩)

open scoped Classical in
/-- Conclusions of the finite two-class transition, including the finite-episode
mass ratio at coexistence. -/
def TwoClassPhase {W : Type*} [Fintype W] (μ score : W → ℝ)
    (D H : W → Prop) [DecidablePred D] [DecidablePred H] (a s : ℝ) : Prop :=
  (s < a → SelectedPhase μ score D a) ∧
  (a = s → SelectedPhase μ score (fun w => D w ∨ H w) s ∧
    ∀ N, selectedMass μ score D N / selectedMass μ score H N =
      priorMass μ D / priorMass μ H) ∧
  (a < s → SelectedPhase μ score H s)

private theorem two_class_phase {W : Type*} [Fintype W] (μ score : W → ℝ)
    (D H : W → Prop) [DecidablePred D] [DecidablePred H]
    (hμ : ∀ w, 0 ≤ μ w) (hp : ∀ w, 0 ≤ score w) (hp₁ : ∀ w, score w ≤ 1)
    (hD : 0 < priorMass μ D) (hH : 0 < priorMass μ H)
    (a s : ℝ) (hs : 0 < s)
    (hdag : ∀ w, D w → score w = a) (hmod : ∀ w, H w → score w = s)
    (hother : ∀ w, ¬D w → ¬H w → score w < max a s) :
    TwoClassPhase μ score D H a s := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    apply selected_phase μ score D hμ hp hp₁ hD a (hs.trans ha) hdag
    intro w hd
    by_cases hm : H w
    · simpa [hmod w hm] using ha
    · simpa [max_eq_left ha.le] using hother w hd hm
  · intro he
    have hu : 0 < priorMass μ (fun w => D w ∨ H w) := by
      apply hD.trans_le
      apply Finset.sum_le_sum
      intro w _
      by_cases hd : D w
      · simp [hd]
      · by_cases hm : H w <;> simp [hd,hm,hμ w]
    refine ⟨selected_phase μ score _ hμ hp hp₁ hu s hs ?_ ?_, ?_⟩
    · intro w hw
      exact hw.elim (fun hd => (hdag w hd).trans he) (hmod w)
    · intro w hw
      simpa [he] using hother w (fun hd => hw (Or.inl hd)) (fun hm => hw (Or.inr hm))
    · intro N
      rw [selectedMass_constant_score μ score D s (fun w hw => (hdag w hw).trans he),
        selectedMass_constant_score μ score H s hmod,
        mul_div_mul_right _ _ (pow_pos hs N).ne']
  · intro ha
    apply selected_phase μ score H hμ hp hp₁ hH s hs hmod
    intro w hm
    by_cases hd : D w
    · simpa [hdag w hd] using ha
    · simpa [max_eq_right ha.le] using hother w hd hm

private theorem memory_strength_phase {W : Type*} [Fintype W] (world : W → V → V → Prop)
    (hE : ∀ w, IsTournament (world w)) (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (m : ℕ) (hm : 1 ≤ m)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (hq0 : 0 < q 0)
    (lam s : ℝ) (hl : 0 ≤ lam) (hl₁ : lam ≤ 1) (hs : 0 < s)
    [DecidablePred (fun w => DAG (world w))] [DecidablePred (fun w => ModularTournament (world w) m)]
    (hD : 0 < priorMass μ (fun w => DAG (world w)))
    (hH : 0 < priorMass μ (fun w => ModularTournament (world w) m))
    (hmod : ∀ w, ModularTournament (world w) m → operationalSuccess (world w) q = s)
    (hexcess : ∀ w, m + 1 ≤ (directedTriangles (world w)).card → operationalSuccess (world w) q < s) :
    TwoClassPhase μ (fun w => multiBitSuccess (world w) q m lam)
      (fun w => DAG (world w)) (fun w => ModularTournament (world w) m) (1 - lam) s := by
  classical
  apply two_class_phase μ _ _ _ hμ ?_ ?_ hD hH _ _ hs ?_ ?_ ?_
  · intro w
    unfold multiBitSuccess
    split_ifs
    · simpa using operationalSuccess_nonneg (world w) q hq
    · exact mul_nonneg (operationalSuccess_nonneg (world w) q hq) (sub_nonneg.mpr hl₁)
  · intro w
    have h₁ := operationalSuccess_le_one (world w) q hq hsum
    have h₀ := operationalSuccess_nonneg (world w) q hq
    unfold multiBitSuccess
    split_ifs
    · simpa using h₁
    · exact (mul_le_of_le_one_right h₀ (sub_le_self 1 hl)).trans h₁
  · intro w hd
    have hno : ¬HasMultiBitMemory (world w) m := by
      intro h
      have hf : IsFeedbackVertexSet (world w) (∅ : Finset V) := by
        simpa [IsFeedbackVertexSet] using hd
      have := multibit_memory_requires_fvs h hf
      simp at this
      omega
    simp [multiBitSuccess, hno, operationalSuccess_dag _ hd q hsum]
  · intro w hw
    simp [multiBitSuccess, modularTournament_has_multibit_memory hw, hmod w hw]
  · intro w hd ht
    by_cases hm' : HasMultiBitMemory (world w) m
    · have hmin := min_triangles_rigidity (hE w)
        (fun S hS => multibit_memory_requires_fvs hm' hS)
      have hcard : m + 1 ≤ (directedTriangles (world w)).card := by
        have hne : (directedTriangles (world w)).card ≠ m := fun hc => ht (hmin.2.mp hc)
        exact Nat.succ_le_of_lt (lt_of_le_of_ne hmin.1 hne.symm)
      exact (by simpa [multiBitSuccess, hm'] using hexcess w hcard :
        multiBitSuccess (world w) q m lam < s).trans_le (le_max_right _ _)
    · rw [multiBitSuccess, if_neg hm']
      by_cases he : lam = 1
      · simpa [he] using hs.trans_le (le_max_right (1 - lam) s)
      · have hop : operationalSuccess (world w) q < 1 := by
          apply (operationalSuccess_non_dag_bound _ (hE w).1 hd q hq hsum).trans_lt
          have hh : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
          have hp : 0 < q 0 / (2 * (Fintype.card V : ℝ)) ^ Fintype.card V := by positivity
          linarith
        have hlt : operationalSuccess (world w) q * (1 - lam) < 1 - lam := by
          simpa only [one_mul] using mul_lt_mul_of_pos_right hop
            (sub_pos.mpr (lt_of_le_of_ne hl₁ he))
        exact hlt.trans_le (le_max_left _ _)

open scoped Classical in
theorem zero_budget_memory_phase_transition {W : Type*} [Fintype W]
    (world : W → V → V → Prop) (hE : ∀ w, IsTournament (world w))
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (hq0 : 0 < q 0)
    (lam : ℝ) (hl : 0 ≤ lam) (hl₁ : lam ≤ 1)
    (hD : 0 < priorMass μ (fun w => DAG (world w)))
    (hH : 0 < priorMass μ (fun w => ModularTournament (world w) 1)) :
    TwoClassPhase μ (fun w => hierarchicalSuccess (world w) q lam)
      (fun w => DAG (world w)) (fun w => ModularTournament (world w) 1)
      (1 - lam) (1 - q 0 * triangleOddProbability V) := by
  classical
  have hq₁ : q 0 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun b _ => hq b) (Finset.mem_univ 0)
  have hp := triangleOddProbability_pos (V := V)
  have hs : 0 < 1 - q 0 * triangleOddProbability V := by
    have := mul_le_mul_of_nonneg_right hq₁ hp.le
    linarith [triangleOddProbability_lt_one (V := V)]
  have h := memory_strength_phase world hE μ hμ 1 (by decide) q hq hsum hq0 lam _ hl hl₁ hs hD hH
    (fun w hw => single_triangle_modular_exact_success hw q hsum) (fun w hc =>
      let g := excess_triangles_general_budget_gap (hE w) q hq hsum hq0 hc
      g.1.trans_lt g.2)
  simpa only [multiBitSuccess, hierarchicalSuccess, one_bit_memory_iff_bistable] using h

open scoped Classical in
theorem multimodule_zero_budget_phase_transition {W : Type*} [Fintype W]
    (world : W → V → V → Prop) (hE : ∀ w, IsTournament (world w))
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (m : ℕ) (hm : 1 ≤ m) (hn : 3 * m ≤ Fintype.card V)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (hq0 : q 0 = 1)
    (lam : ℝ) (hl : 0 ≤ lam) (hl₁ : lam ≤ 1)
    (hD : 0 < priorMass μ (fun w => DAG (world w)))
    (hH : 0 < priorMass μ (fun w => ModularTournament (world w) m)) :
    TwoClassPhase μ (fun w => multiBitSuccess (world w) q m lam)
      (fun w => DAG (world w)) (fun w => ModularTournament (world w) m)
      (1 - lam) ((1 - triangleOddProbability V)^m) := by
  classical
  have hs := pow_pos (sub_pos.mpr (triangleOddProbability_lt_one (V := V))) m
  apply memory_strength_phase world hE μ hμ m hm q hq hsum (by simp [hq0])
    lam _ hl hl₁ hs hD hH
  · exact fun _ hw => modularTournament_zero_budget_success hw q hq hsum hq0
  · intro w hw
    obtain ⟨h₁,h₂,h₃⟩ := excess_triangles_zero_budget_gap (hE w) q hq hsum hq0 hm hn hw
    linarith

open scoped Classical in
theorem multimodule_general_budget_phase_transition {W : Type*} [Fintype W]
    (world : W → V → V → Prop) (hE : ∀ w, IsTournament (world w))
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (m : ℕ) (hm : 1 ≤ m)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1)
    (hq0 : 0 < q 0)
    (hzero : (m.choose 2 : ℝ) * triangleOddProbability V /
      (1 - m * triangleOddProbability V) < q 0)
    (lam : ℝ) (hl : 0 ≤ lam) (hl₁ : lam ≤ 1)
    (hD : 0 < priorMass μ (fun w => DAG (world w)))
    (hH : 0 < priorMass μ (fun w => ModularTournament (world w) m)) :
    TwoClassPhase μ (fun w => multiBitSuccess (world w) q m lam)
      (fun w => DAG (world w)) (fun w => ModularTournament (world w) m)
      (1 - lam) (modularBudgetScore V q m) := by
  classical
  have hworld : ∃ w, ModularTournament (world w) m := by
    by_contra! hn
    simp [priorMass, hn] at hH
  obtain ⟨w,hw⟩ := hworld
  have hs : 0 < modularBudgetScore V q m := by
    rw [← modularTournament_exact_budget_success hw q]
    have hle : trialEventMass (fun x => trialRepair (world w) x = 0) ≤
        operationalSuccess (world w) q := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hz : trialRepair (world w) x = 0
      · simp [hz, budgetSuccess_zero _ _ hsum]
      · simp [hz, mul_nonneg (trialMass_nonneg x) (budgetSuccess_nonneg _ _ hq _)]
    rw [modular_no_odd_mass hw] at hle
    exact (pow_pos (sub_pos.mpr (triangleOddProbability_lt_one (V := V))) m).trans_le hle
  apply memory_strength_phase world hE μ hμ m hm q hq hsum hq0 lam _ hl hl₁ hs hD hH
  · exact fun _ ht => modularTournament_exact_budget_success ht q
  · intro u hu
    have hg := excess_triangles_general_multibit_gap (hE u) hw hm hu q hq hsum hzero
    dsimp at hg
    rw [← modularTournament_exact_budget_success hw q]
    exact sub_pos.mp (hg.1.trans_le hg.2)

/-! ## Graded memory demand -/

private noncomputable def gradedPenalty {M : ℕ} (lam : Fin M → ℝ) (r : ℕ) : ℝ :=
  ∏ k : Fin M, if r ≤ k.val then 1 - lam k else 1

noncomputable def gradedModularScore {M : ℕ} (p : ℝ) (lam : Fin M → ℝ) (r : ℕ) : ℝ :=
  (1 - p)^r * gradedPenalty lam r

private theorem gradedPenalty_nonneg {M : ℕ} {lam : Fin M → ℝ}
    (hl : ∀ k, lam k ≤ 1) (r : ℕ) : 0 ≤ gradedPenalty lam r := by
  apply Finset.prod_nonneg
  intro k _
  split_ifs
  · exact sub_nonneg.mpr (hl k)
  · norm_num

private theorem gradedPenalty_pos {M : ℕ} {lam : Fin M → ℝ} {r : ℕ}
    (hl : ∀ k, r ≤ k.val → lam k < 1) : 0 < gradedPenalty lam r := by
  apply Finset.prod_pos
  intro k _
  split_ifs with h
  · exact sub_pos.mpr (hl k h)
  · norm_num

private theorem gradedModularScore_step {M r : ℕ} (hr : r < M) (p : ℝ) (lam : Fin M → ℝ) :
    gradedModularScore p lam (r + 1) - gradedModularScore p lam r =
      (lam ⟨r,hr⟩ - p) * ((1-p)^r * gradedPenalty lam (r+1)) := by
  let i : Fin M := ⟨r,hr⟩
  let f (j : Fin M) := if r ≤ j.val then 1 - lam j else 1
  let g (j : Fin M) := if r+1 ≤ j.val then 1 - lam j else 1
  have hi : f i = 1 - lam i := by simp [f,i]
  have hg : g i = 1 := by simp [g,i]
  have hrest : (∏ j ∈ Finset.univ.erase i, f j) = ∏ j ∈ Finset.univ.erase i, g j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j.val ≠ r := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have he : r ≤ j.val ↔ r + 1 ≤ j.val := by omega
    simp [f,g,he]
  have hpen : gradedPenalty lam r = (1 - lam i) * gradedPenalty lam (r+1) := by
    change (∏ j, f j) = (1 - lam i) * ∏ j, g j
    rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ g (Finset.mem_univ i), hrest, hi, hg, one_mul]
  unfold gradedModularScore
  rw [hpen, pow_succ]
  ring

private theorem graded_modular_score_max {M m : ℕ} (hm : m ≤ M) {p : ℝ}
    (hp : p < 1) (lam : Fin M → ℝ) (hl : ∀ k, lam k ≤ 1)
    (hhigh : ∀ k, k.val < m → p < lam k) (hlow : ∀ k, m ≤ k.val → lam k < p) :
    0 < gradedModularScore p lam m ∧
      ∀ r ≤ M, r ≠ m → gradedModularScore p lam r < gradedModularScore p lam m := by
  let s := gradedModularScore p lam
  have hpen (r : ℕ) (hr : m ≤ r) : 0 < gradedPenalty lam r :=
    gradedPenalty_pos (fun k hk => (hlow k (hr.trans hk)).trans hp)
  have hbase := sub_pos.mpr hp
  refine ⟨mul_pos (pow_pos hbase _) (hpen m le_rfl), ?_⟩
  have hup (r : ℕ) (hr : r < m) : s r ≤ s (r+1) := by
    have hlt : r < M := hr.trans_le hm
    have h := gradedModularScore_step hlt p lam
    exact sub_nonneg.mp (h ▸ mul_nonneg (sub_nonneg.mpr (hhigh ⟨r,hlt⟩ hr).le)
      (mul_nonneg (pow_nonneg hbase.le _) (gradedPenalty_nonneg hl _)))
  have hdown (r : ℕ) (hlo : m ≤ r) (hr : r < M) : s (r+1) < s r := by
    have h := gradedModularScore_step hr p lam
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr (hlow ⟨r,hr⟩ hlo))
      (mul_pos (pow_pos hbase r) (hpen (r+1) (by omega)))
    exact sub_neg.mp (h ▸ hneg)
  intro r hr hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hidx : m-1 < M := by omega
    have hsucc : m-1+1 = m := by omega
    have hstep := gradedModularScore_step hidx p lam
    rw [hsucc] at hstep
    have hstrict : s (m-1) < s m := by
      apply sub_pos.mp
      rw [show s m - s (m-1) = _ from hstep]
      exact mul_pos (sub_pos.mpr (hhigh ⟨m-1,hidx⟩ (by change m-1 < m; omega)))
        (mul_pos (pow_pos hbase _) (hpen m le_rfl))
    have hle : ∀ j, r ≤ j → j ≤ m-1 → s r ≤ s j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hj ih => exact fun hv => (ih (by omega)).trans (hup _ (by omega))
    exact (hle _ (by omega) le_rfl).trans_lt hstrict
  · have hle : ∀ j, m+1 ≤ j → j ≤ M → s j ≤ s (m+1) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hj ih => exact fun hv => (hdown _ (by omega) (by omega)).le.trans (ih (by omega))
    exact (hle _ (by omega) hr).trans_lt (hdown m le_rfl (by omega))

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private theorem hasMultiBitMemory_zero : HasMultiBitMemory E 0 := by
  let F (_ : V) (_ : V → Bool) := false
  let x (_ : V) := false
  exact ⟨F, fun _ _ _ _ => rfl, ⟨⟨fun _ => ⟨x, fun _ => rfl⟩,
    fun _ _ _ => Subsingleton.elim _ _⟩⟩⟩

omit [Nonempty V] in
private theorem modular_memory_iff {m k : ℕ} (h : ModularTournament E m) :
    HasMultiBitMemory E k ↔ k ≤ m := by
  constructor
  · intro hm
    rw [← h.2.1]
    exact multibit_memory_le_card_directedTriangles h.1 hm
  · intro hk
    exact hasMultiBitMemory_mono hk (modularTournament_has_multibit_memory h)

theorem graded_memory_selects_optimal_modules (hE : IsTournament E)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (hq0 : q 0 = 1)
    {M m : ℕ} (hm : m ≤ M) (hn : 3 * M ≤ Fintype.card V)
    (lam : Fin M → ℝ) (_hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∀ k, lam k ≤ 1)
    (hanti : Antitone lam)
    (hhigh : ∀ hk : 0 < m, triangleOddProbability V < lam ⟨m-1, by omega⟩)
    (hlow : ∀ hk : m < M, lam ⟨m,hk⟩ < triangleOddProbability V) :
    let s := gradedModularScore (triangleOddProbability V) lam m
    0 < s ∧ 0 ≤ gradedMemorySuccess E q lam ∧
      (ModularTournament E m → gradedMemorySuccess E q lam = s) ∧
      (¬ModularTournament E m → gradedMemorySuccess E q lam < s) := by
  classical
  intro s
  let p := triangleOddProbability V
  have hp := triangleOddProbability_lt_one (V := V)
  have hh (k : Fin M) (hk : k.val < m) : p < lam k :=
    (hhigh (by omega)).trans_le (hanti (show k ≤ ⟨m-1, by omega⟩ by
      change k.val ≤ m-1; omega))
  have hl (k : Fin M) (hk : m ≤ k.val) : lam k < p :=
    (hanti (show (⟨m, by have := k.isLt; omega⟩ : Fin M) ≤ k from hk)).trans_lt
      (hlow (by have := k.isLt; omega))
  obtain ⟨hs,hmax⟩ := graded_modular_score_max hm hp lam hl1 hh hl
  refine ⟨hs, ?_, ?_, ?_⟩
  · unfold gradedMemorySuccess
    apply mul_nonneg (operationalSuccess_nonneg _ _ hq)
    apply Finset.prod_nonneg
    intro k _
    split_ifs
    · norm_num
    · exact sub_nonneg.mpr (hl1 k)
  · intro h
    rw [gradedMemorySuccess, modularTournament_zero_budget_success h q hq hsum hq0]
    unfold s gradedModularScore gradedPenalty
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    rw [if_congr (modular_memory_iff h) rfl rfl]
    by_cases hk : m ≤ k.val
    · simp [hk, show ¬k.val + 1 ≤ m by omega]
    · simp [hk, show k.val + 1 ≤ m by omega]
  · intro hno
    let r := Nat.findGreatest (HasMultiBitMemory E) M
    have hr : r ≤ M := Nat.findGreatest_le _
    have hmem : HasMultiBitMemory E r :=
      Nat.findGreatest_spec (Nat.zero_le M) hasMultiBitMemory_zero
    have hcap (k : Fin M) : HasMultiBitMemory E (k.val+1) ↔ k.val+1 ≤ r :=
      ⟨Nat.le_findGreatest k.isLt, fun h => hasMultiBitMemory_mono h hmem⟩
    have hprod : gradedMemorySuccess E q lam = operationalSuccess E q * gradedPenalty lam r := by
      unfold gradedMemorySuccess gradedPenalty
      congr 1
      apply Finset.prod_congr rfl
      intro k _
      rw [if_congr (hcap k) rfl rfl]
      by_cases hk : r ≤ k.val
      · simp [hk, show ¬k.val + 1 ≤ r by omega]
      · simp [hk, show k.val + 1 ≤ r by omega]
    have hop (hnr : ¬ModularTournament E r) :
        operationalSuccess E q < (1-p)^r := by
      by_cases hrz : r = 0
      · have hdag : ¬DAG E := by
          intro hd
          apply hnr
          have ht := (tournament_dag_iff_no_triangles hE).mp hd
          simp [ModularTournament,hE,ht,hrz]
        rw [hrz, pow_zero]
        apply (operationalSuccess_non_dag_bound _ hE.1 hdag q hq hsum).trans_lt
        have hsize : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
        rw [hq0]
        exact sub_lt_self _ (by positivity)
      · have hmin := min_triangles_rigidity hE
          (fun S hS => multibit_memory_requires_fvs hmem hS)
        have hcard : r + 1 ≤ (directedTriangles E).card := by
          have hne : (directedTriangles E).card ≠ r := fun he => hnr (hmin.2.mp he)
          exact Nat.succ_le_of_lt (lt_of_le_of_ne hmin.1 hne.symm)
        have hg := excess_triangles_zero_budget_gap hE q hq hsum hq0
          (by omega : 1 ≤ r) (by omega : 3*r ≤ Fintype.card V) hcard
        dsimp at hg
        exact sub_pos.mp (hg.2.2.trans_le (hg.2.1.trans hg.1))
    have hle : operationalSuccess E q ≤ (1-p)^r := by
      by_cases h : ModularTournament E r
      · exact (modularTournament_zero_budget_success h q hq hsum hq0).le
      · exact (hop h).le
    rw [hprod]
    by_cases he : r = m
    · change _ < gradedModularScore p lam m
      rw [← he]
      apply mul_lt_mul_of_pos_right (hop (he.symm ▸ hno))
      exact gradedPenalty_pos (fun k hk => (hl k (he ▸ hk)).trans hp)
    · exact (mul_le_mul_of_nonneg_right hle (gradedPenalty_nonneg hl1 r)).trans_lt
        (hmax r hr he)

open scoped Classical in
theorem graded_memory_phase_selection {W : Type*} [Fintype W]
    (world : W → V → V → Prop) (hE : ∀ w, IsTournament (world w))
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (q : Fin (Fintype.card V + 1) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hsum : ∑ b, q b = 1) (hq0 : q 0 = 1)
    {M m : ℕ} (hm : m ≤ M) (hn : 3 * M ≤ Fintype.card V)
    (lam : Fin M → ℝ) (hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∀ k, lam k ≤ 1)
    (hanti : Antitone lam)
    (hhigh : ∀ hk : 0 < m, triangleOddProbability V < lam ⟨m-1, by omega⟩)
    (hlow : ∀ hk : m < M, lam ⟨m,hk⟩ < triangleOddProbability V)
    (hpos : 0 < priorMass μ (fun w => ModularTournament (world w) m)) :
    Tendsto (worldPosterior μ (fun w => gradedMemorySuccess (world w) q lam)
      (fun w => ModularTournament (world w) m)) atTop (nhds 1) := by
  classical
  have hg (w : W) := graded_memory_selects_optimal_modules (hE w) q hq hsum hq0 hm hn
    lam hl0 hl1 hanti hhigh hlow
  have hW : Nonempty W := by
    by_contra! he
    haveI : IsEmpty W := not_nonempty_iff.mp he
    simp [priorMass] at hpos
  exact (finite_strict_class_selection μ _ _ hμ (fun w => (hg w).2.1) hpos _
    (hg hW.some).1 (fun w => (hg w).2.2.1) (fun w => (hg w).2.2.2)).1

/-! ## Scaling and recursive coarse graining -/

private theorem tendsto_nat_div_atTop (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => n / d) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun k => ⟨d * k, fun n hn => ?_⟩
  exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hn)

def linearModuleCount (n : ℕ) : ℕ := n / 6

noncomputable def powerModuleCount (c : ℝ) (n : ℕ) : ℕ :=
  min (n / 3) ⌊(2 * c * (n : ℝ) ^ (3 : ℕ)) ^ (1 / 4 : ℝ)⌋₊

theorem scaling_modules_and_depth {c : ℝ} (hc : 0 < c) :
    Tendsto linearModuleCount atTop atTop ∧
    Tendsto (fun n => n - 2 * linearModuleCount n) atTop atTop ∧
    Tendsto (powerModuleCount c) atTop atTop ∧
    Tendsto (fun n => n - 2 * powerModuleCount c n) atTop atTop := by
  have hd := tendsto_nat_div_atTop 3 (by decide)
  have hf : Tendsto (fun n : ℕ => (2 * c * (n : ℝ) ^ (3 : ℕ)) ^ (1 / 4 : ℝ))
      atTop atTop := by
    apply (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    have hpow : Tendsto (fun x : ℝ => x ^ (3 : ℕ)) atTop atTop := by
      simpa only [Real.rpow_natCast] using (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < ((3 : ℕ) : ℝ)))
    exact (hpow.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  have hfloor : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun k => ⟨k, fun x hx => ?_⟩
    exact Nat.le_floor hx
  refine ⟨tendsto_nat_div_atTop 6 (by decide), tendsto_atTop_mono ?_ hd,
    tendsto_atTop_atTop.mpr (fun k => by
      obtain ⟨a, ha⟩ := tendsto_atTop_atTop.mp hd k
      obtain ⟨b, hb⟩ := tendsto_atTop_atTop.mp (hfloor.comp hf) k
      exact ⟨max a b, fun n hn => le_min (ha n ((le_max_left _ _).trans hn))
        (hb n ((le_max_right _ _).trans hn))⟩), tendsto_atTop_mono ?_ hd⟩
  · intro n
    unfold linearModuleCount
    omega
  · intro n
    have h := min_le_left (n / 3) ⌊(2 * c * (n : ℝ) ^ (3 : ℕ)) ^ (1 / 4 : ℝ)⌋₊
    unfold powerModuleCount
    omega

/-- A sequence of freshly assigned tournaments on the current coarse blocks.
The map to the next scale identifies exactly the SCCs of the current relation. -/
structure NestedBlockHierarchy (L : ℕ) where
  edge : (k : Fin L) → Fin (3 ^ (L - k.val)) → Fin (3 ^ (L - k.val)) → Prop
  modular : ∀ k, ModularTournament (edge k) (3 ^ (L - k.val - 1))
  collapse : ∀ k : Fin L, SCCQuotient (edge k) ≃ Fin (3 ^ (L - k.val - 1))

/-- The successive quotients have exactly the types of the next scales. -/
noncomputable def multiscale_nested_hierarchy_depth (L : ℕ) : NestedBlockHierarchy L where
  edge k := @modularTournamentEdge (3 ^ (L - k.val - 1)) (3 ^ (L - k.val))
  modular k := by
    have he : L - k.val = (L - k.val - 1) + 1 := by have := k.isLt; omega
    apply modularTournament_exists
    conv_rhs => rw [he, pow_succ, Nat.mul_comm]
  collapse k := by
    have he : L - k.val = (L - k.val - 1) + 1 := by have := k.isLt; omega
    have hmul : 3 * 3 ^ (L - k.val - 1) = 3 ^ (L - k.val) := by
      conv_rhs => rw [he, pow_succ, Nat.mul_comm]
    have h := (modularTournament_scc_depth (modularTournament_exists _ _ hmul.le)).2
    rw [Fintype.card_fin] at h
    exact Fintype.equivFinOfCardEq (h.trans (by omega))

theorem multiscale_nesting_unbounded :
    Tendsto (fun L : ℕ => 3 ^ L) atTop atTop ∧ Tendsto (fun L : ℕ => L) atTop atTop :=
  ⟨Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide), tendsto_id⟩

/-- At equality this schedule chooses the larger adjacent maximizing count. -/
theorem powerModuleCount_cutoff {c : ℝ} (hc : 0 < c) {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) :
    k ≤ powerModuleCount c n ↔
      k ≤ n / 3 ∧ 1 / (2 * (n : ℝ)^3) ≤ c / (k : ℝ)^4 := by
  let a := 2 * c * (n : ℝ)^3
  let root := a ^ (1/4 : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hr : 0 ≤ root := Real.rpow_nonneg ha _
  have hpow : root ^ (4 : ℕ) = a := by
    simp only [root, ← Real.rpow_natCast _ 4, ← Real.rpow_mul ha]
    norm_num
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  change k ≤ min (n/3) ⌊root⌋₊ ↔ _
  rw [le_min_iff, Nat.le_floor_iff hr]
  constructor
  · rintro ⟨hcap,hroot⟩
    refine ⟨hcap, ?_⟩
    have hp := pow_le_pow_left₀ hk0.le hroot 4
    rw [hpow] at hp
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa [a, mul_assoc, mul_left_comm, mul_comm] using hp
  · rintro ⟨hcap,hmargin⟩
    refine ⟨hcap, ?_⟩
    have hp := (div_le_div_iff₀ (by positivity) (by positivity)).mp hmargin
    have hp' : (k : ℝ)^4 ≤ root ^ (4 : ℕ) := by
      rw [hpow]
      simpa [a, mul_assoc, mul_left_comm, mul_comm] using hp
    exact (pow_le_pow_iff_left₀ hk0.le hr (by decide : (4 : ℕ) ≠ 0)).mp hp'

/-- Collapse vertices to the next scale exactly along their SCC classes. -/
noncomputable def NestedBlockHierarchy.nextBlock {L : ℕ} (H : NestedBlockHierarchy L)
    (k : Fin L) (v : Fin (3 ^ (L-k.val))) : Fin (3 ^ (L-k.val-1)) :=
  H.collapse k (Quotient.mk _ v)

theorem NestedBlockHierarchy.same_nextBlock_iff {L : ℕ} (H : NestedBlockHierarchy L)
    (k : Fin L) (u v : Fin (3 ^ (L-k.val))) :
    H.nextBlock k u = H.nextBlock k v ↔ SameSCC (H.edge k) u v :=
  ⟨fun h => Quotient.exact ((H.collapse k).injective h), fun h => congrArg (H.collapse k) (Quotient.sound h)⟩

theorem NestedBlockHierarchy.nextBlock_surjective {L : ℕ} (H : NestedBlockHierarchy L)
    (k : Fin L) : Function.Surjective (H.nextBlock k) :=
  (H.collapse k).surjective.comp Quotient.mk_surjective


theorem NestedBlockHierarchy.nextBlock_fiber_card {L : ℕ} (H : NestedBlockHierarchy L)
    (k : Fin L) (b : Fin (3 ^ (L-k.val-1))) :
    (Finset.univ.filter (fun v => H.nextBlock k v = b)).card = 3 := by
  classical
  obtain ⟨v,rfl⟩ := H.nextBlock_surjective k b
  have he : Finset.univ.filter (fun u => H.nextBlock k u = H.nextBlock k v) =
      sccVertices (H.edge k) v := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_sccVertices,
      H.same_nextBlock_iff]
    exact ⟨fun h => ⟨h.2,h.1⟩, fun h => ⟨h.2,h.1⟩⟩
  rw [he]
  apply modularTournament_all_triples (H.modular k)
  rw [Fintype.card_fin]
  have hh : L-k.val = (L-k.val-1)+1 := by have := k.isLt; omega
  conv_lhs => rw [hh, pow_succ, Nat.mul_comm]

theorem multiscale_nested_depth_eq_log (L : ℕ) : Nat.log 3 (3^L) = L :=
  Nat.log_pow (by decide) L

end TongWorld.TemporalSelection
