import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Finite rectangular partitions of a probability space

Sets detected by two finite measurable labels form an algebra generating
the product sigma algebra. Approximation in measure by that algebra can
be performed simultaneously on all fibres of any finite-valued map.
-/

noncomputable section
open MeasureTheory MeasurableSpace
open scoped Classical symmDiff

namespace TongWorld.ObserverExtension

variable {Ω : Type*} [MeasurableSpace Ω]

private def gridSets (Ω : Type*) [MeasurableSpace Ω] : Set (Set (Ω × Ω)) :=
  {s | ∃ (m n : ℕ) (f : Ω → Fin m) (g : Ω → Fin n) (P : Fin m → Fin n → Prop),
    Measurable f ∧ Measurable g ∧ ∀ p : Ω × Ω, p ∈ s ↔ P (f p.1) (g p.2)}

private theorem gridSets_of_labels {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    {s : Set (Ω × Ω)} {f : Ω → A} {g : Ω → B}
    (hf : Measurable f) (hg : Measurable g) (P : A → B → Prop)
    (hP : ∀ p : Ω × Ω, p ∈ s ↔ P (f p.1) (g p.2)) : s ∈ gridSets Ω := by
  let a := Fintype.equivFin A
  let b := Fintype.equivFin B
  refine ⟨_,_,a ∘ f,b ∘ g,fun i j => P (a.symm i) (b.symm j),
    (measurable_of_finite a).comp hf, (measurable_of_finite b).comp hg, ?_⟩
  intro p
  simpa using hP p

private theorem gridSets_algebra : IsSetAlgebra (gridSets Ω) where
  empty_mem := ⟨1,1,fun _ => 0,fun _ => 0,fun _ _ => False,measurable_const,
    measurable_const,fun _ => Iff.rfl⟩
  compl_mem := by
    rintro s ⟨m,n,f,g,P,hf,hg,hP⟩
    exact ⟨m,n,f,g,fun i j => ¬P i j,hf,hg,fun p => not_congr (hP p)⟩
  union_mem := by
    rintro s t ⟨m,n,f,g,P,hf,hg,hP⟩ ⟨a,b,u,v,Q,hu,hv,hQ⟩
    exact gridSets_of_labels (hf.prodMk hu) (hg.prodMk hv)
      (fun i j => P i.1 j.1 ∨ Q i.2 j.2) (fun p => or_congr (hP p) (hQ p))

private theorem gridSets_measurable {s : Set (Ω × Ω)} (hs : s ∈ gridSets Ω) :
    MeasurableSet s := by
  obtain ⟨m,n,f,g,P,hf,hg,hP⟩ := hs
  let t : Set (Fin m × Fin n) := {x | P x.1 x.2}
  have he : s = (fun p : Ω × Ω => (f p.1,g p.2)) ⁻¹' t := Set.ext hP
  rw [he]
  exact ((hf.comp measurable_fst).prodMk (hg.comp measurable_snd))
    (Set.toFinite t).measurableSet

private theorem gridSets_generate : Prod.instMeasurableSpace =
    generateFrom (gridSets Ω) := by
  apply le_antisymm
  · refine (generateFrom_prod (α := Ω) (β := Ω)).symm.le.trans (generateFrom_mono ?_)
    rintro _ ⟨s,hs,t,ht,rfl⟩
    change MeasurableSet s at hs
    change MeasurableSet t at ht
    have hf : Measurable (s.indicator fun _ => (1 : Fin 2)) := measurable_const.indicator hs
    have hg : Measurable (t.indicator fun _ => (1 : Fin 2)) := measurable_const.indicator ht
    refine gridSets_of_labels hf hg (fun i j => i = 1 ∧ j = 1) ?_
    intro p
    by_cases h : p.1 ∈ s <;> by_cases k : p.2 ∈ t <;> simp [h,k]
  · exact generateFrom_le fun _ h => gridSets_measurable h

private theorem gridSets_dense (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν] :
    ν.MeasureDense (gridSets Ω) :=
  Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite ν gridSets_algebra gridSets_generate

/-- A finite-valued observable of two inputs can be recovered from finite
labels of the individual inputs except on a set of arbitrarily small mass. -/
theorem rectangle_finite {K : Type*} [Fintype K] [Nonempty K]
    (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν] (Q : Ω × Ω → K)
    (hq : ∀ k, MeasurableSet {p | Q p = k}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m n : ℕ) (f : Ω → Fin m) (g : Ω → Fin n) (P : Fin m → Fin n → K)
      (S : Set (Ω × Ω)), Measurable f ∧ Measurable g ∧ MeasurableSet S ∧
        ν.real S < δ ∧ ∀ p : Ω × Ω, p ∉ S → P (f p.1) (g p.2) = Q p := by
  have hcard : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  let e := δ / Fintype.card K
  have he : 0 < e := by unfold e; positivity
  have approx (k : K) : ∃ t ∈ gridSets Ω, ν.real ({p | Q p = k} ∆ t) < e := by
    obtain ⟨t,ht,h⟩ := (gridSets_dense ν).approx _ (hq k) (measure_ne_top _ _) e he
    exact ⟨t,ht,ENNReal.toReal_lt_of_lt_ofReal h⟩
  choose t ht hmass using approx
  let S := ⋃ k, {p | Q p = k} ∆ t k
  have hs : MeasurableSet S :=
    MeasurableSet.iUnion (fun k => (hq k).symmDiff (gridSets_measurable (ht k)))
  have hsmall : ν.real S < δ := by
    refine (measureReal_iUnion_fintype_le _).trans_lt ?_
    refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun k _ => hmass k)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (by positivity : (Fintype.card K : ℝ) ≠ 0)
  unfold gridSets at ht
  simp only [Set.mem_setOf_eq] at ht
  choose m n f g P hf hg hP using ht
  let a := Fintype.equivFin (∀ k, Fin (m k))
  let b := Fintype.equivFin (∀ k, Fin (n k))
  let F (x : Ω) := a (fun k => f k x)
  let G (y : Ω) := b (fun k => g k y)
  have hF : Measurable F :=
    (measurable_of_finite a).comp (measurable_pi_lambda _ hf)
  have hG : Measurable G :=
    (measurable_of_finite b).comp (measurable_pi_lambda _ hg)
  let R (i : Fin (Fintype.card (∀ k, Fin (m k)))) (j : Fin (Fintype.card (∀ k, Fin (n k))))
    (k : K) := P k (a.symm i k) (b.symm j k)
  let table := fun i j => if h : ∃ k, R i j k then h.choose else Classical.arbitrary K
  refine ⟨_,_,F,G,table,S,hF,hG,hs,hsmall,?_⟩
  intro p hp
  have hR (k : K) : R (F p.1) (G p.2) k ↔ Q p = k := by
    have hout : p ∉ {p | Q p = k} ∆ t k := fun h => hp (Set.mem_iUnion.mpr ⟨k,h⟩)
    rw [Set.mem_symmDiff] at hout
    simp only [Set.mem_setOf_eq] at hout
    have htk : p ∈ t k ↔ Q p = k := by tauto
    simpa only [R,F,G,Equiv.symm_apply_apply] using (hP k p).symm.trans htk
  have hex : ∃ k, R (F p.1) (G p.2) k := ⟨Q p, (hR _).mpr rfl⟩
  unfold table
  rw [dif_pos hex]
  exact ((hR _).mp hex.choose_spec).symm

end TongWorld.ObserverExtension
end
