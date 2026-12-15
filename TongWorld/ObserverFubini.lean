import TongWorld.ObserverPatches
import TongWorld.ObserverCellRisk

/-!
# Separating the row, column and cell samples

A single finite product of independent inputs can be regrouped as
the product of the row and column samples followed by the cell noise.
The expected average of any integrable two-input statistic is its
population integral, including when the cells share a row or column.
-/

noncomputable section
open MeasureTheory Filter
namespace TongWorld.ObserverExtension

variable {I J Ω Y D : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

abbrev samples (μ : Measure Ω) (I : Type*) [Fintype I] := Measure.pi (fun _ : I => μ)

theorem integrated_sample {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {τ : Measure B} {p : A → B} (hp : MeasurePreserving p ν τ)
    {F : B → ℝ} (hF : Integrable F τ) :
    (∫ x, F (p x) ∂ν) = ∫ y, F y ∂τ := by
  have h := hF.aestronglyMeasurable
  rw [← hp.map_eq] at h
  exact (integral_map hp.measurable.aemeasurable h).symm.trans
    (congrArg (fun ρ => ∫ y, F y ∂ρ) hp.map_eq)

def joinSample (p : ((I → Ω) × (J → Ω)) × (I × J → Ω)) : SampleIndex I J → Ω :=
  Sum.elim p.1.1 (Sum.elim p.1.2 p.2)

theorem joinSample_law :
    MeasurePreserving joinSample
      (((samples μ I).prod (samples μ J)).prod (samples μ (I × J)))
      (samples μ (SampleIndex I J)) := by
  have h₁ := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : J ⊕ I × J => Ω) (fun _ => μ)
  have h₂ := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : I ⊕ (J ⊕ I × J) => Ω) (fun _ => μ)
  have h := h₂.comp (((MeasurePreserving.id (samples μ I)).prod h₁).comp
    (measurePreserving_prodAssoc (samples μ I) (samples μ J) (samples μ (I × J))))
  exact h

def conditionalOptimum (I J : Type*) [Fintype I] [Fintype J] (μ : Measure Ω)
    (loss : Y → D → ℝ) (K : Type*) (W : Ω → Ω → Ω → Y) (p : (I → Ω) × (J → Ω)) : ℝ :=
  ∫ e : I × J → Ω, optimum loss (fun i j => W (p.1 i) (p.2 j) (e (i,j))) K ∂samples μ (I × J)

theorem sampleMean_split (loss : Y → D → ℝ) (K : Type*) (W : Ω → Ω → Ω → Y)
    (hi : Integrable (sampleOptimum loss K W) (samples μ (SampleIndex I J))) :
    Integrable (conditionalOptimum I J μ loss K W) ((samples μ I).prod (samples μ J)) ∧
    (∫ p, conditionalOptimum I J μ loss K W p ∂(samples μ I).prod (samples μ J)) =
      sampleMean I J μ loss K W := by
  have h := joinSample_law (I := I) (J := J) μ
  have hp := (h.integrable_comp hi.aestronglyMeasurable).mpr hi
  refine ⟨hp.integral_prod_left, ?_⟩
  exact (integral_prod _ hp).symm.trans (integrated_sample h hi)

theorem integral_avg {A : Type*} [MeasurableSpace A] (ν : Measure A)
    (f : I → J → A → ℝ) (hi : ∀ i j, Integrable (f i j) ν) :
    Integrable (fun p => avg (fun i j => f i j p)) ν ∧
    (∫ p, avg (fun i j => f i j p) ∂ν) = avg (fun i j => ∫ p, f i j p ∂ν) := by
  have h (i : I) := integrable_finset_sum Finset.univ (fun j _ => hi i j)
  refine ⟨(integrable_finset_sum _ (fun i _ => h i)).div_const _,?_⟩
  unfold avg
  rw [integral_div,integral_finset_sum _ (fun i _ => h i)]
  simp_rw [fun i => integral_finset_sum Finset.univ (fun j _ => hi i j)]

variable [Nonempty I] [Nonempty J]

theorem sampled_avg (I J : Type*) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (F : Ω × Ω → ℝ) (hF : Integrable F (μ.prod μ)) :
    let g := fun p : (I → Ω) × (J → Ω) => avg (fun i j => F (p.1 i,p.2 j))
    Integrable g ((samples μ I).prod (samples μ J)) ∧
      (∫ p, g p ∂(samples μ I).prod (samples μ J)) = ∫ x, F x ∂μ.prod μ := by
  have hp (i : I) (j : J) := (iid_coordinate μ i).prod (iid_coordinate μ j)
  obtain ⟨hi,he⟩ := integral_avg ((samples μ I).prod (samples μ J))
    (fun i j p => F (p.1 i,p.2 j))
    (fun i j => ((hp i j).integrable_comp hF.aestronglyMeasurable).mpr hF)
  refine ⟨hi,he.trans ?_⟩
  have hh (i : I) (j : J) :
      (∫ p, F (p.1 i,p.2 j) ∂(samples μ I).prod (samples μ J)) = ∫ x, F x ∂μ.prod μ :=
    integrated_sample (hp i j) hF
  simp_rw [hh]
  exact avg_const _

end TongWorld.ObserverExtension
end
