import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Restricting independently sampled coordinates

An injection of finite index sets selects distinct coordinates. Their
joint law is the product of the original marginal law on the smaller set.
-/

open MeasureTheory
namespace TongWorld.ObserverExtension

variable {I J Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Projection along an arbitrary injection preserves the i.i.d. law. -/
theorem iid_projection (e : J ↪ I) :
    MeasurePreserving (fun x : I → Ω => fun j => x (e j))
      (Measure.pi (fun _ : I => μ)) (Measure.pi (fun _ : J => μ)) := by
  have hm : Measurable (fun x : I → Ω => fun j => x (e j)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  refine ⟨hm, (Measure.pi_eq ?_).symm⟩
  intro s hs
  let t := Function.extend e s (fun _ => Set.univ)
  have he (j : J) : t (e j) = s j := e.injective.extend_apply _ _ j
  have hn (i : I) (hi : i ∉ Set.range e) : t i = Set.univ :=
    Function.extend_apply' _ _ _ hi
  have hpre : (fun x : I → Ω => fun j => x (e j)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x
    change (∀ j ∈ (Set.univ : Set J), x (e j) ∈ s j) ↔
      (∀ i ∈ (Set.univ : Set I), x i ∈ t i)
    constructor
    · intro h i _
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        rw [he]
        exact h j (Set.mem_univ _)
      · rw [hn _ hi]
        exact Set.mem_univ _
    · intro h j _
      rw [← he]
      exact h _ (Set.mem_univ _)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  exact (Fintype.prod_of_injective e e.injective (fun j => μ (s j)) (fun i => μ (t i))
    (fun i hi => by simp [hn _ hi]) (fun j => by simp [he])).symm

/-- An integrable statistic on the selected coordinates has its usual mean. -/
theorem iid_projection_integral (e : J ↪ I) {F : (J → Ω) → ℝ}
    (hF : Integrable F (Measure.pi (fun _ : J => μ))) :
    (∫ x : I → Ω, F (fun j => x (e j)) ∂Measure.pi (fun _ : I => μ)) =
      ∫ z, F z ∂Measure.pi (fun _ : J => μ) := by
  have h := iid_projection μ e
  have hm := hF.aestronglyMeasurable
  rw [← h.map_eq] at hm
  exact (integral_map h.measurable.aemeasurable hm).symm.trans
    (congrArg (fun ν => ∫ z, F z ∂ν) h.map_eq)

end TongWorld.ObserverExtension
