import TongWorld.ObserverFubini
import Mathlib.Probability.ConditionalProbability

/-!
# Conditioning the joint experiment on a training success

The prior is the first marginal. Given a parameter, all training patches
read one shared sample and the held-out array reads a fresh sample.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace TongWorld.ObserverExtension

private theorem real_event_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {S : Set (X × Y)} (hs : MeasurableSet S) :
    (ν.prod ρ).real S = ∫ x, ρ.real (Prod.mk x ⁻¹' S) ∂ν := by
  simp only [measureReal_def, Measure.prod_apply hs,
    integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
      (Measure.ae_measure_lt_top hs (measure_ne_top (ν.prod ρ) S))]

private theorem real_cond_ratio {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {S : Set X} (hs : MeasurableSet S) (A : Set X) :
    (cond ν S).real A = ν.real (S ∩ A) / ν.real S := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_mul_inv, mul_comm]
  rfl

variable {Ω Y D Z T : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {M r c a b : ℕ}

/-- Realized parameter, training inputs and independent held-out inputs. -/
abbrev Experiment (Z Ω T : Type*) (a b : ℕ) := Z × (T → Ω) × (Patch a b → Ω)

abbrev experimentLaw (π : Measure Z) (μ : Measure Ω) (T : Type*) [Fintype T] (a b : ℕ) :=
  π.prod ((samples μ T).prod (samples μ (Patch a b)))

variable (π : Measure Z) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (loss : Y → D → ℝ) (K : Type*) (W : Z → Ω → Ω → Ω → Y)
    (hj : ∀ r c : ℕ, 0 < r → 0 < c → Measurable (fun p : Z × (Patch r c → Ω) =>
      sampleOptimum loss K (W p.1) p.2))
    (e : Fin M → Patch r c ↪ T) (δ x : ℝ)
    (hr : 0 < r) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b)

def trainingEvent (a b : ℕ) : Set (Experiment Z Ω T a b) :=
  ⋃ j : Fin M, {p | sampleOptimum loss K (W p.1) (fun i => p.2.1 (e j i)) ≤ δ}

def heldoutEvent (T : Type*) (a b : ℕ) : Set (Experiment Z Ω T a b) :=
  {p | x < sampleOptimum loss K (W p.1) p.2.2}

include hj hr hc

theorem trainingEvent_measurable (a b : ℕ) :
    MeasurableSet (trainingEvent loss K W e δ a b) := by
  unfold trainingEvent
  refine MeasurableSet.iUnion fun j => measurableSet_le ?_ measurable_const
  have h : Measurable (fun p : Experiment Z Ω T a b => (p.1, fun i => p.2.1 (e j i))) :=
    measurable_fst.prodMk (measurable_pi_lambda _ (fun i =>
      (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)))
  simpa only [Function.comp_def] using (hj r c hr hc).comp h

variable [Fintype T]

/-- Joint mass of training success and any measurable parameter event. -/
theorem training_parameter_mass (a b : ℕ) {A : Set Z} (hA : MeasurableSet A) :
    (experimentLaw π μ T a b).real
      (trainingEvent loss K W e δ a b ∩ Prod.fst ⁻¹' A) =
      ∫ z in A, patchProb μ loss K (W z) e δ ∂π := by
  rw [real_event_sections _ _ ((trainingEvent_measurable loss K W hj e δ hr hc a b).inter
    (measurable_fst hA)), ← integral_indicator hA]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : z ∈ A
  · rw [Set.indicator_of_mem hz]
    have heq : Prod.mk z ⁻¹' (trainingEvent loss K W e δ a b ∩ Prod.fst ⁻¹' A) =
        (⋃ j, {u : T → Ω | sampleOptimum loss K (W z) (fun i => u (e j i)) ≤ δ}) ×ˢ
          Set.univ := by
      ext p
      simp [trainingEvent, hz]
    rw [heq, measureReal_prod_prod, measureReal_univ_eq_one, mul_one]
    rfl
  · rw [Set.indicator_of_not_mem hz]
    have heq : Prod.mk z ⁻¹' (trainingEvent loss K W e δ a b ∩ Prod.fst ⁻¹' A) = ∅ := by
      ext p
      simp [hz]
    rw [heq, measureReal_empty]

theorem training_mass (a b : ℕ) :
    (experimentLaw π μ T a b).real (trainingEvent loss K W e δ a b) =
      ∫ z, patchProb μ loss K (W z) e δ ∂π := by
  simpa using training_parameter_mass π μ loss K W hj e δ hr hc a b MeasurableSet.univ

/-- The conditional parameter law has density p divided by its integral
whenever the conditioning event has positive probability. -/
theorem posterior_parameter (a b : ℕ) {A : Set Z} (hA : MeasurableSet A) :
    (cond (experimentLaw π μ T a b) (trainingEvent loss K W e δ a b)).real
      (Prod.fst ⁻¹' A) =
      ∫ z in A, patchProb μ loss K (W z) e δ / (∫ y, patchProb μ loss K (W y) e δ ∂π) ∂π := by
  rw [real_cond_ratio _ (trainingEvent_measurable loss K W hj e δ hr hc a b),
    training_parameter_mass π μ loss K W hj e δ hr hc a b hA,
    training_mass π μ loss K W hj e δ hr hc a b, integral_div]

include ha hb

/-- The joint training and held-out event is evaluated under the full
product law, including the parameter draw. -/
theorem training_heldout_mass :
    (experimentLaw π μ T a b).real
      (trainingEvent loss K W e δ a b ∩ heldoutEvent loss K W x T a b) =
      ∫ z, patchProb μ loss K (W z) e δ * testFailure a b μ loss K (W z) x ∂π := by
  have ht : MeasurableSet (heldoutEvent loss K W x T a b) := by
    have h : Measurable (fun p : Experiment Z Ω T a b => (p.1, p.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    unfold heldoutEvent
    refine measurableSet_lt measurable_const ?_
    simpa only [Function.comp_def] using (hj a b ha hb).comp h
  rw [real_event_sections _ _ ((trainingEvent_measurable loss K W hj e δ hr hc a b).inter ht)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have heq : Prod.mk z ⁻¹' (trainingEvent loss K W e δ a b ∩ heldoutEvent loss K W x T a b) =
      (⋃ j, {u : T → Ω | sampleOptimum loss K (W z) (fun i => u (e j i)) ≤ δ}) ×ˢ
        {v : Patch a b → Ω | x < sampleOptimum loss K (W z) v} := by
    ext p
    simp [trainingEvent, heldoutEvent]
  rw [heq]
  exact patch_joint_product μ loss K (W z) e δ x

/-- Conditional failure of a freshly optimized held-out array. -/
theorem posterior_heldout :
    (cond (experimentLaw π μ T a b) (trainingEvent loss K W e δ a b)).real
      (heldoutEvent loss K W x T a b) =
      (∫ z, patchProb μ loss K (W z) e δ * testFailure a b μ loss K (W z) x ∂π) /
        (∫ z, patchProb μ loss K (W z) e δ ∂π) := by
  rw [real_cond_ratio _ (trainingEvent_measurable loss K W hj e δ hr hc a b),
    training_heldout_mass π μ loss K W hj e δ x hr hc ha hb,
    training_mass π μ loss K W hj e δ hr hc a b]

end TongWorld.ObserverExtension
end
