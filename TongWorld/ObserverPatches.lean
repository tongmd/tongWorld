import TongWorld.ObserverSubgridSample
import Mathlib.MeasureTheory.Integral.Prod

/-! # Training and held-out events under a directing variable

Training patches may share arbitrary inputs. The test uses an independent
sample conditional on the directing variable.
-/

noncomputable section
open MeasureTheory
namespace TongWorld.ObserverExtension

variable {Ω Y D Z T : Type*} [MeasurableSpace Ω] [Fintype T]
variable {M r c : ℕ}

abbrev Patch (r c : ℕ) := SampleIndex (Fin r) (Fin c)

/-- A success in any one of M patches, with arbitrary overlap across patches. -/
def patchProb (μ : Measure Ω) (loss : Y → D → ℝ) (K : Type*) (W : Ω → Ω → Ω → Y)
    (e : Fin M → Patch r c ↪ T) (δ : ℝ) : ℝ :=
  (Measure.pi (fun _ : T => μ)).real
    (⋃ j : Fin M, {x | sampleOptimum loss K W (fun i => x (e j i)) ≤ δ})

/-- A strictly excessive optimal loss on an independent test patch. -/
def testFailure (a b : ℕ) (μ : Measure Ω) (loss : Y → D → ℝ) (K : Type*)
    (W : Ω → Ω → Ω → Y) (δ : ℝ) : ℝ :=
  (Measure.pi (fun _ : Patch a b => μ)).real {x | δ < sampleOptimum loss K W x}

/-- Independent training and test coordinate spaces give the exact
conditional joint probability, allowing overlaps among the training patches. -/
theorem patch_joint_product {a b : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (loss : Y → D → ℝ) (K : Type*) (W : Ω → Ω → Ω → Y)
    (e : Fin M → Patch r c ↪ T) (δ ξ : ℝ) :
    ((Measure.pi (fun _ : T => μ)).prod (Measure.pi (fun _ : Patch a b => μ))).real
      ((⋃ j : Fin M, {x | sampleOptimum loss K W (fun i => x (e j i)) ≤ δ}) ×ˢ
        {y | ξ < sampleOptimum loss K W y}) =
      patchProb μ loss K W e δ * testFailure a b μ loss K W ξ :=
  measureReal_prod_prod _ _

variable [MeasurableSpace Z]

/-- Include the directing parameter as an additional component in each
input. This proves joint measurability without choosing an optimal code. -/
theorem sampleOptimum_joint_measurable [MeasurableSpace Y] [Countable D]
    (loss : Y → D → ℝ) (K : Type*) [Fintype K] (W : Z → Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Z × Ω × Ω × Ω => W p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hm : ∀ d, Measurable (fun y => loss y d)) :
    ∀ r c : ℕ, 0 < r → 0 < c → Measurable (fun p : Z × (Patch r c → Ω) =>
      sampleOptimum loss K (W p.1) p.2) := by
  intro r c _ _
  let V (x y z : Z × Ω) := W x.1 x.2 y.2 z.2
  have hV : Measurable (fun p : (Z × Ω) × (Z × Ω) × (Z × Ω) => V p.1 p.2.1 p.2.2) := by
    have h : Measurable (fun p : (Z × Ω) × (Z × Ω) × (Z × Ω) =>
        (p.1.1, p.1.2, p.2.1.2, p.2.2.2)) := by fun_prop
    exact hW.comp h
  have hx : Measurable (fun p : Z × (Patch r c → Ω) => fun i => (p.1, p.2 i)) :=
    measurable_pi_lambda _ (fun i => measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have ht := (sampleOptimum_measurable (I := Fin r) (J := Fin c) loss K V hV hm).comp hx
  simp only [Function.comp_def, sampleOptimum, sampleArray, V] at ht ⊢
  exact ht

variable (π : Measure Z) [IsFiniteMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (loss : Y → D → ℝ) (K : Type*) (W : Z → Ω → Ω → Ω → Y)
    (hjoint : ∀ r c : ℕ, 0 < r → 0 < c → Measurable (fun p : Z × (Patch r c → Ω) =>
      sampleOptimum loss K (W p.1) p.2))

include hjoint

theorem sampleMean_joint_measurable (hr : 0 < r) (hc : 0 < c) :
    Measurable (fun z => sampleMean (Fin r) (Fin c) μ loss K (W z)) :=
  (hjoint r c hr hc).stronglyMeasurable.integral_prod_right'.measurable

theorem sampleLimit_measurable : Measurable (fun z => sampleLimit μ loss K (W z)) := by
  unfold sampleLimit
  exact Measurable.iSup fun p => sampleMean_joint_measurable μ loss K W hjoint
    (Nat.succ_pos p.1) (Nat.succ_pos p.2)

theorem patchProb_measurable (e : Fin M → Patch r c ↪ T) (δ : ℝ)
    (hr : 0 < r) (hc : 0 < c) :
    Measurable (fun z => patchProb μ loss K (W z) e δ) := by
  let S : Set (Z × (T → Ω)) :=
    ⋃ j : Fin M, {p | sampleOptimum loss K (W p.1) (fun i => p.2 (e j i)) ≤ δ}
  have hs : MeasurableSet S := by
    refine MeasurableSet.iUnion fun j => measurableSet_le ?_ measurable_const
    have hp : Measurable (fun p : Z × (T → Ω) => (p.1, fun i => p.2 (e j i))) :=
      measurable_fst.prodMk (measurable_pi_lambda _ (fun i =>
        (measurable_pi_apply _).comp measurable_snd))
    have hf := (hjoint r c hr hc).comp hp
    simp only [Function.comp_def] at hf
    exact hf
  have ht := (measurable_measure_prodMk_left (ν := Measure.pi (fun _ : T => μ)) hs).ennreal_toReal
  simpa only [S, Set.preimage_iUnion, Set.preimage_setOf_eq, patchProb, measureReal_def] using ht

theorem testFailure_measurable {a b : ℕ} (ξ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Measurable (fun z => testFailure a b μ loss K (W z) ξ) := by
  have hs : MeasurableSet {p : Z × (Patch a b → Ω) | ξ < sampleOptimum loss K (W p.1) p.2} :=
    measurableSet_lt measurable_const (hjoint a b ha hb)
  exact (measurable_measure_prodMk_left
    (ν := Measure.pi (fun _ : Patch a b => μ)) hs).ennreal_toReal

theorem patchProb_integrable (e : Fin M → Patch r c ↪ T) (δ : ℝ)
    (hr : 0 < r) (hc : 0 < c) :
    Integrable (fun z => patchProb μ loss K (W z) e δ) π := by
  refine (integrable_const (1 : ℝ)).mono'
    (patchProb_measurable μ loss K W hjoint e δ hr hc).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [Real.norm_eq_abs, patchProb, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem testFailure_integrable {a b : ℕ} (ξ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun z => testFailure a b μ loss K (W z) ξ) π := by
  refine (integrable_const (1 : ℝ)).mono'
    (testFailure_measurable μ loss K W hjoint ξ ha hb).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [Real.norm_eq_abs, testFailure, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem patch_joint_integrable {a b : ℕ} (e : Fin M → Patch r c ↪ T) (δ ξ : ℝ)
    (hr : 0 < r) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun z => patchProb μ loss K (W z) e δ * testFailure a b μ loss K (W z) ξ) π := by
  refine (integrable_const (1 : ℝ)).mono'
    ((patchProb_measurable μ loss K W hjoint e δ hr hc).mul
      (testFailure_measurable μ loss K W hjoint ξ ha hb)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [Real.norm_eq_abs, abs_mul, patchProb, testFailure, abs_of_nonneg measureReal_nonneg]
  exact (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans measureReal_le_one

end TongWorld.ObserverExtension
end
