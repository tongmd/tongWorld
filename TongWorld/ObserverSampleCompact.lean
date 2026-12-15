import TongWorld.ObserverSample

/-! # Observer samples with a separable readout space

At fixed column labels the empirical risk is continuous in the whole
prediction table. A dense sequence of readouts therefore gives the
same infimum. This reduction needs no compactness or measurable choice.
-/

noncomputable section
open scoped Classical
open MeasureTheory
namespace TongWorld.ObserverExtension

variable {I J Ω Y D : Type*} [Fintype I] [Fintype J] [TopologicalSpace D]

/-- For compact readouts the infimum is an actual minimum. -/
theorem optimum_attained_compact [CompactSpace D] [Nonempty D]
    (loss : Y → D → ℝ) (X : I → J → Y) (K : Type*) [Fintype K] [Nonempty K]
    (hc : ∀ y, Continuous (loss y)) (h0 : ∀ y d, 0 ≤ loss y d) :
    ∃ u : Code I J K D, optimum loss X K = risk loss X u := by
  let F (s : J → K) (t : I → K → D) := risk loss X (⟨s,t⟩ : Code I J K D)
  have ht (s : J → K) : Continuous (F s) := by
    unfold F risk avg
    refine Continuous.div_const (continuous_finset_sum _ fun i _ =>
      continuous_finset_sum _ fun j _ => ?_) _
    exact (hc (X i j)).comp ((continuous_apply (s j)).comp (continuous_apply i))
  choose t _ hmin using fun s =>
    isCompact_univ.exists_isMinOn Set.univ_nonempty (ht s).continuousOn
  obtain ⟨s,_,hs⟩ := Finset.exists_min_image Finset.univ (fun s => F s (t s)) Finset.univ_nonempty
  refine ⟨⟨s,t s⟩, (optimum_le loss X h0 _).antisymm (le_optimum loss X fun u => ?_)⟩
  exact (hs u.label (Finset.mem_univ _)).trans (hmin u.label (Set.mem_univ u.table))

/-- Any dense family of readouts preserves the optimal empirical loss.
The state labels remain unchanged. -/
theorem optimum_eq_of_denseRange {A : Type*} [Nonempty A] [Nonempty D]
    (loss : Y → D → ℝ) (X : I → J → Y) (K : Type*) [Nonempty K]
    (point : A → D) (hd : DenseRange point) (hc : ∀ y, Continuous (loss y))
    (h0 : ∀ y d, 0 ≤ loss y d) :
    optimum loss X K = optimum (fun y a => loss y (point a)) X K := by
  let L (y : Y) (a : A) := loss y (point a)
  apply le_antisymm
  · refine le_optimum L X fun u => ?_
    exact optimum_le loss X h0 ⟨u.label, fun i k => point (u.table i k)⟩
  · refine le_optimum loss X fun u => ?_
    let T (t : I → K → D) := risk loss X (⟨u.label, t⟩ : Code I J K D)
    have hT : Continuous T := by
      unfold T risk avg
      refine Continuous.div_const (continuous_finset_sum _ fun i _ =>
        continuous_finset_sum _ fun j _ => ?_) _
      exact (hc (X i j)).comp ((continuous_apply (u.label j)).comp (continuous_apply i))
    have hd' : DenseRange (fun t : I → K → A => fun i k => point (t i k)) :=
      DenseRange.piMap (fun _ : I => DenseRange.piMap (fun _ : K => hd))
    refine hd'.induction_on (p := fun t => optimum L X K ≤ T t)
      u.table (isClosed_le continuous_const hT) ?_
    intro t
    exact optimum_le L X (fun y a => h0 y (point a)) ⟨u.label, t⟩

variable [TopologicalSpace.SeparableSpace D] [Nonempty D]

/-- The countable reduction applies in particular to compact metric readouts. -/
theorem optimum_eq_denseSeq (loss : Y → D → ℝ) (X : I → J → Y) (K : Type*) [Nonempty K]
    (hc : ∀ y, Continuous (loss y)) (h0 : ∀ y d, 0 ≤ loss y d) :
    optimum loss X K = optimum
      (fun y i => loss y (TopologicalSpace.denseSeq D i)) X K :=
  optimum_eq_of_denseRange loss X K _ (TopologicalSpace.denseRange_denseSeq D) hc h0

variable [MeasurableSpace Ω] [MeasurableSpace Y]

theorem sampleOptimum_measurable_of_continuous (loss : Y → D → ℝ)
    (K : Type*) [Fintype K] [Nonempty K] (W : Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (hm : ∀ d, Measurable (fun y => loss y d)) (hcont : ∀ y, Continuous (loss y))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1) :
    Measurable (sampleOptimum (I := I) (J := J) loss K W) := by
  let L (y : Y) (i : ℕ) := loss y (TopologicalSpace.denseSeq D i)
  have he : sampleOptimum (I := I) (J := J) loss K W = sampleOptimum L K W :=
    funext (fun x => optimum_eq_denseSeq loss (sampleArray W x) K hcont (fun y d => (hb y d).1))
  rw [he]
  exact sampleOptimum_measurable L K W hW (fun i => hm (TopologicalSpace.denseSeq D i))

variable [Nonempty I] [Nonempty J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (loss : Y → D → ℝ)
    (K : Type*) [Fintype K] [Nonempty K] (W : Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (hm : ∀ d, Measurable (fun y => loss y d)) (hcont : ∀ y, Continuous (loss y))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)

include hW hm hcont hb

theorem sampleOptimum_integrable_of_continuous :
    Integrable (sampleOptimum loss K W) (Measure.pi (fun _ : SampleIndex I J => μ)) :=
  sampleOptimum_integrable_of_measurable μ loss K W
    (sampleOptimum_measurable_of_continuous loss K W hW hm hcont hb) hb

variable {ε : ℝ} (hε : 0 < ε)
include hε

theorem sampleOptimum_lower_of_continuous :
    (Measure.pi (fun _ : SampleIndex I J => μ)).real
        {x | sampleOptimum loss K W x ≤ sampleMean I J μ loss K W - ε} ≤
      tail (Fintype.card I) (Fintype.card J) ε :=
  (sampleOptimum_tails_of_measurable μ loss K W
    (sampleOptimum_measurable_of_continuous loss K W hW hm hcont hb) hb hε).1

theorem sampleOptimum_upper_of_continuous :
    (Measure.pi (fun _ : SampleIndex I J => μ)).real
        {x | sampleMean I J μ loss K W + ε ≤ sampleOptimum loss K W x} ≤
      tail (Fintype.card I) (Fintype.card J) ε :=
  (sampleOptimum_tails_of_measurable μ loss K W
    (sampleOptimum_measurable_of_continuous loss K W hW hm hcont hb) hb hε).2

theorem sampleOptimum_two_sided_of_continuous :
    (Measure.pi (fun _ : SampleIndex I J => μ)).real
        {x | ε ≤ |sampleOptimum loss K W x - sampleMean I J μ loss K W|} ≤
      2 * tail (Fintype.card I) (Fintype.card J) ε :=
  sampleOptimum_two_sided_of_measurable μ loss K W
    (sampleOptimum_measurable_of_continuous loss K W hW hm hcont hb) hb hε

end TongWorld.ObserverExtension
end
