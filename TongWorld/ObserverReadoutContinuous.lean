import TongWorld.ObserverReadoutGrid
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Compact readouts with continuity at each observation

The needed radius may depend on the observation. A countable supremum
over pairs in a dense sequence gives a measurable oscillation bound.
Its expectation tends to zero by dominated convergence. This single-cell
expectation bounds the cost of rounding uniformly in the array dimensions.
-/

open MeasureTheory Filter TopologicalSpace
open scoped Topology Classical
noncomputable section
namespace TongWorld.ObserverExtension

variable {Ω Y D : Type*}

section Oscillation

variable [MetricSpace D] [CompactSpace D] [Nonempty D] (loss : Y → D → ℝ)

private def seqOsc (n : ℕ) (y : Y) (i : ℕ × ℕ) : ℝ :=
  if dist (denseSeq D i.1) (denseSeq D i.2) < 1 / (n + 1 : ℝ)
  then |loss y (denseSeq D i.1) - loss y (denseSeq D i.2)| else 0

/-- Oscillation measured on countably many pairs below radius 1/(n+1). -/
def readoutOsc (n : ℕ) (y : Y) : ℝ := ⨆ i, seqOsc loss n y i

theorem readoutOsc_measurable [MeasurableSpace Y]
    (hm : ∀ d, Measurable (fun y => loss y d)) (n : ℕ) :
    Measurable (readoutOsc loss n) := by
  refine Measurable.iSup fun i => ?_
  unfold seqOsc
  split_ifs
  · exact continuous_abs.measurable.comp ((hm _).sub (hm _))
  · exact measurable_const

variable (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
include hb

private theorem seqOsc_mem (n : ℕ) (y : Y) (i : ℕ × ℕ) :
    seqOsc loss n y i ∈ Set.Icc (0 : ℝ) 1 := by
  have h₁ := hb y (denseSeq D i.1)
  have h₂ := hb y (denseSeq D i.2)
  unfold seqOsc
  split_ifs
  · exact ⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem seqOsc_le (n : ℕ) (y : Y) (i : ℕ × ℕ) :
    seqOsc loss n y i ≤ readoutOsc loss n y := by
  refine le_ciSup ⟨1,?_⟩ _
  rintro _ ⟨j,rfl⟩
  exact (seqOsc_mem loss hb n y j).2

theorem readoutOsc_mem (n : ℕ) (y : Y) : readoutOsc loss n y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(seqOsc_mem loss hb n y (0,0)).1.trans (seqOsc_le loss hb n y (0,0)),
    ciSup_le fun i => (seqOsc_mem loss hb n y i).2⟩

variable (hc : ∀ y, Continuous (loss y))
include hc

/-- The oscillation bound extends to all readout pairs by continuity. -/
theorem readoutOsc_bound (n : ℕ) (y : Y) (d d' : D)
    (hd : dist d d' < 1 / (n + 1 : ℝ)) :
    |loss y d - loss y d'| ≤ readoutOsc loss n y := by
  let P (x z : D) := 1 / (n + 1 : ℝ) ≤ dist x z ∨
    |loss y x - loss y z| ≤ readoutOsc loss n y
  have hclosed : IsClosed {p : D × D | P p.1 p.2} :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).union
      (isClosed_le (((hc y).comp continuous_fst).sub
        ((hc y).comp continuous_snd)).abs continuous_const)
  have hseq (i j : ℕ) : P (denseSeq D i) (denseSeq D j) := by
    rcases le_or_gt (1 / (n + 1 : ℝ)) (dist (denseSeq D i) (denseSeq D j)) with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa only [seqOsc,if_pos h] using seqOsc_le loss hb n y (i,j))
  have hall := (denseRange_denseSeq D).induction_on₂ (p := P) hclosed hseq d d'
  exact hall.resolve_left (not_le.mpr hd)

theorem readoutOsc_tendsto (y : Y) :
    Tendsto (fun n => readoutOsc loss n y) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (readoutOsc_mem loss hb n y).1
  · intro b hb'
    obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (hc y)) (b/2) (half_pos hb')
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hδ)] with n hn
    refine lt_of_le_of_lt (ciSup_le fun i => ?_) (half_lt_self hb')
    unfold seqOsc
    split_ifs with h
    · simpa only [Real.dist_eq] using (hu (h.trans hn)).le
    · exact (half_pos hb').le

end Oscillation

section Average

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (loss : Y → D → ℝ) (K : Type*) [Nonempty K] (W : Ω → Ω → Ω → Y)

/-- A single-cell expected rounding cost bounds the discrepancy of the
two sample means. The cells can share both row and column variables. -/
theorem sampleMean_grid_envelope {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [Nonempty D]
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    {m : ℕ} (point : Fin m → D) (round : D → Fin m)
    (e : Y → ℝ) (he : ∀ y d, loss y (point (round d)) ≤ loss y d + e y)
    (hcost : Integrable (fun p : (Ω × Ω) × Ω => e (W p.1.1 p.1.2 p.2)) ((μ.prod μ).prod μ))
    (hI : Integrable (sampleOptimum loss K W) (samples μ (SampleIndex I J)))
    (hG : Integrable (sampleOptimum (fun y i => loss y (point i)) K W)
      (samples μ (SampleIndex I J))) :
    sampleMean I J μ (fun y i => loss y (point i)) K W ≤ sampleMean I J μ loss K W +
      ∫ p : (Ω × Ω) × Ω, e (W p.1.1 p.1.2 p.2) ∂(μ.prod μ).prod μ := by
  let F (p : (Ω × Ω) × Ω) := e (W p.1.1 p.1.2 p.2)
  let ν := ((samples μ I).prod (samples μ J)).prod (samples μ (I × J))
  let f (i : I) (j : J) (x : ((I → Ω) × (J → Ω)) × (I × J → Ω)) :=
    F ((x.1.1 i,x.1.2 j),x.2 (i,j))
  have hp (i : I) (j : J) := ((iid_coordinate μ i).prod
    (iid_coordinate μ j)).prod (iid_coordinate μ (i,j))
  have hi (i : I) (j : J) : Integrable (f i j) ν :=
    ((hp i j).integrable_comp hcost.aestronglyMeasurable).mpr hcost
  have heq (i : I) (j : J) : (∫ x, f i j x ∂ν) = ∫ p, F p ∂(μ.prod μ).prod μ :=
    integrated_sample (hp i j) hcost
  obtain ⟨hint,heq'⟩ := integral_avg ν f hi
  simp_rw [heq] at heq'
  rw [avg_const] at heq'
  have hj := joinSample_law (I := I) (J := J) μ
  have hiI := (hj.integrable_comp hI.aestronglyMeasurable).mpr hI
  have hiG := (hj.integrable_comp hG.aestronglyMeasurable).mpr hG
  refine (integrated_sample hj hG).ge.trans ?_
  refine le_trans (integral_mono hiG (hiI.add hint) ?_) ?_
  · intro x
    let X := sampleArray W (joinSample x)
    exact compare loss X K (fun y i => loss y (point i)) X round
      (fun i j => e (X i j)) (fun y i => (hb _ _).1) (fun i j d => he _ d)
  · exact (integral_add hiI hint).le.trans
      (add_le_add (integrated_sample hj hI).le heq'.le)

/-- The envelope cost does not depend on sample dimensions. -/
theorem sampleLimit_grid_envelope [Nonempty D]
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    {m : ℕ} (point : Fin m → D) (round : D → Fin m)
    (e : Y → ℝ) (he : ∀ y d, loss y (point (round d)) ≤ loss y d + e y)
    (hcost : Integrable (fun p : (Ω × Ω) × Ω => e (W p.1.1 p.1.2 p.2)) ((μ.prod μ).prod μ))
    (hI : SampleIntegrable μ loss K W)
    (hG : SampleIntegrable μ (fun y i => loss y (point i)) K W) :
    sampleLimit μ (fun y i => loss y (point i)) K W ≤ sampleLimit μ loss K W +
      ∫ p : (Ω × Ω) × Ω, e (W p.1.1 p.1.2 p.2) ∂(μ.prod μ).prod μ := by
  refine ciSup_le fun p => ?_
  have ha := Nat.succ_pos p.1
  have hb' := Nat.succ_pos p.2
  exact (sampleMean_grid_envelope μ loss K W hb point round e he hcost
    (hI _ _ ha hb') (hG _ _ ha hb')).trans
    (add_le_add_right (sampleMean_le_limit_of_integrable μ loss K W hb hI ha hb') _)

end Average

section Compact

variable [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace D]
    [MetricSpace D] [CompactSpace D] [Nonempty D]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (loss : Y → D → ℝ) (K : Type*) [Nonempty K] [Fintype K]
    (W : Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (hm : Measurable (fun p : Y × D => loss p.1 p.2))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (hc : ∀ y, Continuous (loss y))

include hW hm hb

theorem readoutOsc_integrable (n : ℕ) :
    Integrable (fun p : (Ω × Ω) × Ω => readoutOsc loss n (W p.1.1 p.1.2 p.2))
      ((μ.prod μ).prod μ) := by
  have hread (d : D) : Measurable (fun y => loss y d) :=
    hm.comp (measurable_id.prodMk measurable_const)
  have hmap : Measurable (fun p : (Ω × Ω) × Ω => W p.1.1 p.1.2 p.2) :=
    hW.comp (by fun_prop : Measurable (fun p : (Ω × Ω) × Ω => (p.1.1, p.1.2, p.2)))
  refine (integrable_const (1:ℝ)).mono'
    ((readoutOsc_measurable loss hread n).comp hmap).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have h := readoutOsc_mem loss hb n (W p.1.1 p.1.2 p.2)
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

include hc

/-- Pointwise continuity of the readout loss suffices to make the
single-cell expected cost of discretization tend to zero. -/
theorem readoutOsc_integral_tendsto :
    Tendsto (fun n => ∫ p : (Ω × Ω) × Ω, readoutOsc loss n (W p.1.1 p.1.2 p.2)
      ∂(μ.prod μ).prod μ) atTop (𝓝 0) := by
  have ht : ∀ᵐ p : (Ω × Ω) × Ω ∂(μ.prod μ).prod μ,
      Tendsto (fun n => readoutOsc loss n (W p.1.1 p.1.2 p.2)) atTop (𝓝 0) :=
    Eventually.of_forall fun _ => readoutOsc_tendsto loss hb hc _
  have h := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (readoutOsc_integrable μ loss W hW hm hb n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun p => by
      have h := readoutOsc_mem loss hb n (W p.1.1 p.1.2 p.2)
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2) ht
  simpa using h

theorem sampleIntegrable_of_readout_continuous : SampleIntegrable μ loss K W := by
  have hm' (d : D) : Measurable (fun y => loss y d) :=
    hm.comp (measurable_id.prodMk measurable_const)
  exact sampleIntegrable_of_measurable μ loss K W hb fun _ _ _ _ =>
    sampleOptimum_measurable_of_continuous loss K W hW hm' hc hb

variable [MeasurableSpace K]
    (hgrid : ∀ n : ℕ, 0 < n → ∀ point : Fin n → D,
      population μ (cellMean μ (fun y i => loss y (point i)) W) K ≤
        sampleLimit μ (fun y i => loss y (point i)) K W)
include hgrid

/-- A finite grid can be chosen for the averaged cost even when the losses
as functions of the readout have no common modulus of continuity. -/
theorem population_le_sampleLimit_of_continuous_grids :
    population μ (cellMean μ loss W) K ≤ sampleLimit μ loss K W := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,hn⟩ := ((readoutOsc_integral_tendsto μ loss W hW hm hb hc).eventually
    (gt_mem_nhds hε)).exists
  let r := 1 / (n + 1 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨m,hpos,point,round,he⟩ := loss_readout_grid (fun y d : D => dist d y)
    (fun δ hδ => ⟨δ,hδ,fun y d d' hd => (abs_dist_sub_le d d' y).trans_lt hd⟩)
    (half_pos hr)
  letI : NeZero m := ⟨hpos.ne'⟩
  have hd (d : D) : dist (point (round d)) d < r := by
    have h := he d d
    rw [dist_self,zero_add] at h
    exact h.trans_lt (half_lt_self hr)
  have hround (y : Y) (d : D) :
      loss y (point (round d)) ≤ loss y d + readoutOsc loss n y :=
    sub_le_iff_le_add'.mp ((le_abs_self _).trans
      (readoutOsc_bound loss hb hc n y _ _ (hd d)))
  have hI := sampleIntegrable_of_readout_continuous μ loss K W hW hm hb hc
  have hG : SampleIntegrable μ (fun y i => loss y (point i)) K W :=
    sampleIntegrable μ _ K W hW (fun i =>
      hm.comp (measurable_id.prodMk (measurable_const (a := point i))))
      (fun y i => hb y (point i))
  have hcost := readoutOsc_integrable μ loss W hW hm hb n
  have hle := sampleLimit_grid_envelope μ loss K W hb point round
    (readoutOsc loss n) hround hcost hI hG
  exact (population_le_grid μ loss K W hb hpos point).trans
    ((hgrid m hpos point).trans (hle.trans (add_le_add_left
      (show (∫ p : (Ω × Ω) × Ω, readoutOsc loss n (W p.1.1 p.1.2 p.2)
        ∂(μ.prod μ).prod μ) < ε from hn).le _)))

/-- Transfer population identification from finite grids to compact metric
readouts, assuming only continuity in the readout at each observation. -/
theorem sampleLimit_eq_population_of_continuous_grids [MeasurableSingletonClass K] :
    sampleLimit μ loss K W = population μ (cellMean μ loss W) K :=
  le_antisymm (sampleLimit_le_population μ loss W hW hm hb
    (sampleIntegrable_of_readout_continuous μ loss K W hW hm hb hc))
    (population_le_sampleLimit_of_continuous_grids μ loss K W hW hm hb hc hgrid)

end Compact

end TongWorld.ObserverExtension
end
