import TongWorld.ObserverPopulationApprox
import TongWorld.ObserverReadoutContinuous
import TongWorld.ObserverPosterior

/-! # Selection by overlapping patches and the population optimum

The sampling model determines both the concentration estimates and the
limiting level set. The test is optimized anew on fresh input coordinates.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace TongWorld.ObserverExtension

variable {Ω Y D Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y]
    [MeasurableSpace D] [MetricSpace D] [CompactSpace D] [Nonempty D]
    (π : Measure Z) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (loss : Y → D → ℝ) (K : Type*) [Fintype K] [Nonempty K]
    [MeasurableSpace K] [MeasurableSingletonClass K]

section Fixed

variable (W : Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (hm : Measurable (fun p : Y × D => loss p.1 p.2))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (hu : ∀ y, Continuous (loss y))

include hW hm hb hu

theorem sampleLimit_eq_population :
    sampleLimit μ loss K W = population μ (cellMean μ loss W) K := by
  apply sampleLimit_eq_population_of_continuous_grids μ loss K W hW hm hb hu
  intro n hn point
  letI : NeZero n := ⟨hn.ne'⟩
  exact population_le_sampleLimit_finite μ (fun y i => loss y (point i)) K W hW
    (fun i => hm.comp (measurable_id.prodMk (measurable_const (a := point i))))
    (fun y i => hb y (point i))

theorem sampleMean_tendsto_population {r c : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hc : Tendsto c atTop atTop) :
    Tendsto (fun n => sampleMean (Fin (r n)) (Fin (c n)) μ loss K W)
      atTop (𝓝 (population μ (cellMean μ loss W) K)) := by
  rw [← sampleLimit_eq_population μ loss K W hW hm hb hu]
  exact sampleMean_tendsto_of_integrable μ loss K W hb
    (sampleIntegrable_of_readout_continuous μ loss K W hW hm hb hu) hr hc

end Fixed

variable (W : Z → Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Z × Ω × Ω × Ω => W p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hm : Measurable (fun p : Y × D => loss p.1 p.2))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (hu : ∀ y, Continuous (loss y))

include hW hm hb hu

omit [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem population_heldout_bound {T : Type*} [Fintype T] {M r c a b : ℕ}
    (e : Fin M → Patch r c ↪ T) (ha : 0 < a) (hb' : 0 < b) (har : a ≤ r) (hbc : b ≤ c)
    (δ : ℝ) {ε : ℝ} (he : 0 < ε)
    (hz : 0 < ∫ z, patchProb μ loss K (W z) e δ ∂π) :
    (∫ z, patchProb μ loss K (W z) e δ * testFailure a b μ loss K (W z) (δ+2*ε) ∂π) /
      (∫ z, patchProb μ loss K (W z) e δ ∂π) ≤
      tail a b ε + M * tail r c ε / (∫ z, patchProb μ loss K (W z) e δ ∂π) := by
  exact sample_heldout_bound π μ loss K W hb
    (sampleOptimum_joint_of_continuous loss K W hW
      (fun d => hm.comp (measurable_id.prodMk measurable_const)) hu hb)
    e ha hb' har hbc δ he hz

private theorem population_joint_data :
    (∀ r c : ℕ, 0 < r → 0 < c → Measurable (fun p : Z × (Patch r c → Ω) =>
      sampleOptimum loss K (W p.1) p.2)) ∧
    ∀ z, sampleLimit μ loss K (W z) = population μ (cellMean μ loss (W z)) K := by
  refine ⟨sampleOptimum_joint_of_continuous loss K W hW
    (fun d => hm.comp (measurable_id.prodMk measurable_const)) hu hb, fun z =>
    sampleLimit_eq_population μ loss K (W z) ?_ hm hb hu⟩
  exact hW.comp (measurable_const.prodMk measurable_id)

theorem population_measurable :
    Measurable (fun z => population μ (cellMean μ loss (W z)) K) := by
  obtain ⟨hj,he⟩ := population_joint_data μ loss K W hW hm hb hu
  simpa only [he] using sampleLimit_measurable μ loss K W hj

/-- Total variation of the posterior density and the truncated prior.
The fresh test may grow at any rate relative to the observed blocks. -/
theorem population_posterior_tv {T : ℕ → Type*} [∀ n, Fintype (T n)]
    (r c a b M : ℕ → ℕ) (e : ∀ n, Fin (M n) → Patch (r n) (c n) ↪ T n)
    (hr : Tendsto r atTop atTop) (hc : Tendsto c atTop atTop)
    (ha : Tendsto a atTop atTop) (hb' : Tendsto b atTop atTop)
    (hpos : ∀ n, 0 < r n ∧ 0 < c n ∧ 0 < a n ∧ 0 < b n ∧ 0 < M n)
    (hg : Tendsto (fun n => Real.log (M n) / min (r n:ℝ) (c n:ℝ)) atTop (𝓝 0))
    (δ : ℝ) (hboundary : ∀ᵐ z ∂π, population μ (cellMean μ loss (W z)) K ≠ δ)
    (hgood : 0 < π.real {z | population μ (cellMean μ loss (W z)) K < δ}) :
    let p := fun n z => patchProb μ loss K (W z) (e n) δ
    let q := fun z => if population μ (cellMean μ loss (W z)) K < δ then (1:ℝ) else 0
    (∀ᶠ n in atTop, 0 < ∫ z, p n z ∂π) ∧
    Tendsto (fun n => (∫ z, |p n z / (∫ y, p n y ∂π) - q z / (∫ y, q y ∂π)| ∂π) / 2)
      atTop (𝓝 0) ∧
    Tendsto (fun n =>
      (∫ z, p n z * testFailure (a n) (b n) μ loss K (W z) δ ∂π) /
        (∫ z, p n z ∂π)) atTop (𝓝 0) := by
  obtain ⟨hj,he⟩ := population_joint_data μ loss K W hW hm hb hu
  have h := sample_posterior_limit π μ loss K W hb hj r c a b M e hr hc ha hb' hpos hg δ
    (by simpa only [he] using hboundary) (by simpa only [he] using hgood)
  simp only [he] at h
  exact ⟨h.1, by simpa only [zero_div] using h.2.1.div_const 2, h.2.2⟩

/-- Posterior selection itself requires no hypotheses on a test sequence. -/
theorem posterior_tv_only {T : ℕ → Type*} [∀ n, Fintype (T n)]
    (r c M : ℕ → ℕ) (e : ∀ n, Fin (M n) → Patch (r n) (c n) ↪ T n)
    (hr : Tendsto r atTop atTop) (hc : Tendsto c atTop atTop)
    (hpos : ∀ n, 0 < r n ∧ 0 < c n ∧ 0 < M n)
    (hg : Tendsto (fun n => Real.log (M n) / min (r n:ℝ) (c n:ℝ)) atTop (𝓝 0))
    (δ : ℝ) (hboundary : ∀ᵐ z ∂π, population μ (cellMean μ loss (W z)) K ≠ δ)
    (hgood : 0 < π.real {z | population μ (cellMean μ loss (W z)) K < δ}) :
    let p := fun n z => patchProb μ loss K (W z) (e n) δ
    let q := fun z => if population μ (cellMean μ loss (W z)) K < δ then (1:ℝ) else 0
    (∀ᶠ n in atTop, 0 < ∫ z, p n z ∂π) ∧
    Tendsto (fun n => (∫ z, |p n z / (∫ y, p n y ∂π) - q z / (∫ y, q y ∂π)| ∂π) / 2)
      atTop (𝓝 0) := by
  have h := population_posterior_tv π μ loss K W hW hm hb hu r c r c M e hr hc hr hc
    (fun n => ⟨(hpos n).1,(hpos n).2.1,(hpos n).1,(hpos n).2.1,(hpos n).2.2⟩)
    hg δ hboundary hgood
  exact ⟨h.1,h.2.1⟩

end TongWorld.ObserverExtension
end
