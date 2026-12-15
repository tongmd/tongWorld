import TongWorld.ObserverPopulationSelection
import TongWorld.ObserverTV
import TongWorld.ObserverConditioning

/-! # From density convergence to conditional probabilities of events -/

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory
namespace TongWorld.ObserverExtension

variable {Z : Type*} [MeasurableSpace Z] (π : Measure Z) [IsProbabilityMeasure π]

theorem event_tv_transfer (p : ℕ → Z → ℝ) (S : Set Z) (hs : MeasurableSet S)
    (hpos : 0 < π.real S) (hi : ∀ n, Integrable (p n) π)
    (hp : ∀ᶠ n in atTop, 0 < ∫ z, p n z ∂π)
    (F : ℕ → Set Z → ℝ)
    (hF : ∀ n, 0 < (∫ z, p n z ∂π) → ∀ B : Set Z, MeasurableSet B →
      F n B = ∫ z in B, p n z / (∫ y, p n y ∂π) ∂π)
    (ht : let q := S.indicator (fun _ => (1:ℝ))
          Tendsto (fun n => (∫ z, |p n z / (∫ y, p n y ∂π) - q z / (∫ y, q y ∂π)| ∂π) / 2)
            atTop (𝓝 0)) :
    Tendsto (fun n => sSup {d : ℝ | ∃ B : Set Z, MeasurableSet B ∧
      d = |F n B - (cond π S).real B|}) atTop (𝓝 0) := by
  let q := S.indicator (fun _ => (1:ℝ))
  have hq : Integrable q π := (integrable_const _).indicator hs
  have hqi : (∫ z, q z ∂π) = π.real S := integral_indicator_one hs
  have hcond (B : Set Z) :
      (cond π S).real B = ∫ z in B, q z / (∫ y, q y ∂π) ∂π := by
    rw [integral_div, hqi, show (∫ z in B, q z ∂π) = (π.restrict B).real S from integral_indicator_one hs,
      measureReal_def,cond_apply hs,ENNReal.toReal_mul,
      ENNReal.toReal_inv,measureReal_def,Measure.restrict_apply hs,measureReal_def]
    exact (div_eq_inv_mul _ _).symm
  refine ht.congr' ?_
  filter_upwards [hp] with n hn
  let f := fun z => p n z / (∫ y, p n y ∂π)
  let g := fun z => q z / (∫ y, q y ∂π)
  have hfg : (∫ z, f z ∂π) = (∫ z, g z ∂π) := by
    dsimp only [f,g]
    rw [integral_div,integral_div,div_self hn.ne',hqi,div_self hpos.ne']
  refine (density_tv_eq_half_L1 π f g ((hi n).div_const _) (hq.div_const _) hfg).symm.trans ?_
  apply congrArg sSup
  ext d
  constructor
  · rintro ⟨B,hB,rfl⟩
    exact ⟨B,hB,by rw [hF n hn B hB,hcond B]⟩
  · rintro ⟨B,hB,rfl⟩
    exact ⟨B,hB,by rw [hF n hn B hB,hcond B]⟩

variable {Ω Y D : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace D] [MetricSpace D] [CompactSpace D] [Nonempty D]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (loss : Y → D → ℝ) (K : Type*) [Fintype K] [Nonempty K]
    [MeasurableSpace K] [MeasurableSingletonClass K]

variable (W : Z → Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Z × Ω × Ω × Ω => W p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hm : Measurable (fun p : Y × D => loss p.1 p.2))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)
    (hu : ∀ y, Continuous (loss y))

include hW hm hb hu


theorem posterior_event_limit {T : ℕ → Type*} [∀ n, Fintype (T n)]
    (r c M a b : ℕ → ℕ) (e : ∀ n, Fin (M n) → Patch (r n) (c n) ↪ T n)
    (hr : Tendsto r atTop atTop) (hc : Tendsto c atTop atTop)
    (hpos : ∀ n, 0 < r n ∧ 0 < c n ∧ 0 < M n)
    (hg : Tendsto (fun n => Real.log (M n) / min (r n:ℝ) (c n:ℝ)) atTop (𝓝 0))
    (δ : ℝ) (hboundary : ∀ᵐ z ∂π, population μ (cellMean μ loss (W z)) K ≠ δ)
    (hgood : 0 < π.real {z | population μ (cellMean μ loss (W z)) K < δ}) :
    let S := {z | population μ (cellMean μ loss (W z)) K < δ}
    Tendsto (fun n =>
      let post := cond (experimentLaw π μ (T n) (a n) (b n))
        (trainingEvent loss K W (e n) δ (a n) (b n))
      sSup {d : ℝ | ∃ B : Set Z, MeasurableSet B ∧
        d = |post.real (Prod.fst ⁻¹' B) - (cond π S).real B|}) atTop (𝓝 0) := by
  let p := fun n z => patchProb μ loss K (W z) (e n) δ
  let S := {z | population μ (cellMean μ loss (W z)) K < δ}
  have hs : MeasurableSet S :=
    measurableSet_lt (population_measurable μ loss K W hW hm hb hu) measurable_const
  have hj := sampleOptimum_joint_of_continuous loss K W hW
    (fun d => hm.comp (measurable_id.prodMk measurable_const)) hu hb
  obtain ⟨hp,ht⟩ := posterior_tv_only π μ loss K W hW hm hb hu r c M e hr hc hpos hg δ
    hboundary hgood
  refine event_tv_transfer π p S hs hgood (fun n =>
    patchProb_integrable π μ loss K W hj (e n) δ (hpos n).1 (hpos n).2.1)
    hp (fun n B => (cond (experimentLaw π μ (T n) (a n) (b n))
      (trainingEvent loss K W (e n) δ (a n) (b n))).real (Prod.fst ⁻¹' B)) ?_ ?_
  · exact fun n _ _ hB => posterior_parameter π μ loss K W hj (e n) δ
      (hpos n).1 (hpos n).2.1 (a n) (b n) hB
  · simpa only [S,Set.indicator,Set.mem_setOf_eq] using ht

end TongWorld.ObserverExtension
end
