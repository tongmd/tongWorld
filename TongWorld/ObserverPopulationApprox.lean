import TongWorld.ObserverStepTest
import TongWorld.ObserverStepFrequency
import TongWorld.ObserverCellLimit

/-! # Recovering the population optimum from finite sample optima

The population code may be chosen separately at every sample in the
finite-type comparison. Only the resulting scalar inequality is integrated.
No measurable choice of empirical minimizers is required.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace TongWorld.ObserverExtension

private theorem correction_integral {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsProbabilityMeasure ν] {F G : A × A → ℝ} {f g : A → ℝ}
    (hF : Integrable F (ν.prod ν)) (hG : Integrable G (ν.prod ν))
    (hf : Integrable f ν) (hg : Integrable g ν) {a b : ℝ}
    (hh : ∀ p : A × A, a ≤ F p + G p + f p.1 / 2 + g p.2 / 2 + b) :
    a ≤ (∫ p, F p ∂ν.prod ν) + (∫ p, G p ∂ν.prod ν) +
        (∫ x, f x ∂ν) / 2 + (∫ x, g x ∂ν) / 2 + b := by
  have h1 : Integrable (fun p : A × A => f p.1) (ν.prod ν) := by
    simpa using hf.mul_prod (integrable_const (1:ℝ) (μ := ν))
  have h2 : Integrable (fun p : A × A => g p.2) (ν.prod ν) := by
    simpa using (integrable_const (1:ℝ) (μ := ν)).mul_prod hg
  have h := integral_mono (integrable_const a)
    ((((hF.add hG).add (h1.div_const 2)).add (h2.div_const 2)).add (integrable_const b)) hh
  rw [integral_add' (((hF.add hG).add (h1.div_const 2)).add (h2.div_const 2)) (integrable_const b),
    integral_add' ((hF.add hG).add (h1.div_const 2)) (h2.div_const 2),
    integral_add' (hF.add hG) (h1.div_const 2), integral_add' hF hG,
    integral_div, integral_div, integral_fun_fst, integral_fun_snd] at h
  simpa using h

variable {Ω Y D : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (loss : Y → D → ℝ) (K : Type*)
    [Fintype K] [MeasurableSpace K] [Fintype D] [Nonempty K] [Nonempty D]
    (W : Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (hm : ∀ d, Measurable (fun y => loss y d))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1)

include hW hm hb

theorem population_rectangle_bound {a b n : ℕ} (hn : 0 < n)
    (f : Ω → Fin a) (g : Ω → Fin b) (P : Fin a → Fin b → D → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hP : ∀ i j d, 0 ≤ P i j d ∧ P i j d ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    population μ (cellMean μ loss W) K ≤ sampleMean (Fin n) (Fin n) μ loss K W +
      (∫ x, freqError (Fin n) μ f x ∂samples μ (Fin n)) / 2 +
      (∫ x, freqError (Fin n) μ g x ∂samples μ (Fin n)) / 2 +
      2 * (∫ p, rectangleError f g (cellMean μ loss W) P p ∂μ.prod μ) + t +
      (Fintype.card K : ℝ)^n * (Fintype.card D : ℝ)^(n * Fintype.card K) *
        Real.exp (-2 * (n : ℝ) * n * t^2) := by
  letI : NeZero n := ⟨hn.ne'⟩
  let L := cellMean μ loss W
  let E := rectangleError f g L P
  let C := (Fintype.card K : ℝ)^n * (Fintype.card D : ℝ)^(n * Fintype.card K) *
    Real.exp (-2 * (n : ℝ) * n * t^2)
  have hL : ∀ u v d, 0 ≤ L u v d ∧ L u v d ≤ 1 := cellMean_mem μ loss W hb
  have hmL := cellMean_measurable μ loss W hW hm
  have hsf : ∀ i, MeasurableSet {x | f x = i} := fun i => hf (measurableSet_singleton i)
  have hsg : ∀ j, MeasurableSet {x | g x = j} := fun j => hg (measurableSet_singleton j)
  obtain ⟨hc,hec⟩ := sampleMean_split μ loss K W (sampleIntegrable μ loss K W hW hm hb n n hn hn)
  obtain ⟨ha,hea⟩ := sampled_avg μ (Fin n) (Fin n) E
    (rectangle_error_integrable μ L hmL hL f g P hf hg hP)
  refine (correction_integral hc ha (freqError_integrable (Fin n) μ f hsf)
    (freqError_integrable (Fin n) μ g hsg) (b := (∫ p, E p ∂μ.prod μ) + t + C) ?_).trans ?_
  · rintro ⟨u,v⟩
    obtain ⟨s,b',hp⟩ := step_purification_tv K P (fun i => μ.real {x | f x = i})
      (fun j => μ.real {x | g x = j}) (fun i => f (u i)) (fun j => g (v j)) hP
      (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)
      (typeProbability_sum μ f hsf) (typeProbability_sum μ g hsg)
    have hstep := (population_step_test μ f g hf hg L P hL hmL hP s b').trans
      (add_le_add_right hp _)
    have hsample := sample_step_test f g L P hP K u v
    have hcell := le_cellOptimum_integral_add μ loss K W hW hm hb u v ht
    simp only [Fintype.card_fin] at hcell
    dsimp only [conditionalOptimum, freqError, E, L, C, samples] at hstep hsample ⊢
    linarith only [hstep,hsample,hcell]
  · rw [hec,hea]
    dsimp only [E,L,C]
    exact le_of_eq (by ring)

/-- Finite prediction sets. The sample optimum includes fitting independent
cell noise after observing the whole array. -/
theorem population_le_sampleLimit_finite :
    population μ (cellMean μ loss W) K ≤ sampleLimit μ loss K W := by
  by_contra! h
  let t := (population μ (cellMean μ loss W) K - sampleLimit μ loss K W) / 4
  have ht : 0 < t := div_pos (sub_pos.mpr h) (by norm_num)
  obtain ⟨a,b,_,_,f,g,P,hf,hg,hP,he⟩ := rectangle_approx μ (cellMean μ loss W)
    (cellMean_measurable μ loss W hW hm) (cellMean_mem μ loss W hb) ht
  let e := ∫ p, rectangleError f g (cellMean μ loss W) P p ∂μ.prod μ
  have hsf : ∀ i, MeasurableSet {x | f x = i} := fun i => hf (measurableSet_singleton i)
  have hsg : ∀ j, MeasurableSet {x | g x = j} := fun j => hg (measurableSet_singleton j)
  have hlim := (((((sampleMean_tendsto μ loss K W hW hm hb (r := id) (c := id)
    tendsto_id tendsto_id).add ((freqError_limit μ f hsf).div_const 2)).add
    ((freqError_limit μ g hsg).div_const 2)).add_const (2 * e)).add_const t).add
    (cellPenalty_diag_tendsto K D ht)
  have hle := ge_of_tendsto hlim (show ∀ᶠ n : ℕ in atTop, population μ (cellMean μ loss W) K ≤ _
    from (eventually_gt_atTop 0).mono fun n hn =>
      population_rectangle_bound μ loss K W hW hm hb hn f g P hf hg hP ht)
  change e < t at he
  unfold t at hle he
  linarith

end TongWorld.ObserverExtension
end
