import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrating out a single cell input -/

noncomputable section
open MeasureTheory
namespace TongWorld.ObserverExtension

variable {Ω Y D : Type*} [MeasurableSpace Ω]

/-- Expected loss at fixed row and column inputs, for one fixed readout. -/
def cellMean (μ : Measure Ω) (loss : Y → D → ℝ) (W : Ω → Ω → Ω → Y)
    (u v : Ω) (d : D) : ℝ :=
  ∫ e, loss (W u v e) d ∂μ

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (loss : Y → D → ℝ) (W : Ω → Ω → Ω → Y)

theorem cellMean_mem (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1) (u v : Ω) (d : D) :
    cellMean μ loss W u v d ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun _ => (hb _ d).1, ?_⟩
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun e => (hb (W u v e) d).1)
    (integrable_const (1 : ℝ) (μ := μ))
    (Filter.Eventually.of_forall fun e => (hb (W u v e) d).2)).trans_eq (by simp)

variable [MeasurableSpace Y]
    (hW : Measurable (fun p : Ω × Ω × Ω => W p.1 p.2.1 p.2.2))
    (hm : ∀ d, Measurable (fun y => loss y d))

include hW hm

theorem cellMean_measurable (d : D) :
    Measurable (fun p : Ω × Ω => cellMean μ loss W p.1 p.2 d) := by
  have hf : Measurable (fun p : (Ω × Ω) × Ω => loss (W p.1.1 p.1.2 p.2) d) :=
    (hm d).comp (hW.comp (by fun_prop : Measurable
      (fun p : (Ω × Ω) × Ω => (p.1.1, p.1.2, p.2))))
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem cellMean_measurable_pi :
    Measurable (fun p : Ω × Ω => cellMean μ loss W p.1 p.2) :=
  measurable_pi_lambda _ (cellMean_measurable μ loss W hW hm)

end TongWorld.ObserverExtension
end
