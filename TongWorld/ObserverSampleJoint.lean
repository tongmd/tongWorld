import TongWorld.ObserverSampleCompact
import TongWorld.ObserverPatches

/-! # Joint measurability with continuous readout losses

The dense sequence is fixed in the readout space independently of both
the directing variable and the sampled array.
-/

namespace TongWorld.ObserverExtension

variable {Z Ω Y D : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] [MeasurableSpace Y]
  [TopologicalSpace D] [TopologicalSpace.SeparableSpace D] [Nonempty D]

/-- The empirical optimum is jointly measurable in the directing variable
and the sample, even when readouts range over an uncountable space. -/
theorem sampleOptimum_joint_of_continuous
    (loss : Y → D → ℝ) (K : Type*) [Fintype K] [Nonempty K] (W : Z → Ω → Ω → Ω → Y)
    (hW : Measurable (fun p : Z × Ω × Ω × Ω => W p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hm : ∀ d, Measurable (fun y => loss y d)) (hcont : ∀ y, Continuous (loss y))
    (hb : ∀ y d, 0 ≤ loss y d ∧ loss y d ≤ 1) :
    ∀ r c : ℕ, 0 < r → 0 < c → Measurable (fun p : Z × (Patch r c → Ω) =>
      sampleOptimum loss K (W p.1) p.2) := by
  intro r c hr hc
  let L (y : Y) (i : ℕ) := loss y (TopologicalSpace.denseSeq D i)
  have he : (fun p : Z × (Patch r c → Ω) => sampleOptimum loss K (W p.1) p.2) =
      (fun p => sampleOptimum L K (W p.1) p.2) :=
    funext (fun p => optimum_eq_denseSeq loss (sampleArray (W p.1) p.2) K hcont
      (fun y d => (hb y d).1))
  rw [he]
  exact sampleOptimum_joint_measurable L K W hW
    (fun i => hm (TopologicalSpace.denseSeq D i)) r c hr hc

end TongWorld.ObserverExtension
