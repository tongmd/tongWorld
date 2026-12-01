import TongWorld.ComplexTimeRigidity

/-! # Norm rigidity for every everywhere-defined complex-time realization

For negative real time an operator need not exist on all of L². Whenever an
actual everywhere-defined map realizes the exponential multiplier, its inverse
composition with the bounded positive-time map proves the same rigidity.
-/
namespace TongWorld
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (h : X → ℝ) (hh : Measurable h) (hp : ∀ x, 0 ≤ h x)

include hh hp in
theorem complex_time_realization_norm_preserving_iff (z : ℂ)
    (C : Lp ℂ 2 μ → Lp ℂ 2 μ)
    (hC : ∀ f, C f =ᵐ[μ] fun x => complexEnergyCoefficient h z x*f x)
    (hneq : ∃ f : (energyOperator μ h).domain, energyOperator μ h f ≠ 0) :
    (∀ f, ‖C f‖ = ‖f‖) ↔ z.re = 0 := by
  constructor
  · intro hn
    by_cases hz : 0 ≤ z.re
    · apply (complex_time_norm_preserving_iff μ h hh hp z hz hneq).mp
      intro f
      have he : C f = complexEnergyAction μ h hh hp z hz f := by
        apply Lp.ext
        exact (hC f).trans (complexEnergyAction_ae μ h hh hp z hz f).symm
      rw [← he]
      exact hn f
    · have hzn : 0 ≤ (-z).re := by simp only [Complex.neg_re]; linarith
      have hinv (f : Lp ℂ 2 μ) : C (complexEnergyAction μ h hh hp (-z) hzn f) = f := by
        apply Lp.ext
        filter_upwards [hC (complexEnergyAction μ h hh hp (-z) hzn f),
          complexEnergyAction_ae μ h hh hp (-z) hzn f] with x hc ha
        rw [hc,ha,← mul_assoc]
        have he : complexEnergyCoefficient h z x*complexEnergyCoefficient h (-z) x = 1 := by
          unfold complexEnergyCoefficient
          rw [← Complex.exp_add]
          convert Complex.exp_zero using 1
          congr 1
          ring
        rw [he,one_mul]
      have he : (-z).re = 0 := (complex_time_norm_preserving_iff μ h hh hp (-z) hzn hneq).mp
        (fun f => by have hf := hn (complexEnergyAction μ h hh hp (-z) hzn f)
                     rw [hinv] at hf
                     exact hf.symm)
      simpa only [Complex.neg_re,neg_eq_zero] using he
  · intro hz f
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [hC f] with x hx
    rw [hx,norm_mul,complexEnergyCoefficient_norm,hz]
    simp

end
end TongWorld
