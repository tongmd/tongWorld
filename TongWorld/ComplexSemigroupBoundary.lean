import TongWorld.ComplexTimeRigidity
import TongWorld.PositiveSemigroupContinuity

/-! # One complex-time family with positive semigroup and unitary boundary -/
namespace TongWorld
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (h : X → ℝ) (hh : Measurable h) (hp : ∀ x, 0 ≤ h x)

theorem complexEnergyCoefficient_split (z : ℂ) (x : X) :
    complexEnergyCoefficient h z x = heatCoefficient h z.re x*energyPhase h z.im x := by
  unfold complexEnergyCoefficient heatCoefficient energyPhase
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem complexEnergyAction_split (z : ℂ) (hz : 0 ≤ z.re) (f : Lp ℂ 2 μ) :
    complexEnergyAction μ h hh hp z hz f =
      heatAction μ h hh hp z.re hz (energyAction μ h hh z.im f) := by
  apply Lp.ext
  filter_upwards [complexEnergyAction_ae μ h hh hp z hz f,
    heatAction_ae μ h hh hp z.re hz (energyAction μ h hh z.im f),
    energyAction_ae μ h hh z.im f] with x hc ht hu
  rw [hc,ht,hu,complexEnergyCoefficient_split,mul_assoc]

def complexEnergyOperator (z : ℂ) (hz : 0 ≤ z.re) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (heatOperator μ h hh hp z.re hz).comp (energyIsometry μ h hh z.im).toContinuousLinearMap

theorem complexEnergyOperator_apply (z : ℂ) (hz : 0 ≤ z.re) (f : Lp ℂ 2 μ) :
    complexEnergyOperator μ h hh hp z hz f = complexEnergyAction μ h hh hp z hz f :=
  (complexEnergyAction_split μ h hh hp z hz f).symm

theorem complexEnergyOperator_semigroup (z w : ℂ) (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    complexEnergyOperator μ h hh hp (z+w) (add_nonneg hz hw) =
      complexEnergyOperator μ h hh hp z hz * complexEnergyOperator μ h hh hp w hw := by
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.mul_apply]
  simp only [complexEnergyOperator_apply]
  apply Lp.ext
  filter_upwards [complexEnergyAction_ae μ h hh hp (z+w) (add_nonneg hz hw) f,
    complexEnergyAction_ae μ h hh hp z hz (complexEnergyAction μ h hh hp w hw f),
    complexEnergyAction_ae μ h hh hp w hw f] with x hzw hz' hw'
  rw [hzw,hz',hw']
  have hc : complexEnergyCoefficient h (z+w) x =
      complexEnergyCoefficient h z x*complexEnergyCoefficient h w x := by
    unfold complexEnergyCoefficient
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hc,mul_assoc]

/-- The imaginary boundary of the bounded complex-time family is the actual
unitary evolution, not just a matching scalar spectrum. -/
theorem complexEnergyOperator_imaginary (t : ℝ) (f : Lp ℂ 2 μ) :
    complexEnergyOperator μ h hh hp ((t : ℂ)*Complex.I) (by simp) f =
      energyUnitary μ h hh t f := by
  rw [complexEnergyOperator_apply,complexEnergyAction_split]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,
    Complex.I_im,zero_mul,sub_self,Complex.mul_im,mul_one,add_zero]
  change heatOperator μ h hh hp 0 le_rfl (energyAction μ h hh t f) = energyAction μ h hh t f
  rw [heatOperator_zero]
  rfl

/-- Strong approach to every imaginary boundary point from the right. -/
theorem complexEnergyOperator_boundary_continuous (t : ℝ) (f : Lp ℂ 2 μ) :
    Continuous (fun ε : ℝ≥0 => complexEnergyOperator μ h hh hp
      (((ε : ℝ) : ℂ)+(t : ℂ)*Complex.I) (by simpa using ε.property) f) := by
  have he : (fun ε : ℝ≥0 => complexEnergyOperator μ h hh hp
      (((ε : ℝ) : ℂ)+(t : ℂ)*Complex.I) (by simpa using ε.property) f) =
      fun ε : ℝ≥0 => heatAction μ h hh hp ε ε.property (energyAction μ h hh t f) := by
    funext ε
    rw [complexEnergyOperator_apply,complexEnergyAction_split]
    simp
  rw [he]
  exact heatAction_continuous μ h hh hp (energyAction μ h hh t f)

end
end TongWorld
