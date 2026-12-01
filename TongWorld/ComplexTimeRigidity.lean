import TongWorld.UnboundedMultiplication

/-! # Imaginary-axis rigidity without finite-dimensional spectral assumptions

The right half-plane gives bounded multipliers for nonnegative energy. If the
actual maximal Hamiltonian has a nonzero vector in its range, preserving every
L² norm forces the complex parameter onto the imaginary axis.
-/
namespace TongWorld
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (h : X → ℝ) (hh : Measurable h) (hp : ∀ x, 0 ≤ h x)

def complexEnergyCoefficient (z : ℂ) (x : X) : ℂ := Complex.exp (-z*(h x : ℂ))

theorem complexEnergyCoefficient_norm (z : ℂ) (x : X) :
    ‖complexEnergyCoefficient h z x‖ = Real.exp (-z.re*h x) := by
  simp [complexEnergyCoefficient,Complex.norm_exp,Complex.mul_re]

include hp in
theorem complexEnergyCoefficient_bound (z : ℂ) (hz : 0 ≤ z.re) (x : X) :
    ‖complexEnergyCoefficient h z x‖ ≤ 1 := by
  rw [complexEnergyCoefficient_norm]
  exact Real.exp_le_one_iff.mpr (by nlinarith [hp x])

def complexEnergyAction (z : ℂ) (hz : 0 ≤ z.re) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (boundedMultiplier_memLp μ (complexEnergyCoefficient h z)
    (by unfold complexEnergyCoefficient; fun_prop)
    (complexEnergyCoefficient_bound h hp z hz) f).toLp _

theorem complexEnergyAction_ae (z : ℂ) (hz : 0 ≤ z.re) (f : Lp ℂ 2 μ) :
    complexEnergyAction μ h hh hp z hz f =ᵐ[μ] fun x => complexEnergyCoefficient h z x*f x :=
  MemLp.coeFn_toLp _

/-- Equality in an L² pointwise norm contraction forces pointwise norm equality
almost everywhere. Integrability is obtained from the actual L² elements. -/
theorem l2_contraction_norm_eq_ae (f g : Lp ℂ 2 μ)
    (hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖) (he : ‖g‖ = ‖f‖) :
    ∀ᵐ x ∂μ, ‖g x‖ = ‖f x‖ := by
  have hf := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f).norm).mp (Lp.memLp f).norm
  have hg := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable g).norm).mp (Lp.memLp g).norm
  have hn : 0 ≤ᵐ[μ] fun x => ‖f x‖^2-‖g x‖^2 := by
    filter_upwards [hb] with x hx
    change 0 ≤ ‖f x‖^2-‖g x‖^2
    nlinarith [norm_nonneg (f x),norm_nonneg (g x)]
  have hi : (∫ x, ‖f x‖^2-‖g x‖^2 ∂μ) = 0 := by
    rw [integral_sub hf hg,← l2_norm_sq_integral,← l2_norm_sq_integral,he,sub_self]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (hf.sub hg)).mp hi
  filter_upwards [hz] with x hx
  simp only [Pi.zero_apply] at hx
  nlinarith [norm_nonneg (f x),norm_nonneg (g x)]

/-- Arbitrary-dimensional rigidity for all well-defined bounded complex-time
parameters in the closed right half-plane. -/
theorem complex_time_norm_preserving_iff (z : ℂ) (hz : 0 ≤ z.re)
    (hneq : ∃ f : (energyOperator μ h).domain, energyOperator μ h f ≠ 0) :
    (∀ f : Lp ℂ 2 μ, ‖complexEnergyAction μ h hh hp z hz f‖ = ‖f‖) ↔ z.re = 0 := by
  constructor
  · intro hn
    by_contra hne
    have hzr : 0 < z.re := lt_of_le_of_ne hz (Ne.symm hne)
    obtain ⟨f,hf⟩ := hneq
    have hb : ∀ᵐ x ∂μ, ‖complexEnergyAction μ h hh hp z hz f.val x‖ ≤ ‖f.val x‖ := by
      filter_upwards [complexEnergyAction_ae μ h hh hp z hz f.val] with x hx
      rw [hx,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (complexEnergyCoefficient_bound h hp z hz x)
    have he := l2_contraction_norm_eq_ae μ f.val (complexEnergyAction μ h hh hp z hz f.val)
      hb (hn f.val)
    apply hf
    apply Lp.ext
    filter_upwards [he,complexEnergyAction_ae μ h hh hp z hz f.val,
      energyOperator_ae μ h f,Lp.coeFn_zero ℂ 2 μ] with x hnorm hU hH hzero
    rw [hH,hzero]
    by_cases hx : f.val x = 0
    · simp [hx]
    · rw [hU,norm_mul,complexEnergyCoefficient_norm] at hnorm
      have hnorm' : Real.exp (-z.re*h x) = 1 := by
        apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hx)
        simpa using hnorm
      have hexp : -z.re*h x = 0 := (Real.exp_eq_one_iff _).mp hnorm'
      have hhx : h x = 0 := by nlinarith
      simp [hhx]
  · intro hz0 f
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [complexEnergyAction_ae μ h hh hp z hz f] with x hx
    rw [hx,norm_mul,complexEnergyCoefficient_norm,hz0]
    simp

end
end TongWorld
