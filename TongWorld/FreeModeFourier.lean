import Mathlib

/-! # The actual Fourier transform of the Euclidean free-mode covariance

The transform uses angular frequency, exp(-ikx), with inverse convention dk/(2π).
The integral and its absolute integrability are proved by the two half-line
complex exponential integrals.
-/
namespace TongWorld
open MeasureTheory
noncomputable section

def freeModeCovariance (ω x : ℝ) : ℂ := (Real.exp (-ω*|x|) : ℂ)/((2*ω : ℝ) : ℂ)

def freeModeFourierIntegrand (ω k x : ℝ) : ℂ :=
  Complex.exp (-Complex.I*(k : ℂ)*(x : ℂ))*freeModeCovariance ω x

theorem free_mode_fourier (ω : ℝ) (hω : 0 < ω) (k : ℝ) :
    Integrable (freeModeFourierIntegrand ω k) ∧
      (∫ x : ℝ, freeModeFourierIntegrand ω k x) = ((k^2+ω^2 : ℝ) : ℂ)⁻¹ := by
  let a : ℂ := (ω : ℂ)-Complex.I*(k : ℂ)
  let b : ℂ := -(ω : ℂ)-Complex.I*(k : ℂ)
  have ha : 0 < a.re := by simpa [a,Complex.mul_re] using hω
  have hb : b.re < 0 := by simpa [b,Complex.mul_re] using neg_neg_of_pos hω
  have hl (x : ℝ) (hx : x ≤ 0) : freeModeFourierIntegrand ω k x =
      Complex.exp (a*(x : ℂ))/((2*ω : ℝ) : ℂ) := by
    unfold freeModeFourierIntegrand freeModeCovariance
    rw [abs_of_nonpos hx,Complex.ofReal_exp,← mul_div_assoc,← Complex.exp_add]
    congr 2
    dsimp [a]
    push_cast
    ring
  have hr (x : ℝ) (hx : 0 < x) : freeModeFourierIntegrand ω k x =
      Complex.exp (b*(x : ℂ))/((2*ω : ℝ) : ℂ) := by
    unfold freeModeFourierIntegrand freeModeCovariance
    rw [abs_of_pos hx,Complex.ofReal_exp,← mul_div_assoc,← Complex.exp_add]
    congr 2
    dsimp [b]
    push_cast
    ring
  have hel : freeModeFourierIntegrand ω k =ᵐ[volume.restrict (Set.Iic 0)]
      fun x => Complex.exp (a*(x : ℂ))/((2*ω : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    exact hl x hx
  have her : freeModeFourierIntegrand ω k =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x => Complex.exp (b*(x : ℂ))/((2*ω : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hr x hx
  have hil : IntegrableOn (freeModeFourierIntegrand ω k) (Set.Iic 0) :=
    ((integrableOn_exp_mul_complex_Iic ha 0).div_const _).congr hel.symm
  have hir : IntegrableOn (freeModeFourierIntegrand ω k) (Set.Ioi 0) :=
    ((integrableOn_exp_mul_complex_Ioi hb 0).div_const _).congr her.symm
  refine ⟨?_,?_⟩
  · have hi := hil.union hir
    simpa only [Set.Iic_union_Ioi,integrableOn_univ] using hi
  · rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := 0),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hil hir,
      integral_congr_ae hel,integral_congr_ae her,
      integral_div,integral_div,integral_exp_mul_complex_Iic ha,
      integral_exp_mul_complex_Ioi hb]
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    have han : a ≠ 0 := by intro hz; rw [hz,Complex.zero_re] at ha; linarith
    have hbn : b ≠ 0 := by intro hz; rw [hz,Complex.zero_re] at hb; linarith
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    have hd : ((k^2+ω^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by nlinarith [sq_nonneg k])
    dsimp [a,b] at *
    push_cast at *
    field_simp (discharger := simp_all) [han,hbn,hωc,hd]
    ring_nf
    simp [Complex.I_sq]

end
end TongWorld
