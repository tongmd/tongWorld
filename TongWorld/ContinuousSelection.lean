import Mathlib

/-! # Observer selection on continuous and infinite candidate spaces
All probabilities below are densities with respect to the specified measure.
Integrability assumptions are explicit and normalizers are proved positive. -/
namespace TongWorld
open MeasureTheory

/-- The inverse-weight prior realizes any normalized target density whenever
its inverse-weight density is integrable. This includes infinite underlying
measures and zero target density on arbitrary regions. -/
theorem continuous_anthropic_nonidentifiability {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (q w : X → ℝ) (hq : ∀ x, 0 ≤ q x) (hw : ∀ x, 0 < w x)
    (hqi : Integrable q μ) (hqs : ∫ x, q x ∂μ = 1)
    (hraw : Integrable (fun x => q x / w x) μ) :
    ∃ prior : X → ℝ,
      (∀ x, 0 ≤ prior x) ∧ Integrable prior μ ∧ (∫ x, prior x ∂μ = 1) ∧
      Integrable (fun x => prior x * w x) μ ∧
      (0 < ∫ x, prior x * w x ∂μ) ∧
      ∀ x, (prior x * w x) / (∫ y, prior y * w y ∂μ) = q x := by
  let Z := ∫ x, q x / w x ∂μ
  have hZ0 : 0 ≤ Z := integral_nonneg (fun x => div_nonneg (hq x) (hw x).le)
  have hZ : 0 < Z := by
    rcases eq_or_lt_of_le hZ0 with hz | hz
    · have hraw0 : (fun x => q x / w x) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => div_nonneg (hq x) (hw x).le) hraw).mp hz.symm
      have hq0 : q =ᵐ[μ] 0 := by
        filter_upwards [hraw0] with x hx
        exact (div_eq_zero_iff.mp hx).resolve_right (hw x).ne'
      have he := integral_congr_ae hq0
      simp only [integral_zero] at he
      rw [hqs] at he
      norm_num at he
    · exact hz
  let prior := fun x => (q x / w x) / Z
  have hc (x : X) : prior x * w x = q x / Z := by
    dsimp [prior]
    field_simp [(hw x).ne', hZ.ne']
    ring
  have hmass : (∫ x, prior x * w x ∂μ) = 1 / Z := by
    simp_rw [hc]
    rw [integral_div, hqs]
  refine ⟨prior, fun x => div_nonneg (div_nonneg (hq x) (hw x).le) hZ.le,
    hraw.div_const Z, ?_, ?_, ?_, ?_⟩
  · change (∫ x, (q x / w x) / Z ∂μ) = 1
    rw [integral_div]
    exact div_self hZ.ne'
  · simp_rw [hc]
    exact hqi.div_const Z
  · rw [hmass]
    exact one_div_pos.mpr hZ
  · intro x
    rw [hc, hmass]
    field_simp [hZ.ne']

/-- In an infinite or continuous candidate space, inverse-weight integrability
is exactly the obstruction to realizing a target by a normalized prior. -/
theorem inverse_weight_integrable_iff_realizable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (q w : X → ℝ) (hq : ∀ x, 0 ≤ q x) (hw : ∀ x, 0 < w x)
    (hqi : Integrable q μ) (hqs : ∫ x, q x ∂μ = 1) :
    Integrable (fun x => q x / w x) μ ↔
      ∃ prior : X → ℝ,
        (∀ x, 0 ≤ prior x) ∧ Integrable prior μ ∧ (∫ x, prior x ∂μ = 1) ∧
        Integrable (fun x => prior x * w x) μ ∧
        (0 < ∫ x, prior x * w x ∂μ) ∧
        ∀ x, (prior x * w x) / (∫ y, prior y * w y ∂μ) = q x := by
  constructor
  · exact continuous_anthropic_nonidentifiability μ q w hq hw hqi hqs
  · rintro ⟨prior, _, hi, _, _, hZ, hpost⟩
    have he (x : X) : q x / w x = prior x / (∫ y, prior y * w y ∂μ) := by
      rw [← hpost x]
      field_simp [(hw x).ne', hZ.ne']
      ring
    simp_rw [he]
    exact hi.div_const _

/-- Algebraic reweighting identity for Lean's totalized integrals. The
probability-density theorem below supplies normalization, nonnegativity,
integrability, and the actual centered covariance. -/
theorem continuous_observer_expectation_shift {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (q z f : X → ℝ)
    (hZ : (∫ x, q x * z x ∂μ) ≠ 0) :
    (∫ x, (q x * z x / (∫ y, q y * z y ∂μ)) * f x ∂μ) -
      (∫ x, q x * f x ∂μ) =
      ((∫ x, q x * (f x * z x) ∂μ) -
        (∫ x, q x * f x ∂μ) * (∫ x, q x * z x ∂μ)) /
          (∫ x, q x * z x ∂μ) := by
  have he (x : X) : (q x * z x / (∫ y, q y * z y ∂μ)) * f x =
      q x * (f x * z x) / (∫ y, q y * z y ∂μ) := by ring
  simp_rw [he]
  rw [integral_div]
  field_simp
  ring

/-- A normalized nonnegative density and nonnegative selection weight produce
a normalized posterior. For integrable observables and products, the shift
is the actual centered covariance divided by the positive evidence. -/
theorem continuous_observer_probability_update {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (q z f : X → ℝ)
    (hq : ∀ x, 0 ≤ q x) (hz : ∀ x, 0 ≤ z x)
    (hqi : Integrable q μ) (hqs : ∫ x, q x ∂μ = 1)
    (hzi : Integrable (fun x => q x * z x) μ)
    (hfi : Integrable (fun x => q x * f x) μ)
    (hfzi : Integrable (fun x => q x * (f x * z x)) μ)
    (hZ : 0 < ∫ x, q x * z x ∂μ) :
    let Z := ∫ x, q x * z x ∂μ
    let m := ∫ x, q x * f x ∂μ
    let posterior := fun x => q x * z x / Z
    (∀ x, 0 ≤ posterior x) ∧ Integrable posterior μ ∧
      (∫ x, posterior x ∂μ = 1) ∧
      Integrable (fun x => posterior x * f x) μ ∧
      (∫ x, posterior x * f x ∂μ) - m =
        (∫ x, q x * (f x - m) * (z x - Z) ∂μ) / Z := by
  dsimp only
  let Z := ∫ x, q x * z x ∂μ
  let m := ∫ x, q x * f x ∂μ
  have hterm (x : X) : (q x * z x / Z) * f x = q x * (f x * z x) / Z := by ring
  have hc (x : X) : q x * (f x - m) * (z x - Z) =
      q x * (f x * z x) - m * (q x * z x) - Z * (q x * f x) + (m * Z) * q x := by ring
  have hcov : (∫ x, q x * (f x - m) * (z x - Z) ∂μ) =
      (∫ x, q x * (f x * z x) ∂μ) - m * Z := by
    simp_rw [hc]
    have h₁ := integral_add ((hfzi.sub (hzi.const_mul m)).sub (hfi.const_mul Z)) (hqi.const_mul (m * Z))
    have h₂ := integral_sub (hfzi.sub (hzi.const_mul m)) (hfi.const_mul Z)
    have h₃ := integral_sub hfzi (hzi.const_mul m)
    simp only [Pi.sub_apply] at h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp only [integral_const_mul, hqs]
    change (∫ x, q x * (f x * z x) ∂μ) - m * Z - Z * m + (m * Z) * 1 = _
    ring
  refine ⟨fun x => div_nonneg (mul_nonneg (hq x) (hz x)) hZ.le,
    hzi.div_const _, ?_, ?_, ?_⟩
  · rw [integral_div, div_self hZ.ne']
  · change Integrable (fun x => (q x * z x / Z) * f x) μ
    simp_rw [hterm]
    exact hfzi.div_const Z
  · change (∫ x, (q x * z x / Z) * f x ∂μ) - m = _
    rw [hcov]
    exact continuous_observer_expectation_shift μ q z f hZ.ne'

end TongWorld
