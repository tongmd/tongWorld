import TongWorld.RecordResolvent
import TongWorld.RecordEstimate

/-! # Real error bounds for the normalized adjugate column -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {I : Type*} [AddCommGroup I] [Fintype I] [DecidableEq I]

/-- The contribution of the zero eigenvalues fixes the rational offset.
The determinant bound uses its absolute value, while the column retains
the signed determinant as its denominator. -/
theorem spectral_error (w : I → ℤ) (b : ℕ) (z : ℤ) (hb : 0 < b)
    (hzero : ∀ i : I, (∑ χ ∈ (activeCharacters w)ᶜ, χ i) =
      (Fintype.card I:ℂ) * ((z:ℂ)/b)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℕ, C ≤ (t:ℝ) → (recordSystem w t).det ≠ 0 →
      let D := (recordSystem w t).det
      (D.natAbs:ℝ) ≤ (C*t)^(activeCharacters w).card ∧
      ∀ i : I, (Fintype.card I:ℝ) * |(recordColumn w t i:ℝ)/D - (z:ℝ)/b| ≤ C/t := by
  obtain ⟨C,hC,hbound⟩ := record_estimate w
  refine ⟨C,hC,?_⟩
  intro t ht hd
  obtain ⟨hprod,hsum⟩ := hbound t ht
  rw [← record_det, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at hprod
  refine ⟨by simpa only [Nat.cast_natAbs, Int.cast_abs] using hprod,?_⟩
  intro i
  have hratio : (((z:ℝ)/b:ℝ):ℂ) = (z:ℂ)/b := by
    apply (eq_div_iff (Nat.cast_ne_zero.mpr hb.ne')).mpr
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, div_mul_cancel₀ _ (by positivity),
      Complex.ofReal_intCast]
  have herr := hsum i
  rw [← record_column w t hd, hzero i, ← mul_sub, norm_mul, Complex.norm_natCast,
    ← hratio, ← Complex.ofReal_intCast, ← Complex.ofReal_intCast,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at herr
  exact herr

end TongWorld.ArithmeticCuts
