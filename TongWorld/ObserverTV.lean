import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Total variation for integrable densities of equal mass

The event where a measurable representative of the difference is
nonnegative attains the supremum. The reference measure need not be finite.
-/

open MeasureTheory
namespace TongWorld.ObserverExtension

variable {Z : Type*} [MeasurableSpace Z] (π : Measure Z) (f g : Z → ℝ)
    (hf : Integrable f π) (hg : Integrable g π)
    (he : (∫ z, f z ∂π) = ∫ z, g z ∂π)

include hf hg he

/-- An event attains half the integral of the absolute difference,
and every measurable event has discrepancy bounded by that value. -/
theorem density_tv_isGreatest :
    IsGreatest {d : ℝ | ∃ S : Set Z, MeasurableSet S ∧
      d = |(∫ z in S, f z ∂π) - (∫ z in S, g z ∂π)|}
      ((∫ z, |f z - g z| ∂π) / 2) := by
  let h (z : Z) := f z - g z
  have hi : Integrable h π := hf.sub hg
  have hzero : (∫ z, h z ∂π) = 0 := by
    unfold h
    rw [integral_sub hf hg, he, sub_self]
  let signed (S : Set Z) (z : Z) := 2 * S.indicator h z - h z
  have hsign (S : Set Z) (hs : MeasurableSet S) :
      (∫ z, signed S z ∂π) = 2 * ((∫ z in S, f z ∂π) - (∫ z in S, g z ∂π)) := by
    unfold signed
    rw [integral_sub ((hi.indicator hs).const_mul 2) hi, integral_const_mul,
      integral_indicator hs, hzero, sub_zero, ← integral_sub hf.integrableOn hg.integrableOn]
  constructor
  · let S := {z | 0 ≤ hi.aemeasurable.mk h z}
    have hs : MeasurableSet S := measurableSet_le measurable_const hi.aemeasurable.measurable_mk
    have hmax : (∫ z, signed S z ∂π) = ∫ z, |f z - g z| ∂π := by
      refine integral_congr_ae ?_
      filter_upwards [hi.aemeasurable.ae_eq_mk] with z hz
      change 2 * S.indicator h z - h z = |h z|
      by_cases hS : z ∈ S
      · have hn : 0 ≤ h z := hz.symm ▸ (show 0 ≤ hi.aemeasurable.mk h z from hS)
        rw [Set.indicator_of_mem hS, two_mul, add_sub_cancel_right, abs_of_nonneg hn]
      · have hn : h z < 0 := by
          rw [hz]
          exact lt_of_not_ge hS
        rw [Set.indicator_of_not_mem hS, mul_zero, zero_sub, abs_of_neg hn]
    refine ⟨S,hs,?_⟩
    have hm := (hsign S hs).symm.trans hmax
    have hp : 0 ≤ ∫ z, |f z - g z| ∂π := integral_nonneg fun _ => abs_nonneg _
    rw [← hm, mul_div_cancel_left₀ _ two_ne_zero]
    exact (abs_of_nonneg (nonneg_of_mul_nonneg_right (hm.symm ▸ hp) zero_lt_two)).symm
  · rintro _ ⟨S,hs,rfl⟩
    have habs (z : Z) : |signed S z| = |f z - g z| := by
      change |2 * S.indicator h z - h z| = |h z|
      by_cases hS : z ∈ S
      · rw [Set.indicator_of_mem hS, two_mul, add_sub_cancel_right]
      · rw [Set.indicator_of_not_mem hS, mul_zero, zero_sub, abs_neg]
    have hle : |∫ z, signed S z ∂π| ≤ ∫ z, |signed S z| ∂π := abs_integral_le_integral_abs
    simp only [hsign S hs, abs_mul, abs_two, habs] at hle
    rwa [le_div_iff₀ zero_lt_two, mul_comm]

/-- Total variation in its event and density formulations. -/
theorem density_tv_eq_half_L1 :
    sSup {d : ℝ | ∃ S : Set Z, MeasurableSet S ∧
      d = |(∫ z in S, f z ∂π) - (∫ z in S, g z ∂π)|} =
    (∫ z, |f z - g z| ∂π) / 2 :=
  (density_tv_isGreatest π f g hf hg he).csSup_eq

end TongWorld.ObserverExtension
