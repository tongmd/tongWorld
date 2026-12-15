import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Exponents and ratios from finite denominator bounds -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

/-- A bounded, positive normalized denominator fixes the logarithmic
exponent. The denominator function need not be monotone. -/
theorem denominator_exponent {D : ℝ → ℕ} {k : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (D ε:ℝ)*ε^k ∧ (D ε:ℝ)*ε^k ≤ b) :
    Tendsto (fun ε : ℝ => Real.log (D ε:ℝ) / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 (k:ℝ)) := by
  have hlog : Tendsto (fun ε : ℝ => Real.log ε⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hconst (c : ℝ) :
      Tendsto (fun ε : ℝ => (k:ℝ) + Real.log c / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 (k:ℝ)) := by
    simpa only [add_zero] using (hlog.const_div_atTop (Real.log c)).const_add (k:ℝ)
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (k:ℝ) + Real.log a / Real.log ε⁻¹ ≤ Real.log (D ε:ℝ) / Real.log ε⁻¹ ∧
      Real.log (D ε:ℝ) / Real.log ε⁻¹ ≤ (k:ℝ) + Real.log b / Real.log ε⁻¹ := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3)] with ε hε
    obtain ⟨he,hu⟩ := hε
    obtain ⟨hl,hh⟩ := h ε he hu
    have hx := ha.trans_le hl
    have hd : 0 < (D ε:ℝ) := pos_of_mul_pos_left hx (by positivity)
    have ht : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ he).mpr (by linarith))
    have h₁ := (Real.log_le_log_iff ha hx).mpr hl
    have h₂ := (Real.log_le_log_iff hx hb).mpr hh
    rw [Real.log_mul hd.ne' (by positivity),Real.log_pow] at h₁ h₂
    rw [le_div_iff₀ ht,div_le_iff₀ ht,add_mul,add_mul,
      div_mul_cancel₀ _ ht.ne',div_mul_cancel₀ _ ht.ne',Real.log_inv]
    constructor <;> linarith only [h₁,h₂]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hconst a) (hconst b)
    (hbound.mono fun _ hh => hh.1) (hbound.mono fun _ hh => hh.2)

/-- An extra inverse power forces a divergent cost ratio. Only the
lower estimate for D and the upper estimate for positive E are needed. -/
theorem denominator_ratio {D E : ℝ → ℕ} {k : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (D ε:ℝ)*ε^(k+1) ∧ 0 < E ε ∧ (E ε:ℝ)*ε^k ≤ b) :
    Tendsto (fun ε : ℝ => (D ε:ℝ) / (E ε:ℝ)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos ha hb))
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3)] with ε hε
  obtain ⟨he,hu⟩ := hε
  obtain ⟨hl,hE,hh⟩ := h ε he hu
  change a/b * ε⁻¹ ≤ (D ε:ℝ) / (E ε:ℝ)
  rw [← div_eq_mul_inv,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    a * (E ε:ℝ) ≤ (D ε:ℝ)*ε^(k+1)*(E ε:ℝ) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = (D ε:ℝ) * ((E ε:ℝ)*ε^k * ε) := by rw [pow_succ]; ring
    _ ≤ (D ε:ℝ) * (b*ε) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hh he.le) (by positivity)

end TongWorld.ArithmeticCuts
