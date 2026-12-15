import TongWorld.ClassExponent

/-! # Ratios of denominator minima with consecutive exponents -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {A B : ℝ → ℕ} {n : ℕ} (hpos : 0 < n)
  (ha : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
    a ≤ (A ε:ℝ)*ε^(n-1) ∧ (A ε:ℝ)*ε^(n-1) ≤ b)
  (hb : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
    a ≤ (B ε:ℝ)*ε^n ∧ (B ε:ℝ)*ε^n ≤ b)

include hpos ha hb

/-- A difference of one in the exponents gives two-sided bounds on the
ratio after multiplication by the tolerance. -/
theorem exponent_ratio_bounds :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ ((B ε:ℝ)/(A ε:ℝ))*ε ∧ ((B ε:ℝ)/(A ε:ℝ))*ε ≤ b := by
  obtain ⟨a,b,ha₀,hb₀,hA⟩ := ha
  obtain ⟨c,d,hc₀,hd₀,hB⟩ := hb
  refine ⟨c/b,d/a,div_pos hc₀ hb₀,div_pos hd₀ ha₀,fun ε he hu => ?_⟩
  obtain ⟨hl,hh⟩ := hA ε he hu
  obtain ⟨kl,kh⟩ := hB ε he hu
  have hq : ((B ε:ℝ)/(A ε:ℝ))*ε = ((B ε:ℝ)*ε^n)/((A ε:ℝ)*ε^(n-1)) := by
    rw [show ε^n = ε*ε^(n-1) by rw [← pow_succ', Nat.sub_add_cancel hpos],
      ← mul_assoc, mul_div_mul_right _ _ (by positivity), div_mul_eq_mul_div]
  rw [hq]
  exact ⟨div_le_div₀ (hc₀.le.trans kl) kl (ha₀.trans_le hl) hh,
    div_le_div₀ hd₀.le kh ha₀ hl⟩

/-- The unscaled ratio diverges as the tolerance decreases to zero. -/
theorem exponent_ratio_top :
    Tendsto (fun ε : ℝ => (B ε:ℝ)/(A ε:ℝ)) (𝓝[>] 0) atTop := by
  obtain ⟨a,_,ha₀,_,h⟩ := exponent_ratio_bounds hpos ha hb
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.const_mul_atTop ha₀)
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3)] with ε hε
  change a * ε⁻¹ ≤ (B ε:ℝ)/(A ε:ℝ)
  rw [← div_eq_mul_inv,div_le_iff₀ hε.1]
  exact (h ε hε.1 hε.2).1

end TongWorld.ArithmeticCuts
