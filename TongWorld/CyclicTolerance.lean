import TongWorld.CyclicRadix
import TongWorld.ToleranceLower

/-!
# Denominator precision for all vanishing tolerances

Both the modulus and the reciprocal tolerance can set the cost scale.
The larger one determines the leading term, even when the modulus is
fixed, or the two scales keep crossing. The product may be required to
have a common denominator coprime to the modulus.
-/

namespace TongWorld.ArithmeticCuts
open Filter Topology
noncomputable section

/-- A two-sided estimate without any comparison hypothesis on m and 1/ε. -/
theorem cyclic_tolerance_sandwich {N m : ℕ} (hN : 2 ≤ N) (hm : 2 ≤ m)
    {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/3) (restrict : Bool) :
    let L := Real.log (max (m:ℝ) ε⁻¹)
    1 - ε^2 - 1 / (N:ℝ) - Real.log 2 / L ≤
      Real.log (cyclicMinimum N m ε restrict) / ((N:ℝ) * L) ∧
    Real.log (cyclicMinimum N m ε restrict) / ((N:ℝ) * L) ≤
      1 + Real.log 3 / L := by
  let L := Real.log (max (m:ℝ) ε⁻¹)
  have hl : 0 < L :=
    Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (show 1 < m from hm)) (le_max_left _ _))
  have hn : (0:ℝ) < N := by positivity
  have hd := mul_pos hn hl
  obtain ⟨⟨hf,_⟩,hub⟩ := cyclic_radix_spec (by omega : 0 < N) hm he restrict
  have hlb := cyclic_two_scale_lower hN hm he hu hf
  constructor
  · rw [le_div_iff₀ hd]
    refine le_trans (le_of_eq ?_) hlb
    change (1 - ε^2 - 1 / (N:ℝ) - Real.log 2 / L) * ((N:ℝ) * L) =
      ((1-ε^2)*N-1) * L - N * Real.log 2
    field_simp
  · rw [div_le_iff₀ hd]
    refine hub.trans_eq ?_
    change (N:ℝ) * (L + Real.log 3) = (1 + Real.log 3 / L) * ((N:ℝ) * L)
    field_simp
    ring

/-- Sharp first order for any m ≥ 2, including a fixed modulus. -/
theorem cyclic_tolerance_limit (N m : ℕ → ℕ) (ε : ℕ → ℝ)
    (hN : Tendsto N atTop atTop) (hm : ∀ᶠ t in atTop, 2 ≤ m t)
    (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ᶠ t in atTop, 0 < ε t) (restrict : Bool) :
    Tendsto (fun t => Real.log (cyclicMinimum (N t) (m t) (ε t) restrict) /
      ((N t:ℝ) * Real.log (max (m t:ℝ) (ε t)⁻¹))) atTop (𝓝 1) := by
  have hn : Tendsto (fun t => (N t:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hi : Tendsto (fun t => (ε t)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨he, hp⟩)
  have hx : Tendsto (fun t => max (m t:ℝ) (ε t)⁻¹) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) hi
  have hl := Real.tendsto_log_atTop.comp hx
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlow := ((h1.sub (he.pow 2)).sub (hn.const_div_atTop 1)).sub
    (hl.const_div_atTop (Real.log 2))
  have hhigh := h1.add (hl.const_div_atTop (Real.log 3))
  simp only [Function.comp_apply,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero] at hlow hhigh
  have hs := (hN.eventually_ge_atTop 2).and (hm.and (hp.and
    (he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3)))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hs] with t h
    exact (cyclic_tolerance_sandwich h.1 h.2.1 h.2.2.1 h.2.2.2.le restrict).1
  · filter_upwards [hs] with t h
    exact (cyclic_tolerance_sandwich h.1 h.2.1 h.2.2.1 h.2.2.2.le restrict).2

end
end TongWorld.ArithmeticCuts
