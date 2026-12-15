import TongWorld.CutPrecision

/-!
# Precision at sublinear rank for arbitrary shared-index cuts

The largest block needs only floor ((N-1)/R) radix powers. This removes
the divisibility restriction in the sublinear regime. The modulus may
stay fixed or vary arbitrarily as the required error tends to zero.
-/

namespace TongWorld.ArithmeticCuts
open Filter Topology
open scoped Classical
noncomputable section

/-- Finite normalized bounds without any divisibility assumption on R and N. -/
theorem sublinear_sandwich {N R m : ℕ} {ε : ℝ}
    (hr : 0 < R) (hn : R < N) (hm : 2 ≤ m) (he : 0 < ε) (hu : ε ≤ 1/3)
    (restrict : Bool) :
    let d := identityMinimum N m R ε restrict
    let L := Real.log (max (m:ℝ) ε⁻¹)
    1 - ε^2 - (R:ℝ) / N - Real.log 2 / L ≤ R * Real.log d / (N * L) ∧
    R * Real.log d / (N * L) ≤ 1 + Real.log 3 / L := by
  let K := (N-1)/R
  have hk : 0 < K := Nat.div_pos (by omega) hr
  have hs : N ≤ R * (K+1) := by
    have hmod := Nat.mod_lt (N-1) hr
    have hsum : (N-1) % R + R * K = N-1 := Nat.mod_add_div _ _
    rw [Nat.mul_succ]
    omega
  have hkn : (R:ℝ) * K ≤ N := by
    exact_mod_cast ((Nat.mul_div_le (N-1) R).trans (Nat.sub_le N 1))
  let L := Real.log (max (m:ℝ) ε⁻¹)
  have hl : 0 < L :=
    Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (show 1 < m from hm)) (le_max_left _ _))
  have hN : (0:ℝ) < N := by exact_mod_cast hr.trans hn
  have hd := mul_pos hN hl
  obtain ⟨lo,hi⟩ := identity_minimum_bounds hk hs hn.le hm he hu restrict
  constructor
  · rw [le_div_iff₀ hd]
    refine le_trans (le_of_eq ?_) lo
    change (1 - ε^2 - (R:ℝ) / N - Real.log 2 / L) * (N * L) =
      ((1 - ε^2) * N - R) * L - N * Real.log 2
    field_simp
  · rw [div_le_iff₀ hd]
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    refine (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg R)).trans ?_
    change (R:ℝ) * (K * (L + Real.log 3)) ≤ (1 + Real.log 3 / L) * (N * L)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hkn (add_pos hl h3).le).trans_eq ?_
    field_simp
    ring

/-- For arbitrary sublinear positive rank budgets the leading precision
is (N/R) log (max m (1/ε)), with or without a coprimality requirement. -/
theorem sublinear_precision_limit (N R m : ℕ → ℕ) (ε : ℕ → ℝ)
    (hN : Tendsto N atTop atTop) (hr : ∀ᶠ t in atTop, 0 < R t)
    (hs : Tendsto (fun t => (R t:ℝ) / N t) atTop (𝓝 0))
    (hm : ∀ᶠ t in atTop, 2 ≤ m t) (he : Tendsto ε atTop (𝓝 0))
    (hp : ∀ᶠ t in atTop, 0 < ε t) (restrict : Bool) :
    Tendsto (fun t => (R t:ℝ) * Real.log (identityMinimum (N t) (m t) (R t) (ε t) restrict) /
      ((N t:ℝ) * Real.log (max (m t:ℝ) (ε t)⁻¹))) atTop (𝓝 1) := by
  have hi : Tendsto (fun t => (ε t)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨he,hp⟩)
  have hx : Tendsto (fun t => max (m t:ℝ) (ε t)⁻¹) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) hi
  have hl := Real.tendsto_log_atTop.comp hx
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlow := ((h1.sub (he.pow 2)).sub hs).sub (hl.const_div_atTop (Real.log 2))
  have hhigh := h1.add (hl.const_div_atTop (Real.log 3))
  simp only [Function.comp_apply,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero] at hlow hhigh
  have hsmall : ∀ᶠ t in atTop, R t < N t := by
    filter_upwards [hN.eventually_gt_atTop 0,
      hs.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t hn ht
    exact_mod_cast ((div_lt_one (by exact_mod_cast hn : (0:ℝ) < N t)).mp ht)
  have hu := he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hr,hsmall,hm,hp,hu] with t hR hS hM hP hU
    exact (sublinear_sandwich hR hS hM hP hU.le restrict).1
  · filter_upwards [hr,hsmall,hm,hp,hu] with t hR hS hM hP hU
    exact (sublinear_sandwich hR hS hM hP hU.le restrict).2

/-- The same limit holds for a varying family of shared-index cuts. Only
the product of the crossing dimensions enters the normalization. -/
theorem shared_index_sublinear_limit {W : ℕ → Type*} {J : ℕ → Type*}
    [∀ t, Fintype (W t)] [∀ t, Fintype (J t)]
    (S : ∀ t, J t → Finset (W t)) (q : ∀ t, J t → ℕ) (C : ∀ t, Finset (W t))
    (R m : ℕ → ℕ) (ε : ℕ → ℝ)
    (hq : ∀ᶠ t in atTop, ∀ j, 0 < q t j)
    (hN : Tendsto (fun t => crossingDimension (S t) (q t) (C t)) atTop atTop)
    (hr : ∀ᶠ t in atTop, 0 < R t)
    (hs : Tendsto (fun t => (R t:ℝ) / crossingDimension (S t) (q t) (C t)) atTop (𝓝 0))
    (hm : ∀ᶠ t in atTop, 2 ≤ m t) (he : Tendsto ε atTop (𝓝 0))
    (hp : ∀ᶠ t in atTop, 0 < ε t) (restrict : Bool) :
    Tendsto (fun t =>
      (R t:ℝ) * Real.log (cutMinimum (sharedIndexCut (S t) (q t) (C t))
        (m t) (R t) (ε t) restrict) /
      ((crossingDimension (S t) (q t) (C t):ℝ) * Real.log (max (m t:ℝ) (ε t)⁻¹)))
      atTop (𝓝 1) := by
  refine (sublinear_precision_limit _ R m ε hN hr hs hm he hp restrict).congr' ?_
  filter_upwards [hq] with t ht
  rw [shared_index_minimum (S t) (q t) (C t) ht]

end
end TongWorld.ArithmeticCuts
