import TongWorld.CutPrecision

/-!
# Integral errors on cuts with large rank budgets

For the identity cut, a nonzero minor of the residual locates at least
N − R nonzero rows. Clearing the denominator costs at least one unit of
squared norm per such row. See also Nilsson, *Rank with unrestricted
divisible errors*, Theorem 9, for this integral lower bound.
-/

namespace TongWorld.ArithmeticCuts
open Matrix Filter Topology
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {m R d N : ℕ} {ε α : ℝ}

/-- Every nonzero row of the residual contributes at least 1/d². -/
theorem identity_integral_energy (hm : 2 ≤ m) (hd : 0 < d)
    (A G : Matrix I I ℤ) (Z E : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (ha : ∀ i j, Z i j = (A i j : ℝ) / d)
    (h : ∀ i j, Z i j + (m:ℝ) * G i j + E i j = (1 : Matrix I I ℝ) i j) :
    ((Fintype.card I:ℝ) - R) / (d:ℝ)^2 ≤ ∑ i, ∑ j, (E i j)^2 := by
  obtain ⟨s,hs,r,c,hv⟩ := rank_residual_minor hm hd A G Z E ha hz
    (by ext i j; exact h i j)
  have hne : (E.submatrix r c).det ≠ 0 := by
    intro h0
    rw [h0,abs_zero,mul_zero] at hv
    norm_num at hv
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have grid (i j : I) : ∃ z : ℤ, (d:ℝ) * E i j = (z:ℝ) := by
    refine ⟨(d:ℤ) * ((1 : Matrix I I ℤ) i j - (m:ℤ) * G i j) - A i j,?_⟩
    have he : E i j = (1 : Matrix I I ℝ) i j - (m:ℝ) * G i j - (A i j:ℝ) / d := by
      rw [← ha]
      linarith only [h i j]
    rw [he]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Matrix.one_apply,
      apply_ite Int.cast, Int.cast_one, Int.cast_zero]
    field_simp
    ring
  let f (i : I) := ∑ j, ((d:ℝ) * E i j)^2
  have hrow (i : Fin s) : 1 ≤ f (r i) := by
    have hex : ∃ j, E (r i) j ≠ 0 := by
      by_contra! hz'
      exact hne (Matrix.det_eq_zero_of_row_eq_zero i (fun j => hz' (c j)))
    obtain ⟨j,hj⟩ := hex
    obtain ⟨z,hz'⟩ := grid (r i) j
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero] at hz'
      exact mul_ne_zero hd' hj hz'
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ((d:ℝ)*E (r i) j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    change 1 ≤ ((d:ℝ) * E (r i) j)^2
    rw [hz', one_le_sq_iff_one_le_abs]
    exact_mod_cast (Int.one_le_abs hz0)
  have hsub : (∑ i, f (r i)) ≤ ∑ i, f i := by
    rw [← Finset.sum_image (f := f) r.injective.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum := (Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i).trans hsub
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, f, mul_pow, ← Finset.mul_sum] at hsum
  have hs' : (Fintype.card I:ℝ) ≤ (s:ℝ) + R := by exact_mod_cast hs
  rw [div_le_iff₀ (by positivity), mul_comm]
  linarith only [hs', hsum]

theorem identity_integral_lower (hm : 2 ≤ m)
    (hf : CutFeasible (1 : Matrix I I ℝ) m R d ε) :
    ((Fintype.card I:ℝ) - R) / (d:ℝ)^2 ≤ ε^2 * Fintype.card I := by
  obtain ⟨hd,A,G,Z,E,hz,ha,h,hE⟩ := hf
  rw [identity_energy] at hE
  exact (identity_integral_energy hm hd A G Z E hz ha h).trans hE

/-- In the range N/2 ≤ R ≤ αN with α < 1, integral rounding and the
two-row construction differ by at most a constant in log denominator. -/
theorem high_rank_sandwich (hN : 0 < N) (hR : N ≤ R * 2)
    (ha : (R:ℝ) ≤ α * N) (ha1 : α < 1) (hm : 2 ≤ m)
    (he : 0 < ε) (hx : (m:ℝ) ≤ ε⁻¹) (restrict : Bool) :
    let d := identityMinimum N m R ε restrict
    1 + Real.log (1 - α) / 2 / Real.log ε⁻¹ ≤ Real.log d / Real.log ε⁻¹ ∧
    Real.log d / Real.log ε⁻¹ ≤ 1 + Real.log 3 / Real.log ε⁻¹ := by
  obtain ⟨⟨hf,_⟩,hhi⟩ := identity_minimum_spec (K := 1) (by decide) hR hm he restrict
  have hlo := identity_integral_lower hm hf
  have hd : 0 < identityMinimum N m R ε restrict := hf.1
  have hNp : (0:ℝ) < N := by positivity
  rw [Fintype.card_fin, div_le_iff₀ (by positivity)] at hlo
  have hsq : 1 - α ≤ (identityMinimum N m R ε restrict:ℝ)^2 * ε^2 := by
    apply le_of_mul_le_mul_right _ hNp
    linarith only [ha,hlo]
  have hl := Real.log_le_log (sub_pos.mpr ha1) hsq
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hl
  norm_num at hl
  have hlog : 0 < Real.log ε⁻¹ :=
    Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (show 1 < m from hm)) hx)
  constructor
  · rw [le_div_iff₀ hlog, add_mul, one_mul, div_mul_cancel₀ _ hlog.ne', Real.log_inv]
    linarith only [hl]
  · rw [div_le_iff₀ hlog, add_mul, one_mul, div_mul_cancel₀ _ hlog.ne']
    simpa only [max_eq_right hx,Nat.cast_one,one_mul] using hhi

/-- No growth assumption on the dimension is needed. -/
theorem high_rank_precision_limit (N R m : ℕ → ℕ) (ε : ℕ → ℝ)
    (ha : α < 1) (hn : ∀ᶠ t in atTop, 0 < N t)
    (hr : ∀ᶠ t in atTop, N t ≤ R t * 2)
    (hb : ∀ᶠ t in atTop, (R t:ℝ) ≤ α * N t)
    (hm : ∀ᶠ t in atTop, 2 ≤ m t) (he : Tendsto ε atTop (𝓝 0))
    (hp : ∀ᶠ t in atTop, 0 < ε t) (hx : ∀ᶠ t in atTop, (m t:ℝ) ≤ (ε t)⁻¹)
    (restrict : Bool) :
    Tendsto (fun t => Real.log (identityMinimum (N t) (m t) (R t) (ε t) restrict) /
      Real.log (ε t)⁻¹) atTop (𝓝 1) := by
  have hi : Tendsto (fun t => (ε t)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨he,hp⟩)
  have hl := Real.tendsto_log_atTop.comp hi
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlow := h1.add (hl.const_div_atTop (Real.log (1 - α) / 2))
  have hhigh := h1.add (hl.const_div_atTop (Real.log 3))
  simp only [Function.comp_apply,add_zero] at hlow hhigh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hn,hr,hb,hm,hp,hx] with t hN hR hB hM hP hX
    exact (high_rank_sandwich hN hR hB ha hM hP hX restrict).1
  · filter_upwards [hn,hr,hb,hm,hp,hx] with t hN hR hB hM hP hX
    exact (high_rank_sandwich hN hR hB ha hM hP hX restrict).2

/-- In particular every fixed N/2 ≤ R < N has exponent one. -/
theorem fixed_high_rank_precision_limit (hR : N ≤ R * 2) (hr : R < N)
    (hm : 2 ≤ m) (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hp : ∀ᶠ t in atTop, 0 < ε t) (restrict : Bool) :
    Tendsto (fun t => Real.log (identityMinimum N m R (ε t) restrict) /
      Real.log (ε t)⁻¹) atTop (𝓝 1) := by
  have hn : 0 < N := Nat.zero_lt_of_lt hr
  have hn' : (0:ℝ) < N := by positivity
  have hi : Tendsto (fun t => (ε t)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨he,hp⟩)
  exact high_rank_precision_limit (fun _ => N) (fun _ => R) (fun _ => m) ε
    ((div_lt_one hn').mpr (by exact_mod_cast hr : (R:ℝ) < N)) (Eventually.of_forall fun _ => hn)
    (Eventually.of_forall fun _ => hR) (Eventually.of_forall fun _ =>
      (div_mul_cancel₀ (R:ℝ) hn'.ne').symm.le)
    (Eventually.of_forall fun _ => hm) he hp (hi.eventually_ge_atTop m) restrict

theorem shared_index_high_rank_limit {W : ℕ → Type*} {J : ℕ → Type*}
    [∀ t, Fintype (W t)] [∀ t, Fintype (J t)]
    (S : ∀ t, J t → Finset (W t)) (q : ∀ t, J t → ℕ) (C : ∀ t, Finset (W t))
    (R m : ℕ → ℕ) (ε : ℕ → ℝ) (ha : α < 1)
    (hq : ∀ᶠ t in atTop, ∀ j, 0 < q t j)
    (hn : ∀ᶠ t in atTop, 0 < crossingDimension (S t) (q t) (C t))
    (hr : ∀ᶠ t in atTop, crossingDimension (S t) (q t) (C t) ≤ R t * 2)
    (hb : ∀ᶠ t in atTop, (R t:ℝ) ≤ α * crossingDimension (S t) (q t) (C t))
    (hm : ∀ᶠ t in atTop, 2 ≤ m t) (he : Tendsto ε atTop (𝓝 0))
    (hp : ∀ᶠ t in atTop, 0 < ε t) (hx : ∀ᶠ t in atTop, (m t:ℝ) ≤ (ε t)⁻¹)
    (restrict : Bool) :
    Tendsto (fun t => Real.log (cutMinimum (sharedIndexCut (S t) (q t) (C t))
      (m t) (R t) (ε t) restrict) / Real.log (ε t)⁻¹) atTop (𝓝 1) := by
  refine (high_rank_precision_limit _ R m ε ha hn hr hb hm he hp hx restrict).congr' ?_
  filter_upwards [hq] with t ht
  rw [shared_index_minimum (S t) (q t) (C t) ht]

end
end TongWorld.ArithmeticCuts
