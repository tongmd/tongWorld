import TongWorld.CutReplication
import TongWorld.ShortRadix

/-!
# Optimal cut precision for a prescribed rank

The same denominator estimates cover arbitrary products of shared
indices by exact restriction and replication. For equal block sizes
the lower and upper leading terms agree, even at fixed dimensions.
-/

namespace TongWorld.ArithmeticCuts
open Matrix Filter Topology
open scoped Classical
noncomputable section

abbrev identityMinimum (N m R : ℕ) (ε : ℝ) (restrict : Bool) :=
  cutMinimum (1 : Matrix (Fin N) (Fin N) ℝ) m R ε restrict

variable {N m R K : ℕ} {ε : ℝ}

theorem identity_minimum_spec (hK : 0 < K) (hs : N ≤ R * (K+1))
    (hm : 2 ≤ m) (he : 0 < ε) (restrict : Bool) :
    let d := identityMinimum N m R ε restrict
    (CutFeasible (1 : Matrix (Fin N) (Fin N) ℝ) m R d ε ∧
      (restrict = true → Nat.Coprime d m)) ∧
      Real.log d ≤ (K:ℝ) * (Real.log (max (m:ℝ) ε⁻¹) + Real.log 3) := by
  obtain ⟨d,A,G,Z,E,hd,hc,hz,ha,h,hE,hl⟩ := short_radix_upper hK hs hm he
  let S : Set ℕ := {k | CutFeasible (1 : Matrix (Fin N) (Fin N) ℝ) m R k ε ∧
    (restrict = true → Nat.Coprime k m)}
  have hw : d ∈ S := by
    refine ⟨⟨hd,A,G,Z,E,hz,ha,h,?_⟩,fun _ => hc⟩
    rwa [identity_energy,Fintype.card_fin]
  have hmin : sInf S ∈ S := Nat.sInf_mem ⟨d,hw⟩
  refine ⟨hmin,(Real.log_le_log (by exact_mod_cast hmin.1.1 : (0:ℝ) < sInf S) ?_).trans hl⟩
  exact_mod_cast (Nat.sInf_le hw)

theorem identity_minimum_bounds (hK : 0 < K) (hs : N ≤ R * (K+1))
    (hR : R ≤ N) (hm : 2 ≤ m) (he : 0 < ε) (hu : ε ≤ 1/3) (restrict : Bool) :
    let d := identityMinimum N m R ε restrict
    let L := Real.log (max (m:ℝ) ε⁻¹)
    ((1-ε^2)*N - R)*L - N*Real.log 2 ≤ R * Real.log d ∧
    Real.log d ≤ K * (L + Real.log 3) := by
  obtain ⟨⟨hf,_⟩,hb⟩ := identity_minimum_spec hK hs hm he restrict
  refine ⟨?_,hb⟩
  simpa only [Fintype.card_fin] using
    identity_cost_lower (by simpa using hR) hm he hu hf

theorem shared_index_minimum_bounds {W J : Type*} [Fintype W] [Fintype J]
    (S : J → Finset W) (q : J → ℕ) (C : Finset W) (hq : ∀ j, 0 < q j)
    (hK : 0 < K) (hs : crossingDimension S q C ≤ R * (K+1))
    (hR : R ≤ crossingDimension S q C) (hm : 2 ≤ m)
    (he : 0 < ε) (hu : ε ≤ 1/3) (restrict : Bool) :
    let d := cutMinimum (sharedIndexCut S q C) m R ε restrict
    let N := crossingDimension S q C
    let L := Real.log (max (m:ℝ) ε⁻¹)
    (CutFeasible (sharedIndexCut S q C) m R d ε ∧
      (restrict = true → Nat.Coprime d m)) ∧
    ((1-ε^2)*N - R)*L - N*Real.log 2 ≤ R * Real.log d ∧
    Real.log d ≤ K * (L + Real.log 3) := by
  rw [shared_index_minimum S q C hq]
  exact ⟨⟨(shared_index_feasible S q C hq).mpr
    (identity_minimum_spec hK hs hm he restrict).1.1,
    (identity_minimum_spec hK hs hm he restrict).1.2⟩,
    identity_minimum_bounds hK hs hR hm he hu restrict⟩

/-- If the matrix is tiled by equal blocks of size K+1, there is no
rounding loss. The lower bound is uniform in both K and R. -/
theorem equal_block_sandwich (hK : 0 < K) (hR : 0 < R) (hm : 2 ≤ m)
    (he : 0 < ε) (hu : ε ≤ 1/3) (restrict : Bool) :
    let d := identityMinimum (R*(K+1)) m R ε restrict
    let L := Real.log (max (m:ℝ) ε⁻¹)
    1 - 2*ε^2 - 2*Real.log 2/L ≤ Real.log d / (K*L) ∧
    Real.log d / (K*L) ≤ 1 + Real.log 3 / L := by
  let L := Real.log (max (m:ℝ) ε⁻¹)
  have hl : 0 < L :=
    Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (show 1 < m from hm)) (le_max_left _ _))
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hkp : (0:ℝ) < K := by positivity
  have hrp : (0:ℝ) < R := by positivity
  have hr : R ≤ R * (K+1) := by rw [Nat.mul_succ]; omega
  obtain ⟨lo,hi⟩ := identity_minimum_bounds hK (le_refl (R*(K+1))) hr hm he hu restrict
  push_cast at lo
  have hd := mul_pos hkp hl
  constructor
  · rw [le_div_iff₀ hd]
    apply le_of_mul_le_mul_left _ hrp
    refine le_trans ?_ lo
    change (R:ℝ)*((1-2*ε^2-2*Real.log 2/L)*(K*L)) ≤
      ((1-ε^2)*((R:ℝ)*(K+1))-R)*L - R*(K+1)*Real.log 2
    have hx : (1-2*ε^2-2*Real.log 2/L)*(K*L) =
        (1-2*ε^2)*K*L - 2*Real.log 2*K := by field_simp; ring
    rw [hx]
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpos : 0 ≤ (R:ℝ) * ((K:ℝ)-1) * (ε^2 * L + Real.log 2) :=
      mul_nonneg (mul_nonneg hrp.le (sub_nonneg.mpr hk)) (by positivity)
    linarith only [hpos]
  · rw [div_le_iff₀ hd]
    refine hi.trans_eq ?_
    change (K:ℝ) * (L + Real.log 3) = (1 + Real.log 3/L) * (K*L)
    field_simp
    ring

/-- Arbitrary positive block count and arbitrary block size at least two.
Only the relative tolerance needs to tend to zero. -/
theorem equal_block_precision_limit (R K m : ℕ → ℕ) (ε : ℕ → ℝ)
    (hr : ∀ᶠ t in atTop, 0 < R t) (hk : ∀ᶠ t in atTop, 0 < K t)
    (hm : ∀ᶠ t in atTop, 2 ≤ m t) (he : Tendsto ε atTop (𝓝 0))
    (hp : ∀ᶠ t in atTop, 0 < ε t) (restrict : Bool) :
    Tendsto (fun t =>
      Real.log (identityMinimum (R t*(K t+1)) (m t) (R t) (ε t) restrict) /
        ((K t:ℝ) * Real.log (max (m t:ℝ) (ε t)⁻¹))) atTop (𝓝 1) := by
  have hi : Tendsto (fun t => (ε t)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨he, hp⟩)
  have hx : Tendsto (fun t => max (m t:ℝ) (ε t)⁻¹) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) hi
  have hl := Real.tendsto_log_atTop.comp hx
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlow := (h1.sub ((he.pow 2).const_mul 2)).sub (hl.const_div_atTop (2 * Real.log 2))
  have hhigh := h1.add (hl.const_div_atTop (Real.log 3))
  simp only [Function.comp_apply,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,add_zero] at hlow hhigh
  have hu := he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hr,hk,hm,hp,hu] with t hR hK hM hP hU
    exact (equal_block_sandwich hK hR hM hP hU.le restrict).1
  · filter_upwards [hr,hk,hm,hp,hu] with t hR hK hM hP hU
    exact (equal_block_sandwich hK hR hM hP hU.le restrict).2

end
end TongWorld.ArithmeticCuts
