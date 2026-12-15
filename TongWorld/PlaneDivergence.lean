import TongWorld.PlaneSeparation
import TongWorld.PlaneResidue

/-! # Exact criterion for divergence between the two tables -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {p m L r : ℕ} [Fact p.Prime]

theorem plane_ratio_bounded (hm : 2 ≤ m) (hL : 0 < L)
    (h : planeExponent p m L r = classExponent (p^2) m L r) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (classMinimum (fun i j : PrimePlane p => i+j) m L r ε:ℝ) /
        (classMinimum (@cyclicDecoder (p^2)) m L r ε:ℝ) ∧
      (classMinimum (fun i j : PrimePlane p => i+j) m L r ε:ℝ) /
        (classMinimum (@cyclicDecoder (p^2)) m L r ε:ℝ) ≤ b := by
  obtain ⟨a,b,ha,hb,hA⟩ := cyclic_class_bounds (plane_size (p := p)) hm hL r
  obtain ⟨c,d,hc,hd,hB⟩ := plane_class_bounds (p := p) hm hL r
  rw [h] at hB
  refine ⟨c/b,d/a,div_pos hc hb,div_pos hd ha,fun ε he hu => ?_⟩
  obtain ⟨hl,hh⟩ := hA ε he hu
  obtain ⟨kl,kh⟩ := hB ε he hu
  have h₁ := div_le_div₀ (hc.le.trans kl) kl (ha.trans_le hl) hh
  have h₂ := div_le_div₀ hd.le kh ha hl
  simpa only [mul_div_mul_right _ _ (pow_ne_zero (classExponent (p^2) m L r) he.ne')] using
    And.intro h₁ h₂

theorem plane_ratio_iff (hm : 2 ≤ m) (hL : 0 < L) :
    Tendsto (fun ε : ℝ => (classMinimum (fun i j : PrimePlane p => i+j) m L r ε:ℝ) /
      (classMinimum (@cyclicDecoder (p^2)) m L r ε:ℝ)) (𝓝[>] 0) atTop ↔
      (p ∣ m ∧ ¬ p^2 ∣ m) ∧ p^2 ∣ L ∧ p ∣ r ∧ ¬ p^2 ∣ r := by
  rw [← plane_separation_iff]
  refine ⟨fun ht h => ?_,plane_ratio_top hm hL⟩
  obtain ⟨_,b,_,_,hb⟩ := plane_ratio_bounded hm hL h
  have hI : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioc 0 (1/3) :=
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3)
  obtain ⟨ε,hε,ht'⟩ := (hI.and (ht.eventually (eventually_gt_atTop b))).exists
  exact (not_le.mpr ht') (hb ε hε.1 hε.2).2

end TongWorld.ArithmeticCuts
