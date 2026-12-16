import TongWorld.StatisticalStructure

/-! # Selection of useful representations under repeated compatibility tests -/

namespace TongWorld
open Filter Topology

/-- Positive priors and asymptotically linear costs select the unique best
score among types with positive compatibility. A type with zero compatibility
has zero posterior weight after the first repetition. -/
theorem useful_representation_selection {I : Type*} [Fintype I]
    (w p : I → ℝ) (β : ℝ) (C : I → ℕ → ℝ) (c : I → ℝ) (j : I)
    (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 ≤ p i) (hj : 0 < p j)
    (hC : ∀ i, Tendsto (fun n : ℕ => C i n / (n : ℝ)) atTop (𝓝 (c i)))
    (hbest : ∀ i, i ≠ j → 0 < p i →
      Real.log (p i) - β * c i < Real.log (p j) - β * c j) :
    Tendsto (fun n : ℕ => normalize
      (fun i => w i * Real.exp (-β * C i n) * p i ^ n) j) atTop (𝓝 1) := by
  classical
  let r := fun (i : I) (n : ℕ) => β * ((n : ℝ) * c i - C i n)
  have hr (i : I) : Tendsto (fun n : ℕ => r i n / (n : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => β * (c i - C i n / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [sub_self,mul_zero] using ((tendsto_const_nhds (x := c i)).sub (hC i)).const_mul β
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    unfold r
    rw [mul_div_assoc,sub_div,mul_comm (n : ℝ),mul_div_cancel_right₀ _ hne]
  have weight (i : I) (hi : 0 < p i) (n : ℕ) :
      w i * Real.exp (-β * C i n) * p i ^ n =
        w i * Real.exp ((n : ℝ) * (Real.log (p i) - β * c i) + r i n) := by
    have he : (n : ℝ) * (Real.log (p i) - β * c i) + r i n =
        -β * C i n + (n : ℝ) * Real.log (p i) := by unfold r; ring
    rw [he,Real.exp_add,Real.exp_nat_mul,Real.exp_log hi,mul_assoc]
  let W := fun (n : ℕ) (i : I) => w i * Real.exp (-β * C i n) * p i ^ n
  have pivot (n : ℕ) : normalize (W n) j =
      1 / (1 + ∑ i ∈ Finset.univ.erase j, W n i / W n j) :=
    normalize_at_pivot _ j (mul_pos (mul_pos (hw j) (Real.exp_pos _)) (pow_pos hj n)).ne'
  change Tendsto (fun n : ℕ => normalize (W n) j) atTop (𝓝 1)
  simp_rw [pivot]
  apply finite_ratio_concentration
  intro i hi
  rcases (hp i).eq_or_lt with hz | hpos
  · apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [W,hz.symm,zero_pow hn.ne']
  · unfold W
    simp_rw [weight i hpos,weight j hj]
    exact extensive_score_ratio_vanishes (w i) (w j) _ _ (r i) (r j)
      (hbest i (Finset.mem_erase.mp hi).1 hpos) (hr i) (hr j)

end TongWorld
