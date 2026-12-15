import TongWorld.CutoffTail
import Mathlib.Algebra.GeomSum

/-!
# Uniform additive control of the high-mode excess

The geometric envelope is applied only to the excess of each evidence
over one. The resulting additive error is independent of the cutoff J.
-/

noncomputable section
namespace TongWorld

/-- Beyond n, the attenuation is bounded both by the first tail scale
and by a geometric sequence in the offset k. -/
theorem far_mode_excess {n j k : ℕ} {γ δ σ : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 < δ) (hσ : δ ≤ (n : ℝ) * σ^2)
    (hnj : n ≤ j) (hkj : k ≤ j) :
    circlePartition n ⌊γ*n⌋₊ (attenuation j σ) - 1 ≤
      γ * n * farModeBound γ δ n * Real.exp (-δ)^k := by
  have hd (p : ℕ) (hp : p ≤ j) : attenuation j σ ≤ Real.exp (-δ*p) := by
    apply Real.exp_le_exp.mpr
    have h1 : (n : ℝ) ≤ j := Nat.cast_le.mpr hnj
    have h2 : (p : ℝ) ≤ j := Nat.cast_le.mpr hp
    linarith only [mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg j),
      mul_le_mul_of_nonneg_right h1 (mul_nonneg (Nat.cast_nonneg j) (sq_nonneg σ)),
      mul_le_mul_of_nonneg_left h2 hδ.le]
  have ha : 0 ≤ attenuation j σ := (Real.exp_pos _).le
  have hgn : 0 ≤ γ * n := by positivity
  let x := γ * n * attenuation j σ
  have hx : 0 ≤ x := mul_nonneg hgn ha
  have hz : circlePartition n ⌊γ*n⌋₊ (attenuation j σ) ≤ Real.exp x := by
    refine (circlePartition_bounds n ⌊γ*n⌋₊ ha).2.trans ?_
    calc
      _ ≤ Real.exp (attenuation j σ) ^ ⌊γ*n⌋₊ :=
        pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.floor_le hgn) ha)
  have hu : Real.exp x ≤ farModeBound γ δ n := by
    rw [farModeBound, ← mul_assoc]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hd n hnj) hgn)
  have hk : x ≤ γ * n * Real.exp (-δ)^k := by
    rw [← Real.exp_nat_mul, mul_comm (k : ℝ)]
    exact mul_le_mul_of_nonneg_left (hd k hkj) hgn
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
  calc
    _ ≤ x * Real.exp x := by linarith only [he,hz]
    _ ≤ (γ * n * Real.exp (-δ)^k) * farModeBound γ δ n :=
      mul_le_mul hk hu (Real.exp_pos _).le (hx.trans hk)
    _ = _ := by ring

/-- A cutoff-uniform upper bound, valid even when J divided by the first
evidence is unbounded. -/
theorem cutoff_excess_upper {n J : ℕ} {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (σ : ℕ → ℝ) (hσ : δ ≤ (n:ℝ)*σ n^2) (hn : 0 < n) :
    let w := fun K => circlePosteriorOdds n ⌊γ*n⌋₊ K (σ n)
    let H := firstEvidence γ σ n
    w J - w (min J n) - (J:ℝ)/H ≤
      γ * ((n:ℝ) / H) * farModeBound γ δ n * (1 - Real.exp (-δ))⁻¹ := by
  let H := firstEvidence γ σ n
  let q := Real.exp (-δ)
  let B := γ * ((n : ℝ) / H) * farModeBound γ δ n
  have hp : 0 < H := zero_lt_one.trans_le (firstEvidence_ge_one γ σ n)
  have hq : 0 < 1 - q := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hγ
    (div_nonneg (Nat.cast_nonneg n) hp.le)) (Real.exp_pos _).le
  dsimp only
  rcases le_or_gt J n with h|h
  · rw [min_eq_left h, sub_self]
    exact (sub_nonpos.mpr (div_nonneg (Nat.cast_nonneg J) hp.le)).trans
      (mul_nonneg hB (inv_nonneg.mpr hq.le))
  rw [min_eq_right h.le]
  let z (k : ℕ) := circlePartition n ⌊γ*n⌋₊ (attenuation (k+2) (σ n))
  change (∑ k ∈ Finset.range (J-1), z k / H) - (∑ k ∈ Finset.range (n-1), z k / H)
    - (J:ℝ)/H ≤ B * (1-q)⁻¹
  rw [show J-1 = n-1+(J-n) by omega, Finset.sum_range_add, add_sub_cancel_left, sub_le_iff_le_add]
  have hgeo : (∑ k ∈ Finset.range (J-n), q^k) ≤ (1-q)⁻¹ := by
    rw [← one_div, le_div_iff₀ hq, geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg (Real.exp_pos _).le _)
  calc
    _ ≤ ∑ k ∈ Finset.range (J-n), (B * q^k + 1 / H) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hz : z (n-1+k) - 1 ≤ γ * n * farModeBound γ δ n * q^k :=
        far_mode_excess hγ hδ hσ (show n ≤ n-1+k+2 by omega) (by omega)
      have hd := div_le_div_of_nonneg_right hz hp.le
      rw [sub_div] at hd
      refine (sub_le_iff_le_add.mp hd).trans_eq ?_
      unfold B
      ring
    _ = B * (∑ k ∈ Finset.range (J-n), q^k) + ((J-n:ℕ):ℝ) / H := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hgeo hB)
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le J n) hp.le)

end TongWorld
end
