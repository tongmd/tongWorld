import TongWorld.Quantum

/-! # Binary Pinsker bound and the information-causality implication
The entropy inequality is proved, including deterministic endpoints. The random
access protocol and information-causality budget remain explicit premises. -/
namespace TongWorld
open Set

noncomputable def entropyQuadratic (p : ℝ) : ℝ :=
  Real.binEntropy p + 2 * (p - 1 / 2) ^ 2

private theorem entropyQuadratic_first (p : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    HasDerivAt entropyQuadratic
      (Real.log (1 - p) - Real.log p + (4 * p - 2)) p := by
  have h := (Real.hasDerivAt_binEntropy hp0 hp1).add
    (((hasDerivAt_id p).sub_const (1 / 2)).pow 2 |>.const_mul 2)
  convert h using 1
  dsimp [entropyQuadratic]
  ring

private theorem entropyQuadratic_second (p : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    HasDerivAt (fun x => Real.log (1 - x) - Real.log x + (4 * x - 2))
      (4 - 1 / (1 - p) - 1 / p) p := by
  have h := (((hasDerivAt_id p).const_sub 1).log (sub_ne_zero.mpr (Ne.symm hp1))).sub
    ((hasDerivAt_id p).log hp0)
  have h' := h.add (((hasDerivAt_id p).const_mul 4).sub_const 2)
  convert h' using 1
  dsimp
  ring

/-- Strong concavity of binary entropy in a form with continuous endpoints. -/
theorem entropyQuadratic_concave : ConcaveOn ℝ (Icc 0 1) entropyQuadratic := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun p =>
      Real.log (1 - p) - Real.log p + (4 * p - 2))
    (f'' := fun p => 4 - 1 / (1 - p) - 1 / p) (convex_Icc 0 1)
  · have h : Continuous entropyQuadratic := by unfold entropyQuadratic; fun_prop
    exact h.continuousOn
  · intro p hp
    rw [interior_Icc] at hp
    exact (entropyQuadratic_first p (ne_of_gt hp.1) (ne_of_lt hp.2)).hasDerivWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    exact (entropyQuadratic_second p (ne_of_gt hp.1) (ne_of_lt hp.2)).hasDerivWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    have hq : 0 < 1 - p := sub_pos.mpr hp.2
    have he : 4 - 1 / (1 - p) - 1 / p = -(2 * p - 1) ^ 2 / (p * (1 - p)) := by
      field_simp [hq.ne', (ne_of_gt hp.1)]
      ring
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (mul_pos hp.1 hq).le

/-- Binary Pinsker inequality in nats, including p = 0 and p = 1. -/
theorem binary_pinsker_nats (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * (p - 1 / 2) ^ 2 ≤ Real.log 2 - Real.binEntropy p := by
  have hp : p ∈ Icc (0 : ℝ) 1 := ⟨hp0, hp1⟩
  have hq : 1 - p ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith
  have h := entropyQuadratic_concave.2 hp hq
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have hs : entropyQuadratic (1 - p) = entropyQuadratic p := by
    unfold entropyQuadratic
    rw [Real.binEntropy_one_sub]
    ring
  have hm : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (1 - p) = 1 / 2 := by
    simp only [smul_eq_mul]
    ring
  have hv : entropyQuadratic (1 / 2) = Real.log 2 := by
    calc
      entropyQuadratic (1 / 2) = Real.binEntropy (2⁻¹) := by norm_num [entropyQuadratic]
      _ = Real.log 2 := Real.binEntropy_two_inv
  rw [hs, hm, hv] at h
  simp only [smul_eq_mul] at h
  unfold entropyQuadratic at h
  linarith

/-- The precise bias-form inequality used by the information-causality argument.
Real.binEntropy uses natural logs; division by log 2 converts to bits. -/
theorem binary_pinsker_bits (z : ℝ) (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    z ^ 2 / (2 * Real.log 2) ≤
      1 - Real.binEntropy ((1 + z) / 2) / Real.log 2 := by
  have hp0 : 0 ≤ (1 + z) / 2 := by linarith
  have hp1 : (1 + z) / 2 ≤ 1 := by linarith
  have hn := binary_pinsker_nats ((1 + z) / 2) hp0 hp1
  have he : 2 * ((1 + z) / 2 - 1 / 2) ^ 2 = z ^ 2 / 2 := by ring
  rw [he] at hn
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := div_le_div_of_nonneg_right hn hl.le
  rw [sub_div, div_self hl.ne', div_div] at h
  exact h

/-- Recursively composed-box entropy budgets imply the uniform power bound;
the entropy budget, independence model, and box protocol are not assumed proved. -/
theorem information_causality_entropy_power_bound (E : ℝ) (hE : |E| ≤ 1)
    (hbudget : ∀ k : ℕ, (2 : ℝ) ^ k *
      (1 - Real.binEntropy ((1 + E ^ k) / 2) / Real.log 2) ≤ 1) (k : ℕ) :
    (2 * E ^ 2) ^ k ≤ 2 * Real.log 2 := by
  have hk : |E ^ k| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg E) hE
  have hp := binary_pinsker_bits (E ^ k) (abs_le.mp hk).1 (abs_le.mp hk).2
  have hm := mul_le_mul_of_nonneg_left hp (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)
  have he : (2 * E ^ 2) ^ k = (2 : ℝ) ^ k * (E ^ k) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
  have hd : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hh : (2 * E ^ 2) ^ k / (2 * Real.log 2) ≤ 1 := by
    rw [he]
    calc
      _ = (2 : ℝ) ^ k * ((E ^ k) ^ 2 / (2 * Real.log 2)) := by ring
      _ ≤ (2 : ℝ) ^ k * (1 - Real.binEntropy ((1 + E ^ k) / 2) / Real.log 2) := hm
      _ ≤ 1 := hbudget k
  simpa using (div_le_iff₀ hd).mp hh

/-- The finite binary entropy proof now connects the stated information budget
to the squared Tsirelson bound, rather than taking the power bound as input. -/
theorem information_causality_from_binary_entropy (E : ℝ) (hE : |E| ≤ 1)
    (hbudget : ∀ k : ℕ, (2 : ℝ) ^ k *
      (1 - Real.binEntropy ((1 + E ^ k) / 2) / Real.log 2) ≤ 1) :
    (4 * E) ^ 2 ≤ 8 :=
  chsh_squared_bound E (2 * Real.log 2) (information_causality_entropy_power_bound E hE hbudget)

end TongWorld
