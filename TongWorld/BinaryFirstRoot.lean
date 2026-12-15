import TongWorld.BinarySquareBudget

/-! # Testing the first root at reciprocal integer tolerances -/

namespace TongWorld.ArithmeticCuts
noncomputable section

variable {m n a : ℕ}

/-- The first signed residue meeting just the leading threshold at ε = 1/n. -/
def binaryFirstRoot (m n : ℕ) : ℕ :=
  sInf {a : ℕ | 0 < a ∧ binaryRoot m a ∧ 3*n^2 ≤ 4*a^2}

/-- The opposite corner forces a strictly larger denominator. -/
def binaryMiss (m n : ℕ) : Prop :=
  (binaryFirstRoot m n)^2 < cyclicMinimum 2 m (1/(n:ℝ)) true

theorem binary_first_root (hm : 2 ≤ m) (n : ℕ) :
    IsLeast {a : ℕ | 0 < a ∧ binaryRoot m a ∧ 3*n^2 ≤ 4*a^2} (binaryFirstRoot m n) := by
  let a := m*n+1
  have ha : 0 < a := by unfold a; omega
  have hr : binaryRoot m a := by
    refine ⟨a,rfl,Int.modEq_iff_dvd.mpr ⟨-(n:ℤ),?_⟩⟩
    unfold a
    push_cast
    ring
  have hl : n ≤ a := le_trans (Nat.le_mul_of_pos_left n (by omega : 0 < m)) (Nat.le_succ _)
  have hb : 3*n^2 ≤ 4*a^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hl _)
  unfold binaryFirstRoot
  exact ⟨Nat.sInf_mem ⟨a,ha,hr,hb⟩,fun _ h => Nat.sInf_le h⟩

private theorem leading_threshold (hm : 2 ≤ m) (hn : 0 < n)
    (h : squareBudget m (1/(n:ℝ)) a) : 3*n^2 ≤ 4*a^2 := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have ht := binary_threshold_lower hp (Nat.cast_pos.mpr h.1) (by positivity) h.2.2
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity : (0:ℝ) < n)] at ht
  have hs := pow_le_pow_left₀ (by positivity) ht.le 2
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/4)] at hs
  exact_mod_cast (show 3*(n:ℝ)^2 ≤ 4*(a:ℝ)^2 by linarith only [hs])

theorem binary_first_test (hm : 2 ≤ m) (hev : Even m) (hn : 2000*m ≤ n) :
    binaryMiss m n ↔ ¬squareBudget m (1/(n:ℝ)) (binaryFirstRoot m n) := by
  have hn' : 0 < n := by omega
  have he : 0 < 1/(n:ℝ) := by positivity
  have hu : 1/(n:ℝ)*m ≤ 1/2000 := by
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [show 2000*(m:ℝ) ≤ n by exact_mod_cast hn]
  obtain ⟨a,ha,hmin⟩ := binary_coprime_rounding hm hev he hu
  have hw : squareBudget m (1/(n:ℝ)) a := hmin.1
  have hlo := (binary_first_root hm n).2 (show 0 < a ∧ binaryRoot m a ∧ 3*n^2 ≤ 4*a^2 from
    ⟨hw.1,hw.2.1,leading_threshold hm hn' hw⟩)
  unfold binaryMiss
  rw [ha]
  constructor
  · exact fun h h' => not_le_of_gt h (Nat.pow_le_pow_left (hmin.2 h') _)
  · intro h
    have hne : binaryFirstRoot m n ≠ a := by intro h'; rw [h'] at h; exact h hw
    exact Nat.pow_lt_pow_left (lt_of_le_of_ne hlo hne) (by decide)

end
end TongWorld.ArithmeticCuts
