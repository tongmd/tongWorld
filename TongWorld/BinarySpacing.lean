import TongWorld.BinaryOddLower

/-! # Spacing of the signed square roots for binary addition -/

namespace TongWorld.ArithmeticCuts

/-- Either sign of a may be used as the integral square root. -/
def binaryRoot (m a : ℕ) : Prop :=
  ∃ t : ℤ, t^2 = (a:ℤ)^2 ∧ t ≡ 1 [ZMOD (m:ℤ)]

/-- The two gaps between successive representatives of ±1 are 2 and m−2. -/
def binaryGap (m : ℕ) : ℕ := max 2 (m-2)

variable {m : ℕ}

private theorem root_adjacent {a k : ℕ} (h : a = m*k+1 ∨ a+1 = m*k) :
    binaryRoot m a := by
  rcases h with h|h
  · refine ⟨a,rfl,Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨k,?_⟩)⟩
    rw [h]
    push_cast
    ring
  · refine ⟨-(a:ℤ),neg_sq _,Int.modEq_iff_dvd.mpr ⟨k,?_⟩⟩
    rw [sub_neg_eq_add,add_comm]
    exact_mod_cast h

/-- The first admissible root after an integer is at most one gap away. -/
private theorem root_after (hm : 2 ≤ m) (n : ℕ) :
    ∃ a : ℕ, binaryRoot m a ∧ n < a ∧ a ≤ n + binaryGap m := by
  let k := n/m
  have hk : n%m + m*k = n := Nat.mod_add_div n m
  have hr := Nat.mod_lt n (by omega : 0 < m)
  unfold binaryGap
  by_cases hl : n < m*k+1
  · exact ⟨_,root_adjacent (Or.inl rfl : m*k+1 = m*k+1 ∨ _),hl,by omega⟩
  by_cases hu : n < m*k+m-1
  · refine ⟨m*k+m-1,root_adjacent (k := k+1) (Or.inr ?_),hu,by omega⟩
    rw [Nat.mul_succ]
    omega
  · refine ⟨m*(k+1)+1,root_adjacent (k := k+1) (Or.inl rfl),?_,?_⟩ <;>
      rw [Nat.mul_succ] <;> omega

theorem binary_root_near (hm : 2 ≤ m) (x : ℝ) (hx : 0 < x) :
    ∃ a : ℕ, 0 < a ∧ binaryRoot m a ∧ x ≤ (a:ℝ) ∧ (a:ℝ) < x + binaryGap m := by
  have hp : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  obtain ⟨a,ha,hl,hu⟩ := root_after hm (⌈x⌉₊-1)
  refine ⟨a,by omega,ha,(Nat.le_ceil x).trans (Nat.cast_le.mpr (by omega)),?_⟩
  have hb : (a:ℝ)+1 ≤ (⌈x⌉₊:ℝ) + binaryGap m := by
    exact_mod_cast (show a+1 ≤ ⌈x⌉₊ + binaryGap m by omega)
  linarith only [hb,Nat.ceil_lt_add_one hx.le]

/-- Any root is one unit to either side of a multiple of the modulus.
We use integer multiples to handle both signs uniformly. -/
private theorem root_multiple {b : ℕ} (hb : binaryRoot m b) :
    ∃ q : ℤ, (b:ℤ) = (m:ℤ)*q+1 ∨ (b:ℤ)+1 = (m:ℤ)*q := by
  obtain ⟨t,ht,h⟩ := hb
  obtain ⟨q,hq⟩ := h.symm.dvd
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h|h
  · exact ⟨q,Or.inl (by omega)⟩
  · exact ⟨-q,Or.inr (by rw [mul_neg]; omega)⟩

/-- The larger of the two gaps occurs arbitrarily far out. -/
theorem binary_root_gaps (hm : 2 ≤ m) (k : ℕ) :
    ∃ a : ℕ, k ≤ a ∧ binaryRoot m a ∧
      ∀ b : ℕ, binaryRoot m b → b < a → b + binaryGap m ≤ a := by
  have hk : k ≤ m*k := Nat.le_mul_of_pos_left k (by omega)
  have step (q : ℤ) :
      (m:ℤ)*q ≤ (m:ℤ)*k-m ∨ (m:ℤ)*q = (m:ℤ)*k ∨
        (m:ℤ)*k+m ≤ (m:ℤ)*q := by
    rcases lt_trichotomy q (k:ℤ) with h|h|h
    · left
      have hq := mul_le_mul_of_nonneg_left (show q ≤ (k:ℤ)-1 by omega) (Int.natCast_nonneg m)
      rwa [mul_sub,mul_one] at hq
    · exact Or.inr (Or.inl (congrArg _ h))
    · right; right
      have hq := mul_le_mul_of_nonneg_left (show (k:ℤ)+1 ≤ q by omega) (Int.natCast_nonneg m)
      rwa [mul_add,mul_one] at hq
  unfold binaryGap
  by_cases hs : m ≤ 4
  · refine ⟨m*k+1,by omega,root_adjacent (k := k) (Or.inl rfl),fun b hb hl => ?_⟩
    obtain ⟨q,hq⟩ := root_multiple hb
    have hstep := step q
    omega
  · refine ⟨m*k+m-1,by omega,root_adjacent (k := k+1) (Or.inr ?_),fun b hb hl => ?_⟩
    · rw [Nat.mul_succ]
      omega
    · obtain ⟨q,hq⟩ := root_multiple hb
      have hstep := step q
      omega

end TongWorld.ArithmeticCuts
