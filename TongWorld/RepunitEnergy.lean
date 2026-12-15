import TongWorld.RepunitDigit

/-! # Exact energy of a normalized repunit error -/

namespace TongWorld.ArithmeticCuts
open Finset

variable {N B : ℕ}

/-- Compare the normalized digits to a unit at the highest exponent. -/
noncomputable def repunitError (N B r : ℕ) : ℝ :=
  (if r = N-1 then 1 else 0) - (B:ℝ)^r / (cyclicRepunit N B:ℝ)

private theorem repunit_shift (n B : ℕ) :
    (cyclicRepunit (n+1) B:ℝ) = (B:ℝ)*cyclicRepunit n B + 1 := by
  unfold cyclicRepunit
  rw [sum_range_succ']
  simp only [pow_succ', ← mul_sum, pow_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_one]

private theorem repunit_square_sum (n B : ℕ) :
    ((B:ℝ)+1)*(∑ r ∈ range n, ((B:ℝ)^r)^2) =
      2*cyclicRepunit n B + ((B:ℝ)-1)*(cyclicRepunit n B:ℝ)^2 := by
  induction n with
  | zero => simp [cyclicRepunit]
  | succ n ih =>
    rw [sum_range_succ', repunit_shift]
    have hrec (i : ℕ) : ((B:ℝ)^(i+1))^2 = (B:ℝ)^2*((B:ℝ)^i)^2 := by
      rw [pow_succ' (B:ℝ) i, mul_pow]
    simp only [hrec, ← mul_sum, pow_zero, one_pow]
    rw [mul_add, mul_left_comm ((B:ℝ)+1) ((B:ℝ)^2), ih]
    ring

/-- The sum of the squared tail errors and the squared leading error
reduces to twice the missing mass divided by B+1. -/
theorem repunit_energy_eq (hN : 0 < N) :
    (∑ r : Fin N, (repunitError N B r.val)^2) =
      2*(cyclicRepunit (N-1) B:ℝ) / (((B:ℝ)+1) * cyclicRepunit N B) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hpos : 0 < (cyclicRepunit (n+1) B:ℝ) := Nat.cast_pos.mpr (cyclic_repunit_pos hN)
  have hlast : repunitError (n+1) B n = (cyclicRepunit n B:ℝ)/cyclicRepunit (n+1) B := by
    rw [repunitError,Nat.succ_sub_one,if_pos rfl]
    field_simp
    unfold cyclicRepunit
    rw [sum_range_succ]
    push_cast
    ring
  have htail : (∑ r ∈ range n, (repunitError (n+1) B r)^2) =
      (∑ r ∈ range n, ((B:ℝ)^r)^2) / (cyclicRepunit (n+1) B:ℝ)^2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro r hr
    rw [repunitError,Nat.succ_sub_one,if_neg (mem_range.mp hr).ne,zero_sub,neg_sq,div_pow]
  rw [Fin.sum_univ_eq_sum_range (fun r => (repunitError (n+1) B r)^2),
    sum_range_succ, htail, hlast, Nat.succ_sub_one, div_pow, ← add_div]
  rw [div_eq_div_iff (by positivity) (by positivity), ← mul_assoc, mul_comm _ ((B:ℝ)+1),
    mul_add, repunit_square_sum, repunit_shift]
  ring

/-- The elementary bound obtained by replacing the missing mass by 1/B. -/
theorem repunit_energy_le (hN : 0 < N) (hB : 0 < B) :
    (∑ r : Fin N, (repunitError N B r.val)^2) ≤ 2 / ((B:ℝ)*((B:ℝ)+1)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [repunit_energy_eq hN, Nat.succ_sub_one, repunit_shift,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [Nat.cast_nonneg (α := ℝ) B]

theorem repunit_energy_base (hN : 0 < N) (hB : 0 < B) :
    (∑ r : Fin N, (repunitError N B r.val)^2) ≤ 2 / (B:ℝ)^2 := by
  refine (repunit_energy_le hN hB).trans (div_le_div_of_nonneg_left
    (by norm_num) (by positivity) ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem repunit_energy (hN : 0 < N) (hB : 2 ≤ B) :
    (∑ r : Fin N, (repunitError N B r.val)^2) ≤ 2 / ((B:ℝ)-1)^2 := by
  have hb : 0 < (B:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < B from hB))
  exact (repunit_energy_base hN (by omega : 0 < B)).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hb.le (sub_le_self _ zero_le_one) 2))

end TongWorld.ArithmeticCuts
