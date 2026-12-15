import TongWorld.UniversalPrecision

/-!
# Cyclic versus arbitrary tables under the same rounding criterion

The cyclic table takes values in {0,1}. All its shifts are
recovered at the half-unit threshold with a denominator at most m^(2N).
This places the table inside the exceptional set of the counting theorem
as soon as N ≥ 12.
-/

namespace TongWorld.ArithmeticCuts
noncomputable section

variable {N m : ℕ}

def cyclicTable (N : ℕ) (hm : 2 ≤ m) : ResidueTable N m :=
  fun i j k => if cyclicDecoder i j = k then ⟨1,hm⟩ else ⟨0,by omega⟩

theorem cyclic_grid_budget (hN : 0 < N) (hm : 2 ≤ m) :
    ∃ d ≤ m^(2*N), Nat.Coprime d m ∧ FitsGrid (cyclicTable N hm) d := by
  letI : NeZero N := ⟨hN.ne'⟩
  let B := 2*m
  have hB : 4 ≤ B := by unfold B; omega
  have hmB : m ∣ B := dvd_mul_left _ _
  have hBN := Nat.one_lt_pow hN.ne' (show 1 < B by omega)
  have hd : (↑(B^N - 1 : ℕ) : ℝ) = (B:ℝ)^N - 1 := by
    rw [Nat.cast_sub hBN.le,Nat.cast_pow,Nat.cast_one]
  have hpos : 0 < (B:ℝ)^N-1 := sub_pos.mpr (by exact_mod_cast hBN)
  have hbase : B ≤ m^2 := by unfold B; nlinarith
  choose G hG using fun i j k : Fin N =>
    cyclic_digit hN (by omega : 2 ≤ B) hmB (i.val+j.val+N-k.val) (by omega)
  refine ⟨B^N-1, ?_, cyclic_denominator_coprime hN (by omega : 2 ≤ B) hmB, by omega,
    fun i => (B:ℝ)^i.val, fun j => (B:ℝ)^j.val,
    fun k => (B:ℝ)^(N-k.val) / ((B:ℝ)^N-1),
    fun i j k => (B:ℤ)^(i.val+j.val+N-k.val), G, ?_⟩
  · rw [pow_mul]
    exact (Nat.sub_le _ 1).trans (Nat.pow_le_pow_left hbase N)
  intro i j k
  rw [← mul_div_assoc, ← pow_add, ← pow_add, ← Nat.add_sub_assoc k.isLt.le]
  refine ⟨by rw [hd,Int.cast_pow,Int.cast_natCast], ?_⟩
  have ht : ((cyclicTable N hm i j k).val:ℝ) =
      if (i.val+j.val+N-k.val) % N = 0 then 1 else 0 := by
    simp only [cyclicTable, cyclicDecoder_eq_iff]
    split <;> norm_num
  rw [ht, ← hG, add_sub_cancel_left, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  let r := (i.val+j.val+N-k.val) % N
  have h1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hr := pow_le_pow_right₀ h1 (show r+1 ≤ N from Nat.mod_lt _ hN)
  rw [pow_succ] at hr
  have h4 : (4:ℝ) ≤ B := by exact_mod_cast hB
  rw [div_lt_div_iff₀ hpos (by norm_num : (0:ℝ) < 2)]
  change (B:ℝ)^r * 2 < _
  nlinarith [one_le_pow₀ h1 (n := r)]

/-- For N ≥ 12 this explicit table belongs to the small-budget family
whose fraction is bounded in rare_small_denominators. -/
theorem cyclic_is_exceptional (hN : 12 ≤ N) (hm : 2 ≤ m) :
    FitsBudget (cyclicTable N hm) (m^(N^2/6)) := by
  obtain ⟨d,hd,_,hf⟩ := cyclic_grid_budget (by omega : 0 < N) hm
  have he : 2*N ≤ N^2/6 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 6)]
    nlinarith
  exact ⟨d,hd.trans (Nat.pow_le_pow_right (by omega) he),hf⟩

end
end TongWorld.ArithmeticCuts
