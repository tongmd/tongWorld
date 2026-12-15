import TongWorld.RobustMerge

/-!
# Energy of the cyclic residual

For each input pair, varying the output label permutes the exponents
from 0 to N − 1. Summing the squares first along this coordinate gives
an exact geometric sum and a bound relative to the decoder energy.
-/

namespace TongWorld.ArithmeticCuts
noncomputable section

variable {N B : ℕ}

/-- The representative of i + j − k in the range 0 through N − 1. -/
def cyclicResidue (i j k : Fin N) : ℕ :=
  (i.val + j.val + N - k.val) % N

def cyclicError (B : ℕ) (i j k : Fin N) : ℝ :=
  - (B : ℝ) ^ (cyclicResidue i j k) / ((B : ℝ)^N - 1)

/-- The output coordinate runs once through every residue class. -/
def cyclicResiduePerm (i j : Fin N) : Equiv.Perm (Fin N) :=
  Equiv.ofBijective (fun k => ⟨cyclicResidue i j k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) (by
    apply Finite.injective_iff_bijective.mp
    intro k l h
    let a := i.val + j.val + N
    have hmod : Nat.ModEq N (a - k.val) (a - l.val) := congrArg Fin.val h
    have he := hmod.add_right k.val
    rw [Nat.sub_add_cancel (by dsimp [a]; omega : k.val ≤ a)] at he
    apply Fin.ext
    apply Nat.ModEq.eq_of_lt_of_lt _ k.isLt l.isLt
    apply Nat.ModEq.add_left_cancel' (a - l.val)
    rw [Nat.sub_add_cancel (by dsimp [a]; omega : l.val ≤ a)]
    exact he.symm)

@[simp] theorem cyclicResiduePerm_val (i j k : Fin N) :
    (cyclicResiduePerm i j k).val = cyclicResidue i j k := rfl

/-- Squared error for one fixed input pair. -/
theorem cyclic_energy_pair (i j : Fin N) (hN : 0 < N) (hB : 2 ≤ B) :
    (∑ k, cyclicError B i j k ^ 2) =
      ((B : ℝ)^N + 1) / (((B : ℝ)^N - 1) * ((B : ℝ)^2 - 1)) := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B from hB)
  have hn : 1 < (B : ℝ)^N := one_lt_pow₀ hb hN.ne'
  have hs : 1 < (B : ℝ)^2 := one_lt_pow₀ hb (by decide)
  calc
    _ = ∑ k, ((B : ℝ)^2) ^ (cyclicResiduePerm i j k).val / ((B : ℝ)^N - 1)^2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [cyclicError, div_pow, neg_sq, cyclicResiduePerm_val, ← pow_mul, pow_mul']
    _ = (∑ k : Fin N, ((B : ℝ)^2)^k.val) / ((B : ℝ)^N - 1)^2 := by
      rw [← Finset.sum_div, Equiv.sum_comp (cyclicResiduePerm i j)
        (fun k => ((B : ℝ)^2)^k.val)]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ((B : ℝ)^2)^k) N, geom_sum_eq hs.ne',
        ← pow_mul (B : ℝ) 2 N, pow_mul']
      field_simp [ne_of_gt (sub_pos.mpr hn), ne_of_gt (sub_pos.mpr hs)]
      ring

/-- Exact squared Frobenius error, summed over all N² pairs. -/
theorem cyclic_energy_eq (hN : 0 < N) (hB : 2 ≤ B) :
    (∑ i : Fin N, ∑ j, ∑ k, cyclicError B i j k ^ 2) =
      (N : ℝ)^2 * ((B : ℝ)^N + 1) / (((B : ℝ)^N - 1) * ((B : ℝ)^2 - 1)) := by
  simp_rw [fun i j : Fin N => cyclic_energy_pair i j hN hB]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The relative Frobenius error is at most 1/(B−1), uniformly in N. -/
theorem cyclic_energy_le (hN : 0 < N) (hB : 2 ≤ B) :
    (∑ i : Fin N, ∑ j, ∑ k, cyclicError B i j k ^ 2) ≤
      (N : ℝ)^2 / ((B : ℝ) - 1)^2 := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B from hB)
  have hn : (B : ℝ) ≤ (B : ℝ)^N := by
    simpa using pow_le_pow_right₀ hb.le (show 1 ≤ N from hN)
  have hs : 1 < (B : ℝ)^2 := one_lt_pow₀ hb (by decide)
  rw [cyclic_energy_eq hN hB, div_le_div_iff₀
    (mul_pos (sub_pos.mpr (hb.trans_le hn)) (sub_pos.mpr hs))
    (pow_pos (sub_pos.mpr hb) 2)]
  apply sub_nonneg.mp
  convert mul_nonneg (mul_nonneg (show 0 ≤ 2 * (N : ℝ)^2 by positivity)
    (sub_nonneg.mpr hb.le)) (sub_nonneg.mpr hn) using 1
  ring

end
end TongWorld.ArithmeticCuts
