import TongWorld.DiagonalDivisor

/-! # Off-diagonal energy forced by a rank deficit -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

/-- At most R rows can have a small diagonal entry and no off-diagonal
error. Every other row either carries a large diagonal entry or pays at
least one unit of off-diagonal energy. -/
theorem diagonal_cost {I : Type*} [Fintype I] [DecidableEq I] {s R m d : ℕ}
    (hn : Fintype.card I = s + R) (hm : 2 ≤ m) (hd : 0 < d)
    (hbad : ¬ m ∣ Nat.lcm (d-1) (d+1))
    (F G : Matrix I I ℤ) (Z : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (h : ∀ i j, Z i j + (m:ℝ)*G i j + (F i j:ℝ)/d = (1 : Matrix I I ℝ) i j) :
    (s:ℝ) + (∑ i, (F i i:ℝ)^2) ≤
      ((Finset.univ.filter (fun i => 2 ≤ |F i i|)).card:ℝ) +
      (∑ i, ∑ j, (F i j:ℝ)^2) := by
  let good (i : I) := |F i i| < 2 ∧ ∀ j, i ≠ j → F i j = 0
  have hcap : ((Finset.univ.filter good).card:ℝ) ≤ R := by
    have cap := diagonal_block_cap hm hd hbad F G Z hz h (Finset.univ.filter good) (by
      intro i hi
      obtain ⟨hdg,hoff⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨hl,hu⟩ := abs_lt.mp hdg
      exact ⟨by omega,hoff⟩)
    exact_mod_cast cap
  have hrow (i : I) : 1 + (F i i:ℝ)^2 ≤
      (if good i then (1:ℝ) else 0) + (if 2 ≤ |F i i| then (1:ℝ) else 0) +
      ∑ j, (F i j:ℝ)^2 := by
    have hdiag : (F i i:ℝ)^2 ≤ ∑ j, (F i j:ℝ)^2 :=
      Finset.single_le_sum (f := fun j => (F i j:ℝ)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    by_cases hi : good i
    · rw [if_pos hi]
      split <;> linarith only [hdiag]
    rw [if_neg hi, zero_add]
    by_cases hbig : 2 ≤ |F i i|
    · rw [if_pos hbig]
      exact add_le_add le_rfl hdiag
    rw [if_neg hbig, zero_add]
    have hex : ¬ ∀ j, i ≠ j → F i j = 0 := fun h' => hi ⟨lt_of_not_ge hbig,h'⟩
    push_neg at hex
    obtain ⟨j,hij,hj⟩ := hex
    have hunit : 1 ≤ (F i j:ℝ)^2 := by
      rw [one_le_sq_iff_one_le_abs]
      exact_mod_cast Int.one_le_abs hj
    have hoff : 1 ≤ ∑ k ∈ Finset.univ.erase i, (F i k:ℝ)^2 :=
      hunit.trans (Finset.single_le_sum (f := fun k => (F i k:ℝ)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩))
    rw [← Finset.add_sum_erase Finset.univ (fun k => (F i k:ℝ)^2) (Finset.mem_univ i),
      add_comm (1:ℝ)]
    exact add_le_add le_rfl hoff
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hn, Nat.cast_add] at hsum
  linarith only [hsum,hcap]

end TongWorld.ArithmeticCuts
