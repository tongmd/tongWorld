import TongWorld.ResidualRank

/-! # A common divisor test for signed diagonal residuals -/

namespace TongWorld.ArithmeticCuts

/-- A rank drop with only signed diagonal unit errors on the denominator
grid requires the modulus to divide the least common multiple of the two
neighboring integers. -/
theorem diagonal_divisor {I : Type*} [Fintype I] [DecidableEq I] {R m d : ℕ}
    (hm : 2 ≤ m) (hd : 0 < d) (hr : R < Fintype.card I)
    (F G : Matrix I I ℤ) (Z : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (h : ∀ i j, Z i j + (m:ℝ)*G i j + (F i j:ℝ)/d = (1 : Matrix I I ℝ) i j)
    (hdiag : ∀ i, F i i = 0 ∨ F i i = 1 ∨ F i i = -1)
    (hoff : ∀ i j, i ≠ j → F i j = 0) :
    m ∣ Nat.lcm (d-1) (d+1) := by
  let a := Nat.lcm (d-1) (d+1)
  have hp : (d:ℤ)-1 ∣ (a:ℤ) := by
    have h' := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left (d-1) (d+1))
    rwa [Nat.cast_sub hd, Nat.cast_one] at h'
  have hn : (d:ℤ)+1 ∣ (a:ℤ) := by
    exact_mod_cast Nat.dvd_lcm_right (d-1) (d+1)
  have hk (i : I) : ∃ k : ℤ, k * ((d:ℤ) - F i i) = (a:ℤ) * d := by
    rcases hdiag i with hi | hi | hi
    · exact ⟨a,by rw [hi, sub_zero]⟩
    · obtain ⟨k,hk⟩ := hp
      exact ⟨k*d,by rw [hi,hk]; ring⟩
    · obtain ⟨k,hk⟩ := hn
      exact ⟨k*d,by rw [hi,hk]; ring⟩
  by_contra hb
  have hb' : ¬ (m:ℤ) ∣ (a:ℤ) := fun h' => hb (Int.natCast_dvd_natCast.mp h')
  have hfull := residual_rank hm hd hb' F G Z h hk
    (fun i j hij hne => (hne (hoff i j hij)).elim)
  exact (lt_of_le_of_lt hz hr).ne hfull

/-- Outside the least common multiple condition, the rank budget controls
every set of rows with signed diagonal unit residuals and no other error. -/
theorem diagonal_block_cap {I : Type*} [Fintype I] [DecidableEq I] {R m d : ℕ}
    (hm : 2 ≤ m) (hd : 0 < d) (hbad : ¬ m ∣ Nat.lcm (d-1) (d+1))
    (F G : Matrix I I ℤ) (Z : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (h : ∀ i j, Z i j + (m:ℝ)*G i j + (F i j:ℝ)/d = (1 : Matrix I I ℝ) i j)
    (S : Finset I) (hs : ∀ i ∈ S, (F i i = 0 ∨ F i i = 1 ∨ F i i = -1) ∧
      ∀ j, i ≠ j → F i j = 0) : S.card ≤ R := by
  by_contra! hr
  let f (i : S) := i.val
  have hcard : R < Fintype.card S := by rwa [Fintype.card_coe]
  apply hbad
  refine diagonal_divisor hm hd hcard (F.submatrix f f) (G.submatrix f f) (Z.submatrix f f)
    ((rank_selection_le Z f f).trans hz) ?_ ?_ ?_
  · intro i j
    simpa only [Matrix.one_apply, Subtype.val_inj, Matrix.submatrix_apply, f] using h i j
  · exact fun i => (hs i i.property).1
  · exact fun i j hij => (hs i i.property).2 j fun h' => hij (Subtype.ext h')

theorem lcm_five_two : ¬ 5 ∣ Nat.lcm (2-1) (2+1) := by decide

end TongWorld.ArithmeticCuts
