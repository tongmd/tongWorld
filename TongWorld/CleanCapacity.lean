import TongWorld.ResidueRank
import TongWorld.NeighborFactors
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factorization.PrimePow

/-! # Rank constraints on rows with no off-diagonal error -/

namespace TongWorld.ArithmeticCuts

private theorem prime_power_avoids_lcm {I : Type*} {b : ℕ} (hb : IsPrimePow b)
    (S : Finset I) (f : I → ℕ) (hf : ∀ i ∈ S, ¬ b ∣ f i) : ¬ b ∣ S.lcm f := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty]
    exact fun h => hb.ne_one (Nat.eq_one_of_dvd_one h)
  | @insert i S _ ih =>
    intro h
    rw [Finset.lcm_insert] at h
    change b ∣ Nat.lcm (f i) (S.lcm f) at h
    obtain ⟨p,q,hpq,hcop,hp,hq⟩ := coprime_factors_of_dvd_lcm h
    rcases (hcop.isPrimePow_dvd_mul hb).mp (dvd_of_eq hpq.symm) with h' | h'
    · exact hf i (Finset.mem_insert_self _ _) (h'.trans hp)
    · exact ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) (h'.trans hq)

variable {I : Type*} [Fintype I] [DecidableEq I] {R m d b : ℕ}
    (hm : 2 ≤ m) (hd : 0 < d) (hb : IsPrimePow b) (hbdiv : b ∣ m*d)
    (F G : Matrix I I ℤ) (Z : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (h : ∀ i j, Z i j + (m:ℝ)*G i j + (F i j:ℝ)/d = (1 : Matrix I I ℝ) i j)

include hm hd hb hbdiv hz h

/-- A principal block whose residual is diagonal has full rank if none
of its diagonal numerators vanishes modulo the chosen prime power. -/
private theorem clean_block_capacity (S : Finset I)
    (hdiag : ∀ i ∈ S, ¬ b ∣ ((d:ℤ) - F i i).natAbs)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → F i j = 0) : S.card ≤ R := by
  let f (i : I) := ((d:ℤ) - F i i).natAbs
  let a := S.lcm f
  have ha : ¬ ((m*d:ℕ):ℤ) ∣ (a:ℤ) := by
    intro hdiv
    exact prime_power_avoids_lcm hb S f hdiag (hbdiv.trans (Int.natCast_dvd_natCast.mp hdiv))
  have hk (i : S) : ∃ k : ℤ, k * ((d:ℤ) - F i i) = a := by
    have hi : f i ∣ a := Finset.dvd_lcm i.property
    obtain ⟨k,hk⟩ := Int.dvd_natCast.mpr hi
    exact ⟨k,(mul_comm _ _).trans hk.symm⟩
  choose k hk using hk
  let U := Z.submatrix (fun i : S => i.val) (fun j : S => j.val)
  let D := Matrix.diagonal (fun i : S => (k i:ℝ)*d)
  let K : Matrix S S ℤ := Matrix.of fun i j => k i * G i j
  have hB (i j : S) : (D * U) i j =
      ((a:ℤ):ℝ) * (1 : Matrix S S ℝ) i j - ((m*d:ℕ):ℝ)*K i j := by
    have hrow : (d:ℝ) * (Z i j + (m:ℝ)*G i j) + F i j =
        (d:ℝ) * (1 : Matrix S S ℝ) i j := by
      have h' := congrArg (fun x : ℝ => (d:ℝ)*x) (h i j)
      simpa only [mul_add, mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0),
        Matrix.one_apply, Subtype.val_inj] using h'
    have hscale : (k i:ℝ) * ((d:ℝ) * (1 : Matrix S S ℝ) i j - F i j) =
        (a:ℝ) * (1 : Matrix S S ℝ) i j := by
      by_cases hij : i = j
      · subst j
        rw [Matrix.one_apply_eq, mul_one, mul_one]
        exact_mod_cast hk i
      · rw [Matrix.one_apply_ne hij, hoff i i.property j j.property
          (fun he => hij (Subtype.ext he))]
        simp
    simp only [D, K, U, Matrix.diagonal_mul, Matrix.submatrix_apply, Matrix.of_apply,
      Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    linear_combination (k i:ℝ) * hrow + hscale
  have hmd : 2 ≤ m*d := hm.trans (Nat.le_mul_of_pos_right m hd)
  have hr := residue_rank hmd ha K (D * U) hB
  rw [← Fintype.card_coe, ← hr]
  exact (Matrix.rank_mul_le_right D U).trans
    ((rank_selection_le Z (fun i : S => i.val) (fun i : S => i.val)).trans hz)

/-- For a diagonal residual, at most R numerators survive modulo each
prime power dividing the product of modulus and denominator. -/
theorem clean_capacity (hoff : ∀ i j, i ≠ j → F i j = 0) :
    (Finset.univ.filter fun i => ¬ b ∣ ((d:ℤ)-F i i).natAbs).card ≤ R := by
  exact clean_block_capacity hm hd hb hbdiv F G Z hz h _
    (fun _ hi => (Finset.mem_filter.mp hi).2) (fun i _ j _ => hoff i j)

/-- The same bound restricted to rows without off-diagonal error.
No restriction is imposed on the remaining rows. -/
theorem clean_rows_capacity :
    (Finset.univ.filter fun i =>
      (∀ j, i ≠ j → F i j = 0) ∧ ¬ b ∣ ((d:ℤ)-F i i).natAbs).card ≤ R := by
  exact clean_block_capacity hm hd hb hbdiv F G Z hz h _
    (fun _ hi => (Finset.mem_filter.mp hi).2.2)
    (fun _ hi j _ => (Finset.mem_filter.mp hi).2.1 j)

end TongWorld.ArithmeticCuts
