import TongWorld.ResidualRank
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.RingTheory.Int.Basic

/-! # A diagonal threshold for a prime correction modulus -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {I : Type*} [Fintype I] {s R m d q : ℕ}

/-- The diagonal entries of absolute value at least q each contribute
at least q squared to the diagonal energy. -/
theorem many_diagonal_charge (q : ℕ) (F : Matrix I I ℤ) :
    (q:ℝ)^2 * ((Finset.univ.filter fun i => q ≤ (F i i).natAbs).card:ℝ) ≤
      ∑ i, (F i i:ℝ)^2 := by
  let T := Finset.univ.filter fun i => q ≤ (F i i).natAbs
  calc
    _ = ∑ _i ∈ T, (q:ℝ)^2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ T, (F i i:ℝ)^2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h : (q:ℝ) ≤ ((F i i).natAbs:ℝ) := Nat.cast_le.mpr (Finset.mem_filter.mp hi).2
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (sq_abs _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

variable [DecidableEq I]

/-- On a principal block with no off-diagonal residual, multiply the
small diagonal numerators together. Their product is nonzero modulo
the prime, so scaling the rows certifies full rank on the block. -/
theorem many_diagonal_cap (hm : Nat.Prime m) (hd : 0 < d)
    (hbad : ∀ x : ℤ, x.natAbs < q → ¬ (m:ℤ) ∣ (d:ℤ)-x)
    (F G : Matrix I I ℤ) (Z : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (h : ∀ i j, Z i j + (m:ℝ)*G i j + (F i j:ℝ)/d = (1 : Matrix I I ℝ) i j)
    (S : Finset I) (hs : ∀ i ∈ S, (F i i).natAbs < q ∧ ∀ j, i ≠ j → F i j = 0) :
    S.card ≤ R := by
  let f (i : S) := i.val
  let a := ∏ i ∈ S, ((d:ℤ) - F i i)
  have ha : ¬ (m:ℤ) ∣ a :=
    (Nat.prime_iff_prime_int.mp hm).not_dvd_finset_prod (fun i hi => hbad _ (hs i hi).1)
  have hr : (Z.submatrix f f).rank = Fintype.card S := by
    refine residual_rank hm.two_le hd ha (F.submatrix f f) (G.submatrix f f)
      (Z.submatrix f f) ?_ ?_ ?_
    · intro i j
      simpa only [Matrix.one_apply, Subtype.val_inj, Matrix.submatrix_apply, f] using h i j
    · intro i
      have hi : (d:ℤ) - F i i ∣ a :=
        Finset.dvd_prod_of_mem (fun j => (d:ℤ) - F j j) i.property
      obtain ⟨k,hk⟩ := dvd_mul_of_dvd_left hi (d:ℤ)
      exact ⟨k, (mul_comm _ _).trans hk.symm⟩
    · intro i j hij hne
      exact (hne ((hs i i.property).2 j fun h' => hij (Subtype.ext h'))).elim
  rw [← Fintype.card_coe, ← hr]
  exact (rank_selection_le Z f f).trans hz

/-- Each missing rank costs either a diagonal coefficient of magnitude
at least q or one unit of off-diagonal energy. -/
theorem many_diagonal_cost (hn : Fintype.card I = s + R) (hm : Nat.Prime m) (hd : 0 < d)
    (hbad : ∀ x : ℤ, x.natAbs < q → ¬ (m:ℤ) ∣ (d:ℤ)-x)
    (F G : Matrix I I ℤ) (Z : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (h : ∀ i j, Z i j + (m:ℝ)*G i j + (F i j:ℝ)/d = (1 : Matrix I I ℝ) i j) :
    (s:ℝ) + (∑ i, (F i i:ℝ)^2) ≤
      ((Finset.univ.filter (fun i => q ≤ (F i i).natAbs)).card:ℝ) +
      (∑ i, ∑ j, (F i j:ℝ)^2) := by
  let good (i : I) := (F i i).natAbs < q ∧ ∀ j, i ≠ j → F i j = 0
  have hcap : ((Finset.univ.filter good).card:ℝ) ≤ R := by
    exact_mod_cast many_diagonal_cap hm hd hbad F G Z hz h (Finset.univ.filter good)
      (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hrow (i : I) : 1 + (F i i:ℝ)^2 ≤
      (if good i then (1:ℝ) else 0) + (if q ≤ (F i i).natAbs then (1:ℝ) else 0) +
      ∑ j, (F i j:ℝ)^2 := by
    have hdiag : (F i i:ℝ)^2 ≤ ∑ j, (F i j:ℝ)^2 :=
      Finset.single_le_sum (f := fun j => (F i j:ℝ)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    by_cases hi : good i
    · rw [if_pos hi]
      split <;> linarith only [hdiag]
    rw [if_neg hi, zero_add]
    by_cases hbig : q ≤ (F i i).natAbs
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
