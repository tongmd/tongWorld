import TongWorld.PrimeTriangle

/-! # Charging both strict triangles of the residual matrix -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {I : Type*} [Fintype I] {s R m d q : ℕ}

/-- Every missing rank costs a large diagonal entry or at least one
unit of error in the strict upper triangle. -/
private theorem upper_triangle_cost [LinearOrder I] (hn : Fintype.card I = s + R)
    (F : Matrix I I ℤ)
    (hcap : (Finset.univ.filter fun i =>
      (F i i).natAbs < q ∧ ∀ j, i < j → F i j = 0).card ≤ R) :
    (s:ℝ) ≤ ((Finset.univ.filter (fun i => q ≤ (F i i).natAbs)).card:ℝ) +
      ∑ i, ∑ j, if i < j then (F i j:ℝ)^2 else 0 := by
  let good (i : I) := (F i i).natAbs < q ∧ ∀ j, i < j → F i j = 0
  have hcap' : ((Finset.univ.filter good).card:ℝ) ≤ R := Nat.cast_le.mpr hcap
  have hrow (i : I) : (1:ℝ) ≤
      (if good i then (1:ℝ) else 0) + (if q ≤ (F i i).natAbs then (1:ℝ) else 0) +
      ∑ j, if i < j then (F i j:ℝ)^2 else 0 := by
    have hp (j : I) : (0:ℝ) ≤ if i < j then (F i j:ℝ)^2 else 0 := by
      split
      · exact sq_nonneg _
      · exact le_rfl
    have hn := Finset.sum_nonneg (s := Finset.univ) fun j _ => hp j
    by_cases hi : good i
    · rw [if_pos hi]
      split <;> linarith only [hn]
    rw [if_neg hi, zero_add]
    by_cases hbig : q ≤ (F i i).natAbs
    · rw [if_pos hbig]
      exact le_add_of_nonneg_right hn
    rw [if_neg hbig, zero_add]
    have hex : ¬ ∀ j, i < j → F i j = 0 := fun h' => hi ⟨lt_of_not_ge hbig,h'⟩
    push_neg at hex
    obtain ⟨j,hij,hj⟩ := hex
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ j))
    rw [if_pos hij, one_le_sq_iff_one_le_abs]
    exact_mod_cast Int.one_le_abs hj
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hn, Nat.cast_add] at hsum
  linarith only [hsum,hcap']

private theorem triangle_energy [LinearOrder I] (F : Matrix I I ℤ) :
    (∑ i, (F i i:ℝ)^2) +
      ((∑ i, ∑ j, if i < j then (F i j:ℝ)^2 else 0) +
       (∑ i, ∑ j, if j < i then (F i j:ℝ)^2 else 0)) = ∑ i, ∑ j, (F i j:ℝ)^2 := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdiag : (F i i:ℝ)^2 = ∑ j, if i = j then (F i j:ℝ)^2 else 0 := by simp
  rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [hij, hij.ne, not_lt_of_ge hij.le]
  · simp [hij]
  · simp [hij, hij.ne', not_lt_of_ge hij.le]

/-- Applying the triangular rank bound in opposite orders counts the
off-diagonal energy once and the large diagonal entries twice. -/
theorem prime_triangle_cost [DecidableEq I] (hn : Fintype.card I = s + R)
    (hm : Nat.Prime m) (hd : 0 < d)
    (hbad : ∀ x : ℤ, x.natAbs < q → ¬ (m:ℤ) ∣ (d:ℤ)-x)
    (F G : Matrix I I ℤ) (Z : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (h : ∀ i j, Z i j + (m:ℝ)*G i j + (F i j:ℝ)/d = (1 : Matrix I I ℝ) i j) :
    2*(s:ℝ) + (∑ i, (F i i:ℝ)^2) ≤
      2*((Finset.univ.filter (fun i => q ≤ (F i i).natAbs)).card:ℝ) +
      (∑ i, ∑ j, (F i j:ℝ)^2) := by
  letI : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  letI : DecidableEq I := LinearOrder.toDecidableEq
  have h' (i j : I) :
      Z i j + (m:ℝ)*G i j + (F i j:ℝ)/d = (1 : Matrix I I ℝ) i j := by
    refine (h i j).trans ?_
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hu := upper_triangle_cost hn F (prime_triangle_rows hm hd hbad F G Z hz h')
  have hl : (s:ℝ) ≤ ((Finset.univ.filter (fun i => q ≤ (F i i).natAbs)).card:ℝ) +
      ∑ i, ∑ j, if j < i then (F i j:ℝ)^2 else 0 :=
    upper_triangle_cost (I := OrderDual I) hn F
      (prime_triangle_rows (I := OrderDual I) hm hd hbad F G Z hz h')
  linarith only [hu,hl,triangle_energy F]

end TongWorld.ArithmeticCuts
