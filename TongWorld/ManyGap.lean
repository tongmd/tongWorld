import TongWorld.ManyCost
import TongWorld.FamilyEnergy

/-! # A quadratic energy bound from a family of separating cuts -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I J : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]
    [Fintype I] [Fintype J] {s R m d q : ℕ}

/-- When every residue representative of d has magnitude at least q,
a family of at least q squared cuts forces q squared units of error
per missing rank. The occupied blocks may meet only on the support. -/
theorem many_cut_gap (e : I ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j))
    (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (hn : Fintype.card I = s + R) (hm : Nat.Prime m) (hd : 0 < d)
    (hbad : ∀ x : ℤ, x.natAbs < q → ¬ (m:ℤ) ∣ (d:ℤ)-x)
    (hq : q^2 ≤ Fintype.card J) (B G : Entries A → ℤ) (Z E : Entries A → ℝ)
    (hz : ∀ j, (tabulate (C j) Z).rank ≤ R)
    (ha : ∀ x, Z x = (B x:ℝ)/d)
    (h : ∀ x, Z x + (m:ℝ)*G x + E x = supportTensor e x) :
    (q:ℝ)^2 * s ≤ (d:ℝ)^2 * ∑ x, E x^2 := by
  let F (x : Entries A) := (d:ℤ)*((if x ∈ Set.range e then 1 else 0) - (m:ℤ)*G x) - B x
  have grid (x : Entries A) : (F x:ℝ) = (d:ℝ)*E x := by
    have he : E x = supportTensor e x - (m:ℝ)*G x - (B x:ℝ)/d := by
      rw [← ha]
      linarith only [h x]
    rw [he]
    simp only [F, supportTensor, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      apply_ite Int.cast, Int.cast_one, Int.cast_zero]
    field_simp
    ring
  have hF (x : Entries A) : Z x + (m:ℝ)*G x + (F x:ℝ)/d = supportTensor e x := by
    rw [grid, mul_div_cancel_left₀ _ (by positivity : (d:ℝ) ≠ 0)]
    exact h x
  let r : ℝ := (Finset.univ.filter fun i => q ≤ (F (e i)).natAbs).card
  let H := ∑ i, (F (e i):ℝ)^2
  let L (j : J) := ∑ x, ∑ y, (spliceMatrix e (C j) (fun t => (F t:ℝ)) x y)^2
  have hdiag : (q:ℝ)^2 * r ≤ H := by
    simpa only [Matrix.diagonal_apply_eq] using
      many_diagonal_charge q (Matrix.diagonal (fun i => F (e i)))
  have hcost (j : J) : (s:ℝ) + H ≤ r + L j := by
    have hw := many_diagonal_cost hn hm hd hbad (spliceMatrix e (C j) F)
      (spliceMatrix e (C j) G) (spliceMatrix e (C j) Z)
      ((splice_rank e (C j) Z).trans (hz j))
      (fun x y => (hF _).trans (splice_support e (C j) (hc j) x y))
    simpa only [spliceMatrix, Matrix.of_apply, splice_self, L, r, H] using hw
  suffices htotal : (q:ℝ)^2 * s ≤ ∑ x, (F x:ℝ)^2 by
    simpa only [grid, mul_pow, ← Finset.mul_sum] using htotal
  rcases le_total (s:ℝ) r with hr | hr
  · refine ((mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans hdiag).trans ?_
    unfold H
    rw [← Finset.sum_image (f := fun x => (F x:ℝ)^2) e.injective.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hcost j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hfamily : (∑ j, L j) + H ≤ (∑ x, (F x:ℝ)^2) + (Fintype.card J:ℝ)*H :=
      splice_family_energy e C hc hi (fun x => (F x:ℝ))
    have hq' : (q:ℝ)^2 ≤ Fintype.card J := by exact_mod_cast hq
    have hcount := mul_le_mul_of_nonneg_right hq' (sub_nonneg.mpr hr)
    linarith only [hcount, hdiag, hsum, hfamily]

end TongWorld.ArithmeticCuts
