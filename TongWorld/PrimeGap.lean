import TongWorld.ManyCost
import TongWorld.PrimeCharge
import TongWorld.PowerResidue
import TongWorld.FamilyEnergy

/-! # Both triangular halves contribute to the prime energy bound -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I J : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]
    [Fintype I] [Fintype J] {s R m d q : ℕ} {ε : ℝ}

/-- Every missing dimension costs at least the smaller of q squared
and twice the number of independent cuts. No coprimality is needed. -/
theorem prime_cut_gap_min (e : I ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j))
    (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (hn : Fintype.card I = s + R) (hm : Nat.Prime m) (hd : 0 < d)
    (hbad : ∀ x : ℤ, x.natAbs < q → ¬ (m:ℤ) ∣ (d:ℤ)-x)
    (B G : Entries A → ℤ) (Z E : Entries A → ℝ)
    (hz : ∀ j, (tabulate (C j) Z).rank ≤ R)
    (ha : ∀ x, Z x = (B x:ℝ)/d)
    (h : ∀ x, Z x + (m:ℝ)*G x + E x = supportTensor e x) :
    (s:ℝ) * min ((q:ℝ)^2) (2*Fintype.card J) ≤ (d:ℝ)^2 * ∑ x, E x^2 := by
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
  have hcost (j : J) : 2*(s:ℝ) + H ≤ 2*r + L j := by
    have hw := prime_triangle_cost hn hm hd hbad (spliceMatrix e (C j) F)
      (spliceMatrix e (C j) G) (spliceMatrix e (C j) Z)
      ((splice_rank e (C j) Z).trans (hz j))
      (fun x y => (hF _).trans (splice_support e (C j) (hc j) x y))
    simpa only [spliceMatrix, Matrix.of_apply, splice_self, L, r, H] using hw
  let t := min ((q:ℝ)^2) (2*Fintype.card J)
  have ht : 0 ≤ t := le_min (sq_nonneg _) (by positivity)
  have hcharge : t*r ≤ H := (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (show 0 ≤ r by unfold r; positivity)).trans hdiag
  suffices htotal : (s:ℝ) * t ≤ ∑ x, (F x:ℝ)^2 by
    simpa only [grid, mul_pow, ← Finset.mul_sum] using htotal
  rcases le_total (s:ℝ) r with hr | hr
  · rw [mul_comm (s:ℝ)]
    refine ((mul_le_mul_of_nonneg_left hr ht).trans hcharge).trans ?_
    unfold H
    rw [← Finset.sum_image (f := fun x => (F x:ℝ)^2) e.injective.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hcost j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hfamily : (∑ j, L j) + H ≤ (∑ x, (F x:ℝ)^2) + (Fintype.card J:ℝ)*H :=
      splice_family_energy e C hc hi (fun x => (F x:ℝ))
    have hcount := mul_le_mul_of_nonneg_right (show t ≤ 2*Fintype.card J from
      min_le_right _ _) (sub_nonneg.mpr hr)
    linarith only [hcount,hcharge,hsum,hfamily]

theorem prime_cut_gap (e : I ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j))
    (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (hn : Fintype.card I = s + R) (hm : Nat.Prime m) (hd : 0 < d)
    (hbad : ∀ x : ℤ, x.natAbs < q → ¬ (m:ℤ) ∣ (d:ℤ)-x)
    (hq : q^2 ≤ 2*Fintype.card J) (B G : Entries A → ℤ) (Z E : Entries A → ℝ)
    (hz : ∀ j, (tabulate (C j) Z).rank ≤ R)
    (ha : ∀ x, Z x = (B x:ℝ)/d)
    (h : ∀ x, Z x + (m:ℝ)*G x + E x = supportTensor e x) :
    (q:ℝ)^2 * s ≤ (d:ℝ)^2 * ∑ x, E x^2 := by
  have gap := prime_cut_gap_min e C hc hi hn hm hd hbad B G Z E hz ha h
  have hq' : (q:ℝ)^2 ≤ 2*Fintype.card J := by exact_mod_cast hq
  rwa [min_eq_left hq',mul_comm (s:ℝ)] at gap

/-- For a prime modulus and coprime d, the distance formula already
holds with half as many blocks as given by the prime-power argument. -/
theorem prime_fixed_iff (e : I ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j))
    (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (hn : Fintype.card I = s + R) (hr : s ≤ R) (hm : Nat.Prime m) (hd : 0 < d)
    (hcop : Nat.Coprime m d) (hk : (residueDistance d m)^2 ≤ 2*Fintype.card J)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → ∀ j, (tabulate (C j) Z).rank ≤ R) :
    TensorFeasible (supportTensor e) P m d ε ↔
      (s:ℝ) * (residueDistance d m:ℝ)^2 ≤ (d:ℝ)^2*(ε^2*Fintype.card I) := by
  constructor
  · rintro ⟨_,B,G,Z,E,hP,ha,h,hE⟩
    rw [support_energy] at hE
    have hbad (x : ℤ) (hx : x.natAbs < residueDistance d m) : ¬ (m:ℤ) ∣ (d:ℤ)-x := by
      intro hx'
      apply residue_distance_lower d hm.pos x hx
      exact Int.natCast_dvd_natCast.mp (by simpa using hx')
    have gap := prime_cut_gap e C hc hi hn hm hd hbad hk B G Z E (hz Z hP) ha h
    rw [mul_comm (s:ℝ)]
    exact gap.trans (mul_le_mul_of_nonneg_left hE (sq_nonneg _))
  intro herr
  obtain ⟨hd',B,G,Z,E,hZ,ha,h,hE⟩ := distance_upper e hn hr hm.two_le hd hm.pos
    (fun a ha => (hcop.isPrimePow_dvd_mul ha).mp) ((mul_comm _ _).trans_le herr)
  exact ⟨hd',B,G,Z,E,hp Z hZ,ha,h,hE⟩

end TongWorld.ArithmeticCuts
