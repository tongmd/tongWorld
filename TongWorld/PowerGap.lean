import TongWorld.CleanCapacity
import TongWorld.FamilyEnergy

/-! # Energy bounds for independent cuts from prime power divisors of md -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I J : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]
    [Fintype I] [Fintype J] {s R m d b q : ℕ}

/-- Each missing rank costs either a squared diagonal error of at least
q² or a unit of off-diagonal energy, charged here with weight K. -/
private theorem power_diagonal_cost [DecidableEq I]
    (hn : Fintype.card I = s + R) (hm : 2 ≤ m) (hd : 0 < d)
    (hb : IsPrimePow b) (hbdiv : b ∣ m*d)
    (hbad : ∀ x : ℤ, x.natAbs < q → ¬ b ∣ ((d:ℤ)-x).natAbs)
    (F G : Matrix I I ℤ) (Z : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (h : ∀ i j, Z i j + (m:ℝ)*G i j + (F i j:ℝ)/d = (1 : Matrix I I ℝ) i j)
    (K : ℝ) (hK : 0 ≤ K) :
    (s:ℝ) * min ((q:ℝ)^2) K ≤ (∑ i, (F i i:ℝ)^2) +
      K * ((∑ i, ∑ j, (F i j:ℝ)^2) - ∑ i, (F i i:ℝ)^2) := by
  let good (i : I) := (∀ j, i ≠ j → F i j = 0) ∧ ¬ b ∣ ((d:ℤ)-F i i).natAbs
  let t := min ((q:ℝ)^2) K
  have hcap : ((Finset.univ.filter good).card:ℝ) ≤ R := by
    exact_mod_cast clean_rows_capacity hm hd hb hbdiv F G Z hz h
  have hrow (i : I) : t ≤ (if good i then t else 0) +
      ((F i i:ℝ)^2 + K * ((∑ j, (F i j:ℝ)^2) - (F i i:ℝ)^2)) := by
    have hdiag : (F i i:ℝ)^2 ≤ ∑ j, (F i j:ℝ)^2 :=
      Finset.single_le_sum (f := fun j => (F i j:ℝ)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hnon := mul_nonneg hK (sub_nonneg.mpr hdiag)
    by_cases hi : good i
    · rw [if_pos hi]
      exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _) hnon)
    rw [if_neg hi, zero_add]
    by_cases hbig : q ≤ (F i i).natAbs
    · have hle : (q:ℝ) ≤ ((F i i).natAbs:ℝ) := Nat.cast_le.mpr hbig
      rw [Nat.cast_natAbs, Int.cast_abs] at hle
      refine le_add_of_le_of_nonneg ((min_le_left _ _).trans ?_) hnon
      exact (pow_le_pow_left₀ (by positivity) hle 2).trans_eq (sq_abs _)
    have hex : ¬ ∀ j, i ≠ j → F i j = 0 := fun h' => hi ⟨h',hbad _ (lt_of_not_ge hbig)⟩
    push_neg at hex
    obtain ⟨j,hij,hj⟩ := hex
    have hu : 1 ≤ (F i j:ℝ)^2 := by
      rw [one_le_sq_iff_one_le_abs]
      exact_mod_cast Int.one_le_abs hj
    have hoff : 1 ≤ ∑ k ∈ Finset.univ.erase i, (F i k:ℝ)^2 :=
      hu.trans (Finset.single_le_sum (f := fun k => (F i k:ℝ)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩))
    rw [← Finset.add_sum_erase Finset.univ (fun k => (F i k:ℝ)^2) (Finset.mem_univ i),
      add_sub_cancel_left]
    exact le_add_of_nonneg_of_le (sq_nonneg _) ((min_le_right _ _).trans
      (le_mul_of_one_le_right hK hoff))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, Nat.cast_add] at hsum
  have ht : 0 ≤ t := le_min (sq_nonneg _) hK
  linarith only [hsum, mul_le_mul_of_nonneg_right hcap ht]

/-- A prime power dividing md forces a lower bound per missing rank
equal to the smaller of q² and the number of independent cuts. -/
theorem power_cut_gap_min (e : I ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j))
    (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (hn : Fintype.card I = s + R) (hm : 2 ≤ m) (hd : 0 < d)
    (hb : IsPrimePow b) (hbdiv : b ∣ m*d)
    (hbad : ∀ x : ℤ, x.natAbs < q → ¬ b ∣ ((d:ℤ)-x).natAbs)
    (B G : Entries A → ℤ) (Z E : Entries A → ℝ)
    (hz : ∀ j, (tabulate (C j) Z).rank ≤ R)
    (ha : ∀ x, Z x = (B x:ℝ)/d)
    (h : ∀ x, Z x + (m:ℝ)*G x + E x = supportTensor e x) :
    (s:ℝ) * min ((q:ℝ)^2) (Fintype.card J:ℝ) ≤ (d:ℝ)^2 * ∑ x, E x^2 := by
  cases isEmpty_or_nonempty J
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, min_eq_right (sq_nonneg _), mul_zero]
    positivity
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
  let H := ∑ i, (F (e i):ℝ)^2
  let L (j : J) := ∑ x, ∑ y, (spliceMatrix e (C j) (fun t => (F t:ℝ)) x y)^2
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ L Finset.univ_nonempty
  have hmin := Finset.sum_le_sum ha
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmin
  have hcost : (s:ℝ) * min ((q:ℝ)^2) (Fintype.card J:ℝ) ≤
      H + (Fintype.card J:ℝ) * (L a - H) := by
    have hw := power_diagonal_cost hn hm hd hb hbdiv hbad (spliceMatrix e (C a) F)
      (spliceMatrix e (C a) G) (spliceMatrix e (C a) Z)
      ((splice_rank e (C a) Z).trans (hz a))
      (fun x y => (hF _).trans (splice_support e (C a) (hc a) x y))
      (Fintype.card J) (Nat.cast_nonneg _)
    simpa only [spliceMatrix, Matrix.of_apply, splice_self, L, H] using hw
  have hfamily : (∑ j, L j) + H ≤ (∑ x, (F x:ℝ)^2) + (Fintype.card J:ℝ)*H :=
    splice_family_energy e C hc hi (fun x => (F x:ℝ))
  have htotal : H + (Fintype.card J:ℝ) * (L a - H) ≤ ∑ x, (F x:ℝ)^2 := by
    linarith only [hmin,hfamily]
  simpa only [grid, mul_pow, ← Finset.mul_sum] using hcost.trans htotal

/-- With at least q² independent cuts the full q² bound holds. -/
theorem power_cut_gap (e : I ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j))
    (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (hn : Fintype.card I = s + R) (hm : 2 ≤ m) (hd : 0 < d)
    (hb : IsPrimePow b) (hbdiv : b ∣ m*d)
    (hbad : ∀ x : ℤ, x.natAbs < q → ¬ b ∣ ((d:ℤ)-x).natAbs)
    (hq : q^2 ≤ Fintype.card J) (B G : Entries A → ℤ) (Z E : Entries A → ℝ)
    (hz : ∀ j, (tabulate (C j) Z).rank ≤ R)
    (ha : ∀ x, Z x = (B x:ℝ)/d)
    (h : ∀ x, Z x + (m:ℝ)*G x + E x = supportTensor e x) :
    (q:ℝ)^2 * s ≤ (d:ℝ)^2 * ∑ x, E x^2 := by
  have hw := power_cut_gap_min e C hc hi hn hm hd hb hbdiv hbad B G Z E hz ha h
  have hq' : (q:ℝ)^2 ≤ Fintype.card J := by exact_mod_cast hq
  rwa [min_eq_left hq', mul_comm (s:ℝ)] at hw

end TongWorld.ArithmeticCuts
