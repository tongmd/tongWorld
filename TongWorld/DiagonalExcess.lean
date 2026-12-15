import TongWorld.ResidualGap

/-! # The extra cost of a large diagonal entry on one cut -/

namespace TongWorld.ArithmeticCuts
variable {I : Type*} [Fintype I] [DecidableEq I] {s R m d : ℕ}

omit [DecidableEq I] in
theorem large_diagonal_charge (F : Matrix I I ℤ) :
    4 * ((Finset.univ.filter fun i => 2 ≤ |F i i|).card:ℝ) ≤
      ∑ i ∈ Finset.univ.filter (fun i => 2 ≤ |F i i|), (F i i:ℝ)^2 := by
  let T := Finset.univ.filter fun i => 2 ≤ |F i i|
  have hw (i : I) (hi : i ∈ T) : (4:ℝ) ≤ (F i i:ℝ)^2 := by
    have h : (2:ℝ) ≤ |(F i i:ℝ)| := by
      exact_mod_cast (show 2 ≤ |F i i| from (Finset.mem_filter.mp hi).2)
    nlinarith only [sq_abs (F i i:ℝ),h]
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm (T.card:ℝ)] using Finset.sum_le_sum hw

/-- A large diagonal coefficient pays four units up front. The complementary
principal block still obeys the doubled bound. -/
theorem diagonal_excess (hn : Fintype.card I = s+R) (hm : 2 ≤ m) (hd : 0 < d)
    (h0 : ¬ m ∣ d) (h1 : ¬ (m:ℤ) ∣ (d:ℤ)-1) (h2 : ¬ (m:ℤ) ∣ (d:ℤ)+1)
    (F G : Matrix I I ℤ) (Z : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (h : ∀ i j, Z i j + (m:ℝ) * G i j + (F i j:ℝ)/d = (1 : Matrix I I ℝ) i j) :
    2*(s:ℝ) + 2*((Finset.univ.filter fun i => 2 ≤ |F i i|).card:ℝ) ≤
      ∑ i, ∑ j, (F i j:ℝ)^2 := by
  let T := Finset.univ.filter fun i => 2 ≤ |F i i|
  let S := Tᶜ
  let f (i : S) := i.val
  let L (i j : I) := (F i j:ℝ)^2
  have hnn (i j : I) : 0 ≤ L i j := sq_nonneg _
  have split : 4 * (T.card:ℝ) + (∑ i ∈ S, ∑ j ∈ S, L i j) ≤ ∑ i, ∑ j, L i j := by
    rw [← Finset.sum_add_sum_compl T (fun i => ∑ j, L i j)]
    apply add_le_add
    · refine (large_diagonal_charge F).trans (Finset.sum_le_sum (fun i _ => ?_))
      exact Finset.single_le_sum (f := L i) (fun _ _ => hnn _ _) (Finset.mem_univ i)
    · exact Finset.sum_le_sum fun _ _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hnn _ _
  change 2*(s:ℝ) + 2*(T.card:ℝ) ≤ ∑ i, ∑ j, L i j
  by_cases hb : T.card ≤ s
  · have hcard : Fintype.card S = (s-T.card)+R := by
      simp only [Fintype.card_coe,S,Finset.card_compl,hn]
      omega
    have hgap := residual_energy_gap hcard hm hd h0 h1 h2
      (F.submatrix f f) (G.submatrix f f) (Z.submatrix f f)
      ((rank_selection_le Z f f).trans hz) (by
        intro i j
        simpa only [Matrix.one_apply,Subtype.val_inj,Matrix.submatrix_apply,f] using h i j)
    have hsub : 2*((s:ℝ)-T.card) ≤ ∑ i ∈ S, ∑ j ∈ S, L i j := by
      rw [Nat.cast_sub hb] at hgap
      refine hgap.trans_eq ?_
      simp only [Finset.univ_eq_attach]
      rw [← Finset.sum_attach S (fun i => ∑ j ∈ S, L i j)]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_attach S (L i)
    linarith only [hsub,split]
  have ht : (s:ℝ) ≤ T.card := by exact_mod_cast (le_of_not_ge hb)
  have hpos : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, L i j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _
  linarith only [hpos,ht,split]

end TongWorld.ArithmeticCuts
