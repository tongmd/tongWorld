import TongWorld.CutIntegral

/-! # Deleting rows and columns with large incident residuals -/

namespace TongWorld.ArithmeticCuts

/-- Remove a row and its matching column whenever the total charge, counting
their common entry once, is at least two. -/
private theorem prune_charges {I : Type*} [DecidableEq I] (f : I → I → ℝ) (T : Finset I) :
    ∃ S : Finset I, 2 * (T.card : ℝ) + (∑ i ∈ S, ∑ j ∈ S, f i j) ≤
      2 * (S.card : ℝ) + (∑ i ∈ T, ∑ j ∈ T, f i j) ∧
      ∀ i ∈ S, (∑ j ∈ S, f i j) + (∑ j ∈ S.erase i, f j i) < 2 := by
  induction' T using Finset.strongInductionOn with T ih
  by_cases h : ∀ i ∈ T, (∑ j ∈ T, f i j) + (∑ j ∈ T.erase i, f j i) < 2
  · exact ⟨T,le_rfl,h⟩
  push_neg at h
  obtain ⟨i,hi,hbig⟩ := h
  obtain ⟨S,hS,hsmall⟩ := ih _ (Finset.erase_ssubset hi)
  refine ⟨S,?_,hsmall⟩
  have hc : ((T.erase i).card : ℝ) + 1 = T.card := by
    exact_mod_cast Finset.card_erase_add_one hi
  have he : (∑ k ∈ T, ∑ j ∈ T, f k j) =
      (∑ j ∈ T, f i j) + ((∑ k ∈ T.erase i, f k i) +
      (∑ k ∈ T.erase i, ∑ j ∈ T.erase i, f k j)) := by
    rw [← Finset.add_sum_erase T (fun k => ∑ j ∈ T, f k j) hi,
      ← Finset.sum_add_distrib]
    exact congrArg ((∑ j ∈ T, f i j) + ·)
      (Finset.sum_congr rfl fun k _ => (Finset.add_sum_erase T (f k) hi).symm)
  linarith only [he,hc,hS,hbig]

/-- With a budget of two units per removed index, the remaining diagonal
takes values in {-1,0,1}. Each nonzero off-diagonal entry starts at a zero
diagonal and ends at a zero row of the remaining principal submatrix. -/
theorem residual_prune {I : Type*} [Fintype I] [DecidableEq I] (F : Matrix I I ℤ) :
    ∃ S : Finset I, 2 * (Fintype.card I : ℝ) + (∑ i ∈ S, ∑ j ∈ S, (F i j : ℝ)^2) ≤
      2 * (S.card : ℝ) + (∑ i, ∑ j, (F i j : ℝ)^2) ∧
      (∀ i ∈ S, F i i = 0 ∨ F i i = 1 ∨ F i i = -1) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → F i j ≠ 0 → F i i = 0 ∧ ∀ k ∈ S, F j k = 0) := by
  let f (i j : I) := (F i j : ℝ)^2
  obtain ⟨S,hs,hsmall⟩ := prune_charges f Finset.univ
  rw [Finset.card_univ] at hs
  have hunit {i j : I} (h : F i j ≠ 0) : 1 ≤ f i j := by
    unfold f
    rw [one_le_sq_iff_one_le_abs]
    exact_mod_cast Int.one_le_abs h
  have hrow (i : I) (hi : i ∈ S) : (∑ j ∈ S, f i j) < 2 := by
    have hnn : 0 ≤ ∑ j ∈ S.erase i, f j i :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact lt_of_le_of_lt (le_add_of_nonneg_right hnn) (hsmall i hi)
  refine ⟨S,hs,?_,?_⟩
  · intro i hi
    have hlt : f i i < 2 := lt_of_le_of_lt
      (Finset.single_le_sum (f := f i) (fun _ _ => sq_nonneg _) hi) (hrow i hi)
    unfold f at hlt
    have hsq : (F i i)^2 < (2:ℤ) := by exact_mod_cast hlt
    have h1 : F i i ≤ 1 := by nlinarith
    have h2 : -1 ≤ F i i := by nlinarith
    omega
  · intro i hi j hj hij hn
    constructor
    · by_contra hne
      have hleft : 1 ≤ ∑ k ∈ S.erase i, f i k := (hunit hn).trans
        (Finset.single_le_sum (f := f i) (fun _ _ => sq_nonneg _)
          (Finset.mem_erase.mpr ⟨hij.symm,hj⟩))
      have he := Finset.add_sum_erase S (f i) hi
      linarith only [hrow i hi,hunit hne,hleft,he]
    · intro k hk
      by_contra hne
      have hin : 1 ≤ ∑ l ∈ S.erase j, f l j := (hunit hn).trans
        (Finset.single_le_sum (f := fun l => f l j) (fun _ _ => sq_nonneg _)
          (Finset.mem_erase.mpr ⟨hij,hi⟩))
      have hout : 1 ≤ ∑ l ∈ S, f j l := (hunit hne).trans
        (Finset.single_le_sum (f := f j) (fun _ _ => sq_nonneg _) hk)
      linarith only [hsmall j hj,hin,hout]

end TongWorld.ArithmeticCuts
