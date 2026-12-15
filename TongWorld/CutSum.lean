import TongWorld.TensorBudget

/-! # Rank budgets for sums of tensors on a fixed cut -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

private theorem cut_rank_add {I J : Type*} [Fintype I] [Fintype J]
    (B D : Matrix I J ℝ) : (B + D).rank ≤ B.rank + D.rank := by
  simp only [Matrix.rank_eq_finrank_span_row]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.mem_sup.mpr ⟨B.row i, Submodule.subset_span ⟨i,rfl⟩,
    D.row i, Submodule.subset_span ⟨i,rfl⟩, rfl⟩

/-- The sum of separate rank budgets bounds the rank on a common cut. -/
theorem tabulate_sum_rank {V U : Type*} {A : V → Type*}
    [Fintype V] [∀ v, Fintype (A v)] [Fintype U]
    (C : V → Prop) (Z : U → Entries A → ℝ) (r : U → ℕ)
    (h : ∀ u, (tabulate C (Z u)).rank ≤ r u) :
    (tabulate C (fun x => ∑ u, Z u x)).rank ≤ ∑ u, r u := by
  have aux (S : Finset U) : (∑ u ∈ S, tabulate C (Z u)).rank ≤ ∑ u ∈ S, r u := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert u S hu ih =>
      rw [Finset.sum_insert hu, Finset.sum_insert hu]
      exact (cut_rank_add _ _).trans (add_le_add (h u) ih)
  have he : tabulate C (fun x => ∑ u, Z u x) = ∑ u, tabulate C (Z u) := by
    ext x y
    simp [Matrix.sum_apply, tabulate]
  rw [he]
  exact aux _

/-- A list containing all occupied rows controls the rank. Repetitions
in the list are allowed, and no column condition is needed. -/
theorem row_image_bound {V I : Type*} {A : V → Type*}
    [Fintype V] [∀ v, Fintype (A v)] [Fintype I]
    (C : V → Prop) (Z : Entries A → ℝ) (f : I → Side A C)
    (h : ∀ x, Z x ≠ 0 → (Equiv.piEquivPiSubtypeProd C A x).1 ∈ Set.range f) :
    (tabulate C Z).rank ≤ Fintype.card I := by
  rw [Matrix.rank_eq_finrank_span_row]
  refine (Submodule.finrank_mono ?_).trans
    (finrank_range_le_card (R := ℝ) ((tabulate C Z).row ∘ f))
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  by_cases hx : x ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hx
    exact Submodule.subset_span ⟨i,rfl⟩
  · have hzero : (tabulate C Z).row x = 0 := by
      funext y
      change Z ((Equiv.piEquivPiSubtypeProd C A).symm (x,y)) = 0
      by_contra hne
      exact hx (by simpa only [Equiv.apply_symm_apply] using h _ hne)
    rw [hzero]
    exact Submodule.zero_mem _

/-- Exactly s slots use two ranks instead of three at a given cut. -/
theorem sum_slot_budget {J : Type*} [Fintype J] [DecidableEq J] (j : J) (s : ℕ) :
    (∑ g : J × Fin s, if g.1 = j then 2 else 3 : ℕ) + s = 3 * Fintype.card J * s := by
  have hcount : (∑ g : J × Fin s, if g.1 = j then (1:ℕ) else 0) = s := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  have he (g : J × Fin s) :
      (if g.1 = j then (2:ℕ) else 3) + (if g.1 = j then 1 else 0) = 3 := by
    split <;> decide
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun g _ => he g)
  rw [Finset.sum_add_distrib,hcount,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul] at hsum
  exact hsum.trans (by push_cast; ring)

end TongWorld.ArithmeticCuts
