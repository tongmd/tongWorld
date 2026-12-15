import TongWorld.TensorRounding

/-! # Energy on a family of blocks sharing a common diagonal -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

/-- Off the diagonal each point contributes to at most one block, while
each diagonal point contributes once per block. This form of the bound
also applies to an empty family. -/
theorem splice_family_energy {V I J : Type*} {A : V → Type*} [Fintype V]
    [∀ v, Fintype (A v)] [Fintype I] [Fintype J]
    (e : I ↪ Entries A) (C : J → V → Prop) (hc : ∀ j, Separates e (C j))
    (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b)) (E : Entries A → ℝ) :
    (∑ j, ∑ x, ∑ y, (spliceMatrix e (C j) E x y)^2) + (∑ i, E (e i)^2) ≤
      (∑ x, E x^2) + (Fintype.card J:ℝ)*(∑ i, E (e i)^2) := by
  let S := Finset.univ.image e
  let B (j : J) := Finset.univ.image (splice e (C j))
  let O (j : J) := B j \ S
  have hsub (j : J) : S ⊆ B j := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨(i,i),Finset.mem_univ _,splice_self e (C j) i⟩
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset J)) O := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    obtain ⟨ha,hmiss⟩ := Finset.mem_sdiff.mp hxa
    obtain ⟨⟨i,j⟩,_,h₁⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨k,l⟩,_,h₂⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hxb).1
    have hij := (hi a b hab).2 i j k l (h₁.trans h₂.symm)
    subst j
    exact hmiss (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(splice_self e (C a) i).symm.trans h₁⟩)
  have hdis : Disjoint (Finset.univ.biUnion O) S := by
    apply Finset.disjoint_left.mpr
    intro x hx hxs
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_sdiff.mp hj).2 hxs
  have hblock (j : J) : (∑ x, ∑ y, (spliceMatrix e (C j) E x y)^2) =
      (∑ x ∈ O j, E x^2) + ∑ x ∈ S, E x^2 := by
    rw [splice_energy e (C j) (hc j)]
    exact (Finset.sum_sdiff (f := fun x => E x^2) (hsub j)).symm
  have hs : (∑ i, E (e i)^2) = ∑ x ∈ S, E x^2 :=
    (Finset.sum_image (f := fun x => E x^2) e.injective.injOn).symm
  rw [hs]
  simp_rw [hblock]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.sum_biUnion hpair,add_right_comm,← Finset.sum_union hdis]
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sq_nonneg _)) le_rfl

end TongWorld.ArithmeticCuts
