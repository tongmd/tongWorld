import TongWorld.BlockOverlap

/-! # Energy of three separating blocks with pairwise diagonal intersections -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

private theorem splice_intersection {V I : Type*} {A : V → Type*} [Fintype V] [Fintype I]
    {e : I ↪ Entries A} {C D : V → Prop} (hi : IndependentBlock e C D) :
    Finset.univ.image (splice e C) ∩ Finset.univ.image (splice e D) = Finset.univ.image e := by
  ext x
  rw [Finset.mem_inter]
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨⟨i,j⟩,_,h₁⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨k,l⟩,_,h₂⟩ := Finset.mem_image.mp hy
    have he := hi.2 i j k l (h₁.trans h₂.symm)
    subst j
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(splice_self e C i).symm.trans h₁⟩
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨Finset.mem_image.mpr ⟨(i,i),Finset.mem_univ _,splice_self e C i⟩,
      Finset.mem_image.mpr ⟨(i,i),Finset.mem_univ _,splice_self e D i⟩⟩

/-- Only the support points are counted more than once. Each appears
in all three blocks and contributes two extra copies of its energy. -/
theorem splice_triple_energy {V I : Type*} {A : V → Type*} [Fintype V]
    [∀ v, Fintype (A v)] [Fintype I] (e : I ↪ Entries A) (C D W : V → Prop)
    (hc : Separates e C) (hi : IndependentBlock e C D)
    (hj : IndependentBlock e C W) (hk : IndependentBlock e D W) (E : Entries A → ℝ) :
    (∑ i, ∑ j, (spliceMatrix e C E i j)^2) + (∑ i, ∑ j, (spliceMatrix e D E i j)^2) +
      (∑ i, ∑ j, (spliceMatrix e W E i j)^2) ≤ (∑ x, E x ^ 2) + 2 * ∑ i, E (e i) ^ 2 := by
  rw [splice_energy e C hc, splice_energy e D hi.1, splice_energy e W hj.1,
    ← Finset.sum_union_inter, splice_intersection hi, add_right_comm,
    ← Finset.sum_union_inter, Finset.union_inter_distrib_right,
    splice_intersection hj, splice_intersection hk, Finset.union_idempotent,
    Finset.sum_image e.injective.injOn, add_assoc, ← two_mul]
  exact add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
    le_rfl

end TongWorld.ArithmeticCuts
