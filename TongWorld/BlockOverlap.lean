import TongWorld.TensorRounding

/-! # Energy of two separating blocks with diagonal intersection -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

/-- The two blocks count each error at most once off the original support.
Only the support entries contribute twice. -/
theorem splice_pair_energy {V I : Type*} {A : V → Type*} [Fintype V]
    [∀ v, Fintype (A v)] [Fintype I] (e : I ↪ Entries A) (C D : V → Prop)
    (hc : Separates e C) (hi : IndependentBlock e C D) (E : Entries A → ℝ) :
    (∑ i, ∑ j, (spliceMatrix e C E i j)^2) + (∑ i, ∑ j, (spliceMatrix e D E i j)^2) ≤
      (∑ x, E x ^ 2) + ∑ i, E (e i) ^ 2 := by
  have hinter : Finset.univ.image (splice e C) ∩ Finset.univ.image (splice e D) =
      Finset.univ.image e := by
    ext x
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨hx, hy⟩
      obtain ⟨⟨i, j⟩, _, h₁⟩ := Finset.mem_image.mp hx
      obtain ⟨⟨k, l⟩, _, h₂⟩ := Finset.mem_image.mp hy
      have he := hi.2 i j k l (h₁.trans h₂.symm)
      subst j
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (splice_self e C i).symm.trans h₁⟩
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨Finset.mem_image.mpr ⟨(i,i), Finset.mem_univ _, splice_self e C i⟩,
        Finset.mem_image.mpr ⟨(i,i), Finset.mem_univ _, splice_self e D i⟩⟩
  rw [splice_energy e C hc, splice_energy e D hi.1, ← Finset.sum_union_inter, hinter,
    Finset.sum_image e.injective.injOn]
  exact add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
    le_rfl

end TongWorld.ArithmeticCuts
